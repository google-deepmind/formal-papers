/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import TauCeti.Analysis.SpecialFunctions.Trigonometric.MatrixFinTwo.Basic
public import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Dilation
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Basic
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Transvection

/-!
# Shear–Scale–Rotation Factorization of `SL(2, ℝ)`

Every canonical phase-space matrix $A = \begin{pmatrix} a & b \\ c & d \end{pmatrix} \in
\mathrm{SL}(2, \mathbb{R})$ admits an exact, globally unique opposite Iwasawa (`N A K`)
factorization into a lower-unitriangular shear, a positive diagonal scaling (hyperbolic dilation),
and a planar rotation:
$$A = Q(\kappa)\, S(s)\, R(\theta) = Q(\kappa)\, D(2\eta)\, R(\theta),$$
where $s = \sqrt{a^2 + b^2} > 0$, $\eta = \log s$, $\kappa = (a c + b d) / (a^2 + b^2)$, and
$\theta = \arg(a + i b) \in (-\pi, \pi]$ satisfies $\cos\theta = a / s$ and $\sin\theta = b / s$.

This module builds directly on `TauCeti`'s `Matrix.SpecialLinearGroup.dilation`,
`Matrix.SpecialLinearGroup.rotation`, and `Matrix.SpecialLinearGroup.transvection` to provide
elementary shear and positive-scale subgroups, the smooth canonical parameterization
`canonicalParam κ η θ`, the Fourier quarter-turn matrix `fourierMatrix`, the exact factorization
and uniqueness theorems, and concrete endpoint and non-degeneracy witnesses.

## Main declarations

* `Matrix.SpecialLinearGroup.lowerShear`: the lower-unitriangular shear matrix
  $\begin{pmatrix} 1 & 0 \\ \kappa & 1 \end{pmatrix} \in \mathrm{SL}(2, \mathbb{R})$, with
  one-parameter subgroup API (`lowerShear_zero`, `lowerShear_add`, `lowerShear_inv`,
  `lowerShear_injective`, `continuous_lowerShear`).
* `Matrix.SpecialLinearGroup.posScale`: the positive diagonal scale matrix
  $\begin{pmatrix} s & 0 \\ 0 & s^{-1} \end{pmatrix} \in \mathrm{SL}(2, \mathbb{R})$ for $s > 0$,
  identified with `dilation (2 * Real.log s)` via `posScale_eq_dilation` and
  `dilation_two_mul_eq_posScale`, together with `Matrix.SpecialLinearGroup.continuous_dilation`.
* `Matrix.SpecialLinearGroup.canonicalParam`: the smooth canonical parameterization
  `lowerShear κ * dilation (2 * η) * rotation θ`, with explicit coordinate formulas,
  `continuous_canonicalParam`, `contDiff_canonicalParam_apply`, and `contDiff_canonicalParam`.
* `Matrix.SpecialLinearGroup.fourierMatrix`: the canonical Fourier quarter-turn matrix
  `rotation (Real.pi / 2)`, with entry lemmas, `fourierMatrix_inv`, `fourierMatrix_sq`, and
  `canonicalParam_zero_zero_pi_div_two`.
* `Matrix.SpecialLinearGroup.rowScale`, `logRowScale`, `rowShear`, `rowAngle`: canonical parameter
  extractors for any `A : SL(2, ℝ)`.
* `Matrix.SpecialLinearGroup.eq_lowerShear_mul_posScale_mul_rotation`, `eq_canonicalParam`,
  `canonicalParam_surjective`: existence and surjectivity of the shear–scale–rotation
  factorization.
* `Matrix.SpecialLinearGroup.lowerShear_mul_posScale_mul_rotation_inj`,
  `lowerShear_mul_posScale_mul_rotation_inj_of_mem_Ioc`, `canonicalParam_inj`,
  `canonicalParam_inj_of_mem_Ioc`: uniqueness of the factorization.
* Concrete endpoint and non-degeneracy witnesses (`rowScale_one`, `rowAngle_fourierMatrix`,
  `exists_rowShear_ne_zero`, `exists_apply_zero_one_ne_zero`, `exists_apply_zero_one_eq_zero`).
-/

public section

noncomputable section

open scoped MatrixGroups

namespace Matrix.SpecialLinearGroup

/-! ### Lower-unitriangular shear subgroup -/

/-- The lower-unitriangular shear matrix $\begin{pmatrix} 1 & 0 \\ \kappa & 1 \end{pmatrix}$ in
`SL(2, ℝ)`, defined as the elementary transvection at `(1, 0)`. -/
def lowerShear (κ : ℝ) : SL(2, ℝ) :=
  transvection (by decide : (1 : Fin 2) ≠ 0) κ

/-- Definitional unfolding of `lowerShear` as an elementary transvection. -/
theorem lowerShear_def (κ : ℝ) :
    lowerShear κ = transvection (by decide : (1 : Fin 2) ≠ 0) κ := by
  rfl

@[simp, grind =]
theorem lowerShear_apply_zero_zero (κ : ℝ) : (lowerShear κ) 0 0 = 1 := by
  simp [lowerShear_def, transvection_coe]

@[simp, grind =]
theorem lowerShear_apply_zero_one (κ : ℝ) : (lowerShear κ) 0 1 = 0 := by
  simp [lowerShear_def, transvection_coe]

@[simp, grind =]
theorem lowerShear_apply_one_zero (κ : ℝ) : (lowerShear κ) 1 0 = κ := by
  simp [lowerShear_def]

@[simp, grind =]
theorem lowerShear_apply_one_one (κ : ℝ) : (lowerShear κ) 1 1 = 1 := by
  simp [lowerShear_def, transvection_coe]

/-- The zero shear is the identity matrix. -/
@[simp]
theorem lowerShear_zero : lowerShear 0 = 1 :=
  transvection_coeff_zero (by decide : (1 : Fin 2) ≠ 0)

/-- Lower shears form a one-parameter subgroup:
`lowerShear (κ₁ + κ₂) = lowerShear κ₁ * lowerShear κ₂`. -/
theorem lowerShear_add (κ₁ κ₂ : ℝ) :
    lowerShear (κ₁ + κ₂) = lowerShear κ₁ * lowerShear κ₂ :=
  transvection_add (by decide : (1 : Fin 2) ≠ 0) κ₁ κ₂

/-- The inverse of `lowerShear κ` is `lowerShear (-κ)`. -/
@[simp]
theorem lowerShear_inv (κ : ℝ) : (lowerShear κ)⁻¹ = lowerShear (-κ) :=
  inv_eq_of_mul_eq_one_right (by rw [← lowerShear_add, add_neg_cancel, lowerShear_zero])

/-- Distinct shear parameters give distinct elements of `SL(2, ℝ)`. -/
theorem lowerShear_injective : Function.Injective lowerShear :=
  transvection_injective (by decide : (1 : Fin 2) ≠ 0)

/-- The shear subgroup `κ ↦ lowerShear κ` is continuous into `SL(2, ℝ)`. -/
@[fun_prop]
theorem continuous_lowerShear : Continuous lowerShear := by
  refine continuous_induced_rng.mpr (continuous_matrix fun i j ↦ ?_)
  fin_cases i <;> fin_cases j
  · exact continuous_const.congr fun κ ↦ (lowerShear_apply_zero_zero κ).symm
  · exact continuous_const.congr fun κ ↦ (lowerShear_apply_zero_one κ).symm
  · exact continuous_id.congr fun κ ↦ (lowerShear_apply_one_zero κ).symm
  · exact continuous_const.congr fun κ ↦ (lowerShear_apply_one_one κ).symm

/-! ### Positive diagonal scale matrices -/

/-- The positive diagonal scale matrix $\begin{pmatrix} s & 0 \\ 0 & s^{-1} \end{pmatrix}$ in
`SL(2, ℝ)` for `s > 0`. -/
def posScale (s : ℝ) (hs : 0 < s) : SL(2, ℝ) :=
  ⟨Matrix.diagonal ![s, s⁻¹], by
    rw [Matrix.det_diagonal, Fin.prod_univ_two]
    exact mul_inv_cancel₀ hs.ne'⟩

/-- Definitional description of the underlying matrix of `posScale s hs`. -/
theorem posScale_def (s : ℝ) (hs : 0 < s) :
    (posScale s hs : Matrix (Fin 2) (Fin 2) ℝ) = Matrix.diagonal ![s, s⁻¹] := by
  rfl

@[simp, grind =]
theorem posScale_apply_zero_zero (s : ℝ) (hs : 0 < s) : (posScale s hs) 0 0 = s := by
  simp [posScale_def]

@[simp, grind =]
theorem posScale_apply_zero_one (s : ℝ) (hs : 0 < s) : (posScale s hs) 0 1 = 0 := by
  simp [posScale_def]

@[simp, grind =]
theorem posScale_apply_one_zero (s : ℝ) (hs : 0 < s) : (posScale s hs) 1 0 = 0 := by
  simp [posScale_def]

@[simp, grind =]
theorem posScale_apply_one_one (s : ℝ) (hs : 0 < s) : (posScale s hs) 1 1 = s⁻¹ := by
  simp [posScale_def]

/-- Positive diagonal scaling coincides with the hyperbolic dilation by `2 * Real.log s`. -/
theorem posScale_eq_dilation (s : ℝ) (hs : 0 < s) :
    posScale s hs = dilation (2 * Real.log s) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Real.exp_neg, Real.exp_log hs]

/-- A hyperbolic dilation `dilation (2 * η)` equals the positive diagonal scale by `Real.exp η`. -/
theorem dilation_two_mul_eq_posScale (η : ℝ) :
    dilation (2 * η) = posScale (Real.exp η) (Real.exp_pos η) := by
  rw [posScale_eq_dilation, Real.log_exp]

/-- Scaling by `1` is the identity matrix. -/
@[simp]
theorem posScale_one : posScale 1 zero_lt_one = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Positive diagonal scalings multiply by multiplying their scale factors. -/
theorem posScale_mul {s₁ s₂ : ℝ} (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) :
    posScale (s₁ * s₂) (mul_pos hs₁ hs₂) = posScale s₁ hs₁ * posScale s₂ hs₂ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, mul_comm]

/-- The inverse of `posScale s hs` is `posScale s⁻¹ (inv_pos.mpr hs)`. -/
@[simp]
theorem posScale_inv {s : ℝ} (hs : 0 < s) :
    (posScale s hs)⁻¹ = posScale s⁻¹ (inv_pos.mpr hs) := by
  refine inv_eq_of_mul_eq_one_right ?_
  rw [← posScale_mul hs (inv_pos.mpr hs)]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hs.ne']

/-- Positive diagonal scale matrices agree if and only if their scale factors agree. -/
theorem posScale_eq_iff {s₁ s₂ : ℝ} (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) :
    posScale s₁ hs₁ = posScale s₂ hs₂ ↔ s₁ = s₂ := by
  constructor
  · intro h
    have h00 := congrArg (fun M : SL(2, ℝ) ↦ M 0 0) h
    simpa using h00
  · rintro rfl
    rfl

/-- The hyperbolic dilation family `s ↦ dilation s` is continuous into `SL(2, ℝ)`. -/
@[fun_prop]
theorem continuous_dilation : Continuous dilation :=
  Continuous.subtype_mk (continuous_matrix fun i j ↦ by
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, coe_dilation, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] <;>
      fun_prop) _

/-! ### Canonical Fourier matrix and smooth `SL(2, ℝ)` parameterization -/

/-- The canonical Fourier quarter-turn matrix $\begin{pmatrix} 0 & 1 \\ -1 & 0 \end{pmatrix}$ in
`SL(2, ℝ)`, equal to `rotation (Real.pi / 2)`. -/
def fourierMatrix : SL(2, ℝ) :=
  rotation (Real.pi / 2)

/-- Definitional unfolding of `fourierMatrix` as a quarter-turn rotation. -/
theorem fourierMatrix_def : fourierMatrix = rotation (Real.pi / 2) := by
  rfl

@[simp, grind =]
theorem fourierMatrix_apply_zero_zero : fourierMatrix 0 0 = 0 := by
  simp [fourierMatrix_def]

@[simp, grind =]
theorem fourierMatrix_apply_zero_one : fourierMatrix 0 1 = 1 := by
  simp [fourierMatrix_def]

@[simp, grind =]
theorem fourierMatrix_apply_one_zero : fourierMatrix 1 0 = -1 := by
  simp [fourierMatrix_def]

@[simp, grind =]
theorem fourierMatrix_apply_one_one : fourierMatrix 1 1 = 0 := by
  simp [fourierMatrix_def]

/-- The inverse of `fourierMatrix` is the rotation by `-Real.pi / 2`. -/
theorem fourierMatrix_inv : fourierMatrix⁻¹ = rotation (-(Real.pi / 2)) := by
  rw [fourierMatrix_def, rotation_inv]

/-- The `(0, 0)` entry of `fourierMatrix⁻¹` is `0`. -/
theorem fourierMatrix_inv_apply_zero_zero : (fourierMatrix⁻¹ : SL(2, ℝ)) 0 0 = 0 := by
  simp [fourierMatrix_inv]

/-- The `(0, 1)` entry of `fourierMatrix⁻¹` is `-1`. -/
theorem fourierMatrix_inv_apply_zero_one : (fourierMatrix⁻¹ : SL(2, ℝ)) 0 1 = -1 := by
  simp [fourierMatrix_inv]

/-- The `(1, 0)` entry of `fourierMatrix⁻¹` is `1`. -/
theorem fourierMatrix_inv_apply_one_zero : (fourierMatrix⁻¹ : SL(2, ℝ)) 1 0 = 1 := by
  simp [fourierMatrix_inv]

/-- The `(1, 1)` entry of `fourierMatrix⁻¹` is `0`. -/
theorem fourierMatrix_inv_apply_one_one : (fourierMatrix⁻¹ : SL(2, ℝ)) 1 1 = 0 := by
  simp [fourierMatrix_inv]

/-- Applying `fourierMatrix` twice yields `-1` in `SL(2, ℝ)`. -/
theorem fourierMatrix_sq : fourierMatrix ^ 2 = -1 := by
  rw [sq, fourierMatrix_def, ← rotation_add, add_halves]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Smooth unconstrained parameterization of `SL(2, ℝ)` by shear `κ`, log-scale `η`, and rotation
angle `θ`: `canonicalParam κ η θ = lowerShear κ * dilation (2 * η) * rotation θ`. -/
def canonicalParam (κ η θ : ℝ) : SL(2, ℝ) :=
  lowerShear κ * dilation (2 * η) * rotation θ

/-- Definitional unfolding of `canonicalParam`. -/
theorem canonicalParam_def (κ η θ : ℝ) :
    canonicalParam κ η θ = lowerShear κ * dilation (2 * η) * rotation θ := by
  rfl

@[simp, grind =]
theorem canonicalParam_apply_zero_zero (κ η θ : ℝ) :
    (canonicalParam κ η θ) 0 0 = Real.exp η * Real.cos θ := by
  simp [canonicalParam_def, Matrix.mul_apply, Fin.sum_univ_two]

@[simp, grind =]
theorem canonicalParam_apply_zero_one (κ η θ : ℝ) :
    (canonicalParam κ η θ) 0 1 = Real.exp η * Real.sin θ := by
  simp [canonicalParam_def, Matrix.mul_apply, Fin.sum_univ_two]

@[simp, grind =]
theorem canonicalParam_apply_one_zero (κ η θ : ℝ) :
    (canonicalParam κ η θ) 1 0 =
      κ * Real.exp η * Real.cos θ - Real.exp (-η) * Real.sin θ := by
  simp [canonicalParam_def, Matrix.mul_apply, Fin.sum_univ_two]
  ring

@[simp, grind =]
theorem canonicalParam_apply_one_one (κ η θ : ℝ) :
    (canonicalParam κ η θ) 1 1 =
      κ * Real.exp η * Real.sin θ + Real.exp (-η) * Real.cos θ := by
  simp [canonicalParam_def, Matrix.mul_apply, Fin.sum_univ_two]

/-- The canonical parameterization is continuous as a map `ℝ × ℝ × ℝ → SL(2, ℝ)`. -/
@[fun_prop]
theorem continuous_canonicalParam :
    Continuous (fun p : ℝ × ℝ × ℝ ↦ canonicalParam p.1 p.2.1 p.2.2) := by
  simp only [canonicalParam_def]
  fun_prop

/-- Every matrix entry of `canonicalParam` is smooth of arbitrary order `n : WithTop ℕ∞`. -/
theorem contDiff_canonicalParam_apply (i j : Fin 2) {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun p : ℝ × ℝ × ℝ ↦ canonicalParam p.1 p.2.1 p.2.2 i j) := by
  have hκ : ContDiff ℝ n (fun p : ℝ × ℝ × ℝ ↦ p.1) := contDiff_fst
  have hη : ContDiff ℝ n (fun p : ℝ × ℝ × ℝ ↦ p.2.1) := contDiff_fst.comp contDiff_snd
  have hθ : ContDiff ℝ n (fun p : ℝ × ℝ × ℝ ↦ p.2.2) := contDiff_snd.comp contDiff_snd
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one,
    canonicalParam_apply_zero_zero, canonicalParam_apply_zero_one,
    canonicalParam_apply_one_zero, canonicalParam_apply_one_one]
  · exact (Real.contDiff_exp.comp hη).mul (Real.contDiff_cos.comp hθ)
  · exact (Real.contDiff_exp.comp hη).mul (Real.contDiff_sin.comp hθ)
  · exact ((hκ.mul (Real.contDiff_exp.comp hη)).mul (Real.contDiff_cos.comp hθ)).sub
      ((Real.contDiff_exp.comp hη.neg).mul (Real.contDiff_sin.comp hθ))
  · exact ((hκ.mul (Real.contDiff_exp.comp hη)).mul (Real.contDiff_sin.comp hθ)).add
      ((Real.contDiff_exp.comp hη.neg).mul (Real.contDiff_cos.comp hθ))

open scoped Matrix.Norms.Elementwise in
/-- The matrix-valued canonical parameterization `(κ, η, θ) ↦ (canonicalParam κ η θ : Matrix _ _ ℝ)`
is smooth of arbitrary order `n : WithTop ℕ∞`. -/
theorem contDiff_canonicalParam {n : WithTop ℕ∞} :
    ContDiff ℝ n
      (fun p : ℝ × ℝ × ℝ ↦ (canonicalParam p.1 p.2.1 p.2.2 : Matrix (Fin 2) (Fin 2) ℝ)) := by
  refine contDiff_pi.2 fun i ↦ contDiff_pi.2 fun j ↦ ?_
  exact contDiff_canonicalParam_apply i j

/-- Setting all canonical parameters to `0` yields the identity matrix (spatial endpoint). -/
theorem canonicalParam_zero : canonicalParam 0 0 0 = 1 := by
  simp [canonicalParam_def]

/-- Setting `κ = 0`, `η = 0`, `θ = π / 2` yields the Fourier quarter-turn matrix. -/
theorem canonicalParam_zero_zero_pi_div_two :
    canonicalParam 0 0 (Real.pi / 2) = fourierMatrix := by
  simp [canonicalParam_def, fourierMatrix_def]

/-- Setting `η = 0` and `θ = 0` recovers a pure lower shear. -/
@[simp]
theorem canonicalParam_shear (κ : ℝ) : canonicalParam κ 0 0 = lowerShear κ := by
  simp [canonicalParam_def]

/-- Setting `κ = 0` and `θ = 0` recovers a pure hyperbolic dilation. -/
@[simp]
theorem canonicalParam_dilation (η : ℝ) : canonicalParam 0 η 0 = dilation (2 * η) := by
  simp [canonicalParam_def]

/-- Setting `κ = 0` and `η = 0` recovers a pure planar rotation. -/
@[simp]
theorem canonicalParam_rotation (θ : ℝ) : canonicalParam 0 0 θ = rotation θ := by
  simp [canonicalParam_def]

/-! ### Exact shear–scale–rotation factorization (opposite Iwasawa `N A K`) -/

/-- The squared Euclidean norm of the first row of any `A : SL(2, ℝ)` is strictly positive,
since `A 0 0 * A 1 1 - A 0 1 * A 1 0 = 1` rules out `A 0 0 = A 0 1 = 0`. -/
theorem first_row_sq_add_sq_pos (A : SL(2, ℝ)) : 0 < A 0 0 ^ 2 + A 0 1 ^ 2 := by
  have hnonneg : 0 ≤ A 0 0 ^ 2 + A 0 1 ^ 2 := by positivity
  refine lt_of_le_of_ne hnonneg fun h ↦ ?_
  have h0 : A 0 0 ^ 2 + A 0 1 ^ 2 = 0 := h.symm
  have ha : A 0 0 = 0 := by nlinarith
  have hb : A 0 1 = 0 := by nlinarith
  have hdet := A.fin_two_mul_sub_mul_eq_one
  rw [ha, hb] at hdet
  norm_num at hdet

/-- The Euclidean norm of the first row of any `A : SL(2, ℝ)` is strictly positive. -/
theorem first_row_norm_pos (A : SL(2, ℝ)) : 0 < Real.sqrt (A 0 0 ^ 2 + A 0 1 ^ 2) :=
  Real.sqrt_pos.mpr (first_row_sq_add_sq_pos A)

/-- The canonical positive scale factor $s = \sqrt{a^2 + b^2}$ extracted from the first row of
`A : SL(2, ℝ)`. -/
def rowScale (A : SL(2, ℝ)) : ℝ :=
  Real.sqrt (A 0 0 ^ 2 + A 0 1 ^ 2)

/-- Definitional unfolding of `rowScale`. -/
theorem rowScale_def (A : SL(2, ℝ)) :
    A.rowScale = Real.sqrt (A 0 0 ^ 2 + A 0 1 ^ 2) := by
  rfl

/-- The extracted scale factor `A.rowScale` is strictly positive. -/
theorem rowScale_pos (A : SL(2, ℝ)) : 0 < A.rowScale :=
  first_row_norm_pos A

/-- The extracted scale factor `A.rowScale` is nonzero. -/
theorem rowScale_ne_zero (A : SL(2, ℝ)) : A.rowScale ≠ 0 :=
  A.rowScale_pos.ne'

/-- The square of `A.rowScale` is the squared norm of the first row. -/
@[simp]
theorem rowScale_sq (A : SL(2, ℝ)) : A.rowScale ^ 2 = A 0 0 ^ 2 + A 0 1 ^ 2 :=
  Real.sq_sqrt (first_row_sq_add_sq_pos A).le

/-- The canonical logarithmic scale parameter $\eta = \log\sqrt{a^2 + b^2}$ extracted from
`A : SL(2, ℝ)`. -/
def logRowScale (A : SL(2, ℝ)) : ℝ :=
  Real.log A.rowScale

/-- Definitional unfolding of `logRowScale`. -/
theorem logRowScale_def (A : SL(2, ℝ)) : A.logRowScale = Real.log A.rowScale := by
  rfl

/-- Exponentiating `A.logRowScale` recovers `A.rowScale`. -/
@[simp]
theorem exp_logRowScale (A : SL(2, ℝ)) : Real.exp A.logRowScale = A.rowScale :=
  Real.exp_log A.rowScale_pos

/-- Exponentiating `-A.logRowScale` yields `A.rowScale⁻¹`. -/
@[simp]
theorem exp_neg_logRowScale (A : SL(2, ℝ)) : Real.exp (-A.logRowScale) = A.rowScale⁻¹ := by
  rw [Real.exp_neg, exp_logRowScale]

/-- The canonical lower shear parameter $\kappa = (a c + b d) / (a^2 + b^2)$ extracted from
`A : SL(2, ℝ)`. -/
def rowShear (A : SL(2, ℝ)) : ℝ :=
  (A 0 0 * A 1 0 + A 0 1 * A 1 1) / (A 0 0 ^ 2 + A 0 1 ^ 2)

/-- Definitional unfolding of `rowShear`. -/
theorem rowShear_def (A : SL(2, ℝ)) :
    A.rowShear = (A 0 0 * A 1 0 + A 0 1 * A 1 1) / (A 0 0 ^ 2 + A 0 1 ^ 2) := by
  rfl

/-- The canonical rotation angle $\theta = \arg(a + i b) \in (-\pi, \pi]$ extracted from the first
row of `A : SL(2, ℝ)`. -/
def rowAngle (A : SL(2, ℝ)) : ℝ :=
  Complex.arg ((A 0 0 : ℂ) + (A 0 1 : ℂ) * Complex.I)

/-- Definitional unfolding of `rowAngle`. -/
theorem rowAngle_def (A : SL(2, ℝ)) :
    A.rowAngle = Complex.arg ((A 0 0 : ℂ) + (A 0 1 : ℂ) * Complex.I) := by
  rfl

/-- The extracted rotation angle `A.rowAngle` lies in `(-π, π]`. -/
theorem rowAngle_mem_Ioc (A : SL(2, ℝ)) : A.rowAngle ∈ Set.Ioc (-Real.pi) Real.pi :=
  Complex.arg_mem_Ioc _

private lemma firstRowComplex_norm (A : SL(2, ℝ)) :
    ‖((A 0 0 : ℂ) + (A 0 1 : ℂ) * Complex.I)‖ = A.rowScale := by
  rw [Complex.norm_def, Complex.normSq_apply]
  simp [rowScale_def, sq]

private lemma firstRowComplex_ne_zero (A : SL(2, ℝ)) :
    (A 0 0 : ℂ) + (A 0 1 : ℂ) * Complex.I ≠ 0 := by
  intro h
  have hnorm : ‖((A 0 0 : ℂ) + (A 0 1 : ℂ) * Complex.I)‖ = 0 := by rw [h, norm_zero]
  rw [firstRowComplex_norm] at hnorm
  exact A.rowScale_ne_zero hnorm

/-- The cosine of `A.rowAngle` is `A 0 0 / A.rowScale`. -/
theorem cos_rowAngle (A : SL(2, ℝ)) : Real.cos A.rowAngle = A 0 0 / A.rowScale := by
  rw [rowAngle_def, Complex.cos_arg (firstRowComplex_ne_zero A), firstRowComplex_norm]
  simp

/-- The sine of `A.rowAngle` is `A 0 1 / A.rowScale`. -/
theorem sin_rowAngle (A : SL(2, ℝ)) : Real.sin A.rowAngle = A 0 1 / A.rowScale := by
  rw [rowAngle_def, Complex.sin_arg, firstRowComplex_norm]
  simp

/-- Every `A : SL(2, ℝ)` is realized by `canonicalParam` at
`(A.rowShear, A.logRowScale, A.rowAngle)`. -/
theorem eq_canonicalParam (A : SL(2, ℝ)) :
    A = canonicalParam A.rowShear A.logRowScale A.rowAngle := by
  have hs : A.rowScale ≠ 0 := A.rowScale_ne_zero
  have hsq : A.rowScale ^ 2 = A 0 0 ^ 2 + A 0 1 ^ 2 := A.rowScale_sq
  have hdet : A 0 0 * A 1 1 - A 0 1 * A 1 0 = 1 := A.fin_two_mul_sub_mul_eq_one
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, canonicalParam_apply_zero_zero,
      canonicalParam_apply_zero_one, canonicalParam_apply_one_zero, canonicalParam_apply_one_one,
      exp_logRowScale, exp_neg_logRowScale, cos_rowAngle, sin_rowAngle, rowShear_def]
  · field_simp [hs]
  · field_simp [hs]
  · rw [← hsq]
    field_simp [hs]
    linear_combination A 1 0 * hsq - A 0 1 * hdet
  · rw [← hsq]
    field_simp [hs]
    linear_combination A 1 1 * hsq + A 0 0 * hdet

/-- **Exact shear–scale–rotation factorization of `SL(2, ℝ)`**: every `A : SL(2, ℝ)` factors as
`lowerShear A.rowShear * posScale A.rowScale A.rowScale_pos * rotation A.rowAngle`. -/
theorem eq_lowerShear_mul_posScale_mul_rotation (A : SL(2, ℝ)) :
    A = lowerShear A.rowShear * posScale A.rowScale A.rowScale_pos * rotation A.rowAngle := by
  have h := A.eq_canonicalParam
  rw [canonicalParam_def, dilation_two_mul_eq_posScale] at h
  have hpos : posScale (Real.exp A.logRowScale) (Real.exp_pos A.logRowScale) =
      posScale A.rowScale A.rowScale_pos :=
    (posScale_eq_iff _ _).mpr A.exp_logRowScale
  rwa [hpos] at h

/-- The smooth canonical parameterization `(κ, η, θ) ↦ canonicalParam κ η θ` is surjective onto
`SL(2, ℝ)`. -/
theorem canonicalParam_surjective :
    Function.Surjective (fun p : ℝ × ℝ × ℝ ↦ canonicalParam p.1 p.2.1 p.2.2) :=
  fun A ↦ ⟨(A.rowShear, A.logRowScale, A.rowAngle), (eq_canonicalParam A).symm⟩

/-! ### Recovery formulas and uniqueness of the factorization -/

/-- The scale factor of `canonicalParam κ η θ` is `Real.exp η`. -/
@[simp]
theorem rowScale_canonicalParam (κ η θ : ℝ) :
    (canonicalParam κ η θ).rowScale = Real.exp η := by
  rw [rowScale_def, canonicalParam_apply_zero_zero, canonicalParam_apply_zero_one]
  have htrig : (Real.exp η * Real.cos θ) ^ 2 + (Real.exp η * Real.sin θ) ^ 2 = Real.exp η ^ 2 := by
    linear_combination Real.exp η ^ 2 * Real.cos_sq_add_sin_sq θ
  rw [htrig, Real.sqrt_sq (Real.exp_pos η).le]

/-- The logarithmic scale of `canonicalParam κ η θ` is `η`. -/
@[simp]
theorem logRowScale_canonicalParam (κ η θ : ℝ) :
    (canonicalParam κ η θ).logRowScale = η := by
  rw [logRowScale_def, rowScale_canonicalParam, Real.log_exp]

/-- The shear parameter of `canonicalParam κ η θ` is `κ`. -/
@[simp]
theorem rowShear_canonicalParam (κ η θ : ℝ) :
    (canonicalParam κ η θ).rowShear = κ := by
  rw [rowShear_def, canonicalParam_apply_zero_zero, canonicalParam_apply_zero_one,
    canonicalParam_apply_one_zero, canonicalParam_apply_one_one]
  have hden : (Real.exp η * Real.cos θ) ^ 2 + (Real.exp η * Real.sin θ) ^ 2 = Real.exp η ^ 2 := by
    linear_combination Real.exp η ^ 2 * Real.cos_sq_add_sin_sq θ
  have hnum :
      Real.exp η * Real.cos θ * (κ * Real.exp η * Real.cos θ - Real.exp (-η) * Real.sin θ) +
        Real.exp η * Real.sin θ * (κ * Real.exp η * Real.sin θ + Real.exp (-η) * Real.cos θ) =
      κ * Real.exp η ^ 2 := by
    linear_combination κ * Real.exp η ^ 2 * Real.cos_sq_add_sin_sq θ
  rw [hden, hnum, mul_div_cancel_right₀ κ (pow_ne_zero 2 (Real.exp_pos η).ne')]

/-- The rotation factor recovered from `canonicalParam κ η θ` equals `rotation θ`. -/
@[simp]
theorem rotation_rowAngle_canonicalParam (κ η θ : ℝ) :
    rotation (canonicalParam κ η θ).rowAngle = rotation θ := by
  have hcos : Real.cos (canonicalParam κ η θ).rowAngle = Real.cos θ := by
    rw [cos_rowAngle, canonicalParam_apply_zero_zero, rowScale_canonicalParam,
      mul_div_cancel_left₀ _ (Real.exp_pos η).ne']
  have hsin : Real.sin (canonicalParam κ η θ).rowAngle = Real.sin θ := by
    rw [sin_rowAngle, canonicalParam_apply_zero_one, rowScale_canonicalParam,
      mul_div_cancel_left₀ _ (Real.exp_pos η).ne']
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hcos, hsin]

/-- When `θ ∈ (-π, π]`, the extracted angle of `canonicalParam κ η θ` equals `θ`. -/
theorem rowAngle_canonicalParam_of_mem_Ioc {κ η θ : ℝ} (hθ : θ ∈ Set.Ioc (-Real.pi) Real.pi) :
    (canonicalParam κ η θ).rowAngle = θ := by
  rw [rowAngle_def, canonicalParam_apply_zero_zero, canonicalParam_apply_zero_one]
  have hrewrite :
      ((Real.exp η * Real.cos θ : ℝ) : ℂ) + ((Real.exp η * Real.sin θ : ℝ) : ℂ) * Complex.I =
        (Real.exp η : ℂ) * (Complex.cos (θ : ℂ) + Complex.sin (θ : ℂ) * Complex.I) := by
    rw [← Complex.ofReal_cos, ← Complex.ofReal_sin]
    push_cast
    ring
  rw [hrewrite, Complex.arg_ofReal_mul (Real.exp_pos η), Complex.arg_cos_add_sin_mul_I hθ]

/-- **Uniqueness of the smooth canonical parameterization (up to `2π`-periodicity of `θ`)**:
if `canonicalParam κ₁ η₁ θ₁ = canonicalParam κ₂ η₂ θ₂`, then `κ₁ = κ₂`, `η₁ = η₂`, and
`rotation θ₁ = rotation θ₂`. -/
theorem canonicalParam_inj {κ₁ κ₂ η₁ η₂ θ₁ θ₂ : ℝ}
    (h : canonicalParam κ₁ η₁ θ₁ = canonicalParam κ₂ η₂ θ₂) :
    κ₁ = κ₂ ∧ η₁ = η₂ ∧ rotation θ₁ = rotation θ₂ := by
  refine ⟨?_, ?_, ?_⟩
  · have hκ := congrArg rowShear h
    simpa only [rowShear_canonicalParam] using hκ
  · have hη := congrArg logRowScale h
    simpa only [logRowScale_canonicalParam] using hη
  · have hR := congrArg (fun M : SL(2, ℝ) ↦ rotation M.rowAngle) h
    simpa only [rotation_rowAngle_canonicalParam] using hR

/-- **Global uniqueness of the smooth canonical parameterization on `(-π, π]`**:
when both angles lie in `(-π, π]`, equality of `canonicalParam` forces exact parameter equality. -/
theorem canonicalParam_inj_of_mem_Ioc {κ₁ κ₂ η₁ η₂ θ₁ θ₂ : ℝ}
    (hθ₁ : θ₁ ∈ Set.Ioc (-Real.pi) Real.pi) (hθ₂ : θ₂ ∈ Set.Ioc (-Real.pi) Real.pi)
    (h : canonicalParam κ₁ η₁ θ₁ = canonicalParam κ₂ η₂ θ₂) :
    κ₁ = κ₂ ∧ η₁ = η₂ ∧ θ₁ = θ₂ := by
  obtain ⟨hκ, hη, _⟩ := canonicalParam_inj h
  refine ⟨hκ, hη, ?_⟩
  have hθ := congrArg rowAngle h
  rwa [rowAngle_canonicalParam_of_mem_Ioc hθ₁, rowAngle_canonicalParam_of_mem_Ioc hθ₂] at hθ

/-- **Uniqueness of the shear–scale–rotation factorization (up to `2π`-periodicity of `θ`)**:
if `lowerShear κ₁ * posScale s₁ hs₁ * rotation θ₁ = lowerShear κ₂ * posScale s₂ hs₂ * rotation θ₂`,
then `κ₁ = κ₂`, `s₁ = s₂`, and `rotation θ₁ = rotation θ₂`. -/
theorem lowerShear_mul_posScale_mul_rotation_inj {κ₁ κ₂ s₁ s₂ θ₁ θ₂ : ℝ}
    (hs₁ : 0 < s₁) (hs₂ : 0 < s₂)
    (h : lowerShear κ₁ * posScale s₁ hs₁ * rotation θ₁ =
      lowerShear κ₂ * posScale s₂ hs₂ * rotation θ₂) :
    κ₁ = κ₂ ∧ s₁ = s₂ ∧ rotation θ₁ = rotation θ₂ := by
  rw [posScale_eq_dilation s₁ hs₁, posScale_eq_dilation s₂ hs₂,
    ← canonicalParam_def, ← canonicalParam_def] at h
  obtain ⟨hκ, hη, hR⟩ := canonicalParam_inj h
  refine ⟨hκ, ?_, hR⟩
  have hexp := congrArg Real.exp hη
  rwa [Real.exp_log hs₁, Real.exp_log hs₂] at hexp

/-- **Global uniqueness of the shear–scale–rotation factorization on `(-π, π]`**:
when both angles lie in `(-π, π]`, all three parameters `(κ, s, θ)` are uniquely determined. -/
theorem lowerShear_mul_posScale_mul_rotation_inj_of_mem_Ioc {κ₁ κ₂ s₁ s₂ θ₁ θ₂ : ℝ}
    (hs₁ : 0 < s₁) (hs₂ : 0 < s₂)
    (hθ₁ : θ₁ ∈ Set.Ioc (-Real.pi) Real.pi) (hθ₂ : θ₂ ∈ Set.Ioc (-Real.pi) Real.pi)
    (h : lowerShear κ₁ * posScale s₁ hs₁ * rotation θ₁ =
      lowerShear κ₂ * posScale s₂ hs₂ * rotation θ₂) :
    κ₁ = κ₂ ∧ s₁ = s₂ ∧ θ₁ = θ₂ := by
  rw [posScale_eq_dilation s₁ hs₁, posScale_eq_dilation s₂ hs₂,
    ← canonicalParam_def, ← canonicalParam_def] at h
  obtain ⟨hκ, hη, hθ⟩ := canonicalParam_inj_of_mem_Ioc hθ₁ hθ₂ h
  refine ⟨hκ, ?_, hθ⟩
  have hexp := congrArg Real.exp hη
  rwa [Real.exp_log hs₁, Real.exp_log hs₂] at hexp

/-! ### Concrete endpoint and non-degeneracy witnesses -/

/-- The identity matrix has scale `1`. -/
@[simp]
theorem rowScale_one : (1 : SL(2, ℝ)).rowScale = 1 := by
  rw [← canonicalParam_zero, rowScale_canonicalParam, Real.exp_zero]

/-- The identity matrix has logarithmic scale `0`. -/
@[simp]
theorem logRowScale_one : (1 : SL(2, ℝ)).logRowScale = 0 := by
  rw [← canonicalParam_zero, logRowScale_canonicalParam]

/-- The identity matrix has shear `0`. -/
@[simp]
theorem rowShear_one : (1 : SL(2, ℝ)).rowShear = 0 := by
  rw [← canonicalParam_zero, rowShear_canonicalParam]

/-- The identity matrix has rotation angle `0`. -/
@[simp]
theorem rowAngle_one : (1 : SL(2, ℝ)).rowAngle = 0 := by
  rw [← canonicalParam_zero]
  exact rowAngle_canonicalParam_of_mem_Ioc ⟨by linarith [Real.pi_pos], Real.pi_pos.le⟩

/-- The Fourier quarter-turn matrix has scale `1`. -/
@[simp]
theorem rowScale_fourierMatrix : fourierMatrix.rowScale = 1 := by
  rw [← canonicalParam_zero_zero_pi_div_two, rowScale_canonicalParam, Real.exp_zero]

/-- The Fourier quarter-turn matrix has logarithmic scale `0`. -/
@[simp]
theorem logRowScale_fourierMatrix : fourierMatrix.logRowScale = 0 := by
  rw [← canonicalParam_zero_zero_pi_div_two, logRowScale_canonicalParam]

/-- The Fourier quarter-turn matrix has shear `0`. -/
@[simp]
theorem rowShear_fourierMatrix : fourierMatrix.rowShear = 0 := by
  rw [← canonicalParam_zero_zero_pi_div_two, rowShear_canonicalParam]

/-- The Fourier quarter-turn matrix has rotation angle `π / 2`. -/
@[simp]
theorem rowAngle_fourierMatrix : fourierMatrix.rowAngle = Real.pi / 2 := by
  rw [← canonicalParam_zero_zero_pi_div_two]
  exact rowAngle_canonicalParam_of_mem_Ioc
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩

/-- Non-triviality witness: there exists `A : SL(2, ℝ)` with nonzero extracted shear
`A.rowShear ≠ 0`, witnessed by the pure lower shear `lowerShear 2`. -/
theorem exists_rowShear_ne_zero : ∃ A : SL(2, ℝ), A.rowShear ≠ 0 := by
  refine ⟨lowerShear 2 * dilation 0 * rotation 0, ?_⟩
  rw [show lowerShear 2 * dilation 0 * rotation 0 = canonicalParam 2 0 0 by
    simp [canonicalParam_def], rowShear_canonicalParam]
  norm_num

/-- Non-degeneracy witness: `fourierMatrix` satisfies `A 0 1 ≠ 0` (the nondegenerate integral-kernel
regime of the linear canonical transform). -/
theorem exists_apply_zero_one_ne_zero : ∃ A : SL(2, ℝ), A 0 1 ≠ 0 :=
  ⟨fourierMatrix, by simp⟩

/-- Degeneracy witness: the identity matrix satisfies `A 0 1 = 0` (the scaled-chirp boundary regime
of the linear canonical transform). -/
theorem exists_apply_zero_one_eq_zero : ∃ A : SL(2, ℝ), A 0 1 = 0 :=
  ⟨1, by simp⟩

end Matrix.SpecialLinearGroup
