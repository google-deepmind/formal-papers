module

public import PaperLib.Analysis.VortexFilament.PeriodicCurve
public import PaperLib.Analysis.VortexFilament.PeriodicSobolevTools
public import TauCeti.Analysis.Sobolev.Circle.Basic
public import TauCeti.Analysis.Sobolev.Circle.Derivative

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Periodic Hasimoto Lax Pair Matrices, Frame Algebra, and Galilean Boost

Lax pair matrices (`hasimotoSpaceMat`, `hasimotoTimeMat`, `hasimotoTimeMatDeriv`),
normal-plane frame rotations (`rotFrame`), conjugation equivariance, the algebraic
zero-curvature identity (`hasimoto_zero_curvature`), column and complex-normal extraction
(`frameCol`, `frameNormal`, `frameCol_mul_hasimotoTimeMat_zero_eq_crossR3`), and the unitary
Galilean boost (`galileanBoost`) on `TauCeti.CircleSobolev` over $\mathbb{T}_L$ ($L > 0$).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

- **Lax pair matrices and frame algebra**:
  `VortexFilament.hasimotoSpaceMat`, `VortexFilament.hasimotoTimeMat`,
  `VortexFilament.hasimotoTimeMatDeriv`, `VortexFilament.rotFrame`,
  `VortexFilament.rotFrame_mul_hasimotoSpaceMat_mul_rotFrame_neg`,
  `VortexFilament.rotFrame_mul_hasimotoTimeMat_mul_rotFrame_neg`,
  `VortexFilament.hasimoto_zero_curvature`, `VortexFilament.frameCol`,
  `VortexFilament.frameNormal`, `VortexFilament.frameCol_mul_hasimotoTimeMat_zero_eq_crossR3`.
- **Galilean boost**:
  `VortexFilament.galileanBoost`, `VortexFilament.norm_galileanBoost`,
  `VortexFilament.toContinuousMap_galileanBoost`.
-/

public section

namespace VortexFilament

open Complex Matrix Real TauCeti TauCeti.CircleSobolev

local notation "E₃" => EuclideanSpace ℂ (Fin 3)
local notation "R₃" => EuclideanSpace ℝ (Fin 3)

/-! ### 1. Lax Pair Matrices, Frame Rotations, and Column Algebra -/

section LaxMatrices

/-- Spatial Lax matrix $A(\psi) \in \mathfrak{so}(3)$ for the Hasimoto parallel frame. -/
noncomputable def hasimotoSpaceMat (ψ : ℂ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 1 => -ψ.re
    | 0, 2 => -ψ.im
    | 1, 0 => ψ.re
    | 2, 0 => ψ.im
    | _, _ => 0

theorem hasimotoSpaceMat_def (ψ : ℂ) :
    hasimotoSpaceMat ψ = Matrix.of (fun i j ↦ match i, j with
      | 0, 1 => -ψ.re
      | 0, 2 => -ψ.im
      | 1, 0 => ψ.re
      | 2, 0 => ψ.im
      | _, _ => 0) := by rfl

@[simp] theorem hasimotoSpaceMat_apply (ψ : ℂ) (i j : Fin 3) :
    hasimotoSpaceMat ψ i j = match i, j with
      | 0, 1 => -ψ.re
      | 0, 2 => -ψ.im
      | 1, 0 => ψ.re
      | 2, 0 => ψ.im
      | _, _ => 0 := by rfl

theorem hasimotoSpaceMat_transpose (ψ : ℂ) :
    (hasimotoSpaceMat ψ)ᵀ = -hasimotoSpaceMat ψ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

@[simp] theorem hasimotoSpaceMat_zero : hasimotoSpaceMat 0 = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

theorem hasimotoSpaceMat_add (ψ₁ ψ₂ : ℂ) :
    hasimotoSpaceMat (ψ₁ + ψ₂) = hasimotoSpaceMat ψ₁ + hasimotoSpaceMat ψ₂ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [add_comm]

theorem hasimotoSpaceMat_sub (ψ₁ ψ₂ : ℂ) :
    hasimotoSpaceMat (ψ₁ - ψ₂) = hasimotoSpaceMat ψ₁ - hasimotoSpaceMat ψ₂ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [sub_eq_add_neg, add_comm]

theorem hasimotoSpaceMat_smul_real (r : ℝ) (ψ : ℂ) :
    hasimotoSpaceMat (r • ψ) = r • hasimotoSpaceMat ψ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Complex.real_smul]

theorem hasimotoSpaceMat_injective : Function.Injective hasimotoSpaceMat := by
  intro ψ₁ ψ₂ h
  have h1 : (hasimotoSpaceMat ψ₁) 1 0 = (hasimotoSpaceMat ψ₂) 1 0 :=
    congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ M 1 0) h
  have h2 : (hasimotoSpaceMat ψ₁) 2 0 = (hasimotoSpaceMat ψ₂) 2 0 :=
    congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ M 2 0) h
  exact Complex.ext (by simpa using h1) (by simpa using h2)

/-- Temporal Lax matrix $B(\psi, \psi_s) \in \mathfrak{so}(3)$ for the cubic NLS / Schrödinger
map zero-curvature representation. -/
noncomputable def hasimotoTimeMat (ψ ψs : ℂ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 1 => ψs.im
    | 0, 2 => -ψs.re
    | 1, 0 => -ψs.im
    | 1, 2 => Complex.normSq ψ / 2
    | 2, 0 => ψs.re
    | 2, 1 => -(Complex.normSq ψ / 2)
    | _, _ => 0

theorem hasimotoTimeMat_def (ψ ψs : ℂ) :
    hasimotoTimeMat ψ ψs = Matrix.of (fun i j ↦ match i, j with
      | 0, 1 => ψs.im
      | 0, 2 => -ψs.re
      | 1, 0 => -ψs.im
      | 1, 2 => Complex.normSq ψ / 2
      | 2, 0 => ψs.re
      | 2, 1 => -(Complex.normSq ψ / 2)
      | _, _ => 0) := by rfl

@[simp] theorem hasimotoTimeMat_apply (ψ ψs : ℂ) (i j : Fin 3) :
    hasimotoTimeMat ψ ψs i j = match i, j with
      | 0, 1 => ψs.im
      | 0, 2 => -ψs.re
      | 1, 0 => -ψs.im
      | 1, 2 => Complex.normSq ψ / 2
      | 2, 0 => ψs.re
      | 2, 1 => -(Complex.normSq ψ / 2)
      | _, _ => 0 := by rfl

theorem hasimotoTimeMat_transpose (ψ ψs : ℂ) :
    (hasimotoTimeMat ψ ψs)ᵀ = -hasimotoTimeMat ψ ψs := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Spatial derivative $\partial_s B(\psi, \psi_s)$ of the temporal Lax matrix. -/
noncomputable def hasimotoTimeMatDeriv (ψ ψs ψss : ℂ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 1 => ψss.im
    | 0, 2 => -ψss.re
    | 1, 0 => -ψss.im
    | 1, 2 => ψ.re * ψs.re + ψ.im * ψs.im
    | 2, 0 => ψss.re
    | 2, 1 => -(ψ.re * ψs.re + ψ.im * ψs.im)
    | _, _ => 0

theorem hasimotoTimeMatDeriv_def (ψ ψs ψss : ℂ) :
    hasimotoTimeMatDeriv ψ ψs ψss = Matrix.of (fun i j ↦ match i, j with
      | 0, 1 => ψss.im
      | 0, 2 => -ψss.re
      | 1, 0 => -ψss.im
      | 1, 2 => ψ.re * ψs.re + ψ.im * ψs.im
      | 2, 0 => ψss.re
      | 2, 1 => -(ψ.re * ψs.re + ψ.im * ψs.im)
      | _, _ => 0) := by rfl

@[simp] theorem hasimotoTimeMatDeriv_apply (ψ ψs ψss : ℂ) (i j : Fin 3) :
    hasimotoTimeMatDeriv ψ ψs ψss i j = match i, j with
      | 0, 1 => ψss.im
      | 0, 2 => -ψss.re
      | 1, 0 => -ψss.im
      | 1, 2 => ψ.re * ψs.re + ψ.im * ψs.im
      | 2, 0 => ψss.re
      | 2, 1 => -(ψ.re * ψs.re + ψ.im * ψs.im)
      | _, _ => 0 := by rfl

theorem hasimotoTimeMatDeriv_transpose (ψ ψs ψss : ℂ) :
    (hasimotoTimeMatDeriv ψ ψs ψss)ᵀ = -hasimotoTimeMatDeriv ψ ψs ψss := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Rotation matrix in the normal $(e_1, e_2)$-plane fixing the tangent axis $e_0$. -/
noncomputable def rotFrame (θ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 1
    | 1, 1 => Real.cos θ
    | 1, 2 => -Real.sin θ
    | 2, 1 => Real.sin θ
    | 2, 2 => Real.cos θ
    | _, _ => 0

theorem rotFrame_def (θ : ℝ) :
    rotFrame θ = Matrix.of (fun i j ↦ match i, j with
      | 0, 0 => 1
      | 1, 1 => Real.cos θ
      | 1, 2 => -Real.sin θ
      | 2, 1 => Real.sin θ
      | 2, 2 => Real.cos θ
      | _, _ => 0) := by rfl

@[simp] theorem rotFrame_apply (θ : ℝ) (i j : Fin 3) :
    rotFrame θ i j = match i, j with
      | 0, 0 => 1
      | 1, 1 => Real.cos θ
      | 1, 2 => -Real.sin θ
      | 2, 1 => Real.sin θ
      | 2, 2 => Real.cos θ
      | _, _ => 0 := by rfl

theorem rotFrame_mem_specialOrthogonalGroup (θ : ℝ) :
    rotFrame θ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
  refine ⟨?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three] <;>
        nlinarith [Real.cos_sq_add_sin_sq θ]
  · simp [Matrix.det_fin_three]; nlinarith [Real.cos_sq_add_sin_sq θ]

@[simp] theorem rotFrame_zero : rotFrame 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

theorem rotFrame_add (θ φ : ℝ) : rotFrame (θ + φ) = rotFrame θ * rotFrame φ := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three, Real.cos_add, Real.sin_add] <;> ring

theorem rotFrame_transpose (θ : ℝ) : (rotFrame θ)ᵀ = rotFrame (-θ) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

theorem rotFrame_mul_neg (θ : ℝ) : rotFrame θ * rotFrame (-θ) = 1 := by
  rw [← rotFrame_add, add_neg_cancel, rotFrame_zero]

theorem rotFrame_neg_mul (θ : ℝ) : rotFrame (-θ) * rotFrame θ = 1 := by
  rw [← rotFrame_add, neg_add_cancel, rotFrame_zero]

/-- Conjugation equivariance of the spatial Lax matrix under normal-plane rotations. -/
theorem rotFrame_mul_hasimotoSpaceMat_mul_rotFrame_neg (θ : ℝ) (ψ : ℂ) :
    rotFrame θ * hasimotoSpaceMat ψ * rotFrame (-θ) =
      hasimotoSpaceMat (Complex.exp (Complex.I * θ) * ψ) := by
  have hexp_re : (Complex.exp (Complex.I * θ)).re = Real.cos θ := by
    rw [mul_comm, Complex.exp_ofReal_mul_I_re]
  have hexp_im : (Complex.exp (Complex.I * θ)).im = Real.sin θ := by
    rw [mul_comm, Complex.exp_ofReal_mul_I_im]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three, Complex.mul_re, Complex.mul_im,
      hexp_re, hexp_im] <;> ring

/-- Conjugation equivariance of the temporal Lax matrix under normal-plane rotations. -/
theorem rotFrame_mul_hasimotoTimeMat_mul_rotFrame_neg (θ : ℝ) (ψ ψs : ℂ) :
    rotFrame θ * hasimotoTimeMat ψ ψs * rotFrame (-θ) =
      hasimotoTimeMat (Complex.exp (Complex.I * θ) * ψ) (Complex.exp (Complex.I * θ) * ψs) := by
  have hexp_re : (Complex.exp (Complex.I * θ)).re = Real.cos θ := by
    rw [mul_comm, Complex.exp_ofReal_mul_I_re]
  have hexp_im : (Complex.exp (Complex.I * θ)).im = Real.sin θ := by
    rw [mul_comm, Complex.exp_ofReal_mul_I_im]
  have hnorm : Complex.normSq (Complex.exp (Complex.I * θ) * ψ) = Complex.normSq ψ := by
    rw [map_mul, Complex.normSq_eq_norm_sq, mul_comm Complex.I (θ : ℂ),
      Complex.norm_exp_ofReal_mul_I, one_pow, one_mul]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_three, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Fin.isValue, rotFrame_apply, hasimotoTimeMat_apply, hnorm, Complex.mul_re, Complex.mul_im,
      hexp_re, hexp_im, Real.cos_neg, Real.sin_neg, mul_zero, zero_mul, mul_one, one_mul,
      add_zero, zero_add] <;>
    (first
      | ring1
      | linear_combination (Complex.normSq ψ / 2) * Real.cos_sq_add_sin_sq θ
      | linear_combination -(Complex.normSq ψ / 2) * Real.cos_sq_add_sin_sq θ)

/-- Algebraic zero-curvature identity for the cubic NLS equation
$i \psi_t + \psi_{ss} + \frac{1}{2} |\psi|^2 \psi = 0$:
$A(\psi_t) - \partial_s B + B A - A B = 0$. -/
theorem hasimoto_zero_curvature {ψ ψs ψss ψt : ℂ}
    (hnls : Complex.I * ψt + ψss + (1 / 2 : ℂ) * ((Complex.normSq ψ : ℝ) : ℂ) * ψ = 0) :
    hasimotoSpaceMat ψt - hasimotoTimeMatDeriv ψ ψs ψss +
      hasimotoTimeMat ψ ψs * hasimotoSpaceMat ψ -
      hasimotoSpaceMat ψ * hasimotoTimeMat ψ ψs = 0 := by
  have hre := congrArg Complex.re hnls
  have him := congrArg Complex.im hnls
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.I_re,
    Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.zero_re, Complex.zero_im,
    Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.one_re, Complex.one_im,
    Complex.normSq_apply, zero_mul, one_mul, zero_div, sub_zero, zero_add] at hre him
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three, Complex.normSq_apply] <;>
    nlinarith

/-- Extract the $j$-th column of a $3 \times 3$ real matrix as a vector in $\mathbb{R}^3$. -/
noncomputable def frameCol (F : Matrix (Fin 3) (Fin 3) ℝ) (j : Fin 3) : R₃ :=
  WithLp.toLp 2 (fun i ↦ F i j)

theorem frameCol_def (F : Matrix (Fin 3) (Fin 3) ℝ) (j : Fin 3) :
    frameCol F j = WithLp.toLp 2 (fun i ↦ F i j) := by rfl

@[simp] theorem frameCol_apply (F : Matrix (Fin 3) (Fin 3) ℝ) (j i : Fin 3) :
    frameCol F j i = F i j := by rfl

theorem frameCol_eq_matMulR3 (F : Matrix (Fin 3) (Fin 3) ℝ) (j : Fin 3) :
    frameCol F j = matMulR3 F (e3Basis j) := by
  ext i; fin_cases j <;> simp

theorem frameCol_mul (F G : Matrix (Fin 3) (Fin 3) ℝ) (j : Fin 3) :
    frameCol (F * G) j = matMulR3 F (frameCol G j) := by
  ext i; simp [Matrix.mul_apply]

theorem norm_frameCol_of_mem_orthogonalGroup {F : Matrix (Fin 3) (Fin 3) ℝ}
    (hF : F ∈ Matrix.orthogonalGroup (Fin 3) ℝ) (j : Fin 3) :
    ‖frameCol F j‖ = 1 := by
  rw [frameCol_eq_matMulR3, norm_matMulR3_of_mem_orthogonalGroup hF, norm_e3Basis]

theorem inner_frameCol_of_mem_orthogonalGroup {F : Matrix (Fin 3) (Fin 3) ℝ}
    (hF : F ∈ Matrix.orthogonalGroup (Fin 3) ℝ) (j k : Fin 3) :
    inner ℝ (frameCol F j) (frameCol F k) = if j = k then 1 else 0 := by
  have hFtF : Fᵀ * F = 1 := hF.1
  have hent := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ M j k) hFtF
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] at hent
  simpa [PiLp.inner_apply, mul_comm] using hent

theorem crossR3_frameCol_zero_one {F : Matrix (Fin 3) (Fin 3) ℝ}
    (hF : F ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    crossR3 (frameCol F 0) (frameCol F 1) = frameCol F 2 := by
  rw [frameCol_eq_matMulR3, frameCol_eq_matMulR3, frameCol_eq_matMulR3,
    crossR3_matMulR3_of_mem_specialOrthogonalGroup hF]
  congr 1; ext i; fin_cases i <;> simp [cross_apply]

theorem crossR3_frameCol_zero_two {F : Matrix (Fin 3) (Fin 3) ℝ}
    (hF : F ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    crossR3 (frameCol F 0) (frameCol F 2) = -frameCol F 1 := by
  rw [frameCol_eq_matMulR3, frameCol_eq_matMulR3, frameCol_eq_matMulR3,
    crossR3_matMulR3_of_mem_specialOrthogonalGroup hF, ← map_neg]
  congr 1; ext i; fin_cases i <;> simp [cross_apply]

/-- Complex normal vector $N(F) = e_1 + i e_2 \in \mathbb{C}^3$ associated to a frame
$F = [T, e_1, e_2]$. -/
noncomputable def frameNormal (F : Matrix (Fin 3) (Fin 3) ℝ) : E₃ :=
  ofRealE3 (frameCol F 1) + Complex.I • ofRealE3 (frameCol F 2)

theorem frameNormal_def (F : Matrix (Fin 3) (Fin 3) ℝ) :
    frameNormal F = ofRealE3 (frameCol F 1) + Complex.I • ofRealE3 (frameCol F 2) := by rfl

@[simp] theorem frameNormal_apply (F : Matrix (Fin 3) (Fin 3) ℝ) (i : Fin 3) :
    frameNormal F i = (F i 1 : ℂ) + Complex.I * (F i 2 : ℂ) := by rfl

theorem frameNormal_mul_rotFrame_neg (F : Matrix (Fin 3) (Fin 3) ℝ) (θ : ℝ) :
    frameNormal (F * rotFrame (-θ)) = Complex.exp (Complex.I * θ) • frameNormal F := by
  have hexp : Complex.exp (Complex.I * θ) = Complex.cos θ + Complex.sin θ * Complex.I := by
    rw [mul_comm, Complex.exp_mul_I]
  ext i
  simp only [frameNormal_apply, Matrix.mul_apply, Fin.sum_univ_three, rotFrame_apply,
    PiLp.smul_apply, smul_eq_mul, hexp, Real.cos_neg, Real.sin_neg, neg_neg]
  push_cast
  ring_nf
  rw [Complex.I_sq]
  ring

theorem reE3_conj_smul_frameNormal (F : Matrix (Fin 3) (Fin 3) ℝ) (c : ℂ) :
    reE3 (starRingEnd ℂ c • frameNormal F) = c.re • frameCol F 1 + c.im • frameCol F 2 := by
  ext i
  simp only [reE3_apply, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, frameNormal_apply,
    frameCol_apply, Complex.mul_re, Complex.add_re, Complex.add_im, Complex.conj_re,
    Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    Complex.mul_im]
  ring

theorem imE3_conj_smul_frameNormal (F : Matrix (Fin 3) (Fin 3) ℝ) (c : ℂ) :
    imE3 (starRingEnd ℂ c • frameNormal F) = -(c.im • frameCol F 1) + c.re • frameCol F 2 := by
  ext i
  simp only [imE3_apply, PiLp.smul_apply, PiLp.add_apply, PiLp.neg_apply, smul_eq_mul,
    frameNormal_apply, frameCol_apply, Complex.mul_im, Complex.add_re, Complex.add_im,
    Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, Complex.mul_re]
  ring

theorem frameCol_mul_hasimotoSpaceMat_zero (F : Matrix (Fin 3) (Fin 3) ℝ) (ψ : ℂ) :
    frameCol (F * hasimotoSpaceMat ψ) 0 = reE3 (starRingEnd ℂ ψ • frameNormal F) := by
  rw [reE3_conj_smul_frameNormal]
  ext i; simp [Matrix.mul_apply, Fin.sum_univ_three]; ring

theorem frameNormal_mul_hasimotoSpaceMat (F : Matrix (Fin 3) (Fin 3) ℝ) (ψ : ℂ) :
    frameNormal (F * hasimotoSpaceMat ψ) = -(ψ • ofRealE3 (frameCol F 0)) := by
  ext i
  simp only [frameNormal_apply, Matrix.mul_apply, Fin.sum_univ_three, hasimotoSpaceMat_apply,
    PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul, ofRealE3_apply, frameCol_apply]
  have hre : ψ = (ψ.re : ℂ) + Complex.I * (ψ.im : ℂ) := by
    simp [mul_comm Complex.I]
  conv_rhs => rw [hre]
  push_cast
  ring

theorem frameCol_mul_hasimotoTimeMat_zero (F : Matrix (Fin 3) (Fin 3) ℝ) (ψ ψs : ℂ) :
    frameCol (F * hasimotoTimeMat ψ ψs) 0 = imE3 (starRingEnd ℂ ψs • frameNormal F) := by
  rw [imE3_conj_smul_frameNormal]
  ext i; simp [Matrix.mul_apply, Fin.sum_univ_three]; ring

theorem frameCol_mul_hasimotoTimeMat_zero_eq_crossR3 {F : Matrix (Fin 3) (Fin 3) ℝ}
    (hF : F ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) (ψ ψs : ℂ) :
    frameCol (F * hasimotoTimeMat ψ ψs) 0 =
      crossR3 (frameCol F 0)
        (ψs.re • frameCol F 1 + ψs.im • frameCol F 2 - Complex.normSq ψ • frameCol F 0) := by
  rw [frameCol_mul_hasimotoTimeMat_zero, imE3_conj_smul_frameNormal, map_sub, map_add, map_smul,
    map_smul, map_smul, crossR3_frameCol_zero_one hF, crossR3_frameCol_zero_two hF, crossR3_self,
    smul_zero, sub_zero, smul_neg, add_comm]

end LaxMatrices

/-! ### 2. Galilean Boost on Periodic Sobolev Curves -/

section GalileanBoost

/-- Galilean boost $w(t, x) = e^{-i \alpha^2 t} u(x - 2 \alpha t)$ on `CircleSobolev s ℂ`. -/
noncomputable def galileanBoost (L : ℝ) {s : ℝ} (α t : ℝ)
    (u : CircleSobolev s ℂ) : CircleSobolev s ℂ :=
  Complex.exp (-Complex.I * ((α : ℂ) ^ 2 * (t : ℂ))) •
    CircleSobolev.rotate ((-2 * α * t : ℝ) : AddCircle L) u

theorem galileanBoost_def (L : ℝ) {s : ℝ} (α t : ℝ) (u : CircleSobolev s ℂ) :
    galileanBoost L α t u =
      Complex.exp (-Complex.I * ((α : ℂ) ^ 2 * (t : ℂ))) •
        CircleSobolev.rotate ((-2 * α * t : ℝ) : AddCircle L) u := by rfl

@[simp] theorem galileanBoost_zero_time (L : ℝ) {s : ℝ} (α : ℝ)
    (u : CircleSobolev s ℂ) : galileanBoost L α 0 u = u := by
  simp [galileanBoost_def]

theorem galileanBoost_sub (L : ℝ) {s : ℝ} (α t : ℝ) (u v : CircleSobolev s ℂ) :
    galileanBoost L α t u - galileanBoost L α t v = galileanBoost L α t (u - v) := by
  simp [galileanBoost_def, smul_sub]

theorem norm_galileanBoost (L : ℝ) {s : ℝ} (α t : ℝ) (u : CircleSobolev s ℂ) :
    ‖galileanBoost L α t u‖ = ‖u‖ := by
  rw [galileanBoost_def, norm_smul, LinearIsometryEquiv.norm_map]
  have hnorm : ‖Complex.exp (-Complex.I * ((α : ℂ) ^ 2 * (t : ℂ)))‖ = 1 := by
    rw [show -Complex.I * ((α : ℂ) ^ 2 * (t : ℂ)) = (-(α ^ 2 * t) : ℝ) * Complex.I by
      push_cast; ring, Complex.norm_exp_ofReal_mul_I]
  rw [hnorm, one_mul]

theorem inclusion_galileanBoost (L : ℝ) {s t : ℝ} (h : s ≤ t) (α τ : ℝ)
    (u : CircleSobolev t ℂ) :
    CircleSobolev.inclusion h (galileanBoost L α τ u) =
      galileanBoost L α τ (CircleSobolev.inclusion h u) := by
  simp [galileanBoost_def, inclusion_rotate]

theorem derivative_galileanBoost (L : ℝ) [Fact (0 < L)] {s t : ℝ} (h : s + 1 ≤ t) (α τ : ℝ)
    (u : CircleSobolev t ℂ) :
    CircleSobolev.derivative L h (galileanBoost L α τ u) =
      galileanBoost L α τ (CircleSobolev.derivative L h u) := by
  simp [galileanBoost_def, derivative_rotate]

theorem derivIter_galileanBoost (L : ℝ) [Fact (0 < L)] (j : ℕ) {s t : ℝ} (h : s + j ≤ t)
    (α τ : ℝ) (u : CircleSobolev t ℂ) :
    derivIter L j h (galileanBoost L α τ u) = galileanBoost L α τ (derivIter L j h u) := by
  simp [galileanBoost_def, derivIter_rotate]

theorem toContinuousMap_galileanBoost (L : ℝ) [Fact (0 < L)] {s : ℝ} (hs : 1 / 2 < s)
    (α t : ℝ) (u : CircleSobolev s ℂ) (x : ℝ) :
    toContinuousMap L hs (galileanBoost L α t u) (x : AddCircle L) =
      Complex.exp (-Complex.I * ((α : ℂ) ^ 2 * (t : ℂ))) *
        toContinuousMap L hs u ((x - 2 * α * t : ℝ) : AddCircle L) := by
  rw [galileanBoost_def, map_smul, smul_apply, smul_eq_mul, toContinuousMap_rotate]
  congr 2
  rw [← QuotientAddGroup.mk_add]
  congr 1; ring

end GalileanBoost

end VortexFilament

end
