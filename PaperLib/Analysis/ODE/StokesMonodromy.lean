module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases

/-!
# Airy Stokes Connection Matrices, Branch-Cut Transport, and Multi-Well Monodromy Chains

This module develops the algebraic and exact-WKB matrix calculus for Airy-type Stokes connection
matrices, branch-cut monodromy, normalization transport matrices, and general `N`-well Stokes
monodromy chains over any commutative ring `R` equipped with an imaginary unit `i : R`
satisfying `i ^ 2 = -1` (specializing immediately to `ℂ` with `Complex.I`):

1. **Fundamental Airy connection matrices**: `ODE.airyStokesPlus`, `ODE.airyStokesMinus`,
   `ODE.airyBranchCut`, and `ODE.stokesNormMat`, defined cleanly via `Matrix.of`, together with
   unit-determinant theorems and the classical Airy Stokes identities
   `M₊ M₋ M₊ = -T`, `M₋ M₊ M₋ = -T`, `T² = -1`, and `T N(d, d⁻¹) = N(d⁻¹, d) T`.
2. **Barrier transfer steps and `N`-well monodromy chains**: `ODE.stokesBarrierStepPlus`,
   `ODE.stokesBarrierStepMinus`, and the `N`-well monodromy transfer matrices
   `ODE.stokesChainPlus` and `ODE.stokesChainMinus` for `N` turning-point transport pairs
   `Fin (2 * N) → R × R`, with unit-determinant theorems for all `N` and explicit `2 × 2` entry
   formulas for `N = 1` (single well) and `N = 2` (double well).
3. **Field quantization equivalences and `ℂ` witnesses**: Exact vanishing equivalences for the
   `(0, 1)` entry of `N = 1` and `N = 2` chains over any field `K` (yielding `d₀² + 1 = 0` for
   `N = 1` and `(d₀² + 1)(d₂² + 1) + d₀² d₁² d₂² = 0` vs `(d₀² + 1)(d₂² + 1) + d₁² = 0` for
   `N = 2`), plus `Complex.I` specializations and non-vacuity witnesses on `ℂ`.

## Main declarations

* `ODE.airyStokesPlus`, `ODE.airyStokesMinus`, `ODE.airyBranchCut`, `ODE.stokesNormMat`,
  `ODE.det_airyStokesPlus`, `ODE.det_airyStokesMinus`, `ODE.det_airyBranchCut`,
  `ODE.det_stokesNormMat`, `ODE.det_stokesNormMat_of_mul_eq_one`.
* `ODE.airyStokesPlus_mul_airyStokesMinus_mul_airyStokesPlus`,
  `ODE.airyStokesMinus_mul_airyStokesPlus_mul_airyStokesMinus`,
  `ODE.airyBranchCut_mul_self`, `ODE.airyBranchCut_mul_stokesNormMat`, `ODE.stokesNormMat_mul`.
* `ODE.stokesBarrierStepPlus`, `ODE.stokesBarrierStepMinus`,
  `ODE.det_stokesBarrierStepPlus_of_mul_eq_one`, `ODE.det_stokesBarrierStepMinus_of_mul_eq_one`,
  `ODE.stokesChainPlus`, `ODE.stokesChainMinus`, `ODE.det_stokesChainPlus`,
  `ODE.det_stokesChainMinus`, `ODE.stokesChainPlus_one`, `ODE.stokesChainPlus_two`,
  `ODE.stokesChainMinus_two`.
* `ODE.stokesInvPairs`, `ODE.stokesChainPlus_one_zero_one_eq_zero_iff`,
  `ODE.stokesChainPlus_two_zero_one_eq_zero_iff`, `ODE.stokesChainMinus_two_zero_one_eq_zero_iff`,
  `ODE.stokesMonodromy_complex_witness`.

## References

* Syo Kamata, Tatsuhiro Misumi, Naohisa Sueishi, Mithat Ünsal, *Exact-WKB analysis for SUSY and
  quantum deformed potentials: Quantum mechanics with Grassmann fields and Wess-Zumino terms*,
  arXiv:2111.05922 (2021) (source licensed under CC BY 4.0).
-/

public section

namespace ODE

/-! ### 1. Core Airy Stokes, Branch-Cut, and Normalization Matrices -/

section CoreMatrices

variable {R : Type*} [CommRing R]

/-- Upper-triangular Airy Stokes connection matrix `[[1, i], [0, 1]]`. -/
def airyStokesPlus (i : R) : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of fun r c ↦ if r = 0 then (if c = 0 then 1 else i) else (if c = 0 then 0 else 1)

/-- Lower-triangular Airy Stokes connection matrix `[[1, 0], [i, 1]]`. -/
def airyStokesMinus (i : R) : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of fun r c ↦ if r = 0 then (if c = 0 then 1 else 0) else (if c = 0 then i else 1)

/-- Branch-cut monodromy matrix `[[0, -i], [-i, 0]]`. -/
def airyBranchCut (i : R) : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of fun r c ↦ if r = c then 0 else -i

/-- Diagonal WKB normalization transport matrix `[[d, 0], [0, dInv]]`. -/
def stokesNormMat (d dInv : R) : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of fun r c ↦ if r = 0 then (if c = 0 then d else 0) else (if c = 0 then 0 else dInv)

/-- Explicit defining formula for `ODE.airyStokesPlus`. -/
theorem airyStokesPlus_def (i : R) :
    airyStokesPlus i =
      Matrix.of fun r c : Fin 2 ↦
        if r = 0 then (if c = 0 then 1 else i) else (if c = 0 then 0 else 1) := by
  rfl

/-- Entry evaluation of `ODE.airyStokesPlus`. -/
@[simp, grind =]
theorem airyStokesPlus_apply (i : R) (r c : Fin 2) :
    airyStokesPlus i r c =
      if r = 0 then (if c = 0 then 1 else i) else (if c = 0 then 0 else 1) := by
  rfl

/-- Explicit defining formula for `ODE.airyStokesMinus`. -/
theorem airyStokesMinus_def (i : R) :
    airyStokesMinus i =
      Matrix.of fun r c : Fin 2 ↦
        if r = 0 then (if c = 0 then 1 else 0) else (if c = 0 then i else 1) := by
  rfl

/-- Entry evaluation of `ODE.airyStokesMinus`. -/
@[simp, grind =]
theorem airyStokesMinus_apply (i : R) (r c : Fin 2) :
    airyStokesMinus i r c =
      if r = 0 then (if c = 0 then 1 else 0) else (if c = 0 then i else 1) := by
  rfl

/-- Explicit defining formula for `ODE.airyBranchCut`. -/
theorem airyBranchCut_def (i : R) :
    airyBranchCut i = Matrix.of fun r c : Fin 2 ↦ if r = c then 0 else -i := by
  rfl

/-- Entry evaluation of `ODE.airyBranchCut`. -/
@[simp, grind =]
theorem airyBranchCut_apply (i : R) (r c : Fin 2) :
    airyBranchCut i r c = if r = c then 0 else -i := by
  rfl

/-- Explicit defining formula for `ODE.stokesNormMat`. -/
theorem stokesNormMat_def (d dInv : R) :
    stokesNormMat d dInv =
      Matrix.of fun r c : Fin 2 ↦
        if r = 0 then (if c = 0 then d else 0) else (if c = 0 then 0 else dInv) := by
  rfl

/-- Entry evaluation of `ODE.stokesNormMat`. -/
@[simp, grind =]
theorem stokesNormMat_apply (d dInv : R) (r c : Fin 2) :
    stokesNormMat d dInv r c =
      if r = 0 then (if c = 0 then d else 0) else (if c = 0 then 0 else dInv) := by
  rfl

omit [CommRing R] in
private theorem matrix_fin_two_ext {A B : Matrix (Fin 2) (Fin 2) R}
    (h00 : A 0 0 = B 0 0) (h01 : A 0 1 = B 0 1)
    (h10 : A 1 0 = B 1 0) (h11 : A 1 1 = B 1 1) : A = B := by
  ext r c
  fin_cases r <;> fin_cases c <;> assumption

private theorem matrix_fin_two_mul_apply (A B : Matrix (Fin 2) (Fin 2) R) (r c : Fin 2) :
    (A * B) r c = A r 0 * B 0 c + A r 1 * B 1 c := by
  simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Determinant of `ODE.airyStokesPlus` is `1`. -/
@[simp]
theorem det_airyStokesPlus (i : R) : (airyStokesPlus i).det = 1 := by
  rw [Matrix.det_fin_two]
  simp

/-- Determinant of `ODE.airyStokesMinus` is `1`. -/
@[simp]
theorem det_airyStokesMinus (i : R) : (airyStokesMinus i).det = 1 := by
  rw [Matrix.det_fin_two]
  simp

/-- Determinant of `ODE.airyBranchCut` is `1` whenever `i ^ 2 = -1`. -/
theorem det_airyBranchCut {i : R} (hi : i ^ 2 = -1) : (airyBranchCut i).det = 1 := by
  rw [Matrix.det_fin_two]
  simp only [airyBranchCut_apply, ↓reduceIte, Fin.isValue, zero_ne_one, one_ne_zero]
  calc
    0 * 0 - -i * -i = -(i ^ 2) := by ring
    _ = 1 := by rw [hi, neg_neg]

/-- Determinant of `ODE.stokesNormMat` equals `d * dInv`. -/
theorem det_stokesNormMat (d dInv : R) : (stokesNormMat d dInv).det = d * dInv := by
  rw [Matrix.det_fin_two]
  simp

/-- Determinant of `ODE.stokesNormMat` is `1` when `d * dInv = 1`. -/
theorem det_stokesNormMat_of_mul_eq_one {d dInv : R} (hd : d * dInv = 1) :
    (stokesNormMat d dInv).det = 1 := by
  rw [det_stokesNormMat, hd]

/-- Right inverse relation `M₊(i) * M₊(-i) = 1`. -/
theorem airyStokesPlus_mul_neg (i : R) : airyStokesPlus i * airyStokesPlus (-i) = 1 := by
  apply matrix_fin_two_ext <;> simp [matrix_fin_two_mul_apply]

/-- Left inverse relation `M₊(-i) * M₊(i) = 1`. -/
theorem airyStokesPlus_neg_mul (i : R) : airyStokesPlus (-i) * airyStokesPlus i = 1 := by
  apply matrix_fin_two_ext <;> simp [matrix_fin_two_mul_apply]

/-- Right inverse relation `M₋(i) * M₋(-i) = 1`. -/
theorem airyStokesMinus_mul_neg (i : R) : airyStokesMinus i * airyStokesMinus (-i) = 1 := by
  apply matrix_fin_two_ext <;> simp [matrix_fin_two_mul_apply]

/-- Left inverse relation `M₋(-i) * M₋(i) = 1`. -/
theorem airyStokesMinus_neg_mul (i : R) : airyStokesMinus (-i) * airyStokesMinus i = 1 := by
  apply matrix_fin_two_ext <;> simp [matrix_fin_two_mul_apply]

/-- Fundamental Airy Stokes identity `M₊ * M₋ * M₊ = -T` when `i ^ 2 = -1`. -/
theorem airyStokesPlus_mul_airyStokesMinus_mul_airyStokesPlus {i : R} (hi : i ^ 2 = -1) :
    airyStokesPlus i * airyStokesMinus i * airyStokesPlus i = -airyBranchCut i := by
  have hi3 : i ^ 3 = -i := calc
    i ^ 3 = i ^ 2 * i := by ring
    _ = -i := by rw [hi]; ring
  apply matrix_fin_two_ext <;>
    simp only [matrix_fin_two_mul_apply, Fin.isValue, airyStokesPlus_apply,
      airyStokesMinus_apply, airyBranchCut_apply, Matrix.neg_apply, zero_ne_one, one_ne_zero,
      ↓reduceIte, mul_one, one_mul, mul_zero, add_zero, zero_add, neg_zero, neg_neg]
  all_goals (ring_nf; simp only [hi, hi3])
  all_goals ring

/-- Dual Airy Stokes identity `M₋ * M₊ * M₋ = -T` when `i ^ 2 = -1`. -/
theorem airyStokesMinus_mul_airyStokesPlus_mul_airyStokesMinus {i : R} (hi : i ^ 2 = -1) :
    airyStokesMinus i * airyStokesPlus i * airyStokesMinus i = -airyBranchCut i := by
  have hi3 : i ^ 3 = -i := calc
    i ^ 3 = i ^ 2 * i := by ring
    _ = -i := by rw [hi]; ring
  apply matrix_fin_two_ext <;>
    simp only [matrix_fin_two_mul_apply, Fin.isValue, airyStokesPlus_apply,
      airyStokesMinus_apply, airyBranchCut_apply, Matrix.neg_apply, zero_ne_one, one_ne_zero,
      ↓reduceIte, mul_one, one_mul, mul_zero, add_zero, zero_add, neg_zero, neg_neg]
  all_goals (ring_nf; simp only [hi, hi3])
  all_goals ring

/-- Branch-cut involution `T * T = -1` when `i ^ 2 = -1`. -/
theorem airyBranchCut_mul_self {i : R} (hi : i ^ 2 = -1) :
    airyBranchCut i * airyBranchCut i = -1 := by
  apply matrix_fin_two_ext <;>
    simp only [matrix_fin_two_mul_apply, Fin.isValue, airyBranchCut_apply, Matrix.neg_apply,
      Matrix.one_apply_eq, Matrix.one_apply_ne, zero_ne_one, one_ne_zero, ne_eq,
      not_false_eq_true, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, neg_zero]
  all_goals (ring_nf; simp only [hi])

/-- Branch-cut intertwining identity `T * N(d, dInv) = N(dInv, d) * T`. -/
theorem airyBranchCut_mul_stokesNormMat (i d dInv : R) :
    airyBranchCut i * stokesNormMat d dInv = stokesNormMat dInv d * airyBranchCut i := by
  apply matrix_fin_two_ext <;> simp [matrix_fin_two_mul_apply] <;> ring

/-- Normalization identity `N(1, 1) = 1`. -/
@[simp]
theorem stokesNormMat_one : stokesNormMat (1 : R) 1 = 1 := by
  apply matrix_fin_two_ext <;> simp

/-- Multiplicativity of normalization transport matrices:
`N(d₁, d₁Inv) * N(d₂, d₂Inv) = N(d₁ * d₂, d₁Inv * d₂Inv)`. -/
theorem stokesNormMat_mul (d₁ d₁Inv d₂ d₂Inv : R) :
    stokesNormMat d₁ d₁Inv * stokesNormMat d₂ d₂Inv =
      stokesNormMat (d₁ * d₂) (d₁Inv * d₂Inv) := by
  apply matrix_fin_two_ext <;> simp [matrix_fin_two_mul_apply]

/-- Branch-cut intertwining `T * M₋ = M₊ * T`. -/
theorem airyBranchCut_mul_airyStokesMinus (i : R) :
    airyBranchCut i * airyStokesMinus i = airyStokesPlus i * airyBranchCut i := by
  apply matrix_fin_two_ext <;> simp [matrix_fin_two_mul_apply]

/-- Branch-cut intertwining `T * M₊ = M₋ * T`. -/
theorem airyBranchCut_mul_airyStokesPlus (i : R) :
    airyBranchCut i * airyStokesPlus i = airyStokesMinus i * airyBranchCut i := by
  apply matrix_fin_two_ext <;> simp [matrix_fin_two_mul_apply]

end CoreMatrices

/-! ### 2. Barrier Transfer Steps and General `N`-Well Monodromy Chains -/

section BarrierAndChain

variable {R : Type*} [CommRing R]

/-- Right-factor of the `+`-resolution barrier transfer step (omitting the leading `M₊`):
`N(dB, dBInv) * T * M₋ * M₊ * N(dA, dAInv) * M₊`. -/
def stokesStepPlus (i dB dBInv dA dAInv : R) : Matrix (Fin 2) (Fin 2) R :=
  stokesNormMat dB dBInv * airyBranchCut i * airyStokesMinus i * airyStokesPlus i *
    stokesNormMat dA dAInv * airyStokesPlus i

/-- Right-factor of the `-`-resolution barrier transfer step (omitting the leading `M₊`):
`M₋ * N(dB, dBInv) * T * M₊ * N(dA, dAInv) * M₊`. -/
def stokesStepMinus (i dB dBInv dA dAInv : R) : Matrix (Fin 2) (Fin 2) R :=
  airyStokesMinus i * stokesNormMat dB dBInv * airyBranchCut i * airyStokesPlus i *
    stokesNormMat dA dAInv * airyStokesPlus i

/-- Full `+`-resolution barrier transfer step
`M₊ * N(dB, dBInv) * T * M₋ * M₊ * N(dA, dAInv) * M₊`. -/
def stokesBarrierStepPlus (i dB dBInv dA dAInv : R) : Matrix (Fin 2) (Fin 2) R :=
  airyStokesPlus i * stokesNormMat dB dBInv * airyBranchCut i * airyStokesMinus i *
    airyStokesPlus i * stokesNormMat dA dAInv * airyStokesPlus i

/-- Full `-`-resolution barrier transfer step
`M₊ * M₋ * N(dB, dBInv) * T * M₊ * N(dA, dAInv) * M₊`. -/
def stokesBarrierStepMinus (i dB dBInv dA dAInv : R) : Matrix (Fin 2) (Fin 2) R :=
  airyStokesPlus i * airyStokesMinus i * stokesNormMat dB dBInv * airyBranchCut i *
    airyStokesPlus i * stokesNormMat dA dAInv * airyStokesPlus i

/-- Unfolding of `ODE.stokesStepPlus`. -/
theorem stokesStepPlus_def (i dB dBInv dA dAInv : R) :
    stokesStepPlus i dB dBInv dA dAInv =
      stokesNormMat dB dBInv * airyBranchCut i * airyStokesMinus i * airyStokesPlus i *
        stokesNormMat dA dAInv * airyStokesPlus i := by
  rfl

/-- Unfolding of `ODE.stokesStepMinus`. -/
theorem stokesStepMinus_def (i dB dBInv dA dAInv : R) :
    stokesStepMinus i dB dBInv dA dAInv =
      airyStokesMinus i * stokesNormMat dB dBInv * airyBranchCut i * airyStokesPlus i *
        stokesNormMat dA dAInv * airyStokesPlus i := by
  rfl

/-- Unfolding of `ODE.stokesBarrierStepPlus`. -/
theorem stokesBarrierStepPlus_def (i dB dBInv dA dAInv : R) :
    stokesBarrierStepPlus i dB dBInv dA dAInv =
      airyStokesPlus i * stokesNormMat dB dBInv * airyBranchCut i * airyStokesMinus i *
        airyStokesPlus i * stokesNormMat dA dAInv * airyStokesPlus i := by
  rfl

/-- Unfolding of `ODE.stokesBarrierStepMinus`. -/
theorem stokesBarrierStepMinus_def (i dB dBInv dA dAInv : R) :
    stokesBarrierStepMinus i dB dBInv dA dAInv =
      airyStokesPlus i * airyStokesMinus i * stokesNormMat dB dBInv * airyBranchCut i *
        airyStokesPlus i * stokesNormMat dA dAInv * airyStokesPlus i := by
  rfl

/-- Factorization `stokesBarrierStepPlus = M₊ * stokesStepPlus`. -/
theorem stokesBarrierStepPlus_eq_mul (i dB dBInv dA dAInv : R) :
    stokesBarrierStepPlus i dB dBInv dA dAInv =
      airyStokesPlus i * stokesStepPlus i dB dBInv dA dAInv := by
  rw [stokesBarrierStepPlus_def, stokesStepPlus_def]
  simp only [mul_assoc]

/-- Factorization `stokesBarrierStepMinus = M₊ * stokesStepMinus`. -/
theorem stokesBarrierStepMinus_eq_mul (i dB dBInv dA dAInv : R) :
    stokesBarrierStepMinus i dB dBInv dA dAInv =
      airyStokesPlus i * stokesStepMinus i dB dBInv dA dAInv := by
  rw [stokesBarrierStepMinus_def, stokesStepMinus_def]
  simp only [mul_assoc]

/-- Determinant of `ODE.stokesStepPlus` equals `(dB * dBInv) * (dA * dAInv)` when `i ^ 2 = -1`. -/
theorem det_stokesStepPlus {i : R} (hi : i ^ 2 = -1) (dB dBInv dA dAInv : R) :
    (stokesStepPlus i dB dBInv dA dAInv).det = (dB * dBInv) * (dA * dAInv) := by
  rw [stokesStepPlus_def]
  simp only [Matrix.det_mul, det_stokesNormMat, det_airyBranchCut hi, det_airyStokesMinus,
    det_airyStokesPlus, mul_one]

/-- Determinant of `ODE.stokesStepMinus` equals `(dB * dBInv) * (dA * dAInv)` when
`i ^ 2 = -1`. -/
theorem det_stokesStepMinus {i : R} (hi : i ^ 2 = -1) (dB dBInv dA dAInv : R) :
    (stokesStepMinus i dB dBInv dA dAInv).det = (dB * dBInv) * (dA * dAInv) := by
  rw [stokesStepMinus_def]
  simp only [Matrix.det_mul, det_stokesNormMat, det_airyBranchCut hi, det_airyStokesMinus,
    det_airyStokesPlus, one_mul, mul_one]

/-- Determinant of `ODE.stokesBarrierStepPlus` equals `(dB * dBInv) * (dA * dAInv)` when
`i ^ 2 = -1`. -/
theorem det_stokesBarrierStepPlus {i : R} (hi : i ^ 2 = -1) (dB dBInv dA dAInv : R) :
    (stokesBarrierStepPlus i dB dBInv dA dAInv).det = (dB * dBInv) * (dA * dAInv) := by
  rw [stokesBarrierStepPlus_eq_mul, Matrix.det_mul, det_airyStokesPlus, one_mul,
    det_stokesStepPlus hi]

/-- Determinant of `ODE.stokesBarrierStepMinus` equals `(dB * dBInv) * (dA * dAInv)` when
`i ^ 2 = -1`. -/
theorem det_stokesBarrierStepMinus {i : R} (hi : i ^ 2 = -1) (dB dBInv dA dAInv : R) :
    (stokesBarrierStepMinus i dB dBInv dA dAInv).det = (dB * dBInv) * (dA * dAInv) := by
  rw [stokesBarrierStepMinus_eq_mul, Matrix.det_mul, det_airyStokesPlus, one_mul,
    det_stokesStepMinus hi]

/-- Unit determinant of `ODE.stokesBarrierStepPlus` when `dB * dBInv = 1` and `dA * dAInv = 1`. -/
theorem det_stokesBarrierStepPlus_of_mul_eq_one {i : R} (hi : i ^ 2 = -1)
    {dB dBInv dA dAInv : R} (hB : dB * dBInv = 1) (hA : dA * dAInv = 1) :
    (stokesBarrierStepPlus i dB dBInv dA dAInv).det = 1 := by
  rw [det_stokesBarrierStepPlus hi, hB, hA, mul_one]

/-- Unit determinant of `ODE.stokesBarrierStepMinus` when `dB * dBInv = 1` and
`dA * dAInv = 1`. -/
theorem det_stokesBarrierStepMinus_of_mul_eq_one {i : R} (hi : i ^ 2 = -1)
    {dB dBInv dA dAInv : R} (hB : dB * dBInv = 1) (hA : dA * dAInv = 1) :
    (stokesBarrierStepMinus i dB dBInv dA dAInv).det = 1 := by
  rw [det_stokesBarrierStepMinus hi, hB, hA, mul_one]

private theorem pow_three_of_sq_eq_neg_one {i : R} (hi : i ^ 2 = -1) : i ^ 3 = -i := by
  calc
    i ^ 3 = i ^ 2 * i := by ring
    _ = -i := by rw [hi]; ring

private theorem airyBranchCut_mul_stokesMinus_mul_stokesPlus {i : R} (hi : i ^ 2 = -1) :
    airyBranchCut i * airyStokesMinus i * airyStokesPlus i = airyStokesMinus (-i) := by
  have hi3 : i ^ 3 = -i := pow_three_of_sq_eq_neg_one hi
  apply matrix_fin_two_ext <;>
    simp only [matrix_fin_two_mul_apply, Fin.isValue, airyBranchCut_apply, airyStokesMinus_apply,
      airyStokesPlus_apply, zero_ne_one, one_ne_zero, ↓reduceIte, mul_one, mul_zero,
      zero_mul, add_zero, zero_add]
  all_goals ring_nf
  all_goals simp only [hi, hi3]
  all_goals ring

/-- Explicit `2 × 2` entry formula for `ODE.stokesBarrierStepPlus` when `i ^ 2 = -1`. -/
theorem stokesBarrierStepPlus_eq_of {i : R} (hi : i ^ 2 = -1) (dB dBInv dA dAInv : R) :
    stokesBarrierStepPlus i dB dBInv dA dAInv = Matrix.of fun r c : Fin 2 ↦
      if r = 0 then
        (if c = 0 then (dB + dBInv) * dA else i * ((dB + dBInv) * dA + dBInv * dAInv))
      else
        (if c = 0 then -i * dBInv * dA else dBInv * (dA + dAInv)) := by
  have hi3 : i ^ 3 = -i := pow_three_of_sq_eq_neg_one hi
  rw [stokesBarrierStepPlus_def]
  have hmid :
      airyStokesPlus i * stokesNormMat dB dBInv * airyBranchCut i * airyStokesMinus i *
          airyStokesPlus i =
        airyStokesPlus i * stokesNormMat dB dBInv *
          (airyBranchCut i * airyStokesMinus i * airyStokesPlus i) := by
    simp only [mul_assoc]
  rw [hmid, airyBranchCut_mul_stokesMinus_mul_stokesPlus hi]
  apply matrix_fin_two_ext <;> simp [matrix_fin_two_mul_apply]
  all_goals ring_nf
  all_goals simp only [hi, hi3]
  all_goals ring

/-- Explicit `2 × 2` entry formula for `ODE.stokesBarrierStepMinus` when `i ^ 2 = -1`. -/
theorem stokesBarrierStepMinus_eq_of {i : R} (hi : i ^ 2 = -1) (dB dBInv dA dAInv : R) :
    stokesBarrierStepMinus i dB dBInv dA dAInv = Matrix.of fun r c : Fin 2 ↦
      if r = 0 then
        (if c = 0 then dBInv * dA else i * dBInv * (dA + dAInv))
      else
        (if c = 0 then -i * dBInv * dA else dBInv * dA + (dB + dBInv) * dAInv) := by
  have hi3 : i ^ 3 = -i := pow_three_of_sq_eq_neg_one hi
  rw [stokesBarrierStepMinus_def]
  apply matrix_fin_two_ext <;> simp [matrix_fin_two_mul_apply]
  all_goals ring_nf
  all_goals simp only [hi, hi3]
  all_goals ring

/-- Core `+`-resolution chain (without final return normalization `N(d_{2N-1})`) for `m + 1`
wells with transport pairs `d : Fin (2 * (m + 1)) → R × R`. -/
def stokesChainPlusCore (i : R) :
    (m : ℕ) → (Fin (2 * (m + 1)) → R × R) → Matrix (Fin 2) (Fin 2) R
  | 0, d => airyStokesPlus i * stokesNormMat (d 0).1 (d 0).2 * airyStokesPlus i
  | m + 1, d =>
    stokesChainPlusCore i m (fun j ↦ d ⟨j.val, by omega⟩) *
      stokesStepPlus i (d ⟨2 * m + 1, by omega⟩).1 (d ⟨2 * m + 1, by omega⟩).2
        (d ⟨2 * m + 2, by omega⟩).1 (d ⟨2 * m + 2, by omega⟩).2

/-- Core `-`-resolution chain (without final return normalization `N(d_{2N-1})`) for `m + 1`
wells with transport pairs `d : Fin (2 * (m + 1)) → R × R`. -/
def stokesChainMinusCore (i : R) :
    (m : ℕ) → (Fin (2 * (m + 1)) → R × R) → Matrix (Fin 2) (Fin 2) R
  | 0, d => airyStokesPlus i * stokesNormMat (d 0).1 (d 0).2 * airyStokesPlus i
  | m + 1, d =>
    stokesChainMinusCore i m (fun j ↦ d ⟨j.val, by omega⟩) *
      stokesStepMinus i (d ⟨2 * m + 1, by omega⟩).1 (d ⟨2 * m + 1, by omega⟩).2
        (d ⟨2 * m + 2, by omega⟩).1 (d ⟨2 * m + 2, by omega⟩).2

/-- General `N`-well `+`-resolution Stokes monodromy transfer matrix for `N : ℕ` wells with
turning-point transport pairs `d : Fin (2 * N) → R × R` (`1` when `N = 0`). -/
def stokesChainPlus (i : R) : (N : ℕ) → (Fin (2 * N) → R × R) → Matrix (Fin 2) (Fin 2) R
  | 0, _ => 1
  | m + 1, d =>
    stokesChainPlusCore i m d *
      stokesNormMat (d ⟨2 * m + 1, by omega⟩).1 (d ⟨2 * m + 1, by omega⟩).2

/-- General `N`-well `-`-resolution Stokes monodromy transfer matrix for `N : ℕ` wells with
turning-point transport pairs `d : Fin (2 * N) → R × R` (`1` when `N = 0`). -/
def stokesChainMinus (i : R) : (N : ℕ) → (Fin (2 * N) → R × R) → Matrix (Fin 2) (Fin 2) R
  | 0, _ => 1
  | m + 1, d =>
    stokesChainMinusCore i m d *
      stokesNormMat (d ⟨2 * m + 1, by omega⟩).1 (d ⟨2 * m + 1, by omega⟩).2

/-- Zero-well identity for `ODE.stokesChainPlus`. -/
@[simp]
theorem stokesChainPlus_zero (i : R) (d : Fin (2 * 0) → R × R) :
    stokesChainPlus i 0 d = 1 := by
  rfl

/-- Zero-well identity for `ODE.stokesChainMinus`. -/
@[simp]
theorem stokesChainMinus_zero (i : R) (d : Fin (2 * 0) → R × R) :
    stokesChainMinus i 0 d = 1 := by
  rfl

private theorem det_stokesChainPlusCore {i : R} (hi : i ^ 2 = -1) :
    ∀ (m : ℕ) (d : Fin (2 * (m + 1)) → R × R),
      (∀ j, (d j).1 * (d j).2 = 1) → (stokesChainPlusCore i m d).det = 1
  | 0, d, hd => by
    rw [stokesChainPlusCore]
    simp only [Matrix.det_mul, det_airyStokesPlus, det_stokesNormMat, hd 0, mul_one]
  | m + 1, d, hd => by
    rw [stokesChainPlusCore, Matrix.det_mul]
    have hcore := det_stokesChainPlusCore hi m (fun j ↦ d ⟨j.val, by omega⟩) (fun j ↦ hd _)
    have hstep := det_stokesStepPlus hi (d ⟨2 * m + 1, by omega⟩).1 (d ⟨2 * m + 1, by omega⟩).2
      (d ⟨2 * m + 2, by omega⟩).1 (d ⟨2 * m + 2, by omega⟩).2
    rw [hd ⟨2 * m + 1, by omega⟩, hd ⟨2 * m + 2, by omega⟩, mul_one] at hstep
    rw [hcore, hstep, mul_one]

private theorem det_stokesChainMinusCore {i : R} (hi : i ^ 2 = -1) :
    ∀ (m : ℕ) (d : Fin (2 * (m + 1)) → R × R),
      (∀ j, (d j).1 * (d j).2 = 1) → (stokesChainMinusCore i m d).det = 1
  | 0, d, hd => by
    rw [stokesChainMinusCore]
    simp only [Matrix.det_mul, det_airyStokesPlus, det_stokesNormMat, hd 0, mul_one]
  | m + 1, d, hd => by
    rw [stokesChainMinusCore, Matrix.det_mul]
    have hcore := det_stokesChainMinusCore hi m (fun j ↦ d ⟨j.val, by omega⟩) (fun j ↦ hd _)
    have hstep := det_stokesStepMinus hi (d ⟨2 * m + 1, by omega⟩).1 (d ⟨2 * m + 1, by omega⟩).2
      (d ⟨2 * m + 2, by omega⟩).1 (d ⟨2 * m + 2, by omega⟩).2
    rw [hd ⟨2 * m + 1, by omega⟩, hd ⟨2 * m + 2, by omega⟩, mul_one] at hstep
    rw [hcore, hstep, mul_one]

/-- Unit determinant of the `N`-well `+`-resolution Stokes monodromy chain for all `N : ℕ`
whenever `i ^ 2 = -1` and `(d j).1 * (d j).2 = 1` for every transport pair. -/
theorem det_stokesChainPlus {i : R} (hi : i ^ 2 = -1) (N : ℕ) (d : Fin (2 * N) → R × R)
    (hd : ∀ j, (d j).1 * (d j).2 = 1) :
    (stokesChainPlus i N d).det = 1 := by
  cases N with
  | zero => simp
  | succ m =>
    rw [stokesChainPlus, Matrix.det_mul, det_stokesChainPlusCore hi m d hd, det_stokesNormMat,
      hd ⟨2 * m + 1, by omega⟩, one_mul]

/-- Unit determinant of the `N`-well `-`-resolution Stokes monodromy chain for all `N : ℕ`
whenever `i ^ 2 = -1` and `(d j).1 * (d j).2 = 1` for every transport pair. -/
theorem det_stokesChainMinus {i : R} (hi : i ^ 2 = -1) (N : ℕ) (d : Fin (2 * N) → R × R)
    (hd : ∀ j, (d j).1 * (d j).2 = 1) :
    (stokesChainMinus i N d).det = 1 := by
  cases N with
  | zero => simp
  | succ m =>
    rw [stokesChainMinus, Matrix.det_mul, det_stokesChainMinusCore hi m d hd, det_stokesNormMat,
      hd ⟨2 * m + 1, by omega⟩, one_mul]

/-- Single-well (`N = 1`) explicit matrix factorization `M₊ N₀ M₊ N₁` for `stokesChainPlus`. -/
theorem stokesChainPlus_one (i : R) (d : Fin (2 * 1) → R × R) :
    stokesChainPlus i 1 d =
      airyStokesPlus i * stokesNormMat (d 0).1 (d 0).2 *
        airyStokesPlus i * stokesNormMat (d 1).1 (d 1).2 := by
  rfl

/-- Single-well (`N = 1`) explicit matrix factorization `M₊ N₀ M₊ N₁` for `stokesChainMinus`. -/
theorem stokesChainMinus_one (i : R) (d : Fin (2 * 1) → R × R) :
    stokesChainMinus i 1 d =
      airyStokesPlus i * stokesNormMat (d 0).1 (d 0).2 *
        airyStokesPlus i * stokesNormMat (d 1).1 (d 1).2 := by
  rfl

/-- Explicit `2 × 2` entry formula for the single-well (`N = 1`) monodromy matrix; its `(0, 1)`
entry is `i * ((d 0).1 + (d 0).2) * (d 1).2`. -/
theorem stokesChainPlus_one_eq_of (i : R) (d : Fin (2 * 1) → R × R) :
    stokesChainPlus i 1 d = Matrix.of fun r c : Fin 2 ↦
      if r = 0 then
        (if c = 0 then (d 0).1 * (d 1).1 else i * ((d 0).1 + (d 0).2) * (d 1).2)
      else
        (if c = 0 then 0 else (d 0).2 * (d 1).2) := by
  rw [stokesChainPlus_one]
  apply matrix_fin_two_ext <;> simp [matrix_fin_two_mul_apply]
  ring

/-- Explicit `(0, 1)` entry formula for the single-well (`N = 1`) monodromy matrix:
`i * ((d 0).1 + (d 0).2) * (d 1).2`. -/
theorem stokesChainPlus_one_zero_one (i : R) (d : Fin (2 * 1) → R × R) :
    stokesChainPlus i 1 d 0 1 = i * ((d 0).1 + (d 0).2) * (d 1).2 := by
  rw [stokesChainPlus_one_eq_of]; simp

/-- Double-well (`N = 2`) explicit factorization in terms of `ODE.stokesBarrierStepPlus`:
`M₊ N₀ * stokesBarrierStepPlus i d₁ d₁⁻¹ d₂ d₂⁻¹ * N₃`. -/
theorem stokesChainPlus_two (i : R) (d : Fin (2 * 2) → R × R) :
    stokesChainPlus i 2 d =
      airyStokesPlus i * stokesNormMat (d 0).1 (d 0).2 *
        stokesBarrierStepPlus i (d 1).1 (d 1).2 (d 2).1 (d 2).2 *
        stokesNormMat (d 3).1 (d 3).2 := by
  rw [stokesChainPlus, stokesChainPlusCore, stokesChainPlusCore,
    stokesBarrierStepPlus_eq_mul]
  have hd0 : (⟨(0 : Fin 2).val, by omega⟩ : Fin 4) = 0 := rfl
  simp only [hd0, Nat.mul_zero, Nat.zero_add, mul_assoc]
  rfl

/-- Double-well (`N = 2`) explicit factorization in terms of `ODE.stokesBarrierStepMinus`:
`M₊ N₀ * stokesBarrierStepMinus i d₁ d₁⁻¹ d₂ d₂⁻¹ * N₃`. -/
theorem stokesChainMinus_two (i : R) (d : Fin (2 * 2) → R × R) :
    stokesChainMinus i 2 d =
      airyStokesPlus i * stokesNormMat (d 0).1 (d 0).2 *
        stokesBarrierStepMinus i (d 1).1 (d 1).2 (d 2).1 (d 2).2 *
        stokesNormMat (d 3).1 (d 3).2 := by
  rw [stokesChainMinus, stokesChainMinusCore, stokesChainMinusCore,
    stokesBarrierStepMinus_eq_mul]
  have hd0 : (⟨(0 : Fin 2).val, by omega⟩ : Fin 4) = 0 := rfl
  simp only [hd0, Nat.mul_zero, Nat.zero_add, mul_assoc]
  rfl

/-- Explicit `2 × 2` entry formula for the double-well (`N = 2`) `+`-resolution monodromy matrix
when `i ^ 2 = -1`. -/
theorem stokesChainPlus_two_eq_of {i : R} (hi : i ^ 2 = -1) (d : Fin (2 * 2) → R × R) :
    stokesChainPlus i 2 d = Matrix.of fun r c : Fin 2 ↦
      if r = 0 then
        if c = 0 then
          ((d 0).1 * (d 1).1 + ((d 0).1 + (d 0).2) * (d 1).2) * (d 2).1 * (d 3).1
        else
          i * (((d 0).1 + (d 0).2) * ((d 2).1 + (d 2).2) * (d 1).2 +
            (d 0).1 * (d 2).1 * (d 1).1) * (d 3).2
      else
        if c = 0 then
          -i * (d 0).2 * (d 1).2 * (d 2).1 * (d 3).1
        else
          (d 0).2 * (d 1).2 * ((d 2).1 + (d 2).2) * (d 3).2 := by
  rw [stokesChainPlus_two, stokesBarrierStepPlus_eq_of hi]
  apply matrix_fin_two_ext <;> simp [matrix_fin_two_mul_apply]
  all_goals ring_nf
  simp only [hi]
  ring

/-- Explicit `2 × 2` entry formula for the double-well (`N = 2`) `-`-resolution monodromy matrix
when `i ^ 2 = -1`. -/
theorem stokesChainMinus_two_eq_of {i : R} (hi : i ^ 2 = -1) (d : Fin (2 * 2) → R × R) :
    stokesChainMinus i 2 d = Matrix.of fun r c : Fin 2 ↦
      if r = 0 then
        if c = 0 then
          ((d 0).1 + (d 0).2) * (d 1).2 * (d 2).1 * (d 3).1
        else
          i * (((d 0).1 + (d 0).2) * ((d 2).1 + (d 2).2) * (d 1).2 +
            (d 0).2 * (d 2).2 * (d 1).1) * (d 3).2
      else
        if c = 0 then
          -i * (d 0).2 * (d 1).2 * (d 2).1 * (d 3).1
        else
          ((d 0).2 * (d 1).2 * (d 2).1 +
            (d 0).2 * ((d 1).1 + (d 1).2) * (d 2).2) * (d 3).2 := by
  rw [stokesChainMinus_two, stokesBarrierStepMinus_eq_of hi]
  apply matrix_fin_two_ext <;> simp [matrix_fin_two_mul_apply]
  all_goals ring_nf
  simp only [hi]
  ring

end BarrierAndChain

/-! ### 3. Field Quantization Equivalences and Complex Specializations -/

section FieldAndComplex

/-- Canonical transport-pair builder `(d j, (d j)⁻¹)` over any field `K`. -/
def stokesInvPairs {K : Type*} [Field K] {N : ℕ} (d : Fin (2 * N) → K) :
    Fin (2 * N) → K × K :=
  fun j ↦ (d j, (d j)⁻¹)

/-- Explicit defining formula for `ODE.stokesInvPairs`. -/
theorem stokesInvPairs_def {K : Type*} [Field K] {N : ℕ} (d : Fin (2 * N) → K) :
    stokesInvPairs d = fun j ↦ (d j, (d j)⁻¹) := by
  rfl

/-- Evaluation of `ODE.stokesInvPairs`. -/
@[simp, grind =]
theorem stokesInvPairs_apply {K : Type*} [Field K] {N : ℕ} (d : Fin (2 * N) → K)
    (j : Fin (2 * N)) :
    stokesInvPairs d j = (d j, (d j)⁻¹) := by
  rfl

/-- Product condition `(p j).1 * (p j).2 = 1` for `ODE.stokesInvPairs` when every `d j ≠ 0`. -/
theorem stokesInvPairs_mul_eq_one {K : Type*} [Field K] {N : ℕ} {d : Fin (2 * N) → K}
    (hd : ∀ j, d j ≠ 0) (j : Fin (2 * N)) :
    (stokesInvPairs d j).1 * (stokesInvPairs d j).2 = 1 :=
  mul_inv_cancel₀ (hd j)

private theorem ne_zero_of_sq_eq_neg_one {K : Type*} [Field K] {i : K} (hi : i ^ 2 = -1) :
    i ≠ 0 := by
  intro h0
  rw [h0, zero_pow (by norm_num)] at hi
  exact one_ne_zero (neg_eq_zero.mp hi.symm)

/-- Single-well (`N = 1`) exact-WKB quantization equivalence over a field `K`:
the `(0, 1)` entry vanishes iff `(d 0) ^ 2 + 1 = 0`. -/
theorem stokesChainPlus_one_zero_one_eq_zero_iff {K : Type*} [Field K] {i : K}
    (hi : i ^ 2 = -1) {d : Fin (2 * 1) → K} (hd : ∀ j, d j ≠ 0) :
    stokesChainPlus i 1 (stokesInvPairs d) 0 1 = 0 ↔ d 0 ^ 2 + 1 = 0 := by
  have hi0 : i ≠ 0 := ne_zero_of_sq_eq_neg_one hi
  have hd0 : d 0 ≠ 0 := hd 0
  have hd1 : d 1 ≠ 0 := hd 1
  rw [stokesChainPlus_one_zero_one]
  simp only [stokesInvPairs_apply]
  constructor
  · intro h
    have hmul : d 0 * (i⁻¹ * (i * (d 0 + (d 0)⁻¹) * (d 1)⁻¹) * d 1) = 0 := by
      rw [h, mul_zero, zero_mul, mul_zero]
    have hsimp : d 0 * (i⁻¹ * (i * (d 0 + (d 0)⁻¹) * (d 1)⁻¹) * d 1) = d 0 ^ 2 + 1 := by
      field_simp [hi0, hd0, hd1]
    rwa [hsimp] at hmul
  · intro h
    have hsum : d 0 + (d 0)⁻¹ = 0 := by
      field_simp [hd0]
      rw [h, mul_zero]
    rw [hsum, mul_zero, zero_mul]

/-- Double-well (`N = 2`) `+`-resolution exact-WKB quantization equivalence over a field `K`:
the `(0, 1)` entry vanishes iff
`(d 0 ^ 2 + 1) * (d 2 ^ 2 + 1) + d 0 ^ 2 * d 1 ^ 2 * d 2 ^ 2 = 0`. -/
theorem stokesChainPlus_two_zero_one_eq_zero_iff {K : Type*} [Field K] {i : K}
    (hi : i ^ 2 = -1) {d : Fin (2 * 2) → K} (hd : ∀ j, d j ≠ 0) :
    stokesChainPlus i 2 (stokesInvPairs d) 0 1 = 0 ↔
      (d 0 ^ 2 + 1) * (d 2 ^ 2 + 1) + d 0 ^ 2 * d 1 ^ 2 * d 2 ^ 2 = 0 := by
  have hi0 : i ≠ 0 := ne_zero_of_sq_eq_neg_one hi
  have hd0 : d 0 ≠ 0 := hd 0
  have hd1 : d 1 ≠ 0 := hd 1
  have hd2 : d 2 ≠ 0 := hd 2
  have hd3 : d 3 ≠ 0 := hd 3
  rw [stokesChainPlus_two_eq_of hi]
  simp only [Matrix.of_apply, Fin.isValue, one_ne_zero, ↓reduceIte, stokesInvPairs_apply]
  have hid :
      i * ((d 0 + (d 0)⁻¹) * (d 2 + (d 2)⁻¹) * (d 1)⁻¹ + d 0 * d 2 * d 1) * (d 3)⁻¹ =
        i * ((d 0 ^ 2 + 1) * (d 2 ^ 2 + 1) + d 0 ^ 2 * d 1 ^ 2 * d 2 ^ 2) /
          (d 0 * d 1 * d 2 * d 3) := by
    field_simp [hd0, hd1, hd2, hd3]
  rw [hid, div_eq_zero_iff, mul_eq_zero]
  simp [hi0, hd0, hd1, hd2, hd3]

/-- Double-well (`N = 2`) `-`-resolution exact-WKB quantization equivalence over a field `K`:
the `(0, 1)` entry vanishes iff `(d 0 ^ 2 + 1) * (d 2 ^ 2 + 1) + d 1 ^ 2 = 0`. -/
theorem stokesChainMinus_two_zero_one_eq_zero_iff {K : Type*} [Field K] {i : K}
    (hi : i ^ 2 = -1) {d : Fin (2 * 2) → K} (hd : ∀ j, d j ≠ 0) :
    stokesChainMinus i 2 (stokesInvPairs d) 0 1 = 0 ↔
      (d 0 ^ 2 + 1) * (d 2 ^ 2 + 1) + d 1 ^ 2 = 0 := by
  have hi0 : i ≠ 0 := ne_zero_of_sq_eq_neg_one hi
  have hd0 : d 0 ≠ 0 := hd 0
  have hd1 : d 1 ≠ 0 := hd 1
  have hd2 : d 2 ≠ 0 := hd 2
  have hd3 : d 3 ≠ 0 := hd 3
  rw [stokesChainMinus_two_eq_of hi]
  simp only [Matrix.of_apply, Fin.isValue, one_ne_zero, ↓reduceIte, stokesInvPairs_apply]
  have hid :
      i * ((d 0 + (d 0)⁻¹) * (d 2 + (d 2)⁻¹) * (d 1)⁻¹ + (d 0)⁻¹ * (d 2)⁻¹ * d 1) * (d 3)⁻¹ =
        i * ((d 0 ^ 2 + 1) * (d 2 ^ 2 + 1) + d 1 ^ 2) / (d 0 * d 1 * d 2 * d 3) := by
    field_simp [hd0, hd1, hd2, hd3]
  rw [hid, div_eq_zero_iff, mul_eq_zero]
  simp [hi0, hd0, hd1, hd2, hd3]

/-- Complex specialization of the `N`-well `+` and `-` Stokes monodromy determinant theorem
at `i = Complex.I`. -/
theorem det_stokesChain_complex (N : ℕ) (d : Fin (2 * N) → ℂ) (hd : ∀ j, d j ≠ 0) :
    (stokesChainPlus Complex.I N (stokesInvPairs d)).det = 1 ∧
      (stokesChainMinus Complex.I N (stokesInvPairs d)).det = 1 :=
  ⟨det_stokesChainPlus Complex.I_sq N _ (stokesInvPairs_mul_eq_one hd),
    det_stokesChainMinus Complex.I_sq N _ (stokesInvPairs_mul_eq_one hd)⟩

/-- Concrete complex non-vacuity witness for single-well and double-well Stokes monodromy chains:
1. Single-well exact quantization at `d₁ = ![Complex.I, 1]` yields unit determinant and vanishing
   `(0, 1)` entry.
2. Symmetric double-well tunneling at `d₂ = ![1, 2 * Complex.I, 1, 1]` yields unit determinant and
   vanishing `(0, 1)` entry for both resolutions.
3. Asymmetric double-well data `d₃ = ![2, 1, 1, 1]` demonstrates the Stokes jump discontinuity
   between `+` and `-` Borel resolutions (`stokesChainPlus ≠ stokesChainMinus`). -/
theorem stokesMonodromy_complex_witness :
    let d₁ : Fin (2 * 1) → ℂ := ![Complex.I, 1]
    let d₂ : Fin (2 * 2) → ℂ := ![1, 2 * Complex.I, 1, 1]
    let d₃ : Fin (2 * 2) → ℂ := ![2, 1, 1, 1]
    (stokesChainPlus Complex.I 1 (stokesInvPairs d₁)).det = 1 ∧
      stokesChainPlus Complex.I 1 (stokesInvPairs d₁) 0 1 = 0 ∧
      (stokesChainPlus Complex.I 2 (stokesInvPairs d₂)).det = 1 ∧
      (stokesChainMinus Complex.I 2 (stokesInvPairs d₂)).det = 1 ∧
      stokesChainPlus Complex.I 2 (stokesInvPairs d₂) 0 1 = 0 ∧
      stokesChainMinus Complex.I 2 (stokesInvPairs d₂) 0 1 = 0 ∧
      stokesChainPlus Complex.I 2 (stokesInvPairs d₃) 0 1 ≠
        stokesChainMinus Complex.I 2 (stokesInvPairs d₃) 0 1 := by
  intro d₁ d₂ d₃
  have hd₁ : ∀ j, d₁ j ≠ 0 := by
    intro j
    fin_cases j <;> simp [d₁, Complex.I_ne_zero]
  have hd₂ : ∀ j, d₂ j ≠ 0 := by
    intro j
    fin_cases j <;> simp [d₂, Complex.I_ne_zero]
  refine ⟨(det_stokesChain_complex 1 d₁ hd₁).1, ?_,
    (det_stokesChain_complex 2 d₂ hd₂).1, (det_stokesChain_complex 2 d₂ hd₂).2, ?_, ?_, ?_⟩
  · rw [stokesChainPlus_one_zero_one_eq_zero_iff Complex.I_sq hd₁]
    simp [d₁, Complex.I_sq]
  · rw [stokesChainPlus_two_zero_one_eq_zero_iff Complex.I_sq hd₂]
    simp [d₂]
    ring_nf
    simp [Complex.I_sq]
  · rw [stokesChainMinus_two_zero_one_eq_zero_iff Complex.I_sq hd₂]
    simp [d₂]
    ring_nf
    simp [Complex.I_sq]
  · rw [stokesChainPlus_two_eq_of Complex.I_sq, stokesChainMinus_two_eq_of Complex.I_sq]
    simp [d₃]
    norm_num [Complex.I_ne_zero]

end FieldAndComplex

/-- Unit determinant of the `+`-resolution core chain, before the final return normalization,
when the imaginary unit squares to `-1` and each transport pair has product `1`. -/
theorem stokesChainPlusCore_det {R : Type*} [CommRing R] {i : R} (hi : i ^ 2 = -1)
    (m : ℕ) (d : Fin (2 * (m + 1)) → R × R)
    (hd : ∀ j, (d j).1 * (d j).2 = 1) :
    (stokesChainPlusCore i m d).det = 1 :=
  det_stokesChainPlusCore hi m d hd

/-- Unit determinant of the `-`-resolution core chain, before the final return normalization,
when the imaginary unit squares to `-1` and each transport pair has product `1`. -/
theorem stokesChainMinusCore_det {R : Type*} [CommRing R] {i : R} (hi : i ^ 2 = -1)
    (m : ℕ) (d : Fin (2 * (m + 1)) → R × R)
    (hd : ∀ j, (d j).1 * (d j).2 = 1) :
    (stokesChainMinusCore i m d).det = 1 :=
  det_stokesChainMinusCore hi m d hd

/-- Base case of the `+`-resolution core chain, without return normalization. -/
theorem stokesChainPlusCore_zero {R : Type*} [CommRing R] (i : R)
    (d : Fin (2 * (0 + 1)) → R × R) :
    stokesChainPlusCore i 0 d =
      airyStokesPlus i * stokesNormMat (d 0).1 (d 0).2 * airyStokesPlus i := by
  rfl

/-- Append one barrier transfer step to the `+`-resolution core chain. -/
theorem stokesChainPlusCore_succ {R : Type*} [CommRing R] (i : R)
    (m : ℕ) (d : Fin (2 * (m + 1 + 1)) → R × R) :
    stokesChainPlusCore i (m + 1) d =
      stokesChainPlusCore i m (fun j ↦ d (Fin.castAdd 2 j)) *
        stokesStepPlus i (d (Fin.castAdd 2 (Fin.last (2 * m + 1)))).1
          (d (Fin.castAdd 2 (Fin.last (2 * m + 1)))).2
          (d (Fin.castSucc (Fin.last (2 * m + 2)))).1
          (d (Fin.castSucc (Fin.last (2 * m + 2)))).2 := by
  rfl

/-- Restore the final return normalization to the `+`-resolution core chain. -/
theorem stokesChainPlus_succ {R : Type*} [CommRing R] (i : R)
    (m : ℕ) (d : Fin (2 * (m + 1)) → R × R) :
    stokesChainPlus i (m + 1) d =
      stokesChainPlusCore i m d *
        stokesNormMat (d (Fin.last (2 * m + 1))).1 (d (Fin.last (2 * m + 1))).2 := by
  rfl

/-- Base case of the `-`-resolution core chain, without return normalization. -/
theorem stokesChainMinusCore_zero {R : Type*} [CommRing R] (i : R)
    (d : Fin (2 * (0 + 1)) → R × R) :
    stokesChainMinusCore i 0 d =
      airyStokesPlus i * stokesNormMat (d 0).1 (d 0).2 * airyStokesPlus i := by
  rfl

/-- Append one barrier transfer step to the `-`-resolution core chain. -/
theorem stokesChainMinusCore_succ {R : Type*} [CommRing R] (i : R)
    (m : ℕ) (d : Fin (2 * (m + 1 + 1)) → R × R) :
    stokesChainMinusCore i (m + 1) d =
      stokesChainMinusCore i m (fun j ↦ d (Fin.castAdd 2 j)) *
        stokesStepMinus i (d (Fin.castAdd 2 (Fin.last (2 * m + 1)))).1
          (d (Fin.castAdd 2 (Fin.last (2 * m + 1)))).2
          (d (Fin.castSucc (Fin.last (2 * m + 2)))).1
          (d (Fin.castSucc (Fin.last (2 * m + 2)))).2 := by
  rfl

/-- Restore the final return normalization to the `-`-resolution core chain. -/
theorem stokesChainMinus_succ {R : Type*} [CommRing R] (i : R)
    (m : ℕ) (d : Fin (2 * (m + 1)) → R × R) :
    stokesChainMinus i (m + 1) d =
      stokesChainMinusCore i m d *
        stokesNormMat (d (Fin.last (2 * m + 1))).1 (d (Fin.last (2 * m + 1))).2 := by
  rfl

end ODE
