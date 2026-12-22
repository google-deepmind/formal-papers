/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Sobolev.PeriodicBox.Basic
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Basic
public import TauCeti.Topology.Order.DecreasingRearrangement

import PaperLib.Analysis.Sobolev.PeriodicBox.Embedding
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Compact
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Schmidt

/-!
# Weighted Exponential Korobov Hilbert Spaces

This module develops the weighted exponential Korobov Hilbert spaces `ExponentialKorobov a b ω`
over `ℂ` on `[0, 1]^d` for arbitrary dimension `d : ℕ`, positive coordinate weights
`a : Fin d → ℝ`, exponent parameters `b : Fin d → ℝ`, and base decay parameter `ω ∈ (0, 1)`.

Using positive/unit-interval safeguards (`korobovPos` and `korobovOmega`), the Fourier exponent
sum is `korobovExponentSum a b h = ∑ j, korobovPos (a j) * |h j| ^ korobovPos (b j)` and the
Hilbert-space weight is `expKorobovWeight a b ω h = korobovOmega ω ^ (-korobovExponentSum a b h)`.
An element `u : ExponentialKorobov a b ω` is a Fourier sequence `u.coeff : (Fin d → ℤ) → ℂ`
such that `h ↦ korobovNormWeight a b ω h • u.coeff h` lies in `ℓ²(ℤᵈ, ℂ)`, inducing the Hilbert
space structure via `toℓ2ₗᵢ`.

Because the inverse square-root weights `korobovInvSqrtWeight a b ω h = ω ^ (exponentSum / 2)`
are summable over `ℤᵈ`, every `u : ExponentialKorobov a b ω` has absolutely summable Fourier
coefficients and a continuous `ℤᵈ`-periodic synthesis `korobovEval u` agreeing almost everywhere
on `(0, 1)^d` with the `L²`-embedding `korobovToL2 a b ω u`. Furthermore, `korobovToL2 a b ω`
maps the canonical orthonormal Hilbert basis `korobovBasis a b ω` to pairwise orthogonal vectors of
norms `korobovInvSqrtWeight a b ω h`, identifying its approximation numbers with
`TauCeti.decreasingRearrangement (korobovInvSqrtWeight a b ω)`, proving compactness of
`korobovToL2 a b ω`, and establishing strict positivity of every singular value when `1 ≤ d`.

## Main declarations

* Safeguards and exponential Korobov weights: `QMC.korobovPos`, `QMC.korobovOmega`,
  `QMC.korobovExponentSum`, `QMC.expKorobovWeight`, `QMC.korobovNormWeight`,
  `QMC.korobovInvSqrtWeight`, `QMC.korobovInvSqrtWeight_mul_normWeight`.
* Hilbert space `H_{kor,d,a,b}`: `QMC.ExponentialKorobov`, `QMC.toℓ2`, `QMC.ofℓ2`,
  `QMC.toℓ2Equiv`, `QMC.toℓ2ₗᵢ`, `QMC.single`, `QMC.hasSum_norm_sq`, `QMC.norm_sq_eq_tsum`,
  `QMC.hasSum_inner`, `QMC.norm_coeff_le`.
* Summability and continuous periodic synthesis: `QMC.summable_korobovInvSqrtWeight`,
  `QMC.summable_inv_expKorobovWeight`, `QMC.summable_norm_coeff`, `QMC.korobovEval`,
  `QMC.hasSum_korobovEval`, `QMC.continuous_korobovEval`, `QMC.korobovEval_periodic`,
  `QMC.korobovEval_single`, `QMC.norm_korobovEval_le`.
* `L²([0, 1]^d)` compact embedding and singular values: `QMC.korobovToPeriodicSobolev`,
  `QMC.korobovToL2`, `QMC.korobovToL2_ae_eq_korobovEval`, `QMC.korobovBasis`,
  `QMC.singularValue_korobovToL2`, `QMC.tendsto_korobovInvSqrtWeight_cofinite`,
  `QMC.isCompactOperator_korobovToL2`, `QMC.singularValue_korobovToL2_pos`,
  `QMC.korobovToL2_singularValue_zero_witness`, `QMC.korobovToL2_singularValue_one_witness`.

## References

* Onyekachi Emenike, Fred J. Hickernell, Peter Kritzer, *A unified treatment of tractability for
  approximation problems defined on Hilbert spaces*, arXiv:2310.17777 (2023) (source licensed
  under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Topology
open scoped ENNReal InnerProductSpace NNReal

namespace QMC

/-! ### 1. Positive/Unit-Interval Safeguards and Exponential Korobov Weights -/

section Weights

variable {d : ℕ}

/-- Positive safeguard for Korobov weight and exponent parameters: equals `x` if `0 < x` and `1`
otherwise. -/
def korobovPos (x : ℝ) : ℝ := if 0 < x then x else 1

theorem korobovPos_def (x : ℝ) : korobovPos x = if 0 < x then x else 1 := by rfl

@[simp] theorem korobovPos_of_pos {x : ℝ} (hx : 0 < x) : korobovPos x = x := by
  simp [korobovPos_def, hx]

/-- `korobovPos x` is strictly positive for every `x : ℝ`. -/
theorem korobovPos_pos (x : ℝ) : 0 < korobovPos x := by
  rw [korobovPos_def]; split_ifs with hx <;> [exact hx; exact zero_lt_one]

/-- `korobovPos x` is nonnegative for every `x : ℝ`. -/
theorem korobovPos_nonneg (x : ℝ) : 0 ≤ korobovPos x :=
  (korobovPos_pos x).le

/-- Unit-interval safeguard for the Korobov base parameter `ω ∈ (0, 1)`: equals `ω` if
`0 < ω < 1` and `1 / 2` otherwise. -/
def korobovOmega (ω : ℝ) : ℝ := if 0 < ω ∧ ω < 1 then ω else 1 / 2

theorem korobovOmega_def (ω : ℝ) : korobovOmega ω = if 0 < ω ∧ ω < 1 then ω else 1 / 2 := by rfl

@[simp] theorem korobovOmega_of_mem {ω : ℝ} (hω0 : 0 < ω) (hω1 : ω < 1) :
    korobovOmega ω = ω := by
  simp [korobovOmega_def, hω0, hω1]

/-- `korobovOmega ω` is strictly positive for every `ω : ℝ`. -/
theorem korobovOmega_pos (ω : ℝ) : 0 < korobovOmega ω := by
  rw [korobovOmega_def]; split_ifs with hω
  · exact hω.1
  · norm_num

/-- `korobovOmega ω` is strictly less than `1` for every `ω : ℝ`. -/
theorem korobovOmega_lt_one (ω : ℝ) : korobovOmega ω < 1 := by
  rw [korobovOmega_def]; split_ifs with hω
  · exact hω.2
  · norm_num

/-- Safeguarded Korobov exponent sum `∑ j, korobovPos (a j) * |h j| ^ korobovPos (b j)`. -/
def korobovExponentSum (a b : Fin d → ℝ) (h : Fin d → ℤ) : ℝ :=
  ∑ j : Fin d, korobovPos (a j) * |(h j : ℝ)| ^ korobovPos (b j)

theorem korobovExponentSum_def (a b : Fin d → ℝ) (h : Fin d → ℤ) :
    korobovExponentSum a b h =
      ∑ j : Fin d, korobovPos (a j) * |(h j : ℝ)| ^ korobovPos (b j) := by rfl

@[simp] theorem korobovExponentSum_zero (a b : Fin d → ℝ) :
    korobovExponentSum a b 0 = 0 := by
  simp [korobovExponentSum_def, Real.zero_rpow (korobovPos_pos _).ne']

@[simp] theorem korobovExponentSum_neg (a b : Fin d → ℝ) (h : Fin d → ℤ) :
    korobovExponentSum a b (-h) = korobovExponentSum a b h := by
  simp [korobovExponentSum_def]

/-- `korobovExponentSum a b h` is nonnegative for every frequency `h : Fin d → ℤ`. -/
theorem korobovExponentSum_nonneg (a b : Fin d → ℝ) (h : Fin d → ℤ) :
    0 ≤ korobovExponentSum a b h :=
  Finset.sum_nonneg fun _ _ ↦ mul_nonneg (korobovPos_nonneg _) (Real.rpow_nonneg (abs_nonneg _) _)

/-- When all parameters `a j` and `b j` are positive, `korobovExponentSum` simplifies to the
unsafeguarded sum `∑ j, a j * |h j| ^ b j`. -/
theorem korobovExponentSum_of_pos {a b : Fin d → ℝ} (ha : ∀ j, 0 < a j) (hb : ∀ j, 0 < b j)
    (h : Fin d → ℤ) :
    korobovExponentSum a b h = ∑ j : Fin d, a j * |(h j : ℝ)| ^ b j := by
  rw [korobovExponentSum_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [korobovPos_of_pos (ha j), korobovPos_of_pos (hb j)]

/-- The weighted exponential Korobov Hilbert-space weight
`korobovOmega ω ^ (-korobovExponentSum a b h) ≥ 1`. -/
def expKorobovWeight (a b : Fin d → ℝ) (ω : ℝ) (h : Fin d → ℤ) : ℝ :=
  (korobovOmega ω) ^ (-(korobovExponentSum a b h))

theorem expKorobovWeight_def (a b : Fin d → ℝ) (ω : ℝ) (h : Fin d → ℤ) :
    expKorobovWeight a b ω h = (korobovOmega ω) ^ (-(korobovExponentSum a b h)) := by rfl

/-- `expKorobovWeight a b ω h` is strictly positive. -/
theorem expKorobovWeight_pos (a b : Fin d → ℝ) (ω : ℝ) (h : Fin d → ℤ) :
    0 < expKorobovWeight a b ω h :=
  Real.rpow_pos_of_pos (korobovOmega_pos ω) _

/-- `expKorobovWeight a b ω h` is nonnegative. -/
theorem expKorobovWeight_nonneg (a b : Fin d → ℝ) (ω : ℝ) (h : Fin d → ℤ) :
    0 ≤ expKorobovWeight a b ω h :=
  (expKorobovWeight_pos a b ω h).le

/-- `expKorobovWeight a b ω h ≥ 1` for every frequency `h : Fin d → ℤ`. -/
theorem one_le_expKorobovWeight (a b : Fin d → ℝ) (ω : ℝ) (h : Fin d → ℤ) :
    1 ≤ expKorobovWeight a b ω h := by
  rw [expKorobovWeight_def, Real.rpow_neg (korobovOmega_pos ω).le]
  exact one_le_inv₀ (Real.rpow_pos_of_pos (korobovOmega_pos ω) _) |>.2
    (Real.rpow_le_one (korobovOmega_pos ω).le (korobovOmega_lt_one ω).le
      (korobovExponentSum_nonneg a b h))

@[simp] theorem expKorobovWeight_zero (a b : Fin d → ℝ) (ω : ℝ) :
    expKorobovWeight a b ω 0 = 1 := by simp [expKorobovWeight_def]

@[simp] theorem expKorobovWeight_neg (a b : Fin d → ℝ) (ω : ℝ) (h : Fin d → ℤ) :
    expKorobovWeight a b ω (-h) = expKorobovWeight a b ω h := by simp [expKorobovWeight_def]

/-- Closed-form expression for `expKorobovWeight` when `a j > 0`, `b j > 0`, and `0 < ω < 1`. -/
theorem expKorobovWeight_of_pos {a b : Fin d → ℝ} {ω : ℝ} (ha : ∀ j, 0 < a j)
    (hb : ∀ j, 0 < b j) (hω0 : 0 < ω) (hω1 : ω < 1) (h : Fin d → ℤ) :
    expKorobovWeight a b ω h = ω ^ (-(∑ j : Fin d, a j * |(h j : ℝ)| ^ b j)) := by
  rw [expKorobovWeight_def, korobovOmega_of_mem hω0 hω1, korobovExponentSum_of_pos ha hb]

/-- The square-root Korobov norm weight
`korobovOmega ω ^ (-korobovExponentSum a b h / 2) ≥ 1`. -/
def korobovNormWeight (a b : Fin d → ℝ) (ω : ℝ) (h : Fin d → ℤ) : ℝ :=
  (korobovOmega ω) ^ (-(korobovExponentSum a b h) / 2)

theorem korobovNormWeight_def (a b : Fin d → ℝ) (ω : ℝ) (h : Fin d → ℤ) :
    korobovNormWeight a b ω h = (korobovOmega ω) ^ (-(korobovExponentSum a b h) / 2) := by rfl

/-- `korobovNormWeight a b ω h` is strictly positive. -/
theorem korobovNormWeight_pos (a b : Fin d → ℝ) (ω : ℝ) (h : Fin d → ℤ) :
    0 < korobovNormWeight a b ω h :=
  Real.rpow_pos_of_pos (korobovOmega_pos ω) _

/-- `korobovNormWeight a b ω h` is nonnegative. -/
theorem korobovNormWeight_nonneg (a b : Fin d → ℝ) (ω : ℝ) (h : Fin d → ℤ) :
    0 ≤ korobovNormWeight a b ω h :=
  (korobovNormWeight_pos a b ω h).le

/-- `korobovNormWeight a b ω h ≥ 1` for every frequency `h : Fin d → ℤ`. -/
theorem one_le_korobovNormWeight (a b : Fin d → ℝ) (ω : ℝ) (h : Fin d → ℤ) :
    1 ≤ korobovNormWeight a b ω h := by
  rw [korobovNormWeight_def, neg_div, Real.rpow_neg (korobovOmega_pos ω).le]
  exact one_le_inv₀ (Real.rpow_pos_of_pos (korobovOmega_pos ω) _) |>.2
    (Real.rpow_le_one (korobovOmega_pos ω).le (korobovOmega_lt_one ω).le
      (div_nonneg (korobovExponentSum_nonneg a b h) zero_le_two))

/-- The square of `korobovNormWeight a b ω h` equals `expKorobovWeight a b ω h`. -/
theorem korobovNormWeight_sq (a b : Fin d → ℝ) (ω : ℝ) (h : Fin d → ℤ) :
    korobovNormWeight a b ω h ^ 2 = expKorobovWeight a b ω h := by
  rw [korobovNormWeight_def, expKorobovWeight_def, ← Real.rpow_natCast,
    ← Real.rpow_mul (korobovOmega_pos ω).le]
  congr 1; push_cast; ring

@[simp] theorem korobovNormWeight_zero (a b : Fin d → ℝ) (ω : ℝ) :
    korobovNormWeight a b ω 0 = 1 := by simp [korobovNormWeight_def]

@[simp] theorem korobovNormWeight_neg (a b : Fin d → ℝ) (ω : ℝ) (h : Fin d → ℤ) :
    korobovNormWeight a b ω (-h) = korobovNormWeight a b ω h := by simp [korobovNormWeight_def]

/-- Closed-form expression for `korobovNormWeight` when `a j > 0`, `b j > 0`, and `0 < ω < 1`. -/
theorem korobovNormWeight_of_pos {a b : Fin d → ℝ} {ω : ℝ} (ha : ∀ j, 0 < a j)
    (hb : ∀ j, 0 < b j) (hω0 : 0 < ω) (hω1 : ω < 1) (h : Fin d → ℤ) :
    korobovNormWeight a b ω h = ω ^ (-(∑ j : Fin d, a j * |(h j : ℝ)| ^ b j) / 2) := by
  rw [korobovNormWeight_def, korobovOmega_of_mem hω0 hω1, korobovExponentSum_of_pos ha hb]

/-- The inverse square-root Korobov weight
`korobovOmega ω ^ (korobovExponentSum a b h / 2) ∈ (0, 1]`. -/
def korobovInvSqrtWeight (a b : Fin d → ℝ) (ω : ℝ) (h : Fin d → ℤ) : ℝ :=
  (korobovOmega ω) ^ (korobovExponentSum a b h / 2)

theorem korobovInvSqrtWeight_def (a b : Fin d → ℝ) (ω : ℝ) (h : Fin d → ℤ) :
    korobovInvSqrtWeight a b ω h = (korobovOmega ω) ^ (korobovExponentSum a b h / 2) := by rfl

/-- `korobovInvSqrtWeight a b ω h` is strictly positive. -/
theorem korobovInvSqrtWeight_pos (a b : Fin d → ℝ) (ω : ℝ) (h : Fin d → ℤ) :
    0 < korobovInvSqrtWeight a b ω h :=
  Real.rpow_pos_of_pos (korobovOmega_pos ω) _

/-- `korobovInvSqrtWeight a b ω h` is nonnegative. -/
theorem korobovInvSqrtWeight_nonneg (a b : Fin d → ℝ) (ω : ℝ) (h : Fin d → ℤ) :
    0 ≤ korobovInvSqrtWeight a b ω h :=
  (korobovInvSqrtWeight_pos a b ω h).le

/-- `korobovInvSqrtWeight a b ω h ≤ 1` for every frequency `h : Fin d → ℤ`. -/
theorem korobovInvSqrtWeight_le_one (a b : Fin d → ℝ) (ω : ℝ) (h : Fin d → ℤ) :
    korobovInvSqrtWeight a b ω h ≤ 1 :=
  Real.rpow_le_one (korobovOmega_pos ω).le (korobovOmega_lt_one ω).le
    (div_nonneg (korobovExponentSum_nonneg a b h) zero_le_two)

/-- The square of `korobovInvSqrtWeight a b ω h` equals `(expKorobovWeight a b ω h)⁻¹`. -/
theorem korobovInvSqrtWeight_sq (a b : Fin d → ℝ) (ω : ℝ) (h : Fin d → ℤ) :
    korobovInvSqrtWeight a b ω h ^ 2 = (expKorobovWeight a b ω h)⁻¹ := by
  rw [korobovInvSqrtWeight_def, expKorobovWeight_def, Real.rpow_neg (korobovOmega_pos ω).le,
    inv_inv, ← Real.rpow_natCast, ← Real.rpow_mul (korobovOmega_pos ω).le]
  congr 1; push_cast; ring

@[simp] theorem korobovInvSqrtWeight_zero (a b : Fin d → ℝ) (ω : ℝ) :
    korobovInvSqrtWeight a b ω 0 = 1 := by simp [korobovInvSqrtWeight_def]

@[simp] theorem korobovInvSqrtWeight_neg (a b : Fin d → ℝ) (ω : ℝ) (h : Fin d → ℤ) :
    korobovInvSqrtWeight a b ω (-h) = korobovInvSqrtWeight a b ω h := by
  simp [korobovInvSqrtWeight_def]

/-- Closed-form expression for `korobovInvSqrtWeight` when `a j > 0`, `b j > 0`, and
`0 < ω < 1`. -/
theorem korobovInvSqrtWeight_of_pos {a b : Fin d → ℝ} {ω : ℝ} (ha : ∀ j, 0 < a j)
    (hb : ∀ j, 0 < b j) (hω0 : 0 < ω) (hω1 : ω < 1) (h : Fin d → ℤ) :
    korobovInvSqrtWeight a b ω h = ω ^ ((∑ j : Fin d, a j * |(h j : ℝ)| ^ b j) / 2) := by
  rw [korobovInvSqrtWeight_def, korobovOmega_of_mem hω0 hω1, korobovExponentSum_of_pos ha hb]

/-- `korobovInvSqrtWeight` and `korobovNormWeight` are reciprocals:
`korobovInvSqrtWeight a b ω h * korobovNormWeight a b ω h = 1`. -/
@[simp] theorem korobovInvSqrtWeight_mul_normWeight (a b : Fin d → ℝ) (ω : ℝ) (h : Fin d → ℤ) :
    korobovInvSqrtWeight a b ω h * korobovNormWeight a b ω h = 1 := by
  rw [korobovInvSqrtWeight_def, korobovNormWeight_def,
    ← Real.rpow_add (korobovOmega_pos ω), ← add_div, add_neg_cancel, zero_div, Real.rpow_zero]

/-- `(korobovNormWeight a b ω h)⁻¹ = korobovInvSqrtWeight a b ω h`. -/
theorem inv_korobovNormWeight (a b : Fin d → ℝ) (ω : ℝ) (h : Fin d → ℤ) :
    (korobovNormWeight a b ω h)⁻¹ = korobovInvSqrtWeight a b ω h := by
  rw [inv_eq_iff_eq_inv, eq_comm, inv_eq_iff_eq_inv]
  exact eq_inv_of_mul_eq_one_left (korobovInvSqrtWeight_mul_normWeight a b ω h)

private theorem norm_korobovNormWeight (a b : Fin d → ℝ) (ω : ℝ) (h : Fin d → ℤ) :
    ‖korobovNormWeight a b ω h‖ = korobovNormWeight a b ω h :=
  Real.norm_of_nonneg (korobovNormWeight_nonneg a b ω h)

end Weights

/-! ### 2. The Weighted Exponential Korobov Hilbert Space `ExponentialKorobov a b ω` -/

/-- The weighted exponential Korobov Hilbert space `H_{kor,d,a,b}` over `ℂ` on `[0, 1]^d`,
represented by Fourier coefficient sequences `coeff : (Fin d → ℤ) → ℂ` with finite weighted `ℓ²`
norm `∑' h, expKorobovWeight a b ω h * ‖coeff h‖² < ∞`. -/
@[ext]
structure ExponentialKorobov {d : ℕ} (a b : Fin d → ℝ) (ω : ℝ) where
  /-- The `h`-th Fourier coefficient. -/
  coeff : (Fin d → ℤ) → ℂ
  /-- The weighted Fourier coefficients are square-summable. -/
  memℓp : Memℓp (fun h ↦ korobovNormWeight a b ω h • coeff h) 2

section KorobovSpace

variable {d : ℕ} {a b : Fin d → ℝ} {ω : ℝ}

/-- The Fourier coefficient map `ExponentialKorobov a b ω → (Fin d → ℤ) → ℂ` is injective. -/
theorem coeff_injective :
    Function.Injective (ExponentialKorobov.coeff (a := a) (b := b) (ω := ω)) :=
  fun _ _ ↦ ExponentialKorobov.ext

/-- Zero element of `ExponentialKorobov a b ω`, with identically zero Fourier coefficients. -/
instance : Zero (ExponentialKorobov a b ω) :=
  ⟨⟨0, by simp only [Pi.zero_apply, smul_zero]; exact zero_memℓp⟩⟩

/-- Pointwise Fourier-coefficient addition on `ExponentialKorobov a b ω`. -/
instance : Add (ExponentialKorobov a b ω) :=
  ⟨fun u v ↦ ⟨u.coeff + v.coeff, by
    convert u.memℓp.add v.memℓp using 1; ext h; simp [smul_add]⟩⟩

/-- Pointwise Fourier-coefficient negation on `ExponentialKorobov a b ω`. -/
instance : Neg (ExponentialKorobov a b ω) :=
  ⟨fun u ↦ ⟨-u.coeff, by convert u.memℓp.neg using 1; ext h; simp⟩⟩

/-- Pointwise Fourier-coefficient subtraction on `ExponentialKorobov a b ω`. -/
instance : Sub (ExponentialKorobov a b ω) :=
  ⟨fun u v ↦ ⟨u.coeff - v.coeff, by
    convert u.memℓp.sub v.memℓp using 1; ext h; simp [smul_sub]⟩⟩

/-- Complex scalar multiplication on `ExponentialKorobov a b ω`. -/
instance : SMul ℂ (ExponentialKorobov a b ω) :=
  ⟨fun c u ↦ ⟨c • u.coeff, by
    convert u.memℓp.const_smul c using 1
    ext h; simp only [Pi.smul_apply, Complex.real_smul, smul_eq_mul]; ring⟩⟩

/-- Natural-number scalar multiplication on `ExponentialKorobov a b ω`. -/
instance : SMul ℕ (ExponentialKorobov a b ω) := ⟨fun n u ↦ (n : ℂ) • u⟩

/-- Integer scalar multiplication on `ExponentialKorobov a b ω`. -/
instance : SMul ℤ (ExponentialKorobov a b ω) := ⟨fun n u ↦ (n : ℂ) • u⟩

@[simp] theorem zero_coeff (h : Fin d → ℤ) : (0 : ExponentialKorobov a b ω).coeff h = 0 := by rfl

@[simp] theorem add_coeff (u v : ExponentialKorobov a b ω) (h : Fin d → ℤ) :
    (u + v).coeff h = u.coeff h + v.coeff h := by rfl

@[simp] theorem neg_coeff (u : ExponentialKorobov a b ω) (h : Fin d → ℤ) :
    (-u).coeff h = -u.coeff h := by rfl

@[simp] theorem sub_coeff (u v : ExponentialKorobov a b ω) (h : Fin d → ℤ) :
    (u - v).coeff h = u.coeff h - v.coeff h := by rfl

@[simp] theorem smul_coeff (c : ℂ) (u : ExponentialKorobov a b ω) (h : Fin d → ℤ) :
    (c • u).coeff h = c * u.coeff h := by rfl

/-- Additive commutative group structure on `ExponentialKorobov a b ω`. -/
instance : AddCommGroup (ExponentialKorobov a b ω) :=
  coeff_injective.addCommGroup _ rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ funext fun _ ↦ Nat.cast_smul_eq_nsmul ℂ _ _)
    (fun _ _ ↦ funext fun _ ↦ Int.cast_smul_eq_zsmul ℂ _ _)

/-- Complex module structure on `ExponentialKorobov a b ω`. -/
instance : Module ℂ (ExponentialKorobov a b ω) :=
  coeff_injective.module ℂ ⟨⟨ExponentialKorobov.coeff, rfl⟩, fun _ _ ↦ rfl⟩ fun _ _ ↦ rfl

@[simp] theorem real_smul_coeff (r : ℝ) (u : ExponentialKorobov a b ω) (h : Fin d → ℤ) :
    (r • u).coeff h = (r : ℂ) * u.coeff h := by rw [← Complex.coe_smul, smul_coeff]

private def coeffLinearMap : ExponentialKorobov a b ω →ₗ[ℂ] (Fin d → ℤ) → ℂ where
  toFun := ExponentialKorobov.coeff
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem sum_coeff {ι : Type*} (S : Finset ι) (u : ι → ExponentialKorobov a b ω)
    (h : Fin d → ℤ) : (∑ i ∈ S, u i).coeff h = ∑ i ∈ S, (u i).coeff h := by
  have hsum := congrFun (map_sum (coeffLinearMap (a := a) (b := b) (ω := ω)) u S) h
  simpa only [coeffLinearMap, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply] using hsum

/-! ### Identification with `ℓ²(ℤᵈ, ℂ)` and Hilbert Structure -/

/-- Weighted Fourier sequence map `ExponentialKorobov a b ω → ℓ²(ℤᵈ, ℂ)`. -/
def toℓ2 (u : ExponentialKorobov a b ω) : lp (fun _ : Fin d → ℤ ↦ ℂ) 2 :=
  ⟨fun h ↦ korobovNormWeight a b ω h • u.coeff h, u.memℓp⟩

theorem toℓ2_def (u : ExponentialKorobov a b ω) :
    toℓ2 u = ⟨fun h ↦ korobovNormWeight a b ω h • u.coeff h, u.memℓp⟩ := by rfl

@[simp] theorem toℓ2_apply (u : ExponentialKorobov a b ω) (h : Fin d → ℤ) :
    toℓ2 u h = (korobovNormWeight a b ω h : ℂ) * u.coeff h := by
  simp [toℓ2_def, Complex.real_smul]

/-- Inverse of `toℓ2`, dividing each `ℓ²` entry by `korobovNormWeight a b ω h`. -/
def ofℓ2 (x : lp (fun _ : Fin d → ℤ ↦ ℂ) 2) : ExponentialKorobov a b ω where
  coeff h := (korobovNormWeight a b ω h)⁻¹ • x h
  memℓp := by
    convert lp.memℓp x using 1
    ext h
    simp only [Complex.real_smul, Complex.ofReal_inv, ← mul_assoc,
      mul_inv_cancel₀ (Complex.ofReal_ne_zero.2 (korobovNormWeight_pos a b ω h).ne'), one_mul]

theorem ofℓ2_def (x : lp (fun _ : Fin d → ℤ ↦ ℂ) 2) :
    (ofℓ2 (a := a) (b := b) (ω := ω) x).coeff = fun h ↦ (korobovNormWeight a b ω h)⁻¹ • x h :=
  by rfl

@[simp] theorem ofℓ2_coeff (x : lp (fun _ : Fin d → ℤ ↦ ℂ) 2) (h : Fin d → ℤ) :
    (ofℓ2 (a := a) (b := b) (ω := ω) x).coeff h = ((korobovNormWeight a b ω h)⁻¹ : ℂ) * x h := by
  simp only [ofℓ2_def, Complex.real_smul, Complex.ofReal_inv]

/-- Linear equivalence between `ExponentialKorobov a b ω` and `ℓ²(ℤᵈ, ℂ)`. -/
def toℓ2Equiv : ExponentialKorobov a b ω ≃ₗ[ℂ] lp (fun _ : Fin d → ℤ ↦ ℂ) 2 where
  toFun := toℓ2
  map_add' u v := by ext h; simp [mul_add]
  map_smul' c u := by ext h; simp [mul_left_comm]
  invFun := ofℓ2
  left_inv u := by
    ext h; simp only [ofℓ2_coeff, toℓ2_apply, ← mul_assoc,
      inv_mul_cancel₀ (Complex.ofReal_ne_zero.2 (korobovNormWeight_pos a b ω h).ne'), one_mul]
  right_inv x := by
    ext h; simp only [toℓ2_apply, ofℓ2_coeff, ← mul_assoc,
      mul_inv_cancel₀ (Complex.ofReal_ne_zero.2 (korobovNormWeight_pos a b ω h).ne'), one_mul]

theorem toℓ2Equiv_def :
    (toℓ2Equiv (a := a) (b := b) (ω := ω) :
        ExponentialKorobov a b ω → lp (fun _ : Fin d → ℤ ↦ ℂ) 2) = toℓ2 := by rfl

@[simp] theorem toℓ2Equiv_apply (u : ExponentialKorobov a b ω) : toℓ2Equiv u = toℓ2 u := by rfl

@[simp] theorem toℓ2Equiv_symm_apply (x : lp (fun _ : Fin d → ℤ ↦ ℂ) 2) :
    (toℓ2Equiv (a := a) (b := b) (ω := ω)).symm x = ofℓ2 x := by rfl

/-- Normed additive group structure on `ExponentialKorobov a b ω` induced by `toℓ2Equiv`. -/
instance : NormedAddCommGroup (ExponentialKorobov a b ω) :=
  NormedAddCommGroup.induced _ _ (toℓ2Equiv : ExponentialKorobov a b ω ≃ₗ[ℂ] _)
    toℓ2Equiv.injective

/-- Normed complex vector-space structure on `ExponentialKorobov a b ω` induced by `toℓ2Equiv`. -/
instance : NormedSpace ℂ (ExponentialKorobov a b ω) :=
  NormedSpace.induced ℂ _ _ (toℓ2Equiv : ExponentialKorobov a b ω ≃ₗ[ℂ] _)

/-- Complex inner-product structure on `ExponentialKorobov a b ω` induced by `toℓ2Equiv`. -/
instance : InnerProductSpace ℂ (ExponentialKorobov a b ω) :=
  InnerProductSpace.induced (toℓ2Equiv : ExponentialKorobov a b ω ≃ₗ[ℂ] _)

@[simp] theorem norm_toℓ2 (u : ExponentialKorobov a b ω) : ‖toℓ2 u‖ = ‖u‖ := by rfl

@[simp] theorem inner_toℓ2 (u v : ExponentialKorobov a b ω) : ⟪toℓ2 u, toℓ2 v⟫_ℂ = ⟪u, v⟫_ℂ :=
  by rfl

/-- Isometric linear equivalence between `ExponentialKorobov a b ω` and `ℓ²(ℤᵈ, ℂ)`. -/
def toℓ2ₗᵢ : ExponentialKorobov a b ω ≃ₗᵢ[ℂ] lp (fun _ : Fin d → ℤ ↦ ℂ) 2 :=
  { toℓ2Equiv with norm_map' := norm_toℓ2 }

theorem toℓ2ₗᵢ_def :
    (toℓ2ₗᵢ (a := a) (b := b) (ω := ω) :
        ExponentialKorobov a b ω → lp (fun _ : Fin d → ℤ ↦ ℂ) 2) = toℓ2 := by rfl

@[simp] theorem toℓ2ₗᵢ_apply (u : ExponentialKorobov a b ω) : toℓ2ₗᵢ u = toℓ2 u := by rfl

@[simp] theorem toℓ2ₗᵢ_symm_apply (x : lp (fun _ : Fin d → ℤ ↦ ℂ) 2) :
    (toℓ2ₗᵢ (a := a) (b := b) (ω := ω)).symm x = ofℓ2 x := by rfl

/-- Completeness of `ExponentialKorobov a b ω` transported from `ℓ²(ℤᵈ, ℂ)` via `toℓ2ₗᵢ`. -/
instance : CompleteSpace (ExponentialKorobov a b ω) :=
  (toℓ2ₗᵢ (a := a) (b := b) (ω := ω)).toIsometryEquiv.completeSpace_iff.2 inferInstance

private theorem hasSum_sq_korobovNormWeight_mul_norm_coeff (u : ExponentialKorobov a b ω) :
    HasSum (fun h ↦ (korobovNormWeight a b ω h * ‖u.coeff h‖) ^ 2) (‖u‖ ^ 2) := by
  have h := lp.hasSum_norm (p := 2) (by norm_num) (toℓ2 u)
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two, toℓ2_apply, norm_mul, Complex.norm_real,
    norm_korobovNormWeight, norm_toℓ2] using h

/-- Parseval's norm identity for `ExponentialKorobov a b ω`:
`HasSum (fun h ↦ expKorobovWeight a b ω h * ‖u.coeff h‖ ^ 2) (‖u‖ ^ 2)`. -/
theorem hasSum_norm_sq (u : ExponentialKorobov a b ω) :
    HasSum (fun h ↦ expKorobovWeight a b ω h * ‖u.coeff h‖ ^ 2) (‖u‖ ^ 2) := by
  convert hasSum_sq_korobovNormWeight_mul_norm_coeff u using 2 with h
  rw [mul_pow, korobovNormWeight_sq]

/-- Parseval's norm formula as a `tsum`:
`‖u‖ ^ 2 = ∑' h, expKorobovWeight a b ω h * ‖u.coeff h‖ ^ 2`. -/
theorem norm_sq_eq_tsum (u : ExponentialKorobov a b ω) :
    ‖u‖ ^ 2 = ∑' h, expKorobovWeight a b ω h * ‖u.coeff h‖ ^ 2 :=
  (hasSum_norm_sq u).tsum_eq.symm

/-- Parseval's inner product identity for `ExponentialKorobov a b ω`. -/
theorem hasSum_inner (u v : ExponentialKorobov a b ω) :
    HasSum
      (fun h ↦ ((expKorobovWeight a b ω h : ℝ) : ℂ) * starRingEnd ℂ (u.coeff h) * v.coeff h)
      ⟪u, v⟫_ℂ := by
  rw [← inner_toℓ2 u v]
  convert lp.hasSum_inner (toℓ2 u) (toℓ2 v) using 1
  ext h
  rw [toℓ2_apply, toℓ2_apply, RCLike.inner_apply, map_mul, Complex.conj_ofReal,
    ← korobovNormWeight_sq, Complex.ofReal_pow]
  ring

/-- Each weighted Fourier coefficient is bounded by the Korobov norm:
`korobovNormWeight a b ω h * ‖u.coeff h‖ ≤ ‖u‖`. -/
theorem norm_coeff_le (u : ExponentialKorobov a b ω) (h : Fin d → ℤ) :
    korobovNormWeight a b ω h * ‖u.coeff h‖ ≤ ‖u‖ := by
  have hle := lp.norm_apply_le_norm (by norm_num) (toℓ2 u) h
  simpa only [toℓ2_apply, norm_mul, Complex.norm_real, norm_korobovNormWeight, norm_toℓ2] using hle

private theorem korobovNormWeight_smul_piSingle (a b : Fin d → ℝ) (ω : ℝ) (h m : Fin d → ℤ)
    (c : ℂ) :
    korobovNormWeight a b ω m • Pi.single (M := fun _ : Fin d → ℤ ↦ ℂ) h c m =
      lp.single (E := fun _ : Fin d → ℤ ↦ ℂ) 2 h (korobovNormWeight a b ω h • c) m := by
  rcases eq_or_ne m h with rfl | hm
  · simp
  · simp [hm]

/-- The single-mode Fourier monomial with coefficient `c` at frequency `h` in
`ExponentialKorobov a b ω`. -/
def single (a b : Fin d → ℝ) (ω : ℝ) (h : Fin d → ℤ) (c : ℂ) : ExponentialKorobov a b ω where
  coeff := Pi.single h c
  memℓp := by
    convert lp.memℓp
      (lp.single (E := fun _ : Fin d → ℤ ↦ ℂ) 2 h (korobovNormWeight a b ω h • c)) using 1
    exact funext fun m ↦ korobovNormWeight_smul_piSingle a b ω h m c

theorem single_def (a b : Fin d → ℝ) (ω : ℝ) (h : Fin d → ℤ) (c : ℂ) :
    (single a b ω h c).coeff = Pi.single h c := by rfl

@[simp] theorem single_coeff (a b : Fin d → ℝ) (ω : ℝ) (h m : Fin d → ℤ) (c : ℂ) :
    (single a b ω h c).coeff m = if m = h then c else 0 := by
  simp [single_def, Pi.single_apply]

@[simp] theorem toℓ2_single (a b : Fin d → ℝ) (ω : ℝ) (h : Fin d → ℤ) (c : ℂ) :
    toℓ2 (single a b ω h c) = lp.single 2 h (korobovNormWeight a b ω h • c) :=
  lp.ext (funext fun m ↦ korobovNormWeight_smul_piSingle a b ω h m c)

/-- The Korobov norm of the Fourier monomial `single a b ω h c` is
`korobovNormWeight a b ω h * ‖c‖`. -/
@[simp] theorem norm_single (a b : Fin d → ℝ) (ω : ℝ) (h : Fin d → ℤ) (c : ℂ) :
    ‖single a b ω h c‖ = korobovNormWeight a b ω h * ‖c‖ := by
  rw [← norm_toℓ2, toℓ2_single, lp.norm_single (by norm_num), norm_smul, norm_korobovNormWeight]

@[simp] theorem single_zero (a b : Fin d → ℝ) (ω : ℝ) (h : Fin d → ℤ) :
    single a b ω h 0 = 0 := by ext m; simp

/-- The Fourier series of an element of `ExponentialKorobov a b ω` converges to it in norm. -/
theorem hasSum_single (u : ExponentialKorobov a b ω) :
    HasSum (fun h ↦ single a b ω h (u.coeff h)) u := by
  have hsum := (lp.hasSum_single (p := 2) (by norm_num) (toℓ2 u)).mapL
    ((toℓ2ₗᵢ (a := a) (b := b) (ω := ω)).symm.toContinuousLinearEquiv :
      _ →L[ℂ] ExponentialKorobov a b ω)
  convert hsum using 1
  · funext h
    apply toℓ2Equiv.injective
    simp only [ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
      toℓ2ₗᵢ_symm_apply, toℓ2Equiv_apply, toℓ2_single]
    rw [← toℓ2Equiv_apply, ← toℓ2Equiv_symm_apply, LinearEquiv.apply_symm_apply]
    simp [Complex.real_smul]
  · simp only [ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
      toℓ2ₗᵢ_symm_apply]
    exact (toℓ2Equiv.symm_apply_apply u).symm

/-- `ExponentialKorobov a b ω` is nontrivial for every `a`, `b`, and `ω`, witnessed by
`single a b ω 0 1 ≠ 0`. -/
instance : Nontrivial (ExponentialKorobov a b ω) :=
  ⟨⟨single a b ω 0 1, 0, fun h ↦ by
    have h0 := congrArg (fun u : ExponentialKorobov a b ω ↦ u.coeff 0) h; simp at h0⟩⟩

end KorobovSpace

/-! ### 3. Summability and Continuous Periodic Synthesis -/

section SummabilityAndSynthesis

variable {d : ℕ}

private theorem summable_rpow_abs_int_rpow {q c β : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hc : 0 < c) (hβ : 0 < β) :
    Summable fun z : ℤ ↦ q ^ (c * |(z : ℝ)| ^ β) := by
  have hlog : Real.log q < 0 := Real.log_neg hq0 hq1
  set r : ℝ := c * (-Real.log q)
  have hr : 0 < r := mul_pos hc (neg_pos.2 hlog)
  set m : ℕ := Nat.ceil (2 / β)
  have hm : 2 ≤ (m : ℝ) * β := by
    have hceil : 2 / β ≤ (m : ℝ) := Nat.le_ceil _
    exact (div_le_iff₀ hβ).1 hceil
  refine Summable.of_norm_bounded_eventually
    ((Real.summable_abs_int_rpow (b := 2) one_lt_two).mul_left ((Nat.factorial m : ℝ) / r ^ m)) ?_
  filter_upwards [eventually_cofinite_ne (0 : ℤ)] with z hz
  have hz1 : (1 : ℝ) ≤ |(z : ℝ)| := by
    exact_mod_cast (Int.one_le_abs hz)
  have hzp : 0 < |(z : ℝ)| := lt_of_lt_of_le zero_lt_one hz1
  have hy : 0 ≤ r * |(z : ℝ)| ^ β := mul_nonneg hr.le (Real.rpow_nonneg hzp.le β)
  have hexp_ge :
      r ^ m / (Nat.factorial m : ℝ) * |(z : ℝ)| ^ (2 : ℝ) ≤ Real.exp (r * |(z : ℝ)| ^ β) := by
    have hpow := Real.pow_div_factorial_le_exp (r * |(z : ℝ)| ^ β) hy m
    have hrpow_le : |(z : ℝ)| ^ (2 : ℝ) ≤ (|(z : ℝ)| ^ β) ^ m := by
      rw [← Real.rpow_natCast (|(z : ℝ)| ^ β) m, ← Real.rpow_mul hzp.le, mul_comm]
      exact Real.rpow_le_rpow_of_exponent_le hz1 hm
    calc r ^ m / (Nat.factorial m : ℝ) * |(z : ℝ)| ^ (2 : ℝ)
        ≤ r ^ m / (Nat.factorial m : ℝ) * (|(z : ℝ)| ^ β) ^ m := by gcongr
      _ = (r * |(z : ℝ)| ^ β) ^ m / (Nat.factorial m : ℝ) := by
          rw [div_mul_eq_mul_div, ← mul_pow]
      _ ≤ Real.exp (r * |(z : ℝ)| ^ β) := hpow
  have hexp_pos : 0 < Real.exp (r * |(z : ℝ)| ^ β) := Real.exp_pos _
  have hrpow_eq : q ^ (c * |(z : ℝ)| ^ β) = (Real.exp (r * |(z : ℝ)| ^ β))⁻¹ := by
    rw [Real.rpow_def_of_pos hq0, ← Real.exp_neg]
    congr 1; simp only [r]; ring
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hq0.le _), hrpow_eq, Real.rpow_neg hzp.le]
  have hinv : (Real.exp (r * |(z : ℝ)| ^ β))⁻¹ ≤
      (r ^ m / (Nat.factorial m : ℝ) * |(z : ℝ)| ^ (2 : ℝ))⁻¹ :=
    inv_anti₀ (by positivity) hexp_ge
  refine hinv.trans_eq ?_
  rw [mul_inv, inv_div]

private theorem summable_fin_prod_of_nonneg :
    ∀ {m : ℕ} {f : Fin m → ℤ → ℝ}, (∀ j n, 0 ≤ f j n) → (∀ j, Summable (f j)) →
      Summable fun k : Fin m → ℤ ↦ ∏ j : Fin m, f j (k j)
  | 0, _, _, _ => Summable.of_finite
  | m + 1, f, hnn, hf => by
    have ih := summable_fin_prod_of_nonneg (f := fun j : Fin m ↦ f j.succ)
      (fun j n ↦ hnn j.succ n) (fun j ↦ hf j.succ)
    rw [← (Fin.consEquiv (fun _ : Fin (m + 1) ↦ ℤ)).summable_iff]
    exact ((hf 0).mul_of_nonneg ih (fun n ↦ hnn 0 n)
      (fun k ↦ Finset.prod_nonneg fun j _ ↦ hnn j.succ (k j))).congr fun p ↦ by
      simp [Fin.prod_univ_succ]

/-- The inverse square-root Korobov weights `korobovInvSqrtWeight a b ω` are summable over
`ℤᵈ`. -/
theorem summable_korobovInvSqrtWeight (a b : Fin d → ℝ) (ω : ℝ) :
    Summable (korobovInvSqrtWeight a b ω) := by
  let f : Fin d → ℤ → ℝ := fun j z ↦
    (korobovOmega ω) ^ (korobovPos (a j) / 2 * |(z : ℝ)| ^ korobovPos (b j))
  have hf_sum (j : Fin d) : Summable (f j) :=
    summable_rpow_abs_int_rpow (korobovOmega_pos ω) (korobovOmega_lt_one ω)
      (half_pos (korobovPos_pos (a j))) (korobovPos_pos (b j))
  have heq (h : Fin d → ℤ) : korobovInvSqrtWeight a b ω h = ∏ j : Fin d, f j (h j) := by
    rw [korobovInvSqrtWeight_def, korobovExponentSum_def, Finset.sum_div,
      Real.rpow_sum_of_pos (korobovOmega_pos ω)]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    dsimp only [f]; congr 1; ring
  exact (summable_fin_prod_of_nonneg (fun _ _ ↦ Real.rpow_nonneg (korobovOmega_pos ω).le _)
    hf_sum).congr fun h ↦ (heq h).symm

/-- The reciprocal Korobov weights `(expKorobovWeight a b ω h)⁻¹` are summable over `ℤᵈ`. -/
theorem summable_inv_expKorobovWeight (a b : Fin d → ℝ) (ω : ℝ) :
    Summable fun h ↦ (expKorobovWeight a b ω h)⁻¹ := by
  refine Summable.of_nonneg_of_le (fun h ↦ inv_nonneg.2 (expKorobovWeight_nonneg a b ω h))
    (fun h ↦ ?_) (summable_korobovInvSqrtWeight a b ω)
  rw [← korobovInvSqrtWeight_sq]
  nlinarith [korobovInvSqrtWeight_nonneg a b ω h, korobovInvSqrtWeight_le_one a b ω h]

private theorem summable_norm_coeff_and_tsum_le {a b : Fin d → ℝ} {ω : ℝ}
    (u : ExponentialKorobov a b ω) :
    Summable (fun h ↦ ‖u.coeff h‖) ∧
      ∑' h, ‖u.coeff h‖ ≤ Real.sqrt (∑' h, (expKorobovWeight a b ω h)⁻¹) * ‖u‖ := by
  have hsq (h : Fin d → ℤ) :
      (korobovInvSqrtWeight a b ω h) ^ (2 : ℝ) = (expKorobovWeight a b ω h)⁻¹ := by
    rw [Real.rpow_two, korobovInvSqrtWeight_sq]
  have hg : HasSum (fun h ↦ (korobovNormWeight a b ω h * ‖u.coeff h‖) ^ (2 : ℝ)) (‖u‖ ^ 2) := by
    convert hasSum_norm_sq u using 2 with h; rw [Real.rpow_two, mul_pow, korobovNormWeight_sq]
  obtain ⟨h₁, h₂⟩ := Real.summable_and_inner_le_Lp_mul_Lq_tsum_of_nonneg
    Real.HolderConjugate.two_two (fun h ↦ korobovInvSqrtWeight_nonneg a b ω h)
    (fun h ↦ mul_nonneg (korobovNormWeight_nonneg a b ω h) (norm_nonneg _))
    ((summable_inv_expKorobovWeight a b ω).congr fun h ↦ (hsq h).symm) hg.summable
  have hkey (h : Fin d → ℤ) :
      korobovInvSqrtWeight a b ω h * (korobovNormWeight a b ω h * ‖u.coeff h‖) = ‖u.coeff h‖ := by
    rw [← mul_assoc, korobovInvSqrtWeight_mul_normWeight, one_mul]
  simp only [hkey] at h₁ h₂
  refine ⟨h₁, h₂.trans_eq ?_⟩
  rw [hg.tsum_eq, tsum_congr hsq, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow,
    Real.sqrt_sq (norm_nonneg _)]

/-- Every element of `ExponentialKorobov a b ω` has absolutely summable Fourier coefficients. -/
theorem summable_norm_coeff {a b : Fin d → ℝ} {ω : ℝ} (u : ExponentialKorobov a b ω) :
    Summable fun h ↦ ‖u.coeff h‖ :=
  (summable_norm_coeff_and_tsum_le u).1

/-- The `ℓ¹` Fourier norm of `u : ExponentialKorobov a b ω` is bounded by
`√(∑' h, (expKorobovWeight a b ω h)⁻¹) * ‖u‖`. -/
theorem tsum_norm_coeff_le {a b : Fin d → ℝ} {ω : ℝ} (u : ExponentialKorobov a b ω) :
    ∑' h, ‖u.coeff h‖ ≤ Real.sqrt (∑' h, (expKorobovWeight a b ω h)⁻¹) * ‖u‖ :=
  (summable_norm_coeff_and_tsum_le u).2

/-- Pointwise Fourier synthesis `korobovEval u x = ∑' h, u.coeff h * PeriodicBox.boxChar 0 1 h x`
for `u : ExponentialKorobov a b ω`. -/
def korobovEval {a b : Fin d → ℝ} {ω : ℝ} (u : ExponentialKorobov a b ω) (x : Fin d → ℝ) : ℂ :=
  ∑' h : Fin d → ℤ, u.coeff h * PeriodicBox.boxChar 0 1 h x

theorem korobovEval_def {a b : Fin d → ℝ} {ω : ℝ} (u : ExponentialKorobov a b ω)
    (x : Fin d → ℝ) :
    korobovEval u x = ∑' h : Fin d → ℤ, u.coeff h * PeriodicBox.boxChar 0 1 h x := by rfl

private theorem summable_coeff_mul_boxChar {a b : Fin d → ℝ} {ω : ℝ}
    (u : ExponentialKorobov a b ω) (x : Fin d → ℝ) :
    Summable fun h ↦ u.coeff h * PeriodicBox.boxChar 0 1 h x :=
  (summable_norm_coeff u).of_norm_bounded fun h ↦ by
    rw [norm_mul, PeriodicBox.norm_boxChar, mul_one]

/-- The Fourier series defining `korobovEval u x` converges unconditionally at every `x : ℝᵈ`. -/
theorem hasSum_korobovEval {a b : Fin d → ℝ} {ω : ℝ} (u : ExponentialKorobov a b ω)
    (x : Fin d → ℝ) :
    HasSum (fun h ↦ u.coeff h * PeriodicBox.boxChar 0 1 h x) (korobovEval u x) :=
  (summable_coeff_mul_boxChar u x).hasSum

/-- Pointwise uniform bound
`‖korobovEval u x‖ ≤ √(∑' h, (expKorobovWeight a b ω h)⁻¹) * ‖u‖`. -/
theorem norm_korobovEval_le {a b : Fin d → ℝ} {ω : ℝ} (u : ExponentialKorobov a b ω)
    (x : Fin d → ℝ) :
    ‖korobovEval u x‖ ≤ Real.sqrt (∑' h, (expKorobovWeight a b ω h)⁻¹) * ‖u‖ := by
  have hsn : Summable fun h ↦ ‖u.coeff h * PeriodicBox.boxChar 0 1 h x‖ := by
    simpa only [norm_mul, PeriodicBox.norm_boxChar, mul_one] using summable_norm_coeff u
  refine (norm_tsum_le_tsum_norm hsn).trans ?_
  simpa only [norm_mul, PeriodicBox.norm_boxChar, mul_one] using tsum_norm_coeff_le u

/-- The pointwise Fourier synthesis `korobovEval u` is continuous on `ℝᵈ`. -/
theorem continuous_korobovEval {a b : Fin d → ℝ} {ω : ℝ} (u : ExponentialKorobov a b ω) :
    Continuous (korobovEval u) :=
  continuous_tsum (fun h ↦ continuous_const.mul (PeriodicBox.continuous_boxChar 0 1 h))
    (summable_norm_coeff u) fun h x ↦ by rw [norm_mul, PeriodicBox.norm_boxChar, mul_one]

/-- The pointwise Fourier synthesis `korobovEval u` is `ℤᵈ`-periodic on `ℝᵈ`. -/
theorem korobovEval_periodic {a b : Fin d → ℝ} {ω : ℝ} (u : ExponentialKorobov a b ω)
    (x : Fin d → ℝ) (n : Fin d → ℤ) :
    korobovEval u (fun j ↦ x j + (n j : ℝ)) = korobovEval u x := by
  rw [korobovEval_def, korobovEval_def]
  refine tsum_congr fun h ↦ ?_
  congr 1
  simpa using PeriodicBox.boxChar_periodic (a := (0 : Fin d → ℝ)) (b := 1)
    (fun _ ↦ zero_lt_one) h x n

@[simp] theorem korobovEval_zero (a b : Fin d → ℝ) (ω : ℝ) (x : Fin d → ℝ) :
    korobovEval (0 : ExponentialKorobov a b ω) x = 0 := by simp [korobovEval_def]

/-- Pointwise additivity of `korobovEval`. -/
theorem korobovEval_add {a b : Fin d → ℝ} {ω : ℝ} (u v : ExponentialKorobov a b ω)
    (x : Fin d → ℝ) :
    korobovEval (u + v) x = korobovEval u x + korobovEval v x := by
  rw [korobovEval_def, korobovEval_def, korobovEval_def,
    ← (summable_coeff_mul_boxChar u x).tsum_add (summable_coeff_mul_boxChar v x)]
  exact tsum_congr fun h ↦ by simp [add_mul]

/-- Pointwise subtractivity of `korobovEval`. -/
theorem korobovEval_sub {a b : Fin d → ℝ} {ω : ℝ} (u v : ExponentialKorobov a b ω)
    (x : Fin d → ℝ) :
    korobovEval (u - v) x = korobovEval u x - korobovEval v x := by
  rw [korobovEval_def, korobovEval_def, korobovEval_def,
    ← (summable_coeff_mul_boxChar u x).tsum_sub (summable_coeff_mul_boxChar v x)]
  exact tsum_congr fun h ↦ by simp [sub_mul]

/-- Pointwise negation of `korobovEval`. -/
theorem korobovEval_neg {a b : Fin d → ℝ} {ω : ℝ} (u : ExponentialKorobov a b ω)
    (x : Fin d → ℝ) :
    korobovEval (-u) x = -korobovEval u x := by
  rw [korobovEval_def, korobovEval_def, ← tsum_neg]; exact tsum_congr fun h ↦ by simp

/-- Pointwise scalar multiplication of `korobovEval`. -/
theorem korobovEval_smul {a b : Fin d → ℝ} {ω : ℝ} (c : ℂ) (u : ExponentialKorobov a b ω)
    (x : Fin d → ℝ) :
    korobovEval (c • u) x = c * korobovEval u x := by
  rw [korobovEval_def, korobovEval_def, ← tsum_mul_left]
  exact tsum_congr fun h ↦ by simp [mul_assoc]

@[simp] theorem korobovEval_single (a b : Fin d → ℝ) (ω : ℝ) (h : Fin d → ℤ) (c : ℂ)
    (x : Fin d → ℝ) :
    korobovEval (single a b ω h c) x = c * PeriodicBox.boxChar 0 1 h x := by
  rw [korobovEval_def, tsum_eq_single h fun m hm ↦ by simp [hm]]; simp

end SummabilityAndSynthesis

/-! ### 4. Embedding into `PeriodicBoxSobolev`, `L²([0, 1]^d)`, and Compactness -/

section EmbeddingAndSpectral

variable {d : ℕ}

private theorem periodicBox_normWeight_unit_zero (h : Fin d → ℤ) :
    PeriodicBox.normWeight (fun _ : Fin d ↦ (1 : ℝ) - 0) 0 h = 1 := by
  rw [PeriodicBox.normWeight_def, PeriodicBox.sobolevWeight_zero_left, mul_one,
    PeriodicBox.boxVol_def]
  have hprod : ∏ _j : Fin d, PeriodicBox.safeLen ((1 : ℝ) - 0) = 1 := by
    refine Finset.prod_eq_one fun _ _ ↦ ?_
    rw [PeriodicBox.safeLen_of_pos (by norm_num)]
    norm_num
  rw [hprod, Real.sqrt_one]

private theorem korobov_coeff_memℓp_unit {a b : Fin d → ℝ} {ω : ℝ}
    (u : ExponentialKorobov a b ω) :
    Memℓp (fun h ↦ PeriodicBox.normWeight (fun _ : Fin d ↦ (1 : ℝ) - 0) 0 h • u.coeff h) 2 := by
  refine u.memℓp.mono' fun h ↦ ?_
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (PeriodicBox.normWeight_nonneg _ _ _),
    periodicBox_normWeight_unit_zero, one_mul, norm_korobovNormWeight]
  exact le_mul_of_one_le_left (norm_nonneg _) (one_le_korobovNormWeight a b ω h)

private theorem norm_korobovToPeriodicSobolev_aux {a b : Fin d → ℝ} {ω : ℝ}
    (u : ExponentialKorobov a b ω) :
    ‖(⟨u.coeff, korobov_coeff_memℓp_unit u⟩ :
        PeriodicBox.PeriodicBoxSobolev (fun _ : Fin d ↦ (1 : ℝ) - 0) 0)‖ ≤ 1 * ‖u‖ := by
  rw [one_mul]
  let v : PeriodicBox.PeriodicBoxSobolev (fun _ : Fin d ↦ (1 : ℝ) - 0) 0 :=
    ⟨u.coeff, korobov_coeff_memℓp_unit u⟩
  have hv_sq : HasSum (fun h ↦ ‖u.coeff h‖ ^ 2) (‖v‖ ^ 2) := by
    convert PeriodicBox.hasSum_norm_sq v using 2 with h
    rw [PeriodicBox.boxVol_def]
    have hprod : ∏ _j : Fin d, PeriodicBox.safeLen ((1 : ℝ) - 0) = 1 := by
      refine Finset.prod_eq_one fun _ _ ↦ ?_
      rw [PeriodicBox.safeLen_of_pos (by norm_num)]
      norm_num
    rw [hprod, Real.rpow_zero, mul_one, one_mul]
  have hsq : ‖v‖ ^ 2 ≤ ‖u‖ ^ 2 := by
    refine hasSum_le (fun h ↦ ?_) hv_sq (hasSum_norm_sq u)
    exact le_mul_of_one_le_left (sq_nonneg _) (one_le_expKorobovWeight a b ω h)
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 hsq

/-- Continuous linear embedding from `ExponentialKorobov a b ω` into the periodic `L²`-Sobolev
space `PeriodicBox.PeriodicBoxSobolev (fun _ ↦ 1 - 0) 0` on `[0, 1]^d`. -/
def korobovToPeriodicSobolev (a b : Fin d → ℝ) (ω : ℝ) :
    ExponentialKorobov a b ω →L[ℂ] PeriodicBox.PeriodicBoxSobolev (fun _ : Fin d ↦ (1 : ℝ) - 0) 0 :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ ⟨u.coeff, korobov_coeff_memℓp_unit u⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1 norm_korobovToPeriodicSobolev_aux

theorem korobovToPeriodicSobolev_def (a b : Fin d → ℝ) (ω : ℝ) (u : ExponentialKorobov a b ω) :
    (korobovToPeriodicSobolev a b ω u).coeff = u.coeff := by rfl

@[simp] theorem korobovToPeriodicSobolev_coeff (a b : Fin d → ℝ) (ω : ℝ)
    (u : ExponentialKorobov a b ω) (h : Fin d → ℤ) :
    (korobovToPeriodicSobolev a b ω u).coeff h = u.coeff h := by rfl

@[simp] theorem korobovToPeriodicSobolev_single (a b : Fin d → ℝ) (ω : ℝ) (h : Fin d → ℤ)
    (c : ℂ) :
    korobovToPeriodicSobolev a b ω (single a b ω h c) =
      PeriodicBox.single (fun _ : Fin d ↦ (1 : ℝ) - 0) 0 h c := by
  ext m; simp

/-- Pointwise contraction bound `‖korobovToPeriodicSobolev a b ω u‖ ≤ ‖u‖`. -/
theorem norm_korobovToPeriodicSobolev_apply_le (a b : Fin d → ℝ) (ω : ℝ)
    (u : ExponentialKorobov a b ω) :
    ‖korobovToPeriodicSobolev a b ω u‖ ≤ ‖u‖ := by
  have h := norm_korobovToPeriodicSobolev_aux u
  rwa [one_mul] at h

/-- Operator-norm bound `‖korobovToPeriodicSobolev a b ω‖ ≤ 1`. -/
theorem opNorm_korobovToPeriodicSobolev_le (a b : Fin d → ℝ) (ω : ℝ) :
    ‖korobovToPeriodicSobolev a b ω‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ by
    rw [one_mul]; exact norm_korobovToPeriodicSobolev_apply_le a b ω u

/-- `korobovToPeriodicSobolev a b ω` is injective. -/
theorem korobovToPeriodicSobolev_injective (a b : Fin d → ℝ) (ω : ℝ) :
    Function.Injective (korobovToPeriodicSobolev a b ω) :=
  fun _ _ huv ↦ ExponentialKorobov.ext <| funext fun h ↦ by
    simpa only [korobovToPeriodicSobolev_coeff] using
      congrArg (fun w : PeriodicBox.PeriodicBoxSobolev (fun _ : Fin d ↦ (1 : ℝ) - 0) 0 ↦ w.coeff h)
        huv

/-- Continuous linear embedding from `ExponentialKorobov a b ω` into `L²((0, 1)^d, volume)`. -/
def korobovToL2 (a b : Fin d → ℝ) (ω : ℝ) :
    ExponentialKorobov a b ω →L[ℂ]
      Lp ℂ 2 (MeasureTheory.volume.restrict (PeriodicBox.boxDomain (0 : Fin d → ℝ) 1)) :=
  ((PeriodicBox.toL2 (0 : Fin d → ℝ) 1 fun _ ↦ zero_lt_one).toContinuousLinearEquiv :
    _ →L[ℂ] _).comp (korobovToPeriodicSobolev a b ω)

theorem korobovToL2_def (a b : Fin d → ℝ) (ω : ℝ) :
    korobovToL2 a b ω =
      ((PeriodicBox.toL2 (0 : Fin d → ℝ) 1 fun _ ↦ zero_lt_one).toContinuousLinearEquiv :
        _ →L[ℂ] _).comp (korobovToPeriodicSobolev a b ω) := by rfl

/-- Application formula for `korobovToL2 a b ω`. -/
theorem korobovToL2_apply (a b : Fin d → ℝ) (ω : ℝ) (u : ExponentialKorobov a b ω) :
    korobovToL2 a b ω u =
      PeriodicBox.toL2 (0 : Fin d → ℝ) 1 (fun _ ↦ zero_lt_one)
        (korobovToPeriodicSobolev a b ω u) := by rfl

@[simp] theorem boxFourierCoeff_korobovToL2 (a b : Fin d → ℝ) (ω : ℝ)
    (u : ExponentialKorobov a b ω) (h : Fin d → ℤ) :
    PeriodicBox.boxFourierCoeff 0 1 (korobovToL2 a b ω u) h = u.coeff h := by
  rw [korobovToL2_apply, PeriodicBox.boxFourierCoeff_toL2, korobovToPeriodicSobolev_coeff]

/-- `korobovToL2` maps `single a b ω h c` to `x ↦ c * PeriodicBox.boxChar 0 1 h x` almost
everywhere on `boxDomain 0 1`. -/
theorem korobovToL2_single (a b : Fin d → ℝ) (ω : ℝ) (h : Fin d → ℤ) (c : ℂ) :
    (korobovToL2 a b ω (single a b ω h c) : (Fin d → ℝ) → ℂ) =ᵐ[
      MeasureTheory.volume.restrict (PeriodicBox.boxDomain (0 : Fin d → ℝ) 1)]
      fun x ↦ c * PeriodicBox.boxChar 0 1 h x := by
  rw [korobovToL2_apply, korobovToPeriodicSobolev_single]
  exact PeriodicBox.toL2_single 0 1 (fun _ ↦ zero_lt_one) h c

/-- Pointwise norm bound `‖korobovToL2 a b ω u‖ ≤ ‖u‖`. -/
theorem norm_korobovToL2_apply_le (a b : Fin d → ℝ) (ω : ℝ) (u : ExponentialKorobov a b ω) :
    ‖korobovToL2 a b ω u‖ ≤ ‖u‖ := by
  rw [korobovToL2_apply, PeriodicBox.norm_toL2]
  exact norm_korobovToPeriodicSobolev_apply_le a b ω u

/-- Operator norm of `korobovToL2 a b ω` is `1`. -/
@[simp] theorem opNorm_korobovToL2 (a b : Fin d → ℝ) (ω : ℝ) :
    ‖korobovToL2 a b ω‖ = 1 := by
  refine le_antisymm
    (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ by
      rw [one_mul]; exact norm_korobovToL2_apply_le a b ω u) ?_
  have h1 : ‖single a b ω 0 1‖ = 1 := by simp
  have h2 : ‖korobovToL2 a b ω (single a b ω 0 1)‖ = 1 := by
    rw [korobovToL2_apply, PeriodicBox.norm_toL2, korobovToPeriodicSobolev_single,
      PeriodicBox.norm_single, periodicBox_normWeight_unit_zero, one_mul, norm_one]
  simpa only [h1, h2, mul_one] using (korobovToL2 a b ω).le_opNorm (single a b ω 0 1)

/-- `korobovToL2 a b ω` is injective. -/
theorem korobovToL2_injective (a b : Fin d → ℝ) (ω : ℝ) :
    Function.Injective (korobovToL2 a b ω) :=
  (PeriodicBox.toL2 (0 : Fin d → ℝ) 1 (fun _ ↦ zero_lt_one)).injective.comp
    (korobovToPeriodicSobolev_injective a b ω)

private theorem boxFourierCoeff_congr_ae_unit {f g : (Fin d → ℝ) → ℂ}
    (h : f =ᵐ[MeasureTheory.volume.restrict (PeriodicBox.boxDomain (0 : Fin d → ℝ) 1)] g)
    (k : Fin d → ℤ) :
    PeriodicBox.boxFourierCoeff (0 : Fin d → ℝ) 1 f k =
      PeriodicBox.boxFourierCoeff (0 : Fin d → ℝ) 1 g k := by
  rw [PeriodicBox.boxFourierCoeff_def, PeriodicBox.boxFourierCoeff_def]
  congr 1; exact integral_congr_ae (h.mono fun x hx ↦ by dsimp only; rw [hx])

/-- The box Fourier coefficients of `korobovEval u` recover `u.coeff`. -/
@[simp] theorem boxFourierCoeff_korobovEval {a b : Fin d → ℝ} {ω : ℝ}
    (u : ExponentialKorobov a b ω) (k : Fin d → ℤ) :
    PeriodicBox.boxFourierCoeff 0 1 (korobovEval u) k = u.coeff k := by
  have : IsFiniteMeasure
      (MeasureTheory.volume.restrict (PeriodicBox.boxDomain (0 : Fin d → ℝ) 1)) :=
    PeriodicBox.isFiniteMeasure_boxDomain (fun _ ↦ zero_lt_one)
  let μ := MeasureTheory.volume.restrict (PeriodicBox.boxDomain (0 : Fin d → ℝ) 1)
  let F : (Fin d → ℤ) → (Fin d → ℝ) → ℂ := fun m x ↦
    u.coeff m * PeriodicBox.boxChar 0 1 m x * starRingEnd ℂ (PeriodicBox.boxChar 0 1 k x)
  have hF_int (m : Fin d → ℤ) : Integrable (F m) μ :=
    Integrable.of_bound
      ((continuous_const.mul (PeriodicBox.continuous_boxChar 0 1 m)).mul
        (Complex.continuous_conj.comp
          (PeriodicBox.continuous_boxChar 0 1 k))).aestronglyMeasurable
      ‖u.coeff m‖ (Eventually.of_forall fun x ↦ by simp [F])
  have hF_sum : Summable fun m ↦ ∫ x, ‖F m x‖ ∂μ := by
    have hnorm (m : Fin d → ℤ) : ∫ x, ‖F m x‖ ∂μ = ‖u.coeff m‖ * μ.real Set.univ := by
      simp_rw [show ∀ x, ‖F m x‖ = ‖u.coeff m‖ from fun x ↦ by simp [F], integral_const,
        smul_eq_mul, mul_comm]
    simpa only [hnorm] using (summable_norm_coeff u).mul_right (μ.real Set.univ)
  have heq :
      (fun x ↦ korobovEval u x * starRingEnd ℂ (PeriodicBox.boxChar 0 1 k x)) =
        fun x ↦ ∑' m, F m x :=
    funext fun x ↦ by rw [korobovEval_def, ← tsum_mul_right]
  rw [PeriodicBox.boxFourierCoeff_def, heq,
    ← integral_tsum_of_summable_integral_norm hF_int hF_sum, ← tsum_mul_left]
  have hterm (m : Fin d → ℤ) :
      ((PeriodicBox.boxVol (fun i : Fin d ↦ (1 : Fin d → ℝ) i - (0 : Fin d → ℝ) i) : ℝ) : ℂ)⁻¹ *
          ∫ x, F m x ∂μ =
        u.coeff m * if k = m then 1 else 0 := by
    have hmul : (∫ x, F m x ∂μ) =
        u.coeff m * ∫ x, PeriodicBox.boxChar 0 1 m x *
          starRingEnd ℂ (PeriodicBox.boxChar 0 1 k x) ∂μ := by
      rw [← integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall fun x ↦ by simp [F, mul_assoc])
    rw [hmul, mul_left_comm, ← PeriodicBox.boxFourierCoeff_def,
      PeriodicBox.boxFourierCoeff_boxChar 0 1 (fun _ ↦ zero_lt_one) m k]
  rw [tsum_congr hterm, tsum_eq_single k fun m hm ↦ by simp [Ne.symm hm]]; simp

/-- `korobovToL2 a b ω u` agrees almost everywhere on `(0, 1)^d` with the continuous periodic
synthesis `korobovEval u`. -/
theorem korobovToL2_ae_eq_korobovEval {a b : Fin d → ℝ} {ω : ℝ} (u : ExponentialKorobov a b ω) :
    (korobovToL2 a b ω u : (Fin d → ℝ) → ℂ) =ᵐ[
      MeasureTheory.volume.restrict (PeriodicBox.boxDomain (0 : Fin d → ℝ) 1)] korobovEval u := by
  have : IsFiniteMeasure
      (MeasureTheory.volume.restrict (PeriodicBox.boxDomain (0 : Fin d → ℝ) 1)) :=
    PeriodicBox.isFiniteMeasure_boxDomain (fun _ ↦ zero_lt_one)
  have hmem : MemLp (korobovEval u) 2
      (MeasureTheory.volume.restrict (PeriodicBox.boxDomain (0 : Fin d → ℝ) 1)) :=
    MemLp.of_bound (continuous_korobovEval u).aestronglyMeasurable
      (Real.sqrt (∑' h, (expKorobovWeight a b ω h)⁻¹) * ‖u‖)
      (Eventually.of_forall (norm_korobovEval_le u))
  have hL2 : korobovToL2 a b ω u = hmem.toLp (korobovEval u) := by
    rw [korobovToL2_apply]
    apply (PeriodicBox.toL2 (0 : Fin d → ℝ) 1 (fun _ ↦ zero_lt_one)).symm.injective
    ext k
    rw [LinearIsometryEquiv.symm_apply_apply, korobovToPeriodicSobolev_coeff,
      PeriodicBox.toL2_symm_coeff, boxFourierCoeff_congr_ae_unit hmem.coeFn_toLp,
      boxFourierCoeff_korobovEval]
  rw [hL2]; exact hmem.coeFn_toLp

/-- Canonical orthonormal Hilbert basis of `ExponentialKorobov a b ω` indexed by `Fin d → ℤ`. -/
def korobovBasis (a b : Fin d → ℝ) (ω : ℝ) :
    HilbertBasis (Fin d → ℤ) ℂ (ExponentialKorobov a b ω) :=
  HilbertBasis.ofRepr toℓ2ₗᵢ

theorem korobovBasis_def (a b : Fin d → ℝ) (ω : ℝ) :
    korobovBasis a b ω = HilbertBasis.ofRepr toℓ2ₗᵢ := by rfl

@[simp] theorem korobovBasis_apply (a b : Fin d → ℝ) (ω : ℝ) (h : Fin d → ℤ) :
    korobovBasis a b ω h = single a b ω h (korobovInvSqrtWeight a b ω h) := by
  ext m
  rw [← (korobovBasis a b ω).repr_symm_single h]
  change (toℓ2ₗᵢ.symm (lp.single 2 h 1)).coeff m =
    (single a b ω h (korobovInvSqrtWeight a b ω h)).coeff m
  rw [toℓ2ₗᵢ_symm_apply, ofℓ2_coeff, lp.single_apply, Pi.single_apply, single_coeff]
  split_ifs with hm
  · rw [hm, mul_one, ← Complex.ofReal_inv, inv_korobovNormWeight]
  · simp

private theorem korobovToL2_korobovBasis_pairwise_inner_eq_zero (a b : Fin d → ℝ) (ω : ℝ) :
    Pairwise fun h₁ h₂ : Fin d → ℤ ↦
      ⟪korobovToL2 a b ω (korobovBasis a b ω h₁), korobovToL2 a b ω (korobovBasis a b ω h₂)⟫_ℂ =
        0 := by
  intro h₁ h₂ hne
  rw [korobovToL2_apply, korobovToL2_apply, PeriodicBox.inner_toL2, korobovBasis_apply,
    korobovBasis_apply, korobovToPeriodicSobolev_single, korobovToPeriodicSobolev_single]
  have hsum := PeriodicBox.hasSum_inner
    (PeriodicBox.single (fun _ : Fin d ↦ (1 : ℝ) - 0) 0 h₁ (korobovInvSqrtWeight a b ω h₁))
    (PeriodicBox.single (fun _ : Fin d ↦ (1 : ℝ) - 0) 0 h₂ (korobovInvSqrtWeight a b ω h₂))
  have hzero :
      HasSum (fun _ : Fin d → ℤ ↦ (0 : ℂ))
        ⟪PeriodicBox.single (fun _ : Fin d ↦ (1 : ℝ) - 0) 0 h₁ (korobovInvSqrtWeight a b ω h₁),
         PeriodicBox.single (fun _ : Fin d ↦ (1 : ℝ) - 0) 0 h₂
           (korobovInvSqrtWeight a b ω h₂)⟫_ℂ := by
    convert hsum using 1
    ext m
    simp only [PeriodicBox.single_coeff]
    rcases eq_or_ne m h₁ with rfl | hm₁
    · simp [hne]
    · simp [hm₁]
  exact hzero.unique hasSum_zero

private theorem norm_korobovToL2_korobovBasis (a b : Fin d → ℝ) (ω : ℝ) (h : Fin d → ℤ) :
    ‖korobovToL2 a b ω (korobovBasis a b ω h)‖ = korobovInvSqrtWeight a b ω h := by
  rw [korobovToL2_apply, PeriodicBox.norm_toL2, korobovBasis_apply, korobovToPeriodicSobolev_single,
    PeriodicBox.norm_single, periodicBox_normWeight_unit_zero, one_mul, Complex.norm_real,
    Real.norm_of_nonneg (korobovInvSqrtWeight_nonneg a b ω h)]

/-- **Exact singular value formula**: the `n`-th approximation/singular value of `korobovToL2 a b ω`
equals the `n`-th term of `TauCeti.decreasingRearrangement (korobovInvSqrtWeight a b ω)`. -/
theorem singularValue_korobovToL2 (a b : Fin d → ℝ) (ω : ℝ) (n : ℕ) :
    ((korobovToL2 a b ω).singularValue n : ℝ) =
      TauCeti.decreasingRearrangement (korobovInvSqrtWeight a b ω) n := by
  rw [(korobovBasis a b ω).singularValue_eq_decreasingRearrangement
    (korobovToL2_korobovBasis_pairwise_inner_eq_zero a b ω) n]
  simp_rw [norm_korobovToL2_korobovBasis]

/-- The inverse square-root Korobov weights tend to `0` along the cofinite filter on `ℤᵈ`. -/
theorem tendsto_korobovInvSqrtWeight_cofinite (a b : Fin d → ℝ) (ω : ℝ) :
    Tendsto (korobovInvSqrtWeight a b ω) cofinite (𝓝 0) :=
  (summable_korobovInvSqrtWeight a b ω).tendsto_cofinite_zero

/-- **Compactness of the Korobov-to-`L²` embedding**: `korobovToL2 a b ω` is a compact
operator for every dimension `d` and parameter choice `a, b, ω`. -/
theorem isCompactOperator_korobovToL2 (a b : Fin d → ℝ) (ω : ℝ) :
    IsCompactOperator (korobovToL2 a b ω) := by
  refine ContinuousLinearMap.isCompactOperator_of_tendsto_singularValue ?_
  rw [← NNReal.tendsto_coe]
  simpa only [singularValue_korobovToL2, NNReal.coe_zero] using
    TauCeti.tendsto_decreasingRearrangement (tendsto_korobovInvSqrtWeight_cofinite a b ω)

/-- **Strict positivity of all singular values** in positive dimension `1 ≤ d`: for every `n : ℕ`,
`0 < (korobovToL2 a b ω).singularValue n`. -/
theorem singularValue_korobovToL2_pos (a b : Fin d → ℝ) (ω : ℝ) (hd : 1 ≤ d) (n : ℕ) :
    0 < (korobovToL2 a b ω).singularValue n := by
  rw [← NNReal.coe_pos, singularValue_korobovToL2]
  have hbdd : BddAbove (Set.range (korobovInvSqrtWeight a b ω)) :=
    ⟨1, Set.forall_mem_range.2 (korobovInvSqrtWeight_le_one a b ω)⟩
  rw [TauCeti.lt_decreasingRearrangement_iff hbdd le_rfl n]
  let inj : ℕ → Fin d → ℤ := fun k j ↦ if j = ⟨0, hd⟩ then (k : ℤ) else 0
  have hinj : Function.Injective inj := fun k₁ k₂ hk ↦ by
    have hk0 := congrFun hk ⟨0, hd⟩
    simpa [inj] using hk0
  refine ⟨(Finset.range (n + 1)).image inj, ?_, fun h _ ↦ korobovInvSqrtWeight_pos a b ω h⟩
  rw [Finset.card_image_of_injective _ hinj, Finset.card_range]

/-- Concrete witness for the Korobov singular-value formula: for `d = 1`, `a = 1`, `b = 2`, and
`ω = 1 / 2`, the zeroth singular value of `korobovToL2` equals `1`. -/
theorem korobovToL2_singularValue_zero_witness :
    (korobovToL2 (fun _ : Fin 1 ↦ (1 : ℝ)) (fun _ : Fin 1 ↦ (2 : ℝ)) (1 / 2)).singularValue 0 =
      1 := by
  rw [ContinuousLinearMap.singularValue_zero]
  exact NNReal.coe_injective (by simp [opNorm_korobovToL2])

/-- Concrete nontrivial witness for `singularValue_korobovToL2`: for `d = 1`, `a = 1`, `b = 2`,
and `ω = 1 / 2`, the first positive-frequency singular value `a₁` equals `√(1 / 2)`. -/
theorem korobovToL2_singularValue_one_witness :
    ((korobovToL2 (fun _ : Fin 1 ↦ (1 : ℝ)) (fun _ : Fin 1 ↦ (2 : ℝ)) (1 / 2)).singularValue 1 :
        ℝ) =
      Real.sqrt (1 / 2) := by
  let a : Fin 1 → ℝ := fun _ ↦ 1
  let b : Fin 1 → ℝ := fun _ ↦ 2
  let h₁ : Fin 1 → ℤ := fun _ ↦ 1
  have hne : (0 : Fin 1 → ℤ) ≠ h₁ := fun h ↦ by
    have h0 := congrFun h 0; simp [h₁] at h0
  have hval (h : Fin 1 → ℤ) :
      korobovInvSqrtWeight a b (1 / 2) h = (1 / 2 : ℝ) ^ (|(h 0 : ℝ)| ^ (2 : ℝ) / 2) := by
    rw [korobovInvSqrtWeight_of_pos (fun _ ↦ zero_lt_one) (fun _ ↦ zero_lt_two) (by norm_num)
      (by norm_num)]
    simp only [Fin.sum_univ_one, one_mul]
  have hr0 : korobovInvSqrtWeight a b (1 / 2) 0 = 1 := korobovInvSqrtWeight_zero a b (1 / 2)
  have hr1 : korobovInvSqrtWeight a b (1 / 2) h₁ = Real.sqrt (1 / 2) := by
    rw [hval]
    simp [h₁, Real.sqrt_eq_rpow]
  have hbdd : BddAbove (Set.range (korobovInvSqrtWeight a b (1 / 2))) :=
    ⟨1, Set.forall_mem_range.2 (korobovInvSqrtWeight_le_one a b (1 / 2))⟩
  rw [singularValue_korobovToL2]
  refine le_antisymm ?_ ?_
  · refine TauCeti.decreasingRearrangement_le_of_card_le (Real.sqrt_nonneg _)
      (s := {(0 : Fin 1 → ℤ)}) (by simp) fun h hh ↦ ?_
    have hh0 : h 0 ≠ 0 := fun h0 ↦ hh (Finset.mem_singleton.2 (funext fun j ↦ by
      rw [Fin.eq_zero j]; exact h0))
    have habs : (1 : ℝ) ≤ |(h 0 : ℝ)| := by exact_mod_cast Int.one_le_abs hh0
    have hexp : (1 / 2 : ℝ) ≤ |(h 0 : ℝ)| ^ (2 : ℝ) / 2 := by
      have hsq : (1 : ℝ) ≤ |(h 0 : ℝ)| ^ (2 : ℝ) := Real.one_le_rpow habs (by norm_num)
      linarith
    rw [hval, Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hexp
  · refine TauCeti.le_decreasingRearrangement hbdd (s := {0, h₁})
      (Finset.card_pair hne) fun h hh ↦ ?_
    rcases Finset.mem_insert.1 hh with rfl | hh1
    · rw [hr0]; exact Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
    · rw [Finset.mem_singleton.1 hh1, hr1]

end EmbeddingAndSpectral

end QMC
