/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.ODE.Floquet
public import Mathlib.Analysis.Fourier.AddCircle

import PaperLib.Analysis.BanachAlgebra.ExponentialSurjectivity
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import TauCeti.Analysis.Fourier.FourierCoeffOn
import TauCeti.Analysis.Fourier.Uniqueness
import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.MeasureTheory.Function.LpSeminorm.ContinuousOn

/-!
# Complex Matrix Floquet Theory, Folding Numbers, and Perturbative Floquet Expansions

This module extends the real Banach-algebra Floquet theory of `PaperLib.Analysis.ODE.Floquet`
to complex matrix periodic linear differential equations `x'(t) = A(t) x(t)`, develops the
time-Brillouin zone folding decomposition modulo a modulation frequency `Ω > 0`, and proves the
exact first- and second-order perturbative Floquet matrix formulas for diagonal constant
unperturbed systems.

## Main declarations

* `TauCeti.exists_isFloquetRepresentation_of_continuous_periodic`: unconditional complex matrix
  Floquet decomposition over a single period `T ≠ 0`, producing `(P, Q)` with
  `TauCeti.IsFloquetRepresentation A T P Q`, `P 0 = 1`, and
  `∀ t, HasDerivAt P (A t * P t - P t * Q) t`.
* `TauCeti.hasDerivAt_dysonSeriesLeft_mulVec_complex`,
  `TauCeti.eq_dysonSeriesLeft_mulVec_complex`,
  `TauCeti.exists_ne_zero_hasDerivAt_mulVec_and_add_eq_smul_iff_complex`: complex matrix vector
  propagator characterization and Bloch–Floquet multiplier equivalence over `ℂ`.
* `TauCeti.foldingNumber`, `TauCeti.foldedFreq`: unique decomposition of `ω : ℝ` modulo `Ω > 0`
  into `ω = foldedFreq Ω ω + foldingNumber Ω ω * Ω` with `foldedFreq Ω ω ∈ [-Ω / 2, Ω / 2)`, with
  `TauCeti.foldingNumber_def`, `TauCeti.foldedFreq_def`, `TauCeti.foldingNumber_spec`,
  `TauCeti.eq_of_folding_decomp`, `TauCeti.floquetDenominator_eq_zero_iff`, and
  `TauCeti.floquetDenominator_ne_zero`.
* `TauCeti.floquetUnperturbedFactor`, `TauCeti.floquetFirstOrderEntry`,
  `TauCeti.floquetSecondOrderEntry`: canonical diagonal periodic phase factor `P₀(t)` and the
  first- and second-order perturbative Floquet matrix entry formulas.
* `TauCeti.floquetFirstOrder_eq_of_ode`, `TauCeti.floquetFirstOrder_eq_of_ode_finset`,
  `TauCeti.floquetSecondOrder_eq_of_ode`, `TauCeti.floquetSecondOrder_eq_of_ode_finset`: exact
  derivations of the first- and second-order Floquet matrix entries from the periodic perturbation
  ODE hierarchy (both in full `C¹` Fourier series generality and in finite-support trigonometric
  polynomial form).
* `TauCeti.exists_fin_two_complex_floquet_witness`,
  `TauCeti.exists_foldingNumber_witness`,
  `TauCeti.exists_fin_two_perturbative_floquet_witness`: concrete `[Nontrivial]` `2 × 2` witnesses.
-/

public section

open MeasureTheory Set Complex
open scoped Matrix Matrix.Norms.Operator Real Topology

namespace TauCeti

/-! ### Unconditional Complex Matrix Floquet Decomposition and Multipliers -/

section ComplexFloquet

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Unconditional complex matrix Floquet theorem.** Every continuous `T`-periodic complex square
matrix path `A : ℝ → Matrix n n ℂ` with `T ≠ 0` admits a single-period Floquet representation
`(P, Q)` over `ℂ` satisfying `P 0 = 1` and `P' t = A t * P t - P t * Q` for every `t : ℝ`. -/
theorem exists_isFloquetRepresentation_of_continuous_periodic {A : ℝ → Matrix n n ℂ}
    (hA : Continuous A) {T : ℝ} (hT : T ≠ 0) (hper : Function.Periodic A T) :
    ∃ (P : ℝ → Matrix n n ℂ) (Q : Matrix n n ℂ),
      IsFloquetRepresentation A T P Q ∧ P 0 = 1 ∧
        ∀ t, HasDerivAt P (A t * P t - P t * Q) t := by
  obtain ⟨L, hL⟩ := Matrix.mem_range_exp_of_isUnit (isUnit_dysonSeriesLeft hA T)
  let Q : Matrix n n ℂ := T⁻¹ • L
  have hTQ : T • Q = L := by simp [Q, smul_smul, mul_inv_cancel₀ hT]
  have hQ : NormedSpace.exp (T • Q) = dysonSeriesLeft A T := hTQ ▸ hL
  refine ⟨floquetPeriodicFactor A Q, Q,
    isFloquetRepresentation_floquetPeriodicFactor hA hper hQ,
    floquetPeriodicFactor_zero A Q,
    hasDerivAt_floquetPeriodicFactor hA Q⟩

/-- Applying `dysonSeriesLeft A t` to a complex vector `v : n → ℂ` solves `x' t = A t *ᵥ x t`. -/
theorem hasDerivAt_dysonSeriesLeft_mulVec_complex {A : ℝ → Matrix n n ℂ} (hA : Continuous A)
    (v : n → ℂ) (t : ℝ) :
    HasDerivAt (fun s ↦ dysonSeriesLeft A s *ᵥ v) (A t *ᵥ (dysonSeriesLeft A t *ᵥ v)) t := by
  let L : Matrix n n ℂ →L[ℝ] (n → ℂ) :=
    (((Matrix.mulVecBilin ℂ ℂ).flip v).restrictScalars ℝ).toContinuousLinearMap
  rw [Matrix.mulVec_mulVec]
  exact L.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_dysonSeriesLeft hA t)

/-- Every global solution `x : ℝ → n → ℂ` of `x' t = A t *ᵥ x t` for continuous
`A : ℝ → Matrix n n ℂ` satisfies `x t = dysonSeriesLeft A t *ᵥ x 0`. -/
theorem eq_dysonSeriesLeft_mulVec_complex {A : ℝ → Matrix n n ℂ} (hA : Continuous A)
    {x : ℝ → n → ℂ} (hx : ∀ t, HasDerivAt x (A t *ᵥ x t) t) (t : ℝ) :
    x t = dysonSeriesLeft A t *ᵥ x 0 := by
  let L₀ : Matrix n n ℂ →ₗ[ℝ] ((n → ℂ) →L[ℝ] (n → ℂ)) :=
    { toFun := fun M ↦ ((Matrix.mulVecLin M).restrictScalars ℝ).toContinuousLinearMap
      map_add' := fun M₁ M₂ ↦ by ext v i; simp
      map_smul' := fun r M ↦ by ext v i; simp }
  let L : Matrix n n ℂ →L[ℝ] ((n → ℂ) →L[ℝ] (n → ℂ)) := L₀.toContinuousLinearMap
  have hM : Continuous fun s ↦ L (A s) := L.continuous.comp hA
  exact congrFun (hM.eq_of_hasDerivAt_clm_apply hx
    (fun s ↦ hasDerivAt_dysonSeriesLeft_mulVec_complex hA (x 0) s) (t₀ := 0) (by simp)) t

/-- **Complex Bloch–Floquet multiplier characterization.** For a continuous `T`-periodic complex
matrix path `A : ℝ → Matrix n n ℂ` and `μ : ℂ`, the system `x' t = A t *ᵥ x t` admits a nonzero
solution satisfying `x (t + T) = μ • x t` for all `t : ℝ` if and only if `μ` is an eigenvalue of
the monodromy matrix `dysonSeriesLeft A T`. -/
theorem exists_ne_zero_hasDerivAt_mulVec_and_add_eq_smul_iff_complex {A : ℝ → Matrix n n ℂ}
    (hA : Continuous A) {T : ℝ} (hper : Function.Periodic A T) (μ : ℂ) :
    (∃ x : ℝ → n → ℂ, x ≠ 0 ∧ (∀ t, HasDerivAt x (A t *ᵥ x t) t) ∧
        ∀ t, x (t + T) = μ • x t) ↔
      ∃ v : n → ℂ, v ≠ 0 ∧ dysonSeriesLeft A T *ᵥ v = μ • v := by
  constructor
  · rintro ⟨x, hx_ne, hx_deriv, hx_twist⟩
    refine ⟨x 0, fun h0 ↦ hx_ne (funext fun t ↦ funext fun i ↦ by
      simp [eq_dysonSeriesLeft_mulVec_complex hA hx_deriv t, h0]), ?_⟩
    exact (eq_dysonSeriesLeft_mulVec_complex hA hx_deriv T).symm.trans
      (by simpa only [zero_add] using hx_twist 0)
  · rintro ⟨v, hv_ne, heig⟩
    refine ⟨fun t ↦ dysonSeriesLeft A t *ᵥ v, ?_,
      hasDerivAt_dysonSeriesLeft_mulVec_complex hA v, fun t ↦ ?_⟩
    · intro hzero
      exact hv_ne (funext fun i ↦ by
        simpa only [dysonSeriesLeft_zero, Matrix.one_mulVec, Pi.zero_apply] using
          congrFun (congrFun hzero 0) i)
    · dsimp only
      rw [dysonSeriesLeft_add_of_periodic hA hper t, ← Matrix.mulVec_mulVec, heig,
        Matrix.mulVec_smul]

end ComplexFloquet

/-! ### Folding Number and Time-Brillouin Decomposition -/

section FoldingNumber

/-- The **folding number** of a real frequency `ω` with respect to modulation frequency `Ω`,
defined as `⌊ω / Ω + 1 / 2⌋`. When `0 < Ω`, it is the unique integer `m` such that
`ω - m * Ω ∈ [-Ω / 2, Ω / 2)`. -/
noncomputable def foldingNumber (Ω ω : ℝ) : ℤ :=
  ⌊ω / Ω + 1 / 2⌋

/-- Unfolded floor formula for `TauCeti.foldingNumber`. -/
theorem foldingNumber_def (Ω ω : ℝ) : foldingNumber Ω ω = ⌊ω / Ω + 1 / 2⌋ := by rfl

/-- The **folded quasifrequency** of `ω` into the principal time-Brillouin zone `[-Ω / 2, Ω / 2)`,
defined as `ω - (foldingNumber Ω ω : ℝ) * Ω`. -/
noncomputable def foldedFreq (Ω ω : ℝ) : ℝ :=
  ω - (foldingNumber Ω ω : ℝ) * Ω

/-- Unfolded remainder formula for `TauCeti.foldedFreq`. -/
theorem foldedFreq_def (Ω ω : ℝ) : foldedFreq Ω ω = ω - (foldingNumber Ω ω : ℝ) * Ω := by rfl

/-- Reconstruction identity: `ω = foldedFreq Ω ω + foldingNumber Ω ω * Ω`. -/
@[simp, grind =] theorem foldedFreq_add_foldingNumber_mul (Ω ω : ℝ) :
    foldedFreq Ω ω + (foldingNumber Ω ω : ℝ) * Ω = ω := by
  rw [foldedFreq_def, sub_add_cancel]

/-- For `Ω > 0`, `foldingNumber Ω ω` and `foldedFreq Ω ω` decompose `ω` into the principal
time-Brillouin zone `[-Ω / 2, Ω / 2)`. -/
theorem foldingNumber_spec {Ω : ℝ} (hΩ : 0 < Ω) (ω : ℝ) :
    ω = foldedFreq Ω ω + (foldingNumber Ω ω : ℝ) * Ω ∧
      foldedFreq Ω ω ∈ Set.Ico (-Ω / 2) (Ω / 2) := by
  refine ⟨(foldedFreq_add_foldingNumber_mul Ω ω).symm, ?_, ?_⟩
  · have hle := Int.floor_le (ω / Ω + 1 / 2)
    have hmul := mul_le_mul_of_nonneg_right hle hΩ.le
    rw [add_mul, div_mul_cancel₀ ω hΩ.ne'] at hmul
    rw [foldedFreq_def, foldingNumber_def]
    linarith
  · have hlt := Int.lt_floor_add_one (ω / Ω + 1 / 2)
    have hmul := mul_lt_mul_of_pos_right hlt hΩ
    rw [add_mul, add_mul, div_mul_cancel₀ ω hΩ.ne', one_mul] at hmul
    rw [foldedFreq_def, foldingNumber_def]
    linarith

/-- Shifting `ω` by an integer multiple `k * Ω` (for `Ω > 0`) shifts `foldingNumber Ω ω` by `k`. -/
@[simp, grind =] theorem foldingNumber_add_intCast_mul {Ω : ℝ} (hΩ : 0 < Ω) (ω : ℝ) (k : ℤ) :
    foldingNumber Ω (ω + (k : ℝ) * Ω) = foldingNumber Ω ω + k := by
  rw [foldingNumber_def, foldingNumber_def, add_div, mul_div_cancel_right₀ _ hΩ.ne',
    add_right_comm, Int.floor_add_intCast]

/-- Shifting `ω` by an integer multiple `k * Ω` (for `Ω > 0`) leaves `foldedFreq Ω ω` unchanged. -/
@[simp, grind =] theorem foldedFreq_add_intCast_mul {Ω : ℝ} (hΩ : 0 < Ω) (ω : ℝ) (k : ℤ) :
    foldedFreq Ω (ω + (k : ℝ) * Ω) = foldedFreq Ω ω := by
  rw [foldedFreq_def, foldingNumber_add_intCast_mul hΩ, Int.cast_add, add_mul, foldedFreq_def]
  ring

/-- The folding number of `0` with respect to any `Ω : ℝ` is `0`. -/
@[simp, grind =] theorem foldingNumber_zero (Ω : ℝ) : foldingNumber Ω 0 = 0 := by
  rw [foldingNumber_def, zero_div, zero_add]
  norm_num

/-- The folded frequency of `0` with respect to any `Ω : ℝ` is `0`. -/
@[simp, grind =] theorem foldedFreq_zero (Ω : ℝ) : foldedFreq Ω 0 = 0 := by
  simp [foldedFreq_def]

/-- **Uniqueness of time-Brillouin decomposition.** If `ω = ω₀ + m * Ω = ω₁ + m' * Ω` with
`Ω > 0` and both `ω₀, ω₁ ∈ [-Ω / 2, Ω / 2)`, then `ω₀ = ω₁` and `m = m'`. -/
theorem eq_of_folding_decomp {Ω : ℝ} (hΩ : 0 < Ω) {ω₀ ω₁ : ℝ} {m m' : ℤ}
    (h0 : ω₀ ∈ Set.Ico (-Ω / 2) (Ω / 2)) (h1 : ω₁ ∈ Set.Ico (-Ω / 2) (Ω / 2))
    (heq : ω₀ + (m : ℝ) * Ω = ω₁ + (m' : ℝ) * Ω) :
    ω₀ = ω₁ ∧ m = m' := by
  have hdiff : ((m - m' : ℤ) : ℝ) * Ω = ω₁ - ω₀ := by
    push_cast; linarith
  have hlt1 : ((m - m' : ℤ) : ℝ) * Ω < 1 * Ω := by
    rw [hdiff, one_mul]; linarith [h0.1, h1.2]
  have hlt2 : (-1 : ℝ) * Ω < ((m - m' : ℤ) : ℝ) * Ω := by
    rw [hdiff]; linarith [h0.2, h1.1]
  have hm1 : (m - m' : ℤ) < 1 := by
    have := lt_of_mul_lt_mul_right hlt1 hΩ.le
    exact_mod_cast this
  have hm2 : (-1 : ℤ) < m - m' := by
    have := lt_of_mul_lt_mul_right hlt2 hΩ.le
    exact_mod_cast this
  have hm : m = m' := by omega
  refine ⟨?_, hm⟩
  subst hm
  linarith

/-- If `ω₀ ∈ [-Ω / 2, Ω / 2)` for `Ω > 0`, then `foldingNumber Ω (ω₀ + m * Ω) = m` and
`foldedFreq Ω (ω₀ + m * Ω) = ω₀`. -/
theorem foldingNumber_eq_of_mem_Ico {Ω : ℝ} (hΩ : 0 < Ω) {ω₀ : ℝ} {m : ℤ}
    (h0 : ω₀ ∈ Set.Ico (-Ω / 2) (Ω / 2)) :
    foldingNumber Ω (ω₀ + (m : ℝ) * Ω) = m ∧ foldedFreq Ω (ω₀ + (m : ℝ) * Ω) = ω₀ := by
  have hspec := foldingNumber_spec hΩ (ω₀ + (m : ℝ) * Ω)
  have huniq := eq_of_folding_decomp hΩ hspec.2 h0 hspec.1.symm
  exact ⟨huniq.2, huniq.1⟩

/-- **Nonvanishing perturbative Floquet denominator.** Let `T > 0` and `Ω = 2 * π / T`. If
`F₀k, F₀l : ℂ` have imaginary parts in `[-Ω / 2, Ω / 2)`, then
`(2 * π * I / T) * m + (F₀l + I * nl * Ω) - (F₀k + I * nk * Ω) = 0` holds if and only if
`F₀k = F₀l` and `m = nk - nl`. -/
theorem floquetDenominator_eq_zero_iff {T : ℝ} (hT : 0 < T) {F₀k F₀l : ℂ} {m nk nl : ℤ}
    (hk : F₀k.im ∈ Set.Ico (-(2 * Real.pi / T) / 2) ((2 * Real.pi / T) / 2))
    (hl : F₀l.im ∈ Set.Ico (-(2 * Real.pi / T) / 2) ((2 * Real.pi / T) / 2)) :
    (2 * (Real.pi : ℂ) * Complex.I / (T : ℂ)) * (m : ℂ) +
        (F₀l + Complex.I * (nl : ℝ) * ((2 * Real.pi / T : ℝ) : ℂ)) -
        (F₀k + Complex.I * (nk : ℝ) * ((2 * Real.pi / T : ℝ) : ℂ)) = 0 ↔
      F₀k = F₀l ∧ m = nk - nl := by
  set Ω : ℝ := 2 * Real.pi / T
  have hΩ : 0 < Ω := div_pos (mul_pos two_pos Real.pi_pos) hT
  have hcoef : (2 * (Real.pi : ℂ) * Complex.I / (T : ℂ)) * (m : ℂ) =
      Complex.I * ((m : ℝ) * Ω : ℝ) := by
    simp only [Ω, ofReal_mul, ofReal_div, ofReal_ofNat, ofReal_intCast]
    ring
  have hsimp : (2 * (Real.pi : ℂ) * Complex.I / (T : ℂ)) * (m : ℂ) +
      (F₀l + Complex.I * (nl : ℝ) * (Ω : ℂ)) -
      (F₀k + Complex.I * (nk : ℝ) * (Ω : ℂ)) =
      (F₀l - F₀k) + Complex.I * (((m + nl - nk : ℤ) : ℝ) * Ω : ℝ) := by
    rw [hcoef]
    push_cast
    ring
  rw [hsimp]
  constructor
  · intro h0
    have hre : F₀l.re - F₀k.re = 0 := by
      have := congrArg Complex.re h0
      simpa using this
    have him : F₀l.im - F₀k.im + ((m + nl - nk : ℤ) : ℝ) * Ω = 0 := by
      have := congrArg Complex.im h0
      simpa using this
    have hdecomp : F₀l.im + ((m + nl - nk : ℤ) : ℝ) * Ω = F₀k.im + ((0 : ℤ) : ℝ) * Ω := by
      simp only [Int.cast_zero, zero_mul, add_zero]
      linarith
    obtain ⟨him_eq, hm_eq⟩ := eq_of_folding_decomp hΩ hl hk hdecomp
    refine ⟨Complex.ext (by linarith) him_eq.symm, by omega⟩
  · rintro ⟨rfl, rfl⟩
    simp

/-- If `F₀k.im, F₀l.im ∈ [-Ω / 2, Ω / 2)` (`Ω = 2π / T`) and `F₀k ≠ F₀l`, then the Floquet
denominator is nonzero for all `m, nk, nl : ℤ`. -/
theorem floquetDenominator_ne_zero {T : ℝ} (hT : 0 < T) {F₀k F₀l : ℂ} {m nk nl : ℤ}
    (hk : F₀k.im ∈ Set.Ico (-(2 * Real.pi / T) / 2) ((2 * Real.pi / T) / 2))
    (hl : F₀l.im ∈ Set.Ico (-(2 * Real.pi / T) / 2) ((2 * Real.pi / T) / 2))
    (hne : F₀k ≠ F₀l) :
    (2 * (Real.pi : ℂ) * Complex.I / (T : ℂ)) * (m : ℂ) +
        (F₀l + Complex.I * (nl : ℝ) * ((2 * Real.pi / T : ℝ) : ℂ)) -
        (F₀k + Complex.I * (nk : ℝ) * ((2 * Real.pi / T : ℝ) : ℂ)) ≠ 0 := by
  intro h0
  exact hne ((floquetDenominator_eq_zero_iff hT hk hl).mp h0).1

/-- If `F₀k.im, F₀l.im ∈ [-Ω / 2, Ω / 2)` (`Ω = 2π / T`) and `m ≠ nk - nl`, then the Floquet
denominator is nonzero regardless of whether `F₀k = F₀l`. -/
theorem floquetDenominator_ne_zero_of_ne {T : ℝ} (hT : 0 < T) {F₀k F₀l : ℂ} {m nk nl : ℤ}
    (hk : F₀k.im ∈ Set.Ico (-(2 * Real.pi / T) / 2) ((2 * Real.pi / T) / 2))
    (hl : F₀l.im ∈ Set.Ico (-(2 * Real.pi / T) / 2) ((2 * Real.pi / T) / 2))
    (hm : m ≠ nk - nl) :
    (2 * (Real.pi : ℂ) * Complex.I / (T : ℂ)) * (m : ℂ) +
        (F₀l + Complex.I * (nl : ℝ) * ((2 * Real.pi / T : ℝ) : ℂ)) -
        (F₀k + Complex.I * (nk : ℝ) * ((2 * Real.pi / T : ℝ) : ℂ)) ≠ 0 := by
  intro h0
  exact hm ((floquetDenominator_eq_zero_iff hT hk hl).mp h0).2

end FoldingNumber

/-! ### Perturbative First- and Second-Order Floquet Matrix Expansions -/

section FourierHelpers

private theorem continuous_periodic_lift {T : ℝ} {f : ℝ → ℂ} (hf : Continuous f)
    (hper : Function.Periodic f T) : Continuous (hper.lift : AddCircle T → ℂ) :=
  continuous_coinduced_dom.2 (hf.congr fun x ↦ (hper.lift_coe x).symm)

private theorem fourier_coe_eq_cexp_omega {T : ℝ} (m : ℤ) (t : ℝ) :
    AddCircle.fourier m (t : AddCircle T) =
      Complex.exp (Complex.I * (m : ℝ) * ((2 * Real.pi / T : ℝ) : ℂ) * (t : ℂ)) := by
  rw [AddCircle.fourier_coe_apply]
  congr 1
  push_cast
  ring

private theorem fourierCoeffOn_shift_exp {T : ℝ} (hT : 0 < T) (f : ℝ → ℂ) (r m : ℤ) :
    AddCircle.fourierCoeffOn hT
        (fun t ↦ f t * Complex.exp (Complex.I * (r : ℝ) * ((2 * Real.pi / T : ℝ) : ℂ) * (t : ℂ)))
        m =
      AddCircle.fourierCoeffOn hT f (m - r) := by
  simp only [AddCircle.fourierCoeffOn_eq_integral, sub_zero, smul_eq_mul]
  congr 1
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  have hexp : Complex.exp (Complex.I * (r : ℝ) * ((2 * Real.pi / T : ℝ) : ℂ) * (t : ℂ)) =
      AddCircle.fourier r (t : AddCircle (T - 0)) := by
    rw [sub_zero, fourier_coe_eq_cexp_omega]
  rw [hexp]
  calc AddCircle.fourier (-m) (t : AddCircle (T - 0)) *
          (f t * AddCircle.fourier r (t : AddCircle (T - 0)))
      = (AddCircle.fourier (-m) (t : AddCircle (T - 0)) *
          AddCircle.fourier r (t : AddCircle (T - 0))) * f t := by ring
    _ = AddCircle.fourier (-m + r) (t : AddCircle (T - 0)) * f t := by
        rw [← AddCircle.fourier_add]
    _ = AddCircle.fourier (-(m - r)) (t : AddCircle (T - 0)) * f t := by
        have hidx : (-m + r : ℤ) = -(m - r) := by ring
        rw [hidx]

private theorem fourierCoeffOn_const_mul_exp {T : ℝ} (hT : 0 < T) (c : ℂ) (r m : ℤ) :
    AddCircle.fourierCoeffOn hT
        (fun t ↦ Complex.exp (Complex.I * (r : ℝ) * ((2 * Real.pi / T : ℝ) : ℂ) * (t : ℂ)) * c)
        m =
      if m = r then c else 0 := by
  have h1 : (fun t : ℝ ↦
      Complex.exp (Complex.I * (r : ℝ) * ((2 * Real.pi / T : ℝ) : ℂ) * (t : ℂ)) * c) =
      fun t : ℝ ↦ c * AddCircle.fourier r (t : AddCircle (T - 0)) := by
    ext t
    rw [sub_zero, fourier_coe_eq_cexp_omega, mul_comm]
  rw [h1, AddCircle.fourierCoeffOn_const_mul, TauCeti.fourierCoeffOn_fourier hT r m]
  simp only [Pi.single_apply]
  split_ifs <;> simp

private theorem fourierCoeffOn_hasDerivAt_periodic {T : ℝ} (hT : 0 < T) {f g : ℝ → ℂ}
    (hf : ∀ t, HasDerivAt f (g t) t) (hg : Continuous g) (hper : Function.Periodic f T) (m : ℤ) :
    AddCircle.fourierCoeffOn hT g m =
      (2 * (Real.pi : ℂ) * Complex.I / (T : ℂ)) * (m : ℂ) * AddCircle.fourierCoeffOn hT f m := by
  have : Fact (0 < T) := ⟨hT⟩
  have hper_g : Function.Periodic g T := fun t ↦ by
    have h1 := (hf (t + T)).comp_add_const t T
    have h2 : (fun s ↦ f (s + T)) = f := funext hper
    rw [h2] at h1
    exact h1.unique (hf t)
  let F : AddCircle T → ℂ := hper.lift
  let G : AddCircle T → ℂ := hper_g.lift
  have hG_cont : Continuous G := continuous_periodic_lift hg hper_g
  have hFG : ∀ x : ℝ, HasDerivAt (fun y : ℝ ↦ F (y : AddCircle T)) (G (x : AddCircle T)) x := by
    intro x
    simpa [F, G, Function.Periodic.lift_coe] using hf x
  have hderiv := TauCeti.fourierCoeff_of_hasDerivAt (T := T) hFG hG_cont m
  have hF_eq : AddCircle.fourierCoeff F m = AddCircle.fourierCoeffOn hT f m := by
    rw [TauCeti.fourierCoeff_eq_fourierCoeffOn (T := T) 0 F m]
    have heq : (fun x : ℝ ↦ F (x : AddCircle T)) = f := funext fun x ↦ by
      simp [F, Function.Periodic.lift_coe]
    rw [heq]; simp [AddCircle.fourierCoeffOn_eq_integral]
  have hG_eq : AddCircle.fourierCoeff G m = AddCircle.fourierCoeffOn hT g m := by
    rw [TauCeti.fourierCoeff_eq_fourierCoeffOn (T := T) 0 G m]
    have heq : (fun x : ℝ ↦ G (x : AddCircle T)) = g := funext fun x ↦ by
      simp [G, Function.Periodic.lift_coe]
    rw [heq]; simp [AddCircle.fourierCoeffOn_eq_integral]
  rw [hF_eq, hG_eq, smul_eq_mul] at hderiv
  rw [hderiv]
  ring

private theorem hasSum_fourierCoeffOn_of_periodic_hasDerivAt {T : ℝ} (hT : 0 < T) {f g : ℝ → ℂ}
    (hf : ∀ t, HasDerivAt f (g t) t) (hg : Continuous g) (hper : Function.Periodic f T) :
    HasSum (fun m : ℤ ↦ AddCircle.fourierCoeffOn hT f m) (f 0) := by
  have : Fact (0 < T) := ⟨hT⟩
  have hf_cont : Continuous f := continuous_iff_continuousAt.2 fun t ↦ (hf t).continuousAt
  let F : C(AddCircle T, ℂ) := ⟨hper.lift, continuous_periodic_lift hf_cont hper⟩
  have hF_coeff (m : ℤ) : AddCircle.fourierCoeff F m = AddCircle.fourierCoeffOn hT f m := by
    rw [TauCeti.fourierCoeff_eq_fourierCoeffOn (T := T) 0 F m]
    have heq : (fun x : ℝ ↦ F (x : AddCircle T)) = f := funext fun x ↦ by
      simp [F, Function.Periodic.lift_coe]
    rw [heq]
    simp [AddCircle.fourierCoeffOn_eq_integral]
  have hg_L2 : MemLp g 2 (volume.restrict (Ioc 0 T)) :=
    (hg.continuousOn.memLp_top_restrict_of_subset_isCompact isCompact_uIcc measurableSet_Ioc
      (Ioc_subset_Icc_self.trans Icc_subset_uIcc)).mono_exponent le_top
  have hsum_g2 : Summable (fun m : ℤ ↦ ‖AddCircle.fourierCoeffOn hT g m‖ ^ 2) :=
    (AddCircle.hasSum_sq_fourierCoeffOn hT hg_L2).summable
  have hsum_inv2 : Summable (fun m : ℤ ↦ (m : ℝ) ^ (-2 : ℤ)) := by
    rw [summable_int_iff_summable_nat_and_neg]
    constructor
    · refine (Real.summable_nat_pow_inv.2 one_lt_two).congr fun n ↦ ?_
      simp [zpow_neg, zpow_ofNat]
    · refine (Real.summable_nat_pow_inv.2 one_lt_two).congr fun n ↦ ?_
      simp [zpow_neg, zpow_ofNat]
  have hsum_norm : Summable (fun m : ℤ ↦ ‖AddCircle.fourierCoeffOn hT f m‖) := by
    set C : ℝ := T / (2 * Real.pi)
    have hC_pos : 0 < C := div_pos hT (mul_pos two_pos Real.pi_pos)
    have hbound : ∀ m : ℤ, m ≠ 0 →
        ‖AddCircle.fourierCoeffOn hT f m‖ ≤
          (C / 2) * (‖AddCircle.fourierCoeffOn hT g m‖ ^ 2 + (m : ℝ) ^ (-2 : ℤ)) := by
      intro m hm
      have hd := fourierCoeffOn_hasDerivAt_periodic hT hf hg hper m
      have hnorm_d := congrArg norm hd
      simp only [norm_mul, norm_div, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos Real.pi_pos, Complex.norm_I, mul_one, abs_of_pos hT,
        Complex.norm_intCast] at hnorm_d
      have hm_pos : (0 : ℝ) < |(m : ℝ)| := abs_pos.2 (Int.cast_ne_zero.2 hm)
      have hfc : ‖AddCircle.fourierCoeffOn hT f m‖ =
          C * (‖AddCircle.fourierCoeffOn hT g m‖ * |(m : ℝ)|⁻¹) := by
        have h1 : ‖AddCircle.fourierCoeffOn hT g m‖ =
            (2 * Real.pi / T * |(m : ℝ)|) * ‖AddCircle.fourierCoeffOn hT f m‖ := by linarith
        dsimp only [C]
        field_simp [hT.ne', Real.pi_pos.ne', hm_pos.ne'] at h1 ⊢
        linarith
      rw [hfc]
      have hamgm : ‖AddCircle.fourierCoeffOn hT g m‖ * |(m : ℝ)|⁻¹ ≤
          (‖AddCircle.fourierCoeffOn hT g m‖ ^ 2 + (|(m : ℝ)|⁻¹) ^ 2) / 2 := by
        nlinarith [sq_nonneg (‖AddCircle.fourierCoeffOn hT g m‖ - |(m : ℝ)|⁻¹)]
      have hinv_sq : (|(m : ℝ)|⁻¹) ^ 2 = (m : ℝ) ^ (-2 : ℤ) := by
        rw [inv_pow, sq_abs, zpow_neg, zpow_ofNat]
      rw [hinv_sq] at hamgm
      have := mul_le_mul_of_nonneg_left hamgm hC_pos.le
      linarith
    have hdom : Summable (fun m : ℤ ↦
        (C / 2) * (‖AddCircle.fourierCoeffOn hT g m‖ ^ 2 + (m : ℝ) ^ (-2 : ℤ))) :=
      (hsum_g2.add hsum_inv2).mul_left (C / 2)
    have hdom0 : Summable (fun m : ℤ ↦
        (if m = 0 then ‖AddCircle.fourierCoeffOn hT f 0‖ else 0) +
          (C / 2) * (‖AddCircle.fourierCoeffOn hT g m‖ ^ 2 + (m : ℝ) ^ (-2 : ℤ))) :=
      (summable_of_ne_finset_zero (s := {0}) fun m hm ↦ by
        simp [Finset.mem_singleton.not.mp hm]).add hdom
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_) hdom0
    by_cases hm : m = 0
    · subst hm
      simp only [↓reduceIte, Int.cast_zero, zero_zpow (-2 : ℤ) (by norm_num), add_zero]
      have hnn : 0 ≤ (C / 2) * ‖AddCircle.fourierCoeffOn hT g 0‖ ^ 2 := by positivity
      linarith
    · simp only [hm, ↓reduceIte, zero_add]
      exact hbound m hm
  have hsum_F : Summable (AddCircle.fourierCoeff F) :=
    hsum_norm.of_norm.congr fun m ↦ (hF_coeff m).symm
  have hpt := AddCircle.hasSum_fourier_series_apply_of_summable hsum_F (0 : AddCircle T)
  have hF0 : F (0 : AddCircle T) = f 0 := by
    change hper.lift ((0 : ℝ) : AddCircle T) = f 0
    exact Function.Periodic.lift_coe hper 0
  rw [hF0] at hpt
  refine hpt.congr_fun fun m ↦ ?_
  rw [hF_coeff m, smul_eq_mul, AddCircle.fourier_eval_zero, mul_one]

private theorem hasSum_fourierCoeffOn_mul_periodic {T : ℝ} (hT : 0 < T) {f g : ℝ → ℂ}
    (hf : Continuous f) (hg : Continuous g) (hperf : Function.Periodic f T)
    (hperg : Function.Periodic g T) (r : ℤ) :
    HasSum (fun m : ℤ ↦ AddCircle.fourierCoeffOn hT f m * AddCircle.fourierCoeffOn hT g (r - m))
      (AddCircle.fourierCoeffOn hT (fun t ↦ f t * g t) r) := by
  have : Fact (0 < T) := ⟨hT⟩
  let F : AddCircle T → ℂ := hperf.lift
  let G : AddCircle T → ℂ := hperg.lift
  have hF_cont : Continuous F := continuous_periodic_lift hf hperf
  have hG_cont : Continuous G := continuous_periodic_lift hg hperg
  have hF_L2 : MemLp F 2 AddCircle.haarAddCircle :=
    (hF_cont.memLp_top_of_hasCompactSupport (HasCompactSupport.of_compactSpace F) _).mono_exponent
      le_top
  have hG_L2 : MemLp G 2 AddCircle.haarAddCircle :=
    (hG_cont.memLp_top_of_hasCompactSupport (HasCompactSupport.of_compactSpace G) _).mono_exponent
      le_top
  have hconv := hF_L2.hasSum_fourierCoeff_mul hG_L2 r
  have hF_eq (m : ℤ) : AddCircle.fourierCoeff F m = AddCircle.fourierCoeffOn hT f m := by
    rw [TauCeti.fourierCoeff_eq_fourierCoeffOn (T := T) 0 F m]
    have heq : (fun x : ℝ ↦ F (x : AddCircle T)) = f := funext fun x ↦ by
      simp [F, Function.Periodic.lift_coe]
    rw [heq]; simp [AddCircle.fourierCoeffOn_eq_integral]
  have hG_eq (m : ℤ) : AddCircle.fourierCoeff G m = AddCircle.fourierCoeffOn hT g m := by
    rw [TauCeti.fourierCoeff_eq_fourierCoeffOn (T := T) 0 G m]
    have heq : (fun x : ℝ ↦ G (x : AddCircle T)) = g := funext fun x ↦ by
      simp [G, Function.Periodic.lift_coe]
    rw [heq]; simp [AddCircle.fourierCoeffOn_eq_integral]
  have hFG_eq : AddCircle.fourierCoeff (F * G) r =
      AddCircle.fourierCoeffOn hT (fun t ↦ f t * g t) r := by
    rw [TauCeti.fourierCoeff_eq_fourierCoeffOn (T := T) 0 (F * G) r]
    have heq : (fun x : ℝ ↦ (F * G) (x : AddCircle T)) = fun x ↦ f x * g x := funext fun x ↦ by
      simp [F, G, Function.Periodic.lift_coe]
    rw [heq]; simp [AddCircle.fourierCoeffOn_eq_integral]
  rw [hFG_eq] at hconv
  exact hconv.congr_fun fun m ↦ by rw [hF_eq, hG_eq]

private theorem continuous_finset_sum_fun {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ)
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun t ↦ ∑ i ∈ s, f i t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    have hstep : (fun t ↦ ∑ i ∈ insert a s, f i t) = fun t ↦ f a t + ∑ i ∈ s, f i t := by
      ext t; exact Finset.sum_insert ha
    rw [hstep]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem fourierCoeffOn_sum {T : ℝ} (hT : 0 < T) {ι : Type*} (s : Finset ι)
    (f : ι → ℝ → ℂ) (hf : ∀ i ∈ s, Continuous (f i)) (m : ℤ) :
    AddCircle.fourierCoeffOn hT (fun t ↦ ∑ i ∈ s, f i t) m =
        ∑ i ∈ s, AddCircle.fourierCoeffOn hT (f i) m := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [AddCircle.fourierCoeffOn_eq_integral]
  | insert a s ha ih =>
    have ha_cont : Continuous (f a) := hf a (Finset.mem_insert_self a s)
    have hs_cont : ∀ i ∈ s, Continuous (f i) := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hsum_cont : Continuous (fun t ↦ ∑ i ∈ s, f i t) := continuous_finset_sum_fun s f hs_cont
    have hstep : (fun t ↦ ∑ i ∈ insert a s, f i t) = fun t ↦ f a t + ∑ i ∈ s, f i t := by
      ext t; exact Finset.sum_insert ha
    rw [hstep, TauCeti.fourierCoeffOn_add hT (ha_cont.intervalIntegrable 0 T)
      (hsum_cont.intervalIntegrable 0 T), ih hs_cont, Finset.sum_insert ha]

end FourierHelpers

section PerturbativeDefs

/-- The unperturbed diagonal `T`-periodic Floquet phase factor
`P₀(t) = diagonal (fun k ↦ exp (I * nₖ k * (2π / T) * t))` associated with folding numbers
`nₖ : n → ℤ` and period `T`. -/
noncomputable def floquetUnperturbedFactor {n : Type*} [DecidableEq n] (T : ℝ) (nₖ : n → ℤ)
    (t : ℝ) : Matrix n n ℂ :=
  Matrix.diagonal fun k ↦
    Complex.exp (Complex.I * (nₖ k : ℝ) * ((2 * Real.pi / T : ℝ) : ℂ) * (t : ℂ))

/-- Unfolded diagonal formula for `TauCeti.floquetUnperturbedFactor`. -/
theorem floquetUnperturbedFactor_def {n : Type*} [DecidableEq n] (T : ℝ) (nₖ : n → ℤ) (t : ℝ) :
    floquetUnperturbedFactor T nₖ t =
      Matrix.diagonal fun k ↦
        Complex.exp (Complex.I * (nₖ k : ℝ) * ((2 * Real.pi / T : ℝ) : ℂ) * (t : ℂ)) := by rfl

/-- Entrywise evaluation of `TauCeti.floquetUnperturbedFactor`. -/
@[simp, grind =] theorem floquetUnperturbedFactor_apply {n : Type*} [DecidableEq n] (T : ℝ)
    (nₖ : n → ℤ) (t : ℝ) (i j : n) :
    floquetUnperturbedFactor T nₖ t i j =
      if i = j then Complex.exp (Complex.I * (nₖ i : ℝ) * ((2 * Real.pi / T : ℝ) : ℂ) * (t : ℂ))
      else 0 := by
  simp [floquetUnperturbedFactor_def, Matrix.diagonal_apply]

/-- At `t = 0`, `TauCeti.floquetUnperturbedFactor` is the identity matrix. -/
@[simp, grind =] theorem floquetUnperturbedFactor_zero {n : Type*} [DecidableEq n] (T : ℝ)
    (nₖ : n → ℤ) :
    floquetUnperturbedFactor T nₖ 0 = 1 := by
  ext i j
  by_cases h : i = j
  · subst h; simp
  · simp [h]

/-- `TauCeti.floquetUnperturbedFactor T nₖ` is `T`-periodic for every `T : ℝ`. -/
theorem periodic_floquetUnperturbedFactor {n : Type*} [DecidableEq n] (T : ℝ) (nₖ : n → ℤ) :
    Function.Periodic (floquetUnperturbedFactor T nₖ) T := by
  intro t
  ext i j
  by_cases h : i = j
  · subst h
    simp only [floquetUnperturbedFactor_apply, ↓reduceIte]
    rw [← fourier_coe_eq_cexp_omega, ← fourier_coe_eq_cexp_omega]
    simp
  · simp [h]

/-- The first-order perturbative Floquet matrix entry `(F₁)_{k, l}` associated with diagonal
unperturbed eigenvalues `A₀`, folded diagonal Floquet exponents `F₀`, folding numbers `nₖ`,
period `T > 0`, and first-order periodic matrix perturbation `A₁`. -/
noncomputable def floquetFirstOrderEntry {n : Type*} {T : ℝ} (hT : 0 < T) (A₀ F₀ : n → ℂ)
    (nₖ : n → ℤ) (A₁ : ℝ → Matrix n n ℂ) (k l : n) : ℂ :=
  if F₀ k = F₀ l then
    AddCircle.fourierCoeffOn hT (fun t ↦ A₁ t k l) (nₖ k - nₖ l)
  else
    (F₀ l - F₀ k) * ∑' m : ℤ,
      AddCircle.fourierCoeffOn hT (fun t ↦ A₁ t k l) m /
        ((2 * (Real.pi : ℂ) * Complex.I / (T : ℂ)) * (m : ℂ) + (A₀ l - A₀ k))

/-- Unfolded piecewise formula for `TauCeti.floquetFirstOrderEntry`. -/
theorem floquetFirstOrderEntry_def {n : Type*} {T : ℝ} (hT : 0 < T) (A₀ F₀ : n → ℂ) (nₖ : n → ℤ)
    (A₁ : ℝ → Matrix n n ℂ) (k l : n) :
    floquetFirstOrderEntry hT A₀ F₀ nₖ A₁ k l =
      if F₀ k = F₀ l then
        AddCircle.fourierCoeffOn hT (fun t ↦ A₁ t k l) (nₖ k - nₖ l)
      else
        (F₀ l - F₀ k) * ∑' m : ℤ,
          AddCircle.fourierCoeffOn hT (fun t ↦ A₁ t k l) m /
            ((2 * (Real.pi : ℂ) * Complex.I / (T : ℂ)) * (m : ℂ) + (A₀ l - A₀ k)) := by rfl

/-- In the degenerate case `F₀ k = F₀ l`, `TauCeti.floquetFirstOrderEntry` reduces to the
`(nₖ k - nₖ l)`-th Fourier coefficient of `A₁ · k l`. -/
@[simp, grind =] theorem floquetFirstOrderEntry_of_eq {n : Type*} {T : ℝ} (hT : 0 < T)
    (A₀ F₀ : n → ℂ) (nₖ : n → ℤ) (A₁ : ℝ → Matrix n n ℂ) {k l : n} (hkl : F₀ k = F₀ l) :
    floquetFirstOrderEntry hT A₀ F₀ nₖ A₁ k l =
      AddCircle.fourierCoeffOn hT (fun t ↦ A₁ t k l) (nₖ k - nₖ l) := by
  simp [floquetFirstOrderEntry_def, hkl]

/-- In the non-degenerate case `F₀ k ≠ F₀ l`, `TauCeti.floquetFirstOrderEntry` evaluates to the
resonant-denominator series weighted by `F₀ l - F₀ k`. -/
theorem floquetFirstOrderEntry_of_ne {n : Type*} {T : ℝ} (hT : 0 < T) (A₀ F₀ : n → ℂ) (nₖ : n → ℤ)
    (A₁ : ℝ → Matrix n n ℂ) {k l : n} (hkl : F₀ k ≠ F₀ l) :
    floquetFirstOrderEntry hT A₀ F₀ nₖ A₁ k l =
      (F₀ l - F₀ k) * ∑' m : ℤ,
        AddCircle.fourierCoeffOn hT (fun t ↦ A₁ t k l) m /
          ((2 * (Real.pi : ℂ) * Complex.I / (T : ℂ)) * (m : ℂ) + (A₀ l - A₀ k)) := by
  simp [floquetFirstOrderEntry_def, hkl]

/-- The second-order perturbative Floquet matrix entry `(F₂)_{k, l}` in the degenerate block
`F₀ k = F₀ l`, expressed in terms of the Fourier coefficients of `A₁`, `A₂`, and the first-order
Floquet matrix `F₁`. -/
noncomputable def floquetSecondOrderEntry {n : Type*} [Fintype n] {T : ℝ} (hT : 0 < T)
    (A₀ : n → ℂ) (nₖ : n → ℤ) (A₁ A₂ : ℝ → Matrix n n ℂ) (F₁ : Matrix n n ℂ) (k l : n) : ℂ :=
  (∑ j : n, ∑' m : {m : ℤ // m ≠ nₖ j - nₖ l},
      (AddCircle.fourierCoeffOn hT (fun t ↦ A₁ t k j) (nₖ k - nₖ l - m.val) -
          AddCircle.fourierCoeffOn hT (fun t ↦ A₁ t k j) (nₖ k - nₖ j)) *
        AddCircle.fourierCoeffOn hT (fun t ↦ A₁ t j l) m.val /
        ((2 * (Real.pi : ℂ) * Complex.I / (T : ℂ)) * (m.val : ℂ) + (A₀ l - A₀ j))) +
    (∑ j : n, ∑' m : {m : ℤ // m ≠ nₖ k - nₖ j},
      AddCircle.fourierCoeffOn hT (fun t ↦ A₁ t k j) m.val * F₁ j l /
        ((2 * (Real.pi : ℂ) * Complex.I / (T : ℂ)) * (m.val : ℂ) + (A₀ j - A₀ k))) +
    AddCircle.fourierCoeffOn hT (fun t ↦ A₂ t k l) (nₖ k - nₖ l)

/-- Unfolded formula for `TauCeti.floquetSecondOrderEntry`. -/
theorem floquetSecondOrderEntry_def {n : Type*} [Fintype n] {T : ℝ} (hT : 0 < T) (A₀ : n → ℂ)
    (nₖ : n → ℤ) (A₁ A₂ : ℝ → Matrix n n ℂ) (F₁ : Matrix n n ℂ) (k l : n) :
    floquetSecondOrderEntry hT A₀ nₖ A₁ A₂ F₁ k l =
      (∑ j : n, ∑' m : {m : ℤ // m ≠ nₖ j - nₖ l},
          (AddCircle.fourierCoeffOn hT (fun t ↦ A₁ t k j) (nₖ k - nₖ l - m.val) -
              AddCircle.fourierCoeffOn hT (fun t ↦ A₁ t k j) (nₖ k - nₖ j)) *
            AddCircle.fourierCoeffOn hT (fun t ↦ A₁ t j l) m.val /
            ((2 * (Real.pi : ℂ) * Complex.I / (T : ℂ)) * (m.val : ℂ) + (A₀ l - A₀ j))) +
        (∑ j : n, ∑' m : {m : ℤ // m ≠ nₖ k - nₖ j},
          AddCircle.fourierCoeffOn hT (fun t ↦ A₁ t k j) m.val * F₁ j l /
            ((2 * (Real.pi : ℂ) * Complex.I / (T : ℂ)) * (m.val : ℂ) + (A₀ j - A₀ k))) +
        AddCircle.fourierCoeffOn hT (fun t ↦ A₂ t k l) (nₖ k - nₖ l) := by rfl

end PerturbativeDefs

section PerturbativeTheorems

private theorem floquet_shifted_denom {n : Type*} {T : ℝ} {A₀ F₀ : n → ℂ} {nₖ : n → ℤ}
    (hdecomp : ∀ j, A₀ j = F₀ j + Complex.I * (nₖ j : ℝ) * ((2 * Real.pi / T : ℝ) : ℂ))
    (k l : n) (m : ℤ) :
    (2 * (Real.pi : ℂ) * Complex.I / (T : ℂ)) * ((m + nₖ l : ℤ) : ℂ) + (F₀ l - A₀ k) =
      (2 * (Real.pi : ℂ) * Complex.I / (T : ℂ)) * (m : ℂ) + (A₀ l - A₀ k) := by
  rw [hdecomp l]
  push_cast
  ring

private theorem hasDerivAt_matrix_entry {n : Type*} [Finite n] {P : ℝ → Matrix n n ℂ}
    {M : Matrix n n ℂ} {t : ℝ} (h : HasDerivAt P M t) (k l : n) :
    HasDerivAt (fun s ↦ P s k l) (M k l) t := by
  let : Fintype n := Fintype.ofFinite n
  let eval : Matrix n n ℂ →L[ℝ] ℂ :=
    { toFun := fun A ↦ A k l
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      cont := (continuous_apply l).comp (continuous_apply k) }
  exact eval.hasFDerivAt.comp_hasDerivAt t h

variable {n : Type*} [Fintype n] [DecidableEq n]

private theorem floquet_order1_entry_deriv {T : ℝ} {A₀ F₀ : n → ℂ} {nₖ : n → ℤ}
    {A₁ P₁ : ℝ → Matrix n n ℂ} {F₁ : Matrix n n ℂ}
    (hP₁_ode : ∀ t, HasDerivAt P₁
      (Matrix.diagonal A₀ * P₁ t - P₁ t * Matrix.diagonal F₀ +
        A₁ t * floquetUnperturbedFactor T nₖ t - floquetUnperturbedFactor T nₖ t * F₁) t)
    (k l : n) (t : ℝ) :
    HasDerivAt (fun s ↦ P₁ s k l)
      (A₀ k * P₁ t k l - P₁ t k l * F₀ l +
        A₁ t k l * Complex.exp (Complex.I * (nₖ l : ℝ) * ((2 * Real.pi / T : ℝ) : ℂ) * (t : ℂ)) -
        Complex.exp (Complex.I * (nₖ k : ℝ) * ((2 * Real.pi / T : ℝ) : ℂ) * (t : ℂ)) * F₁ k l)
      t := by
  refine (hasDerivAt_matrix_entry (hP₁_ode t) k l).congr_deriv ?_
  simp [floquetUnperturbedFactor_def]

private theorem floquet_order1_entry_hasSum_zero {T : ℝ} (hT : 0 < T) {A₀ F₀ : n → ℂ}
    {nₖ : n → ℤ} {A₁ P₁ : ℝ → Matrix n n ℂ} {F₁ : Matrix n n ℂ}
    (hA₁_cont : Continuous A₁) (hP₁_per : Function.Periodic P₁ T) (hP₁_zero : P₁ 0 = 0)
    (hP₁_ode : ∀ t, HasDerivAt P₁
      (Matrix.diagonal A₀ * P₁ t - P₁ t * Matrix.diagonal F₀ +
        A₁ t * floquetUnperturbedFactor T nₖ t - floquetUnperturbedFactor T nₖ t * F₁) t)
    (k l : n) :
    HasSum (fun r : ℤ ↦ AddCircle.fourierCoeffOn hT (fun t ↦ P₁ t k l) r) 0 := by
  have hP₁_cont : Continuous P₁ :=
    continuous_iff_continuousAt.2 fun t ↦ (hP₁_ode t).continuousAt
  have hP₁kl_cont : Continuous (fun t ↦ P₁ t k l) :=
    (continuous_apply l).comp ((continuous_apply k).comp hP₁_cont)
  have hA₁kl_cont : Continuous (fun t ↦ A₁ t k l) :=
    (continuous_apply l).comp ((continuous_apply k).comp hA₁_cont)
  have hexp_cont (q : ℤ) : Continuous
      (fun t : ℝ ↦ Complex.exp (Complex.I * (q : ℝ) * ((2 * Real.pi / T : ℝ) : ℂ) * (t : ℂ))) := by
    have hcoe : Continuous (fun t : ℝ ↦ (t : ℂ)) := Complex.continuous_ofReal
    fun_prop
  have hrhs_cont : Continuous (fun t : ℝ ↦
      A₀ k * P₁ t k l - P₁ t k l * F₀ l +
        A₁ t k l * Complex.exp (Complex.I * (nₖ l : ℝ) * ((2 * Real.pi / T : ℝ) : ℂ) * (t : ℂ)) -
        Complex.exp (Complex.I * (nₖ k : ℝ) * ((2 * Real.pi / T : ℝ) : ℂ) * (t : ℂ)) * F₁ k l) :=
    (((continuous_const.mul hP₁kl_cont).sub (hP₁kl_cont.mul continuous_const)).add
      (hA₁kl_cont.mul (hexp_cont (nₖ l)))).sub ((hexp_cont (nₖ k)).mul continuous_const)
  have hper_kl : Function.Periodic (fun t ↦ P₁ t k l) T := fun t ↦ by
    simpa using congrArg (fun M : Matrix n n ℂ ↦ M k l) (hP₁_per t)
  have h0 : P₁ 0 k l = 0 := by simp [hP₁_zero]
  simpa only [h0] using hasSum_fourierCoeffOn_of_periodic_hasDerivAt hT
    (floquet_order1_entry_deriv hP₁_ode k l) hrhs_cont hper_kl

private theorem floquet_order1_fourier_eq {T : ℝ} (hT : 0 < T) {A₀ F₀ : n → ℂ} {nₖ : n → ℤ}
    {A₁ P₁ : ℝ → Matrix n n ℂ} {F₁ : Matrix n n ℂ}
    (hA₁_cont : Continuous A₁) (hP₁_per : Function.Periodic P₁ T)
    (hP₁_ode : ∀ t, HasDerivAt P₁
      (Matrix.diagonal A₀ * P₁ t - P₁ t * Matrix.diagonal F₀ +
        A₁ t * floquetUnperturbedFactor T nₖ t - floquetUnperturbedFactor T nₖ t * F₁) t)
    (k l : n) (r : ℤ) :
    ((2 * (Real.pi : ℂ) * Complex.I / (T : ℂ)) * (r : ℂ) + (F₀ l - A₀ k)) *
        AddCircle.fourierCoeffOn hT (fun t ↦ P₁ t k l) r =
      AddCircle.fourierCoeffOn hT (fun t ↦ A₁ t k l) (r - nₖ l) -
        (if r = nₖ k then F₁ k l else 0) := by
  have hP₁_cont : Continuous P₁ :=
    continuous_iff_continuousAt.2 fun t ↦ (hP₁_ode t).continuousAt
  have hP₁kl_cont : Continuous (fun t ↦ P₁ t k l) :=
    (continuous_apply l).comp ((continuous_apply k).comp hP₁_cont)
  have hA₁kl_cont : Continuous (fun t ↦ A₁ t k l) :=
    (continuous_apply l).comp ((continuous_apply k).comp hA₁_cont)
  have hexp_cont (q : ℤ) : Continuous
      (fun t : ℝ ↦ Complex.exp (Complex.I * (q : ℝ) * ((2 * Real.pi / T : ℝ) : ℂ) * (t : ℂ))) := by
    have hcoe : Continuous (fun t : ℝ ↦ (t : ℂ)) := Complex.continuous_ofReal
    fun_prop
  have hrhs_cont : Continuous (fun t : ℝ ↦
      A₀ k * P₁ t k l - P₁ t k l * F₀ l +
        A₁ t k l * Complex.exp (Complex.I * (nₖ l : ℝ) * ((2 * Real.pi / T : ℝ) : ℂ) * (t : ℂ)) -
        Complex.exp (Complex.I * (nₖ k : ℝ) * ((2 * Real.pi / T : ℝ) : ℂ) * (t : ℂ)) * F₁ k l) :=
    (((continuous_const.mul hP₁kl_cont).sub (hP₁kl_cont.mul continuous_const)).add
      (hA₁kl_cont.mul (hexp_cont (nₖ l)))).sub ((hexp_cont (nₖ k)).mul continuous_const)
  have hper_kl : Function.Periodic (fun t ↦ P₁ t k l) T := fun t ↦ by
    simpa using congrArg (fun M : Matrix n n ℂ ↦ M k l) (hP₁_per t)
  have hfc := fourierCoeffOn_hasDerivAt_periodic hT
    (floquet_order1_entry_deriv hP₁_ode k l) hrhs_cont hper_kl r
  have hi1 : IntervalIntegrable (fun t ↦ A₀ k * P₁ t k l) volume 0 T :=
    (continuous_const.mul hP₁kl_cont).intervalIntegrable 0 T
  have hi2 : IntervalIntegrable (fun t ↦ P₁ t k l * F₀ l) volume 0 T :=
    (hP₁kl_cont.mul continuous_const).intervalIntegrable 0 T
  have hi3 : IntervalIntegrable
      (fun t ↦ A₁ t k l *
        Complex.exp (Complex.I * (nₖ l : ℝ) * ((2 * Real.pi / T : ℝ) : ℂ) * (t : ℂ))) volume 0 T :=
    (hA₁kl_cont.mul (hexp_cont (nₖ l))).intervalIntegrable 0 T
  have hi4 : IntervalIntegrable
      (fun t ↦ Complex.exp (Complex.I * (nₖ k : ℝ) * ((2 * Real.pi / T : ℝ) : ℂ) * (t : ℂ)) *
        F₁ k l) volume 0 T :=
    ((hexp_cont (nₖ k)).mul continuous_const).intervalIntegrable 0 T
  rw [TauCeti.fourierCoeffOn_sub hT ((hi1.sub hi2).add hi3) hi4,
    TauCeti.fourierCoeffOn_add hT (hi1.sub hi2) hi3,
    TauCeti.fourierCoeffOn_sub hT hi1 hi2,
    AddCircle.fourierCoeffOn_const_mul,
    show AddCircle.fourierCoeffOn hT (fun t ↦ P₁ t k l * F₀ l) r =
        F₀ l * AddCircle.fourierCoeffOn hT (fun t ↦ P₁ t k l) r by
      simpa only [mul_comm] using AddCircle.fourierCoeffOn_const_mul
        (hab := hT) (f := fun t ↦ P₁ t k l) (c := F₀ l) (n := r),
    fourierCoeffOn_shift_exp hT (fun t ↦ A₁ t k l) (nₖ l) r,
    fourierCoeffOn_const_mul_exp hT (F₁ k l) (nₖ k) r] at hfc
  linear_combination -hfc

private theorem floquet_P1_fourier_shifted {T : ℝ} (hT : 0 < T) {A₀ F₀ : n → ℂ} {nₖ : n → ℤ}
    (hdecomp : ∀ j, A₀ j = F₀ j + Complex.I * (nₖ j : ℝ) * ((2 * Real.pi / T : ℝ) : ℂ))
    (hF₀_im : ∀ j, (F₀ j).im ∈ Set.Ico (-(2 * Real.pi / T) / 2) ((2 * Real.pi / T) / 2))
    {A₁ P₁ : ℝ → Matrix n n ℂ} {F₁ : Matrix n n ℂ}
    (hA₁_cont : Continuous A₁) (hP₁_per : Function.Periodic P₁ T)
    (hP₁_ode : ∀ t, HasDerivAt P₁
      (Matrix.diagonal A₀ * P₁ t - P₁ t * Matrix.diagonal F₀ +
        A₁ t * floquetUnperturbedFactor T nₖ t - floquetUnperturbedFactor T nₖ t * F₁) t)
    (k l : n) {m : ℤ} (hm : m ≠ nₖ k - nₖ l) :
    AddCircle.fourierCoeffOn hT (fun t ↦ P₁ t k l) (m + nₖ l) =
      AddCircle.fourierCoeffOn hT (fun t ↦ A₁ t k l) m /
        ((2 * (Real.pi : ℂ) * Complex.I / (T : ℂ)) * (m : ℂ) + (A₀ l - A₀ k)) := by
  have hmode := floquet_order1_fourier_eq hT hA₁_cont hP₁_per hP₁_ode k l (m + nₖ l)
  have hne : m + nₖ l ≠ nₖ k := fun h ↦ hm (by omega)
  simp only [add_sub_cancel_right, hne, ↓reduceIte, sub_zero] at hmode
  rw [floquet_shifted_denom hdecomp k l m] at hmode
  have hden_ne : (2 * (Real.pi : ℂ) * Complex.I / (T : ℂ)) * (m : ℂ) + (A₀ l - A₀ k) ≠ 0 := by
    rw [hdecomp l, hdecomp k, ← add_sub_assoc]
    exact floquetDenominator_ne_zero_of_ne hT (hF₀_im k) (hF₀_im l) hm
  exact eq_div_of_mul_eq hden_ne (by rw [mul_comm]; exact hmode)

/-- **First-order perturbative Floquet matrix theorem.** Let `T > 0`, `Ω = 2π / T`, and suppose
`A₀ j = F₀ j + i nₖ(j) Ω` with `Im(F₀ j) ∈ [-Ω / 2, Ω / 2)` for every `j`. If `(P₁, F₁)` solves
the first-order periodic Floquet perturbation equation
`P₁' = diag(A₀) P₁ - P₁ diag(F₀) + A₁ P₀ - P₀ F₁` with `P₁ 0 = 0`, then every entry `F₁ k l`
coincides with `TauCeti.floquetFirstOrderEntry hT A₀ F₀ nₖ A₁ k l`. -/
theorem floquetFirstOrder_eq_of_ode {T : ℝ} (hT : 0 < T) {A₀ F₀ : n → ℂ} {nₖ : n → ℤ}
    (hdecomp : ∀ j, A₀ j = F₀ j + Complex.I * (nₖ j : ℝ) * ((2 * Real.pi / T : ℝ) : ℂ))
    (hF₀_im : ∀ j, (F₀ j).im ∈ Set.Ico (-(2 * Real.pi / T) / 2) ((2 * Real.pi / T) / 2))
    {A₁ P₁ : ℝ → Matrix n n ℂ} {F₁ : Matrix n n ℂ}
    (hA₁_cont : Continuous A₁) (hP₁_per : Function.Periodic P₁ T) (hP₁_zero : P₁ 0 = 0)
    (hP₁_ode : ∀ t, HasDerivAt P₁
      (Matrix.diagonal A₀ * P₁ t - P₁ t * Matrix.diagonal F₀ +
        A₁ t * floquetUnperturbedFactor T nₖ t - floquetUnperturbedFactor T nₖ t * F₁) t)
    (k l : n) :
    F₁ k l = floquetFirstOrderEntry hT A₀ F₀ nₖ A₁ k l := by
  by_cases hkl : F₀ k = F₀ l
  · rw [floquetFirstOrderEntry_of_eq hT A₀ F₀ nₖ A₁ hkl]
    have hmode := floquet_order1_fourier_eq hT hA₁_cont hP₁_per hP₁_ode k l (nₖ k)
    simp only [↓reduceIte] at hmode
    have hcoeff0 : (2 * (Real.pi : ℂ) * Complex.I / (T : ℂ)) * (nₖ k : ℂ) + (F₀ l - A₀ k) = 0 := by
      rw [hdecomp k, hkl]
      push_cast
      ring
    rw [hcoeff0, zero_mul] at hmode
    exact (sub_eq_zero.mp hmode.symm).symm
  · rw [floquetFirstOrderEntry_of_ne hT A₀ F₀ nₖ A₁ hkl]
    have hsum0 := floquet_order1_entry_hasSum_zero hT hA₁_cont hP₁_per hP₁_zero hP₁_ode k l
    have hsum_shift : HasSum (fun m : ℤ ↦ AddCircle.fourierCoeffOn hT (fun t ↦ P₁ t k l) (m +
        nₖ l)) 0 :=
      (Equiv.addRight (nₖ l)).hasSum_iff.2 hsum0
    have hmode_all (m : ℤ) :
        AddCircle.fourierCoeffOn hT (fun t ↦ P₁ t k l) (m + nₖ l) =
          AddCircle.fourierCoeffOn hT (fun t ↦ A₁ t k l) m /
            ((2 * (Real.pi : ℂ) * Complex.I / (T : ℂ)) * (m : ℂ) + (A₀ l - A₀ k)) -
          (if m = nₖ k - nₖ l then F₁ k l / (F₀ l - F₀ k) else 0) := by
      have hmode := floquet_order1_fourier_eq hT hA₁_cont hP₁_per hP₁_ode k l (m + nₖ l)
      simp only [add_sub_cancel_right] at hmode
      rw [floquet_shifted_denom hdecomp k l m] at hmode
      have hden_ne : (2 * (Real.pi : ℂ) * Complex.I / (T : ℂ)) * (m : ℂ) + (A₀ l - A₀ k) ≠ 0 := by
        rw [hdecomp l, hdecomp k, ← add_sub_assoc]
        exact floquetDenominator_ne_zero hT (hF₀_im k) (hF₀_im l) hkl
      by_cases hm : m = nₖ k - nₖ l
      · have hmk : m + nₖ l = nₖ k := by omega
        have hden_eq : (2 * (Real.pi : ℂ) * Complex.I / (T : ℂ)) * (m : ℂ) + (A₀ l - A₀ k) =
            F₀ l - F₀ k := by
          rw [hm, hdecomp l, hdecomp k]
          push_cast
          ring
        rw [ite_eq_left hmk, hden_eq] at hmode
        rw [ite_eq_left hm, hden_eq]
        have hF_ne : F₀ l - F₀ k ≠ 0 := sub_ne_zero.2 (Ne.symm hkl)
        field_simp [hF_ne] at hmode ⊢
        linear_combination hmode
      · have hmk : m + nₖ l ≠ nₖ k := fun h ↦ hm (by omega)
        simp only [hmk, ↓reduceIte, sub_zero] at hmode
        simp only [hm, ↓reduceIte, sub_zero]
        exact eq_div_of_mul_eq hden_ne (by rw [mul_comm]; exact hmode)
    have hsum_single :
        HasSum (fun m : ℤ ↦ if m = nₖ k - nₖ l then F₁ k l / (F₀ l - F₀ k) else 0)
          (F₁ k l / (F₀ l - F₀ k)) :=
      hasSum_ite_eq (nₖ k - nₖ l) (F₁ k l / (F₀ l - F₀ k))
    have hsum_A :
        HasSum (fun m : ℤ ↦ AddCircle.fourierCoeffOn hT (fun t ↦ A₁ t k l) m /
            ((2 * (Real.pi : ℂ) * Complex.I / (T : ℂ)) * (m : ℂ) + (A₀ l - A₀ k)))
          (F₁ k l / (F₀ l - F₀ k)) := by
      have hadd := hsum_shift.add hsum_single
      rw [zero_add] at hadd
      refine hadd.congr_fun fun m ↦ ?_
      rw [hmode_all m, sub_add_cancel]
    have hF_ne : F₀ l - F₀ k ≠ 0 := sub_ne_zero.2 (Ne.symm hkl)
    rw [hsum_A.tsum_eq, mul_div_cancel₀ _ hF_ne]

/-- Finite-Fourier-support corollary of `TauCeti.floquetFirstOrder_eq_of_ode`: when `A₁ · k l` has
Fourier support contained in a finite set `S : Finset ℤ` and `F₀ k ≠ F₀ l`, `F₁ k l` equals the
explicit finite sum over `S`. -/
theorem floquetFirstOrder_eq_of_ode_finset {T : ℝ} (hT : 0 < T) {A₀ F₀ : n → ℂ} {nₖ : n → ℤ}
    (hdecomp : ∀ j, A₀ j = F₀ j + Complex.I * (nₖ j : ℝ) * ((2 * Real.pi / T : ℝ) : ℂ))
    (hF₀_im : ∀ j, (F₀ j).im ∈ Set.Ico (-(2 * Real.pi / T) / 2) ((2 * Real.pi / T) / 2))
    {A₁ P₁ : ℝ → Matrix n n ℂ} {F₁ : Matrix n n ℂ}
    (hA₁_cont : Continuous A₁) (hP₁_per : Function.Periodic P₁ T) (hP₁_zero : P₁ 0 = 0)
    (hP₁_ode : ∀ t, HasDerivAt P₁
      (Matrix.diagonal A₀ * P₁ t - P₁ t * Matrix.diagonal F₀ +
        A₁ t * floquetUnperturbedFactor T nₖ t - floquetUnperturbedFactor T nₖ t * F₁) t)
    {k l : n} (hkl : F₀ k ≠ F₀ l) {S : Finset ℤ}
    (hsupp : ∀ m ∉ S, AddCircle.fourierCoeffOn hT (fun t ↦ A₁ t k l) m = 0) :
    F₁ k l = (F₀ l - F₀ k) * ∑ m ∈ S,
      AddCircle.fourierCoeffOn hT (fun t ↦ A₁ t k l) m /
        ((2 * (Real.pi : ℂ) * Complex.I / (T : ℂ)) * (m : ℂ) + (A₀ l - A₀ k)) := by
  rw [floquetFirstOrder_eq_of_ode hT hdecomp hF₀_im hA₁_cont hP₁_per hP₁_zero hP₁_ode k l,
    floquetFirstOrderEntry_of_ne hT A₀ F₀ nₖ A₁ hkl, tsum_eq_sum]
  intro m hm
  rw [hsupp m hm, zero_div]

private theorem floquet_order2_raw_eq {T : ℝ} (hT : 0 < T) {A₀ F₀ : n → ℂ} {nₖ : n → ℤ}
    (hdecomp : ∀ j, A₀ j = F₀ j + Complex.I * (nₖ j : ℝ) * ((2 * Real.pi / T : ℝ) : ℂ))
    {A₁ A₂ P₁ P₂ : ℝ → Matrix n n ℂ} {F₁ F₂ : Matrix n n ℂ}
    (hA₁_cont : Continuous A₁) (hA₂_cont : Continuous A₂) (hP₁_cont : Continuous P₁)
    (hP₂_per : Function.Periodic P₂ T)
    (hP₂_ode : ∀ t, HasDerivAt P₂
      (Matrix.diagonal A₀ * P₂ t - P₂ t * Matrix.diagonal F₀ +
        A₁ t * P₁ t + A₂ t * floquetUnperturbedFactor T nₖ t -
        P₁ t * F₁ - floquetUnperturbedFactor T nₖ t * F₂) t)
    {k l : n} (hkl : F₀ k = F₀ l) :
    F₂ k l =
      (∑ j : n, AddCircle.fourierCoeffOn hT (fun t ↦ A₁ t k j * P₁ t j l) (nₖ k)) -
        (∑ j : n, AddCircle.fourierCoeffOn hT (fun t ↦ P₁ t k j) (nₖ k) * F₁ j l) +
        AddCircle.fourierCoeffOn hT (fun t ↦ A₂ t k l) (nₖ k - nₖ l) := by
  have hP₂_cont : Continuous P₂ :=
    continuous_iff_continuousAt.2 fun t ↦ (hP₂_ode t).continuousAt
  have hP₁_e (i j : n) : Continuous (fun t ↦ P₁ t i j) :=
    (continuous_apply j).comp ((continuous_apply i).comp hP₁_cont)
  have hP₂_e (i j : n) : Continuous (fun t ↦ P₂ t i j) :=
    (continuous_apply j).comp ((continuous_apply i).comp hP₂_cont)
  have hA₁_e (i j : n) : Continuous (fun t ↦ A₁ t i j) :=
    (continuous_apply j).comp ((continuous_apply i).comp hA₁_cont)
  have hA₂_e (i j : n) : Continuous (fun t ↦ A₂ t i j) :=
    (continuous_apply j).comp ((continuous_apply i).comp hA₂_cont)
  have hexp_cont (q : ℤ) : Continuous
      (fun t : ℝ ↦ Complex.exp (Complex.I * (q : ℝ) * ((2 * Real.pi / T : ℝ) : ℂ) * (t : ℂ))) := by
    have hcoe : Continuous (fun t : ℝ ↦ (t : ℂ)) := Complex.continuous_ofReal
    fun_prop
  have hP₂kl_deriv (t : ℝ) : HasDerivAt (fun s ↦ P₂ s k l)
      (A₀ k * P₂ t k l - P₂ t k l * F₀ l + (∑ j : n, A₁ t k j * P₁ t j l) +
        A₂ t k l * Complex.exp (Complex.I * (nₖ l : ℝ) * ((2 * Real.pi / T : ℝ) : ℂ) * (t : ℂ)) -
        (∑ j : n, P₁ t k j * F₁ j l) -
        Complex.exp (Complex.I * (nₖ k : ℝ) * ((2 * Real.pi / T : ℝ) : ℂ) * (t : ℂ)) * F₂ k l)
      t := by
    refine (hasDerivAt_matrix_entry (hP₂_ode t) k l).congr_deriv ?_
    simp only [Matrix.sub_apply, Matrix.add_apply, floquetUnperturbedFactor_def,
      Matrix.diagonal_mul, Matrix.mul_diagonal]
    simp only [Matrix.mul_apply]
  have hsum1_cont : Continuous (fun t ↦ ∑ j : n, A₁ t k j * P₁ t j l) :=
    continuous_finset_sum_fun Finset.univ (fun j t ↦ A₁ t k j * P₁ t j l)
      fun j _ ↦ (hA₁_e k j).mul (hP₁_e j l)
  have hsum2_cont : Continuous (fun t ↦ ∑ j : n, P₁ t k j * F₁ j l) :=
    continuous_finset_sum_fun Finset.univ (fun j t ↦ P₁ t k j * F₁ j l)
      fun j _ ↦ (hP₁_e k j).mul continuous_const
  have hrhs₂_cont : Continuous (fun t : ℝ ↦
      A₀ k * P₂ t k l - P₂ t k l * F₀ l + (∑ j : n, A₁ t k j * P₁ t j l) +
        A₂ t k l * Complex.exp (Complex.I * (nₖ l : ℝ) * ((2 * Real.pi / T : ℝ) : ℂ) * (t : ℂ)) -
        (∑ j : n, P₁ t k j * F₁ j l) -
        Complex.exp (Complex.I * (nₖ k : ℝ) * ((2 * Real.pi / T : ℝ) : ℂ) * (t : ℂ)) * F₂ k l) :=
    (((((continuous_const.mul (hP₂_e k l)).sub
        ((hP₂_e k l).mul continuous_const)).add hsum1_cont).add
      ((hA₂_e k l).mul (hexp_cont (nₖ l)))).sub hsum2_cont).sub
      ((hexp_cont (nₖ k)).mul continuous_const)
  have hP₂kl_per : Function.Periodic (fun t ↦ P₂ t k l) T := fun t ↦ by
    simpa using congrArg (fun M : Matrix n n ℂ ↦ M k l) (hP₂_per t)
  have hfc₂ := fourierCoeffOn_hasDerivAt_periodic hT hP₂kl_deriv hrhs₂_cont hP₂kl_per (nₖ k)
  have hi_a : IntervalIntegrable (fun t ↦ A₀ k * P₂ t k l) volume 0 T :=
    (continuous_const.mul (hP₂_e k l)).intervalIntegrable 0 T
  have hi_b : IntervalIntegrable (fun t ↦ P₂ t k l * F₀ l) volume 0 T :=
    ((hP₂_e k l).mul continuous_const).intervalIntegrable 0 T
  have hi_c : IntervalIntegrable (fun t ↦ ∑ j : n, A₁ t k j * P₁ t j l) volume 0 T :=
    hsum1_cont.intervalIntegrable 0 T
  have hi_d : IntervalIntegrable (fun t ↦ A₂ t k l *
      Complex.exp (Complex.I * (nₖ l : ℝ) * ((2 * Real.pi / T : ℝ) : ℂ) * (t : ℂ))) volume 0 T :=
    ((hA₂_e k l).mul (hexp_cont (nₖ l))).intervalIntegrable 0 T
  have hi_e : IntervalIntegrable (fun t ↦ ∑ j : n, P₁ t k j * F₁ j l) volume 0 T :=
    hsum2_cont.intervalIntegrable 0 T
  have hi_f : IntervalIntegrable (fun t ↦
      Complex.exp (Complex.I * (nₖ k : ℝ) * ((2 * Real.pi / T : ℝ) : ℂ) * (t : ℂ)) * F₂ k l)
      volume 0 T :=
    ((hexp_cont (nₖ k)).mul continuous_const).intervalIntegrable 0 T
  rw [TauCeti.fourierCoeffOn_sub hT ((((hi_a.sub hi_b).add hi_c).add hi_d).sub hi_e) hi_f,
    TauCeti.fourierCoeffOn_sub hT (((hi_a.sub hi_b).add hi_c).add hi_d) hi_e,
    TauCeti.fourierCoeffOn_add hT ((hi_a.sub hi_b).add hi_c) hi_d,
    TauCeti.fourierCoeffOn_add hT (hi_a.sub hi_b) hi_c,
    TauCeti.fourierCoeffOn_sub hT hi_a hi_b,
    AddCircle.fourierCoeffOn_const_mul,
    show AddCircle.fourierCoeffOn hT (fun t ↦ P₂ t k l * F₀ l) (nₖ k) =
        F₀ l * AddCircle.fourierCoeffOn hT (fun t ↦ P₂ t k l) (nₖ k) by
      simpa only [mul_comm] using AddCircle.fourierCoeffOn_const_mul
        (hab := hT) (f := fun t ↦ P₂ t k l) (c := F₀ l) (n := nₖ k),
    fourierCoeffOn_shift_exp hT (fun t ↦ A₂ t k l) (nₖ l) (nₖ k),
    fourierCoeffOn_const_mul_exp hT (F₂ k l) (nₖ k) (nₖ k),
    fourierCoeffOn_sum hT Finset.univ (fun j t ↦ A₁ t k j * P₁ t j l)
      (fun j _ ↦ (hA₁_e k j).mul (hP₁_e j l)) (nₖ k),
    fourierCoeffOn_sum hT Finset.univ (fun j t ↦ P₁ t k j * F₁ j l)
      (fun j _ ↦ (hP₁_e k j).mul continuous_const) (nₖ k)] at hfc₂
  simp only [↓reduceIte] at hfc₂
  have hcancel : (2 * (Real.pi : ℂ) * Complex.I / (T : ℂ)) * (nₖ k : ℂ) + (F₀ l - A₀ k) = 0 := by
    rw [hdecomp k, hkl]; push_cast; ring
  have hsum_e : (∑ j : n, AddCircle.fourierCoeffOn hT (fun t ↦ P₁ t k j * F₁ j l) (nₖ k)) =
      ∑ j : n, AddCircle.fourierCoeffOn hT (fun t ↦ P₁ t k j) (nₖ k) * F₁ j l := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simpa only [mul_comm] using AddCircle.fourierCoeffOn_const_mul
      (hab := hT) (f := fun t ↦ P₁ t k j) (c := F₁ j l) (n := nₖ k)
  rw [hsum_e] at hfc₂
  linear_combination -hfc₂ - hcancel * AddCircle.fourierCoeffOn hT (fun t ↦ P₂ t k l) (nₖ k)

/-- **Second-order perturbative Floquet matrix theorem.** Let `T > 0`, `Ω = 2π / T`, and suppose
`A₀ j = F₀ j + i nₖ(j) Ω` with `Im(F₀ j) ∈ [-Ω / 2, Ω / 2)` for every `j`. Suppose `(P₁, F₁)` and
`(P₂, F₂)` solve the first- and second-order periodic perturbation ODEs with `P₁ 0 = 0`, and that
`A₁` is continuous and `T`-periodic and `A₂` is continuous. Then for every degenerate pair `(k, l)`
with `F₀ k = F₀ l`, `F₂ k l` equals `TauCeti.floquetSecondOrderEntry hT A₀ nₖ A₁ A₂ F₁ k l`. -/
theorem floquetSecondOrder_eq_of_ode {T : ℝ} (hT : 0 < T) {A₀ F₀ : n → ℂ} {nₖ : n → ℤ}
    (hdecomp : ∀ j, A₀ j = F₀ j + Complex.I * (nₖ j : ℝ) * ((2 * Real.pi / T : ℝ) : ℂ))
    (hF₀_im : ∀ j, (F₀ j).im ∈ Set.Ico (-(2 * Real.pi / T) / 2) ((2 * Real.pi / T) / 2))
    {A₁ A₂ P₁ P₂ : ℝ → Matrix n n ℂ} {F₁ F₂ : Matrix n n ℂ}
    (hA₁_cont : Continuous A₁) (hA₁_per : Function.Periodic A₁ T) (hA₂_cont : Continuous A₂)
    (hP₁_per : Function.Periodic P₁ T) (hP₁_zero : P₁ 0 = 0)
    (hP₁_ode : ∀ t, HasDerivAt P₁
      (Matrix.diagonal A₀ * P₁ t - P₁ t * Matrix.diagonal F₀ +
        A₁ t * floquetUnperturbedFactor T nₖ t - floquetUnperturbedFactor T nₖ t * F₁) t)
    (hP₂_per : Function.Periodic P₂ T)
    (hP₂_ode : ∀ t, HasDerivAt P₂
      (Matrix.diagonal A₀ * P₂ t - P₂ t * Matrix.diagonal F₀ +
        A₁ t * P₁ t + A₂ t * floquetUnperturbedFactor T nₖ t -
        P₁ t * F₁ - floquetUnperturbedFactor T nₖ t * F₂) t)
    {k l : n} (hkl : F₀ k = F₀ l) :
    F₂ k l = floquetSecondOrderEntry hT A₀ nₖ A₁ A₂ F₁ k l := by
  have hP₁_cont : Continuous P₁ :=
    continuous_iff_continuousAt.2 fun t ↦ (hP₁_ode t).continuousAt
  have hP₁_e (i j : n) : Continuous (fun t ↦ P₁ t i j) :=
    (continuous_apply j).comp ((continuous_apply i).comp hP₁_cont)
  have hA₁_e (i j : n) : Continuous (fun t ↦ A₁ t i j) :=
    (continuous_apply j).comp ((continuous_apply i).comp hA₁_cont)
  have hF₂_raw := floquet_order2_raw_eq hT hdecomp hA₁_cont hA₂_cont hP₁_cont hP₂_per hP₂_ode hkl
  have hterm1 (j : n) :
      AddCircle.fourierCoeffOn hT (fun t ↦ A₁ t k j * P₁ t j l) (nₖ k) =
        ∑' m : {m : ℤ // m ≠ nₖ j - nₖ l},
          (AddCircle.fourierCoeffOn hT (fun t ↦ A₁ t k j) (nₖ k - nₖ l - m.val) -
              AddCircle.fourierCoeffOn hT (fun t ↦ A₁ t k j) (nₖ k - nₖ j)) *
            AddCircle.fourierCoeffOn hT (fun t ↦ A₁ t j l) m.val /
            ((2 * (Real.pi : ℂ) * Complex.I / (T : ℂ)) * (m.val : ℂ) + (A₀ l - A₀ j)) := by
    have hA₁kj_per : Function.Periodic (fun t ↦ A₁ t k j) T := fun t ↦ by
      simpa using congrArg (fun M : Matrix n n ℂ ↦ M k j) (hA₁_per t)
    have hP₁jl_per : Function.Periodic (fun t ↦ P₁ t j l) T := fun t ↦ by
      simpa using congrArg (fun M : Matrix n n ℂ ↦ M j l) (hP₁_per t)
    have hconv := hasSum_fourierCoeffOn_mul_periodic hT (hA₁_e k j) (hP₁_e j l)
      hA₁kj_per hP₁jl_per (nₖ k)
    let e : ℤ ≃ ℤ :=
      { toFun := fun m ↦ nₖ k - nₖ l - m
        invFun := fun r ↦ nₖ k - nₖ l - r
        left_inv := fun m ↦ by ring
        right_inv := fun r ↦ by ring }
    have hconv1 : HasSum (fun m : ℤ ↦
        AddCircle.fourierCoeffOn hT (fun t ↦ A₁ t k j) (nₖ k - nₖ l - m) *
          AddCircle.fourierCoeffOn hT (fun t ↦ P₁ t j l) (m + nₖ l))
        (AddCircle.fourierCoeffOn hT (fun t ↦ A₁ t k j * P₁ t j l) (nₖ k)) := by
      have h1 := e.hasSum_iff.2 hconv
      refine h1.congr_fun fun m ↦ ?_
      have hidx : nₖ k - (nₖ k - nₖ l - m) = m + nₖ l := by ring
      change AddCircle.fourierCoeffOn hT (fun t ↦ A₁ t k j) (nₖ k - nₖ l - m) *
          AddCircle.fourierCoeffOn hT (fun t ↦ P₁ t j l) (m + nₖ l) =
        AddCircle.fourierCoeffOn hT (fun t ↦ A₁ t k j) (nₖ k - nₖ l - m) *
          AddCircle.fourierCoeffOn hT (fun t ↦ P₁ t j l) (nₖ k - (nₖ k - nₖ l - m))
      rw [hidx]
    have hzero_shift : HasSum (fun m : ℤ ↦
        AddCircle.fourierCoeffOn hT (fun t ↦ A₁ t k j) (nₖ k - nₖ j) *
          AddCircle.fourierCoeffOn hT (fun t ↦ P₁ t j l) (m + nₖ l)) 0 := by
      have hsh : HasSum (fun m : ℤ ↦ AddCircle.fourierCoeffOn hT (fun t ↦ P₁ t j l) (m + nₖ l)) 0 :=
        (Equiv.addRight (nₖ l)).hasSum_iff.2
          (floquet_order1_entry_hasSum_zero hT hA₁_cont hP₁_per hP₁_zero hP₁_ode j l)
      simpa only [mul_zero] using hsh.mul_left (AddCircle.fourierCoeffOn hT (fun t ↦ A₁ t k j)
          (nₖ k - nₖ j))
    let g : ℤ → ℂ := fun m ↦
      (AddCircle.fourierCoeffOn hT (fun t ↦ A₁ t k j) (nₖ k - nₖ l - m) -
          AddCircle.fourierCoeffOn hT (fun t ↦ A₁ t k j) (nₖ k - nₖ j)) *
        AddCircle.fourierCoeffOn hT (fun t ↦ P₁ t j l) (m + nₖ l)
    have hg_sum : HasSum g (AddCircle.fourierCoeffOn hT (fun t ↦ A₁ t k j * P₁ t j l) (nₖ k)) := by
      have hdiff := hconv1.sub hzero_shift
      rw [sub_zero] at hdiff
      exact hdiff.congr_fun fun m ↦ by dsimp [g]; ring
    have hsub_sum : HasSum (fun m : {m : ℤ // m ≠ nₖ j - nₖ l} ↦ g m.val)
        (AddCircle.fourierCoeffOn hT (fun t ↦ A₁ t k j * P₁ t j l) (nₖ k)) := by
      refine (hasSum_subtype_iff_of_support_subset (f := g)
        (s := {m : ℤ | m ≠ nₖ j - nₖ l}) ?_).2 hg_sum
      intro m hm
      rw [Set.mem_ofPred_eq]
      intro heq
      apply hm
      have hidx : nₖ k - nₖ l - m = nₖ k - nₖ j := by omega
      simp [g, hidx]
    have hfinal : HasSum (fun m : {m : ℤ // m ≠ nₖ j - nₖ l} ↦
        (AddCircle.fourierCoeffOn hT (fun t ↦ A₁ t k j) (nₖ k - nₖ l - m.val) -
            AddCircle.fourierCoeffOn hT (fun t ↦ A₁ t k j) (nₖ k - nₖ j)) *
          AddCircle.fourierCoeffOn hT (fun t ↦ A₁ t j l) m.val /
          ((2 * (Real.pi : ℂ) * Complex.I / (T : ℂ)) * (m.val : ℂ) + (A₀ l - A₀ j)))
        (AddCircle.fourierCoeffOn hT (fun t ↦ A₁ t k j * P₁ t j l) (nₖ k)) := by
      refine hsub_sum.congr_fun fun m ↦ ?_
      dsimp only [g]
      rw [floquet_P1_fourier_shifted hT hdecomp hF₀_im hA₁_cont hP₁_per hP₁_ode j l m.property,
        mul_div_assoc]
    exact hfinal.tsum_eq.symm
  have hterm2 (j : n) :
      -(AddCircle.fourierCoeffOn hT (fun t ↦ P₁ t k j) (nₖ k) * F₁ j l) =
        ∑' m : {m : ℤ // m ≠ nₖ k - nₖ j},
          AddCircle.fourierCoeffOn hT (fun t ↦ A₁ t k j) m.val * F₁ j l /
            ((2 * (Real.pi : ℂ) * Complex.I / (T : ℂ)) * (m.val : ℂ) + (A₀ j - A₀ k)) := by
    have hsh : HasSum (fun m : ℤ ↦ AddCircle.fourierCoeffOn hT (fun t ↦ P₁ t k j) (m + nₖ j)) 0 :=
      (Equiv.addRight (nₖ j)).hasSum_iff.2
        (floquet_order1_entry_hasSum_zero hT hA₁_cont hP₁_per hP₁_zero hP₁_ode k j)
    have hsingle : HasSum (fun m : ℤ ↦
        if m = nₖ k - nₖ j then AddCircle.fourierCoeffOn hT (fun t ↦ P₁ t k j) (nₖ k) else 0)
        (AddCircle.fourierCoeffOn hT (fun t ↦ P₁ t k j) (nₖ k)) :=
      hasSum_ite_eq (nₖ k - nₖ j) (AddCircle.fourierCoeffOn hT (fun t ↦ P₁ t k j) (nₖ k))
    let g : ℤ → ℂ := fun m ↦
      if m = nₖ k - nₖ j then 0 else AddCircle.fourierCoeffOn hT (fun t ↦ P₁ t k j) (m + nₖ j)
    have hg_sum : HasSum g (-AddCircle.fourierCoeffOn hT (fun t ↦ P₁ t k j) (nₖ k)) := by
      have hrest := hsh.sub hsingle
      rw [zero_sub] at hrest
      refine hrest.congr_fun fun m ↦ ?_
      by_cases hm : m = nₖ k - nₖ j
      · have hidx : m + nₖ j = nₖ k := by omega
        dsimp only [g]
        rw [ite_eq_left hm, ite_eq_left hm, hidx, sub_self]
      · simp [g, hm]
    have hsub_sum : HasSum (fun m : {m : ℤ // m ≠ nₖ k - nₖ j} ↦
        AddCircle.fourierCoeffOn hT (fun t ↦ P₁ t k j) (m.val + nₖ j))
        (-AddCircle.fourierCoeffOn hT (fun t ↦ P₁ t k j) (nₖ k)) := by
      have hs := (hasSum_subtype_iff_of_support_subset (f := g)
        (s := {m : ℤ | m ≠ nₖ k - nₖ j}) fun m hm ↦ by
          rw [Set.mem_ofPred_eq]
          intro heq
          exact hm (by simp [g, heq])).2 hg_sum
      exact hs.congr_fun fun m ↦ by
        dsimp only [g, Function.comp_apply]
        rw [ite_eq_right m.property]
    have hmul := hsub_sum.mul_right (F₁ j l)
    rw [neg_mul] at hmul
    have hfinal : HasSum (fun m : {m : ℤ // m ≠ nₖ k - nₖ j} ↦
        AddCircle.fourierCoeffOn hT (fun t ↦ A₁ t k j) m.val * F₁ j l /
          ((2 * (Real.pi : ℂ) * Complex.I / (T : ℂ)) * (m.val : ℂ) + (A₀ j - A₀ k)))
        (-(AddCircle.fourierCoeffOn hT (fun t ↦ P₁ t k j) (nₖ k) * F₁ j l)) := by
      refine hmul.congr_fun fun m ↦ ?_
      rw [floquet_P1_fourier_shifted hT hdecomp hF₀_im hA₁_cont hP₁_per hP₁_ode k j m.property]
      ring
    exact hfinal.tsum_eq.symm
  rw [hF₂_raw, floquetSecondOrderEntry_def, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  congr 1
  · exact Finset.sum_congr rfl fun j _ ↦ hterm1 j
  · exact Finset.sum_congr rfl fun j _ ↦ hterm2 j

/-- Finite-Fourier-support corollary of `TauCeti.floquetSecondOrder_eq_of_ode`: when every entry of
`A₁` has Fourier support contained in a finite set `S : Finset ℤ`, `F₂ k l` (for `F₀ k = F₀ l`)
equals the explicit finite double sum over `S`. -/
theorem floquetSecondOrder_eq_of_ode_finset {T : ℝ} (hT : 0 < T) {A₀ F₀ : n → ℂ} {nₖ : n → ℤ}
    (hdecomp : ∀ j, A₀ j = F₀ j + Complex.I * (nₖ j : ℝ) * ((2 * Real.pi / T : ℝ) : ℂ))
    (hF₀_im : ∀ j, (F₀ j).im ∈ Set.Ico (-(2 * Real.pi / T) / 2) ((2 * Real.pi / T) / 2))
    {A₁ A₂ P₁ P₂ : ℝ → Matrix n n ℂ} {F₁ F₂ : Matrix n n ℂ}
    (hA₁_cont : Continuous A₁) (hA₁_per : Function.Periodic A₁ T) (hA₂_cont : Continuous A₂)
    (hP₁_per : Function.Periodic P₁ T) (hP₁_zero : P₁ 0 = 0)
    (hP₁_ode : ∀ t, HasDerivAt P₁
      (Matrix.diagonal A₀ * P₁ t - P₁ t * Matrix.diagonal F₀ +
        A₁ t * floquetUnperturbedFactor T nₖ t - floquetUnperturbedFactor T nₖ t * F₁) t)
    (hP₂_per : Function.Periodic P₂ T)
    (hP₂_ode : ∀ t, HasDerivAt P₂
      (Matrix.diagonal A₀ * P₂ t - P₂ t * Matrix.diagonal F₀ +
        A₁ t * P₁ t + A₂ t * floquetUnperturbedFactor T nₖ t -
        P₁ t * F₁ - floquetUnperturbedFactor T nₖ t * F₂) t)
    {k l : n} (hkl : F₀ k = F₀ l) {S : Finset ℤ}
    (hsupp : ∀ i j, ∀ m ∉ S, AddCircle.fourierCoeffOn hT (fun t ↦ A₁ t i j) m = 0) :
    F₂ k l =
      (∑ j : n, ∑ m ∈ S.erase (nₖ j - nₖ l),
          (AddCircle.fourierCoeffOn hT (fun t ↦ A₁ t k j) (nₖ k - nₖ l - m) -
              AddCircle.fourierCoeffOn hT (fun t ↦ A₁ t k j) (nₖ k - nₖ j)) *
            AddCircle.fourierCoeffOn hT (fun t ↦ A₁ t j l) m /
            ((2 * (Real.pi : ℂ) * Complex.I / (T : ℂ)) * (m : ℂ) + (A₀ l - A₀ j))) +
        (∑ j : n, ∑ m ∈ S.erase (nₖ k - nₖ j),
          AddCircle.fourierCoeffOn hT (fun t ↦ A₁ t k j) m * F₁ j l /
            ((2 * (Real.pi : ℂ) * Complex.I / (T : ℂ)) * (m : ℂ) + (A₀ j - A₀ k))) +
        AddCircle.fourierCoeffOn hT (fun t ↦ A₂ t k l) (nₖ k - nₖ l) := by
  rw [floquetSecondOrder_eq_of_ode hT hdecomp hF₀_im hA₁_cont hA₁_per hA₂_cont hP₁_per hP₁_zero
      hP₁_ode hP₂_per hP₂_ode hkl, floquetSecondOrderEntry_def]
  have hsub_fin (r : ℤ) (g : ℤ → ℂ) (hg : ∀ m ∉ S, g m = 0) :
      (∑' m : {m : ℤ // m ≠ r}, g m.val) = ∑ m ∈ S.erase r, g m := by
    let emb : {x // x ∈ S.erase r} ↪ {m : ℤ // m ≠ r} :=
      ⟨fun x ↦ ⟨x.val, (Finset.mem_erase.mp x.property).1⟩, fun a b hab ↦
        Subtype.ext (by simpa using congrArg Subtype.val hab)⟩
    rw [tsum_eq_sum (s := (S.erase r).attach.map emb)]
    · rw [Finset.sum_map]
      exact Finset.sum_attach (S.erase r) g
    · intro m hm
      by_cases hmS : m.val ∈ S
      · exfalso
        apply hm
        exact Finset.mem_map.2 ⟨⟨m.val, Finset.mem_erase.2 ⟨m.property, hmS⟩⟩, Finset.mem_attach _
            _, rfl⟩
      · exact hg m.val hmS
  congr 1
  congr 1
  · refine Finset.sum_congr rfl fun j _ ↦
      hsub_fin (nₖ j - nₖ l)
        (fun m ↦ (AddCircle.fourierCoeffOn hT (fun t ↦ A₁ t k j) (nₖ k - nₖ l - m) -
            AddCircle.fourierCoeffOn hT (fun t ↦ A₁ t k j) (nₖ k - nₖ j)) *
          AddCircle.fourierCoeffOn hT (fun t ↦ A₁ t j l) m /
          ((2 * (Real.pi : ℂ) * Complex.I / (T : ℂ)) * (m : ℂ) + (A₀ l - A₀ j)))
        fun m hm ↦ by rw [hsupp j l m hm, mul_zero, zero_div]
  · refine Finset.sum_congr rfl fun j _ ↦
      hsub_fin (nₖ k - nₖ j)
        (fun m ↦ AddCircle.fourierCoeffOn hT (fun t ↦ A₁ t k j) m * F₁ j l /
          ((2 * (Real.pi : ℂ) * Complex.I / (T : ℂ)) * (m : ℂ) + (A₀ j - A₀ k)))
        fun m hm ↦ by rw [hsupp k j m hm, zero_mul, zero_div]

end PerturbativeTheorems

/-! ### Concrete `[Nontrivial]` Witnesses -/

section Witnesses

/-- Concrete `2 × 2` complex periodic Floquet witness: the diagonal periodic matrix
`diag(i, -i)` over period `T = 2π` admits an explicit Floquet representation `(P, Q)` with
`P 0 = 1`, `P' = A P - P Q`, and monodromy eigenvalue `1`. -/
theorem exists_fin_two_complex_floquet_witness :
    ∃ (A : ℝ → Matrix (Fin 2) (Fin 2) ℂ) (P : ℝ → Matrix (Fin 2) (Fin 2) ℂ)
      (Q : Matrix (Fin 2) (Fin 2) ℂ),
      Continuous A ∧ Function.Periodic A (2 * Real.pi) ∧
        IsFloquetRepresentation A (2 * Real.pi) P Q ∧ P 0 = 1 ∧
        (∀ t, HasDerivAt P (A t * P t - P t * Q) t) ∧
        (∃ v : Fin 2 → ℂ, v ≠ 0 ∧ dysonSeriesLeft A (2 * Real.pi) *ᵥ v = (1 : ℂ) • v) := by
  let A : ℝ → Matrix (Fin 2) (Fin 2) ℂ := fun _ ↦
    Matrix.diagonal fun i : Fin 2 ↦ if i = 0 then Complex.I else -Complex.I
  have hA : Continuous A := continuous_const
  have hper : Function.Periodic A (2 * Real.pi) := fun _ ↦ rfl
  obtain ⟨P, Q, hrep, hP0, hPderiv⟩ :=
    exists_isFloquetRepresentation_of_continuous_periodic hA (mul_pos two_pos Real.pi_pos).ne' hper
  refine ⟨A, P, Q, hA, hper, hrep, hP0, hPderiv, ?_⟩
  let x : ℝ → Fin 2 → ℂ := fun t i ↦
    if i = 0 then Complex.exp (Complex.I * (t : ℂ)) else 0
  have hx_ne : x ≠ 0 := by
    intro h0
    have h := congrFun (congrFun h0 0) 0
    simp [x] at h
  have hx_deriv (t : ℝ) : HasDerivAt x (A t *ᵥ x t) t := by
    rw [hasDerivAt_pi]
    intro i
    fin_cases i
    · have hc : HasDerivAt (fun s : ℝ ↦ Complex.I * (s : ℂ)) Complex.I t := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul Complex.I
      refine ((Complex.hasDerivAt_exp (Complex.I * (t : ℂ))).comp t hc).congr_deriv ?_
      simp [A, x, Matrix.mulVec_diagonal, mul_comm]
    · simpa [A, x, Matrix.mulVec_diagonal] using hasDerivAt_const t (0 : ℂ)
  have hx_twist (t : ℝ) : x (t + 2 * Real.pi) = (1 : ℂ) • x t := by
    ext i
    fin_cases i
    · simp only [x, one_smul, ofReal_add, ofReal_mul, ofReal_ofNat, mul_add]
      rw [Complex.exp_add]
      have h2pi : Complex.exp (Complex.I * (2 * (Real.pi : ℂ))) = 1 := by
        simpa [mul_comm, mul_assoc] using Complex.exp_two_pi_mul_I
      rw [h2pi, mul_one]
    · simp [x]
  exact (exists_ne_zero_hasDerivAt_mulVec_and_add_eq_smul_iff_complex hA hper 1).1
    ⟨x, hx_ne, hx_deriv, hx_twist⟩

/-- Concrete folding-number witness: for `Ω = 2`, the frequency `ω = 5 = -1 + 3 * 2` folds to
`foldingNumber 2 5 = 3` and `foldedFreq 2 5 = -1 ∈ [-1, 1)`, while `ω = 1 / 2` lies already in
`[-1, 1)` with `foldingNumber 2 (1 / 2) = 0` and `foldedFreq 2 (1 / 2) = 1 / 2`. -/
theorem exists_foldingNumber_witness :
    foldingNumber 2 5 = 3 ∧ foldedFreq 2 5 = -1 ∧
      foldingNumber 2 (1 / 2) = 0 ∧ foldedFreq 2 (1 / 2) = 1 / 2 := by
  have h1 := foldingNumber_eq_of_mem_Ico (Ω := 2) two_pos (ω₀ := -1) (m := 3) (by norm_num)
  have h2 := foldingNumber_eq_of_mem_Ico (Ω := 2) two_pos (ω₀ := 1 / 2) (m := 0) (by norm_num)
  norm_num at h1 h2
  exact ⟨h1.1, h1.2, h2.1, h2.2⟩

/-- Concrete `2 × 2` nontrivial witness for `TauCeti.floquetFirstOrderEntry` and
`TauCeti.floquetSecondOrderEntry`: with period `T = 2π` (`Ω = 1`), degenerate unperturbed diagonal
`A₀ = (0, i)` (`F₀ = (0, 0)`, `nₖ = (0, 1)`), off-diagonal periodic perturbation
`A₁(t) = [[0, e^{-it}], [e^{it}, 0]]`, and `A₂ = 0`, we have `F₁ = [[0, 1], [1, 0]]`, `F₂ = 0`,
matching both `floquetFirstOrderEntry` and `floquetSecondOrderEntry` with nonzero off-diagonal
first-order Floquet matrix entry `F₁ 0 1 = 1 ≠ 0`. -/
theorem exists_fin_two_perturbative_floquet_witness :
    ∃ (A₀ F₀ : Fin 2 → ℂ) (nₖ : Fin 2 → ℤ) (A₁ A₂ : ℝ → Matrix (Fin 2) (Fin 2) ℂ)
      (F₁ F₂ : Matrix (Fin 2) (Fin 2) ℂ),
      (∀ j, A₀ j = F₀ j + Complex.I * (nₖ j : ℝ) * ((2 * Real.pi / (2 * Real.pi) : ℝ) : ℂ)) ∧
      (∀ j, (F₀ j).im ∈ Set.Ico (-(2 * Real.pi / (2 * Real.pi)) / 2)
        ((2 * Real.pi / (2 * Real.pi)) / 2)) ∧
      F₁ 0 1 = 1 ∧ F₁ 0 1 ≠ 0 ∧
      (∀ k l, F₁ k l =
        floquetFirstOrderEntry (mul_pos two_pos Real.pi_pos) A₀ F₀ nₖ A₁ k l) ∧
      (∀ k l, F₂ k l =
        floquetSecondOrderEntry (mul_pos two_pos Real.pi_pos) A₀ nₖ A₁ A₂ F₁ k l) := by
  have hT : (0 : ℝ) < 2 * Real.pi := mul_pos two_pos Real.pi_pos
  have hΩ : (2 * Real.pi / (2 * Real.pi) : ℝ) = 1 := div_self hT.ne'
  let nₖ : Fin 2 → ℤ := fun i ↦ if i = 0 then 0 else 1
  let F₀ : Fin 2 → ℂ := fun _ ↦ 0
  let A₀ : Fin 2 → ℂ := fun i ↦
    F₀ i + Complex.I * (nₖ i : ℝ) * ((2 * Real.pi / (2 * Real.pi) : ℝ) : ℂ)
  let A₁ : ℝ → Matrix (Fin 2) (Fin 2) ℂ := fun t ↦ Matrix.of fun i j ↦
    if i = 0 ∧ j = 1 then Complex.exp (-Complex.I * (t : ℂ))
    else if i = 1 ∧ j = 0 then Complex.exp (Complex.I * (t : ℂ))
    else 0
  let A₂ : ℝ → Matrix (Fin 2) (Fin 2) ℂ := fun _ ↦ 0
  let P₁ : ℝ → Matrix (Fin 2) (Fin 2) ℂ := fun _ ↦ 0
  let P₂ : ℝ → Matrix (Fin 2) (Fin 2) ℂ := fun _ ↦ 0
  let F₁ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦ if i = j then 0 else 1
  let F₂ : Matrix (Fin 2) (Fin 2) ℂ := 0
  have hA₁_cont : Continuous A₁ := by
    refine continuous_matrix fun i j ↦ ?_
    have hcoe : Continuous (fun t : ℝ ↦ (t : ℂ)) := Complex.continuous_ofReal
    fin_cases i <;> fin_cases j <;> simp only [A₁, Matrix.of_apply]
    · exact continuous_const
    · simpa using (continuous_const.mul hcoe).neg.cexp
    · simpa using (continuous_const.mul hcoe).cexp
    · exact continuous_const
  have hA₁_per : Function.Periodic A₁ (2 * Real.pi) := fun t ↦ by
    ext i j
    fin_cases i <;> fin_cases j
    · simp [A₁]
    · have hneg : Complex.exp (-(Complex.I * (2 * (Real.pi : ℂ)))) = 1 := by
        have : Complex.I * (2 * (Real.pi : ℂ)) = 2 * (Real.pi : ℂ) * Complex.I := by ring
        rw [this, Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one]
      simp [A₁, mul_add, Complex.exp_add, hneg]
    · have hpos : Complex.exp (Complex.I * (2 * (Real.pi : ℂ))) = 1 := by
        simpa [mul_comm, mul_assoc] using Complex.exp_two_pi_mul_I
      simp [A₁, mul_add, Complex.exp_add, hpos]
    · simp [A₁]
  have hP₁_ode (t : ℝ) : HasDerivAt P₁
      (Matrix.diagonal A₀ * P₁ t - P₁ t * Matrix.diagonal F₀ +
        A₁ t * floquetUnperturbedFactor (2 * Real.pi) nₖ t -
        floquetUnperturbedFactor (2 * Real.pi) nₖ t * F₁) t := by
    have hzero : Matrix.diagonal A₀ * P₁ t - P₁ t * Matrix.diagonal F₀ +
        A₁ t * floquetUnperturbedFactor (2 * Real.pi) nₖ t -
        floquetUnperturbedFactor (2 * Real.pi) nₖ t * F₁ = 0 := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [P₁, A₁, F₁, nₖ, floquetUnperturbedFactor_def, Matrix.mul_diagonal,
          Matrix.diagonal_mul, ← Complex.exp_add]
    rw [hzero]
    exact hasDerivAt_const t (0 : Matrix (Fin 2) (Fin 2) ℂ)
  have hP₂_ode (t : ℝ) : HasDerivAt P₂
      (Matrix.diagonal A₀ * P₂ t - P₂ t * Matrix.diagonal F₀ +
        A₁ t * P₁ t + A₂ t * floquetUnperturbedFactor (2 * Real.pi) nₖ t -
        P₁ t * F₁ - floquetUnperturbedFactor (2 * Real.pi) nₖ t * F₂) t := by
    have hzero : Matrix.diagonal A₀ * P₂ t - P₂ t * Matrix.diagonal F₀ +
        A₁ t * P₁ t + A₂ t * floquetUnperturbedFactor (2 * Real.pi) nₖ t -
        P₁ t * F₁ - floquetUnperturbedFactor (2 * Real.pi) nₖ t * F₂ = 0 := by
      simp [P₁, P₂, A₂, F₂]
    rw [hzero]
    exact hasDerivAt_const t (0 : Matrix (Fin 2) (Fin 2) ℂ)
  have hF₀_im (j : Fin 2) : (F₀ j).im ∈ Set.Ico (-(2 * Real.pi / (2 * Real.pi)) / 2)
      ((2 * Real.pi / (2 * Real.pi)) / 2) := by
    rw [hΩ]; simp [F₀]; norm_num
  refine ⟨A₀, F₀, nₖ, A₁, A₂, F₁, F₂, fun _ ↦ rfl, hF₀_im,
    by simp [F₁], by simp [F₁], ?_, ?_⟩
  · intro k l
    exact floquetFirstOrder_eq_of_ode hT (fun _ ↦ rfl) hF₀_im hA₁_cont (fun _ ↦ rfl) rfl hP₁_ode k l
  · intro k l
    exact floquetSecondOrder_eq_of_ode hT (fun _ ↦ rfl) hF₀_im hA₁_cont hA₁_per continuous_const
      (fun _ ↦ rfl) rfl hP₁_ode (fun _ ↦ rfl) hP₂_ode (by simp [F₀])

end Witnesses

end TauCeti
