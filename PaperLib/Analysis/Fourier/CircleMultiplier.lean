/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.Analysis.Sobolev.Circle.Duality
public import TauCeti.Analysis.Sobolev.Circle.Multiplier
public import TauCeti.Analysis.Sobolev.Circle.OfContinuousMap

import TauCeti.Analysis.Fourier.Monomial

/-!
# Sobolev Fourier Multipliers, Absolute Derivative, and Hardy Commutators on the Circle

General Sobolev Fourier multipliers, the absolute derivative `|D|`, orthogonal frequency
projections (`freqProj`, Hardy projections `hardyPosProj` / `hardyNegProj`, symmetric cutoffs
`freqCutoffProj`), smooth real multiplication positivity on `H⁰`, high-frequency Hardy–multiplier
commutator decay estimates, and concrete witnesses on `AddCircle (2 * Real.pi)`.

## Main declarations

* `TauCeti.CircleSobolev.fourierMultiplier`, `TauCeti.CircleSobolev.coeff_fourierMultiplier`,
  `TauCeti.CircleSobolev.norm_fourierMultiplier_le`,
  `TauCeti.CircleSobolev.opNorm_fourierMultiplier_le`,
  `TauCeti.CircleSobolev.fourierMultiplier_single`, `TauCeti.CircleSobolev.fourierMultiplier_comp`,
  `TauCeti.CircleSobolev.fourierMultiplier_add`, `TauCeti.CircleSobolev.fourierMultiplier_smul`,
  `TauCeti.CircleSobolev.fourierMultiplier_neg`, `TauCeti.CircleSobolev.fourierMultiplier_one`,
  `TauCeti.CircleSobolev.fourierMultiplier_zero`,
  `TauCeti.CircleSobolev.inclusion_fourierMultiplier`,
  `TauCeti.CircleSobolev.fourierMultiplier_inclusion`,
  `TauCeti.CircleSobolev.fourierMultiplier_smulRight`,
  `TauCeti.CircleSobolev.boundedFourierMultiplier`,
  `TauCeti.CircleSobolev.fourierMultiplierEquiv`,
  `TauCeti.CircleSobolev.isCompactOperator_fourierMultiplier`,
  `TauCeti.CircleSobolev.inner_fourierMultiplier_of_real`,
  `TauCeti.CircleSobolev.re_inner_fourierMultiplier_self_nonneg`: general Sobolev Fourier
  multipliers, two-sided equivalences, compactness, and Hilbert symmetry / nonnegativity.
* `TauCeti.CircleSobolev.absDeriv`, `TauCeti.CircleSobolev.coeff_absDeriv`,
  `TauCeti.CircleSobolev.coeff_absDeriv_two_pi`, `TauCeti.CircleSobolev.opNorm_absDeriv_le`,
  `TauCeti.CircleSobolev.inner_absDeriv_inclusion`,
  `TauCeti.CircleSobolev.re_inner_inclusion_absDeriv_nonneg`,
  `TauCeti.CircleSobolev.freqProj`, `TauCeti.CircleSobolev.hardyPosProj`,
  `TauCeti.CircleSobolev.hardyNegProj`, `TauCeti.CircleSobolev.freqCutoffProj`,
  `TauCeti.CircleSobolev.norm_sq_eq_freqProj_add_compl`,
  `TauCeti.CircleSobolev.freqProj_comm_fourierMultiplier`,
  `TauCeti.CircleSobolev.hardyPosProj_add_hardyNegProj`,
  `TauCeti.CircleSobolev.absDeriv_comp_hardyPosProj`,
  `TauCeti.CircleSobolev.absDeriv_comp_hardyNegProj`,
  `TauCeti.CircleSobolev.norm_derivative_eq_norm_absDeriv`: absolute derivative, projections, and
  polar relations.
* `TauCeti.CircleSobolev.inner_mulFourierSeries_of_real`,
  `TauCeti.CircleSobolev.re_inner_mulFourierSeries_nonneg`,
  `TauCeti.CircleSobolev.im_inner_mulFourierSeries_eq_zero`,
  `TauCeti.CircleSobolev.norm_mulFourierSeries_sq_le_mul_re_inner`,
  `TauCeti.CircleSobolev.norm_mulFourierSeries_le_of_norm_le`: smooth multiplication on `H⁰`.
* `TauCeti.CircleSobolev.norm_hardyPosProj_mulFourierSeries_hardyNegProj_of_cutoff`,
  `TauCeti.CircleSobolev.norm_hardyNegProj_mulFourierSeries_hardyPosProj_of_cutoff`,
  `TauCeti.CircleSobolev.norm_comm_hardyPosProj_mulFourierSeries_of_cutoff`,
  `TauCeti.CircleSobolev.tsum_if_abs_gt_norm_fourierCoeff_le`,
  `TauCeti.CircleSobolev.exists_norm_comm_hardyPosProj_mulFourierSeries_of_cutoff`: high-frequency
  Hardy cross-term and commutator decay of order `(1 + R)^(-k)`.
* `TauCeti.CircleSobolev.witness_fourierMultiplierEquiv`,
  `TauCeti.CircleSobolev.witness_isCompactOperator_fourierMultiplier`,
  `TauCeti.CircleSobolev.witness_comm_hardyPosProj_mulFourierSeries_ne_zero`,
  `TauCeti.CircleSobolev.witness_real_nonneg_mulFourierSeries_and_comm`: concrete witnesses on
  `AddCircle (2 * Real.pi)`.

## References

* Roberto de A. Capistrano-Filho, William Artiles Roqueta, *Optimal Polynomial Stabilization of
  the Linearized Periodic Whitham--Boussinesq System*, arXiv:2608.25226 (2026) (source licensed
  under CC0 1.0).
-/

public section

noncomputable section

open Complex Filter MeasureTheory Topology
open scoped ContDiff ENNReal InnerProductSpace

namespace TauCeti.CircleSobolev

/-! ### 1. General Sobolev Fourier Multipliers -/

section FourierMultiplier

variable {s t : ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- A weighted multiplier bound `∀ n, weight t n * ‖m n‖ ≤ C * weight s n` forces `0 ≤ C`. -/
theorem nonneg_of_weight_mul_norm_le {C : ℝ} {m : ℤ → ℂ}
    (hm : ∀ n : ℤ, weight t n * ‖m n‖ ≤ C * weight s n) : 0 ≤ C := by
  have h0 := hm 0
  have hs0 : 0 < weight s 0 := weight_pos s 0
  have hlhs : 0 ≤ weight t 0 * ‖m 0‖ := mul_nonneg (weight_nonneg t 0) (norm_nonneg _)
  nlinarith

private theorem weight_mul_norm_smul_le {C : ℝ} {m : ℤ → ℂ}
    (hm : ∀ n : ℤ, weight t n * ‖m n‖ ≤ C * weight s n) (a : CircleSobolev s E) (n : ℤ) :
    weight t n * ‖m n • a.coeff n‖ ≤ C * (weight s n * ‖a.coeff n‖) := by
  rw [norm_smul, ← mul_assoc]
  exact (mul_le_mul_of_nonneg_right (hm n) (norm_nonneg _)).trans_eq (by ring)

/-- General Fourier multiplier `a ↦ (n ↦ m n • a.coeff n)` from `H^s` to `H^t`. -/
def fourierMultiplier (m : ℤ → ℂ) {s t C : ℝ}
    (hm : ∀ n : ℤ, weight t n * ‖m n‖ ≤ C * weight s n) :
    CircleSobolev s E →L[ℂ] CircleSobolev t E :=
  LinearMap.mkContinuous
    { toFun a := ⟨fun n ↦ m n • a.coeff n, memℓp_of_forall_le (weight_mul_norm_smul_le hm a)⟩
      map_add' a b := CircleSobolev.ext (funext fun n ↦ smul_add (m n) (a.coeff n) (b.coeff n))
      map_smul' c a := CircleSobolev.ext (funext fun n ↦ smul_comm (m n) c (a.coeff n)) }
    C fun a ↦ norm_le_of_forall_le (weight_mul_norm_smul_le hm a)

/-- The `n`-th Fourier coefficient of `fourierMultiplier m hm a` is `m n • a.coeff n`. -/
@[simp]
theorem coeff_fourierMultiplier (m : ℤ → ℂ) {C : ℝ}
    (hm : ∀ n : ℤ, weight t n * ‖m n‖ ≤ C * weight s n) (a : CircleSobolev s E) (n : ℤ) :
    (fourierMultiplier m hm a).coeff n = m n • a.coeff n := (rfl)

/-- Norm bound `‖fourierMultiplier m hm a‖ ≤ C * ‖a‖`. -/
theorem norm_fourierMultiplier_le (m : ℤ → ℂ) {C : ℝ}
    (hm : ∀ n : ℤ, weight t n * ‖m n‖ ≤ C * weight s n) (a : CircleSobolev s E) :
    ‖fourierMultiplier m hm a‖ ≤ C * ‖a‖ :=
  norm_le_of_forall_le (weight_mul_norm_smul_le hm a)

/-- Operator norm bound `‖fourierMultiplier m hm‖ ≤ C`. -/
theorem opNorm_fourierMultiplier_le (m : ℤ → ℂ) {C : ℝ}
    (hm : ∀ n : ℤ, weight t n * ‖m n‖ ≤ C * weight s n) :
    ‖(fourierMultiplier m hm : CircleSobolev s E →L[ℂ] CircleSobolev t E)‖ ≤ C :=
  ContinuousLinearMap.opNorm_le_bound _ (nonneg_of_weight_mul_norm_le hm)
    (norm_fourierMultiplier_le m hm)

/-- Action of `fourierMultiplier` on a Fourier monomial `single n x`. -/
@[simp]
theorem fourierMultiplier_single (m : ℤ → ℂ) {C : ℝ}
    (hm : ∀ n : ℤ, weight t n * ‖m n‖ ≤ C * weight s n) (n : ℤ) (x : E) :
    fourierMultiplier m hm (single n x) = single n (m n • x) :=
  CircleSobolev.ext <| funext fun k ↦ by by_cases hk : k = n <;> simp [hk]

/-- Pointwise equal symbols induce identical Fourier multipliers. -/
theorem fourierMultiplier_congr {m₁ m₂ : ℤ → ℂ} {C₁ C₂ : ℝ}
    (hm₁ : ∀ n : ℤ, weight t n * ‖m₁ n‖ ≤ C₁ * weight s n)
    (hm₂ : ∀ n : ℤ, weight t n * ‖m₂ n‖ ≤ C₂ * weight s n) (h : ∀ n : ℤ, m₁ n = m₂ n) :
    (fourierMultiplier (E := E) m₁ hm₁ : CircleSobolev s E →L[ℂ] CircleSobolev t E) =
      fourierMultiplier m₂ hm₂ :=
  ContinuousLinearMap.ext fun a ↦ CircleSobolev.ext <| funext fun n ↦ by simp [h n]

/-- Composition of Fourier multipliers multiplies their symbols pointwise. -/
theorem fourierMultiplier_comp {u : ℝ} {m₁ m₂ : ℤ → ℂ} {C₁ C₂ : ℝ}
    (hm₁ : ∀ n : ℤ, weight u n * ‖m₁ n‖ ≤ C₁ * weight t n)
    (hm₂ : ∀ n : ℤ, weight t n * ‖m₂ n‖ ≤ C₂ * weight s n) :
    (fourierMultiplier (E := E) m₁ hm₁).comp (fourierMultiplier m₂ hm₂) =
      fourierMultiplier (fun n ↦ m₁ n * m₂ n) (C := C₁ * C₂) (fun n ↦ by
        have hC₁ : 0 ≤ C₁ := nonneg_of_weight_mul_norm_le hm₁
        calc weight u n * ‖m₁ n * m₂ n‖
            = (weight u n * ‖m₁ n‖) * ‖m₂ n‖ := by rw [norm_mul, mul_assoc]
          _ ≤ (C₁ * weight t n) * ‖m₂ n‖ := mul_le_mul_of_nonneg_right (hm₁ n) (norm_nonneg _)
          _ = C₁ * (weight t n * ‖m₂ n‖) := by ring
          _ ≤ C₁ * (C₂ * weight s n) := mul_le_mul_of_nonneg_left (hm₂ n) hC₁
          _ = (C₁ * C₂) * weight s n := by ring) :=
  ContinuousLinearMap.ext fun a ↦ CircleSobolev.ext <| funext fun n ↦ by simp [mul_smul]

/-- Sum of two Fourier multipliers. -/
theorem fourierMultiplier_add {m₁ m₂ : ℤ → ℂ} {C₁ C₂ : ℝ}
    (hm₁ : ∀ n : ℤ, weight t n * ‖m₁ n‖ ≤ C₁ * weight s n)
    (hm₂ : ∀ n : ℤ, weight t n * ‖m₂ n‖ ≤ C₂ * weight s n) :
    (fourierMultiplier (E := E) m₁ hm₁) + fourierMultiplier m₂ hm₂ =
      fourierMultiplier (m₁ + m₂) (C := C₁ + C₂) (fun n ↦ by
        calc weight t n * ‖(m₁ + m₂) n‖
            ≤ weight t n * ‖m₁ n‖ + weight t n * ‖m₂ n‖ := by
              rw [← mul_add]; exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (weight_nonneg t n)
          _ ≤ C₁ * weight s n + C₂ * weight s n := add_le_add (hm₁ n) (hm₂ n)
          _ = (C₁ + C₂) * weight s n := by ring) :=
  ContinuousLinearMap.ext fun a ↦ CircleSobolev.ext <| funext fun n ↦ by simp [add_smul]

/-- Scalar multiple of a Fourier multiplier. -/
theorem fourierMultiplier_smul (c : ℂ) {m : ℤ → ℂ} {C : ℝ}
    (hm : ∀ n : ℤ, weight t n * ‖m n‖ ≤ C * weight s n) :
    c • (fourierMultiplier (E := E) m hm) =
      fourierMultiplier (c • m) (C := ‖c‖ * C) (fun n ↦ by
        calc weight t n * ‖(c • m) n‖
            = ‖c‖ * (weight t n * ‖m n‖) := by rw [Pi.smul_apply, smul_eq_mul, norm_mul]; ring
          _ ≤ ‖c‖ * (C * weight s n) := mul_le_mul_of_nonneg_left (hm n) (norm_nonneg _)
          _ = (‖c‖ * C) * weight s n := by ring) :=
  ContinuousLinearMap.ext fun a ↦ CircleSobolev.ext <| funext fun n ↦ by simp [smul_smul]

/-- Negation of a Fourier multiplier. -/
theorem fourierMultiplier_neg {m : ℤ → ℂ} {C : ℝ}
    (hm : ∀ n : ℤ, weight t n * ‖m n‖ ≤ C * weight s n) :
    -(fourierMultiplier (E := E) m hm) =
      fourierMultiplier (-m) (C := C) (fun n ↦ by simpa using hm n) :=
  ContinuousLinearMap.ext fun a ↦ CircleSobolev.ext <| funext fun n ↦ by simp [neg_smul]

/-- Constant-one Fourier multiplier on `H^s` is the identity. -/
@[simp]
theorem fourierMultiplier_one {C : ℝ} (hm : ∀ n : ℤ, weight s n * ‖(1 : ℂ)‖ ≤ C * weight s n) :
    (fourierMultiplier (fun _ ↦ (1 : ℂ)) hm : CircleSobolev s E →L[ℂ] CircleSobolev s E) =
      ContinuousLinearMap.id ℂ _ :=
  ContinuousLinearMap.ext fun a ↦ CircleSobolev.ext <| funext fun n ↦ by simp

/-- Zero Fourier multiplier is the zero operator. -/
@[simp]
theorem fourierMultiplier_zero {C : ℝ} (hm : ∀ n : ℤ, weight t n * ‖(0 : ℂ)‖ ≤ C * weight s n) :
    (fourierMultiplier (0 : ℤ → ℂ) hm : CircleSobolev s E →L[ℂ] CircleSobolev t E) = 0 :=
  ContinuousLinearMap.ext fun a ↦ CircleSobolev.ext <| funext fun n ↦ by simp

/-- Compatibility of `fourierMultiplier` with a weaker target Sobolev inclusion `u ≤ t`. -/
theorem inclusion_fourierMultiplier {u : ℝ} (hut : u ≤ t) (m : ℤ → ℂ) {C : ℝ}
    (hm : ∀ n : ℤ, weight t n * ‖m n‖ ≤ C * weight s n) (a : CircleSobolev s E) :
    inclusion hut (fourierMultiplier m hm a) =
      fourierMultiplier m (C := C) (fun n ↦
        (mul_le_mul_of_nonneg_right (weight_le_weight hut n) (norm_nonneg _)).trans (hm n)) a :=
  CircleSobolev.ext <| funext fun n ↦ by simp

/-- Compatibility of `fourierMultiplier` with a stronger source Sobolev inclusion `s ≤ u`. -/
theorem fourierMultiplier_inclusion {u : ℝ} (hsu : s ≤ u) (m : ℤ → ℂ) {C : ℝ}
    (hm : ∀ n : ℤ, weight t n * ‖m n‖ ≤ C * weight s n) (a : CircleSobolev u E) :
    fourierMultiplier m hm (inclusion hsu a) =
      fourierMultiplier m (C := C) (fun n ↦
        (hm n).trans (mul_le_mul_of_nonneg_left (weight_le_weight hsu n)
          (nonneg_of_weight_mul_norm_le hm))) a :=
  CircleSobolev.ext <| funext fun n ↦ by simp

/-- Compatibility of `fourierMultiplier` with vector scaling `smulRight x : H^s(ℂ) → H^s(E)`. -/
theorem fourierMultiplier_smulRight (m : ℤ → ℂ) {C : ℝ}
    (hm : ∀ n : ℤ, weight t n * ‖m n‖ ≤ C * weight s n) (x : E) (a : CircleSobolev s ℂ) :
    fourierMultiplier m hm (smulRight x a) = smulRight x (fourierMultiplier m hm a) := by
  ext n; simp [smul_smul]

/-- Order-zero specialization: a uniformly bounded symbol `∀ n, ‖m n‖ ≤ C` induces a bounded
Fourier multiplier `CircleSobolev s E →L[ℂ] CircleSobolev s E`. -/
def boundedFourierMultiplier (m : ℤ → ℂ) {s C : ℝ} (hm : ∀ n : ℤ, ‖m n‖ ≤ C) :
    CircleSobolev s E →L[ℂ] CircleSobolev s E :=
  fourierMultiplier m fun n ↦ by
    rw [mul_comm C]; exact mul_le_mul_of_nonneg_left (hm n) (weight_nonneg s n)

/-- The `n`-th Fourier coefficient of `boundedFourierMultiplier m hm a`. -/
@[simp]
theorem coeff_boundedFourierMultiplier (m : ℤ → ℂ) {C : ℝ} (hm : ∀ n : ℤ, ‖m n‖ ≤ C)
    (a : CircleSobolev s E) (n : ℤ) :
    (boundedFourierMultiplier m hm a).coeff n = m n • a.coeff n := (rfl)

/-- Norm bound `‖boundedFourierMultiplier m hm a‖ ≤ C * ‖a‖`. -/
theorem norm_boundedFourierMultiplier_le (m : ℤ → ℂ) {C : ℝ} (hm : ∀ n : ℤ, ‖m n‖ ≤ C)
    (a : CircleSobolev s E) : ‖boundedFourierMultiplier m hm a‖ ≤ C * ‖a‖ :=
  norm_fourierMultiplier_le m _ a

/-- Operator norm bound `‖boundedFourierMultiplier m hm‖ ≤ C`. -/
theorem opNorm_boundedFourierMultiplier_le (m : ℤ → ℂ) {C : ℝ} (hm : ∀ n : ℤ, ‖m n‖ ≤ C) :
    ‖(boundedFourierMultiplier m hm : CircleSobolev s E →L[ℂ] CircleSobolev s E)‖ ≤ C :=
  opNorm_fourierMultiplier_le m _

variable (s) in
/-- Action of `boundedFourierMultiplier` on a Fourier monomial `single n x`. -/
@[simp]
theorem boundedFourierMultiplier_single (m : ℤ → ℂ) {C : ℝ} (hm : ∀ n : ℤ, ‖m n‖ ≤ C)
    (n : ℤ) (x : E) : boundedFourierMultiplier (s := s) m hm (single n x) = single n (m n • x) :=
  fourierMultiplier_single m _ n x

private theorem multiplier_ne_zero_of_lower {m : ℤ → ℂ} {c : ℝ} (hc : 0 < c)
    (hlo : ∀ n : ℤ, c * weight s n ≤ weight t n * ‖m n‖) (n : ℤ) : m n ≠ 0 := fun hmn ↦
  absurd (mul_pos hc (weight_pos s n)) (not_lt.2 (by simpa [hmn] using hlo n))

/-- Weighted bound for the reciprocal symbol `n ↦ (m n)⁻¹`. -/
theorem weight_mul_norm_inv_le_of_lower {m : ℤ → ℂ} {c : ℝ} (hc : 0 < c)
    (hlo : ∀ n : ℤ, c * weight s n ≤ weight t n * ‖m n‖) (n : ℤ) :
    weight s n * ‖(m n)⁻¹‖ ≤ c⁻¹ * weight t n := by
  have hm_pos : 0 < ‖m n‖ := norm_pos_iff.2 (multiplier_ne_zero_of_lower hc hlo n)
  rw [norm_inv]
  calc weight s n * ‖m n‖⁻¹ = (c * weight s n) * (c * ‖m n‖)⁻¹ := by field_simp
    _ ≤ (weight t n * ‖m n‖) * (c * ‖m n‖)⁻¹ := mul_le_mul_of_nonneg_right (hlo n) (by positivity)
    _ = c⁻¹ * weight t n := by field_simp

/-- Two-sided bounded Fourier multipliers give a continuous linear equivalence `H^s ≃L[ℂ] H^t`. -/
def fourierMultiplierEquiv (m : ℤ → ℂ) {s t c C : ℝ} (hc : 0 < c)
    (hlo : ∀ n : ℤ, c * weight s n ≤ weight t n * ‖m n‖)
    (hhi : ∀ n : ℤ, weight t n * ‖m n‖ ≤ C * weight s n) :
    CircleSobolev s E ≃L[ℂ] CircleSobolev t E :=
  ContinuousLinearEquiv.ofContinuousLinearMap
    (fourierMultiplier m hhi)
    (fourierMultiplier (fun n ↦ (m n)⁻¹) (weight_mul_norm_inv_le_of_lower hc hlo))
    (ContinuousLinearMap.ext fun b ↦ CircleSobolev.ext <| funext fun n ↦ by
      simp [smul_smul, mul_inv_cancel₀ (multiplier_ne_zero_of_lower hc hlo n)])
    (ContinuousLinearMap.ext fun a ↦ CircleSobolev.ext <| funext fun n ↦ by
      simp [smul_smul, inv_mul_cancel₀ (multiplier_ne_zero_of_lower hc hlo n)])

/-- Applying `fourierMultiplierEquiv` agrees with `fourierMultiplier`. -/
@[simp]
theorem fourierMultiplierEquiv_apply (m : ℤ → ℂ) {c C : ℝ} (hc : 0 < c)
    (hlo : ∀ n : ℤ, c * weight s n ≤ weight t n * ‖m n‖)
    (hhi : ∀ n : ℤ, weight t n * ‖m n‖ ≤ C * weight s n) (a : CircleSobolev s E) :
    fourierMultiplierEquiv m hc hlo hhi a = fourierMultiplier m hhi a := (rfl)

/-- Applying `(fourierMultiplierEquiv ...).symm` is the reciprocal Fourier multiplier. -/
@[simp]
theorem fourierMultiplierEquiv_symm_apply (m : ℤ → ℂ) {c C : ℝ} (hc : 0 < c)
    (hlo : ∀ n : ℤ, c * weight s n ≤ weight t n * ‖m n‖)
    (hhi : ∀ n : ℤ, weight t n * ‖m n‖ ≤ C * weight s n) (b : CircleSobolev t E) :
    (fourierMultiplierEquiv m hc hlo hhi).symm b =
      fourierMultiplier (fun n ↦ (m n)⁻¹) (weight_mul_norm_inv_le_of_lower hc hlo) b := (rfl)

/-- The `n`-th Fourier coefficient of `fourierMultiplierEquiv m hc hlo hhi a`. -/
theorem coeff_fourierMultiplierEquiv (m : ℤ → ℂ) {c C : ℝ} (hc : 0 < c)
    (hlo : ∀ n : ℤ, c * weight s n ≤ weight t n * ‖m n‖)
    (hhi : ∀ n : ℤ, weight t n * ‖m n‖ ≤ C * weight s n) (a : CircleSobolev s E) (n : ℤ) :
    (fourierMultiplierEquiv m hc hlo hhi a).coeff n = m n • a.coeff n := (rfl)

/-- The `n`-th Fourier coefficient of `(fourierMultiplierEquiv m hc hlo hhi).symm b`. -/
theorem coeff_fourierMultiplierEquiv_symm (m : ℤ → ℂ) {c C : ℝ} (hc : 0 < c)
    (hlo : ∀ n : ℤ, c * weight s n ≤ weight t n * ‖m n‖)
    (hhi : ∀ n : ℤ, weight t n * ‖m n‖ ≤ C * weight s n) (b : CircleSobolev t E) (n : ℤ) :
    ((fourierMultiplierEquiv m hc hlo hhi).symm b).coeff n = (m n)⁻¹ • b.coeff n := (rfl)

variable (s t E) in
/-- The canonical Sobolev order-shift isometry `weightEquiv s t E` equals `fourierMultiplierEquiv`
for the symbol `n ↦ (weight (s - t) n : ℂ)`. -/
theorem fourierMultiplierEquiv_weight_eq_weightEquiv :
    fourierMultiplierEquiv (s := s) (t := t) (E := E)
        (fun n ↦ (weight (s - t) n : ℂ)) (c := 1) (C := 1) zero_lt_one
        (fun n ↦ by rw [one_mul, Complex.norm_real, norm_weight, ← weight_add, add_sub_cancel])
        (fun n ↦ by rw [one_mul, Complex.norm_real, norm_weight, ← weight_add, add_sub_cancel]) =
      (weightEquiv s t E).toContinuousLinearEquiv := by
  ext a n
  simp only [LinearIsometryEquiv.coe_toContinuousLinearEquiv, fourierMultiplierEquiv_apply,
    coeff_fourierMultiplier, coeff_weightEquiv, Complex.coe_smul]

/-- **Compactness criterion for Sobolev Fourier multipliers.** When `E` is finite-dimensional over
`ℂ` and `weight (t - s) n * ‖m n‖ → 0` along `cofinite`, `fourierMultiplier m hm` is compact. -/
theorem isCompactOperator_fourierMultiplier [FiniteDimensional ℂ E] (m : ℤ → ℂ) {C : ℝ}
    (hm : ∀ n : ℤ, weight t n * ‖m n‖ ≤ C * weight s n)
    (hlim : Tendsto (fun n : ℤ ↦ weight (t - s) n * ‖m n‖) cofinite (𝓝 0)) :
    IsCompactOperator (fourierMultiplier (E := E) m hm) := by
  have := FiniteDimensional.completeSpace ℂ E
  have := FiniteDimensional.proper ℂ E
  set F : ℕ → CircleSobolev s E →L[ℂ] CircleSobolev t E :=
    fun N ↦ ∑ n ∈ Finset.Icc (-(N : ℤ)) N, (single n).comp (m n • coeffCLM n) with hF
  refine isCompactOperator_of_tendsto (l := atTop) (F := F) ?_ (Eventually.of_forall fun N ↦ ?_)
  · rw [Metric.tendsto_atTop]; intro ε hε
    have hev := Metric.tendsto_nhds.1 hlim (ε / 2) (half_pos hε)
    rw [Filter.eventually_cofinite] at hev
    set N₀ : ℕ := hev.toFinset.sup Int.natAbs
    refine ⟨N₀, fun N hN ↦ ?_⟩
    rw [dist_eq_norm]
    refine (ContinuousLinearMap.opNorm_le_bound _ (half_pos hε).le fun a ↦ ?_).trans_lt
      (half_lt_self hε)
    refine norm_le_of_forall_le fun k ↦ ?_
    have hw : 0 ≤ weight s k * ‖a.coeff k‖ := mul_nonneg (weight_nonneg s k) (norm_nonneg _)
    by_cases hk : k ∈ Finset.Icc (-(N : ℤ)) N
    · have hc : ((F N - fourierMultiplier m hm :
          CircleSobolev s E →L[ℂ] CircleSobolev t E) a).coeff k = 0 := by
        simp [hF, Finset.sum_apply, Pi.single_apply, hk]
      rw [hc, norm_zero, mul_zero]; exact mul_nonneg (half_pos hε).le hw
    · have hk_not : k ∉ hev.toFinset := fun hmem ↦ hk <| Finset.mem_Icc.2 <| by
        have : (k.natAbs : ℤ) ≤ N := by
          exact_mod_cast (Finset.le_sup (f := Int.natAbs) hmem).trans hN
        omega
      have hlt : dist (weight (t - s) k * ‖m k‖) 0 < ε / 2 := by simpa using hk_not
      rw [Real.dist_eq, sub_zero,
        abs_of_nonneg (mul_nonneg (weight_nonneg (t - s) k) (norm_nonneg _))] at hlt
      have hc : ((F N - fourierMultiplier m hm :
          CircleSobolev s E →L[ℂ] CircleSobolev t E) a).coeff k = -(m k • a.coeff k) := by
        simp [hF, Finset.sum_apply, Pi.single_apply, hk]
      have hweight : weight t k = weight (t - s) k * weight s k := by
        rw [← weight_add, sub_add_cancel]
      rw [hc, norm_neg, norm_smul, hweight]
      calc (weight (t - s) k * weight s k) * (‖m k‖ * ‖a.coeff k‖)
          = (weight (t - s) k * ‖m k‖) * (weight s k * ‖a.coeff k‖) := by ring
        _ ≤ (ε / 2) * (weight s k * ‖a.coeff k‖) := mul_le_mul_of_nonneg_right hlt.le hw
  · refine Finset.sum_induction _ (fun G : CircleSobolev s E →L[ℂ] CircleSobolev t E ↦
      IsCompactOperator G) (fun G G' hG hG' ↦ by simpa using hG.add hG')
      (by simpa using isCompactOperator_zero) fun n _ ↦ ?_
    rw [ContinuousLinearMap.coe_comp]
    exact (isCompactOperator_of_locallyCompactSpace_dom (m n • coeffCLM n)).clm_comp (single n)

section Inner

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

private theorem re_inner_nonneg_of_coeff {m : ℤ → ℝ} (hm0 : ∀ n : ℤ, 0 ≤ m n)
    {a b : CircleSobolev s F} (hb : ∀ n : ℤ, b.coeff n = (m n : ℂ) • a.coeff n) :
    0 ≤ (inner ℂ a b).re := by
  have hre : HasSum (fun n ↦ weight (2 * s) n * m n * ‖a.coeff n‖ ^ 2) (inner ℂ a b).re := by
    convert Complex.reCLM.hasSum (hasSum_inner a b) using 1
    · ext n
      simp only [Complex.reCLM_apply, hb n, inner_smul_right,
        inner_self_eq_norm_sq_to_K, Complex.coe_algebraMap]
      norm_cast; ring
    · rfl
  rw [← hre.tsum_eq]
  exact tsum_nonneg fun n ↦ mul_nonneg (mul_nonneg (weight_nonneg (2 * s) n) (hm0 n)) (sq_nonneg _)

private theorem im_inner_eq_zero_of_coeff {m : ℤ → ℝ}
    {a b : CircleSobolev s F} (hb : ∀ n : ℤ, b.coeff n = (m n : ℂ) • a.coeff n) :
    (inner ℂ a b).im = 0 := by
  have him : HasSum (fun _ : ℤ ↦ (0 : ℝ)) (inner ℂ a b).im := by
    convert Complex.imCLM.hasSum (hasSum_inner a b) using 1
    · ext n
      simp only [Complex.imCLM_apply, hb n, inner_smul_right,
        inner_self_eq_norm_sq_to_K, Complex.coe_algebraMap]
      norm_cast
    · rfl
  exact him.tsum_eq.symm.trans tsum_zero

/-- Symmetry on `H^s` (in particular `H⁰`) of a real-valued bounded Fourier multiplier. -/
theorem inner_fourierMultiplier_of_real {m : ℤ → ℝ} {C : ℝ}
    (hm : ∀ n : ℤ, weight s n * ‖(m n : ℂ)‖ ≤ C * weight s n) (a b : CircleSobolev s F) :
    inner ℂ (fourierMultiplier (fun n ↦ (m n : ℂ)) hm a) b =
      inner ℂ a (fourierMultiplier (fun n ↦ (m n : ℂ)) hm b) := by
  rw [inner_eq_tsum, inner_eq_tsum]; refine tsum_congr fun n ↦ ?_
  simp only [coeff_fourierMultiplier, inner_smul_left, inner_smul_right, Complex.conj_ofReal]

/-- Symmetry of `boundedFourierMultiplier` for real bounded symbols on `H^s` (`H⁰` at `s = 0`). -/
theorem inner_boundedFourierMultiplier_of_real {m : ℤ → ℝ} {C : ℝ}
    (hm : ∀ n : ℤ, ‖(m n : ℂ)‖ ≤ C) (a b : CircleSobolev s F) :
    inner ℂ (boundedFourierMultiplier (fun n ↦ (m n : ℂ)) hm a) b =
      inner ℂ a (boundedFourierMultiplier (fun n ↦ (m n : ℂ)) hm b) :=
  inner_fourierMultiplier_of_real _ a b

/-- Nonnegativity on `H^s` (in particular `H⁰`) of a real Fourier multiplier with `0 ≤ m n`. -/
theorem re_inner_fourierMultiplier_self_nonneg {m : ℤ → ℝ} {C : ℝ}
    (hm : ∀ n : ℤ, weight s n * ‖(m n : ℂ)‖ ≤ C * weight s n)
    (hm0 : ∀ n : ℤ, 0 ≤ m n) (a : CircleSobolev s F) :
    0 ≤ (inner ℂ a (fourierMultiplier (fun n ↦ (m n : ℂ)) hm a)).re :=
  re_inner_nonneg_of_coeff hm0 fun n ↦ by simp [Complex.coe_smul]

/-- Nonnegativity of `boundedFourierMultiplier` for nonnegative real bounded symbols on `H^s`. -/
theorem re_inner_boundedFourierMultiplier_self_nonneg {m : ℤ → ℝ} {C : ℝ}
    (hm : ∀ n : ℤ, ‖(m n : ℂ)‖ ≤ C) (hm0 : ∀ n : ℤ, 0 ≤ m n) (a : CircleSobolev s F) :
    0 ≤ (inner ℂ a (boundedFourierMultiplier (fun n ↦ (m n : ℂ)) hm a)).re :=
  re_inner_fourierMultiplier_self_nonneg _ hm0 a

/-- Symmetry in `H^s` (and `H⁰` for `s = 0`) of a real Fourier multiplier `H^t → H^s`, `s ≤ t`. -/
theorem inner_inclusion_fourierMultiplier_of_real (hst : s ≤ t) {m : ℤ → ℝ} {C : ℝ}
    (hm : ∀ n : ℤ, weight s n * ‖(m n : ℂ)‖ ≤ C * weight t n) (a b : CircleSobolev t F) :
    inner ℂ (fourierMultiplier (fun n ↦ (m n : ℂ)) hm a) (inclusion hst b) =
      inner ℂ (inclusion hst a) (fourierMultiplier (fun n ↦ (m n : ℂ)) hm b) := by
  rw [inner_eq_tsum, inner_eq_tsum]; refine tsum_congr fun n ↦ ?_
  simp only [coeff_fourierMultiplier, coeff_inclusion, inner_smul_left, inner_smul_right,
    Complex.conj_ofReal]

/-- Nonnegativity in `H^s` (and `H⁰` for `s = 0`) of a nonnegative real multiplier `H^t → H^s`. -/
theorem re_inner_inclusion_fourierMultiplier_self_nonneg (hst : s ≤ t) {m : ℤ → ℝ} {C : ℝ}
    (hm : ∀ n : ℤ, weight s n * ‖(m n : ℂ)‖ ≤ C * weight t n)
    (hm0 : ∀ n : ℤ, 0 ≤ m n) (a : CircleSobolev t F) :
    0 ≤ (inner ℂ (inclusion hst a) (fourierMultiplier (fun n ↦ (m n : ℂ)) hm a)).re :=
  re_inner_nonneg_of_coeff hm0 fun n ↦ by simp [Complex.coe_smul]

end Inner

end FourierMultiplier

/-! ### 2. Absolute Derivative `|D|`, Hardy Projections, and Frequency Cutoffs -/

section AbsDerivAndProjections

variable {s t : ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Weight bound for the absolute derivative symbol `2π |n| / T`. -/
theorem weight_mul_norm_absDeriv_le (T : ℝ) [hT : Fact (0 < T)] {s t : ℝ}
    (h : s + 1 ≤ t) (n : ℤ) :
    weight s n * ‖((2 * Real.pi * |(n : ℝ)| / T : ℝ) : ℂ)‖ ≤ (2 * Real.pi / T) * weight t n := by
  rw [Complex.norm_real, Real.norm_of_nonneg (div_nonneg (mul_nonneg (by positivity)
    (abs_nonneg _)) hT.out.le)]
  have hw : weight s n * |(n : ℝ)| ≤ weight t n := calc
    weight s n * |(n : ℝ)| ≤ weight s n * (1 + |(n : ℝ)|) :=
        mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (weight_nonneg s n)
    _ = weight (s + 1) n := by rw [weight_add, weight_def 1, Real.rpow_one]
    _ ≤ weight t n := weight_le_weight h n
  calc weight s n * (2 * Real.pi * |(n : ℝ)| / T)
      = (2 * Real.pi / T) * (weight s n * |(n : ℝ)|) := by ring
    _ ≤ (2 * Real.pi / T) * weight t n :=
        mul_le_mul_of_nonneg_left hw (div_nonneg (by positivity) hT.out.le)

/-- Absolute derivative `|D| : H^t → H^s` (`s + 1 ≤ t`) on `AddCircle T`, with symbol
`2π |n| / T`. -/
def absDeriv (T : ℝ) [Fact (0 < T)] {s t : ℝ} (h : s + 1 ≤ t) :
    CircleSobolev t E →L[ℂ] CircleSobolev s E :=
  fourierMultiplier (fun n : ℤ ↦ ((2 * Real.pi * |(n : ℝ)| / T : ℝ) : ℂ))
    (weight_mul_norm_absDeriv_le T h)

/-- The `n`-th Fourier coefficient of `absDeriv T h a`. -/
@[simp]
theorem coeff_absDeriv (T : ℝ) [Fact (0 < T)] (h : s + 1 ≤ t) (a : CircleSobolev t E) (n : ℤ) :
    (absDeriv T h a).coeff n = ((2 * Real.pi * |(n : ℝ)| / T : ℝ) : ℂ) • a.coeff n := (rfl)

/-- Scoped positivity witness for the standard `2π` circle period `AddCircle (2 * Real.pi)`. -/
scoped instance instFactTwoPiCircle : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

/-- On `AddCircle (2 * Real.pi)`, `absDeriv` multiplies the `n`-th coefficient by `|n|`. -/
theorem coeff_absDeriv_two_pi (h : s + 1 ≤ t) (a : CircleSobolev t E) (n : ℤ) :
    (absDeriv (2 * Real.pi) h a).coeff n = ((|(n : ℝ)| : ℝ) : ℂ) • a.coeff n := by
  rw [coeff_absDeriv, show (2 * Real.pi * |(n : ℝ)| / (2 * Real.pi) : ℝ) = |(n : ℝ)| by
    field_simp [Real.pi_ne_zero]]

/-- Norm bound `‖absDeriv T h a‖ ≤ (2π / T) * ‖a‖`. -/
theorem norm_absDeriv_le (T : ℝ) [Fact (0 < T)] (h : s + 1 ≤ t) (a : CircleSobolev t E) :
    ‖absDeriv T h a‖ ≤ 2 * Real.pi / T * ‖a‖ := norm_fourierMultiplier_le _ _ a

/-- Operator norm bound `‖absDeriv T h‖ ≤ 2π / T`. -/
theorem opNorm_absDeriv_le (T : ℝ) [Fact (0 < T)] (h : s + 1 ≤ t) :
    ‖(absDeriv T h : CircleSobolev t E →L[ℂ] CircleSobolev s E)‖ ≤ 2 * Real.pi / T :=
  opNorm_fourierMultiplier_le _ _

section AbsDerivInner

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-- Symmetry of `absDeriv` in `H^s` (and `H⁰` for `s = 0`). -/
theorem inner_absDeriv_inclusion (T : ℝ) [Fact (0 < T)] (h : s + 1 ≤ t) (a b : CircleSobolev t F) :
    inner ℂ (absDeriv T h a) (inclusion (show s ≤ t by linarith) b) =
      inner ℂ (inclusion (show s ≤ t by linarith) a) (absDeriv T h b) :=
  inner_inclusion_fourierMultiplier_of_real (show s ≤ t by linarith)
    (weight_mul_norm_absDeriv_le T h) a b

/-- Nonnegativity of `absDeriv` in `H^s` (and `H⁰` for `s = 0`). -/
theorem re_inner_inclusion_absDeriv_nonneg (T : ℝ) [hT : Fact (0 < T)] (h : s + 1 ≤ t)
    (a : CircleSobolev t F) :
    0 ≤ (inner ℂ (inclusion (show s ≤ t by linarith) a) (absDeriv T h a)).re :=
  re_inner_inclusion_fourierMultiplier_self_nonneg (show s ≤ t by linarith)
    (weight_mul_norm_absDeriv_le T h)
    (fun n ↦ div_nonneg (mul_nonneg (by positivity) (abs_nonneg _)) hT.out.le) a

/-- Realness of `⟪a, |D| a⟫` in `H^s` (and `H⁰` for `s = 0`). -/
theorem im_inner_inclusion_absDeriv_eq_zero (T : ℝ) [Fact (0 < T)] (h : s + 1 ≤ t)
    (a : CircleSobolev t F) :
    (inner ℂ (inclusion (show s ≤ t by linarith) a) (absDeriv T h a)).im = 0 :=
  im_inner_eq_zero_of_coeff (m := fun n ↦ 2 * Real.pi * |(n : ℝ)| / T) fun n ↦ by simp

end AbsDerivInner

/-- Orthogonal frequency projection onto `S : Set ℤ` on `CircleSobolev s E`. -/
def freqProj (S : Set ℤ) : CircleSobolev s E →L[ℂ] CircleSobolev s E :=
  boundedFourierMultiplier (S.indicator fun _ ↦ (1 : ℂ)) (C := 1) fun n ↦ by
    by_cases hn : n ∈ S <;> simp [hn]

/-- The `n`-th Fourier coefficient of `freqProj S a` is `S.indicator a.coeff n`. -/
@[simp]
theorem coeff_freqProj (S : Set ℤ) (a : CircleSobolev s E) (n : ℤ) :
    (freqProj S a).coeff n = S.indicator a.coeff n := by
  rw [freqProj, coeff_boundedFourierMultiplier]
  by_cases hn : n ∈ S <;> simp [hn]

/-- Coefficient value of `freqProj S a` on `n ∈ S`. -/
theorem coeff_freqProj_of_mem {S : Set ℤ} (a : CircleSobolev s E) {n : ℤ} (hn : n ∈ S) :
    (freqProj S a).coeff n = a.coeff n := by simp [hn]

/-- Coefficient value of `freqProj S a` on `n ∉ S`. -/
theorem coeff_freqProj_of_notMem {S : Set ℤ} (a : CircleSobolev s E) {n : ℤ} (hn : n ∉ S) :
    (freqProj S a).coeff n = 0 := by simp [hn]

/-- Composition of two frequency projections intersects their frequency sets. -/
theorem freqProj_comp_freqProj (S S' : Set ℤ) :
    (freqProj (s := s) (E := E) S).comp (freqProj S') = freqProj (S ∩ S') := by
  ext a n; by_cases h1 : n ∈ S <;> by_cases h2 : n ∈ S' <;> simp [h1, h2]

/-- Sequential application of two frequency projections intersects their frequency sets. -/
@[simp]
theorem freqProj_freqProj (S S' : Set ℤ) (a : CircleSobolev s E) :
    freqProj S (freqProj S' a) = freqProj (S ∩ S') a :=
  DFunLike.congr_fun (freqProj_comp_freqProj S S') a

/-- Idempotence of `freqProj S`. -/
theorem freqProj_idempotent (S : Set ℤ) :
    (freqProj (s := s) (E := E) S).comp (freqProj S) = freqProj S := by
  rw [freqProj_comp_freqProj, Set.inter_self]

/-- Pointwise norm contraction `‖freqProj S a‖ ≤ ‖a‖`. -/
theorem norm_freqProj_le (S : Set ℤ) (a : CircleSobolev s E) : ‖freqProj S a‖ ≤ ‖a‖ := by
  simpa using norm_le_of_forall_le (C := 1) (a := a) (b := freqProj S a) fun n ↦ by
    by_cases hn : n ∈ S <;> simp [hn, mul_nonneg (weight_nonneg s n) (norm_nonneg _)]

/-- Operator norm bound `‖freqProj S‖ ≤ 1`. -/
theorem opNorm_freqProj_le (S : Set ℤ) :
    ‖(freqProj S : CircleSobolev s E →L[ℂ] CircleSobolev s E)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun a ↦ by simpa using norm_freqProj_le S a

/-- Frequency projection onto `Set.univ` is the identity. -/
@[simp]
theorem freqProj_univ :
    (freqProj Set.univ : CircleSobolev s E →L[ℂ] CircleSobolev s E) =
      ContinuousLinearMap.id ℂ _ := by ext a n; simp

/-- Frequency projection onto `∅` is zero. -/
@[simp]
theorem freqProj_empty :
    (freqProj ∅ : CircleSobolev s E →L[ℂ] CircleSobolev s E) = 0 := by ext a n; simp

/-- Complementary frequency projections sum to the identity. -/
theorem freqProj_add_compl (S : Set ℤ) : (freqProj (s := s) (E := E) S) + freqProj Sᶜ = 1 := by
  ext a n; by_cases hn : n ∈ S <;> simp [add_apply, one_apply_eq_self, hn]

/-- Action of `freqProj S` on a single Fourier monomial `single n x`. -/
theorem freqProj_single (S : Set ℤ) (n : ℤ) (x : E) [Decidable (n ∈ S)] :
    freqProj (s := s) S (single n x) = if n ∈ S then single n x else 0 := by
  ext k; by_cases hn : n ∈ S <;> by_cases hkn : k = n <;> simp [hn, hkn]

/-- Characterization of `freqProj S a = a` in terms of Fourier support. -/
theorem freqProj_eq_self_iff (S : Set ℤ) (a : CircleSobolev s E) :
    freqProj S a = a ↔ ∀ n ∉ S, a.coeff n = 0 := by
  rw [CircleSobolev.ext_iff, funext_iff]
  refine forall_congr' fun n ↦ ?_; by_cases hn : n ∈ S <;> simp [hn, eq_comm]

/-- Characterization of `freqProj S a = 0` in terms of vanishing on `S`. -/
theorem freqProj_eq_zero_iff (S : Set ℤ) (a : CircleSobolev s E) :
    freqProj S a = 0 ↔ ∀ n ∈ S, a.coeff n = 0 := by
  rw [CircleSobolev.ext_iff, funext_iff]
  refine forall_congr' fun n ↦ ?_; by_cases hn : n ∈ S <;> simp [hn]

/-- Pythagorean norm splitting `‖a‖² = ‖freqProj S a‖² + ‖freqProj Sᶜ a‖²`. -/
theorem norm_sq_eq_freqProj_add_compl (S : Set ℤ) (a : CircleSobolev s E) :
    ‖a‖ ^ 2 = ‖freqProj S a‖ ^ 2 + ‖freqProj Sᶜ a‖ ^ 2 := by
  have hsum := (hasSum_sq_weight_mul_norm_coeff (freqProj S a)).add
    (hasSum_sq_weight_mul_norm_coeff (freqProj Sᶜ a))
  refine (hasSum_sq_weight_mul_norm_coeff a).unique ?_
  convert hsum using 1; ext n; by_cases hn : n ∈ S <;> simp [hn]

/-- Every `freqProj S` commutes with every Sobolev Fourier multiplier `fourierMultiplier m hm`. -/
theorem freqProj_comm_fourierMultiplier (S : Set ℤ) (m : ℤ → ℂ) {C : ℝ}
    (hm : ∀ n : ℤ, weight t n * ‖m n‖ ≤ C * weight s n) :
    (freqProj (E := E) S).comp (fourierMultiplier m hm) =
      (fourierMultiplier m hm).comp (freqProj S) := by
  ext a n; by_cases hn : n ∈ S <;> simp [hn]

/-- Orthogonality of `freqProj S` and `freqProj Sᶜ` in `H^s` (in particular `H⁰`). -/
theorem inner_freqProj_compl {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (S : Set ℤ) (a b : CircleSobolev s F) : inner ℂ (freqProj S a) (freqProj Sᶜ b) = 0 := by
  rw [inner_eq_tsum]; refine (tsum_congr fun n ↦ ?_).trans tsum_zero
  by_cases hn : n ∈ S <;> simp [hn]

/-- Positive Hardy projection `P_+ = freqProj {n : ℤ | 0 ≤ n}`. -/
def hardyPosProj : CircleSobolev s E →L[ℂ] CircleSobolev s E := freqProj {n : ℤ | 0 ≤ n}

/-- Negative Hardy projection `P_- = freqProj {n : ℤ | n < 0}`. -/
def hardyNegProj : CircleSobolev s E →L[ℂ] CircleSobolev s E := freqProj {n : ℤ | n < 0}

/-- Symmetric frequency cutoff projection `P_{\le R} = freqProj {n : ℤ | |n| ≤ R}`. -/
def freqCutoffProj (R : ℝ) : CircleSobolev s E →L[ℂ] CircleSobolev s E :=
  freqProj {n : ℤ | |(n : ℝ)| ≤ R}

/-- Definitional unfolding of `hardyPosProj`. -/
theorem hardyPosProj_def :
    (hardyPosProj : CircleSobolev s E →L[ℂ] CircleSobolev s E) = freqProj {n : ℤ | 0 ≤ n} := (rfl)

/-- Definitional unfolding of `hardyNegProj`. -/
theorem hardyNegProj_def :
    (hardyNegProj : CircleSobolev s E →L[ℂ] CircleSobolev s E) = freqProj {n : ℤ | n < 0} := (rfl)

/-- Definitional unfolding of `freqCutoffProj`. -/
theorem freqCutoffProj_def (R : ℝ) :
    (freqCutoffProj R : CircleSobolev s E →L[ℂ] CircleSobolev s E) =
      freqProj {n : ℤ | |(n : ℝ)| ≤ R} := (rfl)

private theorem hardyNeg_set_eq_compl :
    ({n : ℤ | n < 0} : Set ℤ) = ({n : ℤ | 0 ≤ n} : Set ℤ)ᶜ := by ext n; simp [not_le]

/-- The `n`-th Fourier coefficient of `hardyPosProj a`. -/
@[simp]
theorem coeff_hardyPosProj (a : CircleSobolev s E) (n : ℤ) :
    (hardyPosProj a).coeff n = ({k : ℤ | 0 ≤ k}).indicator a.coeff n := coeff_freqProj _ a n

/-- The `n`-th Fourier coefficient of `hardyNegProj a`. -/
@[simp]
theorem coeff_hardyNegProj (a : CircleSobolev s E) (n : ℤ) :
    (hardyNegProj a).coeff n = ({k : ℤ | k < 0}).indicator a.coeff n := coeff_freqProj _ a n

/-- The `n`-th Fourier coefficient of `freqCutoffProj R a`. -/
@[simp]
theorem coeff_freqCutoffProj (R : ℝ) (a : CircleSobolev s E) (n : ℤ) :
    (freqCutoffProj R a).coeff n = ({k : ℤ | |(k : ℝ)| ≤ R}).indicator a.coeff n :=
  coeff_freqProj _ a n

/-- Norm contraction `‖hardyPosProj a‖ ≤ ‖a‖`. -/
theorem norm_hardyPosProj_le (a : CircleSobolev s E) : ‖hardyPosProj a‖ ≤ ‖a‖ :=
  norm_freqProj_le _ a

/-- Norm contraction `‖hardyNegProj a‖ ≤ ‖a‖`. -/
theorem norm_hardyNegProj_le (a : CircleSobolev s E) : ‖hardyNegProj a‖ ≤ ‖a‖ :=
  norm_freqProj_le _ a

/-- Characterization of `freqCutoffProj R a = 0` via `∀ n, |(n : ℝ)| ≤ R → a.coeff n = 0`. -/
theorem freqCutoffProj_eq_zero_iff (R : ℝ) (a : CircleSobolev s E) :
    freqCutoffProj R a = 0 ↔ ∀ n : ℤ, |(n : ℝ)| ≤ R → a.coeff n = 0 := freqProj_eq_zero_iff _ a

/-- Hardy decomposition of the identity: `hardyPosProj + hardyNegProj = 1`. -/
theorem hardyPosProj_add_hardyNegProj : (hardyPosProj (s := s) (E := E)) + hardyNegProj = 1 := by
  rw [hardyPosProj_def, hardyNegProj_def, hardyNeg_set_eq_compl]; exact freqProj_add_compl _

/-- Orthogonality of `hardyPosProj` and `hardyNegProj` in `H^s` (in particular `H⁰`). -/
theorem inner_hardyPosProj_hardyNegProj {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] (a b : CircleSobolev s F) :
    inner ℂ (hardyPosProj a) (hardyNegProj b) = 0 := by
  rw [hardyPosProj_def, hardyNegProj_def, hardyNeg_set_eq_compl]; exact inner_freqProj_compl _ a b

/-- Pythagorean identity `‖a‖² = ‖hardyPosProj a‖² + ‖hardyNegProj a‖²`. -/
theorem norm_sq_eq_hardyPosProj_add_hardyNegProj (a : CircleSobolev s E) :
    ‖a‖ ^ 2 = ‖hardyPosProj a‖ ^ 2 + ‖hardyNegProj a‖ ^ 2 := by
  rw [hardyPosProj_def, hardyNegProj_def, hardyNeg_set_eq_compl]
  exact norm_sq_eq_freqProj_add_compl _ a

/-- Polar relation on nonnegative frequencies: `|D| ∘ P_+ = (-i) • (D ∘ P_+)`. -/
theorem absDeriv_comp_hardyPosProj (T : ℝ) [Fact (0 < T)] (h : s + 1 ≤ t) :
    (absDeriv (E := E) T h).comp hardyPosProj =
      (-Complex.I) • (derivative T h).comp hardyPosProj := by
  ext a n
  simp only [ContinuousLinearMap.comp_apply, smul_apply, coeff_absDeriv,
    coeff_smul, coeff_derivative, coeff_hardyPosProj, Pi.smul_apply]
  by_cases hn : 0 ≤ n
  · have hn' : |(n : ℝ)| = (n : ℝ) := abs_of_nonneg (Int.cast_nonneg hn)
    simp only [Set.mem_ofPred_eq, hn, Set.indicator_of_mem, smul_smul, hn']
    congr 1; push_cast
    calc ((2 * Real.pi * (n : ℂ) / T : ℂ))
        = (-Complex.I * Complex.I) * (2 * Real.pi * (n : ℂ) / T) := by simp
      _ = -Complex.I * (2 * Real.pi * Complex.I * n / T) := by ring
  · simp [hn]

/-- Polar relation on negative frequencies: `|D| ∘ P_- = i • (D ∘ P_-)`. -/
theorem absDeriv_comp_hardyNegProj (T : ℝ) [Fact (0 < T)] (h : s + 1 ≤ t) :
    (absDeriv (E := E) T h).comp hardyNegProj = Complex.I • (derivative T h).comp hardyNegProj := by
  ext a n
  simp only [ContinuousLinearMap.comp_apply, smul_apply, coeff_absDeriv,
    coeff_smul, coeff_derivative, coeff_hardyNegProj, Pi.smul_apply]
  by_cases hn : n < 0
  · have hn' : |(n : ℝ)| = -(n : ℝ) := abs_of_neg (Int.cast_lt_zero.2 hn)
    simp only [Set.mem_ofPred_eq, hn, Set.indicator_of_mem, smul_smul, hn']
    congr 1; push_cast
    calc ((2 * Real.pi * (-(n : ℂ)) / T : ℂ))
        = (Complex.I * Complex.I) * (2 * Real.pi * (n : ℂ) / T) := by simp; ring
      _ = Complex.I * (2 * Real.pi * Complex.I * n / T) := by ring
  · simp [hn]

/-- Equality of Sobolev norms: `‖derivative T h a‖ = ‖absDeriv T h a‖`. -/
theorem norm_derivative_eq_norm_absDeriv (T : ℝ) [hT : Fact (0 < T)] (h : s + 1 ≤ t)
    (a : CircleSobolev t E) : ‖derivative T h a‖ = ‖absDeriv T h a‖ := by
  have hnorm (n : ℤ) : ‖(derivative T h a).coeff n‖ = ‖(absDeriv T h a).coeff n‖ := by
    rw [coeff_derivative, coeff_absDeriv, norm_smul, norm_smul,
      norm_two_pi_I_mul_intCast_div hT.out, Complex.norm_real,
      Real.norm_of_nonneg (div_nonneg (mul_nonneg (by positivity) (abs_nonneg _)) hT.out.le)]
    ring_nf
  exact le_antisymm
    ((norm_le_of_forall_le (C := 1) fun n ↦ by rw [one_mul, hnorm n]).trans_eq (one_mul _))
    ((norm_le_of_forall_le (C := 1) fun n ↦ by rw [one_mul, (hnorm n).symm]).trans_eq (one_mul _))

end AbsDerivAndProjections

/-! ### 3. Smooth Real Multiplication on `H⁰` -/

section SmoothRealMultiplication

variable {T : ℝ} [hT : Fact (0 < T)]

private def toCircleContinuousMap {f : AddCircle T → ℂ} (hf : ContDiff ℝ ∞ fun x : ℝ ↦ f x) :
    C(AddCircle T, ℂ) :=
  ⟨f, (QuotientAddGroup.isQuotientMap_mk _).continuous_iff.2 hf.continuous⟩

omit hT in
private theorem contDiff_ofReal_comp {χ : AddCircle T → ℝ}
    (hχ : ContDiff ℝ ∞ fun x : ℝ ↦ χ x) : ContDiff ℝ ∞ fun x : ℝ ↦ (χ x : ℂ) :=
  Complex.ofRealCLM.contDiff.comp hχ

private theorem toLpₗᵢ_mulFourierSeries_ae {f : AddCircle T → ℂ}
    (hf : ContDiff ℝ ∞ fun x : ℝ ↦ f x) (u : CircleSobolev 0 ℂ) :
    toLpₗᵢ T (mulFourierSeries (AddCircle.fourierCoeff f) u) =ᵐ[AddCircle.haarAddCircle]
      fun x ↦ f x * toLpₗᵢ T u x := by
  have hm := mulFourierSeries_fourierCoeff_eq_multiplicationOperator
    (f := toCircleContinuousMap hf) hf
  change (mulFourierSeries (AddCircle.fourierCoeff ⇑(toCircleContinuousMap hf)) :
    CircleSobolev 0 ℂ →L[ℂ] CircleSobolev 0 ℂ) = _ at hm
  rw [show f = ⇑(toCircleContinuousMap hf) from rfl, hm]
  filter_upwards [toLpₗᵢ_multiplicationOperator_ae
      (ContinuousMap.toLp ⊤ AddCircle.haarAddCircle ℂ (toCircleContinuousMap hf)) u,
    ContinuousMap.coeFn_toLp (p := ⊤) (𝕜 := ℂ) AddCircle.haarAddCircle
      (toCircleContinuousMap hf)] with x hx₁ hx₂
  rw [hx₁, hx₂]

private theorem inner_mulFourierSeries_of_real_self_eq {χ : AddCircle T → ℝ}
    (hχ : ContDiff ℝ ∞ fun x : ℝ ↦ χ x) (u : CircleSobolev 0 ℂ) :
    inner ℂ u (mulFourierSeries (AddCircle.fourierCoeff fun x ↦ (χ x : ℂ)) u) =
      ((∫ x, χ x * ‖toLpₗᵢ T u x‖ ^ 2 ∂AddCircle.haarAddCircle : ℝ) : ℂ) := by
  have hinner : inner ℂ u (mulFourierSeries (AddCircle.fourierCoeff fun x ↦ (χ x : ℂ)) u) =
      ∫ x, algebraMap ℝ ℂ (χ x * ‖toLpₗᵢ T u x‖ ^ 2) ∂AddCircle.haarAddCircle := by
    rw [← (toLpₗᵢ T).inner_map_map, L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [toLpₗᵢ_mulFourierSeries_ae (f := fun x ↦ (χ x : ℂ))
      (contDiff_ofReal_comp hχ) u] with x hx
    rw [hx, ← smul_eq_mul, inner_smul_right, inner_self_eq_norm_sq_to_K, Complex.coe_algebraMap]
    push_cast; rfl
  rw [hinner, integral_ofReal]
  rfl

/-- Symmetry in `H⁰ = CircleSobolev 0 ℂ` of multiplication by a smooth real function. -/
theorem inner_mulFourierSeries_of_real {χ : AddCircle T → ℝ}
    (hχ : ContDiff ℝ ∞ fun x : ℝ ↦ χ x) (u v : CircleSobolev 0 ℂ) :
    inner ℂ (mulFourierSeries (AddCircle.fourierCoeff fun x ↦ (χ x : ℂ)) u) v =
      inner ℂ u (mulFourierSeries (AddCircle.fourierCoeff fun x ↦ (χ x : ℂ)) v) := by
  have hχc := contDiff_ofReal_comp hχ
  rw [← (toLpₗᵢ T).inner_map_map, ← (toLpₗᵢ T).inner_map_map u, L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [toLpₗᵢ_mulFourierSeries_ae (f := fun x ↦ (χ x : ℂ)) hχc u,
    toLpₗᵢ_mulFourierSeries_ae (f := fun x ↦ (χ x : ℂ)) hχc v] with x hxu hxv
  rw [hxu, hxv, ← smul_eq_mul, ← smul_eq_mul, inner_smul_left, inner_smul_right,
    Complex.conj_ofReal]

/-- Vanishing imaginary part of `⟪u, M_χ u⟫_{H⁰}` for smooth real `χ`. -/
theorem im_inner_mulFourierSeries_eq_zero {χ : AddCircle T → ℝ}
    (hχ : ContDiff ℝ ∞ fun x : ℝ ↦ χ x) (u : CircleSobolev 0 ℂ) :
    (inner ℂ u (mulFourierSeries (AddCircle.fourierCoeff fun x ↦ (χ x : ℂ)) u)).im = 0 := by
  rw [inner_mulFourierSeries_of_real_self_eq hχ u, Complex.ofReal_im]

/-- Nonnegativity of `(inner ℂ u (M_χ u)).re` when `χ ≥ 0` is smooth and real-valued. -/
theorem re_inner_mulFourierSeries_nonneg {χ : AddCircle T → ℝ}
    (hχ : ContDiff ℝ ∞ fun x : ℝ ↦ χ x) (hχ0 : ∀ x, 0 ≤ χ x) (u : CircleSobolev 0 ℂ) :
    0 ≤ (inner ℂ u (mulFourierSeries (AddCircle.fourierCoeff fun x ↦ (χ x : ℂ)) u)).re := by
  rw [inner_mulFourierSeries_of_real_self_eq hχ u, Complex.ofReal_re]
  exact integral_nonneg fun x ↦ mul_nonneg (hχ0 x) (sq_nonneg _)

/-- Quadratic energy bound `‖M_χ u‖² ≤ M * (inner ℂ u (M_χ u)).re` for smooth `0 ≤ χ ≤ M`. -/
theorem norm_mulFourierSeries_sq_le_mul_re_inner {χ : AddCircle T → ℝ}
    (hχ : ContDiff ℝ ∞ fun x : ℝ ↦ χ x) (hχ0 : ∀ x, 0 ≤ χ x) {M : ℝ} (hχM : ∀ x, χ x ≤ M)
    (u : CircleSobolev 0 ℂ) :
    ‖mulFourierSeries (AddCircle.fourierCoeff fun x ↦ (χ x : ℂ)) u‖ ^ 2 ≤
      M * (inner ℂ u (mulFourierSeries (AddCircle.fourierCoeff fun x ↦ (χ x : ℂ)) u)).re := by
  have hχc := contDiff_ofReal_comp hχ
  set Mu := mulFourierSeries (AddCircle.fourierCoeff fun x ↦ (χ x : ℂ)) u
  have hL : ‖Mu‖ ^ 2 = ∫ x, ‖toLpₗᵢ T Mu x‖ ^ 2 ∂AddCircle.haarAddCircle := by
    have hsq : ‖toLpₗᵢ T Mu‖ ^ 2 = (inner ℂ (toLpₗᵢ T Mu) (toLpₗᵢ T Mu)).re := by
      rw [inner_self_eq_norm_sq_to_K]
      norm_cast
    rw [← (toLpₗᵢ T).norm_map, hsq, L2.inner_def]
    have hof : ∫ x, inner ℂ (toLpₗᵢ T Mu x) (toLpₗᵢ T Mu x) ∂AddCircle.haarAddCircle =
        ∫ x, algebraMap ℝ ℂ (‖toLpₗᵢ T Mu x‖ ^ 2) ∂AddCircle.haarAddCircle :=
      integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
        dsimp only
        rw [inner_self_eq_norm_sq_to_K, Complex.coe_algebraMap]
        norm_cast)
    rw [hof, integral_ofReal]
    rfl
  have hR : (inner ℂ u Mu).re = ∫ x, χ x * ‖toLpₗᵢ T u x‖ ^ 2 ∂AddCircle.haarAddCircle := by
    rw [inner_mulFourierSeries_of_real_self_eq hχ u, Complex.ofReal_re]
  have hintL : Integrable (fun x ↦ ‖toLpₗᵢ T Mu x‖ ^ 2) AddCircle.haarAddCircle := by
    refine (L2.integrable_inner (𝕜 := ℂ) (toLpₗᵢ T Mu) (toLpₗᵢ T Mu)).re.congr
      (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [inner_self_eq_norm_sq_to_K, RCLike.re_to_complex]
    norm_cast
  have hintR : Integrable (fun x ↦ M * (χ x * ‖toLpₗᵢ T u x‖ ^ 2)) AddCircle.haarAddCircle := by
    refine ((L2.integrable_inner (𝕜 := ℂ) (toLpₗᵢ T u) (toLpₗᵢ T Mu)).re.const_mul M).congr ?_
    filter_upwards [toLpₗᵢ_mulFourierSeries_ae (f := fun x ↦ (χ x : ℂ)) hχc u] with x hx
    rw [hx, show (χ x : ℂ) * toLpₗᵢ T u x = (χ x : ℂ) • toLpₗᵢ T u x from rfl, inner_smul_right,
      inner_self_eq_norm_sq_to_K, RCLike.re_to_complex]
    simp [← Complex.ofReal_pow]
  rw [hL, hR, ← integral_const_mul]
  refine integral_mono_ae hintL hintR ?_
  filter_upwards [toLpₗᵢ_mulFourierSeries_ae (f := fun x ↦ (χ x : ℂ)) hχc u] with x hx
  rw [hx, norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (hχ0 x)]
  have h1 : χ x ^ 2 ≤ M * χ x := by nlinarith [hχ0 x, hχM x]
  calc χ x ^ 2 * ‖toLpₗᵢ T u x‖ ^ 2 ≤ (M * χ x) * ‖toLpₗᵢ T u x‖ ^ 2 :=
        mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
    _ = M * (χ x * ‖toLpₗᵢ T u x‖ ^ 2) := by ring

/-- Pointwise `L^∞` norm bound on `H⁰`: if `‖f x‖ ≤ M`, then `‖M_f u‖ ≤ M * ‖u‖`. -/
theorem norm_mulFourierSeries_le_of_norm_le {f : AddCircle T → ℂ}
    (hf : ContDiff ℝ ∞ fun x : ℝ ↦ f x) {M : ℝ} (hfM : ∀ x, ‖f x‖ ≤ M)
    (u : CircleSobolev 0 ℂ) : ‖mulFourierSeries (AddCircle.fourierCoeff f) u‖ ≤ M * ‖u‖ := by
  rw [← (toLpₗᵢ T).norm_map, ← (toLpₗᵢ T).norm_map u]
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [toLpₗᵢ_mulFourierSeries_ae hf u] with x hx
  rw [hx, norm_mul]
  exact mul_le_mul_of_nonneg_right (hfM x) (norm_nonneg (toLpₗᵢ T u x))

end SmoothRealMultiplication

/-! ### 4. High-Frequency Hardy–Multiplier Commutator and Cross-Term Decay on `H⁰` -/

section HardyCommutator

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- High-frequency tail truncation `tailSeq R g m` equal to `g m` for `R < |m|` and `0`. -/
def tailSeq (R : ℝ) (g : ℤ → ℂ) (m : ℤ) : ℂ := by
  classical exact if R < |(m : ℝ)| then g m else 0

/-- Definitional unfolding of `tailSeq`. -/
theorem tailSeq_def (R : ℝ) (g : ℤ → ℂ) (m : ℤ) :
    tailSeq R g m = by classical exact if R < |(m : ℝ)| then g m else 0 := (rfl)

/-- Norm of `tailSeq R g m`. -/
@[simp]
theorem norm_tailSeq (R : ℝ) (g : ℤ → ℂ) (m : ℤ) :
    ‖tailSeq R g m‖ = by classical exact if R < |(m : ℝ)| then ‖g m‖ else 0 := by
  classical by_cases hm : R < |(m : ℝ)| <;> simp [tailSeq_def, hm]

private theorem summable_norm_tailSeq {R : ℝ} {g : ℤ → ℂ} (hg : Summable fun m ↦ ‖g m‖) :
    Summable fun m ↦ ‖tailSeq R g m‖ :=
  hg.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun m ↦ by
    classical rw [norm_tailSeq]; split_ifs <;> [exact le_rfl; exact norm_nonneg _]

private theorem norm_freqProj_mulFourierSeries_tail_le {R : ℝ} {g : ℤ → ℂ}
    (hg : Summable fun m ↦ ‖g m‖) (S : Set ℤ) (b : CircleSobolev 0 E) :
    ‖freqProj S (mulFourierSeries (tailSeq R g) b)‖ ≤ (∑' m, ‖tailSeq R g m‖) * ‖b‖ := by
  have hgt : Summable fun m ↦ weight |(0 : ℝ)| m * ‖tailSeq R g m‖ := by
    simpa using summable_norm_tailSeq (R := R) hg
  calc ‖freqProj S (mulFourierSeries (tailSeq R g) b)‖
      ≤ ‖mulFourierSeries (tailSeq R g) b‖ := norm_freqProj_le S _
    _ ≤ ‖(mulFourierSeries (tailSeq R g) : CircleSobolev 0 E →L[ℂ] CircleSobolev 0 E)‖ * ‖b‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ ≤ (∑' m, weight |(0 : ℝ)| m * ‖tailSeq R g m‖) * ‖b‖ :=
        mul_le_mul_of_nonneg_right (opNorm_mulFourierSeries_le hgt) (norm_nonneg _)
    _ = (∑' m, ‖tailSeq R g m‖) * ‖b‖ := by simp

section Complete

variable [CompleteSpace E]

omit [CompleteSpace E] in
/-- Commutator splitting `P_+ M_g a - M_g P_+ a = P_+ M_g P_- a - P_- M_g P_+ a`. -/
theorem comm_hardyPosProj_mulFourierSeries_eq (g : ℤ → ℂ) (a : CircleSobolev 0 E) :
    hardyPosProj (mulFourierSeries g a) - mulFourierSeries g (hardyPosProj a) =
      hardyPosProj (mulFourierSeries g (hardyNegProj a)) -
        hardyNegProj (mulFourierSeries g (hardyPosProj a)) := by
  have ha : a = hardyPosProj a + hardyNegProj a := by
    rw [← add_apply, hardyPosProj_add_hardyNegProj, one_apply_eq_self]
  have hMa : mulFourierSeries g (hardyPosProj a) =
      hardyPosProj (mulFourierSeries g (hardyPosProj a)) +
        hardyNegProj (mulFourierSeries g (hardyPosProj a)) := by
    rw [← add_apply, hardyPosProj_add_hardyNegProj, one_apply_eq_self]
  have h1 : hardyPosProj (mulFourierSeries g a) =
      hardyPosProj (mulFourierSeries g (hardyPosProj a)) +
        hardyPosProj (mulFourierSeries g (hardyNegProj a)) := by
    conv_lhs => rw [ha, map_add, map_add]
  rw [sub_eq_iff_eq_add, h1]
  conv_rhs => arg 2; rw [hMa]
  abel

/-- Index-shifted expansion of `[P_+, M_g] a` at frequency `n`. -/
theorem hasSum_coeff_comm_hardyPosProj_mulFourierSeries {g : ℤ → ℂ}
    (hg : Summable fun m ↦ ‖g m‖) (a : CircleSobolev 0 E) (n : ℤ) :
    HasSum (fun j : ℤ ↦
        ((if 0 ≤ n then (1 : ℂ) else 0) - (if 0 ≤ j then (1 : ℂ) else 0)) •
          (g (n - j) • a.coeff j))
      ((hardyPosProj (mulFourierSeries g a) - mulFourierSeries g (hardyPosProj a)).coeff n) := by
  have hg0 : Summable fun m ↦ weight |(0 : ℝ)| m * ‖g m‖ := by simpa using hg
  have h1 : HasSum (fun j : ℤ ↦ g (n - j) • a.coeff j) ((mulFourierSeries g a).coeff n) := by
    have h := (Equiv.subLeft n).hasSum_iff.2
      ((hasSum_mulFourierSeries_apply (s := 0) hg0 a).mapL (coeffCLM n))
    simpa only [Function.comp_def, Equiv.subLeft_apply, coeffCLM_apply, coeff_smul, coeff_shift,
      Pi.smul_apply, sub_sub_cancel] using h
  have h2 : HasSum (fun j : ℤ ↦ g (n - j) • (hardyPosProj a).coeff j)
      ((mulFourierSeries g (hardyPosProj a)).coeff n) := by
    have h := (Equiv.subLeft n).hasSum_iff.2
      ((hasSum_mulFourierSeries_apply (s := 0) hg0 (hardyPosProj a)).mapL (coeffCLM n))
    simpa only [Function.comp_def, Equiv.subLeft_apply, coeffCLM_apply, coeff_smul, coeff_shift,
      Pi.smul_apply, sub_sub_cancel] using h
  convert (h1.const_smul (if 0 ≤ n then (1 : ℂ) else 0)).sub h2 using 1
  · ext j; by_cases hj : 0 ≤ j <;> by_cases hn : 0 ≤ n <;> simp [hj, hn]
  · by_cases hn : 0 ≤ n <;> simp [hn]

omit [CompleteSpace E] in
/-- Every nonzero summand of `[P_+, M_g] a` when `freqCutoffProj R a = 0` has `R < |n - j|`. -/
theorem abs_sub_gt_of_cutoff_of_comm_term_ne_zero {R : ℝ} {g : ℤ → ℂ} {a : CircleSobolev 0 E}
    (ha : freqCutoffProj R a = 0) {n j : ℤ}
    (hne : ((if 0 ≤ n then (1 : ℂ) else 0) - (if 0 ≤ j then (1 : ℂ) else 0)) •
      (g (n - j) • a.coeff j) ≠ 0) : R < |(n - j : ℝ)| := by
  have hRj : R < |(j : ℝ)| :=
    lt_of_not_ge fun hle ↦ hne (by simp [(freqCutoffProj_eq_zero_iff R a).1 ha j hle])
  have hsign : (0 ≤ n ∧ j < 0) ∨ (n < 0 ∧ 0 ≤ j) := by
    by_cases hn : 0 ≤ n <;> by_cases hj : 0 ≤ j <;> simp_all
  rcases hsign with ⟨hn, hj⟩ | ⟨hn, hj⟩
  · have hpos : (0 : ℝ) < ((n - j : ℤ) : ℝ) := by exact_mod_cast (by omega : 0 < n - j)
    have h1 : (n - j : ℝ) = ((n - j : ℤ) : ℝ) := by push_cast; rfl
    rw [h1, abs_of_pos hpos, ← h1]
    have hj' : |(j : ℝ)| = -(j : ℝ) := abs_of_neg (Int.cast_lt_zero.2 hj)
    have hn' : (0 : ℝ) ≤ n := Int.cast_nonneg hn; linarith
  · have hneg : ((n - j : ℤ) : ℝ) < 0 := by exact_mod_cast (by omega : n - j < 0)
    have h1 : (n - j : ℝ) = ((n - j : ℤ) : ℝ) := by push_cast; rfl
    rw [h1, abs_of_neg hneg, ← h1]
    have hj' : |(j : ℝ)| = (j : ℝ) := abs_of_nonneg (Int.cast_nonneg hj)
    have hn' : (n : ℝ) < 0 := Int.cast_lt_zero.2 hn; linarith

/-- Under `freqCutoffProj R a = 0`, `P_+ M_g P_- a` depends only on `tailSeq R g`. -/
theorem hardyPosProj_mulFourierSeries_hardyNegProj_eq_tail_of_cutoff {R : ℝ} {g : ℤ → ℂ}
    (hg : Summable fun m ↦ ‖g m‖) {a : CircleSobolev 0 E} (ha : freqCutoffProj R a = 0) :
    hardyPosProj (mulFourierSeries g (hardyNegProj a)) =
      hardyPosProj (mulFourierSeries (tailSeq R g) (hardyNegProj a)) := by
  have hg0 : Summable fun m ↦ weight |(0 : ℝ)| m * ‖g m‖ := by simpa using hg
  have hgt0 : Summable fun m ↦ weight |(0 : ℝ)| m * ‖tailSeq R g m‖ := by
    simpa using summable_norm_tailSeq (R := R) hg
  refine CircleSobolev.ext <| funext fun n ↦ ?_
  by_cases hn : 0 ≤ n
  · simp only [coeff_hardyPosProj, Set.mem_ofPred_eq, hn, Set.indicator_of_mem,
      coeff_mulFourierSeries hg0, coeff_mulFourierSeries hgt0]
    refine tsum_congr fun m ↦ ?_
    by_cases hnm : n - m < 0
    · by_cases hR : R < |(m : ℝ)|
      · simp [tailSeq_def, hR]
      · have hle : |((n - m : ℤ) : ℝ)| ≤ R := by
          have hn' : (0 : ℝ) ≤ n := Int.cast_nonneg hn
          have hnm' : ((n - m : ℤ) : ℝ) < 0 := Int.cast_lt_zero.2 hnm
          have hnm'' : ((n - m : ℤ) : ℝ) = (n : ℝ) - (m : ℝ) := by push_cast; rfl
          have hmR : |(m : ℝ)| ≤ R := le_of_not_gt hR
          rw [abs_of_neg hnm', hnm'']; linarith [le_abs_self (m : ℝ)]
        rw [coeff_hardyNegProj, Set.indicator_of_mem (by simpa using hnm),
          (freqCutoffProj_eq_zero_iff R a).1 ha _ hle, smul_zero, smul_zero]
    · rw [coeff_hardyNegProj, Set.indicator_of_notMem (by simpa using hnm), smul_zero, smul_zero]
  · simp [hn]

/-- Under `freqCutoffProj R a = 0`, `P_- M_g P_+ a` depends only on `tailSeq R g`. -/
theorem hardyNegProj_mulFourierSeries_hardyPosProj_eq_tail_of_cutoff {R : ℝ} {g : ℤ → ℂ}
    (hg : Summable fun m ↦ ‖g m‖) {a : CircleSobolev 0 E} (ha : freqCutoffProj R a = 0) :
    hardyNegProj (mulFourierSeries g (hardyPosProj a)) =
      hardyNegProj (mulFourierSeries (tailSeq R g) (hardyPosProj a)) := by
  have hg0 : Summable fun m ↦ weight |(0 : ℝ)| m * ‖g m‖ := by simpa using hg
  have hgt0 : Summable fun m ↦ weight |(0 : ℝ)| m * ‖tailSeq R g m‖ := by
    simpa using summable_norm_tailSeq (R := R) hg
  refine CircleSobolev.ext <| funext fun n ↦ ?_
  by_cases hn : n < 0
  · simp only [coeff_hardyNegProj, Set.mem_ofPred_eq, hn, Set.indicator_of_mem,
      coeff_mulFourierSeries hg0, coeff_mulFourierSeries hgt0]
    refine tsum_congr fun m ↦ ?_
    by_cases hnm : 0 ≤ n - m
    · by_cases hR : R < |(m : ℝ)|
      · simp [tailSeq_def, hR]
      · have hle : |((n - m : ℤ) : ℝ)| ≤ R := by
          have hn' : (n : ℝ) < 0 := Int.cast_lt_zero.2 hn
          have hnm' : 0 ≤ ((n - m : ℤ) : ℝ) := Int.cast_nonneg hnm
          have hnm'' : ((n - m : ℤ) : ℝ) = (n : ℝ) - (m : ℝ) := by push_cast; rfl
          have hmR : |(m : ℝ)| ≤ R := le_of_not_gt hR
          rw [abs_of_nonneg hnm', hnm'']; linarith [neg_le_abs (m : ℝ)]
        rw [coeff_hardyPosProj, Set.indicator_of_mem (by simpa using hnm),
          (freqCutoffProj_eq_zero_iff R a).1 ha _ hle, smul_zero, smul_zero]
    · rw [coeff_hardyPosProj, Set.indicator_of_notMem (by simpa using hnm), smul_zero, smul_zero]
  · simp [hn]

section SmoothCutoff

variable {T : ℝ} [Fact (0 < T)] {χ : AddCircle T → ℂ}

private theorem summable_norm_fourierCoeff_of_contDiff (hχ : ContDiff ℝ ∞ fun x : ℝ ↦ χ x) :
    Summable fun m : ℤ ↦ ‖AddCircle.fourierCoeff χ m‖ := by
  simpa using summable_weight_mul_norm_fourierCoeff_of_contDiff hχ 0

/-- Cross-term estimate for `P_+ M_χ P_- a` when `freqCutoffProj R a = 0`. -/
theorem norm_hardyPosProj_mulFourierSeries_hardyNegProj_of_cutoff
    (hχ : ContDiff ℝ ∞ fun x : ℝ ↦ χ x) {R : ℝ} {a : CircleSobolev 0 E}
    (ha : freqCutoffProj R a = 0) :
    ‖hardyPosProj (mulFourierSeries (AddCircle.fourierCoeff χ) (hardyNegProj a))‖ ≤
      (∑' m : ℤ,
        by classical exact if R < |(m : ℝ)| then ‖AddCircle.fourierCoeff χ m‖ else 0) * ‖a‖ := by
  have h := norm_freqProj_mulFourierSeries_tail_le (R := R)
    (summable_norm_fourierCoeff_of_contDiff hχ) {n : ℤ | 0 ≤ n} (hardyNegProj a)
  rw [← hardyPosProj_def, ← hardyPosProj_mulFourierSeries_hardyNegProj_eq_tail_of_cutoff
    (summable_norm_fourierCoeff_of_contDiff hχ) ha] at h
  simpa only [norm_tailSeq] using h.trans (mul_le_mul_of_nonneg_left (norm_hardyNegProj_le a)
    (tsum_nonneg fun _ ↦ norm_nonneg _))

/-- Cross-term estimate for `P_- M_χ P_+ a` when `freqCutoffProj R a = 0`. -/
theorem norm_hardyNegProj_mulFourierSeries_hardyPosProj_of_cutoff
    (hχ : ContDiff ℝ ∞ fun x : ℝ ↦ χ x) {R : ℝ} {a : CircleSobolev 0 E}
    (ha : freqCutoffProj R a = 0) :
    ‖hardyNegProj (mulFourierSeries (AddCircle.fourierCoeff χ) (hardyPosProj a))‖ ≤
      (∑' m : ℤ,
        by classical exact if R < |(m : ℝ)| then ‖AddCircle.fourierCoeff χ m‖ else 0) * ‖a‖ := by
  have h := norm_freqProj_mulFourierSeries_tail_le (R := R)
    (summable_norm_fourierCoeff_of_contDiff hχ) {n : ℤ | n < 0} (hardyPosProj a)
  rw [← hardyNegProj_def, ← hardyNegProj_mulFourierSeries_hardyPosProj_eq_tail_of_cutoff
    (summable_norm_fourierCoeff_of_contDiff hχ) ha] at h
  simpa only [norm_tailSeq] using h.trans (mul_le_mul_of_nonneg_left (norm_hardyPosProj_le a)
    (tsum_nonneg fun _ ↦ norm_nonneg _))

/-- High-frequency commutator estimate `[P_+, M_χ] a` on `H⁰` in any complete complex normed
space `E`. -/
theorem norm_comm_hardyPosProj_mulFourierSeries_of_cutoff
    (hχ : ContDiff ℝ ∞ fun x : ℝ ↦ χ x) {R : ℝ} {a : CircleSobolev 0 E}
    (ha : freqCutoffProj R a = 0) :
    ‖hardyPosProj (mulFourierSeries (AddCircle.fourierCoeff χ) a) -
        mulFourierSeries (AddCircle.fourierCoeff χ) (hardyPosProj a)‖ ≤
      2 * (∑' m : ℤ,
        by classical exact if R < |(m : ℝ)| then ‖AddCircle.fourierCoeff χ m‖ else 0) * ‖a‖ := by
  rw [comm_hardyPosProj_mulFourierSeries_eq]
  have h1 := norm_hardyPosProj_mulFourierSeries_hardyNegProj_of_cutoff hχ ha
  have h2 := norm_hardyNegProj_mulFourierSeries_hardyPosProj_of_cutoff hχ ha
  exact (norm_sub_le _ _).trans (by linarith)

/-- Hilbert-space refinement of `[P_+, M_χ] a` improving the factor `2` to `1`. -/
theorem norm_comm_hardyPosProj_mulFourierSeries_of_cutoff_inner {F : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (hχ : ContDiff ℝ ∞ fun x : ℝ ↦ χ x) {R : ℝ} {a : CircleSobolev 0 F}
    (ha : freqCutoffProj R a = 0) :
    ‖hardyPosProj (mulFourierSeries (AddCircle.fourierCoeff χ) a) -
        mulFourierSeries (AddCircle.fourierCoeff χ) (hardyPosProj a)‖ ≤
      (∑' m : ℤ,
        by classical exact if R < |(m : ℝ)| then ‖AddCircle.fourierCoeff χ m‖ else 0) * ‖a‖ := by
  classical
  set S : ℝ := ∑' m : ℤ, if R < |(m : ℝ)| then ‖AddCircle.fourierCoeff χ m‖ else 0
  have hS0 : 0 ≤ S := tsum_nonneg fun m ↦ by split_ifs <;> positivity
  have hsum := summable_norm_fourierCoeff_of_contDiff hχ
  have hpos : ‖hardyPosProj (mulFourierSeries (AddCircle.fourierCoeff χ) (hardyNegProj a))‖ ≤
      S * ‖hardyNegProj a‖ := by
    rw [hardyPosProj_mulFourierSeries_hardyNegProj_eq_tail_of_cutoff hsum ha, hardyPosProj_def]
    simpa [S] using norm_freqProj_mulFourierSeries_tail_le (R := R) hsum _ (hardyNegProj a)
  have hneg : ‖hardyNegProj (mulFourierSeries (AddCircle.fourierCoeff χ) (hardyPosProj a))‖ ≤
      S * ‖hardyPosProj a‖ := by
    rw [hardyNegProj_mulFourierSeries_hardyPosProj_eq_tail_of_cutoff hsum ha, hardyNegProj_def]
    simpa [S] using norm_freqProj_mulFourierSeries_tail_le (R := R) hsum _ (hardyPosProj a)
  have horth : inner ℂ (hardyPosProj (mulFourierSeries (AddCircle.fourierCoeff χ) (hardyNegProj a)))
      (-hardyNegProj (mulFourierSeries (AddCircle.fourierCoeff χ) (hardyPosProj a))) = 0 := by
    rw [inner_neg_right, inner_hardyPosProj_hardyNegProj, neg_zero]
  have hsq : ‖hardyPosProj (mulFourierSeries (AddCircle.fourierCoeff χ) a) -
        mulFourierSeries (AddCircle.fourierCoeff χ) (hardyPosProj a)‖ ^ 2 ≤ (S * ‖a‖) ^ 2 := by
    rw [comm_hardyPosProj_mulFourierSeries_eq, sub_eq_add_neg, sq]
    rw [norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth, norm_neg, ← sq, ← sq]
    calc _ ≤ (S * ‖hardyNegProj a‖) ^ 2 + (S * ‖hardyPosProj a‖) ^ 2 := by gcongr
      _ = S ^ 2 * (‖hardyPosProj a‖ ^ 2 + ‖hardyNegProj a‖ ^ 2) := by ring
      _ = (S * ‖a‖) ^ 2 := by rw [← norm_sq_eq_hardyPosProj_add_hardyNegProj a]; ring
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg hS0 (norm_nonneg _)) two_ne_zero).1 hsq

/-- Tail bound by Sobolev weights for general summable sequences. -/
theorem tsum_if_abs_gt_norm_le {g : ℤ → ℂ} {k R : ℝ} (hk : 0 ≤ k) (hR : 0 ≤ R)
    (hg : Summable fun m : ℤ ↦ weight k m * ‖g m‖) :
    (∑' m : ℤ, by classical exact if R < |(m : ℝ)| then ‖g m‖ else 0) ≤
      (1 + R) ^ (-k) * ∑' m : ℤ, weight k m * ‖g m‖ := by
  classical
  have h1R : 0 < 1 + R := by linarith
  have hterm (m : ℤ) :
      (if R < |(m : ℝ)| then ‖g m‖ else 0) ≤ (1 + R) ^ (-k) * (weight k m * ‖g m‖) := by
    split_ifs with hm
    · have hmul : 1 ≤ (1 + R) ^ (-k) * weight k m := by
        rw [Real.rpow_neg h1R.le, inv_mul_eq_div, le_div_iff₀ (Real.rpow_pos_of_pos h1R k), one_mul,
          weight_def]
        exact Real.rpow_le_rpow h1R.le (by linarith) hk
      calc ‖g m‖ = 1 * ‖g m‖ := (one_mul _).symm
        _ ≤ ((1 + R) ^ (-k) * weight k m) * ‖g m‖ := mul_le_mul_of_nonneg_right hmul (norm_nonneg _)
        _ = (1 + R) ^ (-k) * (weight k m * ‖g m‖) := by ring
    · exact mul_nonneg (Real.rpow_nonneg h1R.le _) (mul_nonneg (weight_nonneg k m) (norm_nonneg _))
  have hsum_tail : Summable fun m : ℤ ↦ if R < |(m : ℝ)| then ‖g m‖ else 0 :=
    (hg.mul_left ((1 + R) ^ (-k))).of_nonneg_of_le (fun m ↦ by split_ifs <;> positivity) hterm
  rw [← tsum_mul_left]; exact hsum_tail.tsum_le_tsum hterm (hg.mul_left ((1 + R) ^ (-k)))

/-- Weighted Fourier tail decay for smooth `χ`: for `0 ≤ k` and `0 ≤ R`,
`∑_{R < |m|} ‖fourierCoeff χ m‖ ≤ (1 + R)^(-k) * ∑_m weight k m * ‖fourierCoeff χ m‖`. -/
theorem tsum_if_abs_gt_norm_fourierCoeff_le (hχ : ContDiff ℝ ∞ fun x : ℝ ↦ χ x)
    {k R : ℝ} (hk : 0 ≤ k) (hR : 0 ≤ R) :
    (∑' m : ℤ, by classical exact if R < |(m : ℝ)| then ‖AddCircle.fourierCoeff χ m‖ else 0) ≤
      (1 + R) ^ (-k) * ∑' m : ℤ, weight k m * ‖AddCircle.fourierCoeff χ m‖ :=
  tsum_if_abs_gt_norm_le hk hR (summable_weight_mul_norm_fourierCoeff_of_contDiff hχ k)

/-- Explicit `(1 + R)^(-k)` commutator estimate for smooth `χ` and `freqCutoffProj R a = 0`. -/
theorem norm_comm_hardyPosProj_mulFourierSeries_of_cutoff_rpow_le
    (hχ : ContDiff ℝ ∞ fun x : ℝ ↦ χ x) {k R : ℝ} (hk : 0 ≤ k) (hR : 0 ≤ R)
    {a : CircleSobolev 0 E} (ha : freqCutoffProj R a = 0) :
    ‖hardyPosProj (mulFourierSeries (AddCircle.fourierCoeff χ) a) -
        mulFourierSeries (AddCircle.fourierCoeff χ) (hardyPosProj a)‖ ≤
      (2 * ∑' m : ℤ, weight k m * ‖AddCircle.fourierCoeff χ m‖) * (1 + R) ^ (-k) * ‖a‖ := by
  have h1 := norm_comm_hardyPosProj_mulFourierSeries_of_cutoff hχ ha
  have h2 := tsum_if_abs_gt_norm_fourierCoeff_le hχ hk hR
  calc _ ≤ 2 * (∑' m : ℤ,
    by classical exact if R < |(m : ℝ)| then ‖AddCircle.fourierCoeff χ m‖ else 0) *
          ‖a‖ := h1
    _ ≤ 2 * ((1 + R) ^ (-k) * ∑' m : ℤ, weight k m * ‖AddCircle.fourierCoeff χ m‖) * ‖a‖ := by
      gcongr
    _ = _ := by ring

/-- `O((1 + R)^(-k))` corollary for smooth `χ` and high-frequency `a ∈ H⁰`. -/
theorem exists_norm_comm_hardyPosProj_mulFourierSeries_of_cutoff
    (hχ : ContDiff ℝ ∞ fun x : ℝ ↦ χ x) {k : ℝ} (hk : 0 ≤ k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (R : ℝ), 0 ≤ R → ∀ a : CircleSobolev 0 E, freqCutoffProj R a = 0 →
      ‖hardyPosProj (mulFourierSeries (AddCircle.fourierCoeff χ) a) -
          mulFourierSeries (AddCircle.fourierCoeff χ) (hardyPosProj a)‖ ≤
            C * (1 + R) ^ (-k) * ‖a‖ :=
  ⟨2 * ∑' m : ℤ, weight k m * ‖AddCircle.fourierCoeff χ m‖,
    mul_nonneg two_pos.le (tsum_nonneg fun m ↦ mul_nonneg (weight_nonneg k m) (norm_nonneg _)),
    fun _ hR _ ha ↦ norm_comm_hardyPosProj_mulFourierSeries_of_cutoff_rpow_le hχ hk hR ha⟩

end SmoothCutoff

end Complete

end HardyCommutator

/-! ### 5. Concrete Nontrivial Witnesses on `AddCircle (2 * Real.pi)` -/

section Witnesses

private theorem contDiff_fourier_two_pi (k : ℤ) :
    ContDiff ℝ ∞ fun x : ℝ ↦ AddCircle.fourier (T :=
      2 * Real.pi) k (x : AddCircle (2 * Real.pi)) := by
  have hfun : (fun x : ℝ ↦ AddCircle.fourier (T := 2 * Real.pi) k (x : AddCircle (2 * Real.pi))) =
      fun x : ℝ ↦ Complex.exp
        (2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ) / ((2 * Real.pi : ℝ) : ℂ)) := by
    ext x; rw [AddCircle.fourier_coe_apply]
  rw [hfun]
  have hof : ContDiff ℝ ∞ fun x : ℝ ↦ (x : ℂ) := Complex.ofRealCLM.contDiff
  fun_prop

/-- **Explicit multiplier isomorphism witness:** on `AddCircle (2 * Real.pi)`, `m n = 1 + i n`
yields `CircleSobolev 1 ℂ ≃L[ℂ] CircleSobolev 0 ℂ` with `E (single 1 1) = single 1 (1 + I)` and
`‖E (single 1 1)‖ = √2 < 2 = ‖single 1 1‖`. -/
theorem witness_fourierMultiplierEquiv :
    let m : ℤ → ℂ := fun n ↦ 1 + (n : ℂ) * Complex.I
    have hnorm (n : ℤ) : ‖m n‖ = √(1 + (n : ℝ) ^ 2) := by
      have hm : m n = ⟨1, (n : ℝ)⟩ := by apply Complex.ext <;> simp [m]
      rw [hm, Complex.norm_def, Complex.normSq_mk]; simp [sq]
    have hlo : ∀ n : ℤ, (1 / 2 : ℝ) * weight 1 n ≤ weight 0 n * ‖m n‖ := fun n ↦ by
      have hsq : (1 + |(n : ℝ)|) ^ 2 ≤ 4 * (1 + (n : ℝ) ^ 2) := by
        nlinarith [sq_abs (n : ℝ), sq_nonneg (|(n : ℝ)| - 1)]
      rw [weight_zero_left, one_mul, weight_def, Real.rpow_one, hnorm]
      have h1 : 1 + |(n : ℝ)| ≤ 2 * √(1 + (n : ℝ) ^ 2) := by
        rw [← Real.sqrt_sq (by positivity : 0 ≤ 1 + |(n : ℝ)|),
          ← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 2), ← Real.sqrt_mul (by positivity)]
        exact Real.sqrt_le_sqrt (by linarith)
      linarith
    have hhi : ∀ n : ℤ, weight 0 n * ‖m n‖ ≤ 1 * weight 1 n := fun n ↦ by
      rw [weight_zero_left, one_mul, one_mul, weight_def, Real.rpow_one, hnorm]
      exact (Real.sqrt_le_sqrt (by nlinarith [sq_abs (n : ℝ), abs_nonneg (n : ℝ)])).trans_eq
        (Real.sqrt_sq (by positivity))
    let E : CircleSobolev 1 ℂ ≃L[ℂ] CircleSobolev 0 ℂ :=
      fourierMultiplierEquiv m (by norm_num) hlo hhi
    E (single 1 1) = single 1 (1 + Complex.I) ∧
      E.symm (single 1 (1 + Complex.I)) = single 1 1 ∧
      ‖E (single 1 1)‖ < ‖(single 1 1 : CircleSobolev 1 ℂ)‖ := by
  intro m hnorm hlo hhi E
  have hE1 : E (single 1 1) = single 1 (1 + Complex.I) := by simp [E, m]
  refine ⟨hE1, (E.symm_apply_eq).2 hE1.symm, ?_⟩
  rw [hE1, norm_single, norm_single, weight_zero_left, one_mul, weight_def, Real.rpow_one]
  have h1I : ‖1 + Complex.I‖ = √2 := by
    have hm : (1 + Complex.I : ℂ) = ⟨1, 1⟩ := by apply Complex.ext <;> simp
    rw [hm, Complex.norm_def, Complex.normSq_mk]; norm_num
  rw [h1I]; simp only [Int.cast_one, abs_one, norm_one, mul_one]
  have hlt : √2 < √(2 ^ 2) := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  rw [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)] at hlt
  norm_num at hlt ⊢

/-- **Compact smoothing multiplier witness:** `(1 + |n|)⁻¹` on `CircleSobolev 0 ℂ` is compact
and acts nontrivially on `single 0 1` and `single 1 1`. -/
theorem witness_isCompactOperator_fourierMultiplier :
    let m : ℤ → ℂ := fun n ↦ (weight (-1) n : ℂ)
    have hm : ∀ n : ℤ, weight 0 n * ‖m n‖ ≤ 1 * weight 0 n := fun n ↦ by
      rw [weight_zero_left, one_mul, one_mul, Complex.norm_real, norm_weight, weight_neg]
      exact inv_le_one_of_one_le₀ (one_le_weight zero_le_one n)
    let K : CircleSobolev 0 ℂ →L[ℂ] CircleSobolev 0 ℂ := fourierMultiplier m hm
    IsCompactOperator K ∧ K (single 0 1) = single 0 1 ∧
      K (single 1 1) = (1 / 2 : ℂ) • single 1 1 ∧ K (single 0 1) ≠ 0 := by
  intro m hm K
  have hlim : Tendsto (fun n : ℤ ↦ weight (0 - 0) n * ‖m n‖) cofinite (𝓝 0) := by
    rw [sub_self, Metric.tendsto_nhds]; intro ε hε; rw [Filter.eventually_cofinite]
    refine (Finset.finite_toSet (Finset.Icc (-(⌈ε⁻¹⌉ : ℤ)) ⌈ε⁻¹⌉)).subset fun n hn ↦ ?_
    simp only [Set.mem_ofPred_eq, not_lt, Real.dist_eq, sub_zero, weight_zero_left, one_mul, m,
      Complex.norm_real] at hn
    rw [abs_of_nonneg (norm_nonneg _), norm_weight, weight_neg] at hn
    have hw0 : 0 < weight 1 n := weight_pos 1 n
    rw [weight_def, Real.rpow_one] at hw0; rw [weight_def, Real.rpow_one, le_inv_comm₀ hε hw0] at hn
    have hni : |(n : ℝ)| ≤ (⌈ε⁻¹⌉ : ℝ) := le_trans (by linarith) (Int.le_ceil _)
    rw [← Int.cast_abs] at hni
    have hni' : |n| ≤ ⌈ε⁻¹⌉ := by exact_mod_cast hni
    simpa [Finset.mem_coe, Finset.mem_Icc] using abs_le.1 hni'
  refine ⟨isCompactOperator_fourierMultiplier m hm hlim, ?_, ?_, fun h0 ↦ ?_⟩
  · simp [K, m, weight_def]
  · ext n; by_cases hn : n = 1 <;> simp [K, m, hn, weight_def]; norm_num
  · exact (weight_pos (-1) 0).ne' (by
      simpa [K, m] using congr_arg (fun c : CircleSobolev 0 ℂ ↦ c.coeff 0) h0)

/-- **Non-vanishing Hardy commutator witness on `AddCircle (2 * Real.pi)`:** taking `χ = fourier 1`
and `a = single (-1) 1` gives `freqCutoffProj 0 a = 0`, `[P_+, M_χ] a = single 0 1` of norm `1`,
and equality in the cross-term bound. -/
theorem witness_comm_hardyPosProj_mulFourierSeries_ne_zero :
    let χ : AddCircle (2 * Real.pi) → ℂ := AddCircle.fourier 1
    let a : CircleSobolev 0 ℂ := single (-1) 1
    ContDiff ℝ ∞ (fun x : ℝ ↦ χ x) ∧ freqCutoffProj 0 a = 0 ∧
      hardyPosProj (mulFourierSeries (AddCircle.fourierCoeff χ) a) -
        mulFourierSeries (AddCircle.fourierCoeff χ) (hardyPosProj a) = single 0 1 ∧
      ‖hardyPosProj (mulFourierSeries (AddCircle.fourierCoeff χ) a) -
        mulFourierSeries (AddCircle.fourierCoeff χ) (hardyPosProj a)‖ = 1 ∧
      ‖hardyPosProj (mulFourierSeries (AddCircle.fourierCoeff χ) (hardyNegProj a))‖ =
        (∑' m : ℤ,
          by classical exact if (0 : ℝ) < |(m : ℝ)| then ‖AddCircle.fourierCoeff χ m‖ else 0) *
          ‖a‖ := by
  intro χ a
  have hfc : AddCircle.fourierCoeff χ = Pi.single 1 1 := AddCircle.fourierCoeff_fourier 1
  have ha_cut : freqCutoffProj 0 a = 0 := (freqCutoffProj_eq_zero_iff 0 a).2 fun n hn ↦ by
    have hn0 : n = 0 := by exact_mod_cast abs_eq_zero.1 (le_antisymm hn (abs_nonneg _))
    subst hn0; simp [a]
  have hPa : hardyPosProj a = 0 := (freqProj_eq_zero_iff _ a).2 fun n hn ↦ by
    simp only [Set.mem_ofPred_eq] at hn; simp [a, show n ≠ -1 by omega]
  have hNa : hardyNegProj a = a := (freqProj_eq_self_iff _ a).2 fun n hn ↦ by
    simp only [Set.mem_ofPred_eq, not_lt] at hn; simp [a, show n ≠ -1 by omega]
  have hMa : mulFourierSeries (AddCircle.fourierCoeff χ) a = single 0 1 := by
    rw [hfc, mulFourierSeries_single, one_smul]
    simp [a]
  have hPMa : hardyPosProj (mulFourierSeries (AddCircle.fourierCoeff χ) a) = single 0 1 := by
    rw [hMa]; exact (freqProj_eq_self_iff _ _).2 fun n hn ↦ by
      simp only [Set.mem_ofPred_eq, not_le] at hn; simp [show n ≠ 0 by omega]
  have hcomm : hardyPosProj (mulFourierSeries (AddCircle.fourierCoeff χ) a) -
      mulFourierSeries (AddCircle.fourierCoeff χ) (hardyPosProj a) = single 0 1 := by
    rw [hPMa, hPa, map_zero, sub_zero]
  refine ⟨contDiff_fourier_two_pi 1, ha_cut, hcomm, ?_, ?_⟩
  · rw [hcomm, norm_single, weight_zero_left, norm_one, mul_one]
  · classical rw [hNa, hPMa, norm_single, weight_zero_left, norm_one, mul_one]
    have hsum : (∑' m : ℤ, if (0 : ℝ) < |(m : ℝ)| then ‖AddCircle.fourierCoeff χ m‖ else 0) =
      1 := by
      rw [hfc, tsum_eq_single (1 : ℤ)]
      · simp
      · intro m hm; simp [hm]
    have ha_norm : ‖a‖ = 1 := by simp [a, norm_single, weight_zero_left]
    rw [hsum, ha_norm, mul_one]

/-- **Nonnegative real-multiplier and commutator witness on `AddCircle (2 * Real.pi)`:** for
`χ₀(x) = 1 + (fourier 1 x).re ∈ [0, 2]` and `a = single (-1) 1`, we have `⟪a, M_{χ₀} a⟫.re = 1`,
`‖M_{χ₀} a‖² = 3 / 2`, and `[P_+, M_{χ₀}] a = (1 / 2) • single 0 1`. -/
theorem witness_real_nonneg_mulFourierSeries_and_comm :
    let χ₀ : AddCircle (2 * Real.pi) → ℝ := fun x ↦ 1 + (AddCircle.fourier 1 x).re
    let χ₀c : AddCircle (2 * Real.pi) → ℂ := fun x ↦ (χ₀ x : ℂ)
    let a : CircleSobolev 0 ℂ := single (-1) 1
    ContDiff ℝ ∞ (fun x : ℝ ↦ χ₀ x) ∧ (∀ x, 0 ≤ χ₀ x ∧ χ₀ x ≤ 2) ∧
      (inner ℂ a (mulFourierSeries (AddCircle.fourierCoeff χ₀c) a)).re = 1 ∧
      ‖mulFourierSeries (AddCircle.fourierCoeff χ₀c) a‖ ^ 2 = 3 / 2 ∧
      hardyPosProj (mulFourierSeries (AddCircle.fourierCoeff χ₀c) a) -
        mulFourierSeries (AddCircle.fourierCoeff χ₀c) (hardyPosProj a) =
          (1 / 2 : ℂ) • single 0 1 := by
  intro χ₀ χ₀c a
  have hχ₀ : ContDiff ℝ ∞ fun x : ℝ ↦ χ₀ x :=
    contDiff_const.add (Complex.reCLM.contDiff.comp (contDiff_fourier_two_pi 1))
  have hbounds (x : AddCircle (2 * Real.pi)) : 0 ≤ χ₀ x ∧ χ₀ x ≤ 2 := by
    have hre : |(AddCircle.fourier (T := 2 * Real.pi) 1 x).re| ≤ 1 :=
      (Complex.abs_re_le_norm _).trans (by simp [AddCircle.fourier_apply])
    have ⟨h1, h2⟩ := abs_le.1 hre
    dsimp only [χ₀]
    exact ⟨by linarith, by linarith⟩
  have hχ₀c_eq : χ₀c = (⇑(AddCircle.fourier (T := 2 * Real.pi) 0) +
      (1 / 2 : ℂ) • ⇑(AddCircle.fourier (T := 2 * Real.pi) 1)) +
      (1 / 2 : ℂ) • ⇑(AddCircle.fourier (T := 2 * Real.pi) (-1)) := by
    ext x
    have hconj : starRingEnd ℂ (AddCircle.fourier (T :=
      2 * Real.pi) 1 x) = AddCircle.fourier (-1) x := by
      have hmul : AddCircle.fourier (T := 2 * Real.pi) 1 x * AddCircle.fourier (-1) x = 1 := by
        rw [← AddCircle.fourier_add, add_neg_cancel, AddCircle.fourier_zero]
      have hinv : starRingEnd ℂ (AddCircle.fourier (T := 2 * Real.pi) 1 x) =
          (AddCircle.fourier (T := 2 * Real.pi) 1 x)⁻¹ :=
        (Complex.inv_eq_conj (by simp [AddCircle.fourier_apply])).symm
      rw [hinv]
      exact inv_eq_of_mul_eq_one_right hmul
    have hre_eq : ((AddCircle.fourier (T := 2 * Real.pi) 1 x).re : ℂ) =
        (AddCircle.fourier 1 x + AddCircle.fourier (-1) x) / 2 := by
      rw [Complex.re_eq_add_conj, hconj]
    dsimp only [χ₀c, χ₀]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [Complex.ofReal_add, Complex.ofReal_one, hre_eq, AddCircle.fourier_zero]
    simp; ring
  let g₀ : ℤ → ℂ := Pi.single 0 (1 : ℂ)
  let g₁ : ℤ → ℂ := (1 / 2 : ℂ) • Pi.single (1 : ℤ) (1 : ℂ)
  let g₂ : ℤ → ℂ := (1 / 2 : ℂ) • Pi.single (-1 : ℤ) (1 : ℂ)
  have hfc : AddCircle.fourierCoeff χ₀c = g₀ + (g₁ + g₂) := by
    ext n
    have hint (k : ℤ) : MeasureTheory.Integrable
        (fun x : AddCircle (2 * Real.pi) ↦ AddCircle.fourier k x) AddCircle.haarAddCircle :=
      (AddCircle.fourier k).continuous.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rw [hχ₀c_eq, AddCircle.fourierCoeff_add ((hint 0).add ((hint 1).smul (1 / 2 : ℂ)))
      ((hint (-1)).smul (1 / 2 : ℂ)), AddCircle.fourierCoeff_add (hint 0)
      ((hint 1).smul (1 / 2 : ℂ))]
    simp only [Pi.add_apply, AddCircle.fourierCoeff_const_smul, AddCircle.fourierCoeff_fourier,
        Pi.smul_apply,
      g₀, g₁, g₂]
    ring
  have hs0 : Summable fun m : ℤ ↦ weight |(0 : ℝ)| m * ‖g₀ m‖ := by
    refine summable_of_ne_finset_zero (s := {0}) fun m hm ↦ ?_
    simp at hm; simp [g₀, hm]
  have hs1 : Summable fun m : ℤ ↦ weight |(0 : ℝ)| m * ‖g₁ m‖ := by
    refine summable_of_ne_finset_zero (s := {1}) fun m hm ↦ ?_
    simp at hm; simp [g₁, hm]
  have hsm1 : Summable fun m : ℤ ↦ weight |(0 : ℝ)| m * ‖g₂ m‖ := by
    refine summable_of_ne_finset_zero (s := {-1}) fun m hm ↦ ?_
    simp at hm; simp [g₂, hm]
  have hs12 : Summable fun m : ℤ ↦ weight |(0 : ℝ)| m * ‖(g₁ + g₂) m‖ :=
    (hs1.add hsm1).of_nonneg_of_le (fun _ ↦ mul_nonneg (weight_nonneg _ _) (norm_nonneg _))
      fun m ↦ by
        rw [Pi.add_apply, ← mul_add]
        exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (weight_nonneg _ _)
  have hM : mulFourierSeries (AddCircle.fourierCoeff χ₀c) a =
      single (-1) 1 + (1 / 2 : ℂ) • single 0 1 + (1 / 2 : ℂ) • single (-2) 1 := by
    rw [hfc, mulFourierSeries_add hs0 hs12, mulFourierSeries_add hs1 hsm1]
    simp only [g₀, g₁, g₂, mulFourierSeries_smul, mulFourierSeries_single, add_apply, smul_apply,
      one_smul, shift_zero, a]
    rw [shift_single, shift_single]; norm_num; abel
  have hPa : hardyPosProj a = 0 := (freqProj_eq_zero_iff _ a).2 fun n hn ↦ by
    simp only [Set.mem_ofPred_eq] at hn; simp [a, show n ≠ -1 by omega]
  have hPMa : hardyPosProj (mulFourierSeries (AddCircle.fourierCoeff χ₀c) a) =
    (1 / 2 : ℂ) • single 0 1 := by
    rw [hM, map_add, map_add, map_smul, map_smul, hardyPosProj_def,
      (freqProj_eq_zero_iff _ (single (s := 0) (-1 : ℤ) (1 : ℂ))).2 (fun n hn ↦ by
        simp only [Set.mem_ofPred_eq] at hn; simp [show n ≠ -1 by omega]),
      (freqProj_eq_zero_iff _ (single (s := 0) (-2 : ℤ) (1 : ℂ))).2 (fun n hn ↦ by
        simp only [Set.mem_ofPred_eq] at hn; simp [show n ≠ -2 by omega]),
      (freqProj_eq_self_iff _ (single (s := 0) (0 : ℤ) (1 : ℂ))).2 (fun n hn ↦ by
        simp only [Set.mem_ofPred_eq, not_le] at hn; simp [show n ≠ 0 by omega])]
    simp
  refine ⟨hχ₀, hbounds, ?_, ?_, by rw [hPMa, hPa, map_zero, sub_zero]⟩
  · rw [hM, inner_eq_tsum, tsum_eq_single (-1 : ℤ)]
    · simp [a]
    · intro n hn; simp [a, hn]
  · have hsum : HasSum (fun n : ℤ ↦
        weight (2 * 0) n * ‖(mulFourierSeries (AddCircle.fourierCoeff χ₀c) a).coeff n‖ ^ 2)
          (3 / 2 : ℝ) := by
      have hfin : ∑ n ∈ ({-2, -1, 0} : Finset ℤ),
          weight (2 * 0) n * ‖(mulFourierSeries (AddCircle.fourierCoeff χ₀c) a).coeff n‖ ^ 2 =
            3 / 2 := by
        rw [hM]; simp [Finset.sum_insert, Finset.sum_singleton]; norm_num
      rw [← hfin]; refine hasSum_sum_of_ne_finset_zero fun n hn ↦ ?_
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
      rw [hM]; simp [hn.1, hn.2.1, hn.2.2]
    exact (hasSum_norm_sq _).unique hsum

end Witnesses

end TauCeti.CircleSobolev
