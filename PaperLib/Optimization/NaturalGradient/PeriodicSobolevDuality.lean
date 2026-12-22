/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.NaturalGradient.PeriodicBessel

/-!
# Periodic Sobolev Duality, Multiplier Isomorphisms, and Band-Limited Truncation

This module develops general positive even Fourier multiplier isomorphisms, the continuous
$H^s_{\mathrm{per}}([0, L]^d) \times H^{-s}_{\mathrm{per}}([0, L]^d)$ duality pairing, the
Riesz–Bessel isomorphism `(I - Δ)^s : H^s_{\mathrm{per}} ≃L[ℝ] H^{-s}_{\mathrm{per}}`,
band-limited Fourier truncation error bounds, and concrete nonzero periodic witnesses on
`UnitAddTorus.PeriodicRealSobolev d L s`.

## Main declarations

- `UnitAddTorus.periodicRealMultiplierCLE`,
  `UnitAddTorus.periodicRealPreconditioned_norm_le`: general positive even Fourier multiplier
  isomorphisms `H^{s₁}_per ≃L[ℝ] H^{s₂}_per` with modewise inversion `d̂(k) = ĝ(k) / σ(k)` and
  Sobolev preconditioning operator-norm bounds.
- `UnitAddTorus.periodicRealDualPairing`, `UnitAddTorus.periodicBesselDualEquiv`,
  `UnitAddTorus.periodicRealDualPairing_besselEquiv_self`: $L^2$ duality pairing between $H^s$ and
  $H^{-s}$ identifying `(I - Δ)^s` with the Riesz map.
- `UnitAddTorus.periodicRealFreqTrunc`,
  `UnitAddTorus.norm_sub_periodicRealFreqTrunc_besselInv_le`: band-limited Fourier truncation and
  high-frequency $O(K^{-2s})$ tail error bound for `(I - Δ)^{-s}`.
- `UnitAddTorus.periodicFreqSq_two_pi`, `UnitAddTorus.periodicConstant`,
  `UnitAddTorus.periodicConstant_ne_zero`,
  `UnitAddTorus.periodicBesselDualEquiv_symm_toL2`: `[0, 2π]^d` wavenumber specialization,
  nonzero constant periodic Sobolev witness, and Fourier synthesis of `(I - Δ)^{-s} v`.

## References

* Jeongbin Jo, *Fourier-Diagonalized Natural Gradients and Sobolev Mirror Descent*,
  arXiv:2607.01634 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology
open scoped ComplexConjugate ENNReal InnerProductSpace NNReal Real

namespace UnitAddTorus

section MultipliersAndDuality

variable {d : ℕ} {L : ℝ} [hL : Fact (0 < L)]

omit hL in
private lemma rpow_order_mul_sq {s₁ s₂ : ℝ} (k : Fin d → ℤ) :
    (1 + periodicFreqSq L k) ^ s₂ * ((1 + periodicFreqSq L k) ^ ((s₁ - s₂) / 2)) ^ 2 =
      (1 + periodicFreqSq L k) ^ s₁ := by
  have hpos : 0 < 1 + periodicFreqSq L k :=
    lt_of_lt_of_le zero_lt_one (one_le_one_add_periodicFreqSq L k)
  rw [← Real.rpow_natCast ((1 + periodicFreqSq L k) ^ ((s₁ - s₂) / 2)) 2,
    ← Real.rpow_mul hpos.le, ← Real.rpow_add hpos]
  congr 1
  ring

omit hL in
private lemma rpow_inv_order_mul_sq {s₁ s₂ : ℝ} (k : Fin d → ℤ) :
    (1 + periodicFreqSq L k) ^ s₁ * (((1 + periodicFreqSq L k) ^ ((s₁ - s₂) / 2))⁻¹) ^ 2 =
      (1 + periodicFreqSq L k) ^ s₂ := by
  have hpos := one_add_periodicFreqSq_rpow_pos L ((s₁ - s₂) / 2) k
  rw [← rpow_order_mul_sq (L := L) (s₁ := s₁) (s₂ := s₂) k]
  field_simp [hpos.ne']

omit hL in
/-- Nonnegativity of upper symbol constant `C` from two-sided Bessel symbol bounds. -/
theorem nonneg_upper_of_symbol_bounds {s₁ s₂ : ℝ} (σ : (Fin d → ℤ) → ℝ)
    {c C : ℝ} (hc : 0 < c)
    (hLower : ∀ k : Fin d → ℤ, c * (1 + periodicFreqSq L k) ^ ((s₁ - s₂) / 2) ≤ σ k)
    (hUpper : ∀ k : Fin d → ℤ, σ k ≤ C * (1 + periodicFreqSq L k) ^ ((s₁ - s₂) / 2)) :
    0 ≤ C := by
  have h0 := (hLower 0).trans (hUpper 0)
  have hp := one_add_periodicFreqSq_rpow_pos L ((s₁ - s₂) / 2) (0 : Fin d → ℤ)
  nlinarith [hc, h0, hp]

omit hL in
/-- Forward Sobolev symbol bound `(1 + |ω_k|²)^s₂ * σ(k)² ≤ C² * (1 + |ω_k|²)^s₁`. -/
theorem fwd_bound_of_symbol_bounds {s₁ s₂ : ℝ} (σ : (Fin d → ℤ) → ℝ)
    {c C : ℝ} (hc : 0 < c)
    (hLower : ∀ k : Fin d → ℤ, c * (1 + periodicFreqSq L k) ^ ((s₁ - s₂) / 2) ≤ σ k)
    (hUpper : ∀ k : Fin d → ℤ, σ k ≤ C * (1 + periodicFreqSq L k) ^ ((s₁ - s₂) / 2))
    (k : Fin d → ℤ) :
    (1 + periodicFreqSq L k) ^ s₂ * σ k ^ 2 ≤ C ^ 2 * (1 + periodicFreqSq L k) ^ s₁ := by
  have hσ_pos : 0 < σ k :=
    lt_of_lt_of_le (mul_pos hc (one_add_periodicFreqSq_rpow_pos L _ k)) (hLower k)
  have hσ2 : σ k ^ 2 ≤ C ^ 2 * ((1 + periodicFreqSq L k) ^ ((s₁ - s₂) / 2)) ^ 2 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ hσ_pos.le (hUpper k) 2
  calc
    (1 + periodicFreqSq L k) ^ s₂ * σ k ^ 2
        ≤ (1 + periodicFreqSq L k) ^ s₂ *
            (C ^ 2 * ((1 + periodicFreqSq L k) ^ ((s₁ - s₂) / 2)) ^ 2) :=
          mul_le_mul_of_nonneg_left hσ2 (one_add_periodicFreqSq_rpow_pos L s₂ k).le
    _ = C ^ 2 * (1 + periodicFreqSq L k) ^ s₁ := by
        rw [← rpow_order_mul_sq (L := L) (s₁ := s₁) (s₂ := s₂) k]; ring

omit hL in
/-- Inverse Sobolev symbol bound `(1 + |ω_k|²)^s₁ * σ(k)⁻² ≤ c⁻² * (1 + |ω_k|²)^s₂`. -/
theorem inv_bound_of_symbol_bounds {s₁ s₂ : ℝ} (σ : (Fin d → ℤ) → ℝ)
    {c : ℝ} (hc : 0 < c)
    (hLower : ∀ k : Fin d → ℤ, c * (1 + periodicFreqSq L k) ^ ((s₁ - s₂) / 2) ≤ σ k)
    (k : Fin d → ℤ) :
    (1 + periodicFreqSq L k) ^ s₁ * ((σ k)⁻¹) ^ 2 ≤
      (c⁻¹) ^ 2 * (1 + periodicFreqSq L k) ^ s₂ := by
  have hσ_pos : 0 < σ k :=
    lt_of_lt_of_le (mul_pos hc (one_add_periodicFreqSq_rpow_pos L _ k)) (hLower k)
  have hinv_le : (σ k)⁻¹ ≤ c⁻¹ * ((1 + periodicFreqSq L k) ^ ((s₁ - s₂) / 2))⁻¹ := by
    rw [← mul_inv]; exact inv_anti₀ (mul_pos hc (one_add_periodicFreqSq_rpow_pos L _ k)) (hLower k)
  have hσ2 : ((σ k)⁻¹) ^ 2 ≤
      (c⁻¹) ^ 2 * (((1 + periodicFreqSq L k) ^ ((s₁ - s₂) / 2))⁻¹) ^ 2 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (inv_nonneg.mpr hσ_pos.le) hinv_le 2
  calc
    (1 + periodicFreqSq L k) ^ s₁ * ((σ k)⁻¹) ^ 2
        ≤ (1 + periodicFreqSq L k) ^ s₁ *
            ((c⁻¹) ^ 2 * (((1 + periodicFreqSq L k) ^ ((s₁ - s₂) / 2))⁻¹) ^ 2) :=
          mul_le_mul_of_nonneg_left hσ2 (one_add_periodicFreqSq_rpow_pos L s₁ k).le
    _ = (c⁻¹) ^ 2 * (1 + periodicFreqSq L k) ^ s₂ := by
        rw [← rpow_inv_order_mul_sq (L := L) (s₁ := s₁) (s₂ := s₂) k]; ring

variable (d L) in
/-- General positive even Fourier multiplier isomorphism
`PeriodicRealSobolev d L s₁ ≃L[ℝ] PeriodicRealSobolev d L s₂` for arbitrary real orders `s₁ s₂ : ℝ`
and even symbol `σ` bounded between `c * (1 + |ω_k|²)^((s₁ - s₂)/2)` and
`C * (1 + |ω_k|²)^((s₁ - s₂)/2)` (`0 < c`). -/
def periodicRealMultiplierCLE (s₁ s₂ : ℝ) (σ : (Fin d → ℤ) → ℝ)
    (hEven : ∀ k, σ (-k) = σ k) {c C : ℝ} (hc : 0 < c)
    (hLower : ∀ k, c * (1 + periodicFreqSq L k) ^ ((s₁ - s₂) / 2) ≤ σ k)
    (hUpper : ∀ k, σ k ≤ C * (1 + periodicFreqSq L k) ^ ((s₁ - s₂) / 2)) :
    PeriodicRealSobolev d L s₁ ≃L[ℝ] PeriodicRealSobolev d L s₂ :=
  have hσ_pos : ∀ k : Fin d → ℤ, 0 < σ k := fun k ↦
    lt_of_lt_of_le (mul_pos hc (one_add_periodicFreqSq_rpow_pos L _ k)) (hLower k)
  let fwdCLM : PeriodicRealSobolev d L s₁ →L[ℝ] PeriodicRealSobolev d L s₂ :=
    mkRealMultiplierCLM d L s₁ s₂ σ hEven C
      (nonneg_upper_of_symbol_bounds σ hc hLower hUpper)
      (fwd_bound_of_symbol_bounds σ hc hLower hUpper)
  let invCLM : PeriodicRealSobolev d L s₂ →L[ℝ] PeriodicRealSobolev d L s₁ :=
    mkRealMultiplierCLM d L s₂ s₁ (fun k ↦ (σ k)⁻¹) (fun k ↦ by simp [hEven k])
      c⁻¹ (inv_nonneg.mpr hc.le) (inv_bound_of_symbol_bounds σ hc hLower)
  { __ := fwdCLM
    invFun := invCLM
    left_inv := fun u ↦ PeriodicRealSobolev.ext
      (funext fun k ↦ by
        change (σ k)⁻¹ * (σ k * u.cosCoeff k) = u.cosCoeff k
        rw [← mul_assoc, inv_mul_cancel₀ (hσ_pos k).ne', one_mul])
      (funext fun k ↦ by
        change (σ k)⁻¹ * (σ k * u.sinCoeff k) = u.sinCoeff k
        rw [← mul_assoc, inv_mul_cancel₀ (hσ_pos k).ne', one_mul])
    right_inv := fun v ↦ PeriodicRealSobolev.ext
      (funext fun k ↦ by
        change σ k * ((σ k)⁻¹ * v.cosCoeff k) = v.cosCoeff k
        rw [← mul_assoc, mul_inv_cancel₀ (hσ_pos k).ne', one_mul])
      (funext fun k ↦ by
        change σ k * ((σ k)⁻¹ * v.sinCoeff k) = v.sinCoeff k
        rw [← mul_assoc, mul_inv_cancel₀ (hσ_pos k).ne', one_mul])
    continuous_toFun := fwdCLM.continuous
    continuous_invFun := invCLM.continuous }

@[simp]
theorem periodicRealMultiplierCLE_cosCoeff {s₁ s₂ : ℝ} (σ : (Fin d → ℤ) → ℝ)
    (hEven : ∀ k, σ (-k) = σ k) {c C : ℝ} (hc : 0 < c)
    (hLower : ∀ k, c * (1 + periodicFreqSq L k) ^ ((s₁ - s₂) / 2) ≤ σ k)
    (hUpper : ∀ k, σ k ≤ C * (1 + periodicFreqSq L k) ^ ((s₁ - s₂) / 2))
    (u : PeriodicRealSobolev d L s₁) (k : Fin d → ℤ) :
    (periodicRealMultiplierCLE d L s₁ s₂ σ hEven hc hLower hUpper u).cosCoeff k =
      σ k * u.cosCoeff k :=
  rfl

@[simp]
theorem periodicRealMultiplierCLE_sinCoeff {s₁ s₂ : ℝ} (σ : (Fin d → ℤ) → ℝ)
    (hEven : ∀ k, σ (-k) = σ k) {c C : ℝ} (hc : 0 < c)
    (hLower : ∀ k, c * (1 + periodicFreqSq L k) ^ ((s₁ - s₂) / 2) ≤ σ k)
    (hUpper : ∀ k, σ k ≤ C * (1 + periodicFreqSq L k) ^ ((s₁ - s₂) / 2))
    (u : PeriodicRealSobolev d L s₁) (k : Fin d → ℤ) :
    (periodicRealMultiplierCLE d L s₁ s₂ σ hEven hc hLower hUpper u).sinCoeff k =
      σ k * u.sinCoeff k :=
  rfl

@[simp]
theorem periodicRealMultiplierCLE_symm_cosCoeff {s₁ s₂ : ℝ} (σ : (Fin d → ℤ) → ℝ)
    (hEven : ∀ k, σ (-k) = σ k) {c C : ℝ} (hc : 0 < c)
    (hLower : ∀ k, c * (1 + periodicFreqSq L k) ^ ((s₁ - s₂) / 2) ≤ σ k)
    (hUpper : ∀ k, σ k ≤ C * (1 + periodicFreqSq L k) ^ ((s₁ - s₂) / 2))
    (v : PeriodicRealSobolev d L s₂) (k : Fin d → ℤ) :
    ((periodicRealMultiplierCLE d L s₁ s₂ σ hEven hc hLower hUpper).symm v).cosCoeff k =
      v.cosCoeff k / σ k := by
  change (σ k)⁻¹ * v.cosCoeff k = v.cosCoeff k / σ k
  rw [div_eq_inv_mul]

@[simp]
theorem periodicRealMultiplierCLE_symm_sinCoeff {s₁ s₂ : ℝ} (σ : (Fin d → ℤ) → ℝ)
    (hEven : ∀ k, σ (-k) = σ k) {c C : ℝ} (hc : 0 < c)
    (hLower : ∀ k, c * (1 + periodicFreqSq L k) ^ ((s₁ - s₂) / 2) ≤ σ k)
    (hUpper : ∀ k, σ k ≤ C * (1 + periodicFreqSq L k) ^ ((s₁ - s₂) / 2))
    (v : PeriodicRealSobolev d L s₂) (k : Fin d → ℤ) :
    ((periodicRealMultiplierCLE d L s₁ s₂ σ hEven hc hLower hUpper).symm v).sinCoeff k =
      v.sinCoeff k / σ k := by
  change (σ k)⁻¹ * v.sinCoeff k = v.sinCoeff k / σ k
  rw [div_eq_inv_mul]

/-- Modewise division formula `d̂(k) = ĝ(k) / σ(k)` for the inverse of
`periodicRealMultiplierCLE`. -/
@[simp]
theorem periodicRealMultiplierCLE_symm_complexCoeff {s₁ s₂ : ℝ} (σ : (Fin d → ℤ) → ℝ)
    (hEven : ∀ k, σ (-k) = σ k) {c C : ℝ} (hc : 0 < c)
    (hLower : ∀ k, c * (1 + periodicFreqSq L k) ^ ((s₁ - s₂) / 2) ≤ σ k)
    (hUpper : ∀ k, σ k ≤ C * (1 + periodicFreqSq L k) ^ ((s₁ - s₂) / 2))
    (v : PeriodicRealSobolev d L s₂) (k : Fin d → ℤ) :
    ((periodicRealMultiplierCLE d L s₁ s₂ σ hEven hc hLower hUpper).symm v).complexCoeff k =
      v.complexCoeff k / (σ k : ℂ) := by
  simp only [PeriodicRealSobolev.complexCoeff_def, periodicRealMultiplierCLE_symm_cosCoeff,
    periodicRealMultiplierCLE_symm_sinCoeff, Complex.ofReal_div]
  ring

/-- Operator norm bound `‖F u‖ ≤ C * ‖u‖` for `periodicRealMultiplierCLE`. -/
theorem norm_periodicRealMultiplierCLE_le {s₁ s₂ : ℝ} (σ : (Fin d → ℤ) → ℝ)
    (hEven : ∀ k, σ (-k) = σ k) {c C : ℝ} (hc : 0 < c)
    (hLower : ∀ k, c * (1 + periodicFreqSq L k) ^ ((s₁ - s₂) / 2) ≤ σ k)
    (hUpper : ∀ k, σ k ≤ C * (1 + periodicFreqSq L k) ^ ((s₁ - s₂) / 2))
    (u : PeriodicRealSobolev d L s₁) :
    ‖periodicRealMultiplierCLE d L s₁ s₂ σ hEven hc hLower hUpper u‖ ≤ C * ‖u‖ :=
  norm_mkRealMultiplierCLM_le s₁ s₂ σ hEven C
    (nonneg_upper_of_symbol_bounds σ hc hLower hUpper)
    (fwd_bound_of_symbol_bounds σ hc hLower hUpper) u

/-- Inverse operator norm bound `‖F⁻¹ v‖ ≤ c⁻¹ * ‖v‖` for `periodicRealMultiplierCLE`. -/
theorem norm_periodicRealMultiplierCLE_symm_le {s₁ s₂ : ℝ} (σ : (Fin d → ℤ) → ℝ)
    (hEven : ∀ k, σ (-k) = σ k) {c C : ℝ} (hc : 0 < c)
    (hLower : ∀ k, c * (1 + periodicFreqSq L k) ^ ((s₁ - s₂) / 2) ≤ σ k)
    (hUpper : ∀ k, σ k ≤ C * (1 + periodicFreqSq L k) ^ ((s₁ - s₂) / 2))
    (v : PeriodicRealSobolev d L s₂) :
    ‖(periodicRealMultiplierCLE d L s₁ s₂ σ hEven hc hLower hUpper).symm v‖ ≤ c⁻¹ * ‖v‖ :=
  norm_mkRealMultiplierCLM_le s₂ s₁ (fun k ↦ (σ k)⁻¹) (fun k ↦ by simp [hEven k]) c⁻¹
    (inv_nonneg.mpr hc.le) (inv_bound_of_symbol_bounds σ hc hLower) v

/-- Spectral preconditioning bound: if `F : H^{s₁}_per ≃L[ℝ] H^{s₂}_per` has symbol
`σ k ∈ [c (1 + |ω_k|²)^((s₁ - s₂)/2), C (1 + |ω_k|²)^((s₁ - s₂)/2)]`, then preconditioning `F`
by `(I - Δ)^{(-(s₁ - s₂)/2)}` yields a bounded automorphism `P : H^{s₁}_per ≃L[ℝ] H^{s₁}_per`
with `‖P u‖ ≤ C * ‖u‖` and `‖P.symm u‖ ≤ c⁻¹ * ‖u‖` (condition number `≤ C / c`). -/
theorem periodicRealPreconditioned_norm_le {s₁ s₂ : ℝ} (σ : (Fin d → ℤ) → ℝ)
    (hEven : ∀ k, σ (-k) = σ k) {c C : ℝ} (hc : 0 < c)
    (hLower : ∀ k, c * (1 + periodicFreqSq L k) ^ ((s₁ - s₂) / 2) ≤ σ k)
    (hUpper : ∀ k, σ k ≤ C * (1 + periodicFreqSq L k) ^ ((s₁ - s₂) / 2))
    (u : PeriodicRealSobolev d L s₁) :
    let F := periodicRealMultiplierCLE d L s₁ s₂ σ hEven hc hLower hUpper
    let Binv := periodicBesselEquiv d L s₂ (-(s₁ - s₂) / 2)
    ‖(Binv (F u)).copy (by ring : s₂ - 2 * (-(s₁ - s₂) / 2) = s₁)‖ ≤ C * ‖u‖ ∧
      ‖F.symm (Binv.symm (u.copy (by ring : s₁ = s₂ - 2 * (-(s₁ - s₂) / 2))))‖ ≤ c⁻¹ * ‖u‖ := by
  intro F Binv
  have hCopy : s₁ = s₂ - 2 * (-(s₁ - s₂) / 2) := by ring
  refine ⟨?_, ?_⟩
  · rw [PeriodicRealSobolev.norm_copy, Binv.norm_map]
    exact norm_periodicRealMultiplierCLE_le σ hEven hc hLower hUpper u
  · calc
      ‖F.symm (Binv.symm (u.copy hCopy))‖
          ≤ c⁻¹ * ‖Binv.symm (u.copy hCopy)‖ :=
            norm_periodicRealMultiplierCLE_symm_le σ hEven hc hLower hUpper _
      _ = c⁻¹ * ‖u‖ := by
          rw [Binv.symm.norm_map, PeriodicRealSobolev.norm_copy]

variable (d L) in
/-- Auxiliary unitary reduction `H^s_per([0, L]^d) ≃ₗᵢ[ℝ] H^0_per([0, L]^d)`. -/
def toL2Half (s : ℝ) : PeriodicRealSobolev d L s ≃ₗᵢ[ℝ] PeriodicRealSobolev d L 0 :=
  (periodicBesselEquiv d L s (s / 2)).trans
    (PeriodicRealSobolev.copyCLE d L (by ring : s - 2 * (s / 2) = 0))

variable (d L) in
/-- Continuous bilinear $L^2$ duality pairing between `PeriodicRealSobolev d L s` and
`PeriodicRealSobolev d L (-s)`:
`⟨u, v⟩_{H^s × H^{-s}} = L^d ∑_k (c_k(u) c_k(v) + s_k(u) s_k(v))`. -/
def periodicRealDualPairing (s : ℝ) :
    PeriodicRealSobolev d L s →L[ℝ] PeriodicRealSobolev d L (-s) →L[ℝ] ℝ :=
  (innerSL ℝ (E := PeriodicRealSobolev d L 0)).comp
    (toL2Half d L s).toLinearIsometry.toContinuousLinearMap |>.flip.comp
    (toL2Half d L (-s)).toLinearIsometry.toContinuousLinearMap |>.flip

/-- Series representation of `periodicRealDualPairing`. -/
theorem hasSum_periodicRealDualPairing (s : ℝ)
    (u : PeriodicRealSobolev d L s) (v : PeriodicRealSobolev d L (-s)) :
    HasSum (fun k : Fin d → ℤ ↦
        L ^ d * (u.cosCoeff k * v.cosCoeff k + u.sinCoeff k * v.sinCoeff k))
      (periodicRealDualPairing d L s u v) := by
  have hval : periodicRealDualPairing d L s u v =
      ⟪toL2Half d L s u, toL2Half d L (-s) v⟫_ℝ := by
    simp [periodicRealDualPairing]
  rw [hval]
  refine (PeriodicRealSobolev.hasSum_inner (toL2Half d L s u) (toL2Half d L (-s) v)).congr_fun
    fun k ↦ ?_
  have hpos : 0 < 1 + periodicFreqSq L k :=
    lt_of_lt_of_le zero_lt_one (one_le_one_add_periodicFreqSq L k)
  have hs : (1 + periodicFreqSq L k) ^ (s / 2) * (1 + periodicFreqSq L k) ^ (-s / 2) = 1 := by
    rw [← Real.rpow_add hpos, show s / 2 + -s / 2 = 0 by ring, Real.rpow_zero]
  simp only [toL2Half, LinearIsometryEquiv.trans_apply, PeriodicRealSobolev.copyCLE_cosCoeff,
    PeriodicRealSobolev.copyCLE_sinCoeff, periodicBesselEquiv_cosCoeff,
    periodicBesselEquiv_sinCoeff, Real.rpow_zero, mul_one]
  calc
    L ^ d * (u.cosCoeff k * v.cosCoeff k + u.sinCoeff k * v.sinCoeff k)
        = L ^ d * ((1 + periodicFreqSq L k) ^ (s / 2) * (1 + periodicFreqSq L k) ^ (-s / 2)) *
            (u.cosCoeff k * v.cosCoeff k + u.sinCoeff k * v.sinCoeff k) := by rw [hs, mul_one]
    _ = L ^ d * (((1 + periodicFreqSq L k) ^ (s / 2) * u.cosCoeff k) *
            ((1 + periodicFreqSq L k) ^ (-s / 2) * v.cosCoeff k) +
          ((1 + periodicFreqSq L k) ^ (s / 2) * u.sinCoeff k) *
            ((1 + periodicFreqSq L k) ^ (-s / 2) * v.sinCoeff k)) := by ring

/-- Infinite series formula for `periodicRealDualPairing`. -/
theorem periodicRealDualPairing_eq_tsum (s : ℝ)
    (u : PeriodicRealSobolev d L s) (v : PeriodicRealSobolev d L (-s)) :
    periodicRealDualPairing d L s u v = ∑' k : Fin d → ℤ,
      L ^ d * (u.cosCoeff k * v.cosCoeff k + u.sinCoeff k * v.sinCoeff k) :=
  (hasSum_periodicRealDualPairing s u v).tsum_eq.symm

/-- Cauchy–Schwarz bound `|⟨u, v⟩_{H^s × H^{-s}}| ≤ ‖u‖_{H^s} * ‖v‖_{H^{-s}}`. -/
theorem abs_periodicRealDualPairing_le (s : ℝ)
    (u : PeriodicRealSobolev d L s) (v : PeriodicRealSobolev d L (-s)) :
    |periodicRealDualPairing d L s u v| ≤ ‖u‖ * ‖v‖ := by
  have hval : periodicRealDualPairing d L s u v =
      ⟪toL2Half d L s u, toL2Half d L (-s) v⟫_ℝ := by
    simp [periodicRealDualPairing]
  rw [hval, ← (toL2Half d L s).norm_map u, ← (toL2Half d L (-s)).norm_map v]
  exact abs_real_inner_le_norm (toL2Half d L s u) (toL2Half d L (-s) v)

/-- Exact Riesz–Bessel pairing identity: pairing `u ∈ H^s` against `(I - Δ)^s w ∈ H^{-s}` under
`periodicRealDualPairing d L s` reproduces the `H^s` Hilbert inner product `⟪u, w⟫_ℝ`. -/
theorem periodicRealDualPairing_besselEquiv_self (s : ℝ) (u w : PeriodicRealSobolev d L s) :
    periodicRealDualPairing d L s u
      ((periodicBesselEquiv d L s s w).copy (by ring : s - 2 * s = -s)) = ⟪u, w⟫_ℝ := by
  refine (hasSum_periodicRealDualPairing s u
    ((periodicBesselEquiv d L s s w).copy (by ring : s - 2 * s = -s))).unique ?_
  refine (PeriodicRealSobolev.hasSum_inner u w).congr_fun fun k ↦ ?_
  simp only [PeriodicRealSobolev.copy_cosCoeff, PeriodicRealSobolev.copy_sinCoeff,
    periodicBesselEquiv_cosCoeff, periodicBesselEquiv_sinCoeff]
  ring

variable (d L) in
/-- Canonical Riesz–Bessel duality isomorphism `(I - Δ)^s : H^s_per ≃L[ℝ] H^{-s}_per`. -/
def periodicBesselDualEquiv (s : ℝ) :
    PeriodicRealSobolev d L s ≃L[ℝ] PeriodicRealSobolev d L (-s) :=
  ((periodicBesselEquiv d L s s).trans
    (PeriodicRealSobolev.copyCLE d L (by ring : s - 2 * s = -s))).toContinuousLinearEquiv

@[simp]
theorem periodicBesselDualEquiv_cosCoeff (s : ℝ) (u : PeriodicRealSobolev d L s) (k : Fin d → ℤ) :
    (periodicBesselDualEquiv d L s u).cosCoeff k = (1 + periodicFreqSq L k) ^ s * u.cosCoeff k := by
  simp [periodicBesselDualEquiv]

@[simp]
theorem periodicBesselDualEquiv_sinCoeff (s : ℝ) (u : PeriodicRealSobolev d L s) (k : Fin d → ℤ) :
    (periodicBesselDualEquiv d L s u).sinCoeff k = (1 + periodicFreqSq L k) ^ s * u.sinCoeff k := by
  simp [periodicBesselDualEquiv]

@[simp]
theorem periodicBesselDualEquiv_symm_cosCoeff (s : ℝ)
    (v : PeriodicRealSobolev d L (-s)) (k : Fin d → ℤ) :
    ((periodicBesselDualEquiv d L s).symm v).cosCoeff k =
      (1 + periodicFreqSq L k) ^ (-s) * v.cosCoeff k := by
  simp [periodicBesselDualEquiv]

@[simp]
theorem periodicBesselDualEquiv_symm_sinCoeff (s : ℝ)
    (v : PeriodicRealSobolev d L (-s)) (k : Fin d → ℤ) :
    ((periodicBesselDualEquiv d L s).symm v).sinCoeff k =
      (1 + periodicFreqSq L k) ^ (-s) * v.sinCoeff k := by
  simp [periodicBesselDualEquiv]

/-- Symmetry of the Bessel duality map under `periodicRealDualPairing`. -/
theorem periodicRealDualPairing_besselDualEquiv_symm (s : ℝ)
    (u w : PeriodicRealSobolev d L s) :
    periodicRealDualPairing d L s u (periodicBesselDualEquiv d L s w) =
      periodicRealDualPairing d L s w (periodicBesselDualEquiv d L s u) := by
  change periodicRealDualPairing d L s u ((periodicBesselEquiv d L s s w).copy (by ring)) =
    periodicRealDualPairing d L s w ((periodicBesselEquiv d L s s u).copy (by ring))
  rw [periodicRealDualPairing_besselEquiv_self, periodicRealDualPairing_besselEquiv_self,
    real_inner_comm]

/-- Coercivity identity `⟨u, (I - Δ)^s u⟩_{H^s × H^{-s}} = ‖u‖_{H^s}²`. -/
theorem periodicRealDualPairing_besselDualEquiv_self (s : ℝ) (u : PeriodicRealSobolev d L s) :
    periodicRealDualPairing d L s u (periodicBesselDualEquiv d L s u) = ‖u‖ ^ 2 := by
  change periodicRealDualPairing d L s u ((periodicBesselEquiv d L s s u).copy (by ring)) = ‖u‖ ^ 2
  rw [periodicRealDualPairing_besselEquiv_self, real_inner_self_eq_norm_sq]

variable (d L) in
/-- Band-limited Fourier spectral truncation operator `P_{\le K} : H^s_per →L[ℝ] H^s_per`,
retaining wavevectors `k` with `periodicFreqSq L k ≤ K ^ 2` (`|ω_k| ≤ K` when `L = 2π`). -/
def periodicRealFreqTrunc (s K : ℝ) :
    PeriodicRealSobolev d L s →L[ℝ] PeriodicRealSobolev d L s :=
  mkRealMultiplierCLM d L s s (fun k ↦ if periodicFreqSq L k ≤ K ^ 2 then 1 else 0)
    (fun k ↦ by simp [periodicFreqSq_neg]) 1 zero_le_one fun k ↦ by
    by_cases hk : periodicFreqSq L k ≤ K ^ 2
    · simp [hk]
    · simp only [hk, ↓reduceIte, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        mul_zero, one_pow, one_mul]
      exact (one_add_periodicFreqSq_rpow_pos L s k).le

@[simp]
theorem periodicRealFreqTrunc_cosCoeff (s K : ℝ)
    (u : PeriodicRealSobolev d L s) (k : Fin d → ℤ) :
    (periodicRealFreqTrunc d L s K u).cosCoeff k =
      if periodicFreqSq L k ≤ K ^ 2 then u.cosCoeff k else 0 := by
  by_cases hk : periodicFreqSq L k ≤ K ^ 2 <;>
    simp [periodicRealFreqTrunc, hk]

@[simp]
theorem periodicRealFreqTrunc_sinCoeff (s K : ℝ)
    (u : PeriodicRealSobolev d L s) (k : Fin d → ℤ) :
    (periodicRealFreqTrunc d L s K u).sinCoeff k =
      if periodicFreqSq L k ≤ K ^ 2 then u.sinCoeff k else 0 := by
  by_cases hk : periodicFreqSq L k ≤ K ^ 2 <;>
    simp [periodicRealFreqTrunc, hk]

@[simp]
theorem periodicRealFreqTrunc_complexCoeff (s K : ℝ)
    (u : PeriodicRealSobolev d L s) (k : Fin d → ℤ) :
    (periodicRealFreqTrunc d L s K u).complexCoeff k =
      if periodicFreqSq L k ≤ K ^ 2 then u.complexCoeff k else 0 := by
  by_cases hk : periodicFreqSq L k ≤ K ^ 2 <;>
    simp [PeriodicRealSobolev.complexCoeff_def, hk]

/-- Spectral truncation tail error bound: for any `s₁ ≤ s₂`, `K : ℝ`, and
`u ∈ PeriodicRealSobolev d L s₂`, the high-frequency truncation residual in `H^{s₁}_per` satisfies
`‖u - P_{\le K} u‖_{H^{s₁}} ≤ (1 + K²) ^ ((s₁ - s₂) / 2) * ‖u‖_{H^{s₂}}`. -/
theorem norm_sub_periodicRealFreqTrunc_le {s₁ s₂ : ℝ} (h : s₁ ≤ s₂) (K : ℝ)
    (u : PeriodicRealSobolev d L s₂) :
    ‖PeriodicRealSobolev.toLower h u -
        periodicRealFreqTrunc d L s₁ K (PeriodicRealSobolev.toLower h u)‖ ≤
      (1 + K ^ 2) ^ ((s₁ - s₂) / 2) * ‖u‖ := by
  set u₁ := PeriodicRealSobolev.toLower h u
  set err := u₁ - periodicRealFreqTrunc d L s₁ K u₁
  have hsub : err = u₁ - periodicRealFreqTrunc d L s₁ K u₁ := rfl
  have hc_sq (k : Fin d → ℤ) :
      err.cosCoeff k ^ 2 = (if periodicFreqSq L k ≤ K ^ 2 then 0 else 1) * u.cosCoeff k ^ 2 := by
    rw [hsub, PeriodicRealSobolev.sub_cosCoeff, periodicRealFreqTrunc_cosCoeff,
      PeriodicRealSobolev.toLower_cosCoeff]
    split_ifs <;> ring
  have hs_sq (k : Fin d → ℤ) :
      err.sinCoeff k ^ 2 = (if periodicFreqSq L k ≤ K ^ 2 then 0 else 1) * u.sinCoeff k ^ 2 := by
    rw [hsub, PeriodicRealSobolev.sub_sinCoeff, periodicRealFreqTrunc_sinCoeff,
      PeriodicRealSobolev.toLower_sinCoeff]
    split_ifs <;> ring
  have hKpos : 0 < 1 + K ^ 2 := by positivity
  have hCnonneg : 0 ≤ (1 + K ^ 2) ^ ((s₁ - s₂) / 2) := Real.rpow_nonneg hKpos.le _
  have hsq : ‖err‖ ^ 2 ≤ ((1 + K ^ 2) ^ ((s₁ - s₂) / 2) * ‖u‖) ^ 2 := by
    rw [mul_pow]
    refine hasSum_le (fun k ↦ ?_) (PeriodicRealSobolev.hasSum_norm_sq err)
      ((PeriodicRealSobolev.hasSum_norm_sq u).mul_left (((1 + K ^ 2) ^ ((s₁ - s₂) / 2)) ^ 2))
    rw [hc_sq k, hs_sq k]
    have hw₂ : 0 ≤ L ^ d * (1 + periodicFreqSq L k) ^ s₂ * (u.cosCoeff k ^ 2 + u.sinCoeff k ^ 2) :=
      mul_nonneg (mul_nonneg (pow_nonneg hL.out.le d) (one_add_periodicFreqSq_rpow_pos L s₂ k).le)
        (by positivity)
    by_cases hk : periodicFreqSq L k ≤ K ^ 2
    · simp only [hk, ↓reduceIte, zero_mul, add_zero, mul_zero]
      exact mul_nonneg (sq_nonneg _) hw₂
    · simp only [hk, ↓reduceIte, one_mul]
      have hrpow_le : (1 + periodicFreqSq L k) ^ (s₁ - s₂) ≤ (1 + K ^ 2) ^ (s₁ - s₂) :=
        Real.rpow_le_rpow_of_nonpos hKpos (by linarith [not_le.mp hk]) (sub_nonpos.mpr h)
      have hCsq : ((1 + K ^ 2) ^ ((s₁ - s₂) / 2)) ^ 2 = (1 + K ^ 2) ^ (s₁ - s₂) := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hKpos.le]; congr 1; ring
      have hwpos : 0 < 1 + periodicFreqSq L k :=
        lt_of_lt_of_le zero_lt_one (one_le_one_add_periodicFreqSq L k)
      have hwsplit : (1 + periodicFreqSq L k) ^ s₁ =
          (1 + periodicFreqSq L k) ^ (s₁ - s₂) * (1 + periodicFreqSq L k) ^ s₂ := by
        rw [← Real.rpow_add hwpos]; congr 1; ring
      calc
        L ^ d * (1 + periodicFreqSq L k) ^ s₁ * (u.cosCoeff k ^ 2 + u.sinCoeff k ^ 2)
            = (1 + periodicFreqSq L k) ^ (s₁ - s₂) *
                (L ^ d * (1 + periodicFreqSq L k) ^ s₂ *
                  (u.cosCoeff k ^ 2 + u.sinCoeff k ^ 2)) := by rw [hwsplit]; ring
        _ ≤ (1 + K ^ 2) ^ (s₁ - s₂) *
              (L ^ d * (1 + periodicFreqSq L k) ^ s₂ *
                (u.cosCoeff k ^ 2 + u.sinCoeff k ^ 2)) :=
            mul_le_mul_of_nonneg_right hrpow_le hw₂
        _ = ((1 + K ^ 2) ^ ((s₁ - s₂) / 2)) ^ 2 *
              (L ^ d * (1 + periodicFreqSq L k) ^ s₂ *
                (u.cosCoeff k ^ 2 + u.sinCoeff k ^ 2)) := by rw [hCsq]
  nlinarith [norm_nonneg err, mul_nonneg hCnonneg (norm_nonneg u)]

/-- Exact `O(K^{-2s})` $L^2$-truncation error bound for the Sobolev inverse mirror map
`(I - Δ)^{-s} : L²_per → H^{2s}_per` (`0 ≤ s`). -/
theorem norm_sub_periodicRealFreqTrunc_besselInv_le {s : ℝ} (hs : 0 ≤ s) (K : ℝ)
    (g : PeriodicRealSobolev d L 0) :
    let u := (periodicBesselEquiv d L (2 * s) s).symm (g.copy (by ring))
    let uL2 := PeriodicRealSobolev.toLower (by linarith : 0 ≤ 2 * s) u
    ‖uL2 - periodicRealFreqTrunc d L 0 K uL2‖ ≤ (1 + K ^ 2) ^ (-s) * ‖g‖ := by
  intro u uL2
  have h1 := norm_sub_periodicRealFreqTrunc_le (by linarith : (0 : ℝ) ≤ 2 * s) K u
  have hexp : ((0 : ℝ) - 2 * s) / 2 = -s := by ring
  have hnorm_u : ‖u‖ = ‖g‖ := by
    simp [u, (periodicBesselEquiv d L (2 * s) s).symm.norm_map]
  rwa [hexp, hnorm_u] at h1

/-- Explicit Fourier synthesis reconstruction of `(I - Δ)^{-s} v` in $L^2([0, L]^d)$ for `0 ≤ s`:
the $L^2([0, L]^d)$ image of `(periodicBesselDualEquiv d L s).symm v` is synthesized directly from
the modewise divided Fourier coefficients `(1 + |ω_k|²)^{-s} c_k(v)` and
`(1 + |ω_k|²)^{-s} s_k(v)`. -/
theorem periodicBesselDualEquiv_symm_toL2 {s : ℝ} (hs : 0 ≤ s)
    (v : PeriodicRealSobolev d L (-s)) :
    let w := PeriodicRealSobolev.toLower hs ((periodicBesselDualEquiv d L s).symm v)
    have hSum : Summable fun k : Fin d → ℤ ↦
        ((1 + periodicFreqSq L k) ^ (-s) * v.cosCoeff k) ^ 2 +
          ((1 + periodicFreqSq L k) ^ (-s) * v.sinCoeff k) ^ 2 := by
      refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_)
        v.summable_weighted_sq
      have hpos : 0 < 1 + periodicFreqSq L k :=
        lt_of_lt_of_le zero_lt_one (one_le_one_add_periodicFreqSq L k)
      have hle : (1 + periodicFreqSq L k) ^ (-s) ≤ 1 := by
        simpa only [Real.one_rpow] using
          Real.rpow_le_rpow_of_nonpos zero_lt_one (one_le_one_add_periodicFreqSq L k)
            (neg_nonpos.mpr hs)
      have hsq : ((1 + periodicFreqSq L k) ^ (-s)) ^ 2 ≤ (1 + periodicFreqSq L k) ^ (-s) := by
        nlinarith [Real.rpow_nonneg hpos.le (-s), hle]
      calc
        ((1 + periodicFreqSq L k) ^ (-s) * v.cosCoeff k) ^ 2 +
            ((1 + periodicFreqSq L k) ^ (-s) * v.sinCoeff k) ^ 2
            = ((1 + periodicFreqSq L k) ^ (-s)) ^ 2 * (v.cosCoeff k ^ 2 + v.sinCoeff k ^ 2) := by
              ring
        _ ≤ (1 + periodicFreqSq L k) ^ (-s) * (v.cosCoeff k ^ 2 + v.sinCoeff k ^ 2) :=
            mul_le_mul_of_nonneg_right hsq (by positivity)
    PeriodicRealSobolev.toL2CLE d L w =
      ofRealFourierCoeffs hL.out
        (fun k ↦ (1 + periodicFreqSq L k) ^ (-s) * v.cosCoeff k)
        (fun k ↦ (1 + periodicFreqSq L k) ^ (-s) * v.sinCoeff k) hSum := by
  intro w hSum
  have hEven : ∀ k : Fin d → ℤ,
      (fun j ↦ (1 + periodicFreqSq L j) ^ (-s) * v.cosCoeff j) (-k) =
        (1 + periodicFreqSq L k) ^ (-s) * v.cosCoeff k := fun k ↦ by
    simp [periodicFreqSq_neg, v.cosCoeff_neg k]
  have hOdd : ∀ k : Fin d → ℤ,
      (fun j ↦ (1 + periodicFreqSq L j) ^ (-s) * v.sinCoeff j) (-k) =
        -((1 + periodicFreqSq L k) ^ (-s) * v.sinCoeff k) := fun k ↦ by
    simp [periodicFreqSq_neg, v.sinCoeff_neg k]
  refine eq_of_torusCoeff_eq_periodic hL.out (fun k ↦ ?_) (fun k ↦ ?_)
  · rw [PeriodicRealSobolev.toL2CLE_cosCoeff,
      torusCosCoeff_ofRealFourierCoeffs hL.out _ _ hEven hOdd hSum k]
    simp [w]
  · rw [PeriodicRealSobolev.toL2CLE_sinCoeff,
      torusSinCoeff_ofRealFourierCoeffs hL.out _ _ hEven hOdd hSum k]
    simp [w]

omit hL in
/-- On the `[0, 2π]^d` torus (`L = 2 * Real.pi`), the squared periodic angular wavenumber
`periodicFreqSq (2 * Real.pi) k` reduces to `∑ j : Fin d, (k j : ℝ) ^ 2`. -/
theorem periodicFreqSq_two_pi (k : Fin d → ℤ) :
    periodicFreqSq (2 * Real.pi) k = ∑ j : Fin d, (k j : ℝ) ^ 2 := by
  simp only [periodicFreqSq_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hpi : (2 * Real.pi * (k j : ℝ) / (2 * Real.pi)) = (k j : ℝ) := by
    field_simp [Real.pi_ne_zero]
  rw [hpi]

omit hL in
/-- Nonzero constant periodic field in `PeriodicRealSobolev d L s` supported on wavevector `0`. -/
def periodicConstant (d : ℕ) (L s c : ℝ) : PeriodicRealSobolev d L s where
  cosCoeff k := if k = 0 then c else 0
  sinCoeff _ := 0
  mem := by
    refine ⟨fun k ↦ by simp, fun _ ↦ neg_zero.symm, ?_⟩
    refine summable_of_ne_finset_zero (s := ({0} : Finset (Fin d → ℤ))) fun k hk ↦ ?_
    rw [Finset.mem_singleton] at hk
    simp [hk]

omit hL in
@[simp]
theorem periodicConstant_cosCoeff (d : ℕ) (L s c : ℝ) (k : Fin d → ℤ) :
    (periodicConstant d L s c).cosCoeff k = if k = 0 then c else 0 :=
  rfl

omit hL in
@[simp]
theorem periodicConstant_sinCoeff (d : ℕ) (L s c : ℝ) (k : Fin d → ℤ) :
    (periodicConstant d L s c).sinCoeff k = 0 :=
  rfl

omit hL in
/-- `periodicConstant d L s c` is nonzero in `PeriodicRealSobolev d L s` whenever `c ≠ 0`. -/
theorem periodicConstant_ne_zero (d : ℕ) (L s : ℝ) {c : ℝ} (hc : c ≠ 0) :
    periodicConstant d L s c ≠ 0 := by
  intro h
  have h0 := congrArg (fun u : PeriodicRealSobolev d L s ↦ u.cosCoeff 0) h
  simp only [periodicConstant_cosCoeff, ↓reduceIte, PeriodicRealSobolev.zero_cosCoeff] at h0
  exact hc h0

end MultipliersAndDuality

end UnitAddTorus
