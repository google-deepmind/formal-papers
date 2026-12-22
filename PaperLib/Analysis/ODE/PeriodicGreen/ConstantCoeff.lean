module

public import PaperLib.Analysis.ODE.PeriodicGreen.Basic

import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Undamped Constant-Coefficient Periodic Green's Function and Sharpness

This module evaluates the periodic propagator, Floquet resolvent, canonical periodic Green's kernel
`ODE.periodicGreen`, time-derivative kernel `ODE.periodicGreenDt`, exact extrema
`ODE.periodicGreenMin`, `ODE.periodicGreenMax`, `ODE.periodicGreenDtMax`, and positive periodic
cone constants `ODE.periodicConeSigma`, `ODE.periodicConeDelta` in closed trigonometric form for the
undamped constant-coefficient operator `u ↦ u'' + ξ² u` (`p = 0`, `l = fun _ ↦ ξ ^ 2`), together
with sharpness witnesses at `ξ = π / ω` and `ξ = 2π / ω`.

## Main declarations

- `ODE.constCosineGreen`, `ODE.constCosineGreen_def`, `ODE.constCosineGreen_of_le`,
  `ODE.constCosineGreen_of_lt`, `ODE.constCosineGreen_eq_cos_abs`, `ODE.constCosineGreen_pos`:
  closed-form cosine Green's kernel and strict positivity on `[0, ω] × [0, ω]` for
  `0 < ξ < π / ω`.
- `ODE.linearPropagator_secondOrderCompanionCLM_const_zero`, `ODE.constZeroResolventCLM`,
  `ODE.one_sub_dysonSeriesLeft_mul_constZeroResolventCLM`,
  `ODE.constZeroResolventCLM_mul_one_sub_dysonSeriesLeft`,
  `ODE.isPeriodicNonresonant_const_zero_of_sin_ne_zero`,
  `ODE.not_isPeriodicNonresonant_const_zero_of_sin_eq_zero`,
  `ODE.isPeriodicNonresonant_const_zero_iff_sin_ne_zero`, `ODE.periodicGreenLower_const_zero`,
  `ODE.periodicGreenUpper_const_zero`, `ODE.periodicGreen_const_zero`,
  `ODE.periodicGreenDtLower_const_zero`, `ODE.periodicGreenDtUpper_const_zero`,
  `ODE.periodicGreenDt_const_zero`: explicit propagator, monodromy resolvent `(1 - Ψ(ω))⁻¹`,
  exact nonresonance criterion `Real.sin (ξ * ω / 2) ≠ 0`, and identification of
  `ODE.periodicGreen` with `ODE.constCosineGreen`.
- `ODE.isPeriodicNonresonant_const_zero`, `ODE.isPositivePeriodicGreen_const_zero`,
  `ODE.periodicGreenMin_const_zero`, `ODE.periodicGreenMax_const_zero`,
  `ODE.periodicGreenDtMax_const_zero`, `ODE.periodicConeSigma_const_zero`,
  `ODE.periodicConeDelta_const_zero`, `ODE.isPositivePeriodicGreen_const_of_lt`,
  `ODE.periodicGreenMin_const_of_lt`, `ODE.periodicGreenMax_const_of_lt`,
  `ODE.periodicGreenDtMax_const_of_lt`, `ODE.periodicConeSigma_const_of_lt`,
  `ODE.periodicConeDelta_const_of_lt`: exact kernel extrema and cone constants for
  `0 < ξ < π / ω` (and `0 < c < (π / ω)²`).
- `ODE.not_isPositivePeriodicGreen_const_zero_pi_div`,
  `ODE.periodicGreen_const_zero_diag_neg_and_shift_pos`,
  `ODE.not_isPeriodicNonresonant_const_zero_two_pi_div`,
  `ODE.not_isPeriodicNonresonant_const_zero_two_mul_pi_div`: sharpness witnesses at `ξ = π / ω`,
  sign change on `(π / ω, 2π / ω)`, and periodic resonances at `ξ = 2kπ / ω` (`1 ≤ k`).

## References

* Xiaoxiao Cui, Yonghui Xia, *Second-order differential equation with indefinite and repulsive
  singularities*, arXiv:2204.03908 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section
noncomputable section

open Set

namespace ODE

/-! ### 1. Closed-Form Cosine Green's Function -/

section CosineGreen

/-- Closed-form `ω`-periodic cosine Green's kernel for the undamped constant-coefficient equation
`u''(t) + ξ² u(t) = h(t)`. -/
def constCosineGreen (ω ξ t s : ℝ) : ℝ :=
  if s ≤ t then Real.cos (ξ * (t - s - ω / 2)) / (2 * ξ * Real.sin (ξ * ω / 2))
  else Real.cos (ξ * (t - s + ω / 2)) / (2 * ξ * Real.sin (ξ * ω / 2))

/-- Defining formula for `ODE.constCosineGreen`. -/
theorem constCosineGreen_def (ω ξ t s : ℝ) :
    constCosineGreen ω ξ t s =
      if s ≤ t then Real.cos (ξ * (t - s - ω / 2)) / (2 * ξ * Real.sin (ξ * ω / 2))
      else Real.cos (ξ * (t - s + ω / 2)) / (2 * ξ * Real.sin (ξ * ω / 2)) := rfl

@[simp, grind =]
theorem constCosineGreen_of_le {ω ξ t s : ℝ} (h : s ≤ t) :
    constCosineGreen ω ξ t s = Real.cos (ξ * (t - s - ω / 2)) / (2 * ξ * Real.sin (ξ * ω / 2)) := by
  simp [constCosineGreen_def, h]

@[simp, grind =]
theorem constCosineGreen_of_lt {ω ξ t s : ℝ} (h : t < s) :
    constCosineGreen ω ξ t s = Real.cos (ξ * (t - s + ω / 2)) / (2 * ξ * Real.sin (ξ * ω / 2)) := by
  simp [constCosineGreen_def, not_le.mpr h]

/-- Unified absolute-value representation of `ODE.constCosineGreen ω ξ t s` valid for all
`t, s : ℝ`. -/
theorem constCosineGreen_eq_cos_abs (ω ξ t s : ℝ) :
    constCosineGreen ω ξ t s =
      Real.cos (ξ * (ω / 2 - |t - s|)) / (2 * ξ * Real.sin (ξ * ω / 2)) := by
  rcases le_or_gt s t with hst | hts
  · rw [constCosineGreen_of_le hst, abs_of_nonneg (sub_nonneg.mpr hst),
      show ξ * (t - s - ω / 2) = -(ξ * (ω / 2 - (t - s))) by ring, Real.cos_neg]
  · rw [constCosineGreen_of_lt hts, abs_of_neg (sub_neg.mpr hts),
      show ξ * (t - s + ω / 2) = ξ * (ω / 2 - -(t - s)) by ring]

/-- Strict positivity of `ODE.constCosineGreen ω ξ t s` on `[0, ω] × [0, ω]` when `0 < ω`,
`0 < ξ`, and `ξ < π / ω`. -/
theorem constCosineGreen_pos {ω ξ t s : ℝ} (hω : 0 < ω) (hξ : 0 < ξ) (hξω : ξ < Real.pi / ω)
    (ht : t ∈ Icc 0 ω) (hs : s ∈ Icc 0 ω) :
    0 < constCosineGreen ω ξ t s := by
  have hξω_mul : ξ * ω < Real.pi := (lt_div_iff₀ hω).mp hξω
  have hsin : 0 < Real.sin (ξ * ω / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  have habs : |t - s| ≤ ω := abs_le.mpr ⟨by linarith [ht.1, hs.2], by linarith [ht.2, hs.1]⟩
  have habs_nn : 0 ≤ |t - s| := abs_nonneg _
  have harg_le : |ξ * (ω / 2 - |t - s|)| ≤ ξ * ω / 2 := by
    rw [abs_mul, abs_of_pos hξ]
    have hmid : abs (ω / 2 - |t - s|) ≤ ω / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
    calc ξ * abs (ω / 2 - |t - s|) ≤ ξ * (ω / 2) := mul_le_mul_of_nonneg_left hmid hξ.le
      _ = ξ * ω / 2 := by ring
  have harg_lt : |ξ * (ω / 2 - |t - s|)| < Real.pi / 2 :=
    harg_le.trans_lt (by linarith)
  have hcos : 0 < Real.cos (ξ * (ω / 2 - |t - s|)) :=
    Real.cos_pos_of_mem_Ioo ⟨(abs_lt.mp harg_lt).1, (abs_lt.mp harg_lt).2⟩
  rw [constCosineGreen_eq_cos_abs]
  exact div_pos hcos (by positivity)

end CosineGreen

/-! ### 2. Propagator and Monodromy Resolvent Identification -/

section PropagatorAndResolvent

/-- Explicit trigonometric action of the linear propagator of
`ODE.secondOrderCompanionCLM 0 (fun _ ↦ ξ ^ 2)` for `0 < ξ`. -/
theorem linearPropagator_secondOrderCompanionCLM_const_zero {ξ : ℝ} (hξ : 0 < ξ)
    (t s a b : ℝ) :
    TauCeti.linearPropagator (secondOrderCompanionCLM 0 (fun _ ↦ ξ ^ 2)) t s (a, b) =
      (a * Real.cos (ξ * (t - s)) + (b / ξ) * Real.sin (ξ * (t - s)),
        -a * ξ * Real.sin (ξ * (t - s)) + b * Real.cos (ξ * (t - s))) := by
  set M₀ := secondOrderCompanionCLM 0 (fun _ ↦ ξ ^ 2)
  have hM₀ : Continuous M₀ := continuous_secondOrderCompanionCLM continuous_const continuous_const
  let w₁ : ℝ → ℝ := fun τ ↦ a * Real.cos (ξ * (τ - s)) + (b / ξ) * Real.sin (ξ * (τ - s))
  let w₂ : ℝ → ℝ := fun τ ↦ -a * ξ * Real.sin (ξ * (τ - s)) + b * Real.cos (ξ * (τ - s))
  let w : ℝ → ℝ × ℝ := fun τ ↦ (w₁ τ, w₂ τ)
  have hw : ∀ τ : ℝ, HasDerivAt w (M₀ τ (w τ)) τ := fun τ ↦ by
    have hθ : HasDerivAt (fun r : ℝ ↦ ξ * (r - s)) ξ τ := by
      simpa only [mul_one] using ((hasDerivAt_id' τ).sub_const s).const_mul ξ
    have hsin : HasDerivAt (fun r : ℝ ↦ Real.sin (ξ * (r - s))) (Real.cos (ξ * (τ - s)) * ξ) τ :=
      hθ.sin
    have hcos : HasDerivAt (fun r : ℝ ↦ Real.cos (ξ * (r - s))) (-Real.sin (ξ * (τ - s)) * ξ) τ :=
      hθ.cos
    have hd1 : HasDerivAt w₁ (w₂ τ) τ :=
      ((hcos.const_mul a).add (hsin.const_mul (b / ξ))).congr_deriv
        (by dsimp [w₂]; field_simp [hξ.ne'])
    have hd2 : HasDerivAt w₂ (-0 * w₂ τ - ξ ^ 2 * w₁ τ) τ :=
      ((hsin.const_mul (-a * ξ)).add (hcos.const_mul b)).congr_deriv
        (by dsimp [w₁, w₂]; field_simp [hξ.ne']; ring)
    simpa only [w, M₀, secondOrderCompanionCLM_apply, Pi.zero_apply] using hd1.prodMk hd2
  have heq := TauCeti.eq_linearPropagator_apply hM₀ hw t s
  have hws : w s = (a, b) := by simp [w, w₁, w₂]
  rw [hws] at heq
  exact heq.symm

/-- Explicit monodromy resolvent `(1 - Ψ(ω))⁻¹` on `ℝ × ℝ` for the undamped constant-coefficient
companion system `M₀ = secondOrderCompanionCLM 0 (fun _ ↦ ξ ^ 2)`. -/
def constZeroResolventCLM (ω ξ : ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦
        ((1 / 2) * x.1 + (Real.cos (ξ * ω / 2) / (2 * ξ * Real.sin (ξ * ω / 2))) * x.2,
          -(ξ * Real.cos (ξ * ω / 2) / (2 * Real.sin (ξ * ω / 2))) * x.1 + (1 / 2) * x.2)
      map_add' := fun x y ↦ Prod.ext (by dsimp; ring) (by dsimp; ring)
      map_smul' := fun c x ↦ Prod.ext (by dsimp; ring) (by dsimp; ring) }

/-- Function-level defining formula for `ODE.constZeroResolventCLM`. -/
theorem constZeroResolventCLM_def (ω ξ : ℝ) :
    ⇑(constZeroResolventCLM ω ξ) = fun x : ℝ × ℝ ↦
      ((1 / 2) * x.1 + (Real.cos (ξ * ω / 2) / (2 * ξ * Real.sin (ξ * ω / 2))) * x.2,
        -(ξ * Real.cos (ξ * ω / 2) / (2 * Real.sin (ξ * ω / 2))) * x.1 + (1 / 2) * x.2) := rfl

@[simp, grind =]
theorem constZeroResolventCLM_apply (ω ξ u v : ℝ) :
    constZeroResolventCLM ω ξ (u, v) =
      ((1 / 2) * u + (Real.cos (ξ * ω / 2) / (2 * ξ * Real.sin (ξ * ω / 2))) * v,
        -(ξ * Real.cos (ξ * ω / 2) / (2 * Real.sin (ξ * ω / 2))) * u + (1 / 2) * v) := rfl

private lemma cos_two_mul_eq_one_sub_two_sin_sq (θ : ℝ) :
    Real.cos (2 * θ) = 1 - 2 * Real.sin θ ^ 2 := by
  linarith [Real.cos_two_mul θ, Real.sin_sq_add_cos_sq θ]

/-- Right-inverse identity `(1 - Ψ(ω)) * Rω = 1` for the undamped constant-coefficient companion
system when `0 < ξ` and `Real.sin (ξ * ω / 2) ≠ 0`. -/
theorem one_sub_dysonSeriesLeft_mul_constZeroResolventCLM {ω ξ : ℝ} (hξ : 0 < ξ)
    (hsin : Real.sin (ξ * ω / 2) ≠ 0) :
    (1 - TauCeti.dysonSeriesLeft (secondOrderCompanionCLM 0 (fun _ ↦ ξ ^ 2)) ω) *
        constZeroResolventCLM ω ξ = 1 := by
  refine ContinuousLinearMap.ext fun ⟨u, v⟩ ↦ ?_
  rw [mul_apply_eq_comp, sub_apply, one_apply_eq_self,
    ← TauCeti.linearPropagator_zero_right, constZeroResolventCLM_apply,
    linearPropagator_secondOrderCompanionCLM_const_zero hξ, sub_zero,
    show ξ * ω = 2 * (ξ * ω / 2) by ring, cos_two_mul_eq_one_sub_two_sin_sq, Real.sin_two_mul]
  refine Prod.ext ?_ ?_
  · dsimp
    calc _ = u * (Real.sin (ξ * ω / 2) ^ 2 + Real.cos (ξ * ω / 2) ^ 2) := by
          field_simp [hξ.ne', hsin]; ring
      _ = u := by rw [Real.sin_sq_add_cos_sq, mul_one]
  · dsimp
    calc _ = v * (Real.sin (ξ * ω / 2) ^ 2 + Real.cos (ξ * ω / 2) ^ 2) := by
          field_simp [hξ.ne', hsin]; ring
      _ = v := by rw [Real.sin_sq_add_cos_sq, mul_one]

/-- Left-inverse identity `Rω * (1 - Ψ(ω)) = 1` for the undamped constant-coefficient companion
system when `0 < ξ` and `Real.sin (ξ * ω / 2) ≠ 0`. -/
theorem constZeroResolventCLM_mul_one_sub_dysonSeriesLeft {ω ξ : ℝ} (hξ : 0 < ξ)
    (hsin : Real.sin (ξ * ω / 2) ≠ 0) :
    constZeroResolventCLM ω ξ *
        (1 - TauCeti.dysonSeriesLeft (secondOrderCompanionCLM 0 (fun _ ↦ ξ ^ 2)) ω) = 1 := by
  refine ContinuousLinearMap.ext fun ⟨u, v⟩ ↦ ?_
  rw [mul_apply_eq_comp, sub_apply, one_apply_eq_self,
    ← TauCeti.linearPropagator_zero_right, linearPropagator_secondOrderCompanionCLM_const_zero hξ,
    sub_zero, Prod.mk_sub_mk, constZeroResolventCLM_apply,
    show ξ * ω = 2 * (ξ * ω / 2) by ring, cos_two_mul_eq_one_sub_two_sin_sq, Real.sin_two_mul]
  refine Prod.ext ?_ ?_
  · dsimp
    calc _ = u * (Real.sin (ξ * ω / 2) ^ 2 + Real.cos (ξ * ω / 2) ^ 2) := by
          field_simp [hξ.ne', hsin]; ring
      _ = u := by rw [Real.sin_sq_add_cos_sq, mul_one]
  · dsimp
    calc _ = v * (Real.sin (ξ * ω / 2) ^ 2 + Real.cos (ξ * ω / 2) ^ 2) := by
          field_simp [hξ.ne', hsin]; ring
      _ = v := by rw [Real.sin_sq_add_cos_sq, mul_one]

/-- Periodic nonresonance of `u'' + ξ² u = h` whenever `0 < ξ` and `Real.sin (ξ * ω / 2) ≠ 0`. -/
theorem isPeriodicNonresonant_const_zero_of_sin_ne_zero {ω ξ : ℝ} (hξ : 0 < ξ)
    (hsin : Real.sin (ξ * ω / 2) ≠ 0) :
    IsPeriodicNonresonant ω 0 (fun _ ↦ ξ ^ 2) :=
  ⟨⟨1 - TauCeti.dysonSeriesLeft (secondOrderCompanionCLM 0 (fun _ ↦ ξ ^ 2)) ω,
    constZeroResolventCLM ω ξ,
    one_sub_dysonSeriesLeft_mul_constZeroResolventCLM hξ hsin,
    constZeroResolventCLM_mul_one_sub_dysonSeriesLeft hξ hsin⟩, rfl⟩

/-- Periodic resonance of `u'' + ξ² u = h` whenever `0 < ξ` and `Real.sin (ξ * ω / 2) = 0`:
the monodromy difference `1 - Ψ(ω)` annihilates `(1, 0)`. -/
theorem not_isPeriodicNonresonant_const_zero_of_sin_eq_zero {ω ξ : ℝ} (hξ : 0 < ξ)
    (hsin : Real.sin (ξ * ω / 2) = 0) :
    ¬ IsPeriodicNonresonant ω 0 (fun _ ↦ ξ ^ 2) := by
  intro hres
  rw [isPeriodicNonresonant_iff] at hres
  rcases hres with ⟨u, hu⟩
  have hzero : (1 - TauCeti.dysonSeriesLeft
      (secondOrderCompanionCLM 0 (fun _ ↦ ξ ^ 2)) ω) (1, 0) = 0 := by
    rw [sub_apply, one_apply_eq_self, ← TauCeti.linearPropagator_zero_right,
      linearPropagator_secondOrderCompanionCLM_const_zero hξ, sub_zero,
      show ξ * ω = 2 * (ξ * ω / 2) by ring, cos_two_mul_eq_one_sub_two_sin_sq, Real.sin_two_mul,
      hsin]
    exact Prod.ext (by dsimp; ring) (by dsimp; ring)
  have h10 : ((1 : ℝ), (0 : ℝ)) = 0 := by
    calc ((1 : ℝ), (0 : ℝ)) = (↑u⁻¹ * ↑u : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) (1, 0) := by
          rw [Units.inv_mul, one_apply_eq_self]
      _ = (↑u⁻¹ : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) ((↑u : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) (1, 0)) := rfl
      _ = (↑u⁻¹ : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) 0 := by rw [hu, hzero]
      _ = 0 := map_zero _
  exact one_ne_zero (congrArg Prod.fst h10)

/-- Exact trigonometric characterization of periodic nonresonance for `u'' + ξ² u = h` (`0 < ξ`):
`IsPeriodicNonresonant ω 0 (fun _ ↦ ξ ^ 2)` holds if and only if `Real.sin (ξ * ω / 2) ≠ 0`. -/
theorem isPeriodicNonresonant_const_zero_iff_sin_ne_zero {ω ξ : ℝ} (hξ : 0 < ξ) :
    IsPeriodicNonresonant ω 0 (fun _ ↦ ξ ^ 2) ↔ Real.sin (ξ * ω / 2) ≠ 0 :=
  ⟨fun hres hsin ↦ not_isPeriodicNonresonant_const_zero_of_sin_eq_zero hξ hsin hres,
    isPeriodicNonresonant_const_zero_of_sin_ne_zero hξ⟩

private lemma inverse_one_sub_dysonSeriesLeft_const_zero {ω ξ : ℝ} (hξ : 0 < ξ)
    (hsin : Real.sin (ξ * ω / 2) ≠ 0) :
    Ring.inverse (1 - TauCeti.dysonSeriesLeft (secondOrderCompanionCLM 0 (fun _ ↦ ξ ^ 2)) ω) =
      constZeroResolventCLM ω ξ := by
  let u : ((ℝ × ℝ) →L[ℝ] (ℝ × ℝ))ˣ :=
    ⟨1 - TauCeti.dysonSeriesLeft (secondOrderCompanionCLM 0 (fun _ ↦ ξ ^ 2)) ω,
      constZeroResolventCLM ω ξ,
      one_sub_dysonSeriesLeft_mul_constZeroResolventCLM hξ hsin,
      constZeroResolventCLM_mul_one_sub_dysonSeriesLeft hξ hsin⟩
  exact Ring.inverse_unit u

private lemma linearPropagator_constZeroResolvent_apply {ω ξ : ℝ} (hξ : 0 < ξ)
    (hsin : Real.sin (ξ * ω / 2) ≠ 0) (c t s : ℝ) :
    TauCeti.linearPropagator (secondOrderCompanionCLM 0 (fun _ ↦ ξ ^ 2)) t 0
        (Ring.inverse (1 - TauCeti.dysonSeriesLeft (secondOrderCompanionCLM 0 (fun _ ↦ ξ ^ 2)) ω)
          (TauCeti.linearPropagator (secondOrderCompanionCLM 0 (fun _ ↦ ξ ^ 2)) c s (0, 1))) =
      (Real.cos (ξ * (t + c - s - ω / 2)) / (2 * ξ * Real.sin (ξ * ω / 2)),
        -Real.sin (ξ * (t + c - s - ω / 2)) / (2 * Real.sin (ξ * ω / 2))) := by
  rw [inverse_one_sub_dysonSeriesLeft_const_zero hξ hsin,
    linearPropagator_secondOrderCompanionCLM_const_zero hξ c s,
    constZeroResolventCLM_apply,
    linearPropagator_secondOrderCompanionCLM_const_zero hξ t 0,
    show ξ * (t + c - s - ω / 2) = ξ * (t - 0) + (ξ * (c - s) - ξ * ω / 2) by ring,
    Real.cos_add, Real.sin_add, Real.cos_sub, Real.sin_sub]
  refine Prod.ext (by field_simp [hξ.ne', hsin]; ring) (by field_simp [hξ.ne', hsin]; ring)

/-- Closed-form lower Green's kernel branch for `p = 0` and `l = fun _ ↦ ξ ^ 2`. -/
theorem periodicGreenLower_const_zero {ω ξ : ℝ} (hξ : 0 < ξ)
    (hsin : Real.sin (ξ * ω / 2) ≠ 0) (t s : ℝ) :
    periodicGreenLower 0 (fun _ ↦ ξ ^ 2) ω t s =
      Real.cos (ξ * (t - s - ω / 2)) / (2 * ξ * Real.sin (ξ * ω / 2)) := by
  rw [periodicGreenLower_def, linearPropagator_constZeroResolvent_apply hξ hsin 0 t s]
  dsimp
  rw [show t + 0 - s - ω / 2 = t - s - ω / 2 by ring]

/-- Closed-form upper Green's kernel branch for `p = 0` and `l = fun _ ↦ ξ ^ 2`. -/
theorem periodicGreenUpper_const_zero {ω ξ : ℝ} (hξ : 0 < ξ)
    (hsin : Real.sin (ξ * ω / 2) ≠ 0) (t s : ℝ) :
    periodicGreenUpper 0 (fun _ ↦ ξ ^ 2) ω t s =
      Real.cos (ξ * (t - s + ω / 2)) / (2 * ξ * Real.sin (ξ * ω / 2)) := by
  rw [periodicGreenUpper_def, linearPropagator_constZeroResolvent_apply hξ hsin ω t s]
  dsimp
  rw [show t + ω - s - ω / 2 = t - s + ω / 2 by ring]

/-- Exact equality `ODE.periodicGreen ω 0 (fun _ ↦ ξ ^ 2) t s = ODE.constCosineGreen ω ξ t s` for
all `t, s : ℝ` whenever `0 < ξ` and `Real.sin (ξ * ω / 2) ≠ 0`. -/
theorem periodicGreen_const_zero {ω ξ : ℝ} (hξ : 0 < ξ)
    (hsin : Real.sin (ξ * ω / 2) ≠ 0) (t s : ℝ) :
    periodicGreen ω 0 (fun _ ↦ ξ ^ 2) t s = constCosineGreen ω ξ t s := by
  rcases le_or_gt s t with hst | hts
  · rw [periodicGreen_of_le hst, constCosineGreen_of_le hst,
      periodicGreenLower_const_zero hξ hsin]
  · rw [periodicGreen_of_lt hts, constCosineGreen_of_lt hts,
      periodicGreenUpper_const_zero hξ hsin]

/-- Closed-form lower `∂_t G` branch for `p = 0` and `l = fun _ ↦ ξ ^ 2`. -/
theorem periodicGreenDtLower_const_zero {ω ξ : ℝ} (hξ : 0 < ξ)
    (hsin : Real.sin (ξ * ω / 2) ≠ 0) (t s : ℝ) :
    periodicGreenDtLower 0 (fun _ ↦ ξ ^ 2) ω t s =
      -Real.sin (ξ * (t - s - ω / 2)) / (2 * Real.sin (ξ * ω / 2)) := by
  rw [periodicGreenDtLower_def, linearPropagator_constZeroResolvent_apply hξ hsin 0 t s]
  dsimp
  rw [show t + 0 - s - ω / 2 = t - s - ω / 2 by ring]

/-- Closed-form upper `∂_t G` branch for `p = 0` and `l = fun _ ↦ ξ ^ 2`. -/
theorem periodicGreenDtUpper_const_zero {ω ξ : ℝ} (hξ : 0 < ξ)
    (hsin : Real.sin (ξ * ω / 2) ≠ 0) (t s : ℝ) :
    periodicGreenDtUpper 0 (fun _ ↦ ξ ^ 2) ω t s =
      -Real.sin (ξ * (t - s + ω / 2)) / (2 * Real.sin (ξ * ω / 2)) := by
  rw [periodicGreenDtUpper_def, linearPropagator_constZeroResolvent_apply hξ hsin ω t s]
  dsimp
  rw [show t + ω - s - ω / 2 = t - s + ω / 2 by ring]

/-- Closed-form piecewise time derivative `ODE.periodicGreenDt ω 0 (fun _ ↦ ξ ^ 2) t s` whenever
`0 < ξ` and `Real.sin (ξ * ω / 2) ≠ 0`. -/
theorem periodicGreenDt_const_zero {ω ξ : ℝ} (hξ : 0 < ξ)
    (hsin : Real.sin (ξ * ω / 2) ≠ 0) (t s : ℝ) :
    periodicGreenDt ω 0 (fun _ ↦ ξ ^ 2) t s =
      if s ≤ t then -Real.sin (ξ * (t - s - ω / 2)) / (2 * Real.sin (ξ * ω / 2))
      else -Real.sin (ξ * (t - s + ω / 2)) / (2 * Real.sin (ξ * ω / 2)) := by
  rcases le_or_gt s t with hst | hts
  · simp [hst, periodicGreenDtLower_const_zero hξ hsin]
  · simp [not_le.mpr hts, periodicGreenDt_of_lt hts, periodicGreenDtUpper_const_zero hξ hsin]

/-- Convenience wrapper of `ODE.isPeriodicNonresonant_const_zero_of_sin_ne_zero` for
`p = fun _ ↦ 0` and `l = fun _ ↦ c` (`0 < c`). -/
theorem isPeriodicNonresonant_const_of_sin_sqrt_ne_zero {ω c : ℝ} (hc : 0 < c)
    (hsin : Real.sin (Real.sqrt c * ω / 2) ≠ 0) :
    IsPeriodicNonresonant ω (fun _ ↦ 0) (fun _ ↦ c) := by
  have hc_eq : (fun _ : ℝ ↦ c) = fun _ ↦ Real.sqrt c ^ 2 :=
    funext fun _ ↦ (Real.sq_sqrt hc.le).symm
  rw [hc_eq]
  exact isPeriodicNonresonant_const_zero_of_sin_ne_zero (Real.sqrt_pos.mpr hc) hsin

/-- Convenience wrapper of `ODE.periodicGreen_const_zero` for `p = fun _ ↦ 0` and `l = fun _ ↦ c`
(`0 < c`). -/
theorem periodicGreen_const {ω c : ℝ} (hc : 0 < c)
    (hsin : Real.sin (Real.sqrt c * ω / 2) ≠ 0) (t s : ℝ) :
    periodicGreen ω (fun _ ↦ 0) (fun _ ↦ c) t s = constCosineGreen ω (Real.sqrt c) t s := by
  have hc_eq : (fun _ : ℝ ↦ c) = fun _ ↦ Real.sqrt c ^ 2 :=
    funext fun _ ↦ (Real.sq_sqrt hc.le).symm
  rw [hc_eq]
  exact periodicGreen_const_zero (Real.sqrt_pos.mpr hc) hsin t s

end PropagatorAndResolvent

/-! ### 3. Exact Kernel Extrema and Cone Constants -/

section ExtremaAndConeConstants

private lemma sin_half_pos_of_lt_pi_div {ω ξ : ℝ} (hω : 0 < ω) (hξ : 0 < ξ)
    (hξω : ξ < Real.pi / ω) :
    0 < Real.sin (ξ * ω / 2) := by
  have hξω_mul : ξ * ω < Real.pi := (lt_div_iff₀ hω).mp hξω
  exact Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])

private lemma abs_sin_le_sin_of_abs_le {x θ : ℝ} (hx : |x| ≤ θ) (hθ : θ ≤ Real.pi / 2) :
    |Real.sin x| ≤ Real.sin θ := by
  obtain ⟨h1, h2⟩ := abs_le.mp hx
  have hpos : Real.sin x ≤ Real.sin θ :=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) hθ h2
  have hneg : -Real.sin x ≤ Real.sin θ := by
    rw [← Real.sin_neg]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) hθ (by linarith)
  exact abs_le.mpr ⟨by linarith, hpos⟩

/-- Periodic nonresonance of `u'' + ξ² u = h` in the positivity regime `0 < ω`, `0 < ξ`,
`ξ < π / ω`. -/
theorem isPeriodicNonresonant_const_zero {ω ξ : ℝ} (hω : 0 < ω) (hξ : 0 < ξ)
    (hξω : ξ < Real.pi / ω) :
    IsPeriodicNonresonant ω 0 (fun _ ↦ ξ ^ 2) :=
  isPeriodicNonresonant_const_zero_of_sin_ne_zero hξ (sin_half_pos_of_lt_pi_div hω hξ hξω).ne'

/-- Positivity of the canonical `ω`-periodic Green's kernel (`ODE.IsPositivePeriodicGreen`) for
`p = 0` and `l = fun _ ↦ ξ ^ 2` when `0 < ω`, `0 < ξ`, and `ξ < π / ω`. -/
theorem isPositivePeriodicGreen_const_zero {ω ξ : ℝ} (hω : 0 < ω) (hξ : 0 < ξ)
    (hξω : ξ < Real.pi / ω) :
    IsPositivePeriodicGreen ω 0 (fun _ ↦ ξ ^ 2) := by
  rw [isPositivePeriodicGreen_iff]
  have hsin := sin_half_pos_of_lt_pi_div hω hξ hξω
  refine ⟨isPeriodicNonresonant_const_zero hω hξ hξω, fun t ht s hs ↦ ?_⟩
  rw [periodicGreen_const_zero hξ hsin.ne']
  exact constCosineGreen_pos hω hξ hξω ht hs

/-- Exact minimum `ODE.periodicGreenMin ω 0 (fun _ ↦ ξ ^ 2) = cos(ξω/2) / (2ξ sin(ξω/2))`
(attained on the diagonal, e.g. at `(0, 0)`) when `0 < ω`, `0 < ξ`, and `ξ < π / ω`. -/
theorem periodicGreenMin_const_zero {ω ξ : ℝ} (hω : 0 < ω) (hξ : 0 < ξ)
    (hξω : ξ < Real.pi / ω) :
    periodicGreenMin ω 0 (fun _ ↦ ξ ^ 2) =
      Real.cos (ξ * ω / 2) / (2 * ξ * Real.sin (ξ * ω / 2)) := by
  have hξω_mul : ξ * ω < Real.pi := (lt_div_iff₀ hω).mp hξω
  have hsin := sin_half_pos_of_lt_pi_div hω hξ hξω
  have hres := isPeriodicNonresonant_const_zero hω hξ hξω
  refine le_antisymm ?_ ?_
  · have hle := periodicGreenMin_le_periodicGreen (p := 0) continuous_zero continuous_const hres
      (t := 0) (s := 0) ⟨le_rfl, hω.le⟩ ⟨le_rfl, hω.le⟩
    rw [periodicGreen_const_zero hξ hsin.ne', constCosineGreen_of_le le_rfl,
      show ξ * (0 - 0 - ω / 2) = -(ξ * ω / 2) by ring, Real.cos_neg] at hle
    exact hle
  · rw [periodicGreenMin_def]
    refine le_csInf ⟨periodicGreen ω 0 (fun _ ↦ ξ ^ 2) 0 0, (0, 0),
      ⟨⟨le_rfl, hω.le⟩, ⟨le_rfl, hω.le⟩⟩, rfl⟩ ?_
    rintro _ ⟨⟨t, s⟩, ⟨ht, hs⟩, rfl⟩
    dsimp only at ht hs ⊢
    rw [periodicGreen_const_zero hξ hsin.ne', constCosineGreen_eq_cos_abs,
      ← Real.cos_abs (ξ * (ω / 2 - |t - s|))]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have habs : |t - s| ≤ ω := abs_le.mpr ⟨by linarith [ht.1, hs.2], by linarith [ht.2, hs.1]⟩
    have habs_nn : 0 ≤ |t - s| := abs_nonneg _
    have hmid : abs (ω / 2 - |t - s|) ≤ ω / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
    have harg : |ξ * (ω / 2 - |t - s|)| ≤ ξ * ω / 2 := by
      rw [abs_mul, abs_of_pos hξ]
      calc ξ * abs (ω / 2 - |t - s|) ≤ ξ * (ω / 2) := mul_le_mul_of_nonneg_left hmid hξ.le
        _ = ξ * ω / 2 := by ring
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) harg

/-- Exact maximum `ODE.periodicGreenMax ω 0 (fun _ ↦ ξ ^ 2) = 1 / (2ξ sin(ξω/2))` (attained at
`(ω / 2, 0)`) when `0 < ω`, `0 < ξ`, and `ξ < π / ω`. -/
theorem periodicGreenMax_const_zero {ω ξ : ℝ} (hω : 0 < ω) (hξ : 0 < ξ)
    (hξω : ξ < Real.pi / ω) :
    periodicGreenMax ω 0 (fun _ ↦ ξ ^ 2) = 1 / (2 * ξ * Real.sin (ξ * ω / 2)) := by
  have hsin := sin_half_pos_of_lt_pi_div hω hξ hξω
  have hres := isPeriodicNonresonant_const_zero hω hξ hξω
  refine le_antisymm ?_ ?_
  · rw [periodicGreenMax_def]
    refine csSup_le ⟨periodicGreen ω 0 (fun _ ↦ ξ ^ 2) 0 0, (0, 0),
      ⟨⟨le_rfl, hω.le⟩, ⟨le_rfl, hω.le⟩⟩, rfl⟩ ?_
    rintro _ ⟨⟨t, s⟩, _, rfl⟩
    dsimp only
    rw [periodicGreen_const_zero hξ hsin.ne', constCosineGreen_eq_cos_abs]
    exact div_le_div_of_nonneg_right (Real.cos_le_one _) (by positivity)
  · have hle := periodicGreen_le_periodicGreenMax (p := 0) continuous_zero continuous_const hres
      (t := ω / 2) (s := 0) ⟨by linarith, by linarith⟩ ⟨le_rfl, hω.le⟩
    rw [periodicGreen_const_zero hξ hsin.ne', constCosineGreen_of_le (by linarith),
      show ξ * (ω / 2 - 0 - ω / 2) = 0 by ring, Real.cos_zero] at hle
    exact hle

/-- Exact derivative supremum `ODE.periodicGreenDtMax ω 0 (fun _ ↦ ξ ^ 2) = 1 / 2` when `0 < ω`,
`0 < ξ`, and `ξ < π / ω`. -/
theorem periodicGreenDtMax_const_zero {ω ξ : ℝ} (hω : 0 < ω) (hξ : 0 < ξ)
    (hξω : ξ < Real.pi / ω) :
    periodicGreenDtMax ω 0 (fun _ ↦ ξ ^ 2) = 1 / 2 := by
  have hξω_mul : ξ * ω < Real.pi := (lt_div_iff₀ hω).mp hξω
  have hsin := sin_half_pos_of_lt_pi_div hω hξ hξω
  have hres := isPeriodicNonresonant_const_zero hω hξ hξω
  refine le_antisymm ?_
    (one_half_le_periodicGreenDtMax (p := 0) hω.le continuous_zero continuous_const hres)
  rw [periodicGreenDtMax_def]
  refine max_le_iff.mpr ⟨?_, ?_⟩
  · refine csSup_le ⟨|periodicGreenDtLower 0 (fun _ ↦ ξ ^ 2) ω 0 0|, (0, 0),
      ⟨le_rfl, le_rfl, hω.le⟩, rfl⟩ ?_
    rintro _ ⟨⟨t, s⟩, ⟨hs0, hst, htω⟩, rfl⟩
    dsimp only at hs0 hst htω ⊢
    rw [periodicGreenDtLower_const_zero hξ hsin.ne', abs_div, abs_neg,
      abs_of_pos (by positivity : 0 < 2 * Real.sin (ξ * ω / 2))]
    have harg : |ξ * (t - s - ω / 2)| ≤ ξ * ω / 2 := by
      rw [abs_mul, abs_of_pos hξ]
      have hmid : |t - s - ω / 2| ≤ ω / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
      calc ξ * |t - s - ω / 2| ≤ ξ * (ω / 2) := mul_le_mul_of_nonneg_left hmid hξ.le
        _ = ξ * ω / 2 := by ring
    calc |Real.sin (ξ * (t - s - ω / 2))| / (2 * Real.sin (ξ * ω / 2))
        ≤ Real.sin (ξ * ω / 2) / (2 * Real.sin (ξ * ω / 2)) :=
          div_le_div_of_nonneg_right (abs_sin_le_sin_of_abs_le harg (by linarith)) (by positivity)
      _ = 1 / 2 := by field_simp [hsin.ne']
  · refine csSup_le ⟨|periodicGreenDtUpper 0 (fun _ ↦ ξ ^ 2) ω 0 0|, (0, 0),
      ⟨le_rfl, le_rfl, hω.le⟩, rfl⟩ ?_
    rintro _ ⟨⟨t, s⟩, ⟨ht0, hts, hsω⟩, rfl⟩
    dsimp only at ht0 hts hsω ⊢
    rw [periodicGreenDtUpper_const_zero hξ hsin.ne', abs_div, abs_neg,
      abs_of_pos (by positivity : 0 < 2 * Real.sin (ξ * ω / 2))]
    have harg : |ξ * (t - s + ω / 2)| ≤ ξ * ω / 2 := by
      rw [abs_mul, abs_of_pos hξ]
      have hmid : |t - s + ω / 2| ≤ ω / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
      calc ξ * |t - s + ω / 2| ≤ ξ * (ω / 2) := mul_le_mul_of_nonneg_left hmid hξ.le
        _ = ξ * ω / 2 := by ring
    calc |Real.sin (ξ * (t - s + ω / 2))| / (2 * Real.sin (ξ * ω / 2))
        ≤ Real.sin (ξ * ω / 2) / (2 * Real.sin (ξ * ω / 2)) :=
          div_le_div_of_nonneg_right (abs_sin_le_sin_of_abs_le harg (by linarith)) (by positivity)
      _ = 1 / 2 := by field_simp [hsin.ne']

/-- Ratio form `ODE.periodicConeSigma ω 0 (fun _ ↦ ξ ^ 2) = G_* / (G^* + 1 / 2)` when `0 < ω`,
`0 < ξ`, and `ξ < π / ω`. -/
theorem periodicConeSigma_const_zero_eq_div {ω ξ : ℝ} (hω : 0 < ω) (hξ : 0 < ξ)
    (hξω : ξ < Real.pi / ω) :
    periodicConeSigma ω 0 (fun _ ↦ ξ ^ 2) =
      periodicGreenMin ω 0 (fun _ ↦ ξ ^ 2) / (periodicGreenMax ω 0 (fun _ ↦ ξ ^ 2) + 1 / 2) := by
  rw [periodicConeSigma_def, periodicGreenDtMax_const_zero hω hξ hξω]

/-- Exact Harnack cone constant
`ODE.periodicConeSigma ω 0 (fun _ ↦ ξ ^ 2) = cos(ξω/2) / (1 + ξ sin(ξω/2))` when `0 < ω`,
`0 < ξ`, and `ξ < π / ω`. -/
theorem periodicConeSigma_const_zero {ω ξ : ℝ} (hω : 0 < ω) (hξ : 0 < ξ)
    (hξω : ξ < Real.pi / ω) :
    periodicConeSigma ω 0 (fun _ ↦ ξ ^ 2) =
      Real.cos (ξ * ω / 2) / (1 + ξ * Real.sin (ξ * ω / 2)) := by
  have hsin := sin_half_pos_of_lt_pi_div hω hξ hξω
  have hden : 0 < 1 + ξ * Real.sin (ξ * ω / 2) := by positivity
  rw [periodicConeSigma_const_zero_eq_div hω hξ hξω,
    periodicGreenMin_const_zero hω hξ hξω, periodicGreenMax_const_zero hω hξ hξω]
  field_simp [hξ.ne', hsin.ne', hden.ne']

/-- Ratio form `ODE.periodicConeDelta ω 0 (fun _ ↦ ξ ^ 2) = (1 / 2) / G_*` when `0 < ω`, `0 < ξ`,
and `ξ < π / ω`. -/
theorem periodicConeDelta_const_zero_eq_div {ω ξ : ℝ} (hω : 0 < ω) (hξ : 0 < ξ)
    (hξω : ξ < Real.pi / ω) :
    periodicConeDelta ω 0 (fun _ ↦ ξ ^ 2) =
      (1 / 2) / periodicGreenMin ω 0 (fun _ ↦ ξ ^ 2) := by
  rw [periodicConeDelta_def, periodicGreenDtMax_const_zero hω hξ hξω]

/-- Exact derivative cone constant
`ODE.periodicConeDelta ω 0 (fun _ ↦ ξ ^ 2) = ξ * tan(ξω/2)` when `0 < ω`, `0 < ξ`, and
`ξ < π / ω`. -/
theorem periodicConeDelta_const_zero {ω ξ : ℝ} (hω : 0 < ω) (hξ : 0 < ξ)
    (hξω : ξ < Real.pi / ω) :
    periodicConeDelta ω 0 (fun _ ↦ ξ ^ 2) = ξ * Real.tan (ξ * ω / 2) := by
  have hξω_mul : ξ * ω < Real.pi := (lt_div_iff₀ hω).mp hξω
  have hhalf_pos : 0 < ξ * ω / 2 := by positivity
  have hsin := sin_half_pos_of_lt_pi_div hω hξ hξω
  have hcos : 0 < Real.cos (ξ * ω / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩
  rw [periodicConeDelta_const_zero_eq_div hω hξ hξω,
    periodicGreenMin_const_zero hω hξ hξω, Real.tan_eq_sin_div_cos]
  field_simp [hξ.ne', hsin.ne', hcos.ne']

private lemma sqrt_lt_pi_div_of_lt_sq {ω c : ℝ} (hω : 0 < ω) (hc_lt : c < (Real.pi / ω) ^ 2) :
    Real.sqrt c < Real.pi / ω := by
  have hpiω : 0 < Real.pi / ω := div_pos Real.pi_pos hω
  exact (Real.sqrt_lt' hpiω).mpr hc_lt

/-- Convenience wrapper of `ODE.isPeriodicNonresonant_const_zero` for `p = fun _ ↦ 0` and
`l = fun _ ↦ c` with `0 < c < (π / ω)²`. -/
theorem isPeriodicNonresonant_const_of_lt {ω c : ℝ} (hω : 0 < ω) (hc : 0 < c)
    (hc_lt : c < (Real.pi / ω) ^ 2) :
    IsPeriodicNonresonant ω (fun _ ↦ 0) (fun _ ↦ c) := by
  have hc_eq : (fun _ : ℝ ↦ c) = fun _ ↦ Real.sqrt c ^ 2 :=
    funext fun _ ↦ (Real.sq_sqrt hc.le).symm
  rw [hc_eq]
  exact isPeriodicNonresonant_const_zero hω (Real.sqrt_pos.mpr hc)
    (sqrt_lt_pi_div_of_lt_sq hω hc_lt)

/-- Convenience wrapper of `ODE.isPositivePeriodicGreen_const_zero` for `p = fun _ ↦ 0` and
`l = fun _ ↦ c` with `0 < c < (π / ω)²`. -/
theorem isPositivePeriodicGreen_const_of_lt {ω c : ℝ} (hω : 0 < ω) (hc : 0 < c)
    (hc_lt : c < (Real.pi / ω) ^ 2) :
    IsPositivePeriodicGreen ω (fun _ ↦ 0) (fun _ ↦ c) := by
  have hc_eq : (fun _ : ℝ ↦ c) = fun _ ↦ Real.sqrt c ^ 2 :=
    funext fun _ ↦ (Real.sq_sqrt hc.le).symm
  rw [hc_eq]
  exact isPositivePeriodicGreen_const_zero hω (Real.sqrt_pos.mpr hc)
    (sqrt_lt_pi_div_of_lt_sq hω hc_lt)

/-- Convenience wrapper of `ODE.periodicGreenMin_const_zero` for `p = fun _ ↦ 0` and
`l = fun _ ↦ c` with `0 < c < (π / ω)²`. -/
theorem periodicGreenMin_const_of_lt {ω c : ℝ} (hω : 0 < ω) (hc : 0 < c)
    (hc_lt : c < (Real.pi / ω) ^ 2) :
    periodicGreenMin ω (fun _ ↦ 0) (fun _ ↦ c) =
      Real.cos (Real.sqrt c * ω / 2) / (2 * Real.sqrt c * Real.sin (Real.sqrt c * ω / 2)) := by
  have hc_eq : (fun _ : ℝ ↦ c) = fun _ ↦ Real.sqrt c ^ 2 :=
    funext fun _ ↦ (Real.sq_sqrt hc.le).symm
  rw [hc_eq]
  exact periodicGreenMin_const_zero hω (Real.sqrt_pos.mpr hc)
    (sqrt_lt_pi_div_of_lt_sq hω hc_lt)

/-- Convenience wrapper of `ODE.periodicGreenMax_const_zero` for `p = fun _ ↦ 0` and
`l = fun _ ↦ c` with `0 < c < (π / ω)²`. -/
theorem periodicGreenMax_const_of_lt {ω c : ℝ} (hω : 0 < ω) (hc : 0 < c)
    (hc_lt : c < (Real.pi / ω) ^ 2) :
    periodicGreenMax ω (fun _ ↦ 0) (fun _ ↦ c) =
      1 / (2 * Real.sqrt c * Real.sin (Real.sqrt c * ω / 2)) := by
  have hc_eq : (fun _ : ℝ ↦ c) = fun _ ↦ Real.sqrt c ^ 2 :=
    funext fun _ ↦ (Real.sq_sqrt hc.le).symm
  rw [hc_eq]
  exact periodicGreenMax_const_zero hω (Real.sqrt_pos.mpr hc)
    (sqrt_lt_pi_div_of_lt_sq hω hc_lt)

/-- Convenience wrapper of `ODE.periodicGreenDtMax_const_zero` for `p = fun _ ↦ 0` and
`l = fun _ ↦ c` with `0 < c < (π / ω)²`. -/
theorem periodicGreenDtMax_const_of_lt {ω c : ℝ} (hω : 0 < ω) (hc : 0 < c)
    (hc_lt : c < (Real.pi / ω) ^ 2) :
    periodicGreenDtMax ω (fun _ ↦ 0) (fun _ ↦ c) = 1 / 2 := by
  have hc_eq : (fun _ : ℝ ↦ c) = fun _ ↦ Real.sqrt c ^ 2 :=
    funext fun _ ↦ (Real.sq_sqrt hc.le).symm
  rw [hc_eq]
  exact periodicGreenDtMax_const_zero hω (Real.sqrt_pos.mpr hc)
    (sqrt_lt_pi_div_of_lt_sq hω hc_lt)

/-- Convenience wrapper of `ODE.periodicConeSigma_const_zero` for `p = fun _ ↦ 0` and
`l = fun _ ↦ c` with `0 < c < (π / ω)²`. -/
theorem periodicConeSigma_const_of_lt {ω c : ℝ} (hω : 0 < ω) (hc : 0 < c)
    (hc_lt : c < (Real.pi / ω) ^ 2) :
    periodicConeSigma ω (fun _ ↦ 0) (fun _ ↦ c) =
      Real.cos (Real.sqrt c * ω / 2) / (1 + Real.sqrt c * Real.sin (Real.sqrt c * ω / 2)) := by
  have hc_eq : (fun _ : ℝ ↦ c) = fun _ ↦ Real.sqrt c ^ 2 :=
    funext fun _ ↦ (Real.sq_sqrt hc.le).symm
  rw [hc_eq]
  exact periodicConeSigma_const_zero hω (Real.sqrt_pos.mpr hc)
    (sqrt_lt_pi_div_of_lt_sq hω hc_lt)

/-- Convenience wrapper of `ODE.periodicConeDelta_const_zero` for `p = fun _ ↦ 0` and
`l = fun _ ↦ c` with `0 < c < (π / ω)²`. -/
theorem periodicConeDelta_const_of_lt {ω c : ℝ} (hω : 0 < ω) (hc : 0 < c)
    (hc_lt : c < (Real.pi / ω) ^ 2) :
    periodicConeDelta ω (fun _ ↦ 0) (fun _ ↦ c) =
      Real.sqrt c * Real.tan (Real.sqrt c * ω / 2) := by
  have hc_eq : (fun _ : ℝ ↦ c) = fun _ ↦ Real.sqrt c ^ 2 :=
    funext fun _ ↦ (Real.sq_sqrt hc.le).symm
  rw [hc_eq]
  exact periodicConeDelta_const_zero hω (Real.sqrt_pos.mpr hc)
    (sqrt_lt_pi_div_of_lt_sq hω hc_lt)

end ExtremaAndConeConstants

/-! ### 4. Endpoint Positivity Failure and Periodic Resonance Witnesses -/

section SharpnessWitnesses

/-- Sharpness of `ξ < π / ω` for positivity: at `ξ = π / ω` (`0 < ω`), the undamped periodic
problem remains nonresonant, yet `ODE.IsPositivePeriodicGreen` fails because `G(0, 0) = 0`. -/
theorem not_isPositivePeriodicGreen_const_zero_pi_div {ω : ℝ} (hω : 0 < ω) :
    IsPeriodicNonresonant ω 0 (fun _ ↦ (Real.pi / ω) ^ 2) ∧
      ¬ IsPositivePeriodicGreen ω 0 (fun _ ↦ (Real.pi / ω) ^ 2) := by
  have hξ : 0 < Real.pi / ω := div_pos Real.pi_pos hω
  have harg : Real.pi / ω * ω / 2 = Real.pi / 2 := by field_simp [hω.ne']
  have hsin : Real.sin (Real.pi / ω * ω / 2) ≠ 0 := by
    rw [harg, Real.sin_pi_div_two]
    exact one_ne_zero
  refine ⟨isPeriodicNonresonant_const_zero_of_sin_ne_zero hξ hsin, fun hpos ↦ ?_⟩
  rw [isPositivePeriodicGreen_iff] at hpos
  have h00 := hpos.2 0 ⟨le_rfl, hω.le⟩ 0 ⟨le_rfl, hω.le⟩
  rw [periodicGreen_const_zero hξ hsin, constCosineGreen_of_le le_rfl,
    show Real.pi / ω * (0 - 0 - ω / 2) = -(Real.pi / 2) by field_simp [hω.ne']; ring,
    Real.cos_neg, Real.cos_pi_div_two, zero_div] at h00
  exact lt_irrefl 0 h00

/-- Sign change of `ODE.periodicGreen` across `(π / ω, 2π / ω)`: for `0 < ω` and
`π / ω < ξ < 2π / ω`, the periodic problem is nonresonant and satisfies
`periodicGreen ω 0 (fun _ ↦ ξ ^ 2) t t < 0 < periodicGreen ω 0 (fun _ ↦ ξ ^ 2) t (t + ω / 2)` for
every `t : ℝ`. -/
theorem periodicGreen_const_zero_diag_neg_and_shift_pos {ω ξ : ℝ} (hω : 0 < ω)
    (hξ_gt : Real.pi / ω < ξ) (hξ_lt : ξ < 2 * Real.pi / ω) (t : ℝ) :
    periodicGreen ω 0 (fun _ ↦ ξ ^ 2) t t < 0 ∧
      0 < periodicGreen ω 0 (fun _ ↦ ξ ^ 2) t (t + ω / 2) := by
  have hξ : 0 < ξ := (div_pos Real.pi_pos hω).trans hξ_gt
  have hgt_mul : Real.pi < ξ * ω := (div_lt_iff₀ hω).mp hξ_gt
  have hlt_mul : ξ * ω < 2 * Real.pi := (lt_div_iff₀ hω).mp hξ_lt
  have hsin : 0 < Real.sin (ξ * ω / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos]) (by linarith)
  have hcos : Real.cos (ξ * ω / 2) < 0 :=
    Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith) (by linarith [Real.pi_pos])
  refine ⟨?_, ?_⟩
  · rw [periodicGreen_const_zero hξ hsin.ne', constCosineGreen_of_le le_rfl,
      show ξ * (t - t - ω / 2) = -(ξ * ω / 2) by ring, Real.cos_neg]
    exact div_neg_of_neg_of_pos hcos (by positivity)
  · rw [periodicGreen_const_zero hξ hsin.ne', constCosineGreen_of_lt (by linarith),
      show ξ * (t - (t + ω / 2) + ω / 2) = 0 by ring, Real.cos_zero]
    exact div_pos one_pos (by positivity)

/-- Periodic resonance at every harmonic `ξ = 2kπ / ω` (`0 < ω`, `1 ≤ k`). -/
theorem not_isPeriodicNonresonant_const_zero_two_mul_pi_div {ω : ℝ} (hω : 0 < ω)
    {k : ℕ} (hk : 1 ≤ k) :
    ¬ IsPeriodicNonresonant ω 0 (fun _ ↦ (2 * (k : ℝ) * Real.pi / ω) ^ 2) := by
  have hk_pos : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
  have hξ : 0 < 2 * (k : ℝ) * Real.pi / ω := div_pos (by positivity [Real.pi_pos]) hω
  refine not_isPeriodicNonresonant_const_zero_of_sin_eq_zero hξ ?_
  rw [show 2 * (k : ℝ) * Real.pi / ω * ω / 2 = (k : ℝ) * Real.pi by field_simp [hω.ne']]
  exact Real.sin_nat_mul_pi k

/-- Periodic resonance at `ξ = 2π / ω` (`0 < ω`): `1 - Ψ(ω)` annihilates `(1, 0)`, so
`ODE.IsPeriodicNonresonant ω 0 (fun _ ↦ (2 * Real.pi / ω) ^ 2)` fails. -/
theorem not_isPeriodicNonresonant_const_zero_two_pi_div {ω : ℝ} (hω : 0 < ω) :
    ¬ IsPeriodicNonresonant ω 0 (fun _ ↦ (2 * Real.pi / ω) ^ 2) := by
  simpa only [Nat.cast_one, mul_one] using
    not_isPeriodicNonresonant_const_zero_two_mul_pi_div hω le_rfl

end SharpnessWitnesses

end ODE
