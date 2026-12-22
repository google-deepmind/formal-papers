module

public import PaperLib.MeasureTheory.Function.NFunction
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Donaldson–Trudinger Sobolev Conjugate $N$-Functions

The Sobolev conjugate exponent `sobolevConjugateExp N p = N * p / (N - p)`, inverse conjugate
`sobolevConjugateInv N Φ`, Donaldson–Trudinger Sobolev conjugate $N$-function `sobolevConjugate N Φ`
and density `sobolevConjugateDensity N Φ`, Simonenko and Fukagai–Narukawa scaling bounds, $C^1$
power transform `sobolevPowerTransform N Φ`, de la Vallée-Poussin superlinearity, and scaling
comparison estimates. All results are proved under standard Lean axioms.

## Main declarations
* `sobolevConjugateExp`, `sobolevConjugateExp_pos`, `lt_sobolevConjugateExp`,
  `one_lt_sobolevConjugateExp`, `sobolevConjugateExp_mono`, `sobolevConjugateExp_strictMono`,
  `inv_sobolevConjugateExp_eq`.
* `sobolevConjugateInv`, `intervalIntegrable_sobolevConjugateInv_integrand`,
  `sobolevConjugateInv_bounds`, `hasDerivAt_sobolevConjugateInv`,
  `sobolevConjugateInv_deriv_bounds`, `continuous_sobolevConjugateInv`.
* `sobolevConjugate`, `sobolevConjugateDensity`, `isNFunctionDensity_sobolevConjugateDensity`,
  `isNFunction_sobolevConjugate`, `hasSimonenkoBounds_sobolevConjugate`,
  `hasScalingBounds_sobolevConjugate`, `satisfiesDelta2_toYoungFunction_sobolevConjugate`,
  `satisfiesDelta2_toYoungFunction_nComplement_sobolevConjugate`.
* `sobolevPowerTransform`, `sobolevPowerTransformDeriv`, `hasDerivAt_sobolevPowerTransform`,
  `contDiff_one_sobolevPowerTransform`, `abs_sobolevPowerTransformDeriv_mul_le`.
* `apply_sobolevConjugate_rpow_mul_le`, `tendsto_div_sobolevConjugate_atTop`,
  `tendsto_div_nhdsWithin_zero_of_scaling_lt`, `tendsto_div_sobolevConjugate_atTop_of_scaling_lt`,
  `le_add_sobolevConjugate_of_scaling`, `exists_le_mul_add_sobolevConjugate_of_scaling`,
  `exists_le_add_mul_sobolevConjugate_of_scaling`.

## References
* T. K. Donaldson and N. S. Trudinger, *Orlicz–Sobolev spaces and imbedding theorems*,
  J. Functional Analysis **8** (1971), 52–75.
* N. Fukagai, M. Ito, and K. Narukawa, *Positive solutions of quasilinear elliptic equations
  with critical Orlicz–Sobolev nonlinearity on $\mathbb{R}^N$*, Funkcial. Ekvac. **49** (2006),
  235–267.
* M. M. Rao and Z. D. Ren, *Theory of Orlicz Spaces*, Marcel Dekker, New York, 1991.
* Lucas da Silva, Marco Souto, *A Generalized Choquard equation with weighted anisotropic
  Stein-Weiss potential on nonreflexive Orlicz-Sobolev Spaces*, arXiv:2301.08899 (2023) (source
  licensed under CC0 1.0).
-/

public noncomputable section
open Filter _root_.MeasureTheory Set Topology intervalIntegral
namespace PaperLib.MeasureTheory

section SobolevConjugateExponent
/-- The Sobolev conjugate exponent `N * p / (N - p)` in dimension `N`. -/
def sobolevConjugateExp (N : ℕ) (p : ℝ) : ℝ := (N : ℝ) * p / ((N : ℝ) - p)

theorem sobolevConjugateExp_def (N : ℕ) (p : ℝ) :
    sobolevConjugateExp N p = (N : ℝ) * p / ((N : ℝ) - p) := (rfl)

@[simp, grind =] theorem sobolevConjugateExp_zero (N : ℕ) : sobolevConjugateExp N 0 = 0 := by
  simp [sobolevConjugateExp_def]

/-- Positivity of `sobolevConjugateExp N p` for `0 < p < N`. -/
theorem sobolevConjugateExp_pos {N : ℕ} {p : ℝ} (hp : 0 < p) (hpN : p < (N : ℝ)) :
    0 < sobolevConjugateExp N p := div_pos (mul_pos (lt_trans hp hpN) hp) (sub_pos.2 hpN)

/-- Strict enlargement `p < sobolevConjugateExp N p` for `0 < p < N`. -/
theorem lt_sobolevConjugateExp {N : ℕ} {p : ℝ} (hp : 0 < p) (hpN : p < (N : ℝ)) :
    p < sobolevConjugateExp N p := by
  rw [sobolevConjugateExp_def, lt_div_iff₀ (sub_pos.2 hpN)]; nlinarith

/-- For `1 ≤ p < N`, the Sobolev conjugate exponent strictly exceeds `1`. -/
theorem one_lt_sobolevConjugateExp {N : ℕ} {p : ℝ} (hp : 1 ≤ p) (hpN : p < (N : ℝ)) :
    1 < sobolevConjugateExp N p :=
  lt_of_le_of_lt hp (lt_sobolevConjugateExp (lt_of_lt_of_le zero_lt_one hp) hpN)

/-- Strict monotonicity of `sobolevConjugateExp N` on `(0, N)`. -/
theorem sobolevConjugateExp_strictMono {N : ℕ} {p q : ℝ} (hp : 0 < p) (hpq : p < q)
    (hqN : q < (N : ℝ)) : sobolevConjugateExp N p < sobolevConjugateExp N q := by
  rw [sobolevConjugateExp_def, sobolevConjugateExp_def,
    div_lt_div_iff₀ (sub_pos.2 (lt_trans hpq hqN)) (sub_pos.2 hqN)]
  nlinarith [mul_pos (sq_pos_of_pos (lt_trans (lt_trans hp hpq) hqN)) (sub_pos.2 hpq)]

/-- Monotonicity of `sobolevConjugateExp N` on `(0, N)`. -/
theorem sobolevConjugateExp_mono {N : ℕ} {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q)
    (hqN : q < (N : ℝ)) : sobolevConjugateExp N p ≤ sobolevConjugateExp N q :=
  (eq_or_lt_of_le hpq).elim (· ▸ le_rfl) fun h ↦ (sobolevConjugateExp_strictMono hp h hqN).le

/-- Reciprocal identity `(sobolevConjugateExp N p)⁻¹ = p⁻¹ - (N : ℝ)⁻¹` for `0 < p < N`. -/
theorem inv_sobolevConjugateExp_eq {N : ℕ} {p : ℝ} (hp : 0 < p) (hpN : p < (N : ℝ)) :
    (sobolevConjugateExp N p)⁻¹ = p⁻¹ - (N : ℝ)⁻¹ := by
  rw [sobolevConjugateExp_def, inv_div]; field_simp [hp.ne', (lt_trans hp hpN).ne']
end SobolevConjugateExponent

section Definitions
/-- The inverse of the Donaldson–Trudinger Sobolev conjugate $N$-function in dimension `N`. -/
def sobolevConjugateInv (N : ℕ) (Φ : ℝ → ℝ) (s : ℝ) : ℝ :=
  ∫ τ in (0 : ℝ)..|s|, nFunctionInv Φ τ * τ ^ (-(((N : ℝ) + 1) / (N : ℝ)))

theorem sobolevConjugateInv_def (N : ℕ) (Φ : ℝ → ℝ) (s : ℝ) : sobolevConjugateInv N Φ s =
    ∫ τ in (0 : ℝ)..|s|, nFunctionInv Φ τ * τ ^ (-(((N : ℝ) + 1) / (N : ℝ))) := (rfl)

@[simp, grind =] theorem sobolevConjugateInv_zero (N : ℕ) (Φ : ℝ → ℝ) :
    sobolevConjugateInv N Φ 0 = 0 := by simp [sobolevConjugateInv_def]

@[simp, grind =] theorem sobolevConjugateInv_neg (N : ℕ) (Φ : ℝ → ℝ) (s : ℝ) :
    sobolevConjugateInv N Φ (-s) = sobolevConjugateInv N Φ s := by simp [sobolevConjugateInv_def]

@[simp, grind =] theorem sobolevConjugateInv_abs (N : ℕ) (Φ : ℝ → ℝ) (s : ℝ) :
    sobolevConjugateInv N Φ |s| = sobolevConjugateInv N Φ s := by simp [sobolevConjugateInv_def]

theorem sobolevConjugateInv_of_nonneg (N : ℕ) (Φ : ℝ → ℝ) {s : ℝ} (hs : 0 ≤ s) :
    sobolevConjugateInv N Φ s =
      ∫ τ in (0 : ℝ)..s, nFunctionInv Φ τ * τ ^ (-(((N : ℝ) + 1) / (N : ℝ))) := by
  rw [sobolevConjugateInv_def, abs_of_nonneg hs]

/-- The Donaldson–Trudinger Sobolev conjugate $N$-function `Φ_*` in dimension `N`. -/
def sobolevConjugate (N : ℕ) (Φ : ℝ → ℝ) (t : ℝ) : ℝ :=
  if t = 0 then 0 else sSup {s : ℝ | 0 ≤ s ∧ sobolevConjugateInv N Φ s ≤ |t|}

theorem sobolevConjugate_def (N : ℕ) (Φ : ℝ → ℝ) (t : ℝ) : sobolevConjugate N Φ t =
    if t = 0 then 0 else sSup {s : ℝ | 0 ≤ s ∧ sobolevConjugateInv N Φ s ≤ |t|} := (rfl)

@[simp, grind =] theorem sobolevConjugate_zero (N : ℕ) (Φ : ℝ → ℝ) :
    sobolevConjugate N Φ 0 = 0 := by simp [sobolevConjugate_def]

@[simp, grind =] theorem sobolevConjugate_neg (N : ℕ) (Φ : ℝ → ℝ) (t : ℝ) :
    sobolevConjugate N Φ (-t) = sobolevConjugate N Φ t := by simp [sobolevConjugate_def]

theorem sobolevConjugate_even (N : ℕ) (Φ : ℝ → ℝ) : Function.Even (sobolevConjugate N Φ) :=
  sobolevConjugate_neg N Φ

@[simp, grind =] theorem sobolevConjugate_abs (N : ℕ) (Φ : ℝ → ℝ) (t : ℝ) :
    sobolevConjugate N Φ |t| = sobolevConjugate N Φ t := by simp [sobolevConjugate_def]

/-- The density `ϕ_*` generating `sobolevConjugate N Φ` via `t * ϕ_*(t) = Φ_*'(t)` on `(0, ∞)`. -/
def sobolevConjugateDensity (N : ℕ) (Φ : ℝ → ℝ) (t : ℝ) : ℝ :=
  if 0 < t then (sobolevConjugate N Φ t) ^ (((N : ℝ) + 1) / (N : ℝ)) /
    (t * nFunctionInv Φ (sobolevConjugate N Φ t)) else 0

theorem sobolevConjugateDensity_def (N : ℕ) (Φ : ℝ → ℝ) (t : ℝ) : sobolevConjugateDensity N Φ t =
    if 0 < t then (sobolevConjugate N Φ t) ^ (((N : ℝ) + 1) / (N : ℝ)) /
      (t * nFunctionInv Φ (sobolevConjugate N Φ t)) else 0 := (rfl)

theorem sobolevConjugateDensity_of_nonpos (N : ℕ) (Φ : ℝ → ℝ) {t : ℝ} (ht : t ≤ 0) :
    sobolevConjugateDensity N Φ t = 0 := ite_eq_right_iff.2 fun h ↦ absurd h (not_lt.2 ht)

/-- The Donaldson–Trudinger $C^1$ power transform `(sobolevConjugate N Φ t) ^ ((N - 1) / N)`. -/
def sobolevPowerTransform (N : ℕ) (Φ : ℝ → ℝ) (t : ℝ) : ℝ :=
  (sobolevConjugate N Φ t) ^ (((N : ℝ) - 1) / (N : ℝ))

theorem sobolevPowerTransform_def (N : ℕ) (Φ : ℝ → ℝ) (t : ℝ) :
    sobolevPowerTransform N Φ t = (sobolevConjugate N Φ t) ^ (((N : ℝ) - 1) / (N : ℝ)) := (rfl)

@[simp, grind =] theorem sobolevPowerTransform_neg (N : ℕ) (Φ : ℝ → ℝ) (t : ℝ) :
    sobolevPowerTransform N Φ (-t) = sobolevPowerTransform N Φ t := by
  simp [sobolevPowerTransform_def]

@[simp, grind =] theorem sobolevPowerTransform_abs (N : ℕ) (Φ : ℝ → ℝ) (t : ℝ) :
    sobolevPowerTransform N Φ |t| = sobolevPowerTransform N Φ t := by
  simp [sobolevPowerTransform_def]

/-- For `2 ≤ N`, `sobolevPowerTransform N Φ 0 = 0`. -/
theorem sobolevPowerTransform_zero {N : ℕ} (hN : 2 ≤ N) (Φ : ℝ → ℝ) :
    sobolevPowerTransform N Φ 0 = 0 := by
  have hN1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (lt_of_lt_of_le one_lt_two hN)
  rw [sobolevPowerTransform_def, sobolevConjugate_zero,
    Real.zero_rpow (div_pos (sub_pos.2 hN1) (lt_trans zero_lt_one hN1)).ne']

/-- Explicit global derivative of `sobolevPowerTransform N Φ`. -/
def sobolevPowerTransformDeriv (N : ℕ) (Φ : ℝ → ℝ) (t : ℝ) : ℝ :=
  if t = 0 then 0 else (if 0 < t then (1 : ℝ) else -1) * (((N : ℝ) - 1) / (N : ℝ)) *
    (sobolevConjugate N Φ t / nFunctionInv Φ (sobolevConjugate N Φ t))

theorem sobolevPowerTransformDeriv_def (N : ℕ) (Φ : ℝ → ℝ) (t : ℝ) :
    sobolevPowerTransformDeriv N Φ t = if t = 0 then 0 else (if 0 < t then (1 : ℝ) else -1) *
      (((N : ℝ) - 1) / (N : ℝ)) *
      (sobolevConjugate N Φ t / nFunctionInv Φ (sobolevConjugate N Φ t)) := (rfl)

@[simp, grind =] theorem sobolevPowerTransformDeriv_zero (N : ℕ) (Φ : ℝ → ℝ) :
    sobolevPowerTransformDeriv N Φ 0 = 0 := by simp [sobolevPowerTransformDeriv_def]

theorem sobolevPowerTransformDeriv_neg (N : ℕ) (Φ : ℝ → ℝ) (t : ℝ) :
    sobolevPowerTransformDeriv N Φ (-t) = -sobolevPowerTransformDeriv N Φ t := by
  rw [sobolevPowerTransformDeriv_def, sobolevPowerTransformDeriv_def]
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · simp [ht.ne, not_lt.2 ht.le, neg_pos.2 ht]
  · simp
  · simp [ht.ne', ht, not_lt.2 (neg_nonpos.2 ht.le)]

private lemma nFunctionInv_pos_of_pos {Φ : ℝ → ℝ} (hΦ : IsNFunction Φ) {s : ℝ} (hs : 0 < s) :
    0 < nFunctionInv Φ s := by
  simpa [nFunctionInv_zero] using hΦ.strictMonoOn_nFunctionInv le_rfl hs.le hs

private lemma monotoneOn_div_nFunctionInv {Φ : ℝ → ℝ} (hΦ : IsNFunction Φ) :
    MonotoneOn (fun s : ℝ ↦ s / nFunctionInv Φ s) (Ioi 0) := fun s₁ hs₁ s₂ hs₂ h12 ↦ by
  have hu₁ := nFunctionInv_pos_of_pos hΦ hs₁; have hu₂ := nFunctionInv_pos_of_pos hΦ hs₂
  have hsec := hΦ.le_div_mul_of_le hu₁.le
    (hΦ.strictMonoOn_nFunctionInv.monotoneOn hs₁.le hs₂.le h12) hu₂
  rw [hΦ.apply_nFunctionInv hs₁.le, hΦ.apply_nFunctionInv hs₂.le] at hsec
  have hmul := mul_le_mul_of_nonneg_right hsec hu₂.le
  rw [div_mul_eq_mul_div, div_mul_cancel₀ _ hu₂.ne', mul_comm (nFunctionInv Φ s₁)] at hmul
  exact (div_le_div_iff₀ hu₁ hu₂).2 hmul

private lemma tendsto_div_nFunctionInv_zero {Φ : ℝ → ℝ} (hΦ : IsNFunction Φ) :
    Tendsto (fun s : ℝ ↦ s / nFunctionInv Φ s) (𝓝[>] 0) (𝓝 0) :=
  (hΦ.tendsto_div_nhdsWithin_zero.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    (by simpa [nFunctionInv_zero] using ((hΦ.continuous_nFunctionInv.continuousAt
      (x := (0 : ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))))
    (eventually_nhdsWithin_of_forall fun _ hs ↦ nFunctionInv_pos_of_pos hΦ hs))).congr'
    (eventually_nhdsWithin_of_forall fun s hs ↦ by
      dsimp only [Function.comp_apply]; rw [hΦ.apply_nFunctionInv hs.le])

private lemma exp_sub_add_one_eq_inv {N : ℕ} {p : ℝ} (hp : 0 < p) (hpN : p < (N : ℝ)) :
    1 / p - ((N : ℝ) + 1) / (N : ℝ) + 1 = (sobolevConjugateExp N p)⁻¹ := by
  rw [inv_sobolevConjugateExp_eq hp hpN]; field_simp [hp.ne', (lt_trans hp hpN).ne']; ring

private lemma exp_sub_gt_neg_one {N : ℕ} {p : ℝ} (hp : 0 < p) (hpN : p < (N : ℝ)) :
    -1 < 1 / p - ((N : ℝ) + 1) / (N : ℝ) := by
  linarith [exp_sub_add_one_eq_inv hp hpN, inv_pos.2 (sobolevConjugateExp_pos hp hpN)]

private lemma integral_rpow_zero_one_eq_sobolevConjugateExp {N : ℕ} {p : ℝ} (hp : 0 < p)
    (hpN : p < (N : ℝ)) :
    ∫ u in (0 : ℝ)..1, u ^ (1 / p - ((N : ℝ) + 1) / (N : ℝ)) = sobolevConjugateExp N p := by
  rw [integral_rpow (Or.inl (exp_sub_gt_neg_one hp hpN)), Real.one_rpow, Real.zero_rpow
    (by linarith [exp_sub_gt_neg_one hp hpN]), sub_zero, exp_sub_add_one_eq_inv hp hpN, one_div,
    inv_inv]

private lemma continuousOn_sobolevConjugateInv_integrand {N : ℕ} {Φ : ℝ → ℝ} (hΦ : IsNFunction Φ) :
    ContinuousOn (fun τ : ℝ ↦ nFunctionInv Φ τ * τ ^ (-(((N : ℝ) + 1) / (N : ℝ)))) (Ioi 0) :=
  hΦ.continuous_nFunctionInv.continuousOn.mul
    (ContinuousOn.rpow_const continuousOn_id fun _ hx ↦ Or.inl (ne_of_gt hx))

private lemma sobolevConjugateInv_eq_mul_integral_unit {N : ℕ} {Φ : ℝ → ℝ} (hN : (N : ℝ) ≠ 0)
    {s : ℝ} (hs : 0 < s) : sobolevConjugateInv N Φ s = s ^ (-(1 / (N : ℝ))) *
      ∫ u in (0 : ℝ)..1, nFunctionInv Φ (s * u) * u ^ (-(((N : ℝ) + 1) / (N : ℝ))) := by
  rw [sobolevConjugateInv_of_nonneg N Φ hs.le]
  have hsub := intervalIntegral.smul_integral_comp_mul_left
    (f := fun τ : ℝ ↦ nFunctionInv Φ τ * τ ^ (-(((N : ℝ) + 1) / (N : ℝ)))) (a := 0) (b := 1) s
  rw [mul_zero, mul_one, smul_eq_mul] at hsub
  rw [← hsub, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  refine integral_congr fun u hu ↦ ?_; rw [uIcc_of_le zero_le_one] at hu
  rcases eq_or_lt_of_le hu.1 with rfl | hu_pos; · simp
  rw [Real.mul_rpow hs.le hu_pos.le]
  have hpow : s * s ^ (-(((N : ℝ) + 1) / (N : ℝ))) = s ^ (-(1 / (N : ℝ))) := by
    rw [mul_comm, ← Real.rpow_add_one hs.ne']; congr 1; field_simp [hN]; ring
  linear_combination (nFunctionInv Φ (s * u) * u ^ (-(((N : ℝ) + 1) / (N : ℝ)))) * hpow
end Definitions

section ScalingTheory
variable {N : ℕ} {Φ : ℝ → ℝ} {ℓ m : ℝ}
  (hΦ : IsNFunction Φ) (hℓ : 0 < ℓ) (hℓm : ℓ ≤ m) (hmN : m < (N : ℝ)) (hsc : HasScalingBounds Φ ℓ m)
include hΦ hℓ hℓm hmN hsc
/-- Under `HasScalingBounds Φ ℓ m` (`0 < ℓ ≤ m < N`), the integrand is `IntervalIntegrable`. -/
theorem intervalIntegrable_sobolevConjugateInv_integrand {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    IntervalIntegrable (fun τ : ℝ ↦ nFunctionInv Φ τ * τ ^ (-(((N : ℝ) + 1) / (N : ℝ))))
      volume a b := by
  have hm := lt_of_lt_of_le hℓ hℓm
  have h0 : ∀ s ≥ 0, IntervalIntegrable
      (fun τ : ℝ ↦ nFunctionInv Φ τ * τ ^ (-(((N : ℝ) + 1) / (N : ℝ)))) volume 0 s := fun s hs ↦ by
    rcases eq_or_lt_of_le hs with rfl | hs_pos; · exact IntervalIntegrable.refl
    refine IntervalIntegrable.mono_fun' ((intervalIntegral.intervalIntegrable_rpow'
        (exp_sub_gt_neg_one hm hmN)).const_mul (nFunctionInv Φ s * s ^ (-(1 / m))))
      (((continuousOn_sobolevConjugateInv_integrand hΦ).mono
        (by rw [uIoc_of_le hs_pos.le]; exact fun _ hx ↦ hx.1)).aestronglyMeasurable
        measurableSet_uIoc) (ae_restrict_of_forall_mem measurableSet_uIoc fun τ hτ ↦ ?_)
    dsimp only; rw [uIoc_of_le hs_pos.le] at hτ
    have hinv := (hsc.nFunctionInv_mul_bounds hΦ hℓ hℓm hs_pos.le (div_pos hτ.1 hs_pos).le).2
    rw [mul_div_cancel₀ _ hs_pos.ne', simonenkoUpper_of_le_one (one_div_pos.2 hm)
      (one_div_le_one_div_of_le hℓ hℓm) (div_pos hτ.1 hs_pos).le ((div_le_one hs_pos).2 hτ.2)]
      at hinv
    rw [Real.norm_of_nonneg (mul_nonneg (hΦ.nFunctionInv_nonneg τ) (Real.rpow_nonneg hτ.1.le _))]
    refine (mul_le_mul_of_nonneg_right hinv (Real.rpow_nonneg hτ.1.le _)).trans_eq ?_
    rw [Real.div_rpow hτ.1.le hs_pos.le, div_eq_mul_inv, ← Real.rpow_neg hs_pos.le,
      show τ ^ (1 / m - ((N : ℝ) + 1) / (N : ℝ)) = τ ^ (1 / m) * τ ^ (-(((N : ℝ) + 1) / (N : ℝ))) by
        rw [← Real.rpow_add hτ.1, sub_eq_add_neg]]; ring
  exact (h0 a ha).symm.trans (h0 b hb)

/-- Two-sided comparison `ℓ* * s^(-1/N) * Φ⁻¹(s) ≤ Φ_*⁻¹(s) ≤ m* * s^(-1/N) * Φ⁻¹(s)` (`s > 0`). -/
theorem sobolevConjugateInv_bounds {s : ℝ} (hs : 0 < s) :
    sobolevConjugateExp N ℓ * (s ^ (-(1 / (N : ℝ))) * nFunctionInv Φ s) ≤
        sobolevConjugateInv N Φ s ∧ sobolevConjugateInv N Φ s ≤
        sobolevConjugateExp N m * (s ^ (-(1 / (N : ℝ))) * nFunctionInv Φ s) := by
  have hm := lt_of_lt_of_le hℓ hℓm; have hℓN := lt_of_le_of_lt hℓm hmN
  have hinv_le := one_div_le_one_div_of_le hℓ hℓm; have hinv_m := one_div_pos.2 hm
  have hpt_hi : ∀ {u : ℝ}, 0 < u → u ≤ 1 → nFunctionInv Φ (s * u) * u ^ (-(((N : ℝ) + 1) / (N : ℝ)))
      ≤ nFunctionInv Φ s * u ^ (1 / m - ((N : ℝ) + 1) / (N : ℝ)) := fun hu0 hu1 ↦ by
    have h2 := (hsc.nFunctionInv_mul_bounds hΦ hℓ hℓm hs.le hu0.le).2
    rw [simonenkoUpper_of_le_one hinv_m hinv_le hu0.le hu1] at h2
    exact (mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hu0.le _)).trans_eq
      (by rw [sub_eq_add_neg, Real.rpow_add hu0]; ring)
  have hint_m := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1)
    (exp_sub_gt_neg_one hm hmN)).const_mul (nFunctionInv Φ s)
  have hint_s : IntervalIntegrable
      (fun u : ℝ ↦ nFunctionInv Φ (s * u) * u ^ (-(((N : ℝ) + 1) / (N : ℝ)))) volume 0 1 :=
    IntervalIntegrable.mono_fun' hint_m
      ((((hΦ.continuous_nFunctionInv.comp (continuous_const.mul continuous_id)).continuousOn.mul
        (ContinuousOn.rpow_const continuousOn_id (s := Ioi 0) fun _ hx ↦
          Or.inl (ne_of_gt hx))).mono
          (by rw [uIoc_of_le zero_le_one]; exact fun _ hx ↦ hx.1)).aestronglyMeasurable
        measurableSet_uIoc) (ae_restrict_of_forall_mem measurableSet_uIoc fun u hu ↦ by
        dsimp only; rw [uIoc_of_le zero_le_one] at hu
        rw [Real.norm_of_nonneg
          (mul_nonneg (hΦ.nFunctionInv_nonneg _) (Real.rpow_nonneg hu.1.le _))]
        exact hpt_hi hu.1 hu.2)
  have hlo := integral_mono_on_of_le_Ioo zero_le_one ((intervalIntegral.intervalIntegrable_rpow'
      (a := 0) (b := 1) (exp_sub_gt_neg_one hℓ hℓN)).const_mul (nFunctionInv Φ s)) hint_s
    fun u hu ↦ by
      have h1 := (hsc.nFunctionInv_mul_bounds hΦ hℓ hℓm hs.le hu.1.le).1
      rw [simonenkoLower_of_le_one hinv_m hinv_le hu.1.le hu.2.le] at h1
      exact (by rw [sub_eq_add_neg, Real.rpow_add hu.1]; ring :
        nFunctionInv Φ s * u ^ (1 / ℓ - ((N : ℝ) + 1) / (N : ℝ)) =
          (u ^ (1 / ℓ) * nFunctionInv Φ s) * u ^ (-(((N : ℝ) + 1) / (N : ℝ)))).trans_le
        (mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hu.1.le _))
  have hhi := integral_mono_on_of_le_Ioo zero_le_one hint_s hint_m fun _ hu ↦ hpt_hi hu.1 hu.2.le
  rw [intervalIntegral.integral_const_mul,
    integral_rpow_zero_one_eq_sobolevConjugateExp hℓ hℓN] at hlo
  rw [intervalIntegral.integral_const_mul,
    integral_rpow_zero_one_eq_sobolevConjugateExp hm hmN] at hhi
  rw [sobolevConjugateInv_eq_mul_integral_unit (lt_trans hm hmN).ne' hs]
  have hs_nn := Real.rpow_nonneg hs.le (-(1 / (N : ℝ)))
  exact ⟨by nlinarith [mul_le_mul_of_nonneg_left hlo hs_nn],
    by nlinarith [mul_le_mul_of_nonneg_left hhi hs_nn]⟩

/-- Exact derivative of `sobolevConjugateInv N Φ` at every `s > 0`. -/
theorem hasDerivAt_sobolevConjugateInv {s : ℝ} (hs : 0 < s) : HasDerivAt (sobolevConjugateInv N Φ)
    (nFunctionInv Φ s * s ^ (-(((N : ℝ) + 1) / (N : ℝ)))) s :=
  (integral_hasDerivAt_right
    (intervalIntegrable_sobolevConjugateInv_integrand hΦ hℓ hℓm hmN hsc le_rfl hs.le)
    (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioi
      (continuousOn_sobolevConjugateInv_integrand hΦ) s hs)
    ((continuousOn_sobolevConjugateInv_integrand hΦ).continuousAt
      (Ioi_mem_nhds hs))).congr_of_eventuallyEq
    (Eventually.mono (Ioi_mem_nhds hs) fun _ hx ↦ sobolevConjugateInv_of_nonneg N Φ hx.le)

/-- Simonenko differential bounds `(1 / m*) * Φ_*⁻¹(s) ≤ s * (Φ_*⁻¹)'(s) ≤ (1 / ℓ*) * Φ_*⁻¹(s)`. -/
theorem sobolevConjugateInv_deriv_bounds {s : ℝ} (hs : 0 < s) :
    1 / sobolevConjugateExp N m * sobolevConjugateInv N Φ s ≤
        (nFunctionInv Φ s * s ^ (-(((N : ℝ) + 1) / (N : ℝ)))) * s ∧
      (nFunctionInv Φ s * s ^ (-(((N : ℝ) + 1) / (N : ℝ)))) * s ≤
        1 / sobolevConjugateExp N ℓ * sobolevConjugateInv N Φ s := by
  have hm := lt_of_lt_of_le hℓ hℓm; have hN : (N : ℝ) ≠ 0 := (lt_trans hm hmN).ne'
  have hpow : s ^ (-(((N : ℝ) + 1) / (N : ℝ))) * s = s ^ (-(1 / (N : ℝ))) := by
    rw [← Real.rpow_add_one hs.ne']; congr 1; field_simp [hN]; ring
  rw [show (nFunctionInv Φ s * s ^ (-(((N : ℝ) + 1) / (N : ℝ)))) * s =
    s ^ (-(1 / (N : ℝ))) * nFunctionInv Φ s by linear_combination nFunctionInv Φ s * hpow]
  obtain ⟨hlo, hhi⟩ := sobolevConjugateInv_bounds hΦ hℓ hℓm hmN hsc hs
  exact ⟨by rwa [one_div (sobolevConjugateExp N m),
      inv_mul_le_iff₀ (sobolevConjugateExp_pos hm hmN)],
    by rwa [one_div (sobolevConjugateExp N ℓ),
      le_inv_mul_iff₀ (sobolevConjugateExp_pos hℓ (lt_of_le_of_lt hℓm hmN))]⟩

/-- Nonnegativity of `sobolevConjugateInv N Φ` on `ℝ`. -/
theorem sobolevConjugateInv_nonneg (s : ℝ) : 0 ≤ sobolevConjugateInv N Φ s := by
  rw [← sobolevConjugateInv_abs]
  rcases eq_or_lt_of_le (abs_nonneg s) with h0 | hpos; · rw [← h0, sobolevConjugateInv_zero]
  exact le_trans (mul_nonneg (sobolevConjugateExp_pos hℓ (lt_of_le_of_lt hℓm hmN)).le
    (mul_nonneg (Real.rpow_nonneg hpos.le _) (hΦ.nFunctionInv_nonneg _)))
    (sobolevConjugateInv_bounds hΦ hℓ hℓm hmN hsc hpos).1

/-- Strict positivity of `sobolevConjugateInv N Φ s` for every `s ≠ 0`. -/
theorem sobolevConjugateInv_pos {s : ℝ} (hs : s ≠ 0) : 0 < sobolevConjugateInv N Φ s := by
  rw [← sobolevConjugateInv_abs]; have habs : 0 < |s| := abs_pos.2 hs
  exact lt_of_lt_of_le (mul_pos (sobolevConjugateExp_pos hℓ (lt_of_le_of_lt hℓm hmN))
    (mul_pos (Real.rpow_pos_of_pos habs _) (nFunctionInv_pos_of_pos hΦ habs)))
    (sobolevConjugateInv_bounds hΦ hℓ hℓm hmN hsc habs).1

/-- Zero-set characterization: `sobolevConjugateInv N Φ s = 0 ↔ s = 0`. -/
theorem sobolevConjugateInv_eq_zero_iff (s : ℝ) : sobolevConjugateInv N Φ s = 0 ↔ s = 0 :=
  ⟨fun h ↦ by_contra fun hs ↦ (sobolevConjugateInv_pos hΦ hℓ hℓm hmN hsc hs).ne' h,
    fun h ↦ by rw [h, sobolevConjugateInv_zero]⟩

/-- Strict monotonicity of `sobolevConjugateInv N Φ` on `[0, ∞)`. -/
theorem strictMonoOn_sobolevConjugateInv : StrictMonoOn (sobolevConjugateInv N Φ) (Ici 0) := by
  have hd := fun {x : ℝ} (hx : 0 < x) ↦ hasDerivAt_sobolevConjugateInv hΦ hℓ hℓm hmN hsc hx
  have hpos := strictMonoOn_of_deriv_pos (convex_Ioi 0)
    (fun _ hx ↦ (hd hx).continuousAt.continuousWithinAt)
    (by rw [interior_Ioi]; intro x hx; rw [(hd hx).deriv]
        exact mul_pos (nFunctionInv_pos_of_pos hΦ hx) (Real.rpow_pos_of_pos hx _))
  intro a ha b _ hab; rcases eq_or_lt_of_le ha with rfl | ha_pos
  · rw [sobolevConjugateInv_zero]; exact sobolevConjugateInv_pos hΦ hℓ hℓm hmN hsc hab.ne'
  · exact hpos ha_pos (lt_trans ha_pos hab) hab

/-- Global continuity of `sobolevConjugateInv N Φ` on `ℝ`. -/
@[fun_prop] theorem continuous_sobolevConjugateInv : Continuous (sobolevConjugateInv N Φ) := by
  have hcont_Ici : ContinuousOn (sobolevConjugateInv N Φ) (Ici 0) := fun s hs ↦ by
    have hprim := intervalIntegral.continuousOn_primitive_interval'
      (intervalIntegrable_sobolevConjugateInv_integrand hΦ hℓ hℓm hmN hsc le_rfl
        (by linarith [mem_Ici.1 hs])) (left_mem_uIcc (a := (0 : ℝ)) (b := s + 1))
    rw [uIcc_of_le (by linarith [mem_Ici.1 hs] : (0 : ℝ) ≤ s + 1)] at hprim
    exact ((hprim.congr fun x hx ↦ sobolevConjugateInv_of_nonneg N Φ hx.1) s
      ⟨mem_Ici.1 hs, by linarith⟩).mono_of_mem_nhdsWithin
      (inter_mem_nhdsWithin (Ici 0) (Iic_mem_nhds (by linarith)))
  exact (hcont_Ici.comp_continuous continuous_abs abs_nonneg).congr (sobolevConjugateInv_abs N Φ)

/-- Coercivity: `sobolevConjugateInv N Φ s → +∞` as `s → +∞`. -/
theorem tendsto_sobolevConjugateInv_atTop : Tendsto (sobolevConjugateInv N Φ) atTop atTop := by
  have hm := lt_of_lt_of_le hℓ hℓm; have hN : (N : ℝ) ≠ 0 := (lt_trans hm hmN).ne'
  refine tendsto_atTop_mono' atTop ?_ (Tendsto.const_mul_atTop
    (mul_pos (sobolevConjugateExp_pos hℓ (lt_of_le_of_lt hℓm hmN))
      (nFunctionInv_pos_of_pos hΦ zero_lt_one))
    (tendsto_rpow_atTop (inv_pos.2 (sobolevConjugateExp_pos hm hmN))))
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with s hs1
  have hs_pos := lt_of_lt_of_le zero_lt_one hs1
  have hinv := (hsc.nFunctionInv_mul_bounds hΦ hℓ hℓm zero_le_one hs_pos.le).1
  rw [one_mul, simonenkoLower_of_one_le (one_div_le_one_div_of_le hℓ hℓm) hs1] at hinv
  have hpow : s ^ (-(1 / (N : ℝ))) * s ^ (1 / m) = s ^ (sobolevConjugateExp N m)⁻¹ := by
    rw [← Real.rpow_add hs_pos, inv_sobolevConjugateExp_eq hm hmN]; congr 1; field_simp [hm.ne', hN]
    ring
  have h2 := mul_le_mul_of_nonneg_left hinv (mul_nonneg (sobolevConjugateExp_pos hℓ
    (lt_of_le_of_lt hℓm hmN)).le (Real.rpow_nonneg hs_pos.le (-(1 / (N : ℝ)))))
  calc sobolevConjugateExp N ℓ * nFunctionInv Φ 1 * s ^ (sobolevConjugateExp N m)⁻¹
      = sobolevConjugateExp N ℓ * (s ^ (-(1 / (N : ℝ))) * (s ^ (1 / m) * nFunctionInv Φ 1)) := by
        linear_combination (sobolevConjugateExp N ℓ * nFunctionInv Φ 1) * hpow.symm
    _ ≤ sobolevConjugateInv N Φ s := (by simpa [mul_assoc] using h2 : _ ≤ _).trans
        (sobolevConjugateInv_bounds hΦ hℓ hℓm hmN hsc hs_pos).1

/-- Surjectivity of `sobolevConjugateInv N Φ` from `[0, ∞)` onto `[0, ∞)`. -/
theorem surjOn_sobolevConjugateInv_Ici : SurjOn (sobolevConjugateInv N Φ) (Ici 0) (Ici 0) := by
  have h := intermediate_value_Ici (a := (0 : ℝ))
    (continuous_sobolevConjugateInv hΦ hℓ hℓm hmN hsc).continuousOn
    (tendsto_sobolevConjugateInv_atTop hΦ hℓ hℓm hmN hsc)
  rwa [sobolevConjugateInv_zero] at h

private lemma bddAbove_sobolevConjugate_sublevel (t : ℝ) :
    BddAbove {s : ℝ | 0 ≤ s ∧ sobolevConjugateInv N Φ s ≤ |t|} := by
  obtain ⟨M, hM⟩ := eventually_atTop.1
    (Filter.tendsto_atTop.1 (tendsto_sobolevConjugateInv_atTop hΦ hℓ hℓm hmN hsc) (|t| + 1))
  refine ⟨max M 0, fun s hs ↦ ?_⟩; by_contra hgt; push Not at hgt
  linarith [hM s (le_trans (le_max_left M 0) hgt.le), hs.2]

/-- Nonnegativity of `sobolevConjugate N Φ` on `ℝ`. -/
theorem sobolevConjugate_nonneg (t : ℝ) : 0 ≤ sobolevConjugate N Φ t := by
  rw [sobolevConjugate_def]; split_ifs with ht; · exact le_rfl
  exact le_csSup (bddAbove_sobolevConjugate_sublevel hΦ hℓ hℓm hmN hsc t)
    ⟨le_rfl, by rw [sobolevConjugateInv_zero]; exact abs_nonneg t⟩

/-- Right-inverse identity: `sobolevConjugateInv N Φ (sobolevConjugate N Φ t) = |t|`. -/
theorem sobolevConjugateInv_sobolevConjugate (t : ℝ) :
    sobolevConjugateInv N Φ (sobolevConjugate N Φ t) = |t| := by
  by_cases ht : t = 0; · simp [ht]
  obtain ⟨s₀, hs₀, heq⟩ := surjOn_sobolevConjugateInv_Ici hΦ hℓ hℓm hmN hsc (abs_nonneg t)
  suffices sobolevConjugate N Φ t = s₀ by rw [this, heq]
  rw [sobolevConjugate_def, ite_eq_right_iff.2 fun h ↦ absurd h ht]
  refine le_antisymm (csSup_le ⟨s₀, hs₀, heq.le⟩ fun s hs ↦ ?_)
    (le_csSup (bddAbove_sobolevConjugate_sublevel hΦ hℓ hℓm hmN hsc t) ⟨hs₀, heq.le⟩)
  by_contra hgt; push Not at hgt
  linarith [strictMonoOn_sobolevConjugateInv hΦ hℓ hℓm hmN hsc hs₀ hs.1 hgt, hs.2]

/-- Left-inverse identity: `sobolevConjugate N Φ (sobolevConjugateInv N Φ s) = |s|`. -/
theorem sobolevConjugate_sobolevConjugateInv (s : ℝ) :
    sobolevConjugate N Φ (sobolevConjugateInv N Φ s) = |s| :=
  (strictMonoOn_sobolevConjugateInv hΦ hℓ hℓm hmN hsc).injOn
    (sobolevConjugate_nonneg hΦ hℓ hℓm hmN hsc _) (abs_nonneg s)
    (by rw [sobolevConjugateInv_sobolevConjugate hΦ hℓ hℓm hmN hsc,
      abs_of_nonneg (sobolevConjugateInv_nonneg hΦ hℓ hℓm hmN hsc s), sobolevConjugateInv_abs])

/-- Strict monotonicity of `sobolevConjugate N Φ` on `[0, ∞)`. -/
theorem strictMonoOn_sobolevConjugate : StrictMonoOn (sobolevConjugate N Φ) (Ici 0) :=
    fun a ha b hb hab ↦ by
  by_contra hge; push Not at hge
  have h := (strictMonoOn_sobolevConjugateInv hΦ hℓ hℓm hmN hsc).monotoneOn
    (sobolevConjugate_nonneg hΦ hℓ hℓm hmN hsc b) (sobolevConjugate_nonneg hΦ hℓ hℓm hmN hsc a) hge
  rw [sobolevConjugateInv_sobolevConjugate hΦ hℓ hℓm hmN hsc,
    sobolevConjugateInv_sobolevConjugate hΦ hℓ hℓm hmN hsc, abs_of_nonneg ha, abs_of_nonneg hb] at h
  linarith

/-- Strict positivity of `sobolevConjugate N Φ t` for every `t ≠ 0`. -/
theorem sobolevConjugate_pos {t : ℝ} (ht : t ≠ 0) : 0 < sobolevConjugate N Φ t := by
  rw [← sobolevConjugate_abs, ← sobolevConjugate_zero N Φ]
  exact strictMonoOn_sobolevConjugate hΦ hℓ hℓm hmN hsc le_rfl (abs_nonneg t) (abs_pos.2 ht)

/-- Zero-set characterization: `sobolevConjugate N Φ t = 0 ↔ t = 0`. -/
theorem sobolevConjugate_eq_zero_iff (t : ℝ) : sobolevConjugate N Φ t = 0 ↔ t = 0 :=
  ⟨fun h ↦ by_contra fun ht ↦ (sobolevConjugate_pos hΦ hℓ hℓm hmN hsc ht).ne' h,
    fun h ↦ by rw [h, sobolevConjugate_zero]⟩

/-- Global continuity of `sobolevConjugate N Φ` on `ℝ`. -/
@[fun_prop] theorem continuous_sobolevConjugate : Continuous (sobolevConjugate N Φ) := by
  let g : ℝ → ℝ := fun t ↦ if t < 0 then t else sobolevConjugate N Φ t
  have hg_mono : Monotone g := fun a b hab ↦ by
    dsimp only [g]; split_ifs with ha hb hb
    · exact hab
    · exact ha.le.trans (sobolevConjugate_nonneg hΦ hℓ hℓm hmN hsc b)
    · linarith
    · exact (strictMonoOn_sobolevConjugate hΦ hℓ hℓm hmN hsc).monotoneOn
        (not_lt.1 ha) (not_lt.1 hb) hab
  have hg_surj : Function.Surjective g := fun y ↦
    (lt_or_ge y 0).elim (fun hy ↦ ⟨y, by simp [g, hy]⟩) fun hy ↦ ⟨sobolevConjugateInv N Φ y, by
      simp [g, not_lt.2 (sobolevConjugateInv_nonneg hΦ hℓ hℓm hmN hsc y),
        sobolevConjugate_sobolevConjugateInv hΦ hℓ hℓm hmN hsc, abs_of_nonneg hy]⟩
  exact ((hg_mono.continuous_of_surjective hg_surj).comp continuous_abs).congr fun t ↦ by
    simp [g, not_lt.2 (abs_nonneg t)]

/-- Coercivity of `sobolevConjugate N Φ`: `Φ_*(t) → +∞` as `t → +∞`. -/
theorem tendsto_sobolevConjugate_atTop : Tendsto (sobolevConjugate N Φ) atTop atTop :=
  Filter.tendsto_atTop.2 fun M ↦ eventually_atTop.2
    ⟨sobolevConjugateInv N Φ (max M 0), fun t ht ↦ by
      have hnn := sobolevConjugateInv_nonneg hΦ hℓ hℓm hmN hsc (max M 0)
      have hle := (strictMonoOn_sobolevConjugate hΦ hℓ hℓm hmN hsc).monotoneOn
        hnn (le_trans hnn ht) ht
      rw [sobolevConjugate_sobolevConjugateInv hΦ hℓ hℓm hmN hsc,
        abs_of_nonneg (le_max_right M 0)] at hle; linarith [le_max_left M 0]⟩

/-- Exact derivative of `sobolevConjugate N Φ` at every `t > 0`. -/
theorem hasDerivAt_sobolevConjugate {t : ℝ} (ht : 0 < t) :
    HasDerivAt (sobolevConjugate N Φ) ((sobolevConjugate N Φ t) ^ (((N : ℝ) + 1) / (N : ℝ)) /
      nFunctionInv Φ (sobolevConjugate N Φ t)) t := by
  set s := sobolevConjugate N Φ t; have hs := sobolevConjugate_pos hΦ hℓ hℓm hmN hsc ht.ne'
  convert (hasDerivAt_sobolevConjugateInv hΦ hℓ hℓm hmN hsc hs).of_local_left_inverse
    (continuous_sobolevConjugate hΦ hℓ hℓm hmN hsc).continuousAt
    (mul_pos (nFunctionInv_pos_of_pos hΦ hs) (Real.rpow_pos_of_pos hs _)).ne'
    (Eventually.mono (Ioi_mem_nhds ht) fun y hy ↦ by
      rw [sobolevConjugateInv_sobolevConjugate hΦ hℓ hℓm hmN hsc, abs_of_pos hy]) using 1
  rw [mul_inv, Real.rpow_neg hs.le, inv_inv, div_eq_mul_inv, mul_comm]

private lemma tendsto_sobolevConjugate_nhdsNE_zero :
    Tendsto (sobolevConjugate N Φ) (𝓝[≠] 0) (𝓝[>] 0) :=
  tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    (by simpa [sobolevConjugate_zero] using ((continuous_sobolevConjugate hΦ hℓ hℓm hmN
      hsc).continuousAt (x := (0 : ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s := ({0}ᶜ))))
    (eventually_nhdsWithin_of_forall fun _ hx ↦ sobolevConjugate_pos hΦ hℓ hℓm hmN hsc hx)

private lemma mul_sobolevConjugateDensity_eq {t : ℝ} (ht : 0 < t) :
    t * sobolevConjugateDensity N Φ t = (sobolevConjugate N Φ t /
      nFunctionInv Φ (sobolevConjugate N Φ t)) * (sobolevConjugate N Φ t) ^ (1 / (N : ℝ)) := by
  have hN : (N : ℝ) ≠ 0 := (lt_trans (lt_of_lt_of_le hℓ hℓm) hmN).ne'
  set s := sobolevConjugate N Φ t; have hs := sobolevConjugate_pos hΦ hℓ hℓm hmN hsc ht.ne'
  rw [sobolevConjugateDensity_def, ite_eq_left_iff.2 fun h ↦ absurd ht h, ← mul_div_assoc,
    mul_div_mul_left _ _ ht.ne', show s ^ (((N : ℝ) + 1) / (N : ℝ)) = s * s ^ (1 / (N : ℝ)) by
      rw [show ((N : ℝ) + 1) / (N : ℝ) = 1 + 1 / (N : ℝ) by field_simp [hN],
        Real.rpow_add hs, Real.rpow_one], mul_div_right_comm]

/-- Strict monotonicity of `t ↦ t * sobolevConjugateDensity N Φ t` on `(0, ∞)`. -/
theorem strictMonoOn_mul_sobolevConjugateDensity :
    StrictMonoOn (fun t ↦ t * sobolevConjugateDensity N Φ t) (Ioi 0) := fun a ha b hb hab ↦ by
  have hN : 0 < (N : ℝ) := lt_trans (lt_of_lt_of_le hℓ hℓm) hmN; dsimp only
  rw [mul_sobolevConjugateDensity_eq hΦ hℓ hℓm hmN hsc ha,
    mul_sobolevConjugateDensity_eq hΦ hℓ hℓm hmN hsc hb]
  have hsa := sobolevConjugate_pos hΦ hℓ hℓm hmN hsc ha.ne'
  have hsb := sobolevConjugate_pos hΦ hℓ hℓm hmN hsc hb.ne'
  have hsab := strictMonoOn_sobolevConjugate hΦ hℓ hℓm hmN hsc ha.le hb.le hab
  exact (mul_le_mul_of_nonneg_right (monotoneOn_div_nFunctionInv hΦ hsa hsb hsab.le)
    (Real.rpow_pos_of_pos hsa _).le).trans_lt (mul_lt_mul_of_pos_left
      (Real.rpow_lt_rpow hsa.le hsab (one_div_pos.2 hN))
      (div_pos hsb (nFunctionInv_pos_of_pos hΦ hsb)))

/-- `sobolevConjugateDensity N Φ` is an $N$-function density (`0 < ℓ ≤ m < N`). -/
theorem isNFunctionDensity_sobolevConjugateDensity :
    IsNFunctionDensity (sobolevConjugateDensity N Φ) := by
  have hN : 0 < (N : ℝ) := lt_trans (lt_of_lt_of_le hℓ hℓm) hmN
  have hcont_s := continuous_sobolevConjugate hΦ hℓ hℓm hmN hsc; rw [isNFunctionDensity_iff]
  refine ⟨?_, ?_, (strictMonoOn_mul_sobolevConjugateDensity hΦ hℓ hℓm hmN hsc).monotoneOn, ?_, ?_⟩
  · exact (ContinuousOn.div (hcont_s.continuousOn.rpow_const (p := ((N : ℝ) + 1) / (N : ℝ))
        fun _ hx ↦ Or.inl (sobolevConjugate_pos hΦ hℓ hℓm hmN hsc (ne_of_gt hx)).ne')
      (continuousOn_id.mul (hΦ.continuous_nFunctionInv.comp hcont_s).continuousOn)
      fun _ hx ↦ (mul_pos hx (nFunctionInv_pos_of_pos hΦ
        (sobolevConjugate_pos hΦ hℓ hℓm hmN hsc (ne_of_gt hx)))).ne').congr fun _ ht ↦ by
      rw [sobolevConjugateDensity_def, ite_eq_left_iff.2 fun h ↦ absurd (mem_Ioi.1 ht) h]; rfl
  · intro t ht; rw [sobolevConjugateDensity_def, ite_eq_left_iff.2 fun h ↦ absurd ht h]
    have hs := sobolevConjugate_pos hΦ hℓ hℓm hmN hsc ht.ne'
    exact div_pos (Real.rpow_pos_of_pos hs _) (mul_pos ht (nFunctionInv_pos_of_pos hΦ hs))
  · have hs_t : Tendsto (sobolevConjugate N Φ) (𝓝[>] 0) (𝓝[>] 0) :=
      (tendsto_sobolevConjugate_nhdsNE_zero hΦ hℓ hℓm hmN hsc).mono_left
        (nhdsWithin_mono 0 fun _ (hx : 0 < _) ↦ ne_of_gt hx)
    have hr := (Real.continuousAt_rpow_const 0 (1 / (N : ℝ)) (Or.inr (one_div_pos.2 hN).le)).tendsto
    rw [Real.zero_rpow (one_div_pos.2 hN).ne'] at hr
    simpa [mul_zero] using (((tendsto_div_nFunctionInv_zero hΦ).comp hs_t).mul
      (hr.comp (hs_t.mono_right nhdsWithin_le_nhds))).congr' (eventually_nhdsWithin_of_forall
        fun _ ht ↦ (mul_sobolevConjugateDensity_eq hΦ hℓ hℓm hmN hsc ht).symm)
  · have hs_top := tendsto_sobolevConjugate_atTop hΦ hℓ hℓm hmN hsc
    have h1 : Tendsto (fun t : ℝ ↦
        sobolevConjugate N Φ t / nFunctionInv Φ (sobolevConjugate N Φ t)) atTop atTop :=
      (hΦ.tendsto_div_atTop.comp (hΦ.tendsto_nFunctionInv_atTop.comp hs_top)).congr'
        ((hs_top.eventually (eventually_ge_atTop (0 : ℝ))).mono fun t ht ↦ by
          dsimp only [Function.comp_apply]; rw [hΦ.apply_nFunctionInv ht])
    refine (tendsto_atTop_mono' atTop ?_ h1).congr' ((eventually_gt_atTop (0 : ℝ)).mono fun _ ht ↦
      (mul_sobolevConjugateDensity_eq hΦ hℓ hℓm hmN hsc ht).symm)
    filter_upwards [eventually_gt_atTop (0 : ℝ), ((tendsto_rpow_atTop (one_div_pos.2 hN)).comp
      hs_top).eventually (eventually_ge_atTop (1 : ℝ))] with t ht h2ge
    have hs := sobolevConjugate_pos hΦ hℓ hℓm hmN hsc ht.ne'
    exact le_mul_of_one_le_right (div_nonneg hs.le (nFunctionInv_pos_of_pos hΦ hs).le) h2ge

/-- Density representation `Φ_* = nFunctionOfDensity ϕ_*` (`sobolevConjugateDensity N Φ`). -/
theorem sobolevConjugate_eq_nFunctionOfDensity :
    sobolevConjugate N Φ = nFunctionOfDensity (sobolevConjugateDensity N Φ) := by
  have hdens := isNFunctionDensity_sobolevConjugateDensity hΦ hℓ hℓm hmN hsc
  ext t; rw [← sobolevConjugate_abs, ← nFunctionOfDensity_abs]
  rcases eq_or_lt_of_le (abs_nonneg t) with h0 | ht_pos; · simp [← h0]
  obtain ⟨_, _, hc⟩ := exists_hasDerivAt_eq_slope
    (fun x ↦ sobolevConjugate N Φ x - nFunctionOfDensity (sobolevConjugateDensity N Φ) x)
    (fun _ ↦ 0) ht_pos
    ((continuous_sobolevConjugate hΦ hℓ hℓm hmN hsc).sub hdens.isNFunction.continuous).continuousOn
    fun x hx ↦ by
      have h2 := hdens.hasDerivAt hx.1
      rw [sobolevConjugateDensity_def, ite_eq_left_iff.2 fun h ↦ absurd hx.1 h, ← mul_div_assoc,
        mul_div_mul_left _ _ hx.1.ne'] at h2
      simpa [sub_self] using (hasDerivAt_sobolevConjugate hΦ hℓ hℓm hmN hsc hx.1).fun_sub h2
  rw [sobolevConjugate_zero, nFunctionOfDensity_zero, sub_self, sub_zero, sub_zero, eq_comm,
    div_eq_zero_iff] at hc
  exact sub_eq_zero.1 (hc.resolve_right ht_pos.ne')

/-- **The Donaldson–Trudinger Sobolev conjugate `sobolevConjugate N Φ` is an $N$-function.** -/
theorem isNFunction_sobolevConjugate : IsNFunction (sobolevConjugate N Φ) := by
  rw [sobolevConjugate_eq_nFunctionOfDensity hΦ hℓ hℓm hmN hsc]
  exact (isNFunctionDensity_sobolevConjugateDensity hΦ hℓ hℓm hmN hsc).isNFunction

/-- **Simonenko index bounds for `sobolevConjugate N Φ`** with exponents `(ℓ*, m*)`. -/
theorem hasSimonenkoBounds_sobolevConjugate : HasSimonenkoBounds (sobolevConjugateDensity N Φ)
    (sobolevConjugate N Φ) (sobolevConjugateExp N ℓ) (sobolevConjugateExp N m) := by
  have hN : (N : ℝ) ≠ 0 := (lt_trans (lt_of_lt_of_le hℓ hℓm) hmN).ne'
  rw [hasSimonenkoBounds_iff]; intro t ht
  set s := sobolevConjugate N Φ t; have hs := sobolevConjugate_pos hΦ hℓ hℓm hmN hsc ht.ne'
  have hinv_pos := nFunctionInv_pos_of_pos hΦ hs
  obtain ⟨hlo, hhi⟩ := sobolevConjugateInv_bounds hΦ hℓ hℓm hmN hsc hs
  rw [sobolevConjugateInv_sobolevConjugate hΦ hℓ hℓm hmN hsc, abs_of_pos ht] at hlo hhi
  have hfac_pos : 0 < s ^ (-(1 / (N : ℝ))) * nFunctionInv Φ s :=
    mul_pos (Real.rpow_pos_of_pos hs _) hinv_pos
  rw [show sobolevConjugateDensity N Φ t * t ^ 2 =
      t * (s / (s ^ (-(1 / (N : ℝ))) * nFunctionInv Φ s)) by
    rw [sobolevConjugateDensity_def, ite_eq_left_iff.2 fun h ↦ absurd ht h]
    change s ^ (((N : ℝ) + 1) / (N : ℝ)) / (t * nFunctionInv Φ s) * t ^ 2 = _
    rw [show s ^ (((N : ℝ) + 1) / (N : ℝ)) = s / s ^ (-(1 / (N : ℝ))) by
      rw [Real.rpow_neg hs.le, div_inv_eq_mul,
        show ((N : ℝ) + 1) / (N : ℝ) = 1 + 1 / (N : ℝ) by field_simp [hN],
        Real.rpow_add hs, Real.rpow_one]]
    field_simp [ht.ne', hinv_pos.ne', (Real.rpow_pos_of_pos hs _).ne']]
  exact ⟨by rw [mul_div_assoc', le_div_iff₀ hfac_pos]
            linarith [mul_le_mul_of_nonneg_right hlo hs.le],
    by rw [mul_div_assoc', div_le_iff₀ hfac_pos]; linarith [mul_le_mul_of_nonneg_right hhi hs.le]⟩

/-- **Fukagai–Narukawa scaling bounds for `sobolevConjugate N Φ`** with exponents `(ℓ*, m*)`. -/
theorem hasScalingBounds_sobolevConjugate : HasScalingBounds (sobolevConjugate N Φ)
    (sobolevConjugateExp N ℓ) (sobolevConjugateExp N m) := by
  have heq := sobolevConjugate_eq_nFunctionOfDensity hΦ hℓ hℓm hmN hsc
  have hsim := hasSimonenkoBounds_sobolevConjugate hΦ hℓ hℓm hmN hsc
  rw [heq] at hsim ⊢
  exact (isNFunctionDensity_sobolevConjugateDensity hΦ hℓ hℓm hmN hsc).hasScalingBounds
    (sobolevConjugateExp_pos hℓ (lt_of_le_of_lt hℓm hmN)) (sobolevConjugateExp_mono hℓ hℓm hmN) hsim

/-- Global `Δ₂` condition for `sobolevConjugate N Φ`. -/
theorem satisfiesDelta2_toYoungFunction_sobolevConjugate :
    SatisfiesDelta2 (toYoungFunction (sobolevConjugate N Φ)) :=
  (hasScalingBounds_sobolevConjugate hΦ hℓ hℓm hmN hsc).satisfiesDelta2
    (isNFunction_sobolevConjugate hΦ hℓ hℓm hmN hsc) (sobolevConjugateExp_mono hℓ hℓm hmN)

private lemma hasDerivAt_sobolevPowerTransform_pos {t : ℝ} (ht : 0 < t) :
    HasDerivAt (sobolevPowerTransform N Φ) ((((N : ℝ) - 1) / (N : ℝ)) *
      (sobolevConjugate N Φ t / nFunctionInv Φ (sobolevConjugate N Φ t))) t := by
  have hN : (N : ℝ) ≠ 0 := (lt_trans (lt_of_lt_of_le hℓ hℓm) hmN).ne'
  set s := sobolevConjugate N Φ t; have hs := sobolevConjugate_pos hΦ hℓ hℓm hmN hsc ht.ne'
  rw [show sobolevPowerTransform N Φ = (fun x ↦ x ^ (((N : ℝ) - 1) / (N : ℝ))) ∘
    sobolevConjugate N Φ from funext (sobolevPowerTransform_def N Φ)]
  convert (Real.hasDerivAt_rpow_const (p := ((N : ℝ) - 1) / (N : ℝ)) (Or.inl hs.ne')).comp t
    (hasDerivAt_sobolevConjugate hΦ hℓ hℓm hmN hsc ht) using 1
  have hrpow : s ^ (((N : ℝ) - 1) / (N : ℝ) - 1) * s ^ (((N : ℝ) + 1) / (N : ℝ)) = s := by
    rw [← Real.rpow_add hs, show ((N : ℝ) - 1) / (N : ℝ) - 1 + ((N : ℝ) + 1) / (N : ℝ) = 1 by
      field_simp [hN]; ring, Real.rpow_one]
  rw [mul_div_assoc', mul_div_assoc']; congr 1
  linear_combination (((N : ℝ) - 1) / (N : ℝ)) * hrpow.symm

/-- Global continuity of `sobolevPowerTransformDeriv N Φ` on `ℝ`. -/
@[fun_prop] theorem continuous_sobolevPowerTransformDeriv (hN : 2 ≤ N) :
    Continuous (sobolevPowerTransformDeriv N Φ) := by
  have hN1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (lt_of_lt_of_le one_lt_two hN)
  have hexp_nn := (div_pos (sub_pos.2 hN1) (lt_trans zero_lt_one hN1)).le
  have hcont_s := continuous_sobolevConjugate hΦ hℓ hℓm hmN hsc
  rw [continuous_iff_continuousAt]; intro t
  have hbase : t ≠ 0 → ContinuousAt (fun x : ℝ ↦ (((N : ℝ) - 1) / (N : ℝ)) *
      (sobolevConjugate N Φ x / nFunctionInv Φ (sobolevConjugate N Φ x))) t := fun ht ↦
    (hcont_s.continuousAt.div (hΦ.continuous_nFunctionInv.comp hcont_s).continuousAt
      (nFunctionInv_pos_of_pos hΦ (sobolevConjugate_pos hΦ hℓ hℓm hmN hsc ht)).ne').const_mul _
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · exact (hbase ht.ne).neg.congr (Eventually.mono (Iio_mem_nhds ht) fun x hx ↦ by
      simp [sobolevPowerTransformDeriv_def, hx.ne, not_lt.2 hx.le])
  · rw [← continuousWithinAt_compl_self, ContinuousWithinAt, sobolevPowerTransformDeriv_zero]
    exact squeeze_zero_norm' (a := fun x : ℝ ↦ (((N : ℝ) - 1) / (N : ℝ)) *
        (sobolevConjugate N Φ x / nFunctionInv Φ (sobolevConjugate N Φ x))) (by
      filter_upwards [self_mem_nhdsWithin] with x hx
      have hx' : x ≠ 0 := hx; have hs := sobolevConjugate_pos hΦ hℓ hℓm hmN hsc hx'
      rw [sobolevPowerTransformDeriv_def, ite_eq_right_iff.2 fun h ↦ absurd h hx',
        Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hexp_nn,
        abs_of_nonneg (div_nonneg hs.le (nFunctionInv_pos_of_pos hΦ hs).le)]
      split_ifs <;> simp) (by
      simpa [mul_zero] using ((tendsto_div_nFunctionInv_zero hΦ).comp
        (tendsto_sobolevConjugate_nhdsNE_zero hΦ hℓ hℓm hmN hsc)).const_mul
        (((N : ℝ) - 1) / (N : ℝ)))
  · exact (hbase ht.ne').congr (Eventually.mono (Ioi_mem_nhds ht) fun x hx ↦ by
      simp [sobolevPowerTransformDeriv_def, hx.ne', hx])

/-- Global differentiability of `sobolevPowerTransform N Φ` on `ℝ` (`2 ≤ N`, `0 < ℓ ≤ m < N`). -/
theorem hasDerivAt_sobolevPowerTransform (hN : 2 ≤ N) (t : ℝ) :
    HasDerivAt (sobolevPowerTransform N Φ) (sobolevPowerTransformDeriv N Φ t) t := by
  have hN1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (lt_of_lt_of_le one_lt_two hN)
  have hcont_f : Continuous (sobolevPowerTransform N Φ) :=
    (continuous_sobolevConjugate hΦ hℓ hℓm hmN hsc).rpow_const fun _ ↦
      Or.inr (div_pos (sub_pos.2 hN1) (lt_trans zero_lt_one hN1)).le
  refine hasDerivAt_of_hasDerivAt_of_ne' (x := 0) (fun y hy ↦ ?_) hcont_f.continuousAt
    (continuous_sobolevPowerTransformDeriv hΦ hℓ hℓm hmN hsc hN).continuousAt t
  rcases lt_or_gt_of_ne hy with hy_neg | hy_pos
  · have hcomp := (hasDerivAt_sobolevPowerTransform_pos hΦ hℓ hℓm hmN hsc
      (neg_pos.2 hy_neg)).comp y (hasDerivAt_neg y)
    rw [show sobolevPowerTransform N Φ ∘ Neg.neg = sobolevPowerTransform N Φ from
      funext (sobolevPowerTransform_neg N Φ)] at hcomp
    convert hcomp using 1; simp [sobolevPowerTransformDeriv_def, hy, not_lt.2 hy_neg.le]
  · convert hasDerivAt_sobolevPowerTransform_pos hΦ hℓ hℓm hmN hsc hy_pos using 1
    simp [sobolevPowerTransformDeriv_def, hy, hy_pos]

/-- **Global $C^1$ regularity of `sobolevPowerTransform N Φ` on `ℝ`** (including `ℓ = 1`). -/
theorem contDiff_one_sobolevPowerTransform (hN : 2 ≤ N) :
    ContDiff ℝ 1 (sobolevPowerTransform N Φ) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun t ↦ (hasDerivAt_sobolevPowerTransform hΦ hℓ hℓm hmN hsc hN t).differentiableAt, ?_⟩
  rw [show deriv (sobolevPowerTransform N Φ) = sobolevPowerTransformDeriv N Φ from
    funext fun t ↦ (hasDerivAt_sobolevPowerTransform hΦ hℓ hℓm hmN hsc hN t).deriv]
  exact continuous_sobolevPowerTransformDeriv hΦ hℓ hℓm hmN hsc hN

/-- Pointwise Young-secant bound `|Ψ'(t) * v| ≤ ((N - 1) / N) * (Φ_*(t) + Φ(v))`. -/
theorem abs_sobolevPowerTransformDeriv_mul_le (hN : 2 ≤ N) (t v : ℝ) :
    |sobolevPowerTransformDeriv N Φ t * v| ≤
      (((N : ℝ) - 1) / (N : ℝ)) * (sobolevConjugate N Φ t + Φ v) := by
  have hN1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (lt_of_lt_of_le one_lt_two hN)
  have hexp_nn := (div_pos (sub_pos.2 hN1) (lt_trans zero_lt_one hN1)).le
  by_cases ht : t = 0; · simp [ht, mul_nonneg hexp_nn (hΦ.nonneg v)]
  have hs := sobolevConjugate_pos hΦ hℓ hℓm hmN hsc ht; have ha := nFunctionInv_pos_of_pos hΦ hs
  have hsec := hΦ.secant_mul_le_add (t := |v|) ha
  rw [hΦ.apply_nFunctionInv hs.le, hΦ.abs v] at hsec
  rw [show |sobolevPowerTransformDeriv N Φ t * v| = (((N : ℝ) - 1) / (N : ℝ)) *
      (sobolevConjugate N Φ t / nFunctionInv Φ (sobolevConjugate N Φ t) * |v|) by
    rw [sobolevPowerTransformDeriv_def, ite_eq_right_iff.2 fun h ↦ absurd h ht, abs_mul, abs_mul,
      abs_mul, abs_of_nonneg hexp_nn, abs_of_nonneg (div_nonneg hs.le ha.le)]
    split_ifs <;> simp [mul_assoc]]
  exact mul_le_mul_of_nonneg_left hsec hexp_nn

/-- Unconditional Sobolev growth bound `Φ ((Φ_*(t)) ^ (1 / N) / m* * t) ≤ Φ_*(t)` (`t ≥ 0`). -/
theorem apply_sobolevConjugate_rpow_mul_le {t : ℝ} (ht : 0 ≤ t) :
    Φ ((sobolevConjugate N Φ t) ^ (1 / (N : ℝ)) / sobolevConjugateExp N m * t) ≤
      sobolevConjugate N Φ t := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos; · simp [hΦ.map_zero]
  set s := sobolevConjugate N Φ t; have hs := sobolevConjugate_pos hΦ hℓ hℓm hmN hsc ht_pos.ne'
  have hms_pos := sobolevConjugateExp_pos (lt_of_lt_of_le hℓ hℓm) hmN
  have hhi := (sobolevConjugateInv_bounds hΦ hℓ hℓm hmN hsc hs).2
  rw [sobolevConjugateInv_sobolevConjugate hΦ hℓ hℓm hmN hsc, abs_of_pos ht_pos] at hhi
  have hle_inv : s ^ (1 / (N : ℝ)) / sobolevConjugateExp N m * t ≤ nFunctionInv Φ s := by
    have hmul := mul_le_mul_of_nonneg_left hhi (Real.rpow_pos_of_pos hs (1 / (N : ℝ))).le
    have hc : s ^ (1 / (N : ℝ)) * s ^ (-(1 / (N : ℝ))) = 1 := by
      rw [← Real.rpow_add hs, add_neg_cancel, Real.rpow_zero]
    rw [div_mul_eq_mul_div, div_le_iff₀ hms_pos]
    linarith [show s ^ (1 / (N : ℝ)) * (sobolevConjugateExp N m * (s ^ (-(1 / (N : ℝ))) *
      nFunctionInv Φ s)) = sobolevConjugateExp N m * nFunctionInv Φ s by
        linear_combination (sobolevConjugateExp N m * nFunctionInv Φ s) * hc]
  have hmon := hΦ.strictMonoOn_Ici.monotoneOn
    (mul_nonneg (div_nonneg (Real.rpow_nonneg hs.le _) hms_pos.le) ht_pos.le)
    (hΦ.nFunctionInv_nonneg s) hle_inv
  rwa [hΦ.apply_nFunctionInv hs.le] at hmon

/-- **Unconditional de la Vallée-Poussin superlinearity**: `Φ(t) / Φ_*(t) → 0` as `t → +∞`. -/
theorem tendsto_div_sobolevConjugate_atTop :
    Tendsto (fun t ↦ Φ t / sobolevConjugate N Φ t) atTop (𝓝 0) := by
  have hm := lt_of_lt_of_le hℓ hℓm; have hN : 0 < (N : ℝ) := lt_trans hm hmN
  set R : ℝ → ℝ := fun t ↦ (sobolevConjugate N Φ t) ^ (1 / (N : ℝ)) / sobolevConjugateExp N m
  have hR_top : Tendsto R atTop atTop := ((tendsto_rpow_atTop (one_div_pos.2 hN)).comp
    (tendsto_sobolevConjugate_atTop hΦ hℓ hℓm hmN hsc)).atTop_div_const
    (sobolevConjugateExp_pos hm hmN)
  refine squeeze_zero' (g := fun t ↦ (R t)⁻¹) (Eventually.of_forall fun t ↦
    div_nonneg (hΦ.nonneg t) (sobolevConjugate_nonneg hΦ hℓ hℓm hmN hsc t)) ?_
    (tendsto_inv_atTop_zero.comp hR_top)
  filter_upwards [eventually_gt_atTop (0 : ℝ), hR_top.eventually (eventually_ge_atTop (1 : ℝ))]
    with t ht hR1
  have hR_pos := lt_of_lt_of_le zero_lt_one hR1
  have hsec := hΦ.le_div_mul_of_le ht.le (le_mul_of_one_le_left ht.le hR1) (mul_pos hR_pos ht)
  rw [show t / (R t * t) = (R t)⁻¹ by field_simp [ht.ne', hR_pos.ne']] at hsec
  rw [div_le_iff₀ (sobolevConjugate_pos hΦ hℓ hℓm hmN hsc ht.ne')]
  linarith [hsec.trans (mul_le_mul_of_nonneg_left
    (apply_sobolevConjugate_rpow_mul_le hΦ hℓ hℓm hmN hsc ht.le) (inv_nonneg.2 hR_pos.le))]
end ScalingTheory

section ComplementAndComparison
/-- Global `Δ₂` condition for `nComplement (sobolevConjugate N Φ)` when `1 ≤ ℓ ≤ m < N`. -/
theorem satisfiesDelta2_toYoungFunction_nComplement_sobolevConjugate {N : ℕ} {Φ : ℝ → ℝ} {ℓ m : ℝ}
    (hΦ : IsNFunction Φ) (hℓ1 : 1 ≤ ℓ) (hℓm : ℓ ≤ m) (hmN : m < (N : ℝ))
    (hsc : HasScalingBounds Φ ℓ m) :
    SatisfiesDelta2 (toYoungFunction (nComplement (sobolevConjugate N Φ))) := by
  have hℓ := lt_of_lt_of_le zero_lt_one hℓ1
  have hℓs1 := one_lt_sobolevConjugateExp hℓ1 (lt_of_le_of_lt hℓm hmN)
  have hℓsm := sobolevConjugateExp_mono hℓ hℓm hmN
  have hΦs := isNFunction_sobolevConjugate hΦ hℓ hℓm hmN hsc
  exact ((hasScalingBounds_sobolevConjugate hΦ hℓ hℓm hmN hsc).hasScalingBounds_nComplement
    hΦs hℓs1 hℓsm).satisfiesDelta2 hΦs.nComplement (by
      rw [div_le_div_iff₀ (sub_pos.2 (lt_of_lt_of_le hℓs1 hℓsm)) (sub_pos.2 hℓs1)]; nlinarith)

private lemma div_le_rpow_of_scaling_le_one {Φ A : ℝ → ℝ} {ℓ m a₁ a₂ : ℝ} (hΦ : IsNFunction Φ)
    (hA : IsNFunction A) (hℓ : 0 < ℓ) (hℓm : ℓ ≤ m) (ha₁ : 0 < a₁) (ha₁₂ : a₁ ≤ a₂)
    (hscΦ : HasScalingBounds Φ ℓ m) (hscA : HasScalingBounds A a₁ a₂) {t : ℝ} (ht0 : 0 < |t|)
    (ht1 : |t| ≤ 1) : A t / Φ t ≤ A 1 / Φ 1 * |t| ^ (a₁ - m) := by
  have hA_le := ((hasScalingBounds_iff.1 hscA) 1 zero_le_one |t| ht0.le).2
  rw [one_mul, hA.abs t, simonenkoUpper_of_le_one ha₁ ha₁₂ ht0.le ht1] at hA_le
  have hΦ_ge := ((hasScalingBounds_iff.1 hscΦ) 1 zero_le_one |t| ht0.le).1
  rw [one_mul, hΦ.abs t, simonenkoLower_of_le_one hℓ hℓm ht0.le ht1] at hΦ_ge
  exact (div_le_div₀ (mul_nonneg (Real.rpow_nonneg ht0.le _) (hA.nonneg 1)) hA_le
    (mul_pos (Real.rpow_pos_of_pos ht0 m) (hΦ.pos_of_ne_zero one_ne_zero)) hΦ_ge).trans_eq
    (by rw [Real.rpow_sub ht0 a₁ m]; ring)

private lemma div_le_rpow_of_scaling_one_le {Ψ A : ℝ → ℝ} {p q a₁ a₂ : ℝ} (hΨ : IsNFunction Ψ)
    (hA : IsNFunction A) (hpq : p ≤ q) (ha₁₂ : a₁ ≤ a₂) (hscΨ : HasScalingBounds Ψ p q)
    (hscA : HasScalingBounds A a₁ a₂) {t : ℝ} (ht1 : 1 ≤ |t|) :
    A t / Ψ t ≤ A 1 / Ψ 1 * |t| ^ (a₂ - p) := by
  have ht0 := lt_of_lt_of_le zero_lt_one ht1
  have hA_le := ((hasScalingBounds_iff.1 hscA) 1 zero_le_one |t| ht0.le).2
  rw [one_mul, hA.abs t, simonenkoUpper_of_one_le ha₁₂ ht1] at hA_le
  have hΨ_ge := ((hasScalingBounds_iff.1 hscΨ) 1 zero_le_one |t| ht0.le).1
  rw [one_mul, hΨ.abs t, simonenkoLower_of_one_le hpq ht1] at hΨ_ge
  exact (div_le_div₀ (mul_nonneg (Real.rpow_nonneg ht0.le _) (hA.nonneg 1)) hA_le
    (mul_pos (Real.rpow_pos_of_pos ht0 p) (hΨ.pos_of_ne_zero one_ne_zero)) hΨ_ge).trans_eq
    (by rw [Real.rpow_sub ht0 a₂ p]; ring)

private lemma apply_le_div_mul_of_annulus {Ψ A : ℝ → ℝ} (hΨ : IsNFunction Ψ) (hA : IsNFunction A)
    {r R t : ℝ} (hr : 0 < r) (hrt : r ≤ |t|) (htR : |t| ≤ R) : A t ≤ A R / Ψ r * Ψ t := by
  have hR_pos := lt_of_lt_of_le hr (le_trans hrt htR); have hΨr := hΨ.pos_of_ne_zero hr.ne'
  rw [div_mul_eq_mul_div, le_div_iff₀ hΨr]
  refine (mul_le_mul_of_nonneg_right ?_ hΨr.le).trans
    (mul_le_mul_of_nonneg_left ?_ (hA.pos_of_ne_zero hR_pos.ne').le)
  · rw [← hA.abs t]; exact hA.strictMonoOn_Ici.monotoneOn (abs_nonneg t) hR_pos.le htR
  · rw [← hΨ.abs t]; exact hΨ.strictMonoOn_Ici.monotoneOn hr.le (abs_nonneg t) hrt

/-- Vanishing ratio near `0` when the lower index `a₁` of `A` strictly exceeds `m`. -/
theorem tendsto_div_nhdsWithin_zero_of_scaling_lt {Φ A : ℝ → ℝ} {ℓ m a₁ a₂ : ℝ}
    (hΦ : IsNFunction Φ) (hA : IsNFunction A) (hℓ : 0 < ℓ) (hℓm : ℓ ≤ m) (hma₁ : m < a₁)
    (ha₁₂ : a₁ ≤ a₂) (hscΦ : HasScalingBounds Φ ℓ m) (hscA : HasScalingBounds A a₁ a₂) :
    Tendsto (fun t ↦ A t / Φ t) (𝓝[≠] 0) (𝓝 0) := by
  have ha₁ : 0 < a₁ := lt_trans (lt_of_lt_of_le hℓ hℓm) hma₁; have hdiff := sub_pos.2 hma₁
  have habs_t : Tendsto (abs : ℝ → ℝ) (𝓝[≠] 0) (𝓝 0) := by
    simpa [abs_zero] using (continuous_abs.continuousAt (x := (0 : ℝ))).tendsto.mono_left
      (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℝ)))
  have h1 := (Real.continuousAt_rpow_const 0 (a₁ - m) (Or.inr hdiff.le)).tendsto.comp habs_t
  rw [Real.zero_rpow hdiff.ne'] at h1
  refine squeeze_zero' (Eventually.of_forall fun t ↦ div_nonneg (hA.nonneg t) (hΦ.nonneg t)) ?_
    (by simpa [mul_zero] using h1.const_mul (A 1 / Φ 1))
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one)] with t ht hball
  exact div_le_rpow_of_scaling_le_one hΦ hA hℓ hℓm ha₁ ha₁₂ hscΦ hscA (abs_pos.2 ht)
    (by rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hball; exact hball.le)

/-- Right-hand vanishing ratio near `0⁺` when `m < a₁`. -/
theorem tendsto_div_nhdsGT_zero_of_scaling_lt {Φ A : ℝ → ℝ} {ℓ m a₁ a₂ : ℝ}
    (hΦ : IsNFunction Φ) (hA : IsNFunction A) (hℓ : 0 < ℓ) (hℓm : ℓ ≤ m) (hma₁ : m < a₁)
    (ha₁₂ : a₁ ≤ a₂) (hscΦ : HasScalingBounds Φ ℓ m) (hscA : HasScalingBounds A a₁ a₂) :
    Tendsto (fun t ↦ A t / Φ t) (𝓝[>] 0) (𝓝 0) :=
  (tendsto_div_nhdsWithin_zero_of_scaling_lt hΦ hA hℓ hℓm hma₁ ha₁₂ hscΦ hscA).mono_left
    (nhdsWithin_mono 0 fun _ hx ↦ ne_of_gt hx)

private lemma apply_le_div_one_mul_of_le_one {Φ A : ℝ → ℝ} {ℓ m a₁ a₂ : ℝ} (hΦ : IsNFunction Φ)
    (hA : IsNFunction A) (hℓ : 0 < ℓ) (hℓm : ℓ ≤ m) (hma₁ : m ≤ a₁) (ha₁₂ : a₁ ≤ a₂)
    (hscΦ : HasScalingBounds Φ ℓ m) (hscA : HasScalingBounds A a₁ a₂) {t : ℝ} (ht1 : |t| ≤ 1) :
    A t ≤ A 1 / Φ 1 * Φ t := by
  by_cases ht : t = 0; · simp [ht, hA.map_zero, hΦ.map_zero]
  exact (div_le_iff₀ (hΦ.pos_of_ne_zero ht)).1 ((div_le_rpow_of_scaling_le_one hΦ hA hℓ hℓm
    (lt_of_lt_of_le (lt_of_lt_of_le hℓ hℓm) hma₁) ha₁₂ hscΦ hscA (abs_pos.2 ht) ht1).trans
    (mul_le_of_le_one_right (div_nonneg (hA.nonneg 1) (hΦ.pos_of_ne_zero one_ne_zero).le)
      (Real.rpow_le_one (abs_nonneg t) ht1 (sub_nonneg.2 hma₁))))

section ComparisonWithSobolevConjugate
variable {N : ℕ} {Φ A : ℝ → ℝ} {ℓ m a₁ a₂ : ℝ}
  (hΦ : IsNFunction Φ) (hA : IsNFunction A) (hℓ : 0 < ℓ) (hℓm : ℓ ≤ m) (hmN : m < (N : ℝ))
  (ha₁₂ : a₁ ≤ a₂) (hscΦ : HasScalingBounds Φ ℓ m) (hscA : HasScalingBounds A a₁ a₂)
include hΦ hA hℓ hℓm hmN ha₁₂ hscΦ hscA
/-- Vanishing ratio at `+∞` against `sobolevConjugate N Φ` when `a₂ < ℓ*`. -/
theorem tendsto_div_sobolevConjugate_atTop_of_scaling_lt (ha₂ : a₂ < sobolevConjugateExp N ℓ) :
    Tendsto (fun t ↦ A t / sobolevConjugate N Φ t) atTop (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall fun t ↦
    div_nonneg (hA.nonneg t) (sobolevConjugate_nonneg hΦ hℓ hℓm hmN hscΦ t)) ?_
    (by simpa [mul_zero] using (tendsto_rpow_neg_atTop
      (neg_pos.2 (sub_neg.2 ha₂))).const_mul (A 1 / sobolevConjugate N Φ 1))
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht1
  have ht_pos := lt_of_lt_of_le zero_lt_one ht1
  have h := div_le_rpow_of_scaling_one_le (isNFunction_sobolevConjugate hΦ hℓ hℓm hmN hscΦ) hA
    (sobolevConjugateExp_mono hℓ hℓm hmN) ha₁₂
    (hasScalingBounds_sobolevConjugate hΦ hℓ hℓm hmN hscΦ) hscA (by rwa [abs_of_pos ht_pos])
  rwa [abs_of_pos ht_pos] at h

private lemma apply_le_div_sobolevConjugate_one_mul_of_one_le (ha₂ : a₂ ≤ sobolevConjugateExp N ℓ)
    {t : ℝ} (ht1 : 1 ≤ |t|) : A t ≤ A 1 / sobolevConjugate N Φ 1 * sobolevConjugate N Φ t := by
  have hS1 := sobolevConjugate_pos hΦ hℓ hℓm hmN hscΦ one_ne_zero
  exact (div_le_iff₀ (sobolevConjugate_pos hΦ hℓ hℓm hmN hscΦ
    (abs_pos.1 (lt_of_lt_of_le zero_lt_one ht1)))).1
    ((div_le_rpow_of_scaling_one_le (isNFunction_sobolevConjugate hΦ hℓ hℓm hmN hscΦ) hA
      (sobolevConjugateExp_mono hℓ hℓm hmN) ha₁₂
      (hasScalingBounds_sobolevConjugate hΦ hℓ hℓm hmN hscΦ) hscA ht1).trans
      (mul_le_of_le_one_right (div_nonneg (hA.nonneg 1) hS1.le)
        (Real.rpow_le_one_of_one_le_of_nonpos ht1 (sub_nonpos.2 ha₂))))

/-- Global comparison `A t ≤ (A 1 / Φ 1) * Φ t + (A 1 / Φ_*(1)) * Φ_*(t)` (`m ≤ a₁ ≤ a₂ ≤ ℓ*`). -/
theorem le_add_sobolevConjugate_of_scaling (hma₁ : m ≤ a₁) (ha₂ : a₂ ≤ sobolevConjugateExp N ℓ)
    (t : ℝ) : A t ≤ A 1 / Φ 1 * Φ t + A 1 / sobolevConjugate N Φ 1 * sobolevConjugate N Φ t := by
  rcases le_or_gt |t| 1 with ht1 | ht1
  · linarith [apply_le_div_one_mul_of_le_one hΦ hA hℓ hℓm hma₁ ha₁₂ hscΦ hscA ht1,
      mul_nonneg (div_nonneg (hA.nonneg 1) (sobolevConjugate_pos hΦ hℓ hℓm hmN hscΦ one_ne_zero).le)
        (sobolevConjugate_nonneg hΦ hℓ hℓm hmN hscΦ t)]
  · linarith [apply_le_div_sobolevConjugate_one_mul_of_one_le hΦ hA hℓ hℓm hmN ha₁₂ hscΦ hscA ha₂
        ht1.le, mul_nonneg (div_nonneg (hA.nonneg 1) (hΦ.pos_of_ne_zero one_ne_zero).le)
        (hΦ.nonneg t)]

/-- Small-argument absorption: `m < a₁ ≤ a₂ ≤ ℓ*` gives `∀ ε > 0, ∃ C > 0, A ≤ ε * Φ + C * Φ_*`. -/
theorem exists_le_mul_add_sobolevConjugate_of_scaling (hma₁ : m < a₁)
    (ha₂ : a₂ ≤ sobolevConjugateExp N ℓ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0, ∀ t : ℝ, A t ≤ ε * Φ t + C * sobolevConjugate N Φ t := by
  obtain ⟨δ₀, hδ₀, hδ₀_spec⟩ := (Metric.tendsto_nhdsWithin_nhds.1
    (tendsto_div_nhdsWithin_zero_of_scaling_lt hΦ hA hℓ hℓm hma₁ ha₁₂ hscΦ hscA)) ε hε
  set δ := min (δ₀ / 2) 1; have hδ_pos : 0 < δ := lt_min (half_pos hδ₀) zero_lt_one
  set C := max (A 1 / sobolevConjugate N Φ δ) (A 1 / sobolevConjugate N Φ 1)
  have hC_pos : 0 < C := lt_of_lt_of_le (div_pos (hA.pos_of_ne_zero one_ne_zero)
    (sobolevConjugate_pos hΦ hℓ hℓm hmN hscΦ hδ_pos.ne')) (le_max_left _ _)
  refine ⟨C, hC_pos, fun t ↦ ?_⟩; rcases le_or_gt |t| δ with hle | hgt
  · have hA_le : A t ≤ ε * Φ t := by
      by_cases ht : t = 0; · simp [ht, hA.map_zero, hΦ.map_zero]
      have hdist := hδ₀_spec ht (by
        rw [Real.dist_eq, sub_zero]
        exact lt_of_le_of_lt hle (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ₀)))
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (hA.nonneg t) (hΦ.nonneg t))] at hdist
      exact (div_le_iff₀ (hΦ.pos_of_ne_zero ht)).1 hdist.le
    linarith [mul_nonneg hC_pos.le (sobolevConjugate_nonneg hΦ hℓ hℓm hmN hscΦ t)]
  · rcases le_or_gt |t| 1 with ht1 | ht1
    · linarith [apply_le_div_mul_of_annulus (isNFunction_sobolevConjugate hΦ hℓ hℓm hmN hscΦ) hA
          hδ_pos hgt.le ht1, mul_le_mul_of_nonneg_right (le_max_left (A 1 / sobolevConjugate N Φ δ)
          (A 1 / sobolevConjugate N Φ 1)) (sobolevConjugate_nonneg hΦ hℓ hℓm hmN hscΦ t),
        mul_nonneg hε.le (hΦ.nonneg t)]
    · linarith [apply_le_div_sobolevConjugate_one_mul_of_one_le hΦ hA hℓ hℓm hmN ha₁₂ hscΦ
          hscA ha₂ ht1.le, mul_le_mul_of_nonneg_right (le_max_right (A 1 / sobolevConjugate N Φ δ)
          (A 1 / sobolevConjugate N Φ 1)) (sobolevConjugate_nonneg hΦ hℓ hℓm hmN hscΦ t),
        mul_nonneg hε.le (hΦ.nonneg t)]

/-- Large-argument absorption: `m ≤ a₁ ≤ a₂ < ℓ*` gives `∀ ε > 0, ∃ C > 0, A ≤ C * Φ + ε * Φ_*`. -/
theorem exists_le_add_mul_sobolevConjugate_of_scaling (hma₁ : m ≤ a₁)
    (ha₂ : a₂ < sobolevConjugateExp N ℓ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0, ∀ t : ℝ, A t ≤ C * Φ t + ε * sobolevConjugate N Φ t := by
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.1 ((tendsto_div_sobolevConjugate_atTop_of_scaling_lt
    hΦ hA hℓ hℓm hmN ha₁₂ hscΦ hscA ha₂).eventually (Iio_mem_nhds hε))
  set M := max M₀ 1; have hM1 : 1 ≤ M := le_max_right _ _
  have hΦ1 := hΦ.pos_of_ne_zero one_ne_zero; set C := A M / Φ 1
  have hC_pos : 0 < C := div_pos (hA.pos_of_ne_zero (lt_of_lt_of_le zero_lt_one hM1).ne') hΦ1
  refine ⟨C, hC_pos, fun t ↦ ?_⟩; rcases le_or_gt |t| 1 with ht1 | ht1
  · linarith [apply_le_div_one_mul_of_le_one hΦ hA hℓ hℓm hma₁ ha₁₂ hscΦ hscA ht1,
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
        (hA.strictMonoOn_Ici.monotoneOn zero_le_one (le_trans zero_le_one hM1) hM1) hΦ1.le)
        (hΦ.nonneg t), mul_nonneg hε.le (sobolevConjugate_nonneg hΦ hℓ hℓm hmN hscΦ t)]
  · rcases le_or_gt |t| M with htM | htM
    · linarith [apply_le_div_mul_of_annulus hΦ hA zero_lt_one ht1.le htM,
        mul_nonneg hε.le (sobolevConjugate_nonneg hΦ hℓ hℓm hmN hscΦ t)]
    · have hdiv := hM₀ |t| (le_trans (le_max_left M₀ 1) htM.le)
      rw [hA.abs t, sobolevConjugate_abs] at hdiv
      linarith [(div_le_iff₀ (sobolevConjugate_pos hΦ hℓ hℓm hmN hscΦ
          (abs_pos.1 (lt_trans zero_lt_one ht1)))).1 hdiv.le, mul_nonneg hC_pos.le (hΦ.nonneg t)]
end ComparisonWithSobolevConjugate
end ComplementAndComparison

section Witnesses
/-- Positive witness: in dimension `3`, the Sobolev conjugate of `p = 2` is `6`. -/
theorem sobolevConjugateExp_three_two : sobolevConjugateExp 3 2 = 6 := by
  rw [sobolevConjugateExp_def]; norm_num

/-- Sharpness witness: at the borderline `p = N = 3`, totalized division yields `0`. -/
theorem sobolevConjugateExp_three_three : sobolevConjugateExp 3 3 = 0 := by
  rw [sobolevConjugateExp_def]; norm_num

/-- Negative witness: for `p = 4 > N = 3`, `sobolevConjugateExp 3 4 < 0` (`m < N` is essential). -/
theorem sobolevConjugateExp_three_four_neg : sobolevConjugateExp 3 4 < 0 := by
  rw [sobolevConjugateExp_def]; norm_num

private lemma hasScalingBounds_rpow_two : HasScalingBounds (fun t : ℝ ↦ |t| ^ (2 : ℝ) / 2) 2 2 := by
  rw [show (fun t : ℝ ↦ |t| ^ (2 : ℝ) / 2) = nFunctionOfDensity (fun s : ℝ ↦ s ^ ((2 : ℝ) - 2))
    from funext fun t ↦ (nFunctionOfDensity_rpow_sub_two one_lt_two t).symm]
  exact (isNFunctionDensity_rpow_sub_two one_lt_two).hasScalingBounds
    zero_lt_two le_rfl (hasSimonenkoBounds_rpow_sub_two one_lt_two)

/-- Positive witness: `sobolevConjugate 3 (fun t ↦ |t| ^ 2 / 2)` is an $N$-function. -/
theorem isNFunction_sobolevConjugate_rpow_two :
    IsNFunction (sobolevConjugate 3 (fun t : ℝ ↦ |t| ^ (2 : ℝ) / 2)) :=
  isNFunction_sobolevConjugate (isNFunction_rpow_div one_lt_two) zero_lt_two le_rfl (by norm_num)
    hasScalingBounds_rpow_two

/-- Positive scaling witness: `sobolevConjugate 3 (fun t ↦ |t| ^ 2 / 2)` has indices `(6, 6)`. -/
theorem hasScalingBounds_sobolevConjugate_rpow_two :
    HasScalingBounds (sobolevConjugate 3 (fun t : ℝ ↦ |t| ^ (2 : ℝ) / 2)) 6 6 := by
  simpa [sobolevConjugateExp_three_two] using hasScalingBounds_sobolevConjugate (N := 3)
    (isNFunction_rpow_div one_lt_two) zero_lt_two le_rfl (by norm_num) hasScalingBounds_rpow_two

/-- Positive $C^1$ witness: `sobolevPowerTransform 3 (fun t ↦ |t| ^ 2 / 2)` is `ContDiff ℝ 1`. -/
theorem contDiff_one_sobolevPowerTransform_rpow_two :
    ContDiff ℝ 1 (sobolevPowerTransform 3 (fun t : ℝ ↦ |t| ^ (2 : ℝ) / 2)) :=
  contDiff_one_sobolevPowerTransform (isNFunction_rpow_div one_lt_two) zero_lt_two le_rfl
    (by norm_num) hasScalingBounds_rpow_two (by decide)
end Witnesses

end PaperLib.MeasureTheory

