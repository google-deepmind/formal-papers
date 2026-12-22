module

public import PaperLib.Analysis.SpecialFunctions.Bessel
public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Connection

import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Bounds
import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.FirstKind
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Small-Argument, $L^2$, and Hankel Asymptotics of Bessel Functions

Small-argument asymptotic expansions, sharp $L^2((0, \infty), r\,\mathrm{d}r)$ integrability
thresholds, and pole-free recursive Hankel asymptotic coefficients and approximations for
`Real.besselJ`, `Real.besselI`, and `Real.besselK`:

1. **Small-argument asymptotics of `J_ν` and `I_ν`**: leading limits
   `(x / 2)^(-ν) * J_ν(x) → (Γ(ν + 1))⁻¹`, `x^(-ν) * J_ν(x) → (2^ν * Γ(ν + 1))⁻¹` as `x → 0⁺`,
   and two-term `O(x^{ν + 2})` remainder bounds for both `J_ν` and `I_ν`.
2. **Two-term small-argument asymptotics of `K_ν`**: leading terms `besselKLeadNeg`,
   `besselKLeadPos`, remainder `besselKRemainder`, sharp `O(x^{2 - |ν|})` bound for non-integer
   orders (`sin (π * ν) ≠ 0`), and `0 < ν < 1` vanishing limits (`x⁻¹`, `x^(ν - 1)`, `x^ν`, `1`).
3. **Sharp $L^2((0, \infty), r\,\mathrm{d}r)$ integrability thresholds**: tail integrability of
   `r * K_ν(c r)^2`, sharp global and near-origin equivalence
   `IntegrableOn (fun r ↦ r * (besselK ν (c * r)) ^ 2) (Ioi 0) ↔ |ν| < 1`, near-origin
   integrability of `besselKRemainder`, near-origin `I_ν` characterization, and unconditional
   global non-integrability of `r * I_ν(c r)^2` for all `ν : ℝ` and `0 < c`.
4. **Pole-free recursive Hankel coefficients and approximations**: `hankelCoeff`, Gamma-ratio
   identity away from poles, `hankelEvenPoly`, `hankelOddPoly`, `hankelPhase`, `hankelCosApprox`,
   `hankelExpApprox`, exact termination at half-integer orders `ν = ±1/2, 3/2`, and witnesses.

## Main declarations

* `Real.besselJRemainder`, `Real.tendsto_rpow_neg_mul_besselJ_nhdsGT_zero`,
  `Real.isBigO_besselJRemainder_nhdsGT_zero`, `Real.isBigO_besselI_sub_leading_nhdsGT_zero`.
* `Real.besselKLeadNeg`, `Real.besselKLeadPos`, `Real.besselKRemainder`,
  `Real.isBigO_besselKRemainder_nhdsGT_zero_of_sin_ne_zero`,
  `Real.isBigO_besselKRemainder_nhdsGT_zero`, `Real.tendsto_inv_mul_besselKRemainder_nhdsGT_zero`.
* `Real.integrableOn_mul_besselK_sq_Ioi_of_pos`, `Real.integrableOn_mul_besselK_sq_Ioc_iff`,
  `Real.integrableOn_mul_besselK_sq_iff`, `Real.integrableOn_mul_besselKRemainder_sq_Ioc`,
  `Real.integrableOn_mul_besselI_sq_Ioc_iff`, `Real.not_integrableOn_mul_besselI_sq`.
* `Real.hankelCoeff`, `Real.hankelCoeff_eq_gamma_div`, `Real.hankelEvenPoly`, `Real.hankelOddPoly`,
  `Real.hankelPhase`, `Real.hankelCosApprox`, `Real.hankelExpApprox`,
  `Real.hankelExpApprox_eq_ofReal_hankelCosApprox`, `Real.hankelCosApprox_one_half`,
  `Real.hankelCosApprox_neg_one_half`, `Real.besselJ_three_halves`,
  `Real.hankelCosApprox_three_halves`.
-/

public section

noncomputable section

open Filter Set MeasureTheory Asymptotics
open scoped Nat Topology Real

namespace Real

/-! ### Small-argument asymptotics of `Real.besselJ` and `Real.besselI` -/

private lemma isBigO_regularizedHGFun_sub_zero (b : ℝ) :
    (fun y : ℝ ↦ (Complex.regularizedHGFun 0 {(b : ℂ)} (y : ℝ)).re - (Gamma b)⁻¹) =O[𝓝 0]
      (fun y : ℝ ↦ y) := by
  have hd := (Complex.hasDerivAt_regularizedHGFun_zero_singleton_ofReal_re b 0).isBigO_sub
  have h0 : (Complex.regularizedHGFun 0 {(b : ℂ)} ((0 : ℝ) : ℂ)).re = (Gamma b)⁻¹ := by
    rw [Complex.ofReal_zero, Complex.regularizedHGFun_zero_singleton_ofReal_zero_re]
  refine hd.congr' (Eventually.of_forall fun y ↦ by dsimp only; rw [h0])
    (Eventually.of_forall fun y ↦ sub_zero y)

/-- Small-argument remainder `J_ν(x) - (x / 2)^ν / Γ(ν + 1)` of `Real.besselJ`. -/
def besselJRemainder (ν x : ℝ) : ℝ := besselJ ν x - (x / 2) ^ ν / Gamma (ν + 1)

/-- Unfolding formula for `Real.besselJRemainder`. -/
theorem besselJRemainder_def (ν x : ℝ) :
    besselJRemainder ν x = besselJ ν x - (x / 2) ^ ν / Gamma (ν + 1) := by rfl

/-- Exact decomposition `J_ν(x) = (x / 2)^ν / Γ(ν + 1) + besselJRemainder ν x`. -/
theorem besselJ_eq_leading_add_remainder (ν x : ℝ) :
    besselJ ν x = (x / 2) ^ ν / Gamma (ν + 1) + besselJRemainder ν x := by
  rw [besselJRemainder_def]; ring

/-- Normalized small-argument limit `(x / 2)^(-ν) * J_ν(x) → (Γ(ν + 1))⁻¹` as `x → 0⁺`. -/
theorem tendsto_div_two_rpow_neg_mul_besselJ_nhdsGT_zero (ν : ℝ) :
    Tendsto (fun x : ℝ ↦ (x / 2) ^ (-ν) * besselJ ν x) (𝓝[>] 0) (𝓝 (Gamma (ν + 1))⁻¹) := by
  have hcont : Tendsto (fun x : ℝ ↦
      (Complex.regularizedHGFun 0 {((ν + 1 : ℝ) : ℂ)} (-((x / 2) ^ 2) : ℝ)).re) (𝓝[>] 0)
      (𝓝 (Complex.regularizedHGFun 0 {((ν + 1 : ℝ) : ℂ)} (-((0 / 2) ^ 2) : ℝ)).re) :=
    (Complex.continuous_regularizedHGFun_zero_singleton_ofReal_re.comp
      (f := fun x : ℝ ↦ (ν + 1, -((x / 2) ^ 2))) (by fun_prop)).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds
  have h0 : (Complex.regularizedHGFun 0 {((ν + 1 : ℝ) : ℂ)} (-((0 / 2) ^ 2) : ℝ)).re =
      (Gamma (ν + 1))⁻¹ := by
    rw [show (-((0 / 2) ^ 2) : ℝ) = 0 by norm_num, Complex.ofReal_zero,
      Complex.regularizedHGFun_zero_singleton_ofReal_zero_re]
  rw [h0] at hcont
  refine hcont.congr' (eventually_nhdsWithin_of_forall fun x (hx : 0 < x) ↦ ?_)
  dsimp only
  rw [besselJ_eq_rpow_mul, ← mul_assoc, ← rpow_add (half_pos hx), neg_add_cancel, rpow_zero,
    one_mul]

/-- Small-argument limit `x^(-ν) * J_ν(x) → (2^ν * Γ(ν + 1))⁻¹` as `x → 0⁺` for any `ν : ℝ`. -/
theorem tendsto_rpow_neg_mul_besselJ_nhdsGT_zero (ν : ℝ) :
    Tendsto (fun x : ℝ ↦ x ^ (-ν) * besselJ ν x) (𝓝[>] 0)
      (𝓝 (((2 : ℝ) ^ ν * Gamma (ν + 1))⁻¹)) := by
  have hlim := (tendsto_div_two_rpow_neg_mul_besselJ_nhdsGT_zero ν).const_mul ((2 : ℝ) ^ (-ν))
  rw [show (2 : ℝ) ^ (-ν) * (Gamma (ν + 1))⁻¹ = ((2 : ℝ) ^ ν * Gamma (ν + 1))⁻¹ by
    rw [rpow_neg zero_le_two, mul_inv]] at hlim
  refine hlim.congr' (eventually_nhdsWithin_of_forall fun x (hx : 0 < x) ↦ ?_)
  dsimp only
  rw [← mul_assoc, ← mul_rpow zero_le_two (half_pos hx).le, mul_div_cancel₀ _ two_ne_zero]

private lemma isBigO_rpow_mul_hg_sub_nhdsGT_zero (ν s : ℝ) :
    (fun x : ℝ ↦ (x / 2) ^ ν *
      ((Complex.regularizedHGFun 0 {((ν + 1 : ℝ) : ℂ)} ((s * (x / 2) ^ 2 : ℝ) : ℂ)).re -
        (Gamma (ν + 1))⁻¹)) =O[𝓝[>] 0] (fun x : ℝ ↦ x ^ (ν + 2)) := by
  have hquad : Tendsto (fun x : ℝ ↦ s * (x / 2) ^ 2) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous fun x : ℝ ↦ s * (x / 2) ^ 2 := by fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hhg := (isBigO_regularizedHGFun_sub_zero (ν + 1)).comp_tendsto hquad
  have hpow : (fun x : ℝ ↦ (x / 2) ^ ν) =O[𝓝[>] 0] (fun x : ℝ ↦ x ^ ν) := by
    refine IsBigO.of_bound ((2 : ℝ) ^ (-ν)) ?_
    filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    rw [div_eq_mul_inv, mul_rpow hx.le (by positivity), norm_mul,
      norm_of_nonneg (rpow_nonneg hx.le _), norm_of_nonneg (rpow_nonneg (by positivity) _),
      inv_rpow zero_le_two, ← rpow_neg zero_le_two, mul_comm]
  have hsq : (fun x : ℝ ↦ s * (x / 2) ^ 2) =O[𝓝[>] 0] (fun x : ℝ ↦ x ^ 2) := by
    refine IsBigO.of_bound (|s| / 4) ?_
    filter_upwards [self_mem_nhdsWithin] with x _
    rw [norm_eq_abs, norm_eq_abs, abs_mul, abs_pow, abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2),
      div_pow, abs_pow]
    ring_nf; exact le_rfl
  refine (hpow.mul (hhg.trans hsq)).congr' (Eventually.of_forall fun _ ↦ rfl) ?_
  filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
  rw [rpow_add hx, rpow_two]

/-- Two-term small-argument expansion of `Real.besselJ`:
`J_ν(x) - (x / 2)^ν / Γ(ν + 1) = O(x^(ν + 2))` as `x → 0⁺`. -/
theorem isBigO_besselJRemainder_nhdsGT_zero (ν : ℝ) :
    besselJRemainder ν =O[𝓝[>] 0] (fun x : ℝ ↦ x ^ (ν + 2)) := by
  refine (isBigO_rpow_mul_hg_sub_nhdsGT_zero ν (-1)).congr' ?_ (Eventually.of_forall fun _ ↦ rfl)
  filter_upwards [self_mem_nhdsWithin] with x _
  dsimp only [besselJRemainder]
  rw [besselJ_eq_rpow_mul, neg_one_mul, mul_sub, ← div_eq_mul_inv]

/-- Two-term small-argument expansion of `Real.besselI`:
`I_ν(x) - (x / 2)^ν / Γ(ν + 1) = O(x^(ν + 2))` as `x → 0⁺`. -/
theorem isBigO_besselI_sub_leading_nhdsGT_zero (ν : ℝ) :
    (fun x : ℝ ↦ besselI ν x - (x / 2) ^ ν / Gamma (ν + 1)) =O[𝓝[>] 0]
      (fun x : ℝ ↦ x ^ (ν + 2)) := by
  refine (isBigO_rpow_mul_hg_sub_nhdsGT_zero ν 1).congr' ?_ (Eventually.of_forall fun _ ↦ rfl)
  filter_upwards [self_mem_nhdsWithin] with x _
  rw [besselI_eq_rpow_mul, one_mul, mul_sub, ← div_eq_mul_inv]

/-! ### Two-term small-argument asymptotics of `Real.besselK` -/

/-- Singular leading small-argument term `Γ(ν) / 2 * (x / 2)^(-ν)` of `Real.besselK`. -/
def besselKLeadNeg (ν x : ℝ) : ℝ := Gamma ν / 2 * (x / 2) ^ (-ν)

/-- Unfolding formula for `Real.besselKLeadNeg`. -/
theorem besselKLeadNeg_def (ν x : ℝ) :
    besselKLeadNeg ν x = Gamma ν / 2 * (x / 2) ^ (-ν) := by rfl

/-- Regular leading small-argument term `Γ(-ν) / 2 * (x / 2)^ν` of `Real.besselK`. -/
def besselKLeadPos (ν x : ℝ) : ℝ := Gamma (-ν) / 2 * (x / 2) ^ ν

/-- Unfolding formula for `Real.besselKLeadPos`. -/
theorem besselKLeadPos_def (ν x : ℝ) :
    besselKLeadPos ν x = Gamma (-ν) / 2 * (x / 2) ^ ν := by rfl

/-- Two-term small-argument remainder
`K_ν(x) - (Γ(ν) / 2 * (x / 2)^(-ν) + Γ(-ν) / 2 * (x / 2)^ν)` of `Real.besselK`. -/
def besselKRemainder (ν x : ℝ) : ℝ := besselK ν x - (besselKLeadNeg ν x + besselKLeadPos ν x)

/-- Unfolding formula for `Real.besselKRemainder`. -/
theorem besselKRemainder_def (ν x : ℝ) :
    besselKRemainder ν x = besselK ν x - (besselKLeadNeg ν x + besselKLeadPos ν x) := by rfl

/-- Exact two-term decomposition
`K_ν(x) = besselKLeadNeg ν x + besselKLeadPos ν x + besselKRemainder ν x`. -/
theorem besselK_eq_lead_add_remainder (ν x : ℝ) :
    besselK ν x = besselKLeadNeg ν x + besselKLeadPos ν x + besselKRemainder ν x := by
  rw [besselKRemainder_def]; ring

/-- Order symmetry `besselKRemainder (-ν) x = besselKRemainder ν x`. -/
@[simp, grind =]
theorem besselKRemainder_neg_left (ν x : ℝ) :
    besselKRemainder (-ν) x = besselKRemainder ν x := by
  simp only [besselKRemainder_def, besselKLeadNeg_def, besselKLeadPos_def, besselK_neg_left,
    neg_neg, add_comm]

private lemma pi_div_two_mul_sin_mul_inv_Gamma_one_sub {ν : ℝ} (hsin : sin (π * ν) ≠ 0) :
    π / (2 * sin (π * ν)) * (Gamma (1 - ν))⁻¹ = Gamma ν / 2 := by
  have href := Gamma_mul_Gamma_one_sub ν
  have hG1 : Gamma (1 - ν) ≠ 0 := fun h0 ↦
    div_ne_zero pi_ne_zero hsin (by simpa [h0] using href.symm)
  field_simp [hsin, hG1] at href ⊢; linarith

private lemma neg_pi_div_two_mul_sin_mul_inv_Gamma_add_one {ν : ℝ} (hsin : sin (π * ν) ≠ 0) :
    -(π / (2 * sin (π * ν)) * (Gamma (ν + 1))⁻¹) = Gamma (-ν) / 2 := by
  have h := pi_div_two_mul_sin_mul_inv_Gamma_one_sub
    (ν := -ν) (by rwa [mul_neg, sin_neg, neg_ne_zero])
  rw [mul_neg, sin_neg, show 1 - -ν = ν + 1 by ring] at h
  linarith [show π / (2 * -sin (π * ν)) * (Gamma (ν + 1))⁻¹ =
    -(π / (2 * sin (π * ν)) * (Gamma (ν + 1))⁻¹) by ring]

private lemma isBigO_rpow_of_le_nhdsGT_zero {a b : ℝ} (hab : b ≤ a) :
    (fun x : ℝ ↦ x ^ a) =O[𝓝[>] 0] (fun x : ℝ ↦ x ^ b) := by
  refine IsBigO.of_bound 1 ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with x hx
  rw [one_mul, norm_of_nonneg (rpow_nonneg hx.1.le _), norm_of_nonneg (rpow_nonneg hx.1.le _)]
  exact rpow_le_rpow_of_exponent_ge hx.1 hx.2.le hab

/-- Two-term small-argument remainder bound for `Real.besselK` at any non-integer order
(`sin (π * ν) ≠ 0`): `besselKRemainder ν =O[𝓝[>] 0] (fun x ↦ x^(2 - |ν|))`. -/
theorem isBigO_besselKRemainder_nhdsGT_zero_of_sin_ne_zero {ν : ℝ} (hsin : sin (π * ν) ≠ 0) :
    besselKRemainder ν =O[𝓝[>] 0] (fun x : ℝ ↦ x ^ (2 - |ν|)) := by
  have h1 := (isBigO_besselI_sub_leading_nhdsGT_zero (-ν)).trans
    (isBigO_rpow_of_le_nhdsGT_zero (b := 2 - |ν|) (by linarith [le_abs_self ν]))
  have h2 := (isBigO_besselI_sub_leading_nhdsGT_zero ν).trans
    (isBigO_rpow_of_le_nhdsGT_zero (b := 2 - |ν|) (by linarith [neg_abs_le ν]))
  refine ((h1.sub h2).const_mul_left (π / (2 * sin (π * ν)))).congr' ?_
    (Eventually.of_forall fun _ ↦ rfl)
  filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
  have hc1 := pi_div_two_mul_sin_mul_inv_Gamma_one_sub hsin
  have hc2 := neg_pi_div_two_mul_sin_mul_inv_Gamma_add_one hsin
  rw [besselKRemainder_def, besselKLeadNeg_def, besselKLeadPos_def,
    besselK_eq_pi_div_two_mul_sin hsin hx, show -ν + 1 = 1 - ν by ring, div_eq_mul_inv,
    div_eq_mul_inv]
  linear_combination -(x / 2) ^ (-ν) * hc1 - (x / 2) ^ ν * hc2

/-- Two-term small-argument remainder bound for `Real.besselK` in the strip `0 < ν < 1`:
`besselKRemainder ν =O[𝓝[>] 0] (fun x ↦ x^(2 - ν))`. -/
theorem isBigO_besselKRemainder_nhdsGT_zero {ν : ℝ} (hν0 : 0 < ν) (hν1 : ν < 1) :
    besselKRemainder ν =O[𝓝[>] 0] (fun x : ℝ ↦ x ^ (2 - ν)) := by
  have hsin : sin (π * ν) ≠ 0 :=
    (sin_pos_of_pos_of_lt_pi (mul_pos pi_pos hν0) (by nlinarith [pi_pos])).ne'
  simpa [abs_of_pos hν0] using isBigO_besselKRemainder_nhdsGT_zero_of_sin_ne_zero hsin

private lemma tendsto_rpow_mul_besselKRemainder_nhdsGT_zero_of_lt {ν p : ℝ}
    (hν0 : 0 < ν) (hν1 : ν < 1) (hp : ν - 2 < p) :
    Tendsto (fun x : ℝ ↦ x ^ p * besselKRemainder ν x) (𝓝[>] 0) (𝓝 0) := by
  have hbig : (fun x : ℝ ↦ x ^ p * besselKRemainder ν x) =O[𝓝[>] 0]
      (fun x : ℝ ↦ x ^ (p + (2 - ν))) := by
    refine ((isBigO_refl (fun x : ℝ ↦ x ^ p) (𝓝[>] 0)).mul
      (isBigO_besselKRemainder_nhdsGT_zero hν0 hν1)).congr' (Eventually.of_forall fun _ ↦ rfl) ?_
    filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x); rw [rpow_add hx]
  have hcont : Continuous fun x : ℝ ↦ x ^ (p + (2 - ν)) :=
    continuous_id.rpow_const fun _ ↦ Or.inr (by linarith)
  exact hbig.trans_tendsto <| by
    simpa [zero_rpow (by linarith : p + (2 - ν) ≠ 0)] using
      (hcont.tendsto 0).mono_left nhdsWithin_le_nhds

/-- For `0 < ν < 1`, `x⁻¹ * besselKRemainder ν x → 0` as `x → 0⁺`. -/
theorem tendsto_inv_mul_besselKRemainder_nhdsGT_zero {ν : ℝ} (hν0 : 0 < ν) (hν1 : ν < 1) :
    Tendsto (fun x : ℝ ↦ x⁻¹ * besselKRemainder ν x) (𝓝[>] 0) (𝓝 0) :=
  (tendsto_rpow_mul_besselKRemainder_nhdsGT_zero_of_lt hν0 hν1 (p := -1) (by linarith)).congr'
    (Eventually.of_forall fun x ↦ by rw [rpow_neg_one])

/-- For `0 < ν < 1`, `x^(ν - 1) * besselKRemainder ν x → 0` as `x → 0⁺`. -/
theorem tendsto_rpow_sub_one_mul_besselKRemainder_nhdsGT_zero {ν : ℝ} (hν0 : 0 < ν) (hν1 : ν < 1) :
    Tendsto (fun x : ℝ ↦ x ^ (ν - 1) * besselKRemainder ν x) (𝓝[>] 0) (𝓝 0) :=
  tendsto_rpow_mul_besselKRemainder_nhdsGT_zero_of_lt hν0 hν1 (by linarith)

/-- For `0 < ν < 1`, `x^ν * besselKRemainder ν x → 0` as `x → 0⁺`. -/
theorem tendsto_rpow_mul_besselKRemainder_nhdsGT_zero {ν : ℝ} (hν0 : 0 < ν) (hν1 : ν < 1) :
    Tendsto (fun x : ℝ ↦ x ^ ν * besselKRemainder ν x) (𝓝[>] 0) (𝓝 0) :=
  tendsto_rpow_mul_besselKRemainder_nhdsGT_zero_of_lt hν0 hν1 (by linarith)

/-- For `0 < ν < 1`, `besselKRemainder ν x → 0` as `x → 0⁺`. -/
theorem tendsto_besselKRemainder_nhdsGT_zero {ν : ℝ} (hν0 : 0 < ν) (hν1 : ν < 1) :
    Tendsto (besselKRemainder ν) (𝓝[>] 0) (𝓝 0) :=
  (tendsto_rpow_mul_besselKRemainder_nhdsGT_zero_of_lt hν0 hν1 (p := 0) (by linarith)).congr'
    (Eventually.of_forall fun x ↦ by rw [rpow_zero, one_mul])

/-! ### Weighted $L^2((0, \infty), r\,\mathrm{d}r)$ integrability thresholds for `K_ν` and `I_ν` -/

private lemma continuousOn_mul_besselK_sq (ν : ℝ) {c : ℝ} (hc : 0 < c) :
    ContinuousOn (fun r : ℝ ↦ r * (besselK ν (c * r)) ^ 2) (Ioi 0) :=
  continuousOn_id.mul (((contDiffOn_besselK_Ioi ν).continuousOn.comp
    (continuous_const.mul continuous_id).continuousOn fun _ hr ↦ mul_pos hc hr).pow 2)

private lemma exists_pos_of_eventually_nhdsGT_zero {P : ℝ → Prop}
    (h : ∀ᶠ x in 𝓝[>] (0 : ℝ), P x) : ∃ δ > 0, ∀ x : ℝ, 0 < x → x < δ → P x := by
  obtain ⟨δ, hδ, hP⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp h)
  exact ⟨δ, hδ, fun x hx0 hxδ ↦ hP (by rwa [Real.dist_eq, sub_zero, abs_of_pos hx0]) hx0⟩

/-- Tail weighted $L^2$ integrability of `Real.besselK`: for every `ν : ℝ`, `0 < c`, and `0 < R`,
`r ↦ r * (besselK ν (c * r)) ^ 2` is integrable on `(R, ∞)`. -/
theorem integrableOn_mul_besselK_sq_Ioi_of_pos (ν : ℝ) {c R : ℝ} (hc : 0 < c) (hR : 0 < R) :
    IntegrableOn (fun r : ℝ ↦ r * (besselK ν (c * r)) ^ 2) (Ioi R) := by
  set C : ℝ := (2 * π / c) * exp (ν ^ 2 / (c * R))
  refine ((integrableOn_exp_mul_Ioi (by linarith : -(2 * c) < 0) R).const_mul C).mono'
    (((continuousOn_mul_besselK_sq ν hc).mono (Ioi_subset_Ioi hR.le)).aestronglyMeasurable
      measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r (hr : R < r)
  have hr0 : 0 < r := hR.trans hr
  have hcr : 0 < c * r := mul_pos hc hr0
  have hsq : (besselK ν (c * r)) ^ 2 ≤
      (2 * π / (c * r)) * exp (-(2 * c) * r + ν ^ 2 / (c * r)) := by
    calc (besselK ν (c * r)) ^ 2
        ≤ (√(2 * π / (c * r)) * exp (-(c * r) + ν ^ 2 / (2 * (c * r)))) ^ 2 :=
          pow_le_pow_left₀ (besselK_pos ν hcr).le (besselK_le_sqrt_two_mul_pi_div_mul_exp ν hcr) 2
      _ = (2 * π / (c * r)) * exp (-(2 * c) * r + ν ^ 2 / (c * r)) := by
          rw [mul_pow, sq_sqrt (by positivity), ← exp_natCast_mul]
          congr 2; field_simp [hc.ne', hr0.ne']; ring
  have hexp_le : exp (ν ^ 2 / (c * r)) ≤ exp (ν ^ 2 / (c * R)) :=
    exp_le_exp.mpr <| div_le_div_of_nonneg_left (sq_nonneg ν) (mul_pos hc hR)
      (mul_le_mul_of_nonneg_left hr.le hc.le)
  rw [norm_of_nonneg (by positivity)]
  calc r * (besselK ν (c * r)) ^ 2
      ≤ r * ((2 * π / (c * r)) * exp (-(2 * c) * r + ν ^ 2 / (c * r))) :=
        mul_le_mul_of_nonneg_left hsq hr0.le
    _ = (2 * π / c) * exp (ν ^ 2 / (c * r)) * exp (-(2 * c) * r) := by
        rw [exp_add]; field_simp [hc.ne', hr0.ne']
    _ ≤ C * exp (-(2 * c) * r) := by dsimp only [C]; gcongr

private lemma rpow_sq_mul_eq {c r C p : ℝ} (hc : 0 < c) (hr : 0 < r) :
    r * (C * (c * r) ^ ((p - 1) / 2)) ^ 2 = C ^ 2 * c ^ (p - 1) * r ^ p := by
  have hsq : ((c * r) ^ ((p - 1) / 2)) ^ 2 = c ^ (p - 1) * r ^ (p - 1) := by
    rw [← rpow_two, ← rpow_mul (mul_pos hc hr).le, div_mul_cancel₀ _ two_ne_zero,
      mul_rpow hc.le hr.le]
  have hpow : r * r ^ (p - 1) = r ^ p := by
    nth_rw 1 [← rpow_one r]; rw [← rpow_add hr, show 1 + (p - 1) = p by ring]
  rw [mul_pow, hsq]; linear_combination C ^ 2 * c ^ (p - 1) * hpow

private lemma mul_lt_of_le_div_two_mul {c r δ' : ℝ} (hc : 0 < c) (hδ' : 0 < δ')
    (hr : r ≤ δ' / (2 * c)) : c * r < δ' := by
  have h1 := mul_le_mul_of_nonneg_left hr hc.le
  have h2 : c * (δ' / (2 * c)) = δ' / 2 := by field_simp [hc.ne']
  linarith

private lemma integrableOn_mul_sq_Ioc_of_rpow_bound {f : ℝ → ℝ} {c R p : ℝ}
    (hc : 0 < c) (hR : 0 < R) (hp : -1 < p) (hcont : ContinuousOn f (Ioi 0))
    (hbound : ∃ C ≥ 0, ∃ δ' > 0, ∀ x : ℝ, 0 < x → x < δ' → |f x| ≤ C * x ^ ((p - 1) / 2)) :
    IntegrableOn (fun r : ℝ ↦ r * (f (c * r)) ^ 2) (Ioc 0 R) := by
  obtain ⟨C, hC0, δ', hδ', hle⟩ := hbound
  set δ : ℝ := min R (δ' / (2 * c))
  have hδ : 0 < δ := lt_min hR (by positivity)
  have hcont_sq : ContinuousOn (fun r : ℝ ↦ r * (f (c * r)) ^ 2) (Ioi 0) :=
    continuousOn_id.mul
      ((hcont.comp (continuous_const.mul continuous_id).continuousOn fun _ hr ↦ mul_pos hc hr).pow
        2)
  have hnear : IntegrableOn (fun r : ℝ ↦ r * (f (c * r)) ^ 2) (Ioc 0 δ) := by
    have hrpow : IntegrableOn (fun r : ℝ ↦ C ^ 2 * c ^ (p - 1) * r ^ p) (Ioc 0 δ) :=
      (((intervalIntegral.integrableOn_Ioo_rpow_iff hδ).mpr hp).congr_set_ae
        Ioo_ae_eq_Ioc.symm).const_mul _
    refine hrpow.mono'
      ((hcont_sq.mono Ioc_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioc) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    have hr0 : 0 < r := hr.1
    have hcr_lt := mul_lt_of_le_div_two_mul hc hδ' (hr.2.trans (min_le_right _ _))
    rw [norm_of_nonneg (by positivity), ← rpow_sq_mul_eq hc hr0, ← sq_abs (f (c * r))]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (abs_nonneg _) (hle (c * r) (mul_pos hc hr0) hcr_lt) 2) hr0.le
  have hsub : Icc δ R ⊆ Ioi 0 := fun _ hx ↦ hδ.trans_le hx.1
  have hmid : IntegrableOn (fun r : ℝ ↦ r * (f (c * r)) ^ 2) (Ioc δ R) :=
    (hcont_sq.mono hsub).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  rw [← Ioc_union_Ioc_eq_Ioc hδ.le (min_le_left _ _)]
  exact hnear.union hmid

private lemma not_integrableOn_mul_sq_Ioc_of_rpow_lower {f : ℝ → ℝ} {c R p : ℝ}
    (hc : 0 < c) (hR : 0 < R) (hp : p ≤ -1)
    (hbound : ∃ C > 0, ∃ δ' > 0, ∀ x : ℝ, 0 < x → x < δ' → C * x ^ ((p - 1) / 2) ≤ |f x|) :
    ¬ IntegrableOn (fun r : ℝ ↦ r * (f (c * r)) ^ 2) (Ioc 0 R) := by
  intro hint
  obtain ⟨C, hC0, δ', hδ', hge⟩ := hbound
  set δ : ℝ := min R (δ' / (2 * c))
  have hδ : 0 < δ := lt_min hR (by positivity)
  have hsub : IntegrableOn (fun r : ℝ ↦ r * (f (c * r)) ^ 2) (Ioo 0 δ) :=
    hint.mono_set (Ioo_subset_Ioc_self.trans (Ioc_subset_Ioc_right (min_le_left _ _)))
  set K : ℝ := C ^ 2 * c ^ (p - 1)
  have hK : 0 < K := by positivity
  have hrpow : IntegrableOn (fun r : ℝ ↦ r ^ p) (Ioo 0 δ) := by
    refine (hsub.const_mul K⁻¹).mono' (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    have hr0 : 0 < r := hr.1
    have hcr_lt := mul_lt_of_le_div_two_mul hc hδ' (hr.2.le.trans (min_le_right _ _))
    have hle : K * r ^ p ≤ r * (f (c * r)) ^ 2 := by
      rw [← rpow_sq_mul_eq hc hr0, ← sq_abs (f (c * r))]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) (hge (c * r) (mul_pos hc hr0) hcr_lt) 2) hr0.le
    rw [norm_of_nonneg (rpow_nonneg hr0.le _)]
    have := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hK.le)
    rwa [inv_mul_cancel_left₀ hK.ne'] at this
  exact hp.not_gt ((intervalIntegral.integrableOn_Ioo_rpow_iff hδ).mp hrpow)

private lemma integrableOn_mul_besselK_zero_sq_Ioc {c R : ℝ} (hc : 0 < c) (hR : 0 < R) :
    IntegrableOn (fun r : ℝ ↦ r * (besselK 0 (c * r)) ^ 2) (Ioc 0 R) := by
  refine integrableOn_mul_sq_Ioc_of_rpow_bound (p := 1 / 2) hc hR (by norm_num)
    (contDiffOn_besselK_Ioi 0).continuousOn ⟨5 * (2 : ℝ) ^ (1 / 4 : ℝ), by positivity, 1,
      zero_lt_one, fun x hx0 hx1 ↦ ?_⟩
  set y : ℝ := 2 / x
  have hy1 : 1 ≤ y := (one_le_div hx0).mpr (by linarith)
  have hy0 : 0 < y := zero_lt_one.trans_le hy1
  have hlog : log y ≤ 4 * y ^ (1 / 4 : ℝ) := by
    have h1 := log_le_sub_one_of_pos (rpow_pos_of_pos hy0 (1 / 4 : ℝ))
    rw [log_rpow hy0] at h1; linarith
  have hy_ge : 1 ≤ y ^ (1 / 4 : ℝ) := one_le_rpow hy1 (by norm_num)
  have hexp1 : exp (-1 : ℝ) ≤ 1 := exp_le_one_iff.mpr (by norm_num)
  have hy_eq : y ^ (1 / 4 : ℝ) = (2 : ℝ) ^ (1 / 4 : ℝ) * x ^ ((1 / 2 - 1 : ℝ) / 2) := by
    dsimp [y]
    rw [div_eq_mul_inv, mul_rpow zero_le_two (inv_nonneg.mpr hx0.le), inv_rpow hx0.le,
      ← rpow_neg hx0.le]; congr 2; norm_num
  have hK := besselK_zero_le_log_two_div_add_exp_neg_one hx0 (by linarith : x ≤ 2)
  rw [abs_of_pos (besselK_pos 0 hx0), mul_assoc, ← hy_eq]; linarith

private lemma integrableOn_mul_besselK_pos_sq_Ioc {ν c R : ℝ}
    (hν0 : 0 < ν) (hν1 : ν < 1) (hc : 0 < c) (hR : 0 < R) :
    IntegrableOn (fun r : ℝ ↦ r * (besselK ν (c * r)) ^ 2) (Ioc 0 R) := by
  set L : ℝ := (2 : ℝ) ^ (ν - 1) * Gamma ν
  have hL : 0 < L := mul_pos (rpow_pos_of_pos two_pos _) (Gamma_pos_of_pos hν0)
  obtain ⟨δ', hδ', hbound⟩ := exists_pos_of_eventually_nhdsGT_zero
    ((tendsto_rpow_mul_besselK_nhdsGT_zero hν0).eventually (Iio_mem_nhds (by linarith : L < 2 * L)))
  refine integrableOn_mul_sq_Ioc_of_rpow_bound (p := 1 - 2 * ν) hc hR (by linarith)
    (contDiffOn_besselK_Ioi ν).continuousOn ⟨2 * L, by positivity, δ', hδ', fun x hx0 hxδ ↦ ?_⟩
  rw [abs_of_pos (besselK_pos ν hx0), show (1 - 2 * ν - 1) / 2 = -ν by ring]
  have hmul := mul_le_mul_of_nonneg_left (hbound x hx0 hxδ).le (rpow_nonneg hx0.le (-ν))
  rw [← mul_assoc, ← rpow_add hx0, neg_add_cancel, rpow_zero, one_mul] at hmul; linarith

private lemma not_integrableOn_mul_besselK_sq_Ioc_of_one_le {ν c R : ℝ}
    (hν : 1 ≤ ν) (hc : 0 < c) (hR : 0 < R) :
    ¬ IntegrableOn (fun r : ℝ ↦ r * (besselK ν (c * r)) ^ 2) (Ioc 0 R) := by
  have hν0 : 0 < ν := zero_lt_one.trans_le hν
  set L : ℝ := (2 : ℝ) ^ (ν - 1) * Gamma ν
  have hL : 0 < L := mul_pos (rpow_pos_of_pos two_pos _) (Gamma_pos_of_pos hν0)
  obtain ⟨δ', hδ', hbound⟩ := exists_pos_of_eventually_nhdsGT_zero
    ((tendsto_rpow_mul_besselK_nhdsGT_zero hν0).eventually (Ioi_mem_nhds (by linarith : L / 2 < L)))
  refine not_integrableOn_mul_sq_Ioc_of_rpow_lower (p := 1 - 2 * ν) hc hR (by linarith)
    ⟨L / 2, by positivity, δ', hδ', fun x hx0 hxδ ↦ ?_⟩
  rw [abs_of_pos (besselK_pos ν hx0), show (1 - 2 * ν - 1) / 2 = -ν by ring]
  have hmul := mul_le_mul_of_nonneg_left (hbound x hx0 hxδ).le (rpow_nonneg hx0.le (-ν))
  rw [← mul_assoc, ← rpow_add hx0, neg_add_cancel, rpow_zero, one_mul] at hmul; linarith

/-- Sharp near-origin weighted $L^2$ threshold for `Real.besselK`: for `0 < c` and `0 < R`,
`r ↦ r * (besselK ν (c * r)) ^ 2` is integrable on `(0, R]` if and only if `|ν| < 1`. -/
theorem integrableOn_mul_besselK_sq_Ioc_iff {ν c R : ℝ} (hc : 0 < c) (hR : 0 < R) :
    IntegrableOn (fun r : ℝ ↦ r * (besselK ν (c * r)) ^ 2) (Ioc 0 R) ↔ |ν| < 1 := by
  have heven : IntegrableOn (fun r : ℝ ↦ r * (besselK |ν| (c * r)) ^ 2) (Ioc 0 R) ↔
      IntegrableOn (fun r : ℝ ↦ r * (besselK ν (c * r)) ^ 2) (Ioc 0 R) := by
    rcases le_or_gt 0 ν with hν | hν
    · rw [abs_of_nonneg hν]
    · simp [abs_of_neg hν, besselK_neg_left]
  rw [← heven]
  refine ⟨fun h ↦ lt_of_not_ge fun hge ↦
      not_integrableOn_mul_besselK_sq_Ioc_of_one_le hge hc hR h, fun hlt ↦ ?_⟩
  rcases eq_or_lt_of_le (abs_nonneg ν) with h0 | hpos
  · rw [← h0]; exact integrableOn_mul_besselK_zero_sq_Ioc hc hR
  · exact integrableOn_mul_besselK_pos_sq_Ioc hpos hlt hc hR

/-- **Sharp global $L^2((0, \infty), r\,\mathrm{d}r)$ threshold for `Real.besselK`**: for `0 < c`,
`r ↦ r * (besselK ν (c * r)) ^ 2` is integrable on `(0, ∞)` if and only if `|ν| < 1`. -/
theorem integrableOn_mul_besselK_sq_iff {ν c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun r : ℝ ↦ r * (besselK ν (c * r)) ^ 2) (Ioi 0) ↔ |ν| < 1 := by
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one, integrableOn_union,
    integrableOn_mul_besselK_sq_Ioc_iff hc zero_lt_one]
  exact and_iff_left (integrableOn_mul_besselK_sq_Ioi_of_pos ν hc zero_lt_one)

/-- Near-origin weighted $L^2$ integrability of `besselKRemainder`: for `0 < ν < 1`, `0 < c`,
and `0 < R`, `r ↦ r * (besselKRemainder ν (c * r)) ^ 2` is integrable on `(0, R]`. -/
theorem integrableOn_mul_besselKRemainder_sq_Ioc {ν c R : ℝ}
    (hν0 : 0 < ν) (hν1 : ν < 1) (hc : 0 < c) (hR : 0 < R) :
    IntegrableOn (fun r : ℝ ↦ r * (besselKRemainder ν (c * r)) ^ 2) (Ioc 0 R) := by
  have hcont : ContinuousOn (besselKRemainder ν) (Ioi 0) :=
    (contDiffOn_besselK_Ioi ν).continuousOn.sub
      ((continuousOn_const.mul
          ((continuousOn_id.div_const 2).rpow_const fun _ hx ↦ Or.inl (half_pos hx).ne')).add
        (continuousOn_const.mul
          ((continuousOn_id.div_const 2).rpow_const fun _ hx ↦ Or.inl (half_pos hx).ne')))
  have hlim : Tendsto (fun x : ℝ ↦ |besselKRemainder ν x|) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_besselKRemainder_nhdsGT_zero hν0 hν1).abs
  obtain ⟨δ', hδ', hbound⟩ := exists_pos_of_eventually_nhdsGT_zero
    (hlim.eventually (Iio_mem_nhds zero_lt_one))
  refine integrableOn_mul_sq_Ioc_of_rpow_bound (p := 1) hc hR (by norm_num) hcont
    ⟨1, zero_le_one, δ', hδ', fun x hx0 hxδ ↦ by simpa using (hbound x hx0 hxδ).le⟩

private lemma continuousOn_besselI_Ioi (ν : ℝ) : ContinuousOn (besselI ν) (Ioi 0) :=
  fun r (hr : 0 < r) ↦
    (ContinuousAt.comp (g := fun p : ℝ × ℝ ↦ besselI p.1 p.2) (f := fun x : ℝ ↦ (ν, x))
      (continuousAt_besselI (Or.inl hr.ne'))
      (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt

private lemma abs_besselI_eq_mul_rpow {ν x : ℝ} (hx : 0 < x) :
    |besselI ν x| = |(x / 2) ^ (-ν) * besselI ν x| * (2 : ℝ) ^ (-ν) * x ^ ν := by
  have hx2 : 0 < x / 2 := half_pos hx
  have h1 : (2 : ℝ) ^ (-ν) * x ^ ν = (x / 2) ^ ν := by
    rw [div_eq_mul_inv, mul_rpow hx.le (by positivity), inv_rpow zero_le_two,
      ← rpow_neg zero_le_two, mul_comm]
  rw [abs_mul, abs_of_pos (rpow_pos_of_pos hx2 (-ν)), mul_assoc, h1, mul_comm ((x / 2) ^ (-ν)),
    mul_assoc, ← rpow_add hx2, neg_add_cancel, rpow_zero, mul_one]

private lemma not_integrableOn_mul_besselI_sq_Ioc_of_le_neg_one {ν c R : ℝ}
    (hν : ν ≤ -1) (hnonint : ∀ m : ℕ, ν ≠ -(m : ℝ)) (hc : 0 < c) (hR : 0 < R) :
    ¬ IntegrableOn (fun r : ℝ ↦ r * (besselI ν (c * r)) ^ 2) (Ioc 0 R) := by
  have hGne : Gamma (ν + 1) ≠ 0 := Gamma_ne_zero fun m hm ↦ hnonint (m + 1) (by push_cast; linarith)
  set L : ℝ := |(Gamma (ν + 1))⁻¹|
  have hL : 0 < L := abs_pos.mpr (inv_ne_zero hGne)
  obtain ⟨δ', hδ', hbound⟩ := exists_pos_of_eventually_nhdsGT_zero
    (((tendsto_rpow_neg_mul_besselI_nhdsGT_zero ν).abs).eventually
      (Ioi_mem_nhds (by linarith : L / 2 < L)))
  refine not_integrableOn_mul_sq_Ioc_of_rpow_lower (p := 2 * ν + 1) hc hR (by linarith)
    ⟨L / 2 * (2 : ℝ) ^ (-ν), by positivity, δ', hδ', fun x hx0 hxδ ↦ ?_⟩
  rw [show (2 * ν + 1 - 1) / 2 = ν by ring, abs_besselI_eq_mul_rpow hx0]
  have h := (hbound x hx0 hxδ).le; gcongr

private lemma integrableOn_mul_besselI_sq_Ioc_of_neg_one_lt {ν c R : ℝ}
    (hν : -1 < ν) (hc : 0 < c) (hR : 0 < R) :
    IntegrableOn (fun r : ℝ ↦ r * (besselI ν (c * r)) ^ 2) (Ioc 0 R) := by
  set L : ℝ := |(Gamma (ν + 1))⁻¹| + 1
  obtain ⟨δ', hδ', hbound⟩ := exists_pos_of_eventually_nhdsGT_zero
    (((tendsto_rpow_neg_mul_besselI_nhdsGT_zero ν).abs).eventually
      (Iio_mem_nhds (by linarith : |(Gamma (ν + 1))⁻¹| < L)))
  refine integrableOn_mul_sq_Ioc_of_rpow_bound (p := 2 * ν + 1) hc hR (by linarith)
    (continuousOn_besselI_Ioi ν) ⟨L * (2 : ℝ) ^ (-ν), by positivity, δ', hδ', fun x hx0 hxδ ↦ ?_⟩
  rw [show (2 * ν + 1 - 1) / 2 = ν by ring, abs_besselI_eq_mul_rpow hx0]
  have h := (hbound x hx0 hxδ).le; gcongr

private lemma besselI_neg_nat_eq (m : ℕ) (c : ℝ) :
    (fun r : ℝ ↦ r * (besselI (-(m : ℝ)) (c * r)) ^ 2) =
      fun r : ℝ ↦ r * (besselI (m : ℝ) (c * r)) ^ 2 :=
  funext fun r ↦ by
    rw [show besselI (-(m : ℝ)) (c * r) = besselI (m : ℝ) (c * r) by
      simpa using besselI_neg_int (m : ℤ) (c * r)]

/-- Sharp near-origin weighted $L^2$ threshold for `Real.besselI`: for `0 < c` and `0 < R`,
`r ↦ r * (besselI ν (c * r)) ^ 2` is integrable on `(0, R]` iff `-1 < ν` or `ν ∈ -ℕ`. -/
theorem integrableOn_mul_besselI_sq_Ioc_iff {ν c R : ℝ} (hc : 0 < c) (hR : 0 < R) :
    IntegrableOn (fun r : ℝ ↦ r * (besselI ν (c * r)) ^ 2) (Ioc 0 R) ↔
      -1 < ν ∨ ∃ m : ℕ, ν = -(m : ℝ) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · by_contra! hnot
    exact not_integrableOn_mul_besselI_sq_Ioc_of_le_neg_one hnot.1 hnot.2 hc hR h
  · rcases h with hν | ⟨m, rfl⟩
    · exact integrableOn_mul_besselI_sq_Ioc_of_neg_one_lt hν hc hR
    · rw [besselI_neg_nat_eq]
      exact integrableOn_mul_besselI_sq_Ioc_of_neg_one_lt
        (by linarith [m.cast_nonneg (α := ℝ)]) hc hR

private lemma not_integrableOn_mul_besselI_sq_of_neg_one_lt {ν c : ℝ}
    (hν : -1 < ν) (hc : 0 < c) :
    ¬ IntegrableOn (fun r : ℝ ↦ r * (besselI ν (c * r)) ^ 2) (Ioi 0) := by
  intro hint
  set C : ℝ := ((c / 2) ^ (2 + ν) / Gamma (ν + 2)) ^ 2
  have hGpos : 0 < Gamma (ν + 2) := Gamma_pos_of_pos (by linarith)
  have hCpos : 0 < C := by positivity
  have hconst : IntegrableOn (fun _ : ℝ ↦ C) (Ioi (1 : ℝ)) := by
    refine (hint.mono_set (Ioi_subset_Ioi zero_le_one)).mono' aestronglyMeasurable_const ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r (hr : 1 < r)
    have hr0 : 0 < r := zero_lt_one.trans hr
    have hcr2 : 0 < c * r / 2 := half_pos (mul_pos hc hr0)
    have hI_ge : (c / 2) ^ (2 + ν) / Gamma (ν + 2) ≤ besselI ν (c * r) := by
      have h1 := le_hasSum (hasSum_besselI ν (c * r)) 1 fun j _ ↦ by
        have hGj := Gamma_pos_of_pos (by linarith [j.cast_nonneg (α := ℝ)] : 0 < (j : ℝ) + ν + 1)
        positivity
      simp only [Nat.cast_one, mul_one, Nat.factorial_one, one_mul,
        show (1 : ℝ) + ν + 1 = ν + 2 by ring] at h1
      have hpow_ge : (c / 2) ^ (2 + ν) ≤ (c * r / 2) ^ (2 + ν) := by
        rw [show c * r / 2 = c / 2 * r by ring, mul_rpow (half_pos hc).le hr0.le]
        exact le_mul_of_one_le_right (by positivity) (one_le_rpow hr.le (by linarith))
      exact (div_le_div_of_nonneg_right hpow_ge hGpos.le).trans h1
    rw [norm_of_nonneg hCpos.le]
    calc C = 1 * ((c / 2) ^ (2 + ν) / Gamma (ν + 2)) ^ 2 := by dsimp [C]; ring
      _ ≤ r * (besselI ν (c * r)) ^ 2 :=
        mul_le_mul hr.le (pow_le_pow_left₀ (by positivity) hI_ge 2) (by positivity) hr0.le
  have hfin : volume (Ioi (1 : ℝ)) < ⊤ :=
    (integrableOn_const_iff (C := C)).mp hconst |>.resolve_left (by simp [hCpos.ne'])
  simp at hfin

/-- **Global weighted $L^2$ non-integrability of `Real.besselI`**: for every real order `ν : ℝ`
and every `0 < c`, `r ↦ r * (besselI ν (c * r)) ^ 2` is NOT integrable on `(0, ∞)`. -/
theorem not_integrableOn_mul_besselI_sq {ν c : ℝ} (hc : 0 < c) :
    ¬ IntegrableOn (fun r : ℝ ↦ r * (besselI ν (c * r)) ^ 2) (Ioi 0) := by
  by_cases h : -1 < ν
  · exact not_integrableOn_mul_besselI_sq_of_neg_one_lt h hc
  · by_cases hint : ∃ m : ℕ, ν = -(m : ℝ)
    · obtain ⟨m, rfl⟩ := hint
      rw [besselI_neg_nat_eq]
      exact not_integrableOn_mul_besselI_sq_of_neg_one_lt (by linarith [m.cast_nonneg (α := ℝ)]) hc
    · push Not at h hint
      exact fun hi ↦ not_integrableOn_mul_besselI_sq_Ioc_of_le_neg_one h hint hc zero_lt_one
        (hi.mono_set Ioc_subset_Ioi_self)

/-! ### Pole-free recursive Hankel asymptotic coefficients and approximations -/

/-- Pole-free recursive Hankel asymptotic coefficients
`a_0(ν) = 1`, `a_{k + 1}(ν) = a_k(ν) * (4 ν² - (2 k + 1)²) / (8 (k + 1))`. -/
def hankelCoeff (ν : ℝ) : ℕ → ℝ
  | 0 => 1
  | k + 1 => hankelCoeff ν k * (4 * ν ^ 2 - (2 * (k : ℝ) + 1) ^ 2) / (8 * ((k : ℝ) + 1))

/-- Unfolding formula for `Real.hankelCoeff`. -/
theorem hankelCoeff_def (ν : ℝ) (k : ℕ) :
    hankelCoeff ν k =
      match k with
      | 0 => 1
      | m + 1 => hankelCoeff ν m * (4 * ν ^ 2 - (2 * (m : ℝ) + 1) ^ 2) / (8 * ((m : ℝ) + 1)) := by
  cases k <;> rfl

@[simp, grind =] theorem hankelCoeff_zero (ν : ℝ) : hankelCoeff ν 0 = 1 := by rfl

@[simp, grind =] theorem hankelCoeff_succ (ν : ℝ) (k : ℕ) :
    hankelCoeff ν (k + 1) =
      hankelCoeff ν k * (4 * ν ^ 2 - (2 * (k : ℝ) + 1) ^ 2) / (8 * ((k : ℝ) + 1)) := by rfl

@[simp, grind =] theorem hankelCoeff_neg (ν : ℝ) (k : ℕ) :
    hankelCoeff (-ν) k = hankelCoeff ν k := by
  induction k with | zero => rfl | succ k ih => simp [ih]

/-- First nontrivial Hankel coefficient `hankelCoeff ν 1 = (4 ν² - 1) / 8`. -/
theorem hankelCoeff_one (ν : ℝ) : hankelCoeff ν 1 = (4 * ν ^ 2 - 1) / 8 := by simp

/-- Exact termination at half-integer orders: `hankelCoeff (m + 1 / 2) k = 0` for all `m < k`. -/
theorem hankelCoeff_nat_add_half_eq_zero {m k : ℕ} (hk : m < k) :
    hankelCoeff ((m : ℝ) + 1 / 2) k = 0 := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [hankelCoeff_succ]
    rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hk) with rfl | hlt
    · rw [show 4 * ((m : ℝ) + 1 / 2) ^ 2 - (2 * (m : ℝ) + 1) ^ 2 = 0 by ring, mul_zero, zero_div]
    · rw [ih hlt, zero_mul, zero_div]

theorem hankelCoeff_one_half (k : ℕ) : hankelCoeff (1 / 2) (k + 1) = 0 := by
  simpa using hankelCoeff_nat_add_half_eq_zero (m := 0) (k := k + 1) (Nat.succ_pos k)

theorem hankelCoeff_neg_one_half (k : ℕ) : hankelCoeff (-1 / 2) (k + 1) = 0 := by
  rw [show (-1 / 2 : ℝ) = -(1 / 2) by ring, hankelCoeff_neg, hankelCoeff_one_half]

/-- Gamma-function ratio representation away from poles (`ν - k + 1 / 2 ∉ -ℕ`):
`hankelCoeff ν k = Γ(ν + k + 1/2) / (k! * 2^k * Γ(ν - k + 1/2))`. -/
theorem hankelCoeff_eq_gamma_div {ν : ℝ} {k : ℕ} (h : ∀ m : ℕ, ν - k + 1 / 2 ≠ -(m : ℝ)) :
    hankelCoeff ν k =
      Gamma (ν + k + 1 / 2) / ((k.factorial : ℝ) * 2 ^ k * Gamma (ν - k + 1 / 2)) := by
  induction k with
  | zero =>
    have hG : Gamma (ν + 1 / 2) ≠ 0 := Gamma_ne_zero fun m hm ↦ h m (by simpa using hm)
    simp only [hankelCoeff_zero, Nat.cast_zero, add_zero, Nat.factorial_zero, Nat.cast_one,
      pow_zero, mul_one, sub_zero, one_mul, div_self hG]
  | succ k ih =>
    have hprev : ∀ m : ℕ, ν - k + 1 / 2 ≠ -(m : ℝ) := fun m hm ↦ h (m + 1) (by push_cast; linarith)
    have h1 : ν + k + 1 / 2 ≠ 0 := fun h0 ↦ h (2 * k + 1) (by push_cast; linarith)
    have h2 : ν - (k + 1 : ℕ) + 1 / 2 ≠ 0 := fun h0 ↦ h 0 (by simpa using h0)
    have hG1 : Gamma (ν - (k + 1 : ℕ) + 1 / 2) ≠ 0 := Gamma_ne_zero h
    have hGp : Gamma (ν + (k + 1 : ℕ) + 1 / 2) = (ν + k + 1 / 2) * Gamma (ν + k + 1 / 2) := by
      rw [show ν + ((k + 1 : ℕ) : ℝ) + 1 / 2 = (ν + k + 1 / 2) + 1 by push_cast; ring,
        Gamma_add_one h1]
    have hGm : Gamma (ν - k + 1 / 2) =
        (ν - (k + 1 : ℕ) + 1 / 2) * Gamma (ν - (k + 1 : ℕ) + 1 / 2) := by
      rw [show ν - (k : ℝ) + 1 / 2 = (ν - (k + 1 : ℕ) + 1 / 2) + 1 by push_cast; ring,
        Gamma_add_one h2]
    rw [hankelCoeff_succ, ih hprev, hGp, hGm, Nat.factorial_succ, pow_succ 2 k]
    set d : ℝ := ν - (k + 1 : ℕ) + 1 / 2
    have hkf : (k.factorial : ℝ) ≠ 0 := by positivity
    have h2k : (2 : ℝ) ^ k ≠ 0 := by positivity
    have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
    have hfac : 4 * ν ^ 2 - (2 * (k : ℝ) + 1) ^ 2 = 4 * (ν + k + 1 / 2) * d := by
      dsimp only [d]; push_cast; ring
    have hcast : (((k + 1) * k.factorial : ℕ) : ℝ) = ((k : ℝ) + 1) * k.factorial := by
      push_cast; ring
    rw [hfac, hcast]; field_simp [hG1, hkf, h2k, hk1, h2]; ring

/-- Gamma-function ratio representation of `Real.hankelCoeff` whenever `k < ν + 1 / 2`. -/
theorem hankelCoeff_eq_gamma_div_of_lt {ν : ℝ} {k : ℕ} (hk : (k : ℝ) < ν + 1 / 2) :
    hankelCoeff ν k =
      Gamma (ν + k + 1 / 2) / ((k.factorial : ℝ) * 2 ^ k * Gamma (ν - k + 1 / 2)) :=
  hankelCoeff_eq_gamma_div fun m hm ↦ by linarith [m.cast_nonneg (α := ℝ)]

/-- Truncated even Hankel polynomial `P_N(ν, z) = ∑_{k < N} (-1)^k * a_{2k}(ν) * (z^(2k))⁻¹`. -/
def hankelEvenPoly (ν : ℝ) (N : ℕ) (z : ℝ) : ℝ :=
  ∑ k ∈ Finset.range N, (-1 : ℝ) ^ k * hankelCoeff ν (2 * k) * (z ^ (2 * k))⁻¹

/-- Unfolding formula for `Real.hankelEvenPoly`. -/
theorem hankelEvenPoly_def (ν : ℝ) (N : ℕ) (z : ℝ) :
    hankelEvenPoly ν N z =
      ∑ k ∈ Finset.range N, (-1 : ℝ) ^ k * hankelCoeff ν (2 * k) * (z ^ (2 * k))⁻¹ := by rfl

@[simp, grind =] theorem hankelEvenPoly_zero (ν z : ℝ) : hankelEvenPoly ν 0 z = 0 := by
  simp [hankelEvenPoly_def]

/-- Step expansion for `Real.hankelEvenPoly`. -/
theorem hankelEvenPoly_succ (ν : ℝ) (N : ℕ) (z : ℝ) :
    hankelEvenPoly ν (N + 1) z =
      hankelEvenPoly ν N z + (-1 : ℝ) ^ N * hankelCoeff ν (2 * N) * (z ^ (2 * N))⁻¹ := by
  simp [hankelEvenPoly_def, Finset.sum_range_succ]

@[simp, grind =] theorem hankelEvenPoly_neg_order (ν : ℝ) (N : ℕ) (z : ℝ) :
    hankelEvenPoly (-ν) N z = hankelEvenPoly ν N z := by simp [hankelEvenPoly_def]

/-- Exact value `hankelEvenPoly (1 / 2) N z = 1` for every `1 ≤ N`. -/
theorem hankelEvenPoly_one_half {N : ℕ} (hN : 1 ≤ N) (z : ℝ) :
    hankelEvenPoly (1 / 2) N z = 1 := by
  rw [hankelEvenPoly_def, Finset.sum_eq_single 0]
  · simp
  · intro k _ hk; obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
    rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, hankelCoeff_one_half, mul_zero, zero_mul]
  · intro h0; exact absurd (Finset.mem_range.mpr (by omega)) h0

/-- Exact value `hankelEvenPoly (-1 / 2) N z = 1` for every `1 ≤ N`. -/
theorem hankelEvenPoly_neg_one_half {N : ℕ} (hN : 1 ≤ N) (z : ℝ) :
    hankelEvenPoly (-1 / 2) N z = 1 := by
  rw [show (-1 / 2 : ℝ) = -(1 / 2) by ring, hankelEvenPoly_neg_order, hankelEvenPoly_one_half hN z]

/-- Truncated odd Hankel polynomial
`Q_N(ν, z) = ∑_{k < N} (-1)^k * a_{2k + 1}(ν) * (z^(2k + 1))⁻¹`. -/
def hankelOddPoly (ν : ℝ) (N : ℕ) (z : ℝ) : ℝ :=
  ∑ k ∈ Finset.range N, (-1 : ℝ) ^ k * hankelCoeff ν (2 * k + 1) * (z ^ (2 * k + 1))⁻¹

/-- Unfolding formula for `Real.hankelOddPoly`. -/
theorem hankelOddPoly_def (ν : ℝ) (N : ℕ) (z : ℝ) :
    hankelOddPoly ν N z =
      ∑ k ∈ Finset.range N, (-1 : ℝ) ^ k * hankelCoeff ν (2 * k + 1) * (z ^ (2 * k + 1))⁻¹ := by
  rfl

@[simp, grind =] theorem hankelOddPoly_zero (ν z : ℝ) : hankelOddPoly ν 0 z = 0 := by
  simp [hankelOddPoly_def]

/-- Step expansion for `Real.hankelOddPoly`. -/
theorem hankelOddPoly_succ (ν : ℝ) (N : ℕ) (z : ℝ) :
    hankelOddPoly ν (N + 1) z =
      hankelOddPoly ν N z + (-1 : ℝ) ^ N * hankelCoeff ν (2 * N + 1) * (z ^ (2 * N + 1))⁻¹ := by
  simp [hankelOddPoly_def, Finset.sum_range_succ]

@[simp, grind =] theorem hankelOddPoly_neg_order (ν : ℝ) (N : ℕ) (z : ℝ) :
    hankelOddPoly (-ν) N z = hankelOddPoly ν N z := by simp [hankelOddPoly_def]

theorem hankelOddPoly_one_half (N : ℕ) (z : ℝ) :
    hankelOddPoly (1 / 2) N z = 0 := by
  rw [hankelOddPoly_def]
  exact Finset.sum_eq_zero fun k _ ↦ by rw [hankelCoeff_one_half, mul_zero, zero_mul]

@[simp, grind =] theorem hankelOddPoly_neg_one_half (N : ℕ) (z : ℝ) :
    hankelOddPoly (-1 / 2) N z = 0 := by
  rw [show (-1 / 2 : ℝ) = -(1 / 2) by ring, hankelOddPoly_neg_order, hankelOddPoly_one_half]

/-- Hankel oscillatory asymptotic phase `ω(ν, x) = x - ν * π / 2 - π / 4`. -/
def hankelPhase (ν x : ℝ) : ℝ := x - ν * π / 2 - π / 4

/-- Unfolding formula for `Real.hankelPhase`. -/
theorem hankelPhase_def (ν x : ℝ) : hankelPhase ν x = x - ν * π / 2 - π / 4 := by rfl

/-- Trigonometric Hankel asymptotic approximation
`√(2 / (π x)) * (cos ω * P_N(ν, x) - sin ω * Q_N(ν, x))` with `ω = hankelPhase ν x`. -/
def hankelCosApprox (ν : ℝ) (N : ℕ) (x : ℝ) : ℝ :=
  sqrt (2 / (π * x)) *
    (cos (hankelPhase ν x) * hankelEvenPoly ν N x - sin (hankelPhase ν x) * hankelOddPoly ν N x)

/-- Unfolding formula for `Real.hankelCosApprox`. -/
theorem hankelCosApprox_def (ν : ℝ) (N : ℕ) (x : ℝ) :
    hankelCosApprox ν N x = sqrt (2 / (π * x)) *
      (cos (hankelPhase ν x) * hankelEvenPoly ν N x -
        sin (hankelPhase ν x) * hankelOddPoly ν N x) := by rfl

/-- Complex exponential Hankel asymptotic approximation
`√(2 / (π x)) * (e^{i ω} (P_N + i Q_N) + e^{-i ω} (P_N - i Q_N)) / 2`. -/
def hankelExpApprox (ν : ℝ) (N : ℕ) (x : ℝ) : ℂ :=
  (sqrt (2 / (π * x)) : ℂ) *
    (Complex.exp (Complex.I * (hankelPhase ν x : ℂ)) *
        ((hankelEvenPoly ν N x : ℂ) + Complex.I * (hankelOddPoly ν N x : ℂ)) +
      Complex.exp (-Complex.I * (hankelPhase ν x : ℂ)) *
        ((hankelEvenPoly ν N x : ℂ) - Complex.I * (hankelOddPoly ν N x : ℂ))) / 2

/-- Unfolding formula for `Real.hankelExpApprox`. -/
theorem hankelExpApprox_def (ν : ℝ) (N : ℕ) (x : ℝ) :
    hankelExpApprox ν N x = (sqrt (2 / (π * x)) : ℂ) *
      (Complex.exp (Complex.I * (hankelPhase ν x : ℂ)) *
          ((hankelEvenPoly ν N x : ℂ) + Complex.I * (hankelOddPoly ν N x : ℂ)) +
        Complex.exp (-Complex.I * (hankelPhase ν x : ℂ)) *
          ((hankelEvenPoly ν N x : ℂ) - Complex.I * (hankelOddPoly ν N x : ℂ))) / 2 := by rfl

/-- Algebraic equivalence `hankelExpApprox ν N x = (hankelCosApprox ν N x : ℂ)`. -/
theorem hankelExpApprox_eq_ofReal_hankelCosApprox (ν : ℝ) (N : ℕ) (x : ℝ) :
    hankelExpApprox ν N x = (hankelCosApprox ν N x : ℂ) := by
  rw [hankelExpApprox_def, hankelCosApprox_def]
  set ω : ℝ := hankelPhase ν x
  have h1 : Complex.exp (Complex.I * (ω : ℂ)) = (cos ω : ℂ) + (sin ω : ℂ) * Complex.I := by
    rw [mul_comm, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
  have h2 : Complex.exp (-Complex.I * (ω : ℂ)) = (cos ω : ℂ) - (sin ω : ℂ) * Complex.I := by
    rw [show -Complex.I * (ω : ℂ) = ((-(ω : ℝ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, cos_neg, sin_neg]
    push_cast; ring
  rw [h1, h2]; simp only [Complex.ofReal_mul, Complex.ofReal_sub]
  linear_combination (sqrt (2 / (π * x)) : ℂ) * (sin ω : ℂ) * (hankelOddPoly ν N x : ℂ) *
    Complex.I_sq

@[simp] theorem hankelExpApprox_re (ν : ℝ) (N : ℕ) (x : ℝ) :
    (hankelExpApprox ν N x).re = hankelCosApprox ν N x := by
  rw [hankelExpApprox_eq_ofReal_hankelCosApprox, Complex.ofReal_re]

@[simp] theorem hankelExpApprox_im (ν : ℝ) (N : ℕ) (x : ℝ) : (hankelExpApprox ν N x).im = 0 := by
  rw [hankelExpApprox_eq_ofReal_hankelCosApprox, Complex.ofReal_im]

/-- Exactness at order `ν = 1 / 2`: `hankelCosApprox (1 / 2) N x = besselJ (1 / 2) x`. -/
theorem hankelCosApprox_one_half {N : ℕ} (hN : 1 ≤ N) {x : ℝ} (hx : 0 < x) :
    hankelCosApprox (1 / 2) N x = besselJ (1 / 2) x := by
  rw [hankelCosApprox_def, hankelEvenPoly_one_half hN, hankelOddPoly_one_half, hankelPhase_def,
    show x - (1 / 2 : ℝ) * π / 2 - π / 4 = x - π / 2 by ring, cos_sub_pi_div_two,
    besselJ_one_half hx]; ring

/-- Exactness at order `ν = -1 / 2`: `hankelCosApprox (-1 / 2) N x = besselJ (-1 / 2) x`. -/
theorem hankelCosApprox_neg_one_half {N : ℕ} (hN : 1 ≤ N) {x : ℝ} (hx : 0 < x) :
    hankelCosApprox (-1 / 2) N x = besselJ (-1 / 2) x := by
  rw [hankelCosApprox_def, hankelEvenPoly_neg_one_half hN, hankelOddPoly_neg_one_half,
    hankelPhase_def, show x - (-1 / 2 : ℝ) * π / 2 - π / 4 = x by ring,
    besselJ_neg_one_half hx]; ring

/-- Exactness of the complex exponential Hankel approximation at order `ν = 1 / 2`. -/
theorem hankelExpApprox_one_half {N : ℕ} (hN : 1 ≤ N) {x : ℝ} (hx : 0 < x) :
    hankelExpApprox (1 / 2) N x = (besselJ (1 / 2) x : ℂ) := by
  rw [hankelExpApprox_eq_ofReal_hankelCosApprox, hankelCosApprox_one_half hN hx]

/-- Exactness of the complex exponential Hankel approximation at order `ν = -1 / 2`. -/
theorem hankelExpApprox_neg_one_half {N : ℕ} (hN : 1 ≤ N) {x : ℝ} (hx : 0 < x) :
    hankelExpApprox (-1 / 2) N x = (besselJ (-1 / 2) x : ℂ) := by
  rw [hankelExpApprox_eq_ofReal_hankelCosApprox, hankelCosApprox_neg_one_half hN hx]

/-- Spherical closed form `J_{3/2}(x) = √(2 / (π x)) * (sin x / x - cos x)` for `0 < x`. -/
theorem besselJ_three_halves {x : ℝ} (hx : 0 < x) :
    besselJ (3 / 2) x = sqrt (2 / (π * x)) * (sin x / x - cos x) := by
  have hrec := two_mul_self_mul_besselJ (1 / 2) x
  rw [show (1 / 2 : ℝ) - 1 = -1 / 2 by ring, show (1 / 2 : ℝ) + 1 = 3 / 2 by ring,
    besselJ_one_half hx, besselJ_neg_one_half hx] at hrec
  field_simp [hx.ne'] at hrec ⊢; linarith

/-- Exactness at order `ν = 3 / 2` (both `P_N = 1` and `Q_N = 1 / x` nonzero):
`hankelCosApprox (3 / 2) N x = besselJ (3 / 2) x` for `1 ≤ N` and `0 < x`. -/
theorem hankelCosApprox_three_halves {N : ℕ} (hN : 1 ≤ N) {x : ℝ} (hx : 0 < x) :
    hankelCosApprox (3 / 2) N x = besselJ (3 / 2) x := by
  have h32 : (3 / 2 : ℝ) = ((1 : ℕ) : ℝ) + 1 / 2 := by norm_num
  have hP : hankelEvenPoly (3 / 2) N x = 1 := by
    rw [hankelEvenPoly_def, Finset.sum_eq_single 0]
    · simp
    · intro k _ hk; rw [h32, hankelCoeff_nat_add_half_eq_zero (by omega), mul_zero, zero_mul]
    · intro h0; exact absurd (Finset.mem_range.mpr (by omega)) h0
  have hQ : hankelOddPoly (3 / 2) N x = x⁻¹ := by
    rw [hankelOddPoly_def, Finset.sum_eq_single 0]
    · simp; norm_num
    · intro k _ hk; rw [h32, hankelCoeff_nat_add_half_eq_zero (by omega), mul_zero, zero_mul]
    · intro h0; exact absurd (Finset.mem_range.mpr (by omega)) h0
  rw [hankelCosApprox_def, hP, hQ, hankelPhase_def,
    show x - (3 / 2 : ℝ) * π / 2 - π / 4 = x - π by ring, cos_sub_pi, sin_sub_pi,
    besselJ_three_halves hx, div_eq_mul_inv]; ring

/-! ### Positive and negative sharpness witnesses -/

/-- Positive $L^2$ witness: `r ↦ r * (besselK (1 / 2) r) ^ 2` is integrable on `(0, ∞)`. -/
theorem integrableOn_mul_besselK_one_half_sq :
    IntegrableOn (fun r : ℝ ↦ r * (besselK (1 / 2) r) ^ 2) (Ioi 0) := by
  simpa using (integrableOn_mul_besselK_sq_iff (ν := 1 / 2) (c := 1) zero_lt_one).mpr (by norm_num)

/-- Negative $L^2$ boundary witness: `r ↦ r * (besselK 1 r) ^ 2` is not integrable on `(0, ∞)`. -/
theorem not_integrableOn_mul_besselK_one_sq :
    ¬ IntegrableOn (fun r : ℝ ↦ r * (besselK 1 r) ^ 2) (Ioi 0) := by
  simpa using (integrableOn_mul_besselK_sq_iff (ν := 1) (c := 1) zero_lt_one).not.mpr (by norm_num)

/-- Negative $L^2$ witness for `besselI`: `r ↦ r * (besselI 0 r) ^ 2` fails integrability. -/
theorem not_integrableOn_mul_besselI_zero_sq :
    ¬ IntegrableOn (fun r : ℝ ↦ r * (besselI 0 r) ^ 2) (Ioi 0) := by
  simpa using not_integrableOn_mul_besselI_sq (ν := 0) (c := 1) zero_lt_one

/-- Concrete nonzero Hankel coefficient at order `0`: `hankelCoeff 0 1 = -1 / 8`. -/
theorem hankelCoeff_zero_one : hankelCoeff 0 1 = -1 / 8 := by rw [hankelCoeff_one]; norm_num

/-- Nonvanishing witness: `hankelCoeff 0 1 ≠ 0`. -/
theorem hankelCoeff_zero_one_ne_zero : hankelCoeff 0 1 ≠ 0 := by rw [hankelCoeff_zero_one]; norm_num

/-- Vanishing witness at `ν = 1 / 2`: `hankelCoeff (1 / 2) 1 = 0`. -/
theorem hankelCoeff_one_half_one : hankelCoeff (1 / 2) 1 = 0 := hankelCoeff_one_half 0

end Real

end
