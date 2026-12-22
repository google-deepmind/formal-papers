module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Conservative Cell Mean-Shift Remapping

This module develops the conservative cell mean-shift remapping operator `cellMeanShiftRemap` on
measurable subsets `K ⊆ ℝ × ℝ` of positive finite Lebesgue measure:

1. **Definition (`cellMeanShiftRemap`)**: shifting a candidate reconstruction `p` by the unique
   constant `(M - ∫_K p) / volume.real K` so that its cell integral matches a target mass `M`.
2. **Invariance and exact conservation**: constant-shift invariance
   (`cellMeanShiftRemap_add_const`), exact reproduction of mass-matching candidates
   (`cellMeanShiftRemap_of_integral_eq`), integrability on `K` (`integrableOn_cellMeanShiftRemap`),
   and exact mass conservation (`integral_cellMeanShiftRemap`).
3. **Accuracy transfer and minimum-discrepancy optimality**: pointwise `2 * ε₁ + ε₀` accuracy
   transfer (`abs_cellMeanShiftRemap_sub_le_of_mean_error`,
   `abs_cellMeanShiftRemap_integral_sub_le`), $L^\infty(K)$ minimum-discrepancy candidate bound
   (`abs_cellMeanShiftRemap_sub_self_le_of_integral_eq`), exact $L^2(K)$ Pythagorean decomposition
   (`integral_sq_sub_eq_add_cellMeanShiftRemap`), and $L^2(K)$ optimality
   (`integral_sq_cellMeanShiftRemap_sub_le`).

## Main declarations

- `NumericalAnalysis.cellMeanShiftRemap`, `NumericalAnalysis.cellMeanShiftRemap_def`,
  `NumericalAnalysis.cellMeanShiftRemap_of_integral_eq`,
  `NumericalAnalysis.cellMeanShiftRemap_self_integral`,
  `NumericalAnalysis.cellMeanShiftRemap_add_const`,
  `NumericalAnalysis.integrableOn_cellMeanShiftRemap`,
  `NumericalAnalysis.integral_cellMeanShiftRemap`,
  `NumericalAnalysis.abs_cellMeanShiftRemap_sub_le_of_mean_error`,
  `NumericalAnalysis.abs_cellMeanShiftRemap_integral_sub_le`,
  `NumericalAnalysis.abs_cellMeanShiftRemap_sub_self_le_of_integral_eq`,
  `NumericalAnalysis.integral_sq_sub_eq_add_cellMeanShiftRemap`,
  `NumericalAnalysis.integral_sq_cellMeanShiftRemap_sub_le`.

## References

* Nanyi Zheng, Xiaofeng Cai, Jing-Mei Qiu, Jianxian Qiu, *Non-splitting Eulerian-Lagrangian WENO
  schemes for two-dimensional nonlinear convection-diffusion equations*, arXiv:2406.01479 (2024)
  (source licensed under CC BY 4.0).
-/

namespace NumericalAnalysis

open MeasureTheory

/-- Conservative cell mean-shift remapping operator on a cell `K ⊆ ℝ × ℝ`, shifting a candidate
reconstruction `p` by a constant so its integral over `K` matches target mass `M`. -/
@[expose]
public noncomputable def cellMeanShiftRemap (K : Set (ℝ × ℝ)) (p : ℝ × ℝ → ℝ) (M : ℝ)
    (x : ℝ × ℝ) : ℝ :=
  p x - (∫ y in K, p y) / volume.real K + M / volume.real K

public theorem cellMeanShiftRemap_def (K : Set (ℝ × ℝ)) (p : ℝ × ℝ → ℝ) (M : ℝ) (x : ℝ × ℝ) :
    cellMeanShiftRemap K p M x = p x - (∫ y in K, p y) / volume.real K + M / volume.real K :=
  rfl

/-- Exact reproduction when `p` already has cell integral `M`. -/
public theorem cellMeanShiftRemap_of_integral_eq {K : Set (ℝ × ℝ)} {p : ℝ × ℝ → ℝ} {M : ℝ}
    (hpM : ∫ y in K, p y = M) (x : ℝ × ℝ) :
    cellMeanShiftRemap K p M x = p x := by
  rw [cellMeanShiftRemap_def, hpM]; ring

@[simp, grind =]
public theorem cellMeanShiftRemap_self_integral (K : Set (ℝ × ℝ)) (p : ℝ × ℝ → ℝ) (x : ℝ × ℝ) :
    cellMeanShiftRemap K p (∫ y in K, p y) x = p x :=
  cellMeanShiftRemap_of_integral_eq rfl x

/-- Constant-shift invariance: adding any constant `c` to the candidate `p` leaves
`cellMeanShiftRemap K p M` unchanged. -/
public theorem cellMeanShiftRemap_add_const {K : Set (ℝ × ℝ)}
    (hK_fin : volume K ≠ ⊤) (hK_pos : 0 < volume.real K)
    {p : ℝ × ℝ → ℝ} (hp : IntegrableOn p K volume) (c M : ℝ) (x : ℝ × ℝ) :
    cellMeanShiftRemap K (fun y ↦ p y + c) M x = cellMeanShiftRemap K p M x := by
  have hc_int : IntegrableOn (fun _ : ℝ × ℝ ↦ c) K volume := integrableOn_const (hs := hK_fin)
  have hint : (∫ y in K, (p y + c)) = (∫ y in K, p y) + volume.real K * c := by
    rw [integral_add hp hc_int, setIntegral_const, smul_eq_mul]
  rw [cellMeanShiftRemap_def, cellMeanShiftRemap_def, hint]
  field_simp [hK_pos.ne']; ring

/-- Integrability of `cellMeanShiftRemap K p M` on `K`. -/
public theorem integrableOn_cellMeanShiftRemap {K : Set (ℝ × ℝ)} (hK_fin : volume K ≠ ⊤)
    {p : ℝ × ℝ → ℝ} (hp : IntegrableOn p K volume) (M : ℝ) :
    IntegrableOn (cellMeanShiftRemap K p M) K volume :=
  (hp.sub (integrableOn_const (hs := hK_fin))).add (integrableOn_const (hs := hK_fin))

/-- **Exact Mass Conservation of `cellMeanShiftRemap`**: for any cell `K` with
`volume K ≠ ⊤` and `0 < volume.real K`, and any `p` integrable on `K`, the integral of
`cellMeanShiftRemap K p M` over `K` equals `M`. -/
public theorem integral_cellMeanShiftRemap {K : Set (ℝ × ℝ)}
    (hK_fin : volume K ≠ ⊤) (hK_pos : 0 < volume.real K)
    {p : ℝ × ℝ → ℝ} (hp : IntegrableOn p K volume) (M : ℝ) :
    ∫ x in K, cellMeanShiftRemap K p M x = M := by
  have hc1 : IntegrableOn (fun _ : ℝ × ℝ ↦ (∫ y in K, p y) / volume.real K) K volume :=
    integrableOn_const (hs := hK_fin)
  have hc2 : IntegrableOn (fun _ : ℝ × ℝ ↦ M / volume.real K) K volume :=
    integrableOn_const (hs := hK_fin)
  have hsub : IntegrableOn (fun x ↦ p x - (∫ y in K, p y) / volume.real K) K volume := hp.sub hc1
  change (∫ x in K, ((p x - (∫ y in K, p y) / volume.real K) + M / volume.real K)) = M
  rw [integral_add hsub hc2, integral_sub hp hc1,
    setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul]
  field_simp [hK_pos.ne']; ring

private lemma abs_setIntegral_le_mul_volume_real {K : Set (ℝ × ℝ)}
    (hK_meas : MeasurableSet K) (hK_fin : volume K ≠ ⊤)
    {g : ℝ × ℝ → ℝ} (hg : IntegrableOn g K volume) {δ : ℝ}
    (hδ : ∀ y ∈ K, |g y| ≤ δ) :
    |∫ y in K, g y| ≤ δ * volume.real K := by
  have hc : IntegrableOn (fun _ : ℝ × ℝ ↦ δ) K volume := integrableOn_const (hs := hK_fin)
  have hae : ∀ᵐ y ∂volume.restrict K, ‖g y‖ ≤ δ := by
    filter_upwards [ae_restrict_mem hK_meas] with y hy
    simpa only [Real.norm_eq_abs] using hδ y hy
  calc |∫ y in K, g y|
      = ‖∫ y in K, g y‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ y in K, ‖g y‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ _ in K, δ := integral_mono_ae hg.norm hc hae
    _ = δ * volume.real K := by rw [setIntegral_const, smul_eq_mul, mul_comm]

/-- **Pointwise Accuracy Transfer (General Mass Error Form)**: if `|p - u| ≤ ε₁` on `K` and
`|M - ∫_K u| ≤ ε₀ * volume.real K`, then `|cellMeanShiftRemap K p M x - u x| ≤ 2 * ε₁ + ε₀`
for every `x ∈ K`. -/
public theorem abs_cellMeanShiftRemap_sub_le_of_mean_error {K : Set (ℝ × ℝ)}
    (hK_meas : MeasurableSet K) (hK_fin : volume K ≠ ⊤) (hK_pos : 0 < volume.real K)
    {p u : ℝ × ℝ → ℝ} (hp : IntegrableOn p K volume) (hu : IntegrableOn u K volume)
    {M ε₁ ε₀ : ℝ} (hp_err : ∀ y ∈ K, |p y - u y| ≤ ε₁)
    (hM_err : |M - ∫ y in K, u y| ≤ ε₀ * volume.real K)
    {x : ℝ × ℝ} (hx : x ∈ K) :
    |cellMeanShiftRemap K p M x - u x| ≤ 2 * ε₁ + ε₀ := by
  have hdiff_int : (∫ y in K, p y) - (∫ y in K, u y) = ∫ y in K, (p y - u y) :=
    (integral_sub hp hu).symm
  have hp_int_err : |(∫ y in K, p y) - (∫ y in K, u y)| ≤ ε₁ * volume.real K := by
    rw [hdiff_int]
    exact abs_setIntegral_le_mul_volume_real hK_meas hK_fin (hp.sub hu) hp_err
  have hdiv1 : |((∫ y in K, p y) - (∫ y in K, u y)) / volume.real K| ≤ ε₁ := by
    rw [abs_div, abs_of_pos hK_pos]
    exact (div_le_iff₀ hK_pos).mpr hp_int_err
  have hdiv0 : |(M - ∫ y in K, u y) / volume.real K| ≤ ε₀ := by
    rw [abs_div, abs_of_pos hK_pos]
    exact (div_le_iff₀ hK_pos).mpr hM_err
  have hsplit : cellMeanShiftRemap K p M x - u x =
      (p x - u x) + (-(((∫ y in K, p y) - (∫ y in K, u y)) / volume.real K) +
        (M - ∫ y in K, u y) / volume.real K) := by
    rw [cellMeanShiftRemap_def]; field_simp [hK_pos.ne']; ring
  rw [hsplit]
  have htri1 := abs_add_le (p x - u x)
    (-(((∫ y in K, p y) - (∫ y in K, u y)) / volume.real K) +
      (M - ∫ y in K, u y) / volume.real K)
  have htri2 := abs_add_le (-(((∫ y in K, p y) - (∫ y in K, u y)) / volume.real K))
    ((M - ∫ y in K, u y) / volume.real K)
  rw [abs_neg] at htri2
  linarith [hp_err x hx]

/-- **Pointwise Accuracy Transfer for Reference-Field Mass**: if `|p - u| ≤ ε₁` and
`|uRef - u| ≤ ε₀` on `K`, then
`|cellMeanShiftRemap K p (∫ y in K, uRef y) x - u x| ≤ 2 * ε₁ + ε₀` for every `x ∈ K`. -/
public theorem abs_cellMeanShiftRemap_integral_sub_le {K : Set (ℝ × ℝ)}
    (hK_meas : MeasurableSet K) (hK_fin : volume K ≠ ⊤) (hK_pos : 0 < volume.real K)
    {p u uRef : ℝ × ℝ → ℝ} (hp : IntegrableOn p K volume) (hu : IntegrableOn u K volume)
    (huRef : IntegrableOn uRef K volume)
    {ε₁ ε₀ : ℝ} (hp_err : ∀ y ∈ K, |p y - u y| ≤ ε₁)
    (huRef_err : ∀ y ∈ K, |uRef y - u y| ≤ ε₀)
    {x : ℝ × ℝ} (hx : x ∈ K) :
    |cellMeanShiftRemap K p (∫ y in K, uRef y) x - u x| ≤ 2 * ε₁ + ε₀ := by
  refine abs_cellMeanShiftRemap_sub_le_of_mean_error hK_meas hK_fin hK_pos hp hu hp_err ?_ hx
  rw [← integral_sub huRef hu]
  exact abs_setIntegral_le_mul_volume_real hK_meas hK_fin (huRef.sub hu) huRef_err

/-- **$L^\infty(K)$ Minimum-Discrepancy Candidate Bound**: if any conservative candidate `q` with
`∫_K q = M` satisfies `|q y - p y| ≤ δ` on `K`, then `|cellMeanShiftRemap K p M x - p x| ≤ δ`
everywhere on `ℝ × ℝ`. -/
public theorem abs_cellMeanShiftRemap_sub_self_le_of_integral_eq {K : Set (ℝ × ℝ)}
    (hK_meas : MeasurableSet K) (hK_fin : volume K ≠ ⊤) (hK_pos : 0 < volume.real K)
    {p q : ℝ × ℝ → ℝ} (hp : IntegrableOn p K volume) (hq : IntegrableOn q K volume)
    {M δ : ℝ} (hqM : ∫ y in K, q y = M) (hq_err : ∀ y ∈ K, |q y - p y| ≤ δ)
    (x : ℝ × ℝ) :
    |cellMeanShiftRemap K p M x - p x| ≤ δ := by
  have hid : cellMeanShiftRemap K p M x - p x = ((∫ y in K, q y) - (∫ y in K, p y)) /
      volume.real K := by
    rw [cellMeanShiftRemap_def, hqM]; field_simp [hK_pos.ne']; ring
  rw [hid, ← integral_sub hq hp, abs_div, abs_of_pos hK_pos]
  exact (div_le_iff₀ hK_pos).mpr
    (abs_setIntegral_le_mul_volume_real hK_meas hK_fin (hq.sub hp) hq_err)

/-- **Exact $L^2(K)$ Orthogonal Decomposition for `cellMeanShiftRemap`**: for every conservative
candidate `q` (`∫_K q = M`) with `(q - p)^2` integrable on `K`,
`∫_K (q - p)^2 = ∫_K (q - cellMeanShiftRemap K p M)^2 + ∫_K (cellMeanShiftRemap K p M - p)^2`. -/
public theorem integral_sq_sub_eq_add_cellMeanShiftRemap {K : Set (ℝ × ℝ)}
    (hK_fin : volume K ≠ ⊤) (hK_pos : 0 < volume.real K)
    {p q : ℝ × ℝ → ℝ} (hp : IntegrableOn p K volume) (hq : IntegrableOn q K volume)
    (hsq : IntegrableOn (fun x ↦ (q x - p x) ^ 2) K volume)
    {M : ℝ} (hqM : ∫ x in K, q x = M) :
    (∫ x in K, (q x - p x) ^ 2) =
      (∫ x in K, (q x - cellMeanShiftRemap K p M x) ^ 2) +
        ∫ x in K, (cellMeanShiftRemap K p M x - p x) ^ 2 := by
  set pTil := cellMeanShiftRemap K p M
  set c := (M - ∫ y in K, p y) / volume.real K
  have hc_eq : ∀ x, pTil x - p x = c := fun x ↦ by
    simp only [pTil, c, cellMeanShiftRemap_def]; field_simp [hK_pos.ne']; ring
  have hqpTil : ∀ x, q x - pTil x = (q x - p x) - c := fun x ↦ by have := hc_eq x; linarith
  have hsq_rem_eq : (fun x ↦ (q x - pTil x) ^ 2) =
      fun x ↦ ((q x - p x) ^ 2 - 2 * c * (q x - p x)) + c ^ 2 :=
    funext fun x ↦ by rw [hqpTil x]; ring
  have hc2_int : IntegrableOn (fun _ : ℝ × ℝ ↦ c ^ 2) K volume := integrableOn_const (hs := hK_fin)
  have hrem_sq_int : IntegrableOn (fun x ↦ (q x - pTil x) ^ 2) K volume := by
    rw [hsq_rem_eq]; exact (hsq.sub ((hq.sub hp).const_mul (2 * c))).add hc2_int
  have hpTil_int : IntegrableOn pTil K volume := integrableOn_cellMeanShiftRemap hK_fin hp M
  have hcross_int : IntegrableOn (fun x ↦ 2 * c * (q x - pTil x)) K volume :=
    (hq.sub hpTil_int).const_mul (2 * c)
  have hzero_mean : (∫ x in K, (q x - pTil x)) = 0 := by
    rw [integral_sub hq hpTil_int, hqM, integral_cellMeanShiftRemap hK_fin hK_pos hp M, sub_self]
  have hpyth : (fun x ↦ (q x - p x) ^ 2) =
      fun x ↦ ((q x - pTil x) ^ 2 + 2 * c * (q x - pTil x)) + (pTil x - p x) ^ 2 :=
    funext fun x ↦ by rw [hc_eq x, hqpTil x]; ring
  have hshift_sq_int : IntegrableOn (fun x ↦ (pTil x - p x) ^ 2) K volume := by
    simpa only [hc_eq] using hc2_int
  have hsum : IntegrableOn (fun x ↦ (q x - pTil x) ^ 2 + 2 * c * (q x - pTil x)) K volume :=
    hrem_sq_int.add hcross_int
  change (∫ x in K, (q x - p x) ^ 2) = _
  rw [show (fun x ↦ (q x - p x) ^ 2) = fun x ↦
      ((q x - pTil x) ^ 2 + 2 * c * (q x - pTil x)) + (pTil x - p x) ^ 2 from hpyth,
    integral_add hsum hshift_sq_int, integral_add hrem_sq_int hcross_int,
    integral_const_mul, hzero_mean, mul_zero, add_zero]

/-- **$L^2(K)$ Minimum-Discrepancy Candidate Optimality**: `cellMeanShiftRemap K p M` minimizes
`∫_K (q - p)^2` over all integrable functions `q` on `K` with `∫_K q = M` and `(q - p)^2`
integrable on `K`. -/
public theorem integral_sq_cellMeanShiftRemap_sub_le {K : Set (ℝ × ℝ)}
    (hK_fin : volume K ≠ ⊤) (hK_pos : 0 < volume.real K)
    {p q : ℝ × ℝ → ℝ} (hp : IntegrableOn p K volume) (hq : IntegrableOn q K volume)
    (hsq : IntegrableOn (fun x ↦ (q x - p x) ^ 2) K volume)
    {M : ℝ} (hqM : ∫ x in K, q x = M) :
    (∫ x in K, (cellMeanShiftRemap K p M x - p x) ^ 2) ≤ ∫ x in K, (q x - p x) ^ 2 := by
  rw [integral_sq_sub_eq_add_cellMeanShiftRemap hK_fin hK_pos hp hq hsq hqM]
  have hnonneg : 0 ≤ ∫ x in K, (q x - cellMeanShiftRemap K p M x) ^ 2 :=
    integral_nonneg fun _ ↦ sq_nonneg _
  linarith

end NumericalAnalysis
