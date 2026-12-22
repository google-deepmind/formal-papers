module

public import PaperLib.Statistics.Sequential.PVariable
public import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Basic

/-!
# Power, Shafer, and Vovk–Wang Incomplete-Gamma P-to-E Calibrators

This module constructs and analyzes canonical parametric families of direct and reciprocal p-to-e
calibrators on top of `PaperLib.Statistics.Sequential.PVariable`:

- **Power and Shafer calibrators**: `powerPToECalibrator κ` (unit integral for all `0 < κ`,
  admissible on `(0, 1]`, strictly antitone on `[0, 1]` for `κ ∈ (0, 1)`, and non-calibrating for
  `1 < κ`) and `shaferPToECalibrator = powerPToECalibrator (1 / 2)`.
- **Vovk–Wang Beta-mixture / incomplete-gamma reciprocal calibrators**: `vovkWangRecipCalibrator κ`,
  exact `Beta(κ, 1)` integral representations on `(0, 1]`, strict monotonicity on `[0, 1]`,
  admissibility for every `0 < κ`, and elementary closed form at `κ = 1`.

## Main declarations

- `PaperLib.ProbabilityTheory.powerPToECalibrator`,
  `PaperLib.ProbabilityTheory.shaferPToECalibrator`,
  `PaperLib.ProbabilityTheory.strictAntiOn_powerPToECalibrator`,
  `PaperLib.ProbabilityTheory.antitoneOn_powerPToECalibrator`,
  `PaperLib.ProbabilityTheory.isAdmissiblePToECalibrator_powerPToECalibrator`,
  `PaperLib.ProbabilityTheory.isAdmissiblePToECalibrator_shaferPToECalibrator`,
  `PaperLib.ProbabilityTheory.not_isPToECalibrator_powerPToECalibrator_of_gt_one`.
- `PaperLib.ProbabilityTheory.vovkWangRecipCalibrator`,
  `PaperLib.ProbabilityTheory.inv_vovkWangRecipCalibrator_eq_ofReal_integral`,
  `PaperLib.ProbabilityTheory.inv_vovkWangRecipCalibrator_eq_ofReal_integral_mul`,
  `PaperLib.ProbabilityTheory.strictMonoOn_vovkWangRecipCalibrator`,
  `PaperLib.ProbabilityTheory.isAdmissibleReciprocalCalibrator_vovkWangRecipCalibrator`,
  `PaperLib.ProbabilityTheory.isAdmissiblePToECalibrator_inv_vovkWangRecipCalibrator`,
  `PaperLib.ProbabilityTheory.vovkWangRecipCalibrator_one_left_of_mem_Ioo`.
- `PaperLib.ProbabilityTheory.exists_nontrivial_isPToECalibrator_and_not`,
  `PaperLib.ProbabilityTheory.exists_nontrivial_isReciprocalCalibrator_and_not`.

## References

* Ryan Martin, *Regularized e-processes: anytime valid inference with knowledge-based efficiency
  gains*, arXiv:2410.01427 (2025) (source licensed under CC BY 4.0).
-/

public section

open Filter Function Set Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal MeasureTheory ProbabilityTheory Interval

namespace PaperLib.ProbabilityTheory

/-! ### Power calibrators and Shafer's square-root calibrator -/

section PowerCalibrator

/-- The *power p-to-e calibrator* `powerPToECalibrator κ u`, equal to
`ENNReal.ofReal (κ * u ^ (κ - 1))` on `(0, 1]`, `⊤` on `(-∞, 0]`, and `0` on `(1, ∞)`. -/
@[expose] noncomputable def powerPToECalibrator (κ u : ℝ) : ℝ≥0∞ :=
  if 0 < u ∧ u ≤ 1 then ENNReal.ofReal (κ * u ^ (κ - 1)) else if u ≤ 0 then ⊤ else 0

/-- Definitional expansion of `powerPToECalibrator`. -/
lemma powerPToECalibrator_def (κ u : ℝ) :
    powerPToECalibrator κ u =
      if 0 < u ∧ u ≤ 1 then ENNReal.ofReal (κ * u ^ (κ - 1)) else if u ≤ 0 then ⊤ else 0 := rfl

/-- For `u ≤ 0`, `powerPToECalibrator κ u = ⊤`. -/
@[grind =] lemma powerPToECalibrator_of_nonpos (κ : ℝ) {u : ℝ} (hu : u ≤ 0) :
    powerPToECalibrator κ u = ⊤ := by
  rw [powerPToECalibrator_def, ite_eq_right (fun h ↦ not_lt_of_ge hu h.1), ite_eq_left hu]

/-- At `u = 0`, `powerPToECalibrator κ 0 = ⊤`. -/
@[simp, grind =] lemma powerPToECalibrator_zero (κ : ℝ) : powerPToECalibrator κ 0 = ⊤ :=
  powerPToECalibrator_of_nonpos κ le_rfl

/-- On `Set.Ioc (0 : ℝ) 1`, `powerPToECalibrator κ u = ENNReal.ofReal (κ * u ^ (κ - 1))`. -/
@[grind =] lemma powerPToECalibrator_of_mem_Ioc (κ : ℝ) {u : ℝ} (hu : u ∈ Set.Ioc (0 : ℝ) 1) :
    powerPToECalibrator κ u = ENNReal.ofReal (κ * u ^ (κ - 1)) := by
  rw [powerPToECalibrator_def, ite_eq_left ⟨hu.1, hu.2⟩]

/-- At `u = 1`, `powerPToECalibrator κ 1 = ENNReal.ofReal κ`. -/
@[simp, grind =] lemma powerPToECalibrator_one (κ : ℝ) :
    powerPToECalibrator κ 1 = ENNReal.ofReal κ := by
  rw [powerPToECalibrator_of_mem_Ioc κ ⟨zero_lt_one, le_rfl⟩, Real.one_rpow, mul_one]

/-- For `1 < u`, `powerPToECalibrator κ u = 0`. -/
@[grind =] lemma powerPToECalibrator_of_gt_one (κ : ℝ) {u : ℝ} (hu : 1 < u) :
    powerPToECalibrator κ u = 0 := by
  rw [powerPToECalibrator_def, ite_eq_right (fun h ↦ not_lt_of_ge h.2 hu),
    ite_eq_right (not_le.mpr (zero_lt_one.trans hu))]

private lemma setLIntegral_ofReal_mul_rpow_Ioo {κ : ℝ} (hκ : 0 < κ) :
    ∫⁻ u in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (κ * u ^ (κ - 1)) = 1 := by
  have hint_iv : IntervalIntegrable (fun u : ℝ ↦ κ * u ^ (κ - 1)) volume 0 1 :=
    (intervalIntegral.intervalIntegrable_rpow' (by linarith : (-1 : ℝ) < κ - 1)).const_mul κ
  have hint_Ioo : IntegrableOn (fun u : ℝ ↦ κ * u ^ (κ - 1)) (Set.Ioo (0 : ℝ) 1) :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp hint_iv).mono_set
      Ioo_subset_Ioc_self
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)] fun u : ℝ ↦ κ * u ^ (κ - 1) :=
    ae_restrict_of_forall_mem measurableSet_Ioo fun u hu ↦
      mul_nonneg hκ.le (Real.rpow_nonneg hu.1.le _)
  rw [← ofReal_integral_eq_lintegral_ofReal hint_Ioo hnn, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_const_mul,
    integral_rpow (Or.inl (by linarith : (-1 : ℝ) < κ - 1)), sub_add_cancel, Real.one_rpow,
    Real.zero_rpow hκ.ne', sub_zero, mul_div_cancel₀ _ hκ.ne', ENNReal.ofReal_one]

/-- For every `0 < κ`, `powerPToECalibrator κ` integrates to `1` over `Set.Ioo (0 : ℝ) 1`. -/
theorem setLIntegral_powerPToECalibrator_Ioo {κ : ℝ} (hκ : 0 < κ) :
    ∫⁻ u in Set.Ioo (0 : ℝ) 1, powerPToECalibrator κ u = 1 := by
  rw [← setLIntegral_ofReal_mul_rpow_Ioo hκ]
  exact setLIntegral_congr_fun measurableSet_Ioo fun u hu ↦
    powerPToECalibrator_of_mem_Ioc κ ⟨hu.1, hu.2.le⟩

/-- For `κ ∈ Set.Ioo (0 : ℝ) 1`, `powerPToECalibrator κ` is strictly antitone on `[0, 1]`. -/
theorem strictAntiOn_powerPToECalibrator {κ : ℝ} (hκ : κ ∈ Set.Ioo (0 : ℝ) 1) :
    StrictAntiOn (powerPToECalibrator κ) (Set.Icc 0 1) := fun x hx y hy hxy ↦ by
  rcases eq_or_lt_of_le hx.1 with rfl | hx_pos
  · rw [powerPToECalibrator_zero, powerPToECalibrator_of_mem_Ioc κ ⟨hxy, hy.2⟩]
    exact ENNReal.ofReal_lt_top
  · rw [powerPToECalibrator_of_mem_Ioc κ ⟨hx_pos, hx.2⟩,
      powerPToECalibrator_of_mem_Ioc κ ⟨hx_pos.trans hxy, hy.2⟩]
    exact (ENNReal.ofReal_lt_ofReal_iff (mul_pos hκ.1 (Real.rpow_pos_of_pos hx_pos _))).mpr
      (mul_lt_mul_of_pos_left (Real.rpow_lt_rpow_of_neg hx_pos hxy (sub_neg.mpr hκ.2)) hκ.1)

/-- For `κ ∈ Set.Ioc (0 : ℝ) 1`, `powerPToECalibrator κ` is antitone on `Set.Icc (0 : ℝ) 1`. -/
theorem antitoneOn_powerPToECalibrator {κ : ℝ} (hκ : κ ∈ Set.Ioc (0 : ℝ) 1) :
    AntitoneOn (powerPToECalibrator κ) (Set.Icc 0 1) := by
  rcases eq_or_lt_of_le hκ.2 with rfl | hκ1
  · intro x hx y hy hxy
    rcases eq_or_lt_of_le hx.1 with rfl | hx_pos
    · rw [powerPToECalibrator_zero]; exact le_top
    · simp [powerPToECalibrator_of_mem_Ioc 1 ⟨hx_pos, hx.2⟩,
        powerPToECalibrator_of_mem_Ioc 1 ⟨hx_pos.trans_le hxy, hy.2⟩]
  · exact (strictAntiOn_powerPToECalibrator ⟨hκ.1, hκ1⟩).antitoneOn

private lemma continuousWithinAt_powerPToECalibrator {κ u : ℝ} (hu : u ∈ Set.Ioc (0 : ℝ) 1) :
    ContinuousWithinAt (powerPToECalibrator κ) (Set.Iic u) u := by
  have hcont : ContinuousAt (fun x : ℝ ↦ ENNReal.ofReal (κ * x ^ (κ - 1))) u :=
    ENNReal.continuous_ofReal.continuousAt.comp
      (continuousAt_const.mul (Real.continuousAt_rpow_const u (κ - 1) (Or.inl hu.1.ne')))
  refine hcont.continuousWithinAt.congr_of_eventuallyEq ?_ (powerPToECalibrator_of_mem_Ioc κ hu)
  filter_upwards [Ioc_mem_nhdsLE hu.1] with x hx
  exact powerPToECalibrator_of_mem_Ioc κ ⟨hx.1, hx.2.trans hu.2⟩

/-- **Admissibility of power calibrators**: for `κ ∈ Set.Ioc (0 : ℝ) 1`, `powerPToECalibrator κ`
is an admissible p-to-e calibrator. -/
theorem isAdmissiblePToECalibrator_powerPToECalibrator {κ : ℝ} (hκ : κ ∈ Set.Ioc (0 : ℝ) 1) :
    IsAdmissiblePToECalibrator (powerPToECalibrator κ) :=
  ⟨antitoneOn_powerPToECalibrator hκ, powerPToECalibrator_zero κ,
    fun _ hu ↦ continuousWithinAt_powerPToECalibrator hu,
    setLIntegral_powerPToECalibrator_Ioo hκ.1⟩

/-- For `κ ∈ Set.Ioc (0 : ℝ) 1`, `powerPToECalibrator κ` is a p-to-e calibrator. -/
lemma isPToECalibrator_powerPToECalibrator {κ : ℝ} (hκ : κ ∈ Set.Ioc (0 : ℝ) 1) :
    IsPToECalibrator (powerPToECalibrator κ) :=
  (isAdmissiblePToECalibrator_powerPToECalibrator hκ).isPToECalibrator

/-- For `1 < κ`, `powerPToECalibrator κ` is not a p-to-e calibrator. -/
theorem not_isPToECalibrator_powerPToECalibrator_of_gt_one {κ : ℝ} (hκ : 1 < κ) :
    ¬ IsPToECalibrator (powerPToECalibrator κ) := fun h ↦ by
  have hle := h.antitoneOn (⟨by norm_num, by norm_num⟩ : (2⁻¹ : ℝ) ∈ Set.Icc 0 1)
    ⟨zero_le_one, le_rfl⟩ (by norm_num : (2⁻¹ : ℝ) ≤ 1)
  rw [powerPToECalibrator_one,
    powerPToECalibrator_of_mem_Ioc κ ⟨by norm_num, by norm_num⟩] at hle
  have hκ_pos : 0 < κ := zero_lt_one.trans hκ
  have hlt : κ * (2⁻¹ : ℝ) ^ (κ - 1) < κ := by
    simpa only [mul_one] using mul_lt_mul_of_pos_left
      (Real.rpow_lt_one (by norm_num) (by norm_num) (sub_pos.mpr hκ)) hκ_pos
  exact not_lt_of_ge hle ((ENNReal.ofReal_lt_ofReal_iff hκ_pos).mpr hlt)

/-- *Shafer's square-root p-to-e calibrator* `shaferPToECalibrator u := powerPToECalibrator 2⁻¹ u`,
equal to `ENNReal.ofReal (1 / (2 * Real.sqrt u))` for `u ∈ Set.Ioc (0 : ℝ) 1`. -/
@[expose] noncomputable def shaferPToECalibrator (u : ℝ) : ℝ≥0∞ := powerPToECalibrator (1 / 2) u

/-- Definitional expansion of `shaferPToECalibrator`. -/
lemma shaferPToECalibrator_def (u : ℝ) :
    shaferPToECalibrator u = powerPToECalibrator (1 / 2) u := rfl

/-- At `u = 0`, `shaferPToECalibrator 0 = ⊤`. -/
@[simp, grind =] lemma shaferPToECalibrator_zero : shaferPToECalibrator 0 = ⊤ :=
  powerPToECalibrator_zero (1 / 2)

/-- At `u = 1`, `shaferPToECalibrator 1 = ENNReal.ofReal (1 / 2)`. -/
@[simp, grind =] lemma shaferPToECalibrator_one : shaferPToECalibrator 1 = ENNReal.ofReal (1 / 2) :=
  powerPToECalibrator_one (1 / 2)

/-- Square-root formula `shaferPToECalibrator u = ENNReal.ofReal (1 / (2 * Real.sqrt u))` on
`Set.Ioc (0 : ℝ) 1`. -/
theorem shaferPToECalibrator_of_mem_Ioc {u : ℝ} (hu : u ∈ Set.Ioc (0 : ℝ) 1) :
    shaferPToECalibrator u = ENNReal.ofReal (1 / (2 * Real.sqrt u)) := by
  rw [shaferPToECalibrator_def, powerPToECalibrator_of_mem_Ioc _ hu]; congr 1
  rw [show (1 : ℝ) / 2 - 1 = -((1 : ℝ) / 2) by ring, Real.rpow_neg hu.1.le, ← Real.sqrt_eq_rpow]
  ring

/-- **Shafer's square-root calibrator is admissible**. -/
theorem isAdmissiblePToECalibrator_shaferPToECalibrator :
    IsAdmissiblePToECalibrator shaferPToECalibrator :=
  isAdmissiblePToECalibrator_powerPToECalibrator ⟨by norm_num, by norm_num⟩

/-- Shafer's square-root calibrator `shaferPToECalibrator` is a p-to-e calibrator. -/
lemma isPToECalibrator_shaferPToECalibrator : IsPToECalibrator shaferPToECalibrator :=
  isAdmissiblePToECalibrator_shaferPToECalibrator.isPToECalibrator
end PowerCalibrator

/-! ### Vovk–Wang Beta-mixture / incomplete-gamma calibrators -/

section VovkWangCalibrator

/-- The *Vovk–Wang incomplete-gamma reciprocal contour calibrator* `vovkWangRecipCalibrator κ u`,
equal to `0` for `u ≤ 0`, the lower incomplete-gamma ratio
`ENNReal.ofReal (u * (-Real.log u) ^ (1 + κ) / (κ * lowerIncompleteGamma (1 + κ) (-Real.log u)))`
for `0 < u < 1`, and its continuous left-hand limit `ENNReal.ofReal ((1 + κ) / κ)` for `1 ≤ u`. -/
@[expose] noncomputable def vovkWangRecipCalibrator (κ u : ℝ) : ℝ≥0∞ :=
  if u ≤ 0 then 0
  else if u < 1 then
    ENNReal.ofReal
      (u * (-Real.log u) ^ (1 + κ) / (κ * TauCeti.lowerIncompleteGamma (1 + κ) (-Real.log u)))
  else ENNReal.ofReal ((1 + κ) / κ)

/-- Definitional expansion of `vovkWangRecipCalibrator`. -/
lemma vovkWangRecipCalibrator_def (κ u : ℝ) :
    vovkWangRecipCalibrator κ u =
      if u ≤ 0 then 0
      else if u < 1 then
        ENNReal.ofReal
          (u * (-Real.log u) ^ (1 + κ) / (κ * TauCeti.lowerIncompleteGamma (1 + κ) (-Real.log u)))
      else ENNReal.ofReal ((1 + κ) / κ) := rfl

/-- For `u ≤ 0`, `vovkWangRecipCalibrator κ u = 0`. -/
@[grind =] lemma vovkWangRecipCalibrator_of_nonpos (κ : ℝ) {u : ℝ} (hu : u ≤ 0) :
    vovkWangRecipCalibrator κ u = 0 := by rw [vovkWangRecipCalibrator_def, ite_eq_left hu]

/-- At `u = 0`, `vovkWangRecipCalibrator κ 0 = 0`. -/
@[simp, grind =] lemma vovkWangRecipCalibrator_zero (κ : ℝ) : vovkWangRecipCalibrator κ 0 = 0 :=
  vovkWangRecipCalibrator_of_nonpos κ le_rfl

/-- Lower incomplete-gamma ratio formula for `vovkWangRecipCalibrator κ u` on `(0, 1)`. -/
@[grind =] lemma vovkWangRecipCalibrator_of_mem_Ioo (κ : ℝ) {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    vovkWangRecipCalibrator κ u = ENNReal.ofReal
      (u * (-Real.log u) ^ (1 + κ) / (κ * TauCeti.lowerIncompleteGamma (1 + κ) (-Real.log u))) := by
  rw [vovkWangRecipCalibrator_def, ite_eq_right (not_le.mpr hu.1), ite_eq_left hu.2]

/-- For `1 ≤ u`, `vovkWangRecipCalibrator κ u = ENNReal.ofReal ((1 + κ) / κ)`. -/
@[grind =] lemma vovkWangRecipCalibrator_of_one_le (κ : ℝ) {u : ℝ} (hu : 1 ≤ u) :
    vovkWangRecipCalibrator κ u = ENNReal.ofReal ((1 + κ) / κ) := by
  rw [vovkWangRecipCalibrator_def, ite_eq_right (not_le.mpr (zero_lt_one.trans_le hu)),
    ite_eq_right (not_lt.mpr hu)]

/-- At `u = 1`, `vovkWangRecipCalibrator κ 1 = ENNReal.ofReal ((1 + κ) / κ)`. -/
@[simp, grind =] lemma vovkWangRecipCalibrator_one (κ : ℝ) :
    vovkWangRecipCalibrator κ 1 = ENNReal.ofReal ((1 + κ) / κ) :=
  vovkWangRecipCalibrator_of_one_le κ le_rfl

private lemma integrableOn_rpow_mul_rpow_sub_one {κ u : ℝ} (hκ : 0 < κ) (hu : 0 < u) :
    IntegrableOn (fun v : ℝ ↦ v ^ κ * u ^ (v - 1)) (Set.Ioo (0 : ℝ) 1) := by
  have hv1 : ContinuousOn (fun v : ℝ ↦ v ^ κ) (Set.Icc 0 1) :=
    continuousOn_id.rpow_const fun _ _ ↦ Or.inr hκ.le
  have hv2 : Continuous (fun v : ℝ ↦ u ^ (v - 1)) := by
    rw [funext fun v ↦ Real.rpow_def_of_pos hu (v - 1)]
    exact Real.continuous_exp.comp (continuous_const.mul (continuous_id.sub continuous_const))
  exact (hv1.mul hv2.continuousOn).integrableOn_Icc.mono_set Ioo_subset_Icc_self

private lemma lowerIncompleteGamma_neg_log_eq (κ : ℝ) {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    TauCeti.lowerIncompleteGamma (1 + κ) (-Real.log u) =
      u * (-Real.log u) ^ (1 + κ) * ∫ v in Set.Ioo (0 : ℝ) 1, v ^ κ * u ^ (v - 1) := by
  let z : ℝ := -Real.log u
  have hz : 0 < z := neg_pos.mpr (Real.log_neg hu.1 hu.2)
  rw [TauCeti.lowerIncompleteGamma_eq_integral hz.le]
  simp_rw [show (1 + κ) - 1 = κ by ring]
  have hcomp := intervalIntegral.smul_integral_comp_mul_left
    (f := fun t : ℝ ↦ t ^ κ * Real.exp (-t)) (a := (0 : ℝ)) (b := 1) z
  simp only [mul_zero, mul_one, smul_eq_mul] at hcomp
  rw [← hcomp]
  have hcongr : (∫ v in (0 : ℝ)..1, (z * v) ^ κ * Real.exp (-(z * v))) =
      ∫ v in (0 : ℝ)..1, z ^ κ * u * (v ^ κ * u ^ (v - 1)) := by
    refine intervalIntegral.integral_congr fun v hv ↦ ?_
    have hv0 : 0 ≤ v := (Set.uIcc_of_le (zero_le_one' ℝ) ▸ hv).1
    have hexp : Real.exp (-(z * v)) = u * u ^ (v - 1) := by
      have h1 : -(z * v) = Real.log u * v := by simp only [z]; ring
      have h2 : u ^ v = u ^ ((1 : ℝ) + (v - 1)) := by congr 1; ring
      rw [h1, ← Real.rpow_def_of_pos hu.1 v, h2, Real.rpow_add hu.1 1 (v - 1), Real.rpow_one]
    rw [Real.mul_rpow hz.le hv0, hexp]; ring
  rw [hcongr, intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo, ← mul_assoc]
  congr 1; rw [Real.rpow_add hz 1 κ, Real.rpow_one]; ring

private lemma setIntegral_Ioo_pos_of_forall_pos {f : ℝ → ℝ}
    (hf_int : IntegrableOn f (Set.Ioo (0 : ℝ) 1)) (hf_pos : ∀ v ∈ Set.Ioo (0 : ℝ) 1, 0 < f v) :
    0 < ∫ v in Set.Ioo (0 : ℝ) 1, f v := by
  refine (setIntegral_pos_iff_support_of_nonneg_ae ?_ hf_int).mpr ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv using (hf_pos v hv).le
  · have hsup : Function.support f ∩ Set.Ioo 0 1 = Set.Ioo 0 1 :=
      Set.ext fun v ↦ ⟨fun h ↦ h.2, fun h ↦ ⟨(hf_pos v h).ne', h⟩⟩
    rw [hsup, Real.volume_Ioo]; norm_num

private lemma vovkWang_beta_integral_pos {κ u : ℝ} (hκ : 0 < κ) (hu : 0 < u) :
    0 < ∫ v in Set.Ioo (0 : ℝ) 1, v ^ κ * u ^ (v - 1) :=
  setIntegral_Ioo_pos_of_forall_pos (integrableOn_rpow_mul_rpow_sub_one hκ hu) fun _ hv ↦
    mul_pos (Real.rpow_pos_of_pos hv.1 _) (Real.rpow_pos_of_pos hu _)

/-- **Vovk–Wang Beta-mixture identity**: for `0 < κ` and `u ∈ Set.Ioc (0 : ℝ) 1`,
`(vovkWangRecipCalibrator κ u)⁻¹` equals
`ENNReal.ofReal (κ * ∫ v in Set.Ioo (0 : ℝ) 1, v ^ κ * u ^ (v - 1))`. -/
theorem inv_vovkWangRecipCalibrator_eq_ofReal_integral {κ u : ℝ} (hκ : 0 < κ)
    (hu : u ∈ Set.Ioc (0 : ℝ) 1) :
    (vovkWangRecipCalibrator κ u)⁻¹ =
      ENNReal.ofReal (κ * ∫ v in Set.Ioo (0 : ℝ) 1, v ^ κ * u ^ (v - 1)) := by
  rcases eq_or_lt_of_le hu.2 with rfl | hu1
  · rw [vovkWangRecipCalibrator_one]
    have hint : ∫ v in Set.Ioo (0 : ℝ) 1, v ^ κ * (1 : ℝ) ^ (v - 1) = 1 / (1 + κ) := by
      simp only [Real.one_rpow, mul_one, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le zero_le_one]
      rw [integral_rpow (Or.inl (by linarith : (-1 : ℝ) < κ)), Real.one_rpow,
        Real.zero_rpow (by linarith : κ + 1 ≠ 0), sub_zero, add_comm]
    have hinv : (1 + κ) / κ = (κ * (1 / (1 + κ)))⁻¹ := by
      field_simp [hκ.ne', (by linarith : 1 + κ ≠ 0)]
    rw [hint, hinv, ENNReal.ofReal_inv_of_pos (by positivity), inv_inv]
  · have hu_Ioo : u ∈ Set.Ioo (0 : ℝ) 1 := ⟨hu.1, hu1⟩
    let I : ℝ := ∫ v in Set.Ioo (0 : ℝ) 1, v ^ κ * u ^ (v - 1)
    have hI_pos : 0 < κ * I := mul_pos hκ (vovkWang_beta_integral_pos hκ hu.1)
    have hnum_pos : 0 < u * (-Real.log u) ^ (1 + κ) :=
      mul_pos hu.1 (Real.rpow_pos_of_pos (neg_pos.mpr (Real.log_neg hu.1 hu1)) _)
    rw [vovkWangRecipCalibrator_of_mem_Ioo κ hu_Ioo, lowerIncompleteGamma_neg_log_eq κ hu_Ioo,
      show u * (-Real.log u) ^ (1 + κ) / (κ * (u * (-Real.log u) ^ (1 + κ) * I)) = (κ * I)⁻¹ by
        rw [mul_left_comm κ _ I, div_mul_eq_div_div, div_self hnum_pos.ne', one_div],
      ENNReal.ofReal_inv_of_pos hI_pos, inv_inv]

/-- **Factored Vovk–Wang Beta-mixture identity**: for `0 < κ` and `u ∈ Set.Ioc (0 : ℝ) 1`,
`(vovkWangRecipCalibrator κ u)⁻¹` equals the `Beta(κ, 1)` power-calibrator mixture
`ENNReal.ofReal (∫ v in Set.Ioo (0 : ℝ) 1, (κ * v ^ (κ - 1)) * (v * u ^ (v - 1)))`. -/
theorem inv_vovkWangRecipCalibrator_eq_ofReal_integral_mul {κ u : ℝ} (hκ : 0 < κ)
    (hu : u ∈ Set.Ioc (0 : ℝ) 1) :
    (vovkWangRecipCalibrator κ u)⁻¹ =
      ENNReal.ofReal (∫ v in Set.Ioo (0 : ℝ) 1, (κ * v ^ (κ - 1)) * (v * u ^ (v - 1))) := by
  rw [inv_vovkWangRecipCalibrator_eq_ofReal_integral hκ hu,
    ← integral_const_mul κ (fun v : ℝ ↦ v ^ κ * u ^ (v - 1))]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioo fun v hv ↦ ?_
  have hv_pow : v ^ κ = v ^ (κ - 1) * v := by
    rw [← Real.rpow_add_one hv.1.ne', sub_add_cancel]
  rw [hv_pow]; ring

/-- **Strict monotonicity of the Vovk–Wang contour calibrator**: for every `0 < κ`,
`vovkWangRecipCalibrator κ` is strictly increasing on `Set.Icc (0 : ℝ) 1`. -/
theorem strictMonoOn_vovkWangRecipCalibrator {κ : ℝ} (hκ : 0 < κ) :
    StrictMonoOn (vovkWangRecipCalibrator κ) (Set.Icc 0 1) := fun x hx y hy hxy ↦ by
  rcases eq_or_lt_of_le hx.1 with rfl | hx_pos
  · rw [vovkWangRecipCalibrator_zero, ← inv_inv (vovkWangRecipCalibrator κ y),
      inv_vovkWangRecipCalibrator_eq_ofReal_integral hκ ⟨hxy, hy.2⟩]
    exact ENNReal.inv_pos.mpr ENNReal.ofReal_ne_top
  · have hy_pos : 0 < y := hx_pos.trans hxy
    rw [← inv_inv (vovkWangRecipCalibrator κ x), ← inv_inv (vovkWangRecipCalibrator κ y),
      inv_vovkWangRecipCalibrator_eq_ofReal_integral hκ ⟨hx_pos, hx.2⟩,
      inv_vovkWangRecipCalibrator_eq_ofReal_integral hκ ⟨hy_pos, hy.2⟩]
    refine ENNReal.inv_lt_inv.mpr ?_
    have hdiff_pos : 0 < ∫ v in Set.Ioo (0 : ℝ) 1,
        (v ^ κ * x ^ (v - 1) - v ^ κ * y ^ (v - 1)) :=
      setIntegral_Ioo_pos_of_forall_pos
        ((integrableOn_rpow_mul_rpow_sub_one hκ hx_pos).sub
          (integrableOn_rpow_mul_rpow_sub_one hκ hy_pos)) fun v hv ↦ by
        rw [← mul_sub]
        exact mul_pos (Real.rpow_pos_of_pos hv.1 _)
          (sub_pos.mpr (Real.rpow_lt_rpow_of_neg hx_pos hxy (sub_neg.mpr hv.2)))
    rw [integral_sub (integrableOn_rpow_mul_rpow_sub_one hκ hx_pos)
      (integrableOn_rpow_mul_rpow_sub_one hκ hy_pos), sub_pos] at hdiff_pos
    exact (ENNReal.ofReal_lt_ofReal_iff
      (mul_pos hκ (vovkWang_beta_integral_pos hκ hx_pos))).mpr (mul_lt_mul_of_pos_left hdiff_pos hκ)

/-- For `0 < κ`, `(vovkWangRecipCalibrator κ u)⁻¹` integrates to `1` over `Set.Ioo (0 : ℝ) 1`. -/
theorem setLIntegral_inv_vovkWangRecipCalibrator_Ioo {κ : ℝ} (hκ : 0 < κ) :
    ∫⁻ u in Set.Ioo (0 : ℝ) 1, (vovkWangRecipCalibrator κ u)⁻¹ = 1 := by
  have hcongr : ∫⁻ u in Set.Ioo (0 : ℝ) 1, (vovkWangRecipCalibrator κ u)⁻¹ =
      ∫⁻ u in Set.Ioo (0 : ℝ) 1,
        ∫⁻ v in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (κ * (v ^ κ * u ^ (v - 1))) :=
    setLIntegral_congr_fun measurableSet_Ioo fun u hu ↦ by
      rw [inv_vovkWangRecipCalibrator_eq_ofReal_integral hκ ⟨hu.1, hu.2.le⟩,
        ← integral_const_mul κ (fun v : ℝ ↦ v ^ κ * u ^ (v - 1)),
        ofReal_integral_eq_lintegral_ofReal
          ((integrableOn_rpow_mul_rpow_sub_one hκ hu.1).const_mul κ)
          (ae_restrict_of_forall_mem measurableSet_Ioo fun v hv ↦ mul_nonneg hκ.le
            (mul_nonneg (Real.rpow_nonneg hv.1.le _) (Real.rpow_nonneg hu.1.le _)))]
  have hmeas : Measurable fun p : ℝ × ℝ ↦ ENNReal.ofReal (κ * (p.2 ^ κ * p.1 ^ (p.2 - 1))) := by
    fun_prop
  rw [hcongr, lintegral_lintegral_swap hmeas.aemeasurable]
  have hinner : ∫⁻ v in Set.Ioo (0 : ℝ) 1,
      (∫⁻ u in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (κ * (v ^ κ * u ^ (v - 1)))) =
      ∫⁻ v in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (κ * v ^ (κ - 1)) :=
    setLIntegral_congr_fun measurableSet_Ioo fun v hv ↦ by
      have hv_pow : v ^ κ = v ^ (κ - 1) * v := by
        rw [← Real.rpow_add_one hv.1.ne', sub_add_cancel]
      have hfac : ∫⁻ u in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (κ * (v ^ κ * u ^ (v - 1))) =
          ∫⁻ u in Set.Ioo (0 : ℝ) 1,
            ENNReal.ofReal (κ * v ^ (κ - 1)) * ENNReal.ofReal (v * u ^ (v - 1)) :=
        setLIntegral_congr_fun measurableSet_Ioo fun u _ ↦ by
          rw [← ENNReal.ofReal_mul (mul_nonneg hκ.le (Real.rpow_nonneg hv.1.le _))]
          congr 1; rw [hv_pow]; ring
      rw [hfac, lintegral_const_mul _ (by fun_prop), setLIntegral_ofReal_mul_rpow_Ioo hv.1, mul_one]
  rw [hinner, setLIntegral_ofReal_mul_rpow_Ioo hκ]

private lemma continuousWithinAt_vovkWangRecipCalibrator {κ u : ℝ} (hκ : 0 < κ)
    (hu : u ∈ Set.Ioc (0 : ℝ) 1) :
    ContinuousWithinAt (vovkWangRecipCalibrator κ) (Set.Iic u) u := by
  have hu2_pos : 0 < u / 2 := half_pos hu.1
  have hI_cont : ContinuousAt
      (fun v : ℝ ↦ ∫ t in Set.Ioo (0 : ℝ) 1, t ^ κ * v ^ (t - 1)) u := by
    refine MeasureTheory.continuousAt_of_dominated
      (bound := fun t : ℝ ↦ t ^ κ * (u / 2) ^ (t - 1)) ?_ ?_
      (integrableOn_rpow_mul_rpow_sub_one hκ hu2_pos) ?_
    · filter_upwards [Ioi_mem_nhds (half_lt_self hu.1)] with v hv
      exact (integrableOn_rpow_mul_rpow_sub_one hκ (hu2_pos.trans hv)).aestronglyMeasurable
    · filter_upwards [Ioi_mem_nhds (half_lt_self hu.1)] with v hv
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      have hnonneg : 0 ≤ t ^ κ * v ^ (t - 1) :=
        mul_nonneg (Real.rpow_nonneg ht.1.le _) (Real.rpow_nonneg (hu2_pos.trans hv).le _)
      rw [Real.norm_of_nonneg hnonneg]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos hu2_pos hv.le (sub_nonpos.mpr ht.2.le))
        (Real.rpow_nonneg ht.1.le _)
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t _
      exact continuousAt_const.mul (Real.continuousAt_rpow_const u (t - 1) (Or.inl hu.1.ne'))
  have hcont : ContinuousAt (fun v : ℝ ↦
      (ENNReal.ofReal (κ * ∫ t in Set.Ioo (0 : ℝ) 1, t ^ κ * v ^ (t - 1)))⁻¹) u :=
    continuous_inv.continuousAt.comp
      (ENNReal.continuous_ofReal.continuousAt.comp (continuousAt_const.mul hI_cont))
  have heq : ∀ {v : ℝ}, v ∈ Set.Ioc (0 : ℝ) 1 → vovkWangRecipCalibrator κ v =
      (ENNReal.ofReal (κ * ∫ t in Set.Ioo (0 : ℝ) 1, t ^ κ * v ^ (t - 1)))⁻¹ := fun hv ↦ by
    rw [← inv_inv (vovkWangRecipCalibrator κ _),
      inv_vovkWangRecipCalibrator_eq_ofReal_integral hκ hv]
  refine hcont.continuousWithinAt.congr_of_eventuallyEq ?_ (heq hu)
  filter_upwards [Ioc_mem_nhdsLE hu.1] with v hv
  exact heq ⟨hv.1, hv.2.trans hu.2⟩

/-- **Admissibility of the Vovk–Wang reciprocal contour calibrator**: for every `0 < κ`,
`vovkWangRecipCalibrator κ` is an admissible reciprocal contour calibrator. -/
theorem isAdmissibleReciprocalCalibrator_vovkWangRecipCalibrator {κ : ℝ} (hκ : 0 < κ) :
    IsAdmissibleReciprocalCalibrator (vovkWangRecipCalibrator κ) :=
  ⟨(strictMonoOn_vovkWangRecipCalibrator hκ).monotoneOn, vovkWangRecipCalibrator_zero κ,
    fun _ hu ↦ continuousWithinAt_vovkWangRecipCalibrator hκ hu,
    setLIntegral_inv_vovkWangRecipCalibrator_Ioo hκ⟩

/-- For every `0 < κ`, `vovkWangRecipCalibrator κ` is a reciprocal contour calibrator. -/
lemma isReciprocalCalibrator_vovkWangRecipCalibrator {κ : ℝ} (hκ : 0 < κ) :
    IsReciprocalCalibrator (vovkWangRecipCalibrator κ) :=
  (isAdmissibleReciprocalCalibrator_vovkWangRecipCalibrator hκ).isReciprocalCalibrator

/-- **Admissibility of the Vovk–Wang direct p-to-e calibrator**: for every `0 < κ`,
`fun u ↦ (vovkWangRecipCalibrator κ u)⁻¹` is an admissible p-to-e calibrator. -/
theorem isAdmissiblePToECalibrator_inv_vovkWangRecipCalibrator {κ : ℝ} (hκ : 0 < κ) :
    IsAdmissiblePToECalibrator (fun u ↦ (vovkWangRecipCalibrator κ u)⁻¹) :=
  (isAdmissibleReciprocalCalibrator_vovkWangRecipCalibrator hκ).isAdmissiblePToECalibrator_inv

/-- For every `0 < κ`, `fun u ↦ (vovkWangRecipCalibrator κ u)⁻¹` is a p-to-e calibrator. -/
lemma isPToECalibrator_inv_vovkWangRecipCalibrator {κ : ℝ} (hκ : 0 < κ) :
    IsPToECalibrator (fun u ↦ (vovkWangRecipCalibrator κ u)⁻¹) :=
  (isAdmissiblePToECalibrator_inv_vovkWangRecipCalibrator hκ).isPToECalibrator

/-- Closed-form evaluation at `κ = 1`: for `u ∈ Set.Ioo (0 : ℝ) 1`,
`vovkWangRecipCalibrator 1 u = ENNReal.ofReal (u * (Real.log u) ^ 2 / (1 - u + u * Real.log u))`. -/
theorem vovkWangRecipCalibrator_one_left_of_mem_Ioo {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    vovkWangRecipCalibrator 1 u =
      ENNReal.ofReal (u * (Real.log u) ^ 2 / (1 - u + u * Real.log u)) := by
  have hz : 0 ≤ -Real.log u := (neg_pos.mpr (Real.log_neg hu.1 hu.2)).le
  rw [vovkWangRecipCalibrator_of_mem_Ioo 1 hu, one_mul,
    TauCeti.lowerIncompleteGamma_add_one zero_lt_one hz, TauCeti.lowerIncompleteGamma_one hz,
    neg_neg, Real.exp_log hu.1]
  congr 1
  have hpow2 : (-Real.log u) ^ ((1 : ℝ) + 1) = (Real.log u) ^ 2 := by
    rw [show (1 : ℝ) + 1 = (2 : ℕ) by norm_num, Real.rpow_natCast, neg_sq]
  rw [hpow2, Real.rpow_one]; ring
end VovkWangCalibrator


/-! ### Nontrivial positive and negative witnesses -/

section Witnesses

private lemma nontrivial_Icc_zero_one : Nontrivial (Set.Icc (0 : ℝ) 1) :=
  ⟨⟨0, le_rfl, zero_le_one⟩, ⟨1, zero_le_one, le_rfl⟩, fun h ↦ zero_ne_one (congrArg Subtype.val h)⟩

/-- Nontrivial positive and negative witnesses for `IsPToECalibrator` on `Set.Icc (0 : ℝ) 1`. -/
theorem exists_nontrivial_isPToECalibrator_and_not :
    Nontrivial (Set.Icc (0 : ℝ) 1) ∧ ∃ g₁ g₂ b₁ b₂ : ℝ → ℝ≥0∞,
      g₁ (2⁻¹) ≠ g₁ 1 ∧ IsAdmissiblePToECalibrator g₁ ∧ IsAdmissiblePToECalibrator g₂ ∧
      AntitoneOn b₁ (Set.Icc 0 1) ∧ ¬ IsPToECalibrator b₁ ∧
      ∫⁻ u in Set.Ioo (0 : ℝ) 1, b₂ u = 1 ∧ ¬ IsPToECalibrator b₂ :=
  ⟨nontrivial_Icc_zero_one, shaferPToECalibrator, fun u ↦ (vovkWangRecipCalibrator 2 u)⁻¹,
    fun u ↦ (ENNReal.ofReal u)⁻¹, powerPToECalibrator 2,
    (strictAntiOn_powerPToECalibrator (κ := 1 / 2) ⟨by norm_num, by norm_num⟩
      (⟨by norm_num, by norm_num⟩ : (2⁻¹ : ℝ) ∈ Set.Icc 0 1) ⟨zero_le_one, le_rfl⟩
      (by norm_num : (2⁻¹ : ℝ) < 1)).ne',
    isAdmissiblePToECalibrator_shaferPToECalibrator,
    isAdmissiblePToECalibrator_inv_vovkWangRecipCalibrator (by norm_num),
    fun _ _ _ _ hxy ↦ ENNReal.inv_le_inv.mpr (ENNReal.ofReal_le_ofReal hxy),
    not_isPToECalibrator_inv_ofReal, setLIntegral_powerPToECalibrator_Ioo (by norm_num),
    not_isPToECalibrator_powerPToECalibrator_of_gt_one (by norm_num)⟩

/-- Nontrivial positive and negative witnesses for `IsReciprocalCalibrator` on
`Set.Icc (0 : ℝ) 1`. -/
theorem exists_nontrivial_isReciprocalCalibrator_and_not :
    Nontrivial (Set.Icc (0 : ℝ) 1) ∧ ∃ γ₁ γ₂ : ℝ → ℝ≥0∞,
      γ₁ 0 ≠ γ₁ 1 ∧ IsAdmissibleReciprocalCalibrator γ₁ ∧
      MonotoneOn γ₂ (Set.Icc 0 1) ∧ ¬ IsReciprocalCalibrator γ₂ :=
  ⟨nontrivial_Icc_zero_one, vovkWangRecipCalibrator 1, ENNReal.ofReal, by
      rw [vovkWangRecipCalibrator_zero, vovkWangRecipCalibrator_one]
      exact (ENNReal.ofReal_pos.mpr (by norm_num)).ne,
    isAdmissibleReciprocalCalibrator_vovkWangRecipCalibrator zero_lt_one,
    fun _ _ _ _ hxy ↦ ENNReal.ofReal_le_ofReal hxy, not_isReciprocalCalibrator_ofReal⟩
end Witnesses
end PaperLib.ProbabilityTheory
