module

public import PaperLib.NumberTheory.ClassFieldHecke.HeckeZeroExplicit

/-!
# Fixed-Support Box-Spline Smooth Kernel for Linnik's Theorem

We construct the fixed-support `ℓ`-fold box-spline weight `linnikWeight ℓ` supported on `[1/2, 1]`
and prove its bilateral Laplace transform identity, contour-weight admissibility, positive
main-term lower bound, Siegel-zero difference lower bound, and complex strip/vertical decay bounds
used in Linnik's theorem over `ℚ`.

## Main declarations

- `TauCeti.LFunctions.boxConvStep`, `TauCeti.LFunctions.unitBoxSpline`,
  `TauCeti.LFunctions.linnikWeight`.
- `TauCeti.LFunctions.unitBoxSpline_nonneg`, `TauCeti.LFunctions.unitBoxSpline_eq_zero_of_notMem`,
  `TauCeti.LFunctions.unitBoxSpline_le_inv`, `TauCeti.LFunctions.continuous_unitBoxSpline`.
- `TauCeti.LFunctions.linnikWeight_zero`, `TauCeti.LFunctions.linnikWeight_nonneg`,
  `TauCeti.LFunctions.linnikWeight_eq_zero_of_notMem`, `TauCeti.LFunctions.linnikWeight_le`,
  `TauCeti.LFunctions.integrable_linnikWeight`, `TauCeti.LFunctions.integral_linnikWeight`,
  `TauCeti.LFunctions.continuous_linnikWeight`.
- `TauCeti.LFunctions.bilatLaplace_linnikWeight_zero`,
  `TauCeti.LFunctions.bilatLaplace_linnikWeight_eq`,
  `TauCeti.LFunctions.isAdmissibleContourWeight_linnikWeight`.
- `TauCeti.LFunctions.bilatLaplace_linnikWeight_neg_real_im`,
  `TauCeti.LFunctions.bilatLaplace_linnikWeight_neg_log_re_ge`,
  `TauCeti.LFunctions.bilatLaplace_linnikWeight_neg_log_re_pos`,
  `TauCeti.LFunctions.bilatLaplace_linnikWeight_sub_siegel_ge`.
- `TauCeti.LFunctions.norm_bilatLaplace_linnikWeight_neg_mul_log_le_rpow`,
  `TauCeti.LFunctions.norm_bilatLaplace_linnikWeight_neg_mul_log_le_ratio`,
  `TauCeti.LFunctions.norm_bilatLaplace_linnikWeight_neg_half_le`.
-/

public noncomputable section

open Complex Filter MeasureTheory Real Set Topology

namespace TauCeti.LFunctions

/-! ### 1. Box-Spline Construction and Basic Properties -/

/-- One step of normalized box convolution with step width `δ`:
`u ↦ δ⁻¹ * ∫ t in (u - δ)..u, g t`. -/
def boxConvStep (δ : ℝ) (g : ℝ → ℝ) (u : ℝ) : ℝ := δ⁻¹ * ∫ t in (u - δ)..u, g t

/-- Definitional expansion of `boxConvStep δ g u`. -/
theorem boxConvStep_def (δ : ℝ) (g : ℝ → ℝ) (u : ℝ) :
    boxConvStep δ g u = δ⁻¹ * ∫ t in (u - δ)..u, g t := by rfl

/-- The `k`-fold normalized box spline of step width `δ`, supported on `[0, k * δ]` for `k ≥ 1`. -/
def unitBoxSpline (δ : ℝ) : ℕ → ℝ → ℝ
  | 0, _ => 0
  | 1, u => Set.indicator (Set.Icc 0 δ) (fun _ ↦ δ⁻¹) u
  | k + 2, u => boxConvStep δ (unitBoxSpline δ (k + 1)) u

@[simp] theorem unitBoxSpline_zero (δ : ℝ) (u : ℝ) : unitBoxSpline δ 0 u = 0 := by rfl

theorem unitBoxSpline_one_def (δ : ℝ) (u : ℝ) :
    unitBoxSpline δ 1 u = Set.indicator (Set.Icc 0 δ) (fun _ ↦ δ⁻¹) u := by rfl

theorem unitBoxSpline_add_two_def (δ : ℝ) (k : ℕ) (u : ℝ) :
    unitBoxSpline δ (k + 2) u = boxConvStep δ (unitBoxSpline δ (k + 1)) u := by rfl

/-- Fixed-support `ℓ`-fold box-spline weight supported on `[1 / 2, 1]`. -/
def linnikWeight (ℓ : ℕ) (u : ℝ) : ℝ := unitBoxSpline (1 / (2 * (ℓ : ℝ))) ℓ (u - 1 / 2)

/-- Definitional expansion of `linnikWeight ℓ u`. -/
theorem linnikWeight_def (ℓ : ℕ) (u : ℝ) :
    linnikWeight ℓ u = unitBoxSpline (1 / (2 * (ℓ : ℝ))) ℓ (u - 1 / 2) := by rfl

@[simp] theorem linnikWeight_zero (u : ℝ) : linnikWeight 0 u = 0 := by simp [linnikWeight_def]

/-- Every `unitBoxSpline δ k` with `0 < δ` is everywhere nonnegative. -/
theorem unitBoxSpline_nonneg {δ : ℝ} (hδ : 0 < δ) :
    ∀ (k : ℕ) (u : ℝ), 0 ≤ unitBoxSpline δ k u
  | 0, _ => le_rfl
  | 1, u => Set.indicator_nonneg (fun _ _ ↦ inv_nonneg.mpr hδ.le) u
  | k + 2, u => mul_nonneg (inv_nonneg.mpr hδ.le)
      (intervalIntegral.integral_nonneg (by linarith) fun t _ ↦ unitBoxSpline_nonneg hδ (k + 1) t)

/-- For `0 < δ` and `1 ≤ k`, `unitBoxSpline δ k` vanishes outside `[0, k * δ]`. -/
theorem unitBoxSpline_eq_zero_of_notMem {δ : ℝ} (hδ : 0 < δ) :
    ∀ {k : ℕ}, 1 ≤ k → ∀ {u : ℝ}, u ∉ Set.Icc 0 ((k : ℝ) * δ) → unitBoxSpline δ k u = 0
  | 0, hk, _, _ => by omega
  | 1, _, u, hu => Set.indicator_of_notMem (by simpa using hu) _
  | k + 2, _, u, hu => by
    rw [unitBoxSpline_add_two_def, boxConvStep_def]
    have hzero : ∀ t ∈ Set.uIcc (u - δ) u, unitBoxSpline δ (k + 1) t = 0 := fun t ht ↦ by
      rw [Set.uIcc_of_le (by linarith : u - δ ≤ u)] at ht
      refine unitBoxSpline_eq_zero_of_notMem hδ (by omega) fun hmem ↦ hu ?_
      refine ⟨by linarith [hmem.1, ht.2], ?_⟩; push_cast at hmem ⊢; linarith [hmem.2, ht.1]
    rw [intervalIntegral.integral_congr hzero, intervalIntegral.integral_zero, mul_zero]

private lemma continuous_boxConvStep {δ : ℝ} {g : ℝ → ℝ} (hg : Integrable g) :
    Continuous (boxConvStep δ g) := by
  let F : ℝ → ℝ := fun t ↦ ∫ y in (0 : ℝ)..t, g y
  have hF : Continuous F :=
    intervalIntegral.continuous_primitive (fun _ _ ↦ hg.intervalIntegrable) 0
  have heq : boxConvStep δ g = fun u ↦ δ⁻¹ * (F u - F (u - δ)) := funext fun u ↦ by
    rw [boxConvStep_def]; congr 1
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (hg.intervalIntegrable (a := 0) (b := u - δ)) (hg.intervalIntegrable (a := u - δ) (b := u))
    dsimp only [F]; linarith
  rw [heq]; exact continuous_const.mul (hF.sub (hF.comp (continuous_id.sub continuous_const)))

private lemma bilatLaplace_unitBoxSpline_one_eq_setIntegral (δ : ℝ) (z : ℂ) :
    bilatLaplace (unitBoxSpline δ 1) z =
      (δ⁻¹ : ℂ) * ∫ s in Set.Ioc 0 δ, Complex.exp (-z * (s : ℂ)) := by
  have hfun : (fun u : ℝ ↦ (unitBoxSpline δ 1 u : ℂ) * Complex.exp (-z * (u : ℂ))) =
      (Set.Icc 0 δ).indicator (fun u ↦ (δ⁻¹ : ℂ) * Complex.exp (-z * (u : ℂ))) := funext fun u ↦ by
    by_cases hu : u ∈ Set.Icc 0 δ <;> simp [unitBoxSpline_one_def, hu]
  rw [bilatLaplace_def, hfun, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    MeasureTheory.integral_const_mul]

private lemma bilatLaplace_unitBoxSpline_one {δ : ℝ} (hδ : 0 < δ) (z : ℂ) :
    bilatLaplace (unitBoxSpline δ 1) z =
      if z = 0 then 1 else (1 - Complex.exp (-z * (δ : ℂ))) / (z * (δ : ℂ)) := by
  rw [bilatLaplace_unitBoxSpline_one_eq_setIntegral, ← intervalIntegral.integral_of_le hδ.le]
  split_ifs with hz
  · subst hz; simp [hδ.ne']
  · have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) δ,
        HasDerivAt (fun x : ℝ ↦ -(Complex.exp (-z * (x : ℂ)) / z))
          (Complex.exp (-z * (u : ℂ))) u := fun u _ ↦ by
      have he : HasDerivAt (fun x : ℝ ↦ Complex.exp (-z * (x : ℂ)))
          ((-z) * Complex.exp (-z * (u : ℂ))) u := by
        simpa [mul_comm] using ((Complex.ofRealCLM.hasDerivAt).const_mul (-z)).cexp
      exact ((he.div_const z).fun_neg).congr_deriv (by field_simp [hz])
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((by fun_prop : Continuous fun x : ℝ ↦ Complex.exp (-z * (x : ℂ))).intervalIntegrable 0 δ)]
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
    have hδc : (δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hδ.ne'
    field_simp [hz, hδc]; ring

private lemma bilatLaplace_boxConvStep {δ : ℝ} (hδ : 0 < δ) {g : ℝ → ℝ}
    (hmeas : Measurable g) (hint : Integrable g) (R : ℝ)
    (hsupp : ∀ u, u ∉ Set.Icc 0 R → g u = 0) (z : ℂ) :
    bilatLaplace (boxConvStep δ g) z =
      bilatLaplace g z * bilatLaplace (unitBoxSpline δ 1) z := by
  let h : ℝ → ℂ := fun v ↦ (g v : ℂ) * Complex.exp (-z * (v : ℂ))
  have hh_int : Integrable h := by
    refine Integrable.mono' (hint.norm.const_mul (Real.exp (|z.re| * max R 0)))
      ((Complex.continuous_ofReal.measurable.comp hmeas).mul
        (by fun_prop : Measurable fun v : ℝ ↦ Complex.exp (-z * (v : ℂ)))).aestronglyMeasurable
      (Eventually.of_forall fun v ↦ ?_)
    by_cases hv : v ∈ Set.Icc 0 R
    · rw [norm_mul, Complex.norm_real, Complex.norm_exp, mul_comm]
      refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (norm_nonneg (g v))
      simp only [neg_mul, Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        mul_zero, sub_zero]
      nlinarith [hv.1, hv.2.trans (le_max_left R 0), neg_le_abs z.re, abs_nonneg z.re]
    · simp [h, hsupp v hv]
  have hstep : (fun u : ℝ ↦ (boxConvStep δ g u : ℂ) * Complex.exp (-z * (u : ℂ))) =
      fun u ↦ (δ⁻¹ : ℂ) * ∫ s in Set.Ioc 0 δ, h (u - s) * Complex.exp (-z * (s : ℂ)) :=
    funext fun u ↦ by
      rw [boxConvStep_def, show ∫ t in (u - δ)..u, g t = ∫ s in (0 : ℝ)..δ, g (u - s) by
          simp [intervalIntegral.integral_comp_sub_left],
        intervalIntegral.integral_of_le hδ.le, Complex.ofReal_mul, Complex.ofReal_inv,
        ← integral_complex_ofReal, mul_assoc, ← MeasureTheory.integral_mul_const]
      congr 1; refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
      dsimp only [h]; rw [mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
  let ν : Measure ℝ := volume.restrict (Set.Ioc 0 δ)
  have hprod_meas : AEStronglyMeasurable
      (Function.uncurry fun u s : ℝ ↦ h (u - s) * Complex.exp (-z * (s : ℂ)))
      (volume.prod ν) := by
    have hm1 : Measurable (fun p : ℝ × ℝ ↦ g (p.1 - p.2)) :=
      hmeas.comp (measurable_fst.sub measurable_snd)
    have hm2 : Measurable (fun p : ℝ × ℝ ↦ Complex.exp (-z * ((p.1 - p.2 : ℝ) : ℂ))) := by
      fun_prop
    exact (((Complex.continuous_ofReal.measurable.comp hm1).mul hm2).mul
      (by fun_prop : Measurable fun p : ℝ × ℝ ↦ Complex.exp (-z * (p.2 : ℂ)))).aestronglyMeasurable
  have hprod_int : Integrable
      (Function.uncurry fun u s : ℝ ↦ h (u - s) * Complex.exp (-z * (s : ℂ))) (volume.prod ν) := by
    rw [MeasureTheory.integrable_prod_iff' hprod_meas]
    refine ⟨Eventually.of_forall fun s ↦ by
      simpa [Function.uncurry] using (hh_int.comp_sub_right s).mul_const _, ?_⟩
    simp only [Function.uncurry]
    have hnorm : (fun s : ℝ ↦ ∫ u : ℝ, ‖h (u - s) * Complex.exp (-z * (s : ℂ))‖) =
        fun s : ℝ ↦ (∫ u : ℝ, ‖h u‖) * ‖Complex.exp (-z * (s : ℂ))‖ := funext fun s ↦ by
      simp_rw [norm_mul]
      rw [MeasureTheory.integral_mul_const,
        MeasureTheory.integral_sub_right_eq_self (fun u ↦ ‖h u‖) s]
    rw [hnorm]
    exact ((by fun_prop : Continuous fun s : ℝ ↦ (∫ u : ℝ, ‖h u‖) *
      ‖Complex.exp (-z * (s : ℂ))‖).continuousOn.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  rw [bilatLaplace_def, hstep, MeasureTheory.integral_const_mul,
    MeasureTheory.integral_integral_swap hprod_int]
  have hinner : (fun s : ℝ ↦ ∫ u : ℝ, h (u - s) * Complex.exp (-z * (s : ℂ))) =
      fun s : ℝ ↦ bilatLaplace g z * Complex.exp (-z * (s : ℂ)) := funext fun s ↦ by
    rw [MeasureTheory.integral_mul_const, MeasureTheory.integral_sub_right_eq_self h s,
      bilatLaplace_def]
  rw [hinner, MeasureTheory.integral_const_mul, bilatLaplace_unitBoxSpline_one_eq_setIntegral]; ring

private lemma unitBoxSpline_props {δ : ℝ} (hδ : 0 < δ) :
    ∀ {k : ℕ}, 1 ≤ k →
      Measurable (unitBoxSpline δ k) ∧ Integrable (unitBoxSpline δ k) ∧
      (∀ z : ℂ, bilatLaplace (unitBoxSpline δ k) z = (bilatLaplace (unitBoxSpline δ 1) z) ^ k)
  | 0, hk => by omega
  | 1, _ => by
    refine ⟨measurable_const.indicator measurableSet_Icc, ?_, fun z ↦ (pow_one _).symm⟩
    rw [show unitBoxSpline δ 1 = (Set.Icc 0 δ).indicator (fun _ ↦ δ⁻¹) from
      funext (unitBoxSpline_one_def δ)]
    exact (integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc
  | k + 2, _ => by
    obtain ⟨hmeas, hint, hlap⟩ := unitBoxSpline_props hδ (k := k + 1) (by omega)
    have hstep : unitBoxSpline δ (k + 2) = boxConvStep δ (unitBoxSpline δ (k + 1)) :=
      funext (unitBoxSpline_add_two_def δ k)
    have hcont : Continuous (unitBoxSpline δ (k + 2)) := hstep ▸ continuous_boxConvStep hint
    have hcomp : HasCompactSupport (unitBoxSpline δ (k + 2)) :=
      HasCompactSupport.of_support_subset_isCompact
        (isCompact_Icc (a := (0 : ℝ)) (b := ((k + 2 : ℕ) : ℝ) * δ)) fun u hu ↦ by
          by_contra hnot; exact hu (unitBoxSpline_eq_zero_of_notMem hδ (by omega) hnot)
    refine ⟨hcont.measurable, hcont.integrable_of_hasCompactSupport hcomp, fun z ↦ ?_⟩
    rw [hstep, bilatLaplace_boxConvStep hδ hmeas hint (((k + 1 : ℕ) : ℝ) * δ)
      (fun u hu ↦ unitBoxSpline_eq_zero_of_notMem hδ (by omega) hu) z, hlap z, ← pow_succ]

private lemma integral_unitBoxSpline {δ : ℝ} (hδ : 0 < δ) {k : ℕ} (hk : 1 ≤ k) :
    ∫ u : ℝ, unitBoxSpline δ k u = 1 := by
  have h0 := (unitBoxSpline_props hδ hk).2.2 0
  rw [bilatLaplace_zero, bilatLaplace_unitBoxSpline_one hδ 0, integral_complex_ofReal] at h0
  exact Complex.ofReal_injective (by simpa using h0)

/-- For `0 < δ` and `1 ≤ k`, `unitBoxSpline δ k` is bounded above by `δ⁻¹`. -/
theorem unitBoxSpline_le_inv {δ : ℝ} (hδ : 0 < δ) :
    ∀ {k : ℕ}, 1 ≤ k → ∀ u : ℝ, unitBoxSpline δ k u ≤ δ⁻¹
  | 0, hk, _ => by omega
  | 1, _, u => by
    rw [unitBoxSpline_one_def]; by_cases hu : u ∈ Set.Icc 0 δ <;> simp [hu, inv_nonneg.mpr hδ.le]
  | k + 2, _, u => by
    rw [unitBoxSpline_add_two_def, boxConvStep_def,
      intervalIntegral.integral_of_le (by linarith : u - δ ≤ u)]
    have hle : ∫ t in Set.Ioc (u - δ) u, unitBoxSpline δ (k + 1) t ≤ 1 :=
      (MeasureTheory.setIntegral_le_integral (unitBoxSpline_props hδ (k := k + 1) (by omega)).2.1
        (Eventually.of_forall (unitBoxSpline_nonneg hδ (k + 1)))).trans_eq
        (integral_unitBoxSpline hδ (by omega))
    exact (mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hδ.le)).trans_eq (mul_one _)

/-- For `0 < δ` and `2 ≤ k`, `unitBoxSpline δ k` is continuous on `ℝ`. -/
theorem continuous_unitBoxSpline {δ : ℝ} (hδ : 0 < δ) {k : ℕ} (hk : 2 ≤ k) :
    Continuous (unitBoxSpline δ k) := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = m + 2 := ⟨k - 2, by omega⟩
  rw [show unitBoxSpline δ (m + 2) = boxConvStep δ (unitBoxSpline δ (m + 1)) from
    funext (unitBoxSpline_add_two_def δ m)]
  exact continuous_boxConvStep (unitBoxSpline_props hδ (k := m + 1) (by omega)).2.1

private lemma linnikStep_pos {ℓ : ℕ} (hℓ : 1 ≤ ℓ) : (0 : ℝ) < 1 / (2 * (ℓ : ℝ)) := by
  have : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr (by omega); positivity

/-- For `1 ≤ ℓ`, `linnikWeight ℓ` is everywhere nonnegative. -/
theorem linnikWeight_nonneg {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (u : ℝ) : 0 ≤ linnikWeight ℓ u :=
  unitBoxSpline_nonneg (linnikStep_pos hℓ) ℓ (u - 1 / 2)

/-- For `1 ≤ ℓ`, `linnikWeight ℓ` vanishes outside `[1 / 2, 1]`. -/
theorem linnikWeight_eq_zero_of_notMem {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {u : ℝ}
    (hu : u ∉ Set.Icc (1 / 2 : ℝ) 1) : linnikWeight ℓ u = 0 := by
  have hℓne : (ℓ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  refine unitBoxSpline_eq_zero_of_notMem (linnikStep_pos hℓ) hℓ ?_
  rw [show (ℓ : ℝ) * (1 / (2 * (ℓ : ℝ))) = 1 / 2 by field_simp [hℓne]]
  exact fun hmem ↦ hu ⟨by linarith [hmem.1], by linarith [hmem.2]⟩

/-- For `1 ≤ ℓ`, `linnikWeight ℓ` is bounded above by `2 * ℓ`. -/
theorem linnikWeight_le {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (u : ℝ) : linnikWeight ℓ u ≤ 2 * (ℓ : ℝ) := by
  simpa [linnikWeight_def] using unitBoxSpline_le_inv (linnikStep_pos hℓ) hℓ (u - 1 / 2)

/-- For `2 ≤ ℓ`, `linnikWeight ℓ` is continuous on `ℝ`. -/
theorem continuous_linnikWeight {ℓ : ℕ} (hℓ : 2 ≤ ℓ) : Continuous (linnikWeight ℓ) :=
  (continuous_unitBoxSpline (linnikStep_pos (by omega)) hℓ).comp
    (continuous_id.sub continuous_const)

/-! ### 2. Bilateral Laplace Transform Identity and Admissibility -/

private lemma bilatLaplace_linnikWeight_shift {ℓ : ℕ} (z : ℂ) :
    bilatLaplace (linnikWeight ℓ) z =
      Complex.exp (-z / 2) * bilatLaplace (unitBoxSpline (1 / (2 * (ℓ : ℝ))) ℓ) z := by
  rw [bilatLaplace_def, bilatLaplace_def]
  have hshift := MeasureTheory.integral_sub_right_eq_self (μ := volume)
    (fun u : ℝ ↦ (unitBoxSpline (1 / (2 * (ℓ : ℝ))) ℓ (u - 1 / 2) : ℂ) *
      Complex.exp (-z * (u : ℂ))) (-(1 / 2 : ℝ))
  rw [show ∫ u : ℝ, (linnikWeight ℓ u : ℂ) * Complex.exp (-z * (u : ℂ)) =
      ∫ v : ℝ, (unitBoxSpline (1 / (2 * (ℓ : ℝ))) ℓ v : ℂ) *
        Complex.exp (-z * ((v + 1 / 2 : ℝ) : ℂ)) by
    simpa [linnikWeight_def, sub_neg_eq_add, add_sub_cancel_right] using hshift.symm,
    ← MeasureTheory.integral_const_mul]
  congr 1; funext v
  rw [← mul_assoc, mul_comm (Complex.exp (-z / 2)), mul_assoc, ← Complex.exp_add]
  congr 2; push_cast; ring

/-- The bilateral Laplace transform of `linnikWeight ℓ` at `0` equals `1` for `1 ≤ ℓ`. -/
theorem bilatLaplace_linnikWeight_zero {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    bilatLaplace (linnikWeight ℓ) 0 = 1 := by
  rw [bilatLaplace_linnikWeight_shift, (unitBoxSpline_props (linnikStep_pos hℓ) hℓ).2.2 0,
    bilatLaplace_unitBoxSpline_one (linnikStep_pos hℓ) 0]; simp

/-- Closed-form bilateral Laplace transform of `linnikWeight ℓ` for `1 ≤ ℓ` and `z ≠ 0`. -/
theorem bilatLaplace_linnikWeight_eq {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {z : ℂ} (hz : z ≠ 0) :
    bilatLaplace (linnikWeight ℓ) z =
      Complex.exp (-z / 2) *
        ((1 - Complex.exp (-z / (2 * (ℓ : ℂ)))) / (z / (2 * (ℓ : ℂ)))) ^ ℓ := by
  rw [bilatLaplace_linnikWeight_shift, (unitBoxSpline_props (linnikStep_pos hℓ) hℓ).2.2 z,
    bilatLaplace_unitBoxSpline_one (linnikStep_pos hℓ) z]
  simp only [hz, ↓reduceIte]; congr 2; push_cast; ring_nf

/-- For `1 ≤ ℓ`, `linnikWeight ℓ` is Lebesgue integrable on `ℝ`. -/
theorem integrable_linnikWeight {ℓ : ℕ} (hℓ : 1 ≤ ℓ) : Integrable (linnikWeight ℓ) :=
  ((unitBoxSpline_props (linnikStep_pos hℓ) hℓ).2.1).comp_sub_right (1 / 2 : ℝ)

/-- For `1 ≤ ℓ`, `linnikWeight ℓ` has unit total integral `∫ u : ℝ, linnikWeight ℓ u = 1`. -/
theorem integral_linnikWeight {ℓ : ℕ} (hℓ : 1 ≤ ℓ) : ∫ u : ℝ, linnikWeight ℓ u = 1 :=
  Complex.ofReal_injective <| by
    have h0 := bilatLaplace_linnikWeight_zero hℓ
    rwa [bilatLaplace_zero, integral_complex_ofReal] at h0

private lemma norm_bilatLaplace_linnikWeight_le_exp {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (z : ℂ) {M : ℝ}
    (hM : ∀ u ∈ Set.Icc (1 / 2 : ℝ) 1, -z.re * u ≤ M) :
    ‖bilatLaplace (linnikWeight ℓ) z‖ ≤ Real.exp M := by
  rw [bilatLaplace_def]
  calc ‖∫ u : ℝ, (linnikWeight ℓ u : ℂ) * Complex.exp (-z * (u : ℂ))‖
      ≤ ∫ u : ℝ, linnikWeight ℓ u * Real.exp M :=
        MeasureTheory.norm_integral_le_of_norm_le ((integrable_linnikWeight hℓ).mul_const _)
          (Eventually.of_forall fun u ↦ by
            by_cases hu : u ∈ Set.Icc (1 / 2 : ℝ) 1
            · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (linnikWeight_nonneg hℓ u),
                Complex.norm_exp]
              exact mul_le_mul_of_nonneg_left
                (Real.exp_le_exp.mpr (by simpa [neg_mul, Complex.mul_re] using hM u hu))
                (linnikWeight_nonneg hℓ u)
            · simp [linnikWeight_eq_zero_of_notMem hℓ hu])
    _ = Real.exp M := by rw [MeasureTheory.integral_mul_const, integral_linnikWeight hℓ, one_mul]

private lemma norm_bilatLaplace_linnikWeight_le {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {z : ℂ} (hz : z ≠ 0) :
    ‖bilatLaplace (linnikWeight ℓ) z‖ ≤
      Real.exp (-z.re / 2) *
        (2 * (ℓ : ℝ) * (1 + Real.exp (-z.re / (2 * (ℓ : ℝ)))) / ‖z‖) ^ ℓ := by
  have hℓpos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hznorm : 0 < ‖z‖ := norm_pos_iff.mpr hz
  rw [bilatLaplace_linnikWeight_eq hℓ hz, norm_mul, norm_pow, norm_div, Complex.norm_exp,
    show (-z / 2).re = -z.re / 2 by
      rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.div_ofReal_re, Complex.neg_re]]
  have hre2 : (-z / (2 * (ℓ : ℂ))).re = -z.re / (2 * (ℓ : ℝ)) := by
    rw [show (2 * (ℓ : ℂ)) = ((2 * (ℓ : ℝ) : ℝ) : ℂ) by push_cast; rfl,
      Complex.div_ofReal_re, Complex.neg_re]
  have hnum : ‖1 - Complex.exp (-z / (2 * (ℓ : ℂ)))‖ ≤ 1 + Real.exp (-z.re / (2 * (ℓ : ℝ))) :=
    (norm_sub_le _ _).trans_eq (by rw [norm_one, Complex.norm_exp, hre2])
  have hden : ‖z / (2 * (ℓ : ℂ))‖ = ‖z‖ / (2 * (ℓ : ℝ)) := by
    rw [norm_div, show (2 * (ℓ : ℂ)) = ((2 * (ℓ : ℝ) : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ ℓ) (Real.exp_nonneg _)
  rw [hden, div_div_eq_mul_div, mul_comm _ (2 * (ℓ : ℝ))]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hnum (by positivity)) hznorm.le

/-- For `3 ≤ ℓ`, `linnikWeight ℓ` is an admissible contour weight in the sense of
`IsAdmissibleContourWeight`. -/
theorem isAdmissibleContourWeight_linnikWeight {ℓ : ℕ} (hℓ : 3 ≤ ℓ) :
    IsAdmissibleContourWeight (linnikWeight ℓ) := by
  have hℓpos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hℓge : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast (by omega : 1 ≤ ℓ)
  let C : ℝ := 4 * Real.exp 1 * (4 * (ℓ : ℝ) * Real.exp 1) ^ ℓ
  rw [isAdmissibleContourWeight_iff]
  refine ⟨continuous_linnikWeight (by omega), fun u hu ↦ linnikWeight_eq_zero_of_notMem (by omega)
    fun hmem ↦ hu ⟨by linarith [hmem.1], hmem.2⟩, C, by positivity, fun s hs ↦ ?_⟩
  have hre := abs_le.mp hs
  by_cases hnorm : 1 ≤ ‖s‖
  · have hs0 : s ≠ 0 := fun h ↦ by subst h; norm_num at hnorm
    have he2 : 1 + Real.exp (-s.re / (2 * (ℓ : ℝ))) ≤ 2 * Real.exp 1 := by
      have hle : Real.exp (-s.re / (2 * (ℓ : ℝ))) ≤ Real.exp 1 :=
        Real.exp_le_exp.mpr ((div_le_iff₀ (by positivity)).mpr (by nlinarith [hre.1]))
      linarith [Real.one_le_exp zero_le_one]
    have hfac : 2 * (ℓ : ℝ) * (1 + Real.exp (-s.re / (2 * (ℓ : ℝ)))) / ‖s‖ ≤
        4 * (ℓ : ℝ) * Real.exp 1 / ‖s‖ :=
      (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left he2 (by positivity : (0 : ℝ) ≤ 2 * (ℓ : ℝ)))
        (by linarith)).trans_eq (by ring)
    have hpow : (2 * (ℓ : ℝ) * (1 + Real.exp (-s.re / (2 * (ℓ : ℝ)))) / ‖s‖) ^ ℓ ≤
        (4 * (ℓ : ℝ) * Real.exp 1) ^ ℓ / ‖s‖ ^ 2 :=
      ((pow_le_pow_left₀ (by positivity) hfac ℓ).trans_eq (div_pow _ _ _)).trans
        (div_le_div_of_nonneg_left (by positivity) (by positivity)
          (pow_le_pow_right₀ hnorm (by omega : 2 ≤ ℓ)))
    calc ‖bilatLaplace (linnikWeight ℓ) s‖
        ≤ Real.exp 1 * ((4 * (ℓ : ℝ) * Real.exp 1) ^ ℓ / ‖s‖ ^ 2) :=
          (norm_bilatLaplace_linnikWeight_le (by omega) hs0).trans (mul_le_mul
            (Real.exp_le_exp.mpr (by linarith [hre.1])) hpow (by positivity) (Real.exp_nonneg 1))
      _ = (Real.exp 1 * (4 * (ℓ : ℝ) * Real.exp 1) ^ ℓ) / ‖s‖ ^ 2 := by ring
      _ ≤ C / (1 + ‖s‖) ^ 2 := by
          dsimp only [C]; rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have hsq : (1 + ‖s‖) ^ 2 ≤ 4 * ‖s‖ ^ 2 := by nlinarith
          have hpos : 0 < Real.exp 1 * (4 * (ℓ : ℝ) * Real.exp 1) ^ ℓ := by positivity
          nlinarith
  · push Not at hnorm
    have hint : ‖bilatLaplace (linnikWeight ℓ) s‖ ≤ Real.exp 2 :=
      norm_bilatLaplace_linnikWeight_le_exp (by omega) s fun u hu ↦ by nlinarith [hu.1, hu.2, hre.1]
    have hCge : 4 * Real.exp 2 ≤ C := by
      dsimp only [C]
      have hbase : Real.exp 1 ≤ 4 * (ℓ : ℝ) * Real.exp 1 := by nlinarith [Real.exp_pos 1]
      have hpow : Real.exp 1 ≤ (4 * (ℓ : ℝ) * Real.exp 1) ^ ℓ :=
        hbase.trans (le_self_pow₀ ((Real.one_le_exp zero_le_one).trans hbase) (by omega))
      rw [show Real.exp 2 = Real.exp 1 * Real.exp 1 by rw [← Real.exp_add]; norm_num]
      nlinarith [Real.exp_pos 1]
    calc ‖bilatLaplace (linnikWeight ℓ) s‖ ≤ (4 * Real.exp 2) / 4 := by linarith
      _ ≤ C / 4 := div_le_div_of_nonneg_right hCge (by norm_num)
      _ ≤ C / (1 + ‖s‖) ^ 2 :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith [norm_nonneg s])

/-! ### 3. Real Positivity and Siegel-Zero Difference Lower Bound -/

private lemma bilatLaplace_linnikWeight_neg_ofReal {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {r : ℝ} (hr : r ≠ 0) :
    bilatLaplace (linnikWeight ℓ) (-(r : ℂ)) =
      ((Real.exp (r / 2) *
        ((Real.exp (r / (2 * (ℓ : ℝ))) - 1) / (r / (2 * (ℓ : ℝ)))) ^ ℓ : ℝ) : ℂ) := by
  have hrc : (-(r : ℂ)) ≠ 0 := neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hr)
  rw [bilatLaplace_linnikWeight_eq hℓ hrc,
    show -(-(r : ℂ)) / 2 = ((r / 2 : ℝ) : ℂ) by push_cast; ring,
    show -(-(r : ℂ)) / (2 * (ℓ : ℂ)) = ((r / (2 * (ℓ : ℝ)) : ℝ) : ℂ) by push_cast; ring,
    show -(r : ℂ) / (2 * (ℓ : ℂ)) = -((r / (2 * (ℓ : ℝ)) : ℝ) : ℂ) by push_cast; ring,
    ← Complex.ofReal_exp, ← Complex.ofReal_exp]
  push_cast; congr 2; rw [div_neg, neg_div', neg_sub]

private lemma bilatLaplace_linnikWeight_neg_ofReal_re_pos {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    {r : ℝ} (hr : 0 < r) : 0 < (bilatLaplace (linnikWeight ℓ) (-(r : ℂ))).re := by
  rw [bilatLaplace_linnikWeight_neg_ofReal hℓ hr.ne', Complex.ofReal_re]
  have hℓpos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hnum : 0 < Real.exp (r / (2 * (ℓ : ℝ))) - 1 :=
    sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity))
  positivity

/-- For `1 ≤ ℓ` and real `σ, x`, `bilatLaplace (linnikWeight ℓ) (-σ * log x)` has zero imaginary
part. -/
theorem bilatLaplace_linnikWeight_neg_real_im {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (σ x : ℝ) :
    (bilatLaplace (linnikWeight ℓ) (-(σ : ℂ) * (Real.log x : ℂ))).im = 0 := by
  rw [show -(σ : ℂ) * (Real.log x : ℂ) = -(((σ * Real.log x : ℝ) : ℂ)) by push_cast; ring]
  by_cases hr : σ * Real.log x = 0
  · simp [hr, bilatLaplace_linnikWeight_zero hℓ]
  · rw [bilatLaplace_linnikWeight_neg_ofReal hℓ hr, Complex.ofReal_im]

/-- Main-term lower bound for `2 ≤ ℓ` and `exp (2 * ℓ) ≤ x`:
`(ℓ / log x) ^ ℓ * x ≤ (bilatLaplace (linnikWeight ℓ) (-log x)).re`. -/
theorem bilatLaplace_linnikWeight_neg_log_re_ge {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {x : ℝ}
    (hx : Real.exp (2 * (ℓ : ℝ)) ≤ x) :
    ((ℓ : ℝ) / Real.log x) ^ ℓ * x ≤
      (bilatLaplace (linnikWeight ℓ) (-(Real.log x : ℂ))).re := by
  have hℓpos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hxpos : 0 < x := (Real.exp_pos _).trans_le hx
  set L : ℝ := Real.log x
  have hLge : 2 * (ℓ : ℝ) ≤ L := by
    have h := Real.log_le_log (Real.exp_pos _) hx; rwa [Real.log_exp] at h
  have hLpos : 0 < L := lt_of_lt_of_le (by positivity) hLge
  rw [bilatLaplace_linnikWeight_neg_ofReal (by omega) hLpos.ne', Complex.ofReal_re]
  have hfac : (Real.exp (L / (2 * (ℓ : ℝ))) - 1) / (L / (2 * (ℓ : ℝ))) =
      Real.exp (L / (2 * (ℓ : ℝ))) *
        (2 * (1 - Real.exp (-(L / (2 * (ℓ : ℝ))))) * ((ℓ : ℝ) / L)) := by
    have hmul : Real.exp (L / (2 * (ℓ : ℝ))) * Real.exp (-(L / (2 * (ℓ : ℝ)))) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    field_simp [hLpos.ne', hℓpos.ne']; nlinarith [hmul]
  rw [hfac, mul_pow, ← mul_assoc, ← Real.exp_natCast_mul,
    show (ℓ : ℝ) * (L / (2 * (ℓ : ℝ))) = L / 2 by field_simp [hℓpos.ne'],
    ← Real.exp_add, add_halves, Real.exp_log hxpos, mul_comm]
  have h1le : (1 : ℝ) ≤ L / (2 * (ℓ : ℝ)) := (one_le_div (by positivity)).mpr hLge
  have hexp_neg : Real.exp (-(L / (2 * (ℓ : ℝ)))) ≤ 1 / 2 :=
    (Real.exp_le_exp.mpr (by linarith : -(L / (2 * (ℓ : ℝ))) ≤ -1)).trans <| by
      rw [Real.exp_neg, one_div]
      exact inv_anti₀ (by norm_num : (0 : ℝ) < 2) (by linarith [Real.add_one_le_exp (1 : ℝ)])
  refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ ℓ) hxpos.le
  simpa [one_mul] using mul_le_mul_of_nonneg_right
    (by linarith : (1 : ℝ) ≤ 2 * (1 - Real.exp (-(L / (2 * (ℓ : ℝ))))))
    (by positivity : 0 ≤ (ℓ : ℝ) / L)

/-- Positivity of the real main term `(bilatLaplace (linnikWeight ℓ) (-log x)).re` for
`2 ≤ ℓ` and `1 < x`. -/
theorem bilatLaplace_linnikWeight_neg_log_re_pos {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {x : ℝ} (hx : 1 < x) :
    0 < (bilatLaplace (linnikWeight ℓ) (-(Real.log x : ℂ))).re :=
  bilatLaplace_linnikWeight_neg_ofReal_re_pos (by omega) (Real.log_pos hx)

private lemma quarter_min_le_one_sub_exp_neg_half {a : ℝ} (ha : 0 ≤ a) :
    (1 / 4 : ℝ) * min 1 a ≤ 1 - Real.exp (-(a / 2)) := by
  by_cases ha1 : a ≤ 1
  · rw [min_eq_right ha1]
    have hprod : (1 : ℝ) ≤ (1 - a / 4) * Real.exp (a / 2) :=
      (by nlinarith : (1 : ℝ) ≤ (1 - a / 4) * (1 + a / 2)).trans
        (mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (a / 2)]) (by linarith))
    have hmul := mul_le_mul_of_nonneg_right hprod (Real.exp_nonneg (-(a / 2)))
    rw [one_mul, mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one] at hmul
    linarith
  · push Not at ha1; rw [min_eq_left ha1.le, mul_one]
    have hneg : Real.exp (-(a / 2)) ≤ 2 / 3 :=
      (Real.exp_le_exp.mpr (by linarith : -(a / 2) ≤ -(1 / 2 : ℝ))).trans <| by
        rw [Real.exp_neg]
        exact (inv_anti₀ (by norm_num : (0 : ℝ) < 3 / 2)
          (by linarith [Real.add_one_le_exp (1 / 2 : ℝ)])).trans_eq (by norm_num)
    linarith

private lemma bilatLaplace_ofReal_re (f : ℝ → ℝ) (r : ℝ) :
    (bilatLaplace f (r : ℂ)).re = ∫ u : ℝ, f u * Real.exp (-r * u) := by
  have hfun : (fun u : ℝ ↦ (f u : ℂ) * Complex.exp (-(r : ℂ) * (u : ℂ))) =
      fun u : ℝ ↦ ((f u * Real.exp (-r * u) : ℝ) : ℂ) := funext fun u ↦ by
    rw [Complex.ofReal_mul, Complex.ofReal_exp]; congr 2; push_cast; ring
  rw [bilatLaplace_def, hfun, integral_complex_ofReal, Complex.ofReal_re]

/-- Siegel-zero difference lower bound: for `2 ≤ ℓ`, `1 < x`, `0 < β₁ < 1`, and `c ≤ 1`,
`(1 / 4) * min 1 ((1 - β₁) * log x) * F(-log x).re ≤ F(-log x).re - c * F(-β₁ * log x).re`. -/
theorem bilatLaplace_linnikWeight_sub_siegel_ge {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {x β₁ c : ℝ}
    (hx : 1 < x) (hβ₁0 : 0 < β₁) (hβ₁1 : β₁ < 1) (hc : c ≤ 1) :
    (1 / 4 : ℝ) * min 1 ((1 - β₁) * Real.log x) *
        (bilatLaplace (linnikWeight ℓ) (-(Real.log x : ℂ))).re ≤
      (bilatLaplace (linnikWeight ℓ) (-(Real.log x : ℂ))).re -
        c * (bilatLaplace (linnikWeight ℓ) (-(β₁ : ℂ) * (Real.log x : ℂ))).re := by
  have hℓ1 : 1 ≤ ℓ := by omega
  have hLpos : 0 < Real.log x := Real.log_pos hx
  have hFβ_pos : 0 < (bilatLaplace (linnikWeight ℓ) (-(β₁ : ℂ) * (Real.log x : ℂ))).re := by
    rw [show -(β₁ : ℂ) * (Real.log x : ℂ) = -(((β₁ * Real.log x : ℝ) : ℂ)) by push_cast; ring]
    exact bilatLaplace_linnikWeight_neg_ofReal_re_pos hℓ1 (mul_pos hβ₁0 hLpos)
  suffices h1 : (1 / 4 : ℝ) * min 1 ((1 - β₁) * Real.log x) *
      (bilatLaplace (linnikWeight ℓ) (-(Real.log x : ℂ))).re ≤
      (bilatLaplace (linnikWeight ℓ) (-(Real.log x : ℂ))).re -
        (bilatLaplace (linnikWeight ℓ) (-(β₁ : ℂ) * (Real.log x : ℂ))).re by
    nlinarith [mul_le_mul_of_nonneg_right hc hFβ_pos.le]
  have hint_exp (r : ℝ) : Integrable (fun u : ℝ ↦ linnikWeight ℓ u * Real.exp (r * u)) :=
    ((continuous_linnikWeight hℓ).mul (by fun_prop)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (1 / 2 : ℝ)) (b := 1))
        fun u hu ↦ by by_contra hnot; exact hu (by simp [linnikWeight_eq_zero_of_notMem hℓ1 hnot]))
  rw [show (bilatLaplace (linnikWeight ℓ) (-(Real.log x : ℂ))).re =
        ∫ u : ℝ, linnikWeight ℓ u * Real.exp (Real.log x * u) by
      simpa [neg_neg] using bilatLaplace_ofReal_re (linnikWeight ℓ) (-Real.log x),
    show (bilatLaplace (linnikWeight ℓ) (-(β₁ : ℂ) * (Real.log x : ℂ))).re =
        ∫ u : ℝ, linnikWeight ℓ u * Real.exp (β₁ * Real.log x * u) by
      rw [show -(β₁ : ℂ) * (Real.log x : ℂ) = ((-(β₁ * Real.log x) : ℝ) : ℂ) by push_cast; ring]
      simpa [neg_neg] using bilatLaplace_ofReal_re (linnikWeight ℓ) (-(β₁ * Real.log x)),
    ← MeasureTheory.integral_const_mul,
    ← MeasureTheory.integral_sub (hint_exp (Real.log x)) (hint_exp (β₁ * Real.log x))]
  refine MeasureTheory.integral_mono ((hint_exp (Real.log x)).const_mul _)
    ((hint_exp (Real.log x)).sub (hint_exp (β₁ * Real.log x))) fun u ↦ ?_
  by_cases hu : u ∈ Set.Icc (1 / 2 : ℝ) 1
  · set a : ℝ := (1 - β₁) * Real.log x
    have ha : 0 ≤ a := mul_nonneg (by linarith) hLpos.le
    have hexp : Real.exp (Real.log x * u) * Real.exp (-(a * u)) =
        Real.exp (β₁ * Real.log x * u) := by rw [← Real.exp_add]; congr 1; dsimp only [a]; ring
    rw [show linnikWeight ℓ u * Real.exp (Real.log x * u) -
        linnikWeight ℓ u * Real.exp (β₁ * Real.log x * u) =
        (1 - Real.exp (-(a * u))) * (linnikWeight ℓ u * Real.exp (Real.log x * u)) by
      linarith [show linnikWeight ℓ u * (Real.exp (Real.log x * u) * Real.exp (-(a * u))) =
        linnikWeight ℓ u * Real.exp (β₁ * Real.log x * u) from congrArg _ hexp]]
    exact mul_le_mul_of_nonneg_right ((quarter_min_le_one_sub_exp_neg_half ha).trans
      (sub_le_sub_left (Real.exp_le_exp.mpr (by nlinarith [hu.1, ha])) 1))
      (mul_nonneg (linnikWeight_nonneg hℓ1 u) (Real.exp_nonneg _))
  · simp [linnikWeight_eq_zero_of_notMem hℓ1 hu]

/-! ### 4. Complex Strip and Vertical-Line Decay Bounds -/

/-- Uniform strip bound: for `1 ≤ ℓ`, `1 < x`, and `0 ≤ s.re`,
`‖bilatLaplace (linnikWeight ℓ) (-s * log x)‖ ≤ x ^ s.re`. -/
theorem norm_bilatLaplace_linnikWeight_neg_mul_log_le_rpow {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    {x : ℝ} (hx : 1 < x) {s : ℂ} (hs : 0 ≤ s.re) :
    ‖bilatLaplace (linnikWeight ℓ) (-s * (Real.log x : ℂ))‖ ≤ x ^ s.re := by
  rw [Real.rpow_def_of_pos (zero_lt_one.trans hx)]
  refine norm_bilatLaplace_linnikWeight_le_exp hℓ (-s * (Real.log x : ℂ)) fun u hu ↦ ?_
  have hprod : 0 ≤ s.re * Real.log x := mul_nonneg hs (Real.log_pos hx).le
  simp only [neg_mul, Complex.neg_re, neg_neg, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero]; nlinarith [hu.2]

private lemma norm_bilatLaplace_linnikWeight_neg_mul_le {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    {L : ℝ} (hL : 0 < L) {s : ℂ} (hs0 : s ≠ 0) :
    ‖bilatLaplace (linnikWeight ℓ) (-s * (L : ℂ))‖ ≤
      Real.exp (s.re * L / 2) *
        (2 * (ℓ : ℝ) * (1 + Real.exp (s.re * L / (2 * (ℓ : ℝ)))) / (‖s‖ * L)) ^ ℓ := by
  have hle := norm_bilatLaplace_linnikWeight_le hℓ
    (mul_ne_zero (neg_ne_zero.mpr hs0) (Complex.ofReal_ne_zero.mpr hL.ne'))
  rw [show -(-s * (L : ℂ)).re = s.re * L by
        simp [neg_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im],
    show ‖-s * (L : ℂ)‖ = ‖s‖ * L by
        rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hL.le]] at hle
  exact hle

/-- Ratio decay bound: for `2 ≤ ℓ`, `exp (2 * ℓ) ≤ x`, `0 ≤ s.re`, and `s ≠ 0`,
`‖F(-s * log x)‖ ≤ 4 ^ ℓ * ‖s‖ ^ (-ℓ) * x ^ (-(1 - s.re)) * F(-log x).re`. -/
theorem norm_bilatLaplace_linnikWeight_neg_mul_log_le_ratio {ℓ : ℕ} (hℓ : 2 ≤ ℓ)
    {x : ℝ} (hx : Real.exp (2 * (ℓ : ℝ)) ≤ x) {s : ℂ} (hs : 0 ≤ s.re) (hs0 : s ≠ 0) :
    ‖bilatLaplace (linnikWeight ℓ) (-s * (Real.log x : ℂ))‖ ≤
      (4 : ℝ) ^ ℓ * ‖s‖ ^ (-(ℓ : ℝ)) * x ^ (-(1 - s.re)) *
        (bilatLaplace (linnikWeight ℓ) (-(Real.log x : ℂ))).re := by
  have hℓpos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hxpos : 0 < x := (Real.exp_pos _).trans_le hx; set L : ℝ := Real.log x
  have hLge : 2 * (ℓ : ℝ) ≤ L := by
    have h := Real.log_le_log (Real.exp_pos _) hx; rwa [Real.log_exp] at h
  have hLpos : 0 < L := lt_of_lt_of_le (by positivity) hLge
  have hsnorm : 0 < ‖s‖ := norm_pos_iff.mpr hs0
  have h1e : 1 + Real.exp (s.re * L / (2 * (ℓ : ℝ))) ≤ 2 * Real.exp (s.re * L / (2 * (ℓ : ℝ))) := by
    linarith [Real.one_le_exp (by positivity : 0 ≤ s.re * L / (2 * (ℓ : ℝ)))]
  have hfac : 2 * (ℓ : ℝ) * (1 + Real.exp (s.re * L / (2 * (ℓ : ℝ)))) / (‖s‖ * L) ≤
      4 * ‖s‖⁻¹ * ((ℓ : ℝ) / L) * Real.exp (s.re * L / (2 * (ℓ : ℝ))) :=
    (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left h1e (by positivity : (0 : ℝ) ≤ 2 * (ℓ : ℝ)))
      (by positivity)).trans_eq (by field_simp [hsnorm.ne', hLpos.ne']; ring)
  have hpow : (2 * (ℓ : ℝ) * (1 + Real.exp (s.re * L / (2 * (ℓ : ℝ)))) / (‖s‖ * L)) ^ ℓ ≤
      (4 : ℝ) ^ ℓ * ‖s‖ ^ (-(ℓ : ℝ)) * ((ℓ : ℝ) / L) ^ ℓ * Real.exp (s.re * L / 2) :=
    (pow_le_pow_left₀ (by positivity) hfac ℓ).trans_eq <| by
      rw [mul_pow, mul_pow, mul_pow, inv_pow, ← Real.exp_natCast_mul, Real.rpow_neg hsnorm.le,
        Real.rpow_natCast,
        show (ℓ : ℝ) * (s.re * L / (2 * (ℓ : ℝ))) = s.re * L / 2 by field_simp [hℓpos.ne']]
  have hexp_x : Real.exp (s.re * L / 2) * Real.exp (s.re * L / 2) = x ^ (-(1 - s.re)) * x := by
    rw [← Real.exp_add, add_halves, ← Real.rpow_add_one hxpos.ne',
      show -(1 - s.re) + 1 = s.re by ring, Real.rpow_def_of_pos hxpos, mul_comm]
  calc ‖bilatLaplace (linnikWeight ℓ) (-s * (L : ℂ))‖
      ≤ Real.exp (s.re * L / 2) *
          ((4 : ℝ) ^ ℓ * ‖s‖ ^ (-(ℓ : ℝ)) * ((ℓ : ℝ) / L) ^ ℓ * Real.exp (s.re * L / 2)) :=
        (norm_bilatLaplace_linnikWeight_neg_mul_le (ℓ := ℓ) (by omega) hLpos hs0).trans
          (mul_le_mul_of_nonneg_left hpow (Real.exp_nonneg _))
    _ = (4 : ℝ) ^ ℓ * ‖s‖ ^ (-(ℓ : ℝ)) * x ^ (-(1 - s.re)) * (((ℓ : ℝ) / L) ^ ℓ * x) := by
        linear_combination (4 : ℝ) ^ ℓ * ‖s‖ ^ (-(ℓ : ℝ)) * ((ℓ : ℝ) / L) ^ ℓ * hexp_x
    _ ≤ (4 : ℝ) ^ ℓ * ‖s‖ ^ (-(ℓ : ℝ)) * x ^ (-(1 - s.re)) *
          (bilatLaplace (linnikWeight ℓ) (-(L : ℂ))).re :=
        mul_le_mul_of_nonneg_left (bilatLaplace_linnikWeight_neg_log_re_ge hℓ hx) (by positivity)

/-- Left vertical-line bound on `Re(s) = -1 / 2`: for `2 ≤ ℓ`, `1 < x`, and `t : ℝ`,
`‖F(-(-1/2 + t * I) * log x)‖ ≤ x ^ (-1/4) * (4 * ℓ / log x) ^ ℓ * ‖-1/2 + t * I‖ ^ (-ℓ)`. -/
theorem norm_bilatLaplace_linnikWeight_neg_half_le {ℓ : ℕ} (hℓ : 2 ≤ ℓ)
    {x : ℝ} (hx : 1 < x) (t : ℝ) :
    ‖bilatLaplace (linnikWeight ℓ)
        (-(-1 / 2 + (t : ℂ) * Complex.I) * (Real.log x : ℂ))‖ ≤
      x ^ (-(1 / 4 : ℝ)) * (4 * (ℓ : ℝ) / Real.log x) ^ ℓ *
        ‖(-1 / 2 : ℂ) + (t : ℂ) * Complex.I‖ ^ (-(ℓ : ℝ)) := by
  have hℓpos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hxpos : 0 < x := zero_lt_one.trans hx; set L : ℝ := Real.log x
  have hLpos : 0 < L := Real.log_pos hx; set s : ℂ := (-1 / 2 : ℂ) + (t : ℂ) * Complex.I
  have hsre : s.re = -(1 / 2 : ℝ) := by norm_num [s]
  have hs0 : s ≠ 0 := fun h ↦ by
    have := congrArg Complex.re h; rw [hsre, Complex.zero_re] at this; norm_num at this
  have hsnorm : 0 < ‖s‖ := norm_pos_iff.mpr hs0
  have hle2 : 1 + Real.exp (s.re * L / (2 * (ℓ : ℝ))) ≤ 2 := by
    rw [hsre]; linarith [Real.exp_le_one_iff.mpr
      (by rw [neg_mul, neg_div]; exact neg_nonpos.mpr (by positivity) :
        -(1 / 2 : ℝ) * L / (2 * (ℓ : ℝ)) ≤ 0)]
  have hfac : 2 * (ℓ : ℝ) * (1 + Real.exp (s.re * L / (2 * (ℓ : ℝ)))) / (‖s‖ * L) ≤
      (4 * (ℓ : ℝ) / L) * ‖s‖⁻¹ :=
    (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hle2 (by positivity : (0 : ℝ) ≤ 2 * (ℓ : ℝ)))
      (by positivity)).trans_eq (by field_simp [hsnorm.ne', hLpos.ne']; ring)
  have hle := norm_bilatLaplace_linnikWeight_neg_mul_le (ℓ := ℓ) (by omega) hLpos hs0
  rw [show Real.exp (s.re * L / 2) = x ^ (-(1 / 4 : ℝ)) by
    rw [hsre, Real.rpow_def_of_pos hxpos]; congr 1; ring] at hle
  rw [mul_assoc]
  exact hle.trans <| (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hfac ℓ)
    (Real.rpow_nonneg hxpos.le _)).trans_eq <| by
      rw [mul_pow, inv_pow, Real.rpow_neg hsnorm.le, Real.rpow_natCast]

end TauCeti.LFunctions
