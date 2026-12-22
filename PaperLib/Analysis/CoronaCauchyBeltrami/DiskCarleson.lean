module

public import PaperLib.Analysis.CoronaCauchyBeltrami.TreilReduction
public import PaperLib.Analysis.HarmonicAnalysis.CarlesonMeasure
public import Mathlib.Analysis.Calculus.DiffContOnCl
public import Mathlib.Analysis.Complex.Poisson

import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.Analysis.Complex.BranchLogRoot
import TauCeti.Analysis.Complex.Poisson.Basic
import TauCeti.MeasureTheory.Integral.Circle.Haar

/-!
# Disk Carleson Measures and Carleson $H^2$ / $H^1$ Embeddings

This module builds the disk Carleson measure framework and $H^2$ / $H^1$ Carleson embedding
inequalities needed for Treil's stable-rank theorem:

* `Complex.isDoublingMeasureWith_unitAddCircle`: global doubling (`D = 2`) of Lebesgue measure on
  `UnitAddCircle`.
* `Complex.diskAngle`, `Complex.diskToUpper`, `Complex.diskCarlesonBox`,
  `Complex.IsDiskCarlesonWith`, `Complex.diskEnergyKernel`,
  `Complex.isDiskCarlesonWith_of_poissonEnergy`: disk Carleson measures and the Poisson-energy
  criterion.
* `Complex.lintegral_poissonKernel_mul_le_uncenteredMaximalFunction`,
  `Complex.lintegral_sq_le_carleson_h2`, `Complex.lintegral_norm_le_carleson_h1`: dyadic-shell
  Poisson majorization and the disk Carleson $H^2$ and $H^1$ embedding inequalities.
-/

public section

open Complex Filter MeasureTheory Metric Set TauCeti
open scoped ENNReal NNReal Topology

namespace Complex

/-! ### 1. Doubling Geometry of `UnitAddCircle` and Disk Carleson Measures -/

section DiskCarlesonDefs

/-- Lebesgue measure on `UnitAddCircle` is globally doubling with constant `2`. -/
theorem isDoublingMeasureWith_unitAddCircle :
    IsDoublingMeasureWith 2 (volume : Measure UnitAddCircle) := by
  intro x r _
  rw [AddCircle.volume_closedBall, AddCircle.volume_closedBall,
    show ((2 : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
    ← ENNReal.ofReal_mul zero_le_two]
  apply ENNReal.ofReal_le_ofReal
  rw [mul_min_of_nonneg _ _ (zero_le_two : (0 : ℝ) ≤ 2)]
  exact min_le_min (by norm_num) (by linarith)

theorem volume_ball_unitAddCircle_le (x : UnitAddCircle) {r : ℝ} :
    volume (ball x r) ≤ ENNReal.ofReal (2 * r) := by
  calc volume (ball x r)
      ≤ volume (closedBall x r) := measure_mono ball_subset_closedBall
    _ = ENNReal.ofReal (min 1 (2 * r)) := AddCircle.volume_closedBall (T := (1 : ℝ)) r
    _ ≤ ENNReal.ofReal (2 * r) := ENNReal.ofReal_le_ofReal (min_le_right _ _)

theorem volume_ball_unitAddCircle_ge (x : UnitAddCircle) {r : ℝ} (hr : 0 < r) :
    ENNReal.ofReal (min 1 r) ≤ volume (ball x r) := by
  calc ENNReal.ofReal (min 1 r)
      = ENNReal.ofReal (min 1 (2 * (r / 2))) := by ring_nf
    _ = volume (closedBall x (r / 2)) := (AddCircle.volume_closedBall (T := (1 : ℝ)) (r / 2)).symm
    _ ≤ volume (ball x r) := measure_mono (closedBall_subset_ball (by linarith))

theorem ball_unitAddCircle_eq_univ (x : UnitAddCircle) {r : ℝ} (hr : 1 / 2 < r) :
    ball x r = univ := by
  ext y
  simp only [mem_ball, mem_univ, iff_true]
  obtain ⟨u, hu⟩ := QuotientAddGroup.mk_surjective (y - x)
  rw [dist_eq_norm, ← hu, AddCircle.norm_eq]
  have h1 : |u - round u| ≤ 1 / 2 := by simpa [one_div] using abs_sub_round u
  simpa using h1.trans_lt hr

/-- Normalized boundary angle in `UnitAddCircle = ℝ / ℤ` associated to `z : ℂ`. -/
@[expose] noncomputable def diskAngle (z : ℂ) : UnitAddCircle :=
  ((Complex.arg z / (2 * Real.pi) : ℝ) : UnitAddCircle)

/-- Measurable map sending `ball (0 : ℂ) 1` into the open upper half-space
`UnitAddCircle × (0, ∞)` via `z ↦ (diskAngle z, (1 - ‖z‖) / 2)`. -/
@[expose] noncomputable def diskToUpper (z : ℂ) : UnitAddCircle × ℝ :=
  (diskAngle z, (1 - ‖z‖) / 2)

theorem measurable_diskAngle : Measurable diskAngle :=
  AddCircle.measurable_mk'.comp (Complex.measurable_arg.div_const _)

theorem measurable_diskToUpper : Measurable diskToUpper :=
  measurable_diskAngle.prodMk ((measurable_const.sub measurable_norm).div_const _)

theorem norm_mul_toCircle_diskAngle (z : ℂ) :
    (‖z‖ : ℂ) * (AddCircle.toCircle (diskAngle z) : ℂ) = z := by
  dsimp only [diskAngle]
  rw [AddCircle.toCircle_apply_mk, div_one, Circle.coe_exp]
  have h : 2 * Real.pi * (Complex.arg z / (2 * Real.pi)) = Complex.arg z := by
    field_simp [Real.pi_ne_zero]
  rw [h]
  exact Complex.norm_mul_exp_arg_mul_I z

@[simp]
theorem diskAngle_ofReal_mul_toCircle {r : ℝ} (hr : 0 < r) (t : UnitAddCircle) :
    diskAngle ((r : ℂ) * (AddCircle.toCircle t : ℂ)) = t := by
  set z : ℂ := (r : ℂ) * (AddCircle.toCircle t : ℂ)
  have hnorm : ‖z‖ = r := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le, Circle.norm_coe, mul_one]
  have hz_eq := norm_mul_toCircle_diskAngle z
  rw [hnorm] at hz_eq
  have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hcoe : (AddCircle.toCircle (diskAngle z) : ℂ) = (AddCircle.toCircle t : ℂ) :=
    mul_left_cancel₀ hr_ne hz_eq
  exact AddCircle.injective_toCircle (T := (1 : ℝ)) one_ne_zero (Subtype.ext hcoe)

/-- Polar Carleson tent in `ball (0 : ℂ) 1` matching `diskToUpper ⁻¹' carlesonTent t h`. -/
@[expose] def diskCarlesonBox (t : UnitAddCircle) (h : ℝ) : Set ℂ :=
  {z ∈ ball (0 : ℂ) 1 | dist (diskAngle z) t < h ∧ 1 - ‖z‖ < 2 * h}

theorem preimage_carlesonTent_diskToUpper (t : UnitAddCircle) {h : ℝ} (_hh : 0 < h) :
    diskToUpper ⁻¹' carlesonTent t h = diskCarlesonBox t h := by
  ext z
  simp only [mem_preimage, mem_carlesonTent_iff, diskToUpper, diskCarlesonBox, mem_ofPred_eq,
    mem_ball_zero_iff]
  constructor
  · rintro ⟨hd, h0, h1⟩
    exact ⟨by linarith, hd, by linarith⟩
  · rintro ⟨hz, hd, h1⟩
    exact ⟨hd, by linarith, by linarith⟩

theorem measurableSet_diskCarlesonBox (t : UnitAddCircle) {h : ℝ} (hh : 0 < h) :
    MeasurableSet (diskCarlesonBox t h) := by
  rw [← preimage_carlesonTent_diskToUpper t hh]
  exact measurable_diskToUpper (measurableSet_carlesonTent t h)

/-- A measure `ν` on `ℂ` is a *disk Carleson measure with constant `K`* if
`ν (diskCarlesonBox t h) ≤ K * volume (ball t h)` for every `t : UnitAddCircle` and `h > 0`. -/
@[expose] def IsDiskCarlesonWith (K : ℝ≥0) (ν : Measure ℂ) : Prop :=
  ∀ (t : UnitAddCircle) {h : ℝ}, 0 < h →
    ν (diskCarlesonBox t h) ≤ K * volume (ball t h)

theorem isDiskCarlesonWith_iff {K : ℝ≥0} {ν : Measure ℂ} :
    IsDiskCarlesonWith K ν ↔
      ∀ (t : UnitAddCircle) {h : ℝ}, 0 < h →
        ν (diskCarlesonBox t h) ≤ K * volume (ball t h) := Iff.rfl

theorem IsDiskCarlesonWith.mono {K₁ K₂ : ℝ≥0} {ν : Measure ℂ}
    (h : IsDiskCarlesonWith K₁ ν) (hK : K₁ ≤ K₂) : IsDiskCarlesonWith K₂ ν :=
  fun t _ hh ↦ (h t hh).trans (mul_le_mul_left (ENNReal.coe_le_coe.mpr hK) _)

theorem isDiskCarlesonWith_zero (K : ℝ≥0) : IsDiskCarlesonWith K (0 : Measure ℂ) :=
  fun _ _ _ ↦ by simp

theorem IsDiskCarlesonWith.of_le {K : ℝ≥0} {ν₁ ν₂ : Measure ℂ}
    (h : IsDiskCarlesonWith K ν₂) (hle : ν₁ ≤ ν₂) : IsDiskCarlesonWith K ν₁ :=
  fun t _ hh ↦ (hle _).trans (h t hh)

theorem IsDiskCarlesonWith.add {K₁ K₂ : ℝ≥0} {ν₁ ν₂ : Measure ℂ}
    (h₁ : IsDiskCarlesonWith K₁ ν₁) (h₂ : IsDiskCarlesonWith K₂ ν₂) :
    IsDiskCarlesonWith (K₁ + K₂) (ν₁ + ν₂) := by
  intro t h hh
  rw [add_apply, ENNReal.coe_add, add_mul]
  exact add_le_add (h₁ t hh) (h₂ t hh)

theorem IsDiskCarlesonWith.smul {c K : ℝ≥0} {ν : Measure ℂ}
    (h : IsDiskCarlesonWith K ν) : IsDiskCarlesonWith (c * K) ((c : ℝ≥0∞) • ν) := by
  intro t h_pos hh
  rw [smul_apply, smul_eq_mul, ENNReal.coe_mul, mul_assoc]
  exact mul_le_mul_right (h t hh) _

theorem IsDiskCarlesonWith.to_upper {K : ℝ≥0} {ν : Measure ℂ}
    (hν : IsDiskCarlesonWith K ν) :
    IsCarlesonMeasureWith K (volume : Measure UnitAddCircle)
      (Measure.map diskToUpper (ν.restrict (ball (0 : ℂ) 1))) := by
  refine ⟨?_, fun t r hr ↦ ?_⟩
  · rw [Measure.map_apply measurable_diskToUpper (MeasurableSet.univ.prod measurableSet_Iic),
      Measure.restrict_apply (measurable_diskToUpper (MeasurableSet.univ.prod measurableSet_Iic))]
    have hempty : diskToUpper ⁻¹' (univ ×ˢ Iic (0 : ℝ)) ∩ ball (0 : ℂ) 1 = ∅ := by
      ext z
      simp only [mem_inter_iff, mem_preimage, mem_prod, mem_univ, true_and, mem_Iic,
        mem_ball_zero_iff, mem_empty_iff_false, iff_false, not_and, diskToUpper]
      intro h1 h2
      linarith
    rw [hempty, measure_empty]
  · rw [Measure.map_apply measurable_diskToUpper (measurableSet_carlesonTent t r),
      Measure.restrict_apply (measurable_diskToUpper (measurableSet_carlesonTent t r)),
      preimage_carlesonTent_diskToUpper t hr]
    have hsub : diskCarlesonBox t r ∩ ball (0 : ℂ) 1 = diskCarlesonBox t r :=
      inter_eq_left.mpr fun _ hz ↦ hz.1
    rw [hsub]
    exact hν t hr

theorem isDiskCarlesonWith_iff_to_upper {K : ℝ≥0} {ν : Measure ℂ} :
    IsDiskCarlesonWith K ν ↔
      IsCarlesonMeasureWith K (volume : Measure UnitAddCircle)
        (Measure.map diskToUpper (ν.restrict (ball (0 : ℂ) 1))) := by
  refine ⟨IsDiskCarlesonWith.to_upper, fun h t r hr ↦ ?_⟩
  have htent := h.2 t hr
  have hsub : diskCarlesonBox t r ∩ ball (0 : ℂ) 1 = diskCarlesonBox t r :=
    inter_eq_left.mpr fun _ hz ↦ hz.1
  rw [Measure.map_apply measurable_diskToUpper (measurableSet_carlesonTent t r),
    Measure.restrict_apply (measurable_diskToUpper (measurableSet_carlesonTent t r)),
    preimage_carlesonTent_diskToUpper t hr, hsub] at htent
  exact htent

/-- The disk Poisson-energy kernel `(1 - |w|²) / |1 - conj w * z|²`. -/
@[expose] noncomputable def diskEnergyKernel (w z : ℂ) : ℝ :=
  (1 - ‖w‖ ^ 2) / ‖1 - starRingEnd ℂ w * z‖ ^ 2

lemma diskCarlesonBox_def (t : UnitAddCircle) (h : ℝ) :
    diskCarlesonBox t h =
      {z ∈ ball (0 : ℂ) 1 | dist (diskAngle z) t < h ∧ 1 - ‖z‖ < 2 * h} := rfl

lemma diskEnergyKernel_def (w z : ℂ) :
    diskEnergyKernel w z = (1 - ‖w‖ ^ 2) / ‖1 - starRingEnd ℂ w * z‖ ^ 2 := rfl

@[simp] lemma diskEnergyKernel_zero_left (z : ℂ) : diskEnergyKernel 0 z = 1 := by
  simp [diskEnergyKernel]

theorem diskEnergyKernel_nonneg {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) (z : ℂ) :
    0 ≤ diskEnergyKernel w z := by
  have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
  have h1 : 0 ≤ 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
  exact div_nonneg h1 (sq_nonneg _)

/-- **Poisson-energy criterion for disk Carleson measures**: if
`∫⁻ z in ball 0 1, ofReal (diskEnergyKernel w z) ∂ν ≤ K` for every `w ∈ ball 0 1`, then
`ν` is a disk Carleson measure with constant `100 * K`. -/
theorem isDiskCarlesonWith_of_poissonEnergy {K : ℝ≥0} {ν : Measure ℂ}
    (hE : ∀ w ∈ ball (0 : ℂ) 1,
      ∫⁻ z in ball (0 : ℂ) 1, ENNReal.ofReal (diskEnergyKernel w z) ∂ν ≤ K) :
    IsDiskCarlesonWith (100 * K) ν := by
  intro t h hh
  by_cases hbig : 1 / 4 ≤ h
  · have hbox : diskCarlesonBox t h ⊆ ball (0 : ℂ) 1 := fun _ hz ↦ hz.1
    have h0 : ν (ball (0 : ℂ) 1) ≤ K := by
      have hE0 := hE 0 (mem_ball_self zero_lt_one)
      simpa [diskEnergyKernel] using hE0
    have hvol : ENNReal.ofReal (1 / 4) ≤ volume (ball t h) := by
      refine (ENNReal.ofReal_le_ofReal ?_).trans (volume_ball_unitAddCircle_ge t hh)
      exact le_min (by norm_num) hbig
    have h100 : (1 : ℝ≥0∞) ≤ (100 : ℝ≥0∞) * ENNReal.ofReal (1 / 4) := by
      rw [show (100 : ℝ≥0∞) = ENNReal.ofReal 100 by norm_num,
        ← ENNReal.ofReal_mul (by norm_num), show (100 : ℝ) * (1 / 4) = 25 by norm_num]
      exact ENNReal.one_le_ofReal.mpr (by norm_num)
    calc ν (diskCarlesonBox t h)
        ≤ ν (ball (0 : ℂ) 1) := measure_mono hbox
      _ ≤ K := h0
      _ = (K : ℝ≥0∞) * 1 := (mul_one _).symm
      _ ≤ (K : ℝ≥0∞) * ((100 : ℝ≥0∞) * ENNReal.ofReal (1 / 4)) :=
          mul_le_mul_right h100 _
      _ ≤ (K : ℝ≥0∞) * ((100 : ℝ≥0∞) * volume (ball t h)) :=
          mul_le_mul_right (mul_le_mul_right hvol _) _
      _ = ((100 * K : ℝ≥0) : ℝ≥0∞) * volume (ball t h) := by
          rw [ENNReal.coe_mul, ENNReal.coe_ofNat]; ring
  · push Not at hbig
    let w : ℂ := ((1 - h : ℝ) : ℂ) * (AddCircle.toCircle t : ℂ)
    have hw_norm : ‖w‖ = 1 - h := by
      dsimp only [w]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith), Circle.norm_coe, mul_one]
    have hw_mem : w ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, hw_norm]; linarith
    have hlow : ∀ z ∈ diskCarlesonBox t h,
        ENNReal.ofReal (1 / (100 * h)) ≤ ENNReal.ofReal (diskEnergyKernel w z) := by
      intro z hz
      apply ENNReal.ofReal_le_ofReal
      have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz.1
      have hnum : h ≤ 1 - ‖w‖ ^ 2 := by rw [hw_norm]; nlinarith
      have hden_le : ‖1 - starRingEnd ℂ w * z‖ ≤ 10 * h := by
        have hdecomp : 1 - starRingEnd ℂ w * z =
            ((1 - (1 - h) * ‖z‖ : ℝ) : ℂ) +
              ((1 - h) * ‖z‖ : ℝ) •
                (1 - (AddCircle.toCircle (diskAngle z - t) : ℂ)) := by
          have hw_conj : starRingEnd ℂ w =
              ((1 - h : ℝ) : ℂ) * (AddCircle.toCircle (-t) : ℂ) := by
            dsimp only [w]
            rw [map_mul, Complex.conj_ofReal, AddCircle.toCircle_neg, Circle.coe_inv_eq_conj]
          have hz_eq : z = (‖z‖ : ℂ) * (AddCircle.toCircle (diskAngle z) : ℂ) :=
            (norm_mul_toCircle_diskAngle z).symm
          have hprod : (AddCircle.toCircle (-t) : ℂ) *
              (AddCircle.toCircle (diskAngle z) : ℂ) =
              (AddCircle.toCircle (diskAngle z - t) : ℂ) := by
            rw [← Circle.coe_mul, ← AddCircle.toCircle_add, neg_add_eq_sub]
          conv_lhs => rw [hw_conj, hz_eq]
          simp only [Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_one,
            Complex.ofReal_mul]
          calc 1 - ((1 - (h : ℂ)) * (AddCircle.toCircle (-t) : ℂ)) *
                  ((‖z‖ : ℂ) * (AddCircle.toCircle (diskAngle z) : ℂ))
              = 1 - ((1 - (h : ℂ)) * (‖z‖ : ℂ)) *
                  ((AddCircle.toCircle (-t) : ℂ) * (AddCircle.toCircle (diskAngle z) : ℂ)) := by
                ring
            _ = 1 - ((1 - (h : ℂ)) * (‖z‖ : ℂ)) *
                  (AddCircle.toCircle (diskAngle z - t) : ℂ) := by rw [hprod]
            _ = (1 - (1 - (h : ℂ)) * (‖z‖ : ℂ)) +
                  (1 - (h : ℂ)) * (‖z‖ : ℂ) *
                    (1 - (AddCircle.toCircle (diskAngle z - t) : ℂ)) := by ring
        have hpart1 : ‖((1 - (1 - h) * ‖z‖ : ℝ) : ℂ)‖ ≤ 3 * h := by
          rw [Complex.norm_real, Real.norm_of_nonneg (by nlinarith [norm_nonneg z])]
          nlinarith [hz.2.2, norm_nonneg z]
        have hpart2 :
            ‖1 - (AddCircle.toCircle (diskAngle z - t) : ℂ)‖ ≤ 2 * Real.pi * h := by
          obtain ⟨u, hu⟩ := QuotientAddGroup.mk_surjective (diskAngle z - t)
          let v : ℝ := u - round u
          have hv_coe : (v : UnitAddCircle) = diskAngle z - t := by
            rw [← hu]
            change ((u - (round u : ℝ) : ℝ) : UnitAddCircle) = (u : UnitAddCircle)
            rw [QuotientAddGroup.mk_sub, show ((round u : ℝ) : UnitAddCircle) = 0 by
              rw [show (round u : ℝ) = round u • (1 : ℝ) by simp, QuotientAddGroup.mk_zsmul,
                AddCircle.coe_period, smul_zero], sub_zero]
          have hv_abs : |v| = dist (diskAngle z) t := by
            rw [dist_eq_norm, ← hu, AddCircle.norm_eq]; simp [v]
          rw [← hv_coe, AddCircle.toCircle_apply_mk, div_one, Circle.coe_exp, norm_sub_rev]
          have hexp :
              ‖Complex.exp ((2 * Real.pi * v : ℝ) * I) - 1‖ ≤ |2 * Real.pi * v| := by
            have hsq : ‖Complex.exp ((2 * Real.pi * v : ℝ) * I) - 1‖ ^ 2 ≤
                |2 * Real.pi * v| ^ 2 := by
              rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq_abs]
              simp only [Complex.sub_re, Complex.sub_im, Complex.exp_ofReal_mul_I_re,
                Complex.exp_ofReal_mul_I_im, Complex.one_re, Complex.one_im, sub_zero]
              have h2 := Real.cos_two_mul' (Real.pi * v)
              rw [show 2 * (Real.pi * v) = 2 * Real.pi * v by ring] at h2
              have hsin := Real.abs_sin_le_abs (x := Real.pi * v)
              have hsin2 : Real.sin (Real.pi * v) ^ 2 ≤ (Real.pi * v) ^ 2 := by
                rw [← sq_abs (Real.sin _), ← sq_abs (Real.pi * v)]
                nlinarith [abs_nonneg (Real.sin (Real.pi * v))]
              nlinarith [Real.cos_sq_add_sin_sq (2 * Real.pi * v),
                Real.cos_sq_add_sin_sq (Real.pi * v), h2]
            nlinarith [norm_nonneg (Complex.exp ((2 * Real.pi * v : ℝ) * I) - 1),
              abs_nonneg (2 * Real.pi * v)]
          calc ‖Complex.exp ((2 * Real.pi * v : ℝ) * I) - 1‖
              ≤ |2 * Real.pi * v| := hexp
            _ = 2 * Real.pi * |v| := by
                rw [abs_mul, abs_of_pos (by positivity)]
            _ = 2 * Real.pi * dist (diskAngle z) t := by rw [hv_abs]
            _ ≤ 2 * Real.pi * h := by gcongr; exact hz.2.1.le
        rw [hdecomp]
        have htri := norm_add_le ((1 - (1 - h) * ‖z‖ : ℝ) : ℂ)
          (((1 - h) * ‖z‖ : ℝ) • (1 - (AddCircle.toCircle (diskAngle z - t) : ℂ)))
        rw [norm_smul, Real.norm_of_nonneg (by nlinarith [norm_nonneg z])] at htri
        have hcoeff : (1 - h) * ‖z‖ ≤ 1 := by nlinarith [norm_nonneg z]
        have hpi : Real.pi < 3.5 := lt_trans Real.pi_lt_d2 (by norm_num)
        nlinarith [norm_nonneg (1 - (AddCircle.toCircle (diskAngle z - t) : ℂ))]
      have hden_pos : 0 < ‖1 - starRingEnd ℂ w * z‖ ^ 2 := by
        have hne := TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one hz1.le
          (mem_ball_zero_iff.mp hw_mem)
        exact sq_pos_of_pos (norm_pos_iff.mpr hne)
      rw [diskEnergyKernel]
      calc 1 / (100 * h) = h / (10 * h) ^ 2 := by field_simp [hh.ne']; ring
        _ ≤ (1 - ‖w‖ ^ 2) / ‖1 - starRingEnd ℂ w * z‖ ^ 2 :=
            div_le_div₀ (by linarith) hnum hden_pos
              (by nlinarith [norm_nonneg (1 - starRingEnd ℂ w * z)])
    have hmeas_box : MeasurableSet (diskCarlesonBox t h) := by
      rw [← preimage_carlesonTent_diskToUpper t hh]
      exact measurable_diskToUpper (measurableSet_carlesonTent t h)
    have hmul_le : ENNReal.ofReal (1 / (100 * h)) * ν (diskCarlesonBox t h) ≤ K := by
      calc ENNReal.ofReal (1 / (100 * h)) * ν (diskCarlesonBox t h)
          = ∫⁻ _ in diskCarlesonBox t h, ENNReal.ofReal (1 / (100 * h)) ∂ν := by
            rw [setLIntegral_const]
        _ ≤ ∫⁻ z in diskCarlesonBox t h, ENNReal.ofReal (diskEnergyKernel w z) ∂ν :=
            setLIntegral_mono' hmeas_box hlow
        _ ≤ ∫⁻ z in ball (0 : ℂ) 1, ENNReal.ofReal (diskEnergyKernel w z) ∂ν :=
            lintegral_mono_set (fun _ hz ↦ hz.1)
        _ ≤ K := hE w hw_mem
    have hvol : ENNReal.ofReal h ≤ volume (ball t h) := by
      refine (ENNReal.ofReal_le_ofReal ?_).trans (volume_ball_unitAddCircle_ge t hh)
      exact le_min (by linarith) le_rfl
    have h100h : ENNReal.ofReal (100 * h) * ENNReal.ofReal (1 / (100 * h)) = 1 := by
      rw [← ENNReal.ofReal_mul (by positivity), mul_one_div_cancel (by positivity),
        ENNReal.ofReal_one]
    calc ν (diskCarlesonBox t h)
        = (ENNReal.ofReal (100 * h) * ENNReal.ofReal (1 / (100 * h))) *
            ν (diskCarlesonBox t h) := by rw [h100h, one_mul]
      _ = ENNReal.ofReal (100 * h) *
            (ENNReal.ofReal (1 / (100 * h)) * ν (diskCarlesonBox t h)) := by rw [mul_assoc]
      _ ≤ ENNReal.ofReal (100 * h) * K := mul_le_mul_right hmul_le _
      _ = ((100 * K : ℝ≥0) : ℝ≥0∞) * ENNReal.ofReal h := by
          rw [ENNReal.ofReal_mul (by norm_num), ENNReal.coe_mul,
            show ((100 : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal 100 by norm_num]; ring
      _ ≤ ((100 * K : ℝ≥0) : ℝ≥0∞) * volume (ball t h) := mul_le_mul_right hvol _

end DiskCarlesonDefs

/-! ### 2. Poisson Kernel Dyadic Majorization and Disk Carleson $H^2$ / $H^1$ Embeddings -/

section CarlesonEmbeddings

theorem poissonKernel_unit_le_disk {r : ℝ} (hr0 : 1 / 2 ≤ r) (hr1 : r < 1)
    (t s : UnitAddCircle) :
    poissonKernel 0 ((r : ℂ) * (AddCircle.toCircle t : ℂ)) (AddCircle.toCircle s : ℂ) ≤
      2 * (1 - r) / ((1 - r) ^ 2 + dist s t ^ 2) := by
  let h : ℝ := 1 - r
  have hh_pos : 0 < h := sub_pos.mpr hr1
  have hr_pos : 0 < r := by linarith
  have hnum : ‖(AddCircle.toCircle s : ℂ) - 0‖ ^ 2 -
      ‖(r : ℂ) * (AddCircle.toCircle t : ℂ) - 0‖ ^ 2 = (1 + r) * h := by
    rw [sub_zero, sub_zero, Circle.norm_coe, one_pow, norm_mul, Circle.norm_coe, mul_one,
      Complex.norm_of_nonneg hr_pos.le]; dsimp [h]; ring
  obtain ⟨u, hu⟩ := QuotientAddGroup.mk_surjective (s - t)
  let v : ℝ := u - round u
  have hv_coe : (v : UnitAddCircle) = s - t := by
    rw [← hu]
    change ((u - (round u : ℝ) : ℝ) : UnitAddCircle) = (u : UnitAddCircle)
    rw [QuotientAddGroup.mk_sub, show ((round u : ℝ) : UnitAddCircle) = 0 by
      rw [show (round u : ℝ) = round u • (1 : ℝ) by simp, QuotientAddGroup.mk_zsmul,
        AddCircle.coe_period, smul_zero], sub_zero]
  have hv_abs : |v| = dist s t := by rw [dist_eq_norm, ← hu, AddCircle.norm_eq]; simp [v]
  have hsin_ge : 2 * |v| ≤ |Real.sin (Real.pi * v)| := by
    have h1 := Real.mul_le_sin (x := Real.pi * |v|) (by positivity)
      (by nlinarith [Real.pi_pos, abs_sub_round u])
    rw [show 2 / Real.pi * (Real.pi * |v|) = 2 * |v| by field_simp [Real.pi_ne_zero]] at h1
    rcases le_or_gt 0 v with hv0 | hv0
    · rw [abs_of_nonneg hv0] at h1 ⊢; exact h1.trans (le_abs_self _)
    · rw [abs_of_neg hv0] at h1 ⊢
      rw [show Real.pi * -v = -(Real.pi * v) by ring, Real.sin_neg] at h1
      linarith [neg_le_abs (Real.sin (Real.pi * v))]
  have hden_eq : ‖(AddCircle.toCircle s : ℂ) - 0 -
      ((r : ℂ) * (AddCircle.toCircle t : ℂ) - 0)‖ ^ 2 =
      h ^ 2 + 4 * r * Real.sin (Real.pi * v) ^ 2 := by
    rw [sub_zero, sub_zero, show (AddCircle.toCircle s : ℂ) -
        (r : ℂ) * (AddCircle.toCircle t : ℂ) =
        (AddCircle.toCircle t : ℂ) * ((AddCircle.toCircle (s - t) : ℂ) - (r : ℂ)) by
      rw [mul_sub, ← Circle.coe_mul, ← AddCircle.toCircle_add, add_sub_cancel,
        mul_comm (AddCircle.toCircle t : ℂ)],
      norm_mul, Circle.norm_coe, one_mul, ← hv_coe, AddCircle.toCircle_apply_mk, div_one,
      Circle.coe_exp, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im, Complex.ofReal_re, Complex.ofReal_im, sub_zero]
    have h2 := Real.cos_two_mul' (Real.pi * v)
    rw [show 2 * (Real.pi * v) = 2 * Real.pi * v by ring] at h2
    dsimp [h]
    nlinarith [Real.cos_sq_add_sin_sq (2 * Real.pi * v),
      Real.cos_sq_add_sin_sq (Real.pi * v), h2]
  have hsq : 4 * dist s t ^ 2 ≤ Real.sin (Real.pi * v) ^ 2 := by
    rw [← hv_abs, ← sq_abs (Real.sin (Real.pi * v))]; nlinarith [hsin_ge, abs_nonneg v]
  rw [poissonKernel_def, hnum, hden_eq]
  exact div_le_div₀ (by positivity) (by nlinarith) (by positivity) (by nlinarith)

private lemma setLIntegral_ball_dyadic_le {φ : UnitAddCircle → ℝ≥0∞} (x : UnitAddCircle)
    {r₀ : ℝ} (hr₀ : 0 < r₀) (N : ℕ) :
    ∫⁻ s in ball x ((2 : ℝ) ^ (N + 1) * r₀), φ s ≤
      (∫⁻ s in ball x r₀, φ s) +
        ∑ k ∈ Finset.range (N + 1),
          ∫⁻ s in ball x ((2 : ℝ) ^ (k + 1) * r₀) \
            ball x ((2 : ℝ) ^ k * r₀), φ s := by
  induction N with
  | zero =>
    rw [Finset.sum_range_one, pow_zero, one_mul, pow_one]
    have hunion : ball x (2 * r₀) = ball x r₀ ∪ (ball x (2 * r₀) \ ball x r₀) :=
      (union_sdiff_cancel (ball_subset_ball (by linarith))).symm
    conv_lhs => rw [hunion]
    exact lintegral_union_le _ _ _
  | succ n ih =>
    rw [Finset.sum_range_succ, ← add_assoc]
    have hunion : ball x ((2 : ℝ) ^ (n + 2) * r₀) =
        ball x ((2 : ℝ) ^ (n + 1) * r₀) ∪
          (ball x ((2 : ℝ) ^ (n + 2) * r₀) \ ball x ((2 : ℝ) ^ (n + 1) * r₀)) :=
      (union_sdiff_cancel (ball_subset_ball (by
        rw [pow_succ (2 : ℝ) (n + 1)]
        nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (n + 1)]))).symm
    conv_lhs => rw [hunion]
    exact (lintegral_union_le _ _ _).trans (add_le_add ih le_rfl)

private lemma setLIntegral_le_mul_uncenteredMaximalFunction (g : UnitAddCircle → ℝ≥0∞)
    (x : UnitAddCircle) {R : ℝ} (hR : 0 < R) :
    ∫⁻ s in ball x R, g s ≤
      ENNReal.ofReal (2 * R) * TauCeti.uncenteredMaximalFunction volume g x := by
  have hx : x ∈ ball x R := mem_ball_self hR
  have havg := TauCeti.setLAverage_le_uncenteredMaximalFunction (μ := volume) g hx
  have hvol_pos : volume (ball x R) ≠ 0 := by
    have hge := volume_ball_unitAddCircle_ge x hR
    have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal (min 1 R) :=
      ENNReal.ofReal_pos.mpr (lt_min zero_lt_one hR)
    exact (hpos.trans_le hge).ne'
  have hvol_ne_top : volume (ball x R) ≠ ∞ := measure_ne_top volume _
  have hmul : ∫⁻ s in ball x R, g s =
      volume (ball x R) * ⨍⁻ s in ball x R, g s ∂volume := by
    rw [setLAverage_eq, ENNReal.mul_div_cancel hvol_pos hvol_ne_top]
  rw [hmul]
  exact mul_le_mul' (volume_ball_unitAddCircle_le x) havg

/-- **Dyadic-shell nontangential Poisson majorization**: for every
`g : UnitAddCircle → ℝ≥0∞`, `z ∈ ball (0 : ℂ) 1`, and `x : UnitAddCircle` with
`dist x (diskAngle z) < (1 - ‖z‖) / 2`, the Poisson integral of `g` at `z` is
bounded by `80 * M^u g(x)`. -/
theorem lintegral_poissonKernel_mul_le_uncenteredMaximalFunction (g : UnitAddCircle → ℝ≥0∞)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) {x : UnitAddCircle}
    (hx : dist x (diskAngle z) < (1 - ‖z‖) / 2) :
    ∫⁻ s : UnitAddCircle,
        ENNReal.ofReal (poissonKernel 0 z (AddCircle.toCircle s : ℂ)) * g s ≤
      80 * TauCeti.uncenteredMaximalFunction volume g x := by
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  by_cases hr : ‖z‖ < 1 / 2
  · have hK_le : ∀ s : UnitAddCircle,
        ENNReal.ofReal (poissonKernel 0 z (AddCircle.toCircle s : ℂ)) ≤ 4 := fun s ↦ by
      rw [show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num]
      apply ENNReal.ofReal_le_ofReal
      rw [poissonKernel_def, sub_zero, sub_zero, Circle.norm_coe, one_pow]
      have hden : 1 / 2 ≤ ‖(AddCircle.toCircle s : ℂ) - z‖ := by
        have htri := norm_sub_norm_le (AddCircle.toCircle s : ℂ) z
        rw [Circle.norm_coe] at htri; linarith
      calc (1 - ‖z‖ ^ 2) / ‖(AddCircle.toCircle s : ℂ) - z‖ ^ 2
          ≤ 1 / (1 / 2) ^ 2 :=
            div_le_div₀ zero_le_one (by nlinarith [norm_nonneg z]) (by norm_num)
              (by nlinarith)
        _ = 4 := by norm_num
    have huniv : ball x 1 = univ := ball_unitAddCircle_eq_univ x (by norm_num)
    calc ∫⁻ s : UnitAddCircle,
            ENNReal.ofReal (poissonKernel 0 z (AddCircle.toCircle s : ℂ)) * g s
        ≤ ∫⁻ s : UnitAddCircle, 4 * g s :=
          lintegral_mono fun s ↦ mul_le_mul_left (hK_le s) _
      _ = 4 * ∫⁻ s in ball x 1, g s := by
          rw [huniv, Measure.restrict_univ, lintegral_const_mul' _ _ (by simp)]
      _ ≤ 4 * (ENNReal.ofReal (2 * 1) * TauCeti.uncenteredMaximalFunction volume g x) :=
          mul_le_mul_right (setLIntegral_le_mul_uncenteredMaximalFunction g x zero_lt_one) _
      _ ≤ 80 * TauCeti.uncenteredMaximalFunction volume g x := by
          rw [← mul_assoc]
          exact mul_le_mul_left (by
            rw [show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num,
              show (80 : ℝ≥0∞) = ENNReal.ofReal 80 by norm_num,
              ← ENNReal.ofReal_mul (by norm_num)]
            exact ENNReal.ofReal_le_ofReal (by norm_num)) _
  · push Not at hr
    let t : UnitAddCircle := diskAngle z
    let h : ℝ := (1 - ‖z‖) / 2
    have hh : 0 < h := by dsimp [h]; linarith
    have hx' : dist x t < h := hx
    have hz_eq : z = (‖z‖ : ℂ) * (AddCircle.toCircle t : ℂ) :=
      (norm_mul_toCircle_diskAngle z).symm
    have hK_pt : ∀ s : UnitAddCircle,
        poissonKernel 0 z (AddCircle.toCircle s : ℂ) ≤ 4 * h / (h ^ 2 + dist s t ^ 2) := by
      intro s
      rw [hz_eq]
      have h1 := poissonKernel_unit_le_disk hr hz1 t s
      have h2 : 1 - ‖z‖ = 2 * h := by dsimp [h]; ring
      rw [h2] at h1
      exact h1.trans (div_le_div₀ (by positivity) (by linarith) (by positivity) (by nlinarith))
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / (2 * h))
    have hpow_ge : 1 < (2 : ℝ) ^ (N + 1) * (2 * h) := by
      have h2N : (N : ℝ) < (2 : ℝ) ^ (N + 1) := by
        have hlt : N < 2 ^ N := Nat.lt_two_pow_self
        have hle : 2 ^ N ≤ 2 ^ (N + 1) := Nat.pow_le_pow_right (by norm_num) (Nat.le_succ N)
        exact_mod_cast hlt.trans_le hle
      have hlt : 1 / (2 * h) < (2 : ℝ) ^ (N + 1) := hN.trans h2N
      exact (div_lt_iff₀ (by positivity)).mp hlt
    have huniv : ball x ((2 : ℝ) ^ (N + 1) * (2 * h)) = univ :=
      ball_unitAddCircle_eq_univ x (by linarith)
    let M : ℝ≥0∞ := TauCeti.uncenteredMaximalFunction volume g x
    have hB0 : ∫⁻ s in ball x (2 * h),
        ENNReal.ofReal (poissonKernel 0 z (AddCircle.toCircle s : ℂ)) * g s ≤ 16 * M := by
      have hle : ∀ s, ENNReal.ofReal (poissonKernel 0 z (AddCircle.toCircle s : ℂ)) ≤
          ENNReal.ofReal (4 / h) := fun s ↦ ENNReal.ofReal_le_ofReal <|
        (hK_pt s).trans <| by
          calc 4 * h / (h ^ 2 + dist s t ^ 2) ≤ 4 * h / h ^ 2 :=
                div_le_div_of_nonneg_left (by positivity) (by positivity)
                  (by linarith [sq_nonneg (dist s t)])
            _ = 4 / h := by field_simp [hh.ne']
      calc ∫⁻ s in ball x (2 * h),
              ENNReal.ofReal (poissonKernel 0 z (AddCircle.toCircle s : ℂ)) * g s
          ≤ ∫⁻ s in ball x (2 * h), ENNReal.ofReal (4 / h) * g s :=
            lintegral_mono fun s ↦ mul_le_mul_left (hle s) _
        _ = ENNReal.ofReal (4 / h) * ∫⁻ s in ball x (2 * h), g s :=
            lintegral_const_mul' _ _ (by simp)
        _ ≤ ENNReal.ofReal (4 / h) * (ENNReal.ofReal (2 * (2 * h)) * M) :=
            mul_le_mul_right (setLIntegral_le_mul_uncenteredMaximalFunction g x (by positivity)) _
        _ = 16 * M := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
              show 4 / h * (2 * (2 * h)) = 16 by field_simp [hh.ne']; ring]
            norm_num
    have hAk : ∀ k : ℕ,
        ∫⁻ s in ball x ((2 : ℝ) ^ (k + 1) * (2 * h)) \ ball x ((2 : ℝ) ^ k * (2 * h)),
          ENNReal.ofReal (poissonKernel 0 z (AddCircle.toCircle s : ℂ)) * g s ≤
        ENNReal.ofReal (32 / (2 : ℝ) ^ k) * M := by
      intro k
      have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
      have hK_ann :
          ∀ s ∈ ball x ((2 : ℝ) ^ (k + 1) * (2 * h)) \ ball x ((2 : ℝ) ^ k * (2 * h)),
            ENNReal.ofReal (poissonKernel 0 z (AddCircle.toCircle s : ℂ)) ≤
              ENNReal.ofReal (4 / ((2 : ℝ) ^ (2 * k) * h)) := by
        intro s ⟨_, hs_out⟩
        rw [mem_ball, not_lt] at hs_out
        have hdist_st : (2 : ℝ) ^ k * h ≤ dist s t := by
          have htri := dist_triangle s t x
          rw [dist_comm t x] at htri
          have h2k_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
          nlinarith [hx', hh, h2k_ge1, hs_out, htri]
        apply ENNReal.ofReal_le_ofReal
        refine (hK_pt s).trans ?_
        have hsq : ((2 : ℝ) ^ k * h) ^ 2 ≤ h ^ 2 + dist s t ^ 2 := by
          have hnn : 0 ≤ (2 : ℝ) ^ k * h := by positivity
          nlinarith [sq_nonneg h, hdist_st, hnn]
        calc 4 * h / (h ^ 2 + dist s t ^ 2)
            ≤ 4 * h / ((2 : ℝ) ^ k * h) ^ 2 :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) hsq
          _ = 4 / ((2 : ℝ) ^ (2 * k) * h) := by
              rw [mul_pow, ← pow_mul, mul_comm k 2]
              field_simp [hh.ne', h2k_pos.ne']
      have hmeas_ann : MeasurableSet
          (ball x ((2 : ℝ) ^ (k + 1) * (2 * h)) \ ball x ((2 : ℝ) ^ k * (2 * h))) :=
        measurableSet_ball.diff measurableSet_ball
      calc ∫⁻ s in ball x ((2 : ℝ) ^ (k + 1) * (2 * h)) \ ball x ((2 : ℝ) ^ k * (2 * h)),
              ENNReal.ofReal (poissonKernel 0 z (AddCircle.toCircle s : ℂ)) * g s
          ≤ ∫⁻ s in ball x ((2 : ℝ) ^ (k + 1) * (2 * h)) \ ball x ((2 : ℝ) ^ k * (2 * h)),
              ENNReal.ofReal (4 / ((2 : ℝ) ^ (2 * k) * h)) * g s :=
            setLIntegral_mono' hmeas_ann fun s hs ↦ mul_le_mul_left (hK_ann s hs) _
        _ ≤ ∫⁻ s in ball x ((2 : ℝ) ^ (k + 1) * (2 * h)),
              ENNReal.ofReal (4 / ((2 : ℝ) ^ (2 * k) * h)) * g s :=
            lintegral_mono_set sdiff_subset
        _ = ENNReal.ofReal (4 / ((2 : ℝ) ^ (2 * k) * h)) *
              ∫⁻ s in ball x ((2 : ℝ) ^ (k + 1) * (2 * h)), g s :=
            lintegral_const_mul' _ _ (by simp)
        _ ≤ ENNReal.ofReal (4 / ((2 : ℝ) ^ (2 * k) * h)) *
              (ENNReal.ofReal (2 * ((2 : ℝ) ^ (k + 1) * (2 * h))) * M) :=
            mul_le_mul_right
              (setLIntegral_le_mul_uncenteredMaximalFunction g x (by positivity)) _
        _ = ENNReal.ofReal (32 / (2 : ℝ) ^ k) * M := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
            congr 2
            rw [show (2 : ℝ) ^ (2 * k) = ((2 : ℝ) ^ k) ^ 2 by rw [mul_comm, pow_mul],
              pow_succ (2 : ℝ) k]
            field_simp [hh.ne', h2k_pos.ne']
            ring
    have hsum_le : ∑ k ∈ Finset.range (N + 1), ENNReal.ofReal (32 / (2 : ℝ) ^ k) ≤ 64 := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by positivity),
        show (64 : ℝ≥0∞) = ENNReal.ofReal 64 by norm_num]
      apply ENNReal.ofReal_le_ofReal
      have hgeom : ∑ k ∈ Finset.range (N + 1), (1 / 2 : ℝ) ^ k ≤ 2 := by
        have h1 := geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1) (N + 1)
        have h2 : ((1 / 2 : ℝ) ^ (N + 1) - 1) / (1 / 2 - 1) =
            2 * (1 - (1 / 2 : ℝ) ^ (N + 1)) := by ring
        rw [h1, h2]
        have hnn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (N + 1) := by positivity
        linarith
      calc ∑ k ∈ Finset.range (N + 1), 32 / (2 : ℝ) ^ k
          = 32 * ∑ k ∈ Finset.range (N + 1), (1 / 2 : ℝ) ^ k := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [one_div, inv_pow, div_eq_mul_inv]
        _ ≤ 32 * 2 := by linarith
        _ = 64 := by norm_num
    calc ∫⁻ s : UnitAddCircle,
            ENNReal.ofReal (poissonKernel 0 z (AddCircle.toCircle s : ℂ)) * g s
        = ∫⁻ s in ball x ((2 : ℝ) ^ (N + 1) * (2 * h)),
            ENNReal.ofReal (poissonKernel 0 z (AddCircle.toCircle s : ℂ)) * g s := by
          rw [huniv, Measure.restrict_univ]
      _ ≤ (∫⁻ s in ball x (2 * h),
            ENNReal.ofReal (poissonKernel 0 z (AddCircle.toCircle s : ℂ)) * g s) +
            ∑ k ∈ Finset.range (N + 1),
              ∫⁻ s in ball x ((2 : ℝ) ^ (k + 1) * (2 * h)) \ ball x ((2 : ℝ) ^ k * (2 * h)),
                ENNReal.ofReal (poissonKernel 0 z (AddCircle.toCircle s : ℂ)) * g s :=
          setLIntegral_ball_dyadic_le x (by positivity) N
      _ ≤ 16 * M + ∑ k ∈ Finset.range (N + 1), ENNReal.ofReal (32 / (2 : ℝ) ^ k) * M :=
          add_le_add hB0 (Finset.sum_le_sum fun k _ ↦ hAk k)
      _ = (16 + ∑ k ∈ Finset.range (N + 1), ENNReal.ofReal (32 / (2 : ℝ) ^ k)) * M := by
          rw [← Finset.sum_mul, add_mul]
      _ ≤ (16 + 64) * M := mul_le_mul_left (add_le_add_right hsum_le 16) _
      _ = 80 * M := by norm_num

/-- Explicit universal constant in the disk Carleson $H^2$ and $H^1$ embedding theorems. -/
@[expose] def diskCarlesonConst : ℝ≥0 := 209715200

/-- **Disk Carleson $H^2$ embedding**: for every disk Carleson measure `ν` with constant `K` and
every `f : ℂ → ℂ` holomorphic on `ball 0 1` and continuous on `closedBall 0 1`, the $L^2(\nu)$
integral of `f` on `ball 0 1` is controlled by `diskCarlesonConst * K` times the boundary $L^2$
norm of `f`. -/
theorem lintegral_sq_le_carleson_h2 {K : ℝ≥0} {ν : Measure ℂ} (hν : IsDiskCarlesonWith K ν)
    {f : ℂ → ℂ} (hf : DiffContOnCl ℂ f (ball (0 : ℂ) 1)) :
    ∫⁻ z in ball (0 : ℂ) 1, ‖f z‖ₑ ^ (2 : ℝ) ∂ν ≤
      (diskCarlesonConst : ℝ≥0∞) * K *
        ∫⁻ s : UnitAddCircle, ‖f (AddCircle.toCircle s : ℂ)‖ₑ ^ (2 : ℝ) := by
  let g : UnitAddCircle → ℝ≥0∞ := fun s ↦ ‖f (AddCircle.toCircle s : ℂ)‖ₑ
  let u : UnitAddCircle × ℝ → ℝ≥0∞ := fun p ↦
    if hp : 0 < p.2 ∧ p.2 ≤ 1 / 2 then
      ∫⁻ s : UnitAddCircle,
        ENNReal.ofReal (poissonKernel 0
          (((1 - 2 * p.2 : ℝ) : ℂ) * (AddCircle.toCircle p.1 : ℂ))
          (AddCircle.toCircle s : ℂ)) * g s
    else 0
  have hf_le_u : ∀ z ∈ ball (0 : ℂ) 1, ‖f z‖ₑ ≤ u (diskToUpper z) := by
    intro z hz
    have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    have hp : 0 < (diskToUpper z).2 ∧ (diskToUpper z).2 ≤ 1 / 2 := by
      dsimp only [diskToUpper]; constructor <;> linarith [norm_nonneg z]
    have hval : ((1 - 2 * (diskToUpper z).2 : ℝ) : ℂ) *
        (AddCircle.toCircle (diskToUpper z).1 : ℂ) = z := by
      dsimp only [diskToUpper]
      rw [show 1 - 2 * ((1 - ‖z‖) / 2) = ‖z‖ by ring]
      exact norm_mul_toCircle_diskAngle z
    dsimp only [u]
    simp only [hp, hval]
    have hpois : f z = ∫ s : UnitAddCircle,
        poissonKernel 0 z (AddCircle.toCircle s : ℂ) • f (AddCircle.toCircle s : ℂ) := by
      have h1 := hf.circleAverage_poissonKernel_smul hz
      have h2 := AddCircle.integral_haarAddCircle_comp_toCircle (T := 1)
        (poissonKernel 0 z • f) 0 1
      simp only [Complex.ofReal_one, one_mul, add_zero] at h2
      have hvol : (volume : Measure UnitAddCircle) = AddCircle.haarAddCircle := by
        simp [AddCircle.volume_eq_smul_haarAddCircle]
      rw [hvol]
      exact (h2.trans h1).symm
    rw [hpois]
    refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun s ↦ ?_)
    have hK_nn : 0 ≤ poissonKernel 0 z (AddCircle.toCircle s : ℂ) :=
      TauCeti.poissonKernel_nonneg (by rw [sub_zero, sub_zero, Circle.norm_coe]; exact hz1.le)
    rw [eNorm_smul, Real.eNorm_eq_ofReal hK_nn]
  have hNu : ∀ x : UnitAddCircle,
      nontangentialMaximalFunction 1 u x ≤
        80 * TauCeti.uncenteredMaximalFunction volume g x := by
    intro x
    refine nontangentialMaximalFunction_le fun p hp ↦ ?_
    rw [mem_nontangentialCone_iff, one_mul, dist_comm] at hp
    dsimp only [u]
    split_ifs with hcond
    · let r : ℝ := 1 - 2 * p.2
      have hr0 : 0 ≤ r := by dsimp [r]; linarith [hcond.2]
      have hr1 : r < 1 := by dsimp [r]; linarith [hcond.1]
      let z : ℂ := (r : ℂ) * (AddCircle.toCircle p.1 : ℂ)
      have hz_norm : ‖z‖ = r := by
        dsimp [z]
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0, Circle.norm_coe, mul_one]
      have hz_mem : z ∈ ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff, hz_norm]; exact hr1
      by_cases hr_zero : r = 0
      · have hz0 : z = 0 := by dsimp [z]; rw [hr_zero]; simp
        have hK0 : ∀ s : UnitAddCircle, poissonKernel 0 z (AddCircle.toCircle s : ℂ) = 1 :=
          fun s ↦ by rw [hz0, poissonKernel_def]; simp [Circle.norm_coe]
        have hz_def : ((1 - 2 * p.2 : ℝ) : ℂ) * (AddCircle.toCircle p.1 : ℂ) = z := rfl
        simp_rw [hz_def, hK0, ENNReal.ofReal_one, one_mul]
        have huniv : ball x 1 = univ := ball_unitAddCircle_eq_univ x (by norm_num)
        calc ∫⁻ s : UnitAddCircle, g s = ∫⁻ s in ball x 1, g s := by
              rw [huniv, Measure.restrict_univ]
          _ ≤ ENNReal.ofReal (2 * 1) * TauCeti.uncenteredMaximalFunction volume g x :=
              setLIntegral_le_mul_uncenteredMaximalFunction g x zero_lt_one
          _ ≤ 80 * TauCeti.uncenteredMaximalFunction volume g x :=
              mul_le_mul_left (by
                rw [show (80 : ℝ≥0∞) = ENNReal.ofReal 80 by norm_num]
                exact ENNReal.ofReal_le_ofReal (by norm_num)) _
      · have hdiskAngle : diskAngle z = p.1 := by
          have hr_pos : 0 < r := lt_of_le_of_ne hr0 (Ne.symm hr_zero)
          apply AddCircle.injective_toCircle (T := (1 : ℝ)) one_ne_zero
          apply Subtype.ext
          have h1 := norm_mul_toCircle_diskAngle z
          rw [hz_norm] at h1
          exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hr_pos.ne') h1
        have hdist : dist x (diskAngle z) < (1 - ‖z‖) / 2 := by
          rw [hdiskAngle, hz_norm, show (1 - r) / 2 = p.2 by dsimp [r]; ring]
          exact hp.2
        simpa [r, z] using lintegral_poissonKernel_mul_le_uncenteredMaximalFunction g hz_mem hdist
    · exact zero_le
  let ν' : Measure (UnitAddCircle × ℝ) :=
    Measure.map diskToUpper (ν.restrict (ball (0 : ℂ) 1))
  have hν' : IsCarlesonMeasureWith K (volume : Measure UnitAddCircle) ν' := hν.to_upper
  have htoC_cont : Continuous (fun s : UnitAddCircle ↦ (AddCircle.toCircle s : ℂ)) :=
    continuous_subtypeVal.comp AddCircle.continuous_toCircle
  have hg_cont : Continuous g :=
    (hf.continuousOn.comp_continuous htoC_cont fun s ↦ by
      rw [closure_ball 0 one_ne_zero, mem_closedBall_zero_iff, Circle.norm_coe]).eNorm
  have hu_meas : Measurable u := by
    let S : Set (UnitAddCircle × ℝ) := {p | 0 < p.2 ∧ p.2 ≤ 1 / 2}
    have hS : MeasurableSet S :=
      (measurableSet_Ioi.preimage measurable_snd).inter
        (measurableSet_Iic.preimage measurable_snd)
    have hker : Measurable (fun q : (UnitAddCircle × ℝ) × UnitAddCircle ↦
        ENNReal.ofReal (poissonKernel 0
          (((1 - 2 * q.1.2 : ℝ) : ℂ) * (AddCircle.toCircle q.1.1 : ℂ))
          (AddCircle.toCircle q.2 : ℂ)) * g q.2) := by
      have h1 : Measurable (fun q : (UnitAddCircle × ℝ) × UnitAddCircle ↦
          (((1 - 2 * q.1.2 : ℝ) : ℂ) * (AddCircle.toCircle q.1.1 : ℂ))) :=
        (Complex.continuous_ofReal.measurable.comp
          (measurable_const.sub (measurable_const.mul (measurable_snd.comp measurable_fst)))).mul
          (htoC_cont.measurable.comp (measurable_fst.comp measurable_fst))
      have h2 : Measurable (fun q : (UnitAddCircle × ℝ) × UnitAddCircle ↦
          (AddCircle.toCircle q.2 : ℂ)) :=
        htoC_cont.measurable.comp measurable_snd
      have hK : Measurable (fun q : (UnitAddCircle × ℝ) × UnitAddCircle ↦
          poissonKernel 0
            (((1 - 2 * q.1.2 : ℝ) : ℂ) * (AddCircle.toCircle q.1.1 : ℂ))
            (AddCircle.toCircle q.2 : ℂ)) := by
        simp_rw [poissonKernel_def, sub_zero]
        exact ((h2.norm.pow_const 2).sub (h1.norm.pow_const 2)).div
          ((h2.sub h1).norm.pow_const 2)
      exact (ENNReal.measurable_ofReal.comp hK).mul (hg_cont.measurable.comp measurable_snd)
    have hint_m : Measurable (fun p : UnitAddCircle × ℝ ↦
        ∫⁻ s : UnitAddCircle, ENNReal.ofReal (poissonKernel 0
          (((1 - 2 * p.2 : ℝ) : ℂ) * (AddCircle.toCircle p.1 : ℂ))
          (AddCircle.toCircle s : ℂ)) * g s) :=
      hker.lintegral_prod_right'
    exact Measurable.ite hS hint_m measurable_const
  have hg_meas : AEMeasurable g volume := hg_cont.measurable.aemeasurable
  have hcarl := lintegral_rpow_le_carleson_mul_nontangentialMaximalFunction_one
    isDoublingMeasureWith_unitAddCircle hν' (u := u)
    (by simpa only [eNorm_eq_self] using hu_meas.aemeasurable) (p := 2) zero_lt_two
  have hM := isDoublingMeasureWith_unitAddCircle.lintegral_rpow_uncenteredMaximalFunction_ennreal_le
    hg_meas (p := 2) one_lt_two
  have hconst_le :
      (K : ℝ≥0∞) * (2 : ℝ≥0∞) ^ 6 *
        ((80 : ℝ≥0∞) ^ (2 : ℝ) *
          (ENNReal.ofReal (2 * 2 ^ (2 : ℝ) / (2 - 1)) * (2 : ℝ≥0∞) ^ 6)) ≤
      (diskCarlesonConst : ℝ≥0∞) * K := by
    have h1 : ENNReal.ofReal (2 * (2 : ℝ) ^ (2 : ℝ) / (2 - 1)) = 8 := by
      rw [show (2 : ℝ) ^ (2 : ℝ) = (2 : ℝ) ^ (2 : ℕ) from Real.rpow_natCast 2 2]
      norm_num
    have h2 : (80 : ℝ≥0∞) ^ (2 : ℝ) = 6400 := by
      rw [show (80 : ℝ≥0∞) ^ (2 : ℝ) = (80 : ℝ≥0∞) ^ (2 : ℕ) from
        ENNReal.rpow_natCast 80 2]
      norm_num
    rw [h1, h2, diskCarlesonConst]
    exact le_of_eq (by rw [ENNReal.coe_ofNat]; ring)
  calc ∫⁻ z in ball (0 : ℂ) 1, ‖f z‖ₑ ^ (2 : ℝ) ∂ν
      ≤ ∫⁻ z in ball (0 : ℂ) 1, u (diskToUpper z) ^ (2 : ℝ) ∂ν :=
        setLIntegral_mono' measurableSet_ball fun z hz ↦
          ENNReal.rpow_le_rpow (hf_le_u z hz) zero_le_two
    _ = ∫⁻ q, u q ^ (2 : ℝ) ∂ν' :=
        (lintegral_map (hu_meas.pow_const 2) measurable_diskToUpper).symm
    _ ≤ (K : ℝ≥0∞) * (2 : ℝ≥0∞) ^ 6 *
          ∫⁻ x : UnitAddCircle, nontangentialMaximalFunction 1 u x ^ (2 : ℝ) := by
        simpa only [eNorm_eq_self, ENNReal.coe_ofNat] using hcarl
    _ ≤ (K : ℝ≥0∞) * (2 : ℝ≥0∞) ^ 6 *
          ∫⁻ x : UnitAddCircle,
            (80 * TauCeti.uncenteredMaximalFunction volume g x) ^ (2 : ℝ) :=
        mul_le_mul_right (lintegral_mono fun x ↦
          ENNReal.rpow_le_rpow (hNu x) zero_le_two) _
    _ = (K : ℝ≥0∞) * (2 : ℝ≥0∞) ^ 6 *
          ((80 : ℝ≥0∞) ^ (2 : ℝ) *
            ∫⁻ x : UnitAddCircle,
              TauCeti.uncenteredMaximalFunction volume g x ^ (2 : ℝ)) := by
        have hrp : (fun x ↦ (80 * TauCeti.uncenteredMaximalFunction volume g x) ^ (2 : ℝ)) =
            fun x ↦ (80 : ℝ≥0∞) ^ (2 : ℝ) *
              TauCeti.uncenteredMaximalFunction volume g x ^ (2 : ℝ) := by
          ext x; exact ENNReal.mul_rpow_of_nonneg _ _ zero_le_two
        rw [hrp, lintegral_const_mul' _ _ (by simp)]
    _ ≤ (K : ℝ≥0∞) * (2 : ℝ≥0∞) ^ 6 *
          ((80 : ℝ≥0∞) ^ (2 : ℝ) *
            (ENNReal.ofReal (2 * 2 ^ (2 : ℝ) / (2 - 1)) * (2 : ℝ≥0∞) ^ 6 *
              ∫⁻ x : UnitAddCircle, g x ^ (2 : ℝ))) :=
        mul_le_mul_right (mul_le_mul_right hM _) _
    _ = ((K : ℝ≥0∞) * (2 : ℝ≥0∞) ^ 6 *
          ((80 : ℝ≥0∞) ^ (2 : ℝ) *
            (ENNReal.ofReal (2 * 2 ^ (2 : ℝ) / (2 - 1)) * (2 : ℝ≥0∞) ^ 6))) *
          ∫⁻ x : UnitAddCircle, g x ^ (2 : ℝ) := by ring
    _ ≤ (diskCarlesonConst : ℝ≥0∞) * K * ∫⁻ x : UnitAddCircle, g x ^ (2 : ℝ) :=
        mul_le_mul_left hconst_le _

private lemma exists_finite_zeros_factorization_ball {f : ℂ → ℂ} {R : ℝ} (hR : 1 < R)
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) R))
    (hne : ∃ z ∈ ball (0 : ℂ) R, f z ≠ 0)
    (hno : ∀ z ∈ sphere (0 : ℂ) 1, f z ≠ 0) :
    ∃ (A : Multiset ℂ) (g : ℂ → ℂ) (R' : ℝ),
      1 < R' ∧
      (∀ a ∈ A, ‖a‖ < 1) ∧
      DifferentiableOn ℂ g (ball (0 : ℂ) R') ∧
      (∀ z ∈ ball (0 : ℂ) R', g z ≠ 0) ∧
      ∀ z ∈ closedBall (0 : ℂ) 1, f z = blaschkeProduct 1 A z * g z := by
  classical
  have hnot_zero : ∀ z ∈ ball (0 : ℂ) R, ¬ f =ᶠ[𝓝 z] 0 := by
    intro z hz h0
    obtain ⟨w, hw, hfw⟩ := hne
    have hEq := (hf.analyticOnNhd isOpen_ball).eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (convex_ball (0 : ℂ) R).isPreconnected hz h0
    exact hfw (hEq hw)
  have hfin : ({z ∈ closedBall (0 : ℂ) 1 | f z = 0}).Finite := by
    have hdisc : IsDiscrete {z ∈ closedBall (0 : ℂ) 1 | f z = 0} := by
      rw [isDiscrete_iff_forall_mem_exists_isOpen]
      rintro z ⟨hz_cl, hz0⟩
      have hz_ball : z ∈ ball (0 : ℂ) R := closedBall_subset_ball hR hz_cl
      rcases (hf.analyticOnNhd isOpen_ball z hz_ball).eventually_eq_zero_or_eventually_ne_zero
        with h1 | h2
      · exact (hnot_zero z hz_ball h1).elim
      · obtain ⟨U, hU_sub, hU_open, hzU⟩ :=
            _root_.mem_nhds_iff.mp (eventually_nhdsWithin_iff.mp h2)
        refine ⟨U, hU_open, ?_⟩
        ext w
        simp only [mem_inter_iff, mem_ofPred_eq, mem_singleton_iff]
        refine ⟨fun ⟨hwU, _, hw0⟩ ↦ ?_, fun h ↦ h ▸ ⟨hzU, hz_cl, hz0⟩⟩
        by_contra hne'
        exact hU_sub hwU hne' hw0
    have hclosed : IsClosed {z ∈ closedBall (0 : ℂ) 1 | f z = 0} :=
      (hf.continuousOn.mono (closedBall_subset_ball hR)).preimage_isClosed_of_isClosed
        isClosed_closedBall isClosed_singleton
    exact ((isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset hclosed
      (fun _ h ↦ h.1)).finite hdisc
  suffices hstep : ∀ (N : ℕ) (R : ℝ), 1 < R →
      ∀ (f : ℂ → ℂ), DifferentiableOn ℂ f (ball (0 : ℂ) R) →
      (∀ z ∈ ball (0 : ℂ) R, ¬ f =ᶠ[𝓝 z] 0) →
      (∀ z ∈ sphere (0 : ℂ) 1, f z ≠ 0) →
      (hf_fin : ({z ∈ closedBall (0 : ℂ) 1 | f z = 0}).Finite) →
      (∑ z ∈ hf_fin.toFinset, (analyticOrderAt f z).toNat) ≤ N →
      ∃ (A : Multiset ℂ) (g : ℂ → ℂ) (R' : ℝ),
        1 < R' ∧ R' ≤ R ∧
        (∀ a ∈ A, ‖a‖ < 1) ∧
        DifferentiableOn ℂ g (ball (0 : ℂ) R') ∧
        (∀ z ∈ closedBall (0 : ℂ) 1, g z ≠ 0) ∧
        ∀ z ∈ closedBall (0 : ℂ) 1, f z = blaschkeProduct 1 A z * g z by
    obtain ⟨A, g, R₁, hR₁, _, hA, hg_diff, hg_ne, hfac⟩ :=
      hstep (∑ z ∈ hfin.toFinset, (analyticOrderAt f z).toNat)
        R hR f hf hnot_zero hno hfin le_rfl
    have hopen : IsOpen {z ∈ ball (0 : ℂ) R₁ | g z ≠ 0} := by
      have h1 : IsClosed {z : ball (0 : ℂ) R₁ | g z = 0} :=
        isClosed_singleton.preimage
          (continuousOn_iff_continuous_domRestrict.mp hg_diff.continuousOn)
      have h2 := h1.isOpen_compl
      have h3 := isOpen_ball.isOpenMap_subtypeVal _ h2
      convert h3 using 1
      ext z
      simp only [mem_ofPred_eq, mem_image, mem_compl_iff, Subtype.exists, exists_and_right,
        exists_eq_right]
      tauto
    have hsub : closedBall (0 : ℂ) 1 ⊆ {z ∈ ball (0 : ℂ) R₁ | g z ≠ 0} :=
      fun z hz ↦ ⟨closedBall_subset_ball hR₁ hz, hg_ne z hz⟩
    obtain ⟨ε, hε, hthick⟩ :=
      (isCompact_closedBall (0 : ℂ) 1).exists_thickening_subset_open hopen hsub
    refine ⟨A, g, min R₁ (1 + ε / 2), lt_min hR₁ (by linarith), hA,
      hg_diff.mono (ball_subset_ball (min_le_left _ _)), fun z hz ↦ ?_, hfac⟩
    have hz_th : z ∈ thickening ε (closedBall (0 : ℂ) 1) := by
      rw [mem_thickening_iff]
      by_cases hle : ‖z‖ ≤ 1
      · exact ⟨z, mem_closedBall_zero_iff.mpr hle, by simpa using hε⟩
      · push Not at hle
        let w : ℂ := (‖z‖⁻¹ : ℝ) • z
        have hw : w ∈ closedBall (0 : ℂ) 1 := by
          rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by positivity),
            inv_mul_cancel₀ (by linarith)]
        refine ⟨w, hw, ?_⟩
        have hinv_le : ‖z‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hle.le
        have hsub_eq : z - w = ((1 - ‖z‖⁻¹ : ℝ) : ℂ) * z := by
          dsimp [w]; push_cast; ring
        rw [dist_eq_norm, hsub_eq, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (by linarith), sub_mul, one_mul, inv_mul_cancel₀ (by linarith)]
        have hz_lt : ‖z‖ < 1 + ε / 2 :=
          (mem_ball_zero_iff.mp hz).trans_le (min_le_right _ _)
        linarith
    exact (hthick hz_th).2
  intro N
  induction N with
  | zero =>
    intro R hR f hf hnot _ hf_fin hsum0
    refine ⟨0, f, R, hR, le_rfl, by simp, hf, fun z hz hfz ↦ ?_, fun z _ ↦ by simp⟩
    have hz_mem : z ∈ hf_fin.toFinset := hf_fin.mem_toFinset.mpr ⟨hz, hfz⟩
    have hle : (analyticOrderAt f z).toNat ≤ 0 :=
      (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hz_mem).trans hsum0
    have hz_ball : z ∈ ball (0 : ℂ) R := closedBall_subset_ball hR hz
    have hne_top : analyticOrderAt f z ≠ ⊤ := mt analyticOrderAt_eq_top.mp (hnot z hz_ball)
    have hne_zero : analyticOrderAt f z ≠ 0 :=
      (hf.analyticOnNhd isOpen_ball z hz_ball).analyticOrderAt_ne_zero.mpr hfz
    have hpos : 0 < (analyticOrderAt f z).toNat := by
      cases h : analyticOrderAt f z with
      | top => exact (hne_top h).elim
      | coe n =>
        simp only [ENat.toNat_natCast]
        exact Nat.pos_of_ne_zero fun h0 ↦ hne_zero (by rw [h, h0]; rfl)
    omega
  | succ N ih =>
    intro R hR f hf hnot hno hf_fin hsum
    by_cases hempty : hf_fin.toFinset = ∅
    · refine ⟨0, f, R, hR, le_rfl, by simp, hf, fun z hz hfz ↦ ?_, fun z _ ↦ by simp⟩
      have := hf_fin.mem_toFinset.mpr ⟨hz, hfz⟩
      rw [hempty] at this; exact Finset.notMem_empty _ this
    · obtain ⟨a, ha_mem⟩ := Finset.ne_empty_iff_nonempty.mp hempty
      obtain ⟨ha_cl, hfa0⟩ := hf_fin.mem_toFinset.mp ha_mem
      have ha_lt1 : ‖a‖ < 1 := lt_of_le_of_ne (mem_closedBall_zero_iff.mp ha_cl) fun h1 ↦
        hno a (mem_sphere_zero_iff_norm.mpr h1) hfa0
      have ha_ball : a ∈ ball (0 : ℂ) R := closedBall_subset_ball hR ha_cl
      let R₁ : ℝ := min R (if ‖a‖ = 0 then R else (1 + ‖a‖⁻¹) / 2)
      have hR₁_gt1 : 1 < R₁ := by
        refine lt_min hR ?_
        split_ifs with h0
        · exact hR
        · have hpos : 0 < ‖a‖ := lt_of_le_of_ne (norm_nonneg a) (Ne.symm h0)
          have hinv : 1 < ‖a‖⁻¹ := (one_lt_inv₀ hpos).mpr ha_lt1
          linarith
      have hR₁_leR : R₁ ≤ R := min_le_left _ _
      have hden_ne : ∀ z ∈ ball (0 : ℂ) R₁, 1 - starRingEnd ℂ a * z ≠ 0 := by
        intro z hz h0
        have h1 : ‖(1 : ℂ)‖ = ‖starRingEnd ℂ a * z‖ := by rw [sub_eq_zero.mp h0]
        rw [norm_one, norm_mul, RCLike.norm_conj] at h1
        have hz_lt : ‖z‖ < R₁ := mem_ball_zero_iff.mp hz
        by_cases ha0 : ‖a‖ = 0
        · rw [ha0, zero_mul] at h1; norm_num at h1
        · have ha_pos : 0 < ‖a‖ := lt_of_le_of_ne (norm_nonneg a) (Ne.symm ha0)
          have hR1_le : R₁ ≤ (1 + ‖a‖⁻¹) / 2 := by
            dsimp [R₁]; simp only [ha0, ↓reduceIte]; exact min_le_right _ _
          have hprod : ‖a‖ * ‖z‖ < 1 := by
            have hinv : 1 < ‖a‖⁻¹ := (one_lt_inv₀ ha_pos).mpr ha_lt1
            have hlt : ‖z‖ < ‖a‖⁻¹ := by linarith
            calc ‖a‖ * ‖z‖ < ‖a‖ * ‖a‖⁻¹ := mul_lt_mul_of_pos_left hlt ha_pos
              _ = 1 := mul_inv_cancel₀ ha_pos.ne'
          linarith
      let q : ℂ → ℂ := Function.update (fun z ↦ f z / (z - a)) a (deriv f a)
      have hq_diff : DifferentiableOn ℂ q (ball (0 : ℂ) R₁) := by
        refine ((Complex.differentiableOn_dslope (isOpen_ball.mem_nhds ha_ball)).mpr hf).mono
          (ball_subset_ball hR₁_leR) |>.congr fun z _ ↦ ?_
        by_cases hza : z = a
        · dsimp only [q]
          rw [hza, Function.update_self, dslope_same]
        · dsimp only [q]
          rw [Function.update_of_ne hza, dslope_of_ne _ hza, slope_def_field, hfa0, sub_zero]
      let g₁ : ℂ → ℂ := fun z ↦ (1 - starRingEnd ℂ a * z) * q z
      have hg₁_diff : DifferentiableOn ℂ g₁ (ball (0 : ℂ) R₁) :=
        ((differentiableOn_const _).sub ((differentiableOn_const _).mul differentiableOn_id)).mul
          hq_diff
      have hbf_eq : ∀ z ∈ ball (0 : ℂ) R₁, f z = blaschkeFactor a z * g₁ z := by
        intro z hz
        have hden := hden_ne z hz
        by_cases hza : z = a
        · rw [hza, hfa0, blaschkeFactor_self, zero_mul]
        · have hqz : q z = f z / (z - a) := Function.update_of_ne hza _ _
          dsimp only [g₁]
          rw [hqz, blaschkeFactor_def, ← mul_assoc, div_mul_cancel₀ _ hden,
            mul_div_cancel₀ _ (sub_ne_zero.mpr hza)]
      have hg₁_not_zero : ∀ z ∈ ball (0 : ℂ) R₁, ¬ g₁ =ᶠ[𝓝 z] 0 := by
        intro z hz h0
        refine hnot z (ball_subset_ball hR₁_leR hz) ?_
        filter_upwards [h0, isOpen_ball.mem_nhds hz] with w hw hw_b
        simp only [Pi.zero_apply] at hw ⊢
        rw [hbf_eq w hw_b, hw, mul_zero]
      have hg₁_no : ∀ z ∈ sphere (0 : ℂ) 1, g₁ z ≠ 0 := by
        intro z hz h0
        exact hno z hz (by rw [hbf_eq z (sphere_subset_ball hR₁_gt1 hz), h0, mul_zero])
      have hg₁_fin : ({z ∈ closedBall (0 : ℂ) 1 | g₁ z = 0}).Finite := by
        refine hf_fin.subset fun z ⟨hz_cl, hg0⟩ ↦ ⟨hz_cl, ?_⟩
        rw [hbf_eq z (closedBall_subset_ball hR₁_gt1 hz_cl), hg0, mul_zero]
      have hbf_diff : DifferentiableOn ℂ (blaschkeFactor a) (ball (0 : ℂ) R₁) :=
        (differentiableOn_id.sub (differentiableOn_const a)).div
          ((differentiableOn_const 1).sub ((differentiableOn_const _).mul differentiableOn_id))
          hden_ne
      have hord_le : ∀ z ∈ closedBall (0 : ℂ) 1,
          (analyticOrderAt g₁ z).toNat ≤ (analyticOrderAt f z).toNat := by
        intro z hz_cl
        have hz_b : z ∈ ball (0 : ℂ) R₁ := closedBall_subset_ball hR₁_gt1 hz_cl
        have hbf_ana := hbf_diff.analyticOnNhd isOpen_ball z hz_b
        have hg_ana := hg₁_diff.analyticOnNhd isOpen_ball z hz_b
        have heq_nhds : f =ᶠ[𝓝 z] blaschkeFactor a * g₁ := by
          filter_upwards [isOpen_ball.mem_nhds hz_b] with w hw
          exact hbf_eq w hw
        have hadd : analyticOrderAt f z =
            analyticOrderAt (blaschkeFactor a) z + analyticOrderAt g₁ z := by
          rw [analyticOrderAt_congr heq_nhds, analyticOrderAt_mul hbf_ana hg_ana]
        have hf_ne_top : analyticOrderAt f z ≠ ⊤ :=
          mt analyticOrderAt_eq_top.mp (hnot z (ball_subset_ball hR₁_leR hz_b))
        cases h1 : analyticOrderAt (blaschkeFactor a) z with
        | top => rw [h1, top_add] at hadd; exact (hf_ne_top hadd).elim
        | coe m =>
          cases h2 : analyticOrderAt g₁ z with
          | top => rw [h2, add_top] at hadd; exact (hf_ne_top hadd).elim
          | coe k =>
            rw [h1, h2, ← Nat.cast_add] at hadd
            rw [hadd, ENat.toNat_natCast, ENat.toNat_natCast]
            omega
      have hord_lt : (analyticOrderAt g₁ a).toNat < (analyticOrderAt f a).toNat := by
        have ha_b : a ∈ ball (0 : ℂ) R₁ := closedBall_subset_ball hR₁_gt1 ha_cl
        have hbf_ana := hbf_diff.analyticOnNhd isOpen_ball a ha_b
        have hg_ana := hg₁_diff.analyticOnNhd isOpen_ball a ha_b
        have heq_nhds : f =ᶠ[𝓝 a] blaschkeFactor a * g₁ := by
          filter_upwards [isOpen_ball.mem_nhds ha_b] with w hw
          exact hbf_eq w hw
        have hadd : analyticOrderAt f a =
            analyticOrderAt (blaschkeFactor a) a + analyticOrderAt g₁ a := by
          rw [analyticOrderAt_congr heq_nhds, analyticOrderAt_mul hbf_ana hg_ana]
        have hf_ne_top : analyticOrderAt f a ≠ ⊤ :=
          mt analyticOrderAt_eq_top.mp (hnot a ha_ball)
        have hbf_pos : analyticOrderAt (blaschkeFactor a) a ≠ 0 :=
          hbf_ana.analyticOrderAt_ne_zero.mpr (blaschkeFactor_self a)
        cases h1 : analyticOrderAt (blaschkeFactor a) a with
        | top => rw [h1, top_add] at hadd; exact (hf_ne_top hadd).elim
        | coe m =>
          cases h2 : analyticOrderAt g₁ a with
          | top => rw [h2, add_top] at hadd; exact (hf_ne_top hadd).elim
          | coe k =>
            have hm : 0 < m := Nat.pos_of_ne_zero fun h0 ↦ hbf_pos (by rw [h1, h0]; rfl)
            rw [h1, h2, ← Nat.cast_add] at hadd
            rw [hadd, ENat.toNat_natCast, ENat.toNat_natCast]
            omega
      have hsum_lt : ∑ z ∈ hg₁_fin.toFinset, (analyticOrderAt g₁ z).toNat ≤ N := by
        have hsub : hg₁_fin.toFinset ⊆ hf_fin.toFinset := by
          intro z hz
          rw [Finite.mem_toFinset] at hz ⊢
          exact ⟨hz.1, by rw [hbf_eq z (closedBall_subset_ball hR₁_gt1 hz.1), hz.2, mul_zero]⟩
        have h1 : ∑ z ∈ hg₁_fin.toFinset, (analyticOrderAt g₁ z).toNat ≤
            ∑ z ∈ hf_fin.toFinset, (analyticOrderAt g₁ z).toNat :=
          Finset.sum_le_sum_of_subset hsub
        have h2 : ∑ z ∈ hf_fin.toFinset, (analyticOrderAt g₁ z).toNat <
            ∑ z ∈ hf_fin.toFinset, (analyticOrderAt f z).toNat :=
          Finset.sum_lt_sum (fun z hz ↦ hord_le z (hf_fin.mem_toFinset.mp hz).1)
            ⟨a, ha_mem, hord_lt⟩
        omega
      obtain ⟨A₁, g, R', hR', hR'_le, hA₁, hg_diff, hg_ne, hfac₁⟩ :=
        ih R₁ hR₁_gt1 g₁ hg₁_diff hg₁_not_zero hg₁_no hg₁_fin hsum_lt
      refine ⟨a ::ₘ A₁, g, R', hR', hR'_le.trans hR₁_leR, ?_, hg_diff, hg_ne, ?_⟩
      · intro b hb
        rcases Multiset.mem_cons.mp hb with rfl | hb'
        · exact ha_lt1
        · exact hA₁ b hb'
      · intro z hz
        rw [hbf_eq z (closedBall_subset_ball hR₁_gt1 hz), hfac₁ z hz,
          blaschkeProduct_cons, mul_assoc]

/-- **Disk Carleson $H^1$ embedding**: for every disk Carleson measure `ν` with constant `K` and
every `f : ℂ → ℂ` holomorphic on `ball 0 R` (`1 < R`), the $L^1(\nu)$ integral of `f` on
`ball 0 1` is controlled by `diskCarlesonConst * K` times the boundary $L^1$ norm of `f`. -/
theorem lintegral_norm_le_carleson_h1 {K : ℝ≥0} {ν : Measure ℂ}
    (hν : IsDiskCarlesonWith K ν) {f : ℂ → ℂ} {R : ℝ} (hR : 1 < R)
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) R)) :
    ∫⁻ z in ball (0 : ℂ) 1, ‖f z‖ₑ ∂ν ≤
      (diskCarlesonConst : ℝ≥0∞) * K *
        ∫⁻ s : UnitAddCircle, ‖f (AddCircle.toCircle s : ℂ)‖ₑ := by
  by_cases hzero : ∀ z ∈ ball (0 : ℂ) R, f z = 0
  · have h0 : ∫⁻ z in ball (0 : ℂ) 1, ‖f z‖ₑ ∂ν = 0 := by
      have : ∀ z ∈ ball (0 : ℂ) 1, ‖f z‖ₑ = 0 := fun z hz ↦ by
        rw [hzero z (ball_subset_ball hR.le hz), eNorm_zero]
      exact (setLIntegral_congr_fun measurableSet_ball this).trans (by simp)
    rw [h0]; exact zero_le
  · push Not at hzero
    -- Since `f` has finitely many zeros in `closedBall 0 1`, pick `ρ_n ↑ 1⁻` avoiding zeros.
    have hnot_zero : ∀ z ∈ ball (0 : ℂ) R, ¬ f =ᶠ[𝓝 z] 0 := by
      intro z hz h0
      obtain ⟨w, hw, hfw⟩ := hzero
      exact hfw ((hf.analyticOnNhd isOpen_ball).eqOn_zero_of_preconnected_of_eventuallyEq_zero
        (convex_ball (0 : ℂ) R).isPreconnected hz h0 hw)
    have hfin : ({z ∈ closedBall (0 : ℂ) 1 | f z = 0}).Finite := by
      have hdisc : IsDiscrete {z ∈ closedBall (0 : ℂ) 1 | f z = 0} := by
        rw [isDiscrete_iff_forall_mem_exists_isOpen]
        rintro z ⟨hz_cl, hz0⟩
        have hz_b : z ∈ ball (0 : ℂ) R := closedBall_subset_ball hR hz_cl
        rcases (hf.analyticOnNhd isOpen_ball z hz_b).eventually_eq_zero_or_eventually_ne_zero
          with h1 | h2
        · exact (hnot_zero z hz_b h1).elim
        · obtain ⟨U, hU_sub, hU_open, hzU⟩ :=
              _root_.mem_nhds_iff.mp (eventually_nhdsWithin_iff.mp h2)
          refine ⟨U, hU_open, ?_⟩
          ext w; simp only [mem_inter_iff, mem_ofPred_eq, mem_singleton_iff]
          refine ⟨fun ⟨hwU, _, hw0⟩ ↦ ?_, fun h ↦ h ▸ ⟨hzU, hz_cl, hz0⟩⟩
          by_contra hne'; exact hU_sub hwU hne' hw0
      have hclosed : IsClosed {z ∈ closedBall (0 : ℂ) 1 | f z = 0} :=
        (hf.continuousOn.mono (closedBall_subset_ball hR)).preimage_isClosed_of_isClosed
          isClosed_closedBall isClosed_singleton
      exact ((isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset hclosed
        (fun _ h ↦ h.1)).finite hdisc
    have hex_ρ0 : ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ρ₀ < 1 ∧
        ∀ z ∈ ball (0 : ℂ) 1, ρ₀ < ‖z‖ → f z ≠ 0 := by
      let S : Finset ℝ := (hfin.toFinset.image norm).filter (· < 1)
      by_cases hS : S.Nonempty
      · let m : ℝ := S.max' hS
        have hm_lt : m < 1 := (Finset.mem_filter.mp (Finset.max'_mem S hS)).2
        refine ⟨(max m 0 + 1) / 2, by linarith [le_max_right m 0],
          by linarith [max_lt hm_lt zero_lt_one], fun z hz hgt hf0 ↦ ?_⟩
        have hz_mem : ‖z‖ ∈ S := Finset.mem_filter.mpr
          ⟨Finset.mem_image_of_mem norm
            (hfin.mem_toFinset.mpr ⟨ball_subset_closedBall hz, hf0⟩),
            mem_ball_zero_iff.mp hz⟩
        have hle : ‖z‖ ≤ m := Finset.le_max' S ‖z‖ hz_mem
        linarith [le_max_left m 0]
      · rw [Finset.not_nonempty_iff_eq_empty] at hS
        refine ⟨1 / 2, by norm_num, by norm_num, fun z hz _ hf0 ↦ ?_⟩
        have hz_mem : ‖z‖ ∈ S := Finset.mem_filter.mpr
          ⟨Finset.mem_image_of_mem norm
            (hfin.mem_toFinset.mpr ⟨ball_subset_closedBall hz, hf0⟩),
            mem_ball_zero_iff.mp hz⟩
        rw [hS] at hz_mem; exact Finset.notMem_empty _ hz_mem
    obtain ⟨ρ₀, hρ₀0, hρ₀1, hno_ann⟩ := hex_ρ0
    let ρ : ℕ → ℝ := fun n ↦ max ((ρ₀ + 1) / 2) (1 - 1 / ((n : ℝ) + 2))
    have hρ_gt : ∀ n, ρ₀ < ρ n := fun n ↦
      (by linarith : ρ₀ < (ρ₀ + 1) / 2).trans_le (le_max_left _ _)
    have hρ_lt1 : ∀ n, ρ n < 1 := fun n ↦ max_lt (by linarith) (by
      have : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
      linarith)
    have hρ_pos : ∀ n, 0 < ρ n := fun n ↦ hρ₀0.trans (hρ_gt n)
    have hρ_lim : Tendsto ρ atTop (𝓝 1) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' ?_ tendsto_const_nhds
        (Eventually.of_forall fun n ↦ le_max_right _ _)
        (Eventually.of_forall fun n ↦ (hρ_lt1 n).le)
      have h0 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (𝓝 0) := by
        have h1 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
          (tendsto_add_atTop_nat 1)
        refine h1.congr fun n ↦ ?_
        dsimp only [Function.comp_apply]; push_cast; ring_nf
      simpa using tendsto_const_nhds.sub h0
    -- For each `n`, prove the `H¹` Carleson bound for `f_n z := f (ρ n * z)`.
    have hstep_n : ∀ n : ℕ,
        ∫⁻ z in ball (0 : ℂ) 1, ‖f ((ρ n : ℂ) * z)‖ₑ ∂ν ≤
          (diskCarlesonConst : ℝ≥0∞) * K *
            ∫⁻ s : UnitAddCircle, ‖f ((ρ n : ℂ) * (AddCircle.toCircle s : ℂ))‖ₑ := by
      intro n
      let fn : ℂ → ℂ := fun z ↦ f ((ρ n : ℂ) * z)
      have hRn : 1 < R / ρ n := (one_lt_div (hρ_pos n)).mpr ((hρ_lt1 n).trans hR)
      have hfn_diff : DifferentiableOn ℂ fn (ball (0 : ℂ) (R / ρ n)) := by
        refine hf.comp ((differentiableOn_const _).mul differentiableOn_id) fun z hz ↦ ?_
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (hρ_pos n).le]
        exact (lt_div_iff₀' (hρ_pos n)).mp (mem_ball_zero_iff.mp hz)
      have hfn_no : ∀ z ∈ sphere (0 : ℂ) 1, fn z ≠ 0 := by
        intro z hz
        have hw : (ρ n : ℂ) * z ∈ ball (0 : ℂ) 1 := by
          rw [mem_ball_zero_iff, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (hρ_pos n).le, mem_sphere_zero_iff_norm.mp hz, mul_one]
          exact hρ_lt1 n
        have hgt : ρ₀ < ‖(ρ n : ℂ) * z‖ := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hρ_pos n).le,
            mem_sphere_zero_iff_norm.mp hz, mul_one]
          exact hρ_gt n
        exact hno_ann _ hw hgt
      have hfn_ne : ∃ z ∈ ball (0 : ℂ) (R / ρ n), fn z ≠ 0 :=
        ⟨1, by rw [mem_ball_zero_iff, norm_one]; exact hRn, hfn_no 1 (by simp)⟩
      obtain ⟨A, g, R', hR', hA, hg_diff, hg_ne, hfac⟩ :=
        exists_finite_zeros_factorization_ball hRn hfn_diff hfn_ne hfn_no
      have hsc : IsSimplyConnected (ball (0 : ℂ) R') :=
        have : ContractibleSpace (ball (0 : ℂ) R') :=
          (convex_ball (0 : ℂ) R').contractibleSpace (nonempty_ball.mpr (by linarith))
        SimplyConnectedSpace.ofContractible _
      obtain ⟨L, hL_diff, hL_exp⟩ := TauCeti.exists_differentiableOn_eqOn_exp_comp hsc
        isOpen_ball hg_diff (by rintro ⟨z, hz, h0⟩; exact hg_ne z hz h0)
      let h₂ : ℂ → ℂ := fun z ↦ Complex.exp (L z / 2)
      let h₁ : ℂ → ℂ := fun z ↦ blaschkeProduct 1 A z * h₂ z
      have hh₂_diff : DiffContOnCl ℂ h₂ (ball (0 : ℂ) 1) := by
        have hd : DifferentiableOn ℂ h₂ (ball (0 : ℂ) R') := (hL_diff.div_const 2).cexp
        exact ⟨hd.mono (ball_subset_ball hR'.le),
          hd.continuousOn.mono
            (by rw [closure_ball 0 one_ne_zero]; exact closedBall_subset_ball hR')⟩
      have hB_diff : DiffContOnCl ℂ (blaschkeProduct 1 A) (ball (0 : ℂ) 1) := by
        have hd := differentiableOn_blaschkeProduct_closedBall 1
          (isUnitDiscBlaschkeZeros_iff.mpr hA)
        exact ⟨hd.mono ball_subset_closedBall,
          hd.continuousOn.mono (by rw [closure_ball 0 one_ne_zero])⟩
      have hh₁_diff : DiffContOnCl ℂ h₁ (ball (0 : ℂ) 1) :=
        ⟨hB_diff.differentiableOn.mul hh₂_diff.differentiableOn,
          hB_diff.continuousOn.mul hh₂_diff.continuousOn⟩
      have hprod : ∀ z ∈ closedBall (0 : ℂ) 1, fn z = h₁ z * h₂ z := fun z hz ↦ by
        dsimp only [h₁, h₂]
        rw [hfac z hz, mul_assoc, ← Complex.exp_add, add_halves]
        exact congrArg (blaschkeProduct 1 A z * ·)
          ((hL_exp (closedBall_subset_ball hR' hz)).symm)
      have hbd_sq : ∀ s : UnitAddCircle,
          ‖h₁ (AddCircle.toCircle s : ℂ)‖ₑ ^ (2 : ℝ) =
            ‖fn (AddCircle.toCircle s : ℂ)‖ₑ ∧
          ‖h₂ (AddCircle.toCircle s : ℂ)‖ₑ ^ (2 : ℝ) =
            ‖fn (AddCircle.toCircle s : ℂ)‖ₑ := by
        intro s
        let w : ℂ := (AddCircle.toCircle s : ℂ)
        have hw_sph : w ∈ sphere (0 : ℂ) 1 := mem_sphere_zero_iff_norm.mpr (Circle.norm_coe _)
        have hw_cl : w ∈ closedBall (0 : ℂ) 1 := sphere_subset_closedBall hw_sph
        have hB1 : ‖blaschkeProduct 1 A w‖ = 1 :=
          norm_blaschkeProduct_eq_one 1 (isUnitDiscBlaschkeZeros_iff.mpr hA) hw_sph
        have hh1_eq : ‖h₁ w‖ₑ = ‖h₂ w‖ₑ := by
          dsimp only [h₁]
          rw [eNorm_mul, ← ofReal_norm, hB1, ENNReal.ofReal_one, one_mul]
        have hh2_sq : ‖h₂ w‖ₑ ^ (2 : ℝ) = ‖fn w‖ₑ := by
          have hrp : ‖h₂ w‖ₑ ^ (2 : ℝ) = ‖h₂ w‖ₑ ^ (2 : ℕ) :=
            ENNReal.rpow_natCast _ 2
          rw [hprod w hw_cl, eNorm_mul, hh1_eq, hrp, sq]
        exact ⟨by rw [hh1_eq, hh2_sq], hh2_sq⟩
      have h1_emb := lintegral_sq_le_carleson_h2 hν hh₁_diff
      have h2_emb := lintegral_sq_le_carleson_h2 hν hh₂_diff
      have hamgm : ∀ z ∈ ball (0 : ℂ) 1,
          2 * ‖fn z‖ₑ ≤ ‖h₁ z‖ₑ ^ (2 : ℝ) + ‖h₂ z‖ₑ ^ (2 : ℝ) := by
        intro z hz
        have hrp1 : ‖h₁ z‖ₑ ^ (2 : ℝ) = ‖h₁ z‖ₑ ^ (2 : ℕ) :=
          ENNReal.rpow_natCast _ 2
        have hrp2 : ‖h₂ z‖ₑ ^ (2 : ℝ) = ‖h₂ z‖ₑ ^ (2 : ℕ) :=
          ENNReal.rpow_natCast _ 2
        rw [hprod z (ball_subset_closedBall hz), eNorm_mul, hrp1, hrp2,
          ← ofReal_norm, ← ofReal_norm,
          show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
          ← ENNReal.ofReal_mul (norm_nonneg _), ← ENNReal.ofReal_mul (by norm_num),
          ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_pow (norm_nonneg _),
          ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
        exact ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg (‖h₁ z‖ - ‖h₂ z‖)])
      have h2_le : 2 * ∫⁻ z in ball (0 : ℂ) 1, ‖fn z‖ₑ ∂ν ≤
          2 * ((diskCarlesonConst : ℝ≥0∞) * K *
            ∫⁻ s : UnitAddCircle, ‖fn (AddCircle.toCircle s : ℂ)‖ₑ) := by
        have hh1_meas : AEMeasurable (fun z ↦ ‖h₁ z‖ₑ ^ (2 : ℝ))
            (ν.restrict (ball (0 : ℂ) 1)) :=
          ((hh₁_diff.continuousOn.mono subset_closure).eNorm.aemeasurable
            measurableSet_ball).pow_const 2
        calc 2 * ∫⁻ z in ball (0 : ℂ) 1, ‖fn z‖ₑ ∂ν
            = ∫⁻ z in ball (0 : ℂ) 1, 2 * ‖fn z‖ₑ ∂ν :=
              (lintegral_const_mul' _ _ (by simp)).symm
          _ ≤ ∫⁻ z in ball (0 : ℂ) 1,
                (‖h₁ z‖ₑ ^ (2 : ℝ) + ‖h₂ z‖ₑ ^ (2 : ℝ)) ∂ν :=
              setLIntegral_mono' measurableSet_ball hamgm
          _ = (∫⁻ z in ball (0 : ℂ) 1, ‖h₁ z‖ₑ ^ (2 : ℝ) ∂ν) +
                (∫⁻ z in ball (0 : ℂ) 1, ‖h₂ z‖ₑ ^ (2 : ℝ) ∂ν) :=
              lintegral_add_left' hh1_meas _
          _ ≤ ((diskCarlesonConst : ℝ≥0∞) * K *
                ∫⁻ s : UnitAddCircle, ‖h₁ (AddCircle.toCircle s : ℂ)‖ₑ ^ (2 : ℝ)) +
              ((diskCarlesonConst : ℝ≥0∞) * K *
                ∫⁻ s : UnitAddCircle, ‖h₂ (AddCircle.toCircle s : ℂ)‖ₑ ^ (2 : ℝ)) :=
              add_le_add h1_emb h2_emb
          _ = 2 * ((diskCarlesonConst : ℝ≥0∞) * K *
                ∫⁻ s : UnitAddCircle, ‖fn (AddCircle.toCircle s : ℂ)‖ₑ) := by
              simp_rw [(hbd_sq _).1, (hbd_sq _).2]; ring
      have hinv2 :
          ((2 : ℝ≥0∞)⁻¹) * (2 * ∫⁻ z in ball (0 : ℂ) 1, ‖fn z‖ₑ ∂ν) ≤
          ((2 : ℝ≥0∞)⁻¹) * (2 * ((diskCarlesonConst : ℝ≥0∞) * K *
            ∫⁻ s : UnitAddCircle, ‖fn (AddCircle.toCircle s : ℂ)‖ₑ)) :=
        mul_le_mul_right h2_le _
      rw [← mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by simp), one_mul,
        ← mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by simp), one_mul] at hinv2
      exact hinv2
    have hcont_f : ContinuousOn f (closedBall (0 : ℂ) 1) :=
      hf.continuousOn.mono (closedBall_subset_ball hR)
    have hlim_lhs : ∀ z ∈ ball (0 : ℂ) 1,
        ‖f z‖ₑ ≤ liminf (fun n ↦ ‖f ((ρ n : ℂ) * z)‖ₑ) atTop := by
      intro z hz
      have htend : Tendsto (fun n ↦ ‖f ((ρ n : ℂ) * z)‖ₑ) atTop (𝓝 ‖f z‖ₑ) := by
        have h1 : Tendsto (fun n ↦ (ρ n : ℂ) * z) atTop (𝓝 z) := by
          simpa using (Complex.continuous_ofReal.tendsto 1 |>.comp hρ_lim).mul tendsto_const_nhds
        have h2 : ContinuousAt f z :=
          (hf.continuousOn.continuousAt (isOpen_ball.mem_nhds (ball_subset_ball hR.le hz)))
        exact (continuous_eNorm.tendsto _).comp (h2.tendsto.comp h1)
      exact le_of_eq htend.liminf_eq.symm
    have hmeas_n : ∀ n,
        AEMeasurable (fun z : ℂ ↦ ‖f ((ρ n : ℂ) * z)‖ₑ)
          (ν.restrict (ball (0 : ℂ) 1)) := by
      intro n
      have hcont_n :
          ContinuousOn (fun z : ℂ ↦ ‖f ((ρ n : ℂ) * z)‖ₑ) (ball (0 : ℂ) 1) := by
        refine continuous_eNorm.comp_continuousOn ?_
        refine hf.continuousOn.comp (continuousOn_const.mul continuousOn_id) fun z hz ↦ ?_
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hρ_pos n).le]
        have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
        nlinarith [hρ_lt1 n, norm_nonneg z]
      exact hcont_n.aemeasurable measurableSet_ball
    obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hcont_f
    have hrhs_tend : Tendsto
        (fun n ↦ ∫⁻ s : UnitAddCircle,
          ‖f ((ρ n : ℂ) * (AddCircle.toCircle s : ℂ))‖ₑ)
        atTop (𝓝 (∫⁻ s : UnitAddCircle, ‖f (AddCircle.toCircle s : ℂ)‖ₑ)) := by
      refine tendsto_lintegral_of_dominated_convergence (fun _ ↦ ENNReal.ofReal M)
        (fun n ↦ ?_) (fun n ↦ Eventually.of_forall fun s ↦ ?_) ?_
        (Eventually.of_forall fun s ↦ ?_)
      · have hc : Continuous (fun s : UnitAddCircle ↦
            ‖f ((ρ n : ℂ) * (AddCircle.toCircle s : ℂ))‖ₑ) := by
          refine continuous_eNorm.comp ?_
          refine hcont_f.comp_continuous
            (continuous_const.mul (continuous_subtypeVal.comp AddCircle.continuous_toCircle))
            fun s ↦ ?_
          rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (hρ_pos n).le, Circle.norm_coe, mul_one]
          exact (hρ_lt1 n).le
        exact hc.measurable
      · dsimp only
        rw [← ofReal_norm]
        apply ENNReal.ofReal_le_ofReal
        refine hM ((ρ n : ℂ) * (AddCircle.toCircle s : ℂ)) ?_
        rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (hρ_pos n).le, Circle.norm_coe, mul_one]
        exact (hρ_lt1 n).le
      · rw [lintegral_const]
        exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top volume _)
      · have h1 : Tendsto (fun n ↦ (ρ n : ℂ) * (AddCircle.toCircle s : ℂ)) atTop
            (𝓝 (AddCircle.toCircle s : ℂ)) := by
          simpa using (Complex.continuous_ofReal.tendsto 1 |>.comp hρ_lim).mul tendsto_const_nhds
        have h2 : ContinuousAt f (AddCircle.toCircle s : ℂ) :=
          hf.continuousOn.continuousAt (isOpen_ball.mem_nhds
            (by rw [mem_ball_zero_iff, Circle.norm_coe]; exact hR))
        exact (continuous_eNorm.tendsto _).comp (h2.tendsto.comp h1)
    have hrhs_mul : Tendsto
        (fun n ↦ (diskCarlesonConst : ℝ≥0∞) * K *
          ∫⁻ s : UnitAddCircle, ‖f ((ρ n : ℂ) * (AddCircle.toCircle s : ℂ))‖ₑ)
        atTop (𝓝 ((diskCarlesonConst : ℝ≥0∞) * K *
          ∫⁻ s : UnitAddCircle, ‖f (AddCircle.toCircle s : ℂ)‖ₑ)) :=
      ENNReal.Tendsto.const_mul hrhs_tend
        (Or.inr (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.coe_ne_top))
    calc ∫⁻ z in ball (0 : ℂ) 1, ‖f z‖ₑ ∂ν
        ≤ ∫⁻ z in ball (0 : ℂ) 1,
            liminf (fun n ↦ ‖f ((ρ n : ℂ) * z)‖ₑ) atTop ∂ν :=
          setLIntegral_mono' measurableSet_ball hlim_lhs
      _ ≤ liminf (fun n ↦
            ∫⁻ z in ball (0 : ℂ) 1, ‖f ((ρ n : ℂ) * z)‖ₑ ∂ν) atTop :=
          lintegral_liminf_le' hmeas_n
      _ ≤ liminf (fun n ↦ (diskCarlesonConst : ℝ≥0∞) * K *
            ∫⁻ s : UnitAddCircle,
              ‖f ((ρ n : ℂ) * (AddCircle.toCircle s : ℂ))‖ₑ) atTop :=
          liminf_le_liminf (Eventually.of_forall hstep_n)
      _ = (diskCarlesonConst : ℝ≥0∞) * K *
            ∫⁻ s : UnitAddCircle, ‖f (AddCircle.toCircle s : ℂ)‖ₑ :=
          hrhs_mul.liminf_eq

end CarlesonEmbeddings

end Complex
