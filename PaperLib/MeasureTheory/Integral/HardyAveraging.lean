module

public import PaperLib.MeasureTheory.Integral.TwoWeightHardy.Bradley
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.MeasureTheory.Integral.HolderEquality
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Layercake
import TauCeti.Analysis.SpecialFunctions.Pow.Integral

/-!
# Hardy Averaging Operator on `(0, κ]`, Layer-Cake Stopping, Exact IBP, and Melas Inequality

This module develops the theory of the one-dimensional Hardy averaging operator
`hardyAvg h t = t⁻¹ * hardyOp h t` on `(0, κ]` for nonnegative antitone functions `h` in `L^p`:

1. **Core operator API and monotonicity/continuity**: `hardyAvg`, basic evaluation lemmas,
   lower-exponent integrability `integrableOn_of_integrableOn_rpow` and
   `integrableOn_rpow_of_integrableOn_rpow`, pointwise domination `h t ≤ hardyAvg h t`,
   antitonicity and continuity of `hardyAvg h` on `(0, κ]`, and strictness when `h` is not
   almost everywhere constant.
2. **Layer-cake stopping identity, exact Hardy IBP, `L^p` bound, and Melas `(p, β)` inequality**:
   exact superlevel structure `{t ∈ (0, κ] | lam < hardyAvg h t}` and the stopping identity
   `ENNReal.ofReal lam * volume E_lam = ∫⁻ t in E_lam, ENNReal.ofReal (h t)`; truncation + Tonelli
   + Young's inequality yielding `hardyAvg_integrableOn_rpow` and the sharp Hardy `L^p` bound
   `integral_rpow_hardyAvg_le_hardy`; the exact integration-by-parts identity
   `hardyAvg_ibp_identity`; and Melas's one-parameter inequality `melas_hardyAvg_ineq` (with
   rearranged upper bound `integral_rpow_hardyAvg_le_melas`).
3. **Power-law extremizer family and concrete witnesses**: `hardyPowerProfile c ε t`, its
   monotonicity, exact `L^1`/`L^p` integrals, eigenfunction identity
   `hardyAvg (hardyPowerProfile c ε) t = ε * hardyPowerProfile c ε t`, equality attainment in
   Melas's inequality at `β = ε - 1`, a non-vacuity strict-inequality witness on `(0, 1]`, and a
   sharpness counterexample `hardyPowerProfile 1 2` outside `L^2((0, 1])`.

## Main declarations

- `MeasureTheory.hardyAvg`, `MeasureTheory.hardyAvg_def`, `MeasureTheory.hardyAvg_of_nonpos`,
  `MeasureTheory.hardyAvg_zero`, `MeasureTheory.hardyAvg_eq_div`, `MeasureTheory.hardyAvg_const`,
  `MeasureTheory.hardyAvg_nonneg`
- `MeasureTheory.integrableOn_of_integrableOn_rpow`,
  `MeasureTheory.integrableOn_rpow_of_integrableOn_rpow`, `MeasureTheory.le_hardyAvg`,
  `MeasureTheory.antitoneOn_hardyAvg`, `MeasureTheory.continuousOn_hardyAvg`,
  `MeasureTheory.aestronglyMeasurable_hardyAvg`, `MeasureTheory.exists_lt_of_not_ae_const_Ioc`,
  `MeasureTheory.not_ae_const_Ioc_of_rpow_integral_gt`,
  `MeasureTheory.hardyAvg_endpoint_lt_of_not_ae_const`,
  `MeasureTheory.integral_rpow_lt_integral_rpow_hardyAvg`
- `MeasureTheory.hardyAvg_superlevel_eq_empty_or_Ioo`,
  `MeasureTheory.hardyAvg_superlevel_stopping_lintegral`,
  `MeasureTheory.hardyAvg_integrableOn_rpow`,
  `MeasureTheory.integral_rpow_hardyAvg_le_hardy`,
  `MeasureTheory.integrableOn_hardyAvg_rpow_mul`,
  `MeasureTheory.hardyAvg_ibp_identity`,
  `MeasureTheory.melas_hardyAvg_ineq`,
  `MeasureTheory.integral_rpow_hardyAvg_le_melas`
- `MeasureTheory.hardyPowerProfile`, `MeasureTheory.hardyPowerProfile_def`,
  `MeasureTheory.hardyPowerProfile_pos`, `MeasureTheory.antitoneOn_hardyPowerProfile`,
  `MeasureTheory.integrableOn_hardyPowerProfile`, `MeasureTheory.integral_hardyPowerProfile`,
  `MeasureTheory.integrableOn_rpow_hardyPowerProfile`,
  `MeasureTheory.integral_rpow_hardyPowerProfile`,
  `MeasureTheory.hardyAvg_hardyPowerProfile`,
  `MeasureTheory.melas_hardyAvg_ineq_eq_powerProfile`,
  `MeasureTheory.integral_rpow_hardyAvg_eq_melas_powerProfile`,
  `MeasureTheory.hardyAvg_strict_step_witness`,
  `MeasureTheory.not_integrableOn_sq_hardyPowerProfile`
-/

@[expose] public section

namespace MeasureTheory

open Filter Set
open scoped ENNReal Topology

/-! ### Private Measure-Theoretic Helpers on Half-Open Intervals -/

private lemma exists_mem_Ioc_of_ae {a b : ℝ} (hab : a < b) {P : ℝ → Prop}
    (hP : ∀ᵐ s ∂volume.restrict (Ioc a b), P s) : ∃ s ∈ Ioc a b, P s := by
  have hfreq : ∃ᵐ s ∂volume.restrict (Ioc a b), s ∈ Ioc a b ∧ P s := by
    rw [frequently_ae_iff]
    intro hnull
    have hpos : volume.restrict (Ioc a b) univ ≠ 0 := by
      rw [Measure.restrict_apply_univ, Real.volume_Ioc, ne_eq, ENNReal.ofReal_eq_zero]
      exact not_le.mpr (sub_pos.mpr hab)
    apply hpos
    refine measure_mono_null
      (t := {s | ¬ (s ∈ Ioc a b ∧ P s)} ∪ {s | s ∈ Ioc a b ∧ P s})
      (fun s _ ↦ by
        by_cases hs : s ∈ Ioc a b ∧ P s
        · exact Or.inr hs
        · exact Or.inl hs)
      (measure_union_null ?_ hnull)
    rw [← ae_iff]
    exact (ae_restrict_mem measurableSet_Ioc).and hP
  obtain ⟨s, hs, hPs⟩ := hfreq.exists
  exact ⟨s, hs, hPs⟩

private lemma setIntegral_Ioc_le_mul {a b c : ℝ} {f : ℝ → ℝ} (hab : a ≤ b)
    (hf : IntegrableOn f (Ioc a b)) (hle : ∀ s ∈ Ioc a b, f s ≤ c) :
    ∫ s in Ioc a b, f s ≤ (b - a) * c := by
  have h := setIntegral_mono_on hf (integrableOn_const (by simp)) measurableSet_Ioc hle
  simpa [setIntegral_const, Measure.real_def, Real.volume_Ioc,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hab), smul_eq_mul] using h

private lemma mul_le_setIntegral_Ioc {a b c : ℝ} {f : ℝ → ℝ} (hab : a ≤ b)
    (hf : IntegrableOn f (Ioc a b)) (hle : ∀ s ∈ Ioc a b, c ≤ f s) :
    (b - a) * c ≤ ∫ s in Ioc a b, f s := by
  have h := setIntegral_mono_on (integrableOn_const (by simp)) hf measurableSet_Ioc hle
  simpa [setIntegral_const, Measure.real_def, Real.volume_Ioc,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hab), smul_eq_mul] using h

private lemma integral_Ioc_add_Ioc {a b c : ℝ} {f : ℝ → ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    (hf : IntegrableOn f (Ioc a c)) :
    ∫ s in Ioc a c, f s = (∫ s in Ioc a b, f s) + ∫ s in Ioc b c, f s := by
  rw [← setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
    (hf.mono_set (Ioc_subset_Ioc_right hbc)) (hf.mono_set (Ioc_subset_Ioc_left hab)),
    Ioc_union_Ioc_eq_Ioc hab hbc]

/-! ### Section 1: Hardy Averaging Operator and Basic API -/

section HardyAvgAPI

/-- The Hardy averaging operator on `(0, ∞)`, defined by `t⁻¹ * hardyOp h t`. -/
noncomputable def hardyAvg (h : ℝ → ℝ) (t : ℝ) : ℝ :=
  t⁻¹ * hardyOp h t

/-- Definitional formula for `hardyAvg`. -/
theorem hardyAvg_def (h : ℝ → ℝ) (t : ℝ) : hardyAvg h t = t⁻¹ * hardyOp h t :=
  rfl

/-- For `t ≤ 0`, `hardyAvg h t = 0`. -/
@[simp, grind =]
theorem hardyAvg_of_nonpos (h : ℝ → ℝ) {t : ℝ} (ht : t ≤ 0) : hardyAvg h t = 0 := by
  simp [hardyAvg_def, hardyOp_of_nonpos h ht]

/-- `hardyAvg 0 t = 0` for all `t : ℝ`. -/
@[simp, grind =]
theorem hardyAvg_zero (t : ℝ) : hardyAvg 0 t = 0 := by
  simp [hardyAvg_def]

/-- For `0 ≤ t`, `hardyAvg h t = t⁻¹ * ∫ s in (0 : ℝ)..t, h s`. -/
theorem hardyAvg_eq_div (h : ℝ → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    hardyAvg h t = t⁻¹ * ∫ s in (0 : ℝ)..t, h s := by
  rw [hardyAvg_def, hardyOp_def, intervalIntegral.integral_of_le ht,
    setIntegral_congr_set Ioo_ae_eq_Ioc.symm]

/-- On a constant function `c`, `hardyAvg (fun _ ↦ c) t = c` for `t > 0`. -/
theorem hardyAvg_const (c : ℝ) {t : ℝ} (ht : 0 < t) : hardyAvg (fun _ ↦ c) t = c := by
  rw [hardyAvg_eq_div _ ht.le, intervalIntegral.integral_const, sub_zero, smul_eq_mul,
    ← mul_assoc, inv_mul_cancel₀ ht.ne', one_mul]

/-- Nonnegativity of `hardyAvg h t` when `h ≥ 0` on `(0, t]`. -/
theorem hardyAvg_nonneg {h : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hh : ∀ s ∈ Ioc 0 t, 0 ≤ h s) : 0 ≤ hardyAvg h t := by
  rw [hardyAvg_def, hardyOp_def]
  refine mul_nonneg (inv_nonneg.mpr ht) ?_
  rw [setIntegral_congr_set Ioo_ae_eq_Ioc]
  exact setIntegral_nonneg measurableSet_Ioc hh

end HardyAvgAPI

/-! ### Section 2: Integrability, Monotonicity, Continuity, and Strictness -/

section AntitoneProperties

variable {κ p q : ℝ} {h : ℝ → ℝ}

/-- If `1 ≤ q ≤ p` and `0 ≤ h` on `(0, κ]` with `h ^ p` integrable on `(0, κ]`, then `h ^ q` is
integrable on `(0, κ]`. -/
theorem integrableOn_rpow_of_integrableOn_rpow (hq : 1 ≤ q) (hqp : q ≤ p)
    (hh_nn : ∀ t ∈ Ioc 0 κ, 0 ≤ h t) (hmeas : AEStronglyMeasurable h (volume.restrict (Ioc 0 κ)))
    (hp_int : IntegrableOn (fun t ↦ h t ^ p) (Ioc 0 κ)) :
    IntegrableOn (fun t ↦ h t ^ q) (Ioc 0 κ) := by
  have hdom : IntegrableOn (fun t ↦ (1 : ℝ) + h t ^ p) (Ioc 0 κ) :=
    (integrableOn_const (by simp)).add hp_int
  refine hdom.mono' ((hmeas.aemeasurable.pow_const q).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  have hht := hh_nn t ht
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hht q)]
  rcases le_or_gt (h t) 1 with h1 | h1
  · exact le_add_of_le_of_nonneg (Real.rpow_le_one hht h1 (zero_le_one.trans hq))
      (Real.rpow_nonneg hht p)
  · exact le_add_of_nonneg_of_le zero_le_one (Real.rpow_le_rpow_of_exponent_le h1.le hqp)

/-- If `1 < p`, `h` is nonnegative and antitone on `(0, κ]`, and `h ^ p` is integrable on
`(0, κ]`, then `h` is integrable on `(0, κ]`. -/
theorem integrableOn_of_integrableOn_rpow (hp : 1 < p)
    (hh_nn : ∀ t ∈ Ioc 0 κ, 0 ≤ h t) (hh_anti : AntitoneOn h (Ioc 0 κ))
    (hp_int : IntegrableOn (fun t ↦ h t ^ p) (Ioc 0 κ)) :
    IntegrableOn h (Ioc 0 κ) := by
  have hmeas : AEStronglyMeasurable h (volume.restrict (Ioc 0 κ)) :=
    (aemeasurable_restrict_of_antitoneOn measurableSet_Ioc hh_anti).aestronglyMeasurable
  simpa only [Real.rpow_one] using
    integrableOn_rpow_of_integrableOn_rpow le_rfl hp.le hh_nn hmeas hp_int

/-- For `h` antitone and integrable on `(0, κ]`, `h t ≤ hardyAvg h t` for every `t ∈ (0, κ]`. -/
theorem le_hardyAvg (hh_anti : AntitoneOn h (Ioc 0 κ))
    (hh_int : IntegrableOn h (Ioc 0 κ)) {t : ℝ} (ht : t ∈ Ioc 0 κ) :
    h t ≤ hardyAvg h t := by
  have hle : t * h t ≤ ∫ s in Ioc 0 t, h s := by
    simpa only [sub_zero] using mul_le_setIntegral_Ioc ht.1.le
      (hh_int.mono_set (Ioc_subset_Ioc_right ht.2)) fun s hs ↦
        hh_anti (Ioc_subset_Ioc_right ht.2 hs) ht hs.2
  rw [hardyAvg_eq_div h ht.1.le, intervalIntegral.integral_of_le ht.1.le,
    ← mul_le_mul_iff_right₀ ht.1, ← mul_assoc, mul_inv_cancel₀ ht.1.ne', one_mul]
  exact hle

/-- If `h` is antitone and integrable on `(0, κ]`, then `hardyAvg h` is antitone on `(0, κ]`. -/
theorem antitoneOn_hardyAvg (hh_anti : AntitoneOn h (Ioc 0 κ))
    (hh_int : IntegrableOn h (Ioc 0 κ)) : AntitoneOn (hardyAvg h) (Ioc 0 κ) := by
  intro a ha b hb hab
  rcases eq_or_lt_of_le hab with rfl | _
  · exact le_rfl
  have hsplit := integral_Ioc_add_Ioc ha.1.le hab (hh_int.mono_set (Ioc_subset_Ioc_right hb.2))
  have h_upper := setIntegral_Ioc_le_mul hab
    (hh_int.mono_set (Ioc_subset_Ioc ha.1.le hb.2)) fun s hs ↦
      hh_anti ha (Ioc_subset_Ioc ha.1.le hb.2 hs) hs.1.le
  have h_lower : a * h a ≤ ∫ s in Ioc 0 a, h s := by
    simpa only [sub_zero] using mul_le_setIntegral_Ioc ha.1.le
      (hh_int.mono_set (Ioc_subset_Ioc_right ha.2)) fun s hs ↦
        hh_anti (Ioc_subset_Ioc_right ha.2 hs) ha hs.2
  have hcross : a * ∫ s in Ioc 0 b, h s ≤ b * ∫ s in Ioc 0 a, h s := by
    rw [hsplit, mul_add]
    have h_ab : a * ∫ s in Ioc a b, h s ≤ (b - a) * ∫ s in Ioc 0 a, h s := calc
      a * ∫ s in Ioc a b, h s ≤ a * ((b - a) * h a) := mul_le_mul_of_nonneg_left h_upper ha.1.le
      _ = (b - a) * (a * h a) := by ring
      _ ≤ (b - a) * ∫ s in Ioc 0 a, h s :=
          mul_le_mul_of_nonneg_left h_lower (sub_nonneg.mpr hab)
    linarith
  rw [hardyAvg_eq_div h hb.1.le, hardyAvg_eq_div h ha.1.le,
    intervalIntegral.integral_of_le hb.1.le, intervalIntegral.integral_of_le ha.1.le,
    ← mul_le_mul_iff_left₀ ha.1, ← mul_le_mul_iff_left₀ hb.1]
  have hL : b⁻¹ * (∫ s in Ioc 0 b, h s) * a * b = a * ∫ s in Ioc 0 b, h s := by
    field_simp [hb.1.ne']
  have hR : a⁻¹ * (∫ s in Ioc 0 a, h s) * a * b = b * ∫ s in Ioc 0 a, h s := by
    field_simp [ha.1.ne']
  linarith

/-- If `h` is integrable on `(0, κ]`, then `hardyAvg h` is continuous on `(0, κ]`. -/
theorem continuousOn_hardyAvg (hκ : 0 < κ) (hh_int : IntegrableOn h (Ioc 0 κ)) :
    ContinuousOn (hardyAvg h) (Ioc 0 κ) := by
  have hI : IntervalIntegrable h volume 0 κ :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hκ.le).mpr hh_int
  have hprim : ContinuousOn (fun t ↦ ∫ s in (0 : ℝ)..t, h s) (Ioc 0 κ) := by
    have hcont :=
      intervalIntegral.continuousOn_primitive_interval' hI (left_mem_uIcc (a := (0 : ℝ)) (b := κ))
    rw [uIcc_of_le hκ.le] at hcont
    exact hcont.mono Ioc_subset_Icc_self
  have hdiv : ContinuousOn (fun t : ℝ ↦ t⁻¹ * ∫ s in (0 : ℝ)..t, h s) (Ioc 0 κ) :=
    (continuousOn_inv₀.mono fun _ (ht : _ ∈ Ioc 0 κ) ↦ ht.1.ne').mul hprim
  exact hdiv.congr fun t ht ↦ hardyAvg_eq_div h ht.1.le

/-- If `h` is integrable on `(0, κ]`, then `hardyAvg h` is a.e. strongly measurable on `(0, κ]`. -/
theorem aestronglyMeasurable_hardyAvg (hκ : 0 < κ) (hh_int : IntegrableOn h (Ioc 0 κ)) :
    AEStronglyMeasurable (hardyAvg h) (volume.restrict (Ioc 0 κ)) :=
  (continuousOn_hardyAvg hκ hh_int).aestronglyMeasurable measurableSet_Ioc

/-- If `h` is antitone on `(0, κ]` and not almost everywhere constant on `(0, κ]`, then there
exist `0 < a < b < κ` with `h b < h a`. -/
theorem exists_lt_of_not_ae_const_Ioc (hκ : 0 < κ) (hh_anti : AntitoneOn h (Ioc 0 κ))
    (h_not_const : ¬ ∃ c : ℝ, ∀ᵐ t ∂volume.restrict (Ioc 0 κ), h t = c) :
    ∃ a b : ℝ, 0 < a ∧ a < b ∧ b < κ ∧ h b < h a := by
  by_contra hnone
  push Not at hnone
  have hconst_Ioo : ∀ a b : ℝ, 0 < a → a < b → b < κ → h b = h a := fun a b ha hab hb ↦
    le_antisymm (hh_anti ⟨ha, (hab.trans hb).le⟩ ⟨ha.trans hab, hb.le⟩ hab.le) (hnone a b ha hab hb)
  refine h_not_const ⟨h (κ / 2), ?_⟩
  have hne : ∀ᵐ t ∂volume.restrict (Ioc 0 κ), t ≠ κ := by
    rw [ae_iff, Measure.restrict_apply' measurableSet_Ioc]
    exact measure_mono_null inter_subset_left (by simp)
  filter_upwards [ae_restrict_mem measurableSet_Ioc, hne] with t ht htk
  rcases lt_trichotomy t (κ / 2) with hlt | rfl | hgt
  · exact (hconst_Ioo t (κ / 2) ht.1 hlt (by linarith)).symm
  · rfl
  · exact hconst_Ioo (κ / 2) t (by linarith) hgt (lt_of_le_of_ne ht.2 htk)

/-- If `κ ^ (1 - q) * (∫ h) ^ q < ∫ h ^ q` on `(0, κ]` (`0 ≤ h`), then `h` is not almost
everywhere constant on `(0, κ]`. -/
theorem not_ae_const_Ioc_of_rpow_integral_gt (hκ : 0 < κ)
    (hh_nn : ∀ t ∈ Ioc 0 κ, 0 ≤ h t)
    (hlt : κ ^ (1 - q) * (∫ t in Ioc 0 κ, h t) ^ q < ∫ t in Ioc 0 κ, h t ^ q) :
    ¬ ∃ c : ℝ, ∀ᵐ t ∂volume.restrict (Ioc 0 κ), h t = c := by
  rintro ⟨c, hc⟩
  obtain ⟨t, ht, htc⟩ := exists_mem_Ioc_of_ae hκ hc
  have hc_nn : 0 ≤ c := htc ▸ hh_nn t ht
  have hint1 : ∫ t in Ioc 0 κ, h t = κ * c := by
    rw [integral_congr_ae hc, setIntegral_const, Measure.real_def, Real.volume_Ioc, sub_zero,
      ENNReal.toReal_ofReal hκ.le, smul_eq_mul]
  have hintq : ∫ t in Ioc 0 κ, h t ^ q = κ * c ^ q := by
    rw [integral_congr_ae (hc.mono fun _ ht ↦ by rw [ht]), setIntegral_const, Measure.real_def,
      Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal hκ.le, smul_eq_mul]
  rw [hint1, hintq, Real.mul_rpow hκ.le hc_nn, ← mul_assoc, ← Real.rpow_add hκ,
    show 1 - q + q = (1 : ℝ) by ring, Real.rpow_one] at hlt
  exact lt_irrefl _ hlt

/-- If `h` is antitone and integrable on `(0, κ]` and not almost everywhere constant on `(0, κ]`,
then there is `a ∈ (0, κ)` such that `hardyAvg h κ < hardyAvg h t` for every `t ∈ (0, a]`. -/
theorem hardyAvg_endpoint_lt_of_not_ae_const (hκ : 0 < κ) (hh_anti : AntitoneOn h (Ioc 0 κ))
    (hh_int : IntegrableOn h (Ioc 0 κ))
    (h_not_const : ¬ ∃ c : ℝ, ∀ᵐ t ∂volume.restrict (Ioc 0 κ), h t = c) :
    ∃ a : ℝ, a ∈ Ioo 0 κ ∧ ∀ t ∈ Ioc 0 a, hardyAvg h κ < hardyAvg h t := by
  obtain ⟨a, b, ha_pos, hab, hbκ, hlt⟩ := exists_lt_of_not_ae_const_Ioc hκ hh_anti h_not_const
  have ha_mem : a ∈ Ioc 0 κ := ⟨ha_pos, (hab.trans hbκ).le⟩
  have hb_mem : b ∈ Ioc 0 κ := ⟨ha_pos.trans hab, hbκ.le⟩
  refine ⟨a, ⟨ha_pos, hab.trans hbκ⟩, fun t ht ↦ ?_⟩
  have h1 : hardyAvg h κ < hardyAvg h a := by
    have h_a_le : a * h a ≤ ∫ s in Ioc 0 a, h s := by
      simpa only [sub_zero] using mul_le_setIntegral_Ioc ha_pos.le
        (hh_int.mono_set (Ioc_subset_Ioc_right ha_mem.2)) fun s hs ↦
          hh_anti ⟨hs.1, hs.2.trans ha_mem.2⟩ ha_mem hs.2
    have h_aκ_lt : ∫ s in Ioc a κ, h s < (κ - a) * h a := by
      have hsplit_aκ := integral_Ioc_add_Ioc hab.le hbκ.le
        (hh_int.mono_set (Ioc_subset_Ioc_left ha_pos.le))
      have h_ab := setIntegral_Ioc_le_mul hab.le
        (hh_int.mono_set (Ioc_subset_Ioc ha_pos.le hbκ.le)) fun s hs ↦
          hh_anti ha_mem ⟨ha_pos.trans hs.1, hs.2.trans hbκ.le⟩ hs.1.le
      have h_bκ := setIntegral_Ioc_le_mul hbκ.le
        (hh_int.mono_set (Ioc_subset_Ioc (ha_pos.trans hab).le le_rfl)) fun s hs ↦
          hh_anti hb_mem ⟨(ha_pos.trans hab).trans hs.1, hs.2⟩ hs.1.le
      have h_strict : (κ - b) * h b < (κ - b) * h a :=
        mul_lt_mul_of_pos_left hlt (sub_pos.mpr hbκ)
      linarith
    have hsplit := integral_Ioc_add_Ioc ha_pos.le ha_mem.2 hh_int
    have hcross : a * ∫ s in Ioc 0 κ, h s < κ * ∫ s in Ioc 0 a, h s := by
      rw [hsplit, mul_add]
      have h_ab : a * ∫ s in Ioc a κ, h s < (κ - a) * ∫ s in Ioc 0 a, h s := calc
        a * ∫ s in Ioc a κ, h s < a * ((κ - a) * h a) := mul_lt_mul_of_pos_left h_aκ_lt ha_pos
        _ = (κ - a) * (a * h a) := by ring
        _ ≤ (κ - a) * ∫ s in Ioc 0 a, h s :=
            mul_le_mul_of_nonneg_left h_a_le (sub_nonneg.mpr ha_mem.2)
      linarith
    rw [hardyAvg_eq_div h hκ.le, hardyAvg_eq_div h ha_pos.le,
      intervalIntegral.integral_of_le hκ.le, intervalIntegral.integral_of_le ha_pos.le,
      ← mul_lt_mul_iff_left₀ ha_pos, ← mul_lt_mul_iff_left₀ hκ]
    have hL : κ⁻¹ * (∫ s in Ioc 0 κ, h s) * a * κ = a * ∫ s in Ioc 0 κ, h s := by
      field_simp [hκ.ne']
    have hR : a⁻¹ * (∫ s in Ioc 0 a, h s) * a * κ = κ * ∫ s in Ioc 0 a, h s := by
      field_simp [ha_pos.ne']
    linarith
  exact h1.trans_le (antitoneOn_hardyAvg hh_anti hh_int ⟨ht.1, ht.2.trans ha_mem.2⟩ ha_mem ht.2)

/-! ### Section 3: Layer-Cake Stopping Identity, Exact IBP, `L^p` Bound, and Melas Inequality -/

private lemma hardyAvg_const_Ioc_imp_eq {a b lam : ℝ} (ha : 0 < a) (hab : a < b) (hb : b ≤ κ)
    (hh_anti : AntitoneOn h (Ioc 0 κ)) (hh_int : IntegrableOn h (Ioc 0 κ))
    (hconst : ∀ u ∈ Icc a b, hardyAvg h u = lam) :
    ∀ u ∈ Ioc 0 b, hardyAvg h u = lam := by
  have ha_mem : a ∈ Ioc 0 κ := ⟨ha, hab.le.trans hb⟩
  have hint_a : ∫ s in Ioc 0 a, h s = a * lam := by
    have hca := congrArg (a * ·) (hconst a (left_mem_Icc.mpr hab.le))
    rw [hardyAvg_eq_div h ha.le, intervalIntegral.integral_of_le ha.le,
      ← mul_assoc, mul_inv_cancel₀ ha.ne', one_mul] at hca
    exact hca
  have hint_b : ∫ s in Ioc 0 b, h s = b * lam := by
    have hcb := congrArg (b * ·) (hconst b (right_mem_Icc.mpr hab.le))
    rw [hardyAvg_eq_div h (ha.trans hab).le, intervalIntegral.integral_of_le (ha.trans hab).le,
      ← mul_assoc, mul_inv_cancel₀ (ha.trans hab).ne', one_mul] at hcb
    exact hcb
  have hint_ab : ∫ s in Ioc a b, h s = (b - a) * lam := by
    have hsplit := integral_Ioc_add_Ioc ha.le hab.le (hh_int.mono_set (Ioc_subset_Ioc_right hb))
    linarith
  have hha_le : h a ≤ lam :=
    (le_hardyAvg hh_anti hh_int ha_mem).trans_eq (hconst a (left_mem_Icc.mpr hab.le))
  have h_ae_ab : ∀ᵐ s ∂volume.restrict (Ioc a b), h s = lam := by
    have hdiff_int : IntegrableOn (fun s ↦ lam - h s) (Ioc a b) :=
      (integrableOn_const (by simp)).sub (hh_int.mono_set (Ioc_subset_Ioc ha.le hb))
    have hdiff_nn : 0 ≤ᵐ[volume.restrict (Ioc a b)] fun s ↦ lam - h s := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      exact sub_nonneg.mpr ((hh_anti ha_mem ⟨ha.trans hs.1, hs.2.trans hb⟩ hs.1.le).trans hha_le)
    have hdiff_eq : ∫ s in Ioc a b, (lam - h s) = 0 := by
      rw [integral_sub (integrableOn_const (by simp))
        (hh_int.mono_set (Ioc_subset_Ioc ha.le hb)), setIntegral_const, Measure.real_def,
        Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr hab.le), smul_eq_mul, hint_ab]
      ring
    exact ((integral_eq_zero_iff_of_nonneg_ae hdiff_nn hdiff_int).mp hdiff_eq).mono fun _ hs ↦
      (sub_eq_zero.mp hs).symm
  obtain ⟨s, hs_mem, hseq⟩ := exists_mem_Ioc_of_ae hab h_ae_ab
  have hha_eq : h a = lam := le_antisymm hha_le
    (hseq ▸ hh_anti ha_mem ⟨ha.trans hs_mem.1, hs_mem.2.trans hb⟩ hs_mem.1.le)
  have h_ae_0a : ∀ᵐ s ∂volume.restrict (Ioc 0 a), h s = lam := by
    have hdiff_int : IntegrableOn (fun s ↦ h s - lam) (Ioc 0 a) :=
      (hh_int.mono_set (Ioc_subset_Ioc_right (hab.le.trans hb))).sub (integrableOn_const (by simp))
    have hdiff_nn : 0 ≤ᵐ[volume.restrict (Ioc 0 a)] fun s ↦ h s - lam := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      exact sub_nonneg.mpr (hha_eq ▸ hh_anti ⟨hs.1, hs.2.trans (hab.le.trans hb)⟩ ha_mem hs.2)
    have hdiff_eq : ∫ s in Ioc 0 a, (h s - lam) = 0 := by
      rw [integral_sub (hh_int.mono_set (Ioc_subset_Ioc_right (hab.le.trans hb)))
        (integrableOn_const (by simp)), setIntegral_const, Measure.real_def, Real.volume_Ioc,
        sub_zero, ENNReal.toReal_ofReal ha.le, smul_eq_mul, hint_a]
      ring
    exact ((integral_eq_zero_iff_of_nonneg_ae hdiff_nn hdiff_int).mp hdiff_eq).mono fun _ hs ↦
      sub_eq_zero.mp hs
  intro u hu
  rcases le_or_gt u a with hua | hua
  · rw [hardyAvg_eq_div h hu.1.le, intervalIntegral.integral_of_le hu.1.le,
      integral_congr_ae (ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_right hua) h_ae_0a),
      setIntegral_const, Measure.real_def, Real.volume_Ioc, sub_zero,
      ENNReal.toReal_ofReal hu.1.le, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hu.1.ne', one_mul]
  · exact hconst u ⟨hua.le, hu.2⟩

private lemma hardyAvg_superlevel_structure (hκ : 0 < κ) (hh_anti : AntitoneOn h (Ioc 0 κ))
    (hh_int : IntegrableOn h (Ioc 0 κ)) (lam : ℝ) :
    {t ∈ Ioc 0 κ | lam < hardyAvg h t} = ∅ ∨
      {t ∈ Ioc 0 κ | lam < hardyAvg h t} = Ioc 0 κ ∨
        ∃ a ∈ Ioc 0 κ, hardyAvg h a = lam ∧
          {t ∈ Ioc 0 κ | lam < hardyAvg h t} = Ioo 0 a := by
  set E : Set ℝ := {t ∈ Ioc 0 κ | lam < hardyAvg h t}
  by_cases hE_emp : E = ∅
  · exact Or.inl hE_emp
  have hE_ne : E.Nonempty := ne_empty_iff_nonempty.mp hE_emp
  have hH_anti := antitoneOn_hardyAvg hh_anti hh_int
  rcases lt_or_ge lam (hardyAvg h κ) with h_below | h_above
  · right; left
    ext t
    simp only [E, mem_ofPred_eq, mem_Ioc, and_iff_left_iff_imp]
    exact fun ht ↦ h_below.trans_le (hH_anti ht ⟨hκ, le_rfl⟩ ht.2)
  · right; right
    have hE_sub : E ⊆ Ioc 0 κ := fun _ hx ↦ hx.1
    have hE_bdd : BddAbove E := ⟨κ, fun _ hx ↦ hx.1.2⟩
    set a := sSup E
    obtain ⟨t₀, ht₀⟩ := hE_ne
    have hE_ne' : E.Nonempty := ⟨t₀, ht₀⟩
    have ha_pos : 0 < a := lt_of_lt_of_le ht₀.1.1 (le_csSup hE_bdd ht₀)
    have ha_le : a ≤ κ := csSup_le hE_ne' fun _ hx ↦ hx.1.2
    have ha_mem : a ∈ Ioc 0 κ := ⟨ha_pos, ha_le⟩
    have hH_cont := continuousOn_hardyAvg hκ hh_int
    have ha_le_lam : hardyAvg h a ≤ lam := by
      rcases eq_or_lt_of_le ha_le with ha_eq_κ | ha_lt
      · rwa [ha_eq_κ]
      · by_contra! hgt
        obtain ⟨δ, hδ, hball⟩ := Metric.continuousWithinAt_iff.mp
          (hH_cont a ha_mem) (hardyAvg h a - lam) (sub_pos.mpr hgt)
        set b : ℝ := min κ (a + δ / 2)
        have hab : a < b := lt_min ha_lt (lt_add_of_pos_right a (half_pos hδ))
        have hb_mem : b ∈ Ioc 0 κ := ⟨ha_pos.trans hab, min_le_left _ _⟩
        have hb_dist : dist b a < δ := by
          rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hab)]
          linarith [min_le_right κ (a + δ / 2)]
        have hb_val := hball hb_mem hb_dist
        rw [Real.dist_eq, abs_lt] at hb_val
        exact hab.not_ge (le_csSup hE_bdd ⟨hb_mem, by linarith⟩)
    have hlam_le_a : lam ≤ hardyAvg h a := by
      obtain ⟨s, _, hs_lim, hs_mem⟩ := exists_seq_tendsto_sSup hE_ne' hE_bdd
      have hsub : Tendsto (fun n ↦ hardyAvg h (s n)) atTop (𝓝 (hardyAvg h a)) :=
        (hH_cont a ha_mem).tendsto.comp
          (tendsto_nhdsWithin_iff.mpr ⟨hs_lim, Eventually.of_forall fun n ↦ hE_sub (hs_mem n)⟩)
      exact ge_of_tendsto hsub (Eventually.of_forall fun n ↦ (hs_mem n).2.le)
    have ha_eq : hardyAvg h a = lam := le_antisymm ha_le_lam hlam_le_a
    have hE_eq : E = Ioo 0 a := by
      ext t
      simp only [E, mem_ofPred_eq, mem_Ioc, mem_Ioo]
      constructor
      · rintro ⟨⟨ht0, htκ⟩, ht_gt⟩
        refine ⟨ht0, lt_of_le_of_ne (le_csSup hE_bdd ⟨⟨ht0, htκ⟩, ht_gt⟩) fun h_eq ↦ ?_⟩
        rw [h_eq, ha_eq] at ht_gt; exact lt_irrefl _ ht_gt
      · rintro ⟨ht0, hta⟩
        refine ⟨⟨ht0, hta.le.trans ha_le⟩, ?_⟩
        by_contra! hle
        have hconst : ∀ u ∈ Icc t a, hardyAvg h u = lam := fun u hu ↦
          le_antisymm ((hH_anti ⟨ht0, hta.le.trans ha_le⟩
            ⟨ht0.trans_le hu.1, hu.2.trans ha_le⟩ hu.1).trans hle)
            (ha_eq ▸ hH_anti ⟨ht0.trans_le hu.1, hu.2.trans ha_le⟩ ha_mem hu.2)
        have h_all := hardyAvg_const_Ioc_imp_eq ht0 hta ha_le hh_anti hh_int hconst
        have ht₀_lt : t₀ < a := lt_of_le_of_ne (le_csSup hE_bdd ht₀) fun h_eq ↦ by
          have := ht₀.2; rw [h_eq, ha_eq] at this; exact lt_irrefl _ this
        linarith [h_all t₀ ⟨ht₀.1.1, ht₀_lt.le⟩, ht₀.2]
    exact ⟨a, ha_mem, ha_eq, hE_eq⟩

/-- For `h` antitone and integrable on `(0, κ]` and `hardyAvg h κ < lam`, the superlevel set
`{t ∈ Ioc 0 κ | lam < hardyAvg h t}` is either empty or equal to `Ioo 0 a` for a unique
`a ∈ Ioo 0 κ` satisfying `hardyAvg h a = lam`. -/
theorem hardyAvg_superlevel_eq_empty_or_Ioo (hκ : 0 < κ) (hh_anti : AntitoneOn h (Ioc 0 κ))
    (hh_int : IntegrableOn h (Ioc 0 κ)) {lam : ℝ} (hlam : hardyAvg h κ < lam) :
    {t ∈ Ioc 0 κ | lam < hardyAvg h t} = ∅ ∨
      ∃! a : ℝ, a ∈ Ioo 0 κ ∧ hardyAvg h a = lam ∧
        {t ∈ Ioc 0 κ | lam < hardyAvg h t} = Ioo 0 a := by
  rcases hardyAvg_superlevel_structure hκ hh_anti hh_int lam with
    h_emp | h_all | ⟨a, ha_mem, ha_eq, h_eq⟩
  · exact Or.inl h_emp
  · exfalso
    have hmem : κ ∈ {t ∈ Ioc 0 κ | lam < hardyAvg h t} := by rw [h_all]; exact ⟨hκ, le_rfl⟩
    exact hlam.not_gt hmem.2
  · right
    have ha_lt : a < κ := lt_of_le_of_ne ha_mem.2 fun hκ_eq ↦ by rw [hκ_eq] at ha_eq; linarith
    refine ⟨a, ⟨⟨ha_mem.1, ha_lt⟩, ha_eq, h_eq⟩, ?_⟩
    rintro a' ⟨⟨ha'0, _⟩, _, hE_eq'⟩
    have h1 := congrArg sSup (hE_eq'.symm.trans h_eq)
    rwa [csSup_Ioo ha'0, csSup_Ioo ha_mem.1] at h1

private lemma hardyAvg_Ioo_stopping_eq {a lam : ℝ} (ha : a ∈ Ioc 0 κ) (hlam : 0 < lam)
    (hh_nn : ∀ t ∈ Ioc 0 κ, 0 ≤ h t) (hh_int : IntegrableOn h (Ioc 0 κ))
    (ha_eq : hardyAvg h a = lam) :
    ENNReal.ofReal lam * volume (Ioo 0 a) = ∫⁻ t in Ioo 0 a, ENNReal.ofReal (h t) := by
  rw [Real.volume_Ioo, sub_zero, ← ENNReal.ofReal_mul hlam.le]
  have ha_int : IntegrableOn h (Ioo 0 a) :=
    hh_int.mono_set (Ioo_subset_Ioc_self.trans (Ioc_subset_Ioc_right ha.2))
  have h_ae_nn : 0 ≤ᵐ[volume.restrict (Ioo 0 a)] h := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact hh_nn t ⟨ht.1, ht.2.le.trans ha.2⟩
  rw [← ofReal_integral_eq_lintegral_ofReal ha_int h_ae_nn,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ha.1.le]
  congr 1
  have hca := congrArg (· * a) ha_eq
  rw [hardyAvg_eq_div h ha.1.le] at hca
  have hsimp : a⁻¹ * (∫ s in (0 : ℝ)..a, h s) * a = ∫ s in (0 : ℝ)..a, h s := by
    field_simp [ha.1.ne']
  linarith

/-- **Layer-cake stopping identity** for the Hardy averaging operator: for `0 < κ`, `h` nonnegative,
antitone, and integrable on `(0, κ]`, and any `lam > hardyAvg h κ`,
`ENNReal.ofReal lam * volume E_lam = ∫⁻ t in E_lam, ENNReal.ofReal (h t)`, where
`E_lam = {t ∈ Ioc 0 κ | lam < hardyAvg h t}`. -/
theorem hardyAvg_superlevel_stopping_lintegral (hκ : 0 < κ) (hh_nn : ∀ t ∈ Ioc 0 κ, 0 ≤ h t)
    (hh_anti : AntitoneOn h (Ioc 0 κ)) (hh_int : IntegrableOn h (Ioc 0 κ))
    {lam : ℝ} (hlam : hardyAvg h κ < lam) :
    ENNReal.ofReal lam * volume {t ∈ Ioc 0 κ | lam < hardyAvg h t} =
      ∫⁻ t in {t ∈ Ioc 0 κ | lam < hardyAvg h t}, ENNReal.ofReal (h t) := by
  have hlam_pos : 0 < lam := (hardyAvg_nonneg hκ.le hh_nn).trans_lt hlam
  rcases hardyAvg_superlevel_eq_empty_or_Ioo hκ hh_anti hh_int hlam with hE_emp | ⟨a, ha, _⟩
  · rw [hE_emp]; simp
  · obtain ⟨⟨ha_pos, ha_lt⟩, ha_eq, hE_eq⟩ := ha
    rw [hE_eq]
    exact hardyAvg_Ioo_stopping_eq ⟨ha_pos, ha_lt.le⟩ hlam_pos hh_nn hh_int ha_eq

private lemma hardyAvg_superlevel_le_lintegral_all (hκ : 0 < κ) (hh_nn : ∀ t ∈ Ioc 0 κ, 0 ≤ h t)
    (hh_anti : AntitoneOn h (Ioc 0 κ)) (hh_int : IntegrableOn h (Ioc 0 κ))
    {s : ℝ} (hs : 0 < s) :
    ENNReal.ofReal s * volume {t ∈ Ioc 0 κ | s < hardyAvg h t} ≤
      ∫⁻ t in {t ∈ Ioc 0 κ | s < hardyAvg h t}, ENNReal.ofReal (h t) := by
  rcases hardyAvg_superlevel_structure hκ hh_anti hh_int s with
    h_emp | h_all | ⟨a, ha_mem, ha_eq, h_eq⟩
  · rw [h_emp]; simp
  · rw [h_all, Real.volume_Ioc, sub_zero, ← ENNReal.ofReal_mul hs.le,
      ← ofReal_integral_eq_lintegral_ofReal hh_int
        ((ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦ hh_nn t ht)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hs_le : s ≤ hardyAvg h κ := (show κ ∈ {t ∈ Ioc 0 κ | s < hardyAvg h t} by
      rw [h_all]; exact ⟨hκ, le_rfl⟩).2.le
    have hca := mul_le_mul_of_nonneg_right hs_le hκ.le
    rw [hardyAvg_eq_div h hκ.le, intervalIntegral.integral_of_le hκ.le] at hca
    have hsimp : κ⁻¹ * (∫ t in Ioc 0 κ, h t) * κ = ∫ t in Ioc 0 κ, h t := by field_simp [hκ.ne']
    linarith
  · rw [h_eq]
    exact (hardyAvg_Ioo_stopping_eq ha_mem hs hh_nn hh_int ha_eq).le

private lemma hardyAvg_tonelli_superlevel_swap (hκ : 0 < κ)
    (hh_anti : AntitoneOn h (Ioc 0 κ)) (hh_int : IntegrableOn h (Ioc 0 κ))
    {S : Set ℝ} (hS : MeasurableSet S) :
    ∫⁻ s in S, (∫⁻ t in {t ∈ Ioc 0 κ | s < hardyAvg h t}, ENNReal.ofReal (h t)) *
        ENNReal.ofReal (s ^ (p - 2)) =
      ∫⁻ t in Ioc 0 κ, ENNReal.ofReal (h t) *
        ∫⁻ s in S ∩ Iio (hardyAvg h t), ENNReal.ofReal (s ^ (p - 2)) := by
  classical
  have hh_meas : AEStronglyMeasurable h (volume.restrict (Ioc 0 κ)) :=
    (aemeasurable_restrict_of_antitoneOn measurableSet_Ioc hh_anti).aestronglyMeasurable
  let H0 : ℝ → ℝ := (Ioc 0 κ).piecewise (hardyAvg h) 0
  have hH0_m : Measurable H0 :=
    ContinuousOn.measurable_piecewise (continuousOn_hardyAvg hκ hh_int)
      continuousOn_const measurableSet_Ioc
  have hH0_eq : ∀ t ∈ Ioc 0 κ, H0 t = hardyAvg h t := fun _ ht ↦ piecewise_eq_of_mem _ _ _ ht
  let G : ℝ → ℝ → ℝ≥0∞ := fun s t ↦
    if s < H0 t then ENNReal.ofReal (h t) * ENNReal.ofReal (s ^ (p - 2)) else 0
  have hG_aemeas : AEMeasurable (Function.uncurry G)
      ((volume.restrict S).prod (volume.restrict (Ioc 0 κ))) := by
    let h' := hh_meas.aemeasurable.mk h
    have h_ae : (fun z : ℝ × ℝ ↦ G z.1 z.2) =ᵐ[
          (volume.restrict S).prod (volume.restrict (Ioc 0 κ))]
        (fun z : ℝ × ℝ ↦ if z.1 < H0 z.2 then
          ENNReal.ofReal (h' z.2) * ENNReal.ofReal (z.1 ^ (p - 2)) else 0) := by
      have h_snd := Measure.quasiMeasurePreserving_snd
        (μ := volume.restrict S) (ν := volume.restrict (Ioc 0 κ))
      filter_upwards [h_snd.ae hh_meas.aemeasurable.ae_eq_mk] with z hz
      dsimp only [G]; rw [hz]
    refine AEMeasurable.congr ?_ h_ae.symm
    have hm_set : MeasurableSet {z : ℝ × ℝ | z.1 < H0 z.2} :=
      measurableSet_lt measurable_fst (hH0_m.comp measurable_snd)
    have hm_val : Measurable (fun z : ℝ × ℝ ↦
        ENNReal.ofReal (h' z.2) * ENNReal.ofReal (z.1 ^ (p - 2))) :=
      (ENNReal.measurable_ofReal.comp (hh_meas.aemeasurable.measurable_mk.comp measurable_snd)).mul
        (ENNReal.measurable_ofReal.comp (measurable_fst.pow_const _))
    exact (hm_val.indicator hm_set).aemeasurable.congr (ae_of_all _ fun z ↦ by
      simp [indicator_apply])
  have hLHS : ∫⁻ s in S, (∫⁻ t in {t ∈ Ioc 0 κ | s < hardyAvg h t}, ENNReal.ofReal (h t)) *
        ENNReal.ofReal (s ^ (p - 2)) =
      ∫⁻ s in S, ∫⁻ t in Ioc 0 κ, G s t := by
    refine setLIntegral_congr_fun hS fun s _ ↦ ?_
    rw [← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
    have hsub_s : {t ∈ Ioc 0 κ | s < hardyAvg h t} = {t | s < H0 t} ∩ Ioc 0 κ := by
      ext t; simp only [mem_ofPred_eq, mem_inter_iff]
      exact ⟨fun ⟨ht, hst⟩ ↦ ⟨by rwa [hH0_eq t ht], ht⟩,
        fun ⟨hst, ht⟩ ↦ ⟨ht, by rwa [hH0_eq t ht] at hst⟩⟩
    rw [hsub_s, ← Measure.restrict_restrict (measurableSet_lt measurable_const hH0_m),
      ← lintegral_indicator (measurableSet_lt measurable_const hH0_m)]
    refine setLIntegral_congr_fun measurableSet_Ioc fun t _ ↦ ?_
    simp only [G, indicator_apply, mem_ofPred_eq]
  have hRHS : ∫⁻ t in Ioc 0 κ, ∫⁻ s in S, G s t =
      ∫⁻ t in Ioc 0 κ, ENNReal.ofReal (h t) *
        ∫⁻ s in S ∩ Iio (hardyAvg h t), ENNReal.ofReal (s ^ (p - 2)) := by
    refine setLIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, inter_comm,
      ← Measure.restrict_restrict measurableSet_Iio, ← lintegral_indicator measurableSet_Iio]
    refine setLIntegral_congr_fun hS fun s _ ↦ ?_
    simp [G, hH0_eq t ht, indicator_apply, mem_Iio]
  rw [hLHS, lintegral_lintegral_swap hG_aemeas, hRHS]

private lemma hardyAvg_integrableOn_rpow_and_le (hκ : 0 < κ) (hp : 1 < p)
    (hh_nn : ∀ t ∈ Ioc 0 κ, 0 ≤ h t) (hh_anti : AntitoneOn h (Ioc 0 κ))
    (hp_int : IntegrableOn (fun t ↦ h t ^ p) (Ioc 0 κ)) :
    IntegrableOn (fun t ↦ hardyAvg h t ^ p) (Ioc 0 κ) ∧
      ∫ t in Ioc 0 κ, hardyAvg h t ^ p ≤ (p / (p - 1)) ^ p * ∫ t in Ioc 0 κ, h t ^ p := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hh_int : IntegrableOn h (Ioc 0 κ) :=
    integrableOn_of_integrableOn_rpow hp hh_nn hh_anti hp_int
  have hH_meas : AEStronglyMeasurable (hardyAvg h) (volume.restrict (Ioc 0 κ)) :=
    aestronglyMeasurable_hardyAvg hκ hh_int
  have hH_nn : ∀ t ∈ Ioc 0 κ, 0 ≤ hardyAvg h t := fun t ht ↦
    hardyAvg_nonneg ht.1.le fun s hs ↦ hh_nn s ⟨hs.1, hs.2.trans ht.2⟩
  have hh_meas : AEStronglyMeasurable h (volume.restrict (Ioc 0 κ)) :=
    (aemeasurable_restrict_of_antitoneOn measurableSet_Ioc hh_anti).aestronglyMeasurable
  set fκ : ℝ := hardyAvg h κ
  have hfκ_nn : 0 ≤ fκ := hH_nn κ ⟨hκ, le_rfl⟩
  have hI_eq : ∫⁻ t in Ioc 0 κ, ENNReal.ofReal (h t ^ p) =
      ENNReal.ofReal (∫ t in Ioc 0 κ, h t ^ p) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hp_int
      ((ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦ Real.rpow_nonneg (hh_nn t ht) p)]
  have hI_nn : 0 ≤ ∫ t in Ioc 0 κ, h t ^ p :=
    setIntegral_nonneg measurableSet_Ioc fun t ht ↦ Real.rpow_nonneg (hh_nn t ht) p
  have hL_bound : ∀ R : ℝ, fκ < R →
      ∫⁻ t in Ioc 0 κ, min (ENNReal.ofReal (hardyAvg h t)) (ENNReal.ofReal R) ^ p ≤
        ENNReal.ofReal ((p / (p - 1)) ^ p) * ∫⁻ t in Ioc 0 κ, ENNReal.ofReal (h t ^ p) := by
    intro R hR
    have hR0 : 0 < R := hfκ_nn.trans_lt hR
    set u : ℝ → ℝ≥0∞ := fun t ↦ min (ENNReal.ofReal (hardyAvg h t)) (ENNReal.ofReal R)
    have hu_meas : AEMeasurable u (volume.restrict (Ioc 0 κ)) :=
      (hH_meas.aemeasurable.ennreal_ofReal).min aemeasurable_const
    have hu_fin : ∫⁻ t in Ioc 0 κ, u t ^ p ≠ ⊤ := by
      refine ne_of_lt <| (setLIntegral_mono_ae' measurableSet_Ioc (ae_of_all _ fun t _ ↦
        ENNReal.rpow_le_rpow (min_le_right _ _) hp0.le)).trans_lt ?_
      rw [setLIntegral_const, Real.volume_Ioc, sub_zero]
      exact ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg hp0.le ENNReal.ofReal_ne_top)
        ENNReal.ofReal_lt_top
    have h_layer_Ioo : ∫⁻ t in Ioc 0 κ, u t ^ p = ENNReal.ofReal p *
        ∫⁻ s in Ioo 0 R, volume {t ∈ Ioc 0 κ | s < hardyAvg h t} *
          ENNReal.ofReal (s ^ (p - 1)) := by
      rw [TauCeti.lintegral_rpow_eq_lintegral_meas_ofReal_lt_mul (volume.restrict (Ioc 0 κ))
        hu_meas hp0]
      congr 1
      have hcongr : ∫⁻ s in Ioi (0 : ℝ),
            (volume.restrict (Ioc 0 κ)) {t | ENNReal.ofReal s < u t} *
              ENNReal.ofReal (s ^ (p - 1)) =
          ∫⁻ s in Ioi (0 : ℝ), (Ioo (0 : ℝ) R).indicator
            (fun s ↦ volume {t ∈ Ioc 0 κ | s < hardyAvg h t} *
              ENNReal.ofReal (s ^ (p - 1))) s := by
        refine setLIntegral_congr_fun measurableSet_Ioi fun s (hs : 0 < s) ↦ ?_
        by_cases hsR : s < R
        · rw [indicator_of_mem (show s ∈ Ioo 0 R from ⟨hs, hsR⟩),
            Measure.restrict_apply' measurableSet_Ioc]
          congr 2
          ext t
          simp only [mem_inter_iff, mem_ofPred_eq, mem_Ioc, u, lt_min_iff]
          exact ⟨fun ⟨⟨hl, _⟩, ht⟩ ↦ ⟨ht, (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hs.le).mp hl⟩,
            fun ⟨ht, hst⟩ ↦ ⟨⟨(ENNReal.ofReal_lt_ofReal_iff (hs.trans hst)).mpr hst,
              (ENNReal.ofReal_lt_ofReal_iff hR0).mpr hsR⟩, ht⟩⟩
        · have hemp : {t | ENNReal.ofReal s < u t} = ∅ := by
            ext t; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
            exact (min_le_right _ _).trans (ENNReal.ofReal_le_ofReal (not_lt.mp hsR))
          rw [indicator_of_notMem (show s ∉ Ioo 0 R from fun hm ↦ hsR hm.2), hemp,
            measure_empty, zero_mul]
      rw [hcongr, lintegral_indicator measurableSet_Ioo,
        Measure.restrict_restrict measurableSet_Ioo,
        inter_eq_self_of_subset_left Ioo_subset_Ioi_self]
    have h_tonelli_step : ∫⁻ t in Ioc 0 κ, u t ^ p ≤ ENNReal.ofReal (p / (p - 1)) *
        ∫⁻ t in Ioc 0 κ, u t ^ (p - 1) * ENNReal.ofReal (h t) := by
      have h_sub_ineq : ∫⁻ t in Ioc 0 κ, u t ^ p ≤ ENNReal.ofReal p *
          ∫⁻ s in Ioo 0 R,
            (∫⁻ t in {t ∈ Ioc 0 κ | s < hardyAvg h t}, ENNReal.ofReal (h t)) *
              ENNReal.ofReal (s ^ (p - 2)) := by
        rw [h_layer_Ioo]
        refine mul_le_mul_right ?_ _
        refine setLIntegral_mono_ae' measurableSet_Ioo (ae_of_all _ fun s hs ↦ ?_)
        have hpow_split : ENNReal.ofReal (s ^ (p - 1)) =
            ENNReal.ofReal s * ENNReal.ofReal (s ^ (p - 2)) := by
          rw [← ENNReal.ofReal_mul hs.1.le, ← Real.rpow_one_add' hs.1.le (by linarith)]
          congr 2; ring
        rw [hpow_split, ← mul_assoc, mul_comm _ (ENNReal.ofReal s)]
        exact mul_le_mul_left (hardyAvg_superlevel_le_lintegral_all hκ hh_nn hh_anti hh_int hs.1) _
      have h_swap := hardyAvg_tonelli_superlevel_swap hκ hh_anti hh_int
        (S := Ioo 0 R) measurableSet_Ioo (p := p)
      have hRHS_eq : ∫⁻ t in Ioc 0 κ, ENNReal.ofReal (h t) *
            ∫⁻ s in Ioo 0 R ∩ Iio (hardyAvg h t), ENNReal.ofReal (s ^ (p - 2)) =
          ENNReal.ofReal (1 / (p - 1)) *
            ∫⁻ t in Ioc 0 κ, u t ^ (p - 1) * ENNReal.ofReal (h t) := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine setLIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
        set c : ℝ := min (hardyAvg h t) R
        have hc_nn : 0 ≤ c := le_min (hH_nn t ht) hR0.le
        have hc_eq : ENNReal.ofReal c = u t := by simp only [c, u, ENNReal.ofReal_min]
        have hinter : Ioo 0 R ∩ Iio (hardyAvg h t) = Ioo 0 c := by
          ext s; simp only [mem_inter_iff, mem_Ioo, mem_Iio, c, lt_min_iff]; tauto
        rw [hinter, TauCeti.lintegral_ofReal_rpow_Ioo (by linarith) hc_nn,
          show (p - 2 : ℝ) + 1 = p - 1 by ring, div_eq_mul_inv, mul_comm _ (p - 1)⁻¹,
          ← one_div, ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_rpow_of_nonneg hc_nn hp1.le, hc_eq]
        ring
      calc
        ∫⁻ t in Ioc 0 κ, u t ^ p ≤ ENNReal.ofReal p *
            ∫⁻ s in Ioo 0 R,
              (∫⁻ t in {t ∈ Ioc 0 κ | s < hardyAvg h t}, ENNReal.ofReal (h t)) *
                ENNReal.ofReal (s ^ (p - 2)) := h_sub_ineq
        _ = ENNReal.ofReal p * (ENNReal.ofReal (1 / (p - 1)) *
              ∫⁻ t in Ioc 0 κ, u t ^ (p - 1) * ENNReal.ofReal (h t)) := by
            rw [h_swap, hRHS_eq]
        _ = ENNReal.ofReal (p / (p - 1)) *
              ∫⁻ t in Ioc 0 κ, u t ^ (p - 1) * ENNReal.ofReal (h t) := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul hp0.le, mul_one_div]
    set p' : ℝ := p / (p - 1)
    have hpq : p.HolderConjugate p' := Real.HolderConjugate.conjExponent hp
    have hp'0 : 0 < p' := div_pos hp0 hp1
    have h_young_int : ENNReal.ofReal p' *
          ∫⁻ t in Ioc 0 κ, u t ^ (p - 1) * ENNReal.ofReal (h t) ≤
        ENNReal.ofReal (p' ^ p / p) * (∫⁻ t in Ioc 0 κ, ENNReal.ofReal (h t ^ p)) +
          ENNReal.ofReal (1 / p') * ∫⁻ t in Ioc 0 κ, u t ^ p := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        ← lintegral_add_left' (((hh_meas.aemeasurable.pow_const p).ennreal_ofReal).const_mul _)]
      refine setLIntegral_mono_ae' measurableSet_Ioc (ae_of_all _ fun t ht ↦ ?_)
      have h_y := ENNReal.young_inequality (ENNReal.ofReal (p' * h t)) (u t ^ (p - 1)) hpq
      have h_lhs : ENNReal.ofReal p' * (u t ^ (p - 1) * ENNReal.ofReal (h t)) =
          ENNReal.ofReal (p' * h t) * u t ^ (p - 1) := by
        rw [ENNReal.ofReal_mul hp'0.le]; ring
      have h_r1 : ENNReal.ofReal (p' * h t) ^ p / ENNReal.ofReal p =
          ENNReal.ofReal (p' ^ p / p) * ENNReal.ofReal (h t ^ p) := by
        rw [ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hp'0.le (hh_nn t ht)) hp0.le,
          Real.mul_rpow hp'0.le (hh_nn t ht), ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_div_of_pos hp0, div_eq_mul_inv, div_eq_mul_inv]
        ring
      have h_r2 : (u t ^ (p - 1)) ^ p' / ENNReal.ofReal p' =
          ENNReal.ofReal (1 / p') * u t ^ p := by
        rw [← ENNReal.rpow_mul, show (p - 1) * p' = p by simp only [p']; field_simp [hp1.ne'],
          one_div, ENNReal.ofReal_inv_of_pos hp'0, div_eq_mul_inv, mul_comm]
      rw [h_lhs, ← h_r1, ← h_r2]
      exact h_y
    have h_abs := h_tonelli_step.trans h_young_int
    have h_term1_ne : ENNReal.ofReal (p' ^ p / p) *
        ∫⁻ t in Ioc 0 κ, ENNReal.ofReal (h t ^ p) ≠ ⊤ := by
      rw [hI_eq]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
    have h_term2_ne : ENNReal.ofReal (1 / p') * ∫⁻ t in Ioc 0 κ, u t ^ p ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top hu_fin
    have h_real := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨h_term1_ne, h_term2_ne⟩) h_abs
    rw [ENNReal.toReal_add h_term1_ne h_term2_ne, ENNReal.toReal_mul, ENNReal.toReal_mul, hI_eq,
      ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal hI_nn,
      ENNReal.toReal_ofReal (by positivity)] at h_real
    have h_inv_sum : 1 - 1 / p' = 1 / p := by
      simp only [p']; field_simp [hp0.ne', hp1.ne']; ring
    have h_final_real : (∫⁻ t in Ioc 0 κ, u t ^ p).toReal ≤
        p' ^ p * ∫ t in Ioc 0 κ, h t ^ p := by
      have h1 : (1 / p) * (∫⁻ t in Ioc 0 κ, u t ^ p).toReal ≤
          (p' ^ p / p) * ∫ t in Ioc 0 κ, h t ^ p := by
        rw [← h_inv_sum]; linarith
      have h2 := mul_le_mul_of_nonneg_left h1 hp0.le
      have hL : p * ((1 / p) * (∫⁻ t in Ioc 0 κ, u t ^ p).toReal) =
          (∫⁻ t in Ioc 0 κ, u t ^ p).toReal := by field_simp [hp0.ne']
      have hR : p * ((p' ^ p / p) * ∫ t in Ioc 0 κ, h t ^ p) =
          p' ^ p * ∫ t in Ioc 0 κ, h t ^ p := by field_simp [hp0.ne']
      linarith
    rw [hI_eq, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_toReal hu_fin]
    exact ENNReal.ofReal_le_ofReal h_final_real
  let Rseq : ℕ → ℝ := fun n ↦ fκ + (n : ℝ) + 1
  let fseq : ℕ → ℝ → ℝ≥0∞ := fun n t ↦
    min (ENNReal.ofReal (hardyAvg h t)) (ENNReal.ofReal (Rseq n)) ^ p
  have hf_meas : ∀ n, AEMeasurable (fseq n) (volume.restrict (Ioc 0 κ)) := fun n ↦
    ((hH_meas.aemeasurable.ennreal_ofReal).min aemeasurable_const).pow_const p
  have hf_mono : ∀ᵐ t ∂volume.restrict (Ioc 0 κ), Monotone (fun n ↦ fseq n t) :=
    ae_of_all _ fun _ _ _ hmn ↦ ENNReal.rpow_le_rpow
      (min_le_min_left _ (ENNReal.ofReal_le_ofReal (by simp only [Rseq]; gcongr))) hp0.le
  have hf_sup : ∀ᵐ t ∂volume.restrict (Ioc 0 κ),
      ⨆ n : ℕ, fseq n t = ENNReal.ofReal (hardyAvg h t ^ p) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [← ENNReal.ofReal_rpow_of_nonneg (hH_nn t ht) hp0.le]
    refine le_antisymm (iSup_le fun n ↦ ENNReal.rpow_le_rpow (min_le_left _ _) hp0.le) ?_
    obtain ⟨N, hN⟩ := exists_nat_gt (hardyAvg h t - fκ)
    refine le_iSup_of_le N ?_
    dsimp only [fseq]
    rw [min_eq_left (ENNReal.ofReal_le_ofReal (by simp only [Rseq]; linarith))]
  have h_lint_le : ∫⁻ t in Ioc 0 κ, ENNReal.ofReal (hardyAvg h t ^ p) ≤
      ENNReal.ofReal ((p / (p - 1)) ^ p) * ∫⁻ t in Ioc 0 κ, ENNReal.ofReal (h t ^ p) := by
    rw [← lintegral_congr_ae hf_sup, lintegral_iSup' hf_meas hf_mono]
    exact iSup_le fun n ↦
      hL_bound (Rseq n) (by simp only [Rseq]; linarith [Nat.cast_nonneg (α := ℝ) n])
  have hH_pow_nn : 0 ≤ᵐ[volume.restrict (Ioc 0 κ)] fun t ↦ hardyAvg h t ^ p :=
    (ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦ Real.rpow_nonneg (hH_nn t ht) p
  have hH_pow_int : IntegrableOn (fun t ↦ hardyAvg h t ^ p) (Ioc 0 κ) := by
    rw [IntegrableOn, ← lintegral_ofReal_ne_top_iff_integrable
      ((hH_meas.aemeasurable.pow_const p).aestronglyMeasurable) hH_pow_nn]
    have htop : ENNReal.ofReal ((p / (p - 1)) ^ p) *
        ∫⁻ t in Ioc 0 κ, ENNReal.ofReal (h t ^ p) ≠ ⊤ := by
      rw [hI_eq]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
    exact ne_top_of_le_ne_top htop h_lint_le
  refine ⟨hH_pow_int, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hH_pow_int hH_pow_nn, hI_eq,
    ← ENNReal.ofReal_mul (by positivity)] at h_lint_le
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by positivity) hI_nn)).mp h_lint_le

/-- **`L^p` integrability of `hardyAvg h`** on `(0, κ]` for `1 < p`, `0 < κ`, and a nonnegative
antitone function `h ∈ L^p((0, κ])`. -/
theorem hardyAvg_integrableOn_rpow (hκ : 0 < κ) (hp : 1 < p)
    (hh_nn : ∀ t ∈ Ioc 0 κ, 0 ≤ h t) (hh_anti : AntitoneOn h (Ioc 0 κ))
    (hp_int : IntegrableOn (fun t ↦ h t ^ p) (Ioc 0 κ)) :
    IntegrableOn (fun t ↦ hardyAvg h t ^ p) (Ioc 0 κ) :=
  (hardyAvg_integrableOn_rpow_and_le hκ hp hh_nn hh_anti hp_int).1

/-- **Sharp `L^p` Hardy inequality** for the averaging operator on `(0, κ]`: for `1 < p`, `0 < κ`,
and a nonnegative antitone function `h ∈ L^p((0, κ])`,
`∫ t in Ioc 0 κ, hardyAvg h t ^ p ≤ (p / (p - 1)) ^ p * ∫ t in Ioc 0 κ, h t ^ p`. -/
theorem integral_rpow_hardyAvg_le_hardy (hκ : 0 < κ) (hp : 1 < p)
    (hh_nn : ∀ t ∈ Ioc 0 κ, 0 ≤ h t) (hh_anti : AntitoneOn h (Ioc 0 κ))
    (hp_int : IntegrableOn (fun t ↦ h t ^ p) (Ioc 0 κ)) :
    ∫ t in Ioc 0 κ, hardyAvg h t ^ p ≤ (p / (p - 1)) ^ p * ∫ t in Ioc 0 κ, h t ^ p :=
  (hardyAvg_integrableOn_rpow_and_le hκ hp hh_nn hh_anti hp_int).2

/-- Strict `L^p` domination for a non-almost-everywhere-constant nonnegative antitone function on
`(0, κ]`: `∫ t in Ioc 0 κ, h t ^ p < ∫ t in Ioc 0 κ, hardyAvg h t ^ p`. -/
theorem integral_rpow_lt_integral_rpow_hardyAvg (hκ : 0 < κ) (hp : 1 < p)
    (hh_nn : ∀ t ∈ Ioc 0 κ, 0 ≤ h t) (hh_anti : AntitoneOn h (Ioc 0 κ))
    (hp_int : IntegrableOn (fun t ↦ h t ^ p) (Ioc 0 κ))
    (h_not_const : ¬ ∃ c : ℝ, ∀ᵐ t ∂volume.restrict (Ioc 0 κ), h t = c) :
    ∫ t in Ioc 0 κ, h t ^ p < ∫ t in Ioc 0 κ, hardyAvg h t ^ p := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hh_int : IntegrableOn h (Ioc 0 κ) :=
    integrableOn_of_integrableOn_rpow hp hh_nn hh_anti hp_int
  have hHp_int : IntegrableOn (fun t ↦ hardyAvg h t ^ p) (Ioc 0 κ) :=
    hardyAvg_integrableOn_rpow hκ hp hh_nn hh_anti hp_int
  obtain ⟨a, b, ha_pos, hab, hbκ, hlt⟩ := exists_lt_of_not_ae_const_Ioc hκ hh_anti h_not_const
  have ha_mem : a ∈ Ioc 0 κ := ⟨ha_pos, (hab.trans hbκ).le⟩
  have hb_mem : b ∈ Ioc 0 κ := ⟨ha_pos.trans hab, hbκ.le⟩
  have hle_ae : (fun t ↦ h t ^ p) ≤ᵐ[volume.restrict (Ioc 0 κ)] fun t ↦ hardyAvg h t ^ p :=
    (ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦
      Real.rpow_le_rpow (hh_nn t ht) (le_hardyAvg hh_anti hh_int ht) hp0.le
  have h_strict_on : ∀ t ∈ Ioc b κ, h t ^ p < hardyAvg h t ^ p := by
    intro t ht
    have ht_pos : 0 < t := (ha_pos.trans hab).trans ht.1
    have ht_mem : t ∈ Ioc 0 κ := ⟨ht_pos, ht.2⟩
    have hsplit := integral_Ioc_add_Ioc ha_pos.le (hab.le.trans ht.1.le)
      (hh_int.mono_set (Ioc_subset_Ioc_right ht.2))
    have h_0a : a * h a ≤ ∫ s in Ioc 0 a, h s := by
      simpa only [sub_zero] using mul_le_setIntegral_Ioc ha_pos.le
        (hh_int.mono_set (Ioc_subset_Ioc_right ha_mem.2)) fun s hs ↦
          hh_anti ⟨hs.1, hs.2.trans ha_mem.2⟩ ha_mem hs.2
    have h_at := mul_le_setIntegral_Ioc (hab.le.trans ht.1.le)
      (hh_int.mono_set (Ioc_subset_Ioc ha_pos.le ht.2)) fun s hs ↦
        hh_anti ⟨ha_pos.trans hs.1, hs.2.trans ht.2⟩ ht_mem hs.2
    have h_sum : t * h t < ∫ s in Ioc 0 t, h s := by
      have h1 : a * h t < a * h a :=
        mul_lt_mul_of_pos_left ((hh_anti hb_mem ht_mem ht.1.le).trans_lt hlt) ha_pos
      linarith
    have h_ht_lt : h t < hardyAvg h t := by
      rw [hardyAvg_eq_div h ht_pos.le, intervalIntegral.integral_of_le ht_pos.le,
        ← mul_lt_mul_iff_right₀ ht_pos, ← mul_assoc, mul_inv_cancel₀ ht_pos.ne', one_mul]
      exact h_sum
    exact Real.rpow_lt_rpow (hh_nn t ht_mem) h_ht_lt hp0
  have h_pos_meas : (volume.restrict (Ioc 0 κ)) {t | h t ^ p < hardyAvg h t ^ p} ≠ 0 := by
    rw [Measure.restrict_apply₀' measurableSet_Ioc.nullMeasurableSet]
    intro h0
    have hsub : Ioc b κ ⊆ {t | h t ^ p < hardyAvg h t ^ p} ∩ Ioc 0 κ := fun t ht ↦
      ⟨h_strict_on t ht, ⟨(ha_pos.trans hab).trans ht.1, ht.2⟩⟩
    have hzero : volume (Ioc b κ) = 0 := measure_mono_null hsub h0
    rw [Real.volume_Ioc, ENNReal.ofReal_eq_zero] at hzero
    linarith
  rw [← intervalIntegral.integral_of_le hκ.le, ← intervalIntegral.integral_of_le hκ.le]
  exact intervalIntegral.integral_lt_integral_of_ae_le_of_measure_setOfPred_lt_ne_zero hκ.le
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hκ.le).mpr hp_int)
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hκ.le).mpr hHp_int)
    hle_ae h_pos_meas

/-- Integrability of `hardyAvg h t ^ (p - 1) * h t` on `(0, κ]` for `1 < p`, `0 < κ`, and a
nonnegative antitone function `h ∈ L^p((0, κ])`. -/
theorem integrableOn_hardyAvg_rpow_mul (hκ : 0 < κ) (hp : 1 < p)
    (hh_nn : ∀ t ∈ Ioc 0 κ, 0 ≤ h t) (hh_anti : AntitoneOn h (Ioc 0 κ))
    (hp_int : IntegrableOn (fun t ↦ h t ^ p) (Ioc 0 κ)) :
    IntegrableOn (fun t ↦ hardyAvg h t ^ (p - 1) * h t) (Ioc 0 κ) := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hh_int := integrableOn_of_integrableOn_rpow hp hh_nn hh_anti hp_int
  have hH_nn : ∀ t ∈ Ioc 0 κ, 0 ≤ hardyAvg h t := fun t ht ↦
    hardyAvg_nonneg ht.1.le fun s hs ↦ hh_nn s ⟨hs.1, hs.2.trans ht.2⟩
  have hpq : (p / (p - 1)).HolderConjugate p := (Real.HolderConjugate.conjExponent hp).symm
  refine integrable_mul_of_integrable_rpow hpq
    (((aestronglyMeasurable_hardyAvg hκ hh_int).aemeasurable.pow_const _).aestronglyMeasurable)
    (aemeasurable_restrict_of_antitoneOn measurableSet_Ioc hh_anti).aestronglyMeasurable ?_ ?_
  · refine (hardyAvg_integrableOn_rpow hκ hp hh_nn hh_anti hp_int).congr_fun
      (fun t ht ↦ ?_) measurableSet_Ioc
    rw [abs_of_nonneg (Real.rpow_nonneg (hH_nn t ht) (p - 1)),
      ← Real.rpow_mul (hH_nn t ht), mul_div_cancel₀ _ hp1.ne']
  · exact hp_int.congr_fun (fun t ht ↦ by rw [abs_of_nonneg (hh_nn t ht)]) measurableSet_Ioc

/-- **Exact Hardy integration-by-parts identity** on `(0, κ]`: for `1 < p`, `0 < κ`, and a
nonnegative antitone function `h ∈ L^p((0, κ])`,
`(p - 1) * (∫ t in Ioc 0 κ, hardyAvg h t ^ p) + κ * hardyAvg h κ ^ p =
  p * ∫ t in Ioc 0 κ, hardyAvg h t ^ (p - 1) * h t`. -/
theorem hardyAvg_ibp_identity (hκ : 0 < κ) (hp : 1 < p)
    (hh_nn : ∀ t ∈ Ioc 0 κ, 0 ≤ h t) (hh_anti : AntitoneOn h (Ioc 0 κ))
    (hp_int : IntegrableOn (fun t ↦ h t ^ p) (Ioc 0 κ)) :
    (p - 1) * (∫ t in Ioc 0 κ, hardyAvg h t ^ p) + κ * hardyAvg h κ ^ p =
      p * ∫ t in Ioc 0 κ, hardyAvg h t ^ (p - 1) * h t := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hh_int := integrableOn_of_integrableOn_rpow hp hh_nn hh_anti hp_int
  have hH_meas := aestronglyMeasurable_hardyAvg hκ hh_int
  have hH_anti := antitoneOn_hardyAvg hh_anti hh_int
  have hH_nn : ∀ t ∈ Ioc 0 κ, 0 ≤ hardyAvg h t := fun t ht ↦
    hardyAvg_nonneg ht.1.le fun s hs ↦ hh_nn s ⟨hs.1, hs.2.trans ht.2⟩
  have hHp_int := hardyAvg_integrableOn_rpow hκ hp hh_nn hh_anti hp_int
  have hcross_int := integrableOn_hardyAvg_rpow_mul hκ hp hh_nn hh_anti hp_int
  set fκ : ℝ := hardyAvg h κ
  have hfκ_nn : 0 ≤ fκ := hH_nn κ ⟨hκ, le_rfl⟩
  have hfκ_mul : κ * fκ = ∫ t in Ioc 0 κ, h t := by
    simp only [fκ]
    rw [hardyAvg_eq_div h hκ.le, intervalIntegral.integral_of_le hκ.le,
      ← mul_assoc, mul_inv_cancel₀ hκ.ne', one_mul]
  have hfκ_rpow : fκ * fκ ^ (p - 1) = fκ ^ p := by
    rw [← Real.rpow_one_add' hfκ_nn (by linarith)]; congr 1; ring
  have hsplit_Ioi : (Ioo (0 : ℝ) fκ ∪ Ioi fκ : Set ℝ) =ᵐ[volume] Ioi (0 : ℝ) := by
    rw [ae_eq_set]
    refine ⟨measure_mono_null (t := ∅) (fun s ⟨h1, h2⟩ ↦ ?_) measure_empty,
      measure_mono_null (t := {fκ}) (fun s ⟨h1, h2⟩ ↦ ?_) (measure_singleton fκ)⟩
    · simp only [mem_union, mem_Ioo, mem_Ioi] at h1 h2
      exact h2 (h1.elim (fun hs ↦ hs.1) (fun hs ↦ hfκ_nn.trans_lt hs))
    · simp only [mem_union, mem_Ioo, mem_Ioi, mem_singleton_iff, not_or] at h1 h2 ⊢
      exact le_antisymm (not_lt.mp h2.2) (not_lt.mp fun hlt ↦ h2.1 ⟨h1, hlt⟩)
  have hdisj_Ioi : Disjoint (Ioo (0 : ℝ) fκ) (Ioi fκ) :=
    disjoint_left.mpr fun _ h1 h2 ↦ lt_asymm h1.2 h2
  have h_below_eq : ∀ s ∈ Ioo 0 fκ, {t ∈ Ioc 0 κ | s < hardyAvg h t} = Ioc 0 κ := fun s hs ↦ by
    ext t; simp only [mem_ofPred_eq, and_iff_left_iff_imp]
    exact fun ht ↦ hs.2.trans_le (hH_anti ht ⟨hκ, le_rfl⟩ ht.2)
  set T : ℝ≥0∞ := ∫⁻ s in Ioi fκ,
    (∫⁻ t in {t ∈ Ioc 0 κ | s < hardyAvg h t}, ENNReal.ofReal (h t)) *
      ENNReal.ofReal (s ^ (p - 2))
  have hEq1 : ENNReal.ofReal (∫ t in Ioc 0 κ, hardyAvg h t ^ p) =
      ENNReal.ofReal (κ * fκ ^ p) + ENNReal.ofReal p * T := by
    have hH_ae_nn : 0 ≤ᵐ[volume.restrict (Ioc 0 κ)] hardyAvg h :=
      (ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦ hH_nn t ht
    rw [ofReal_integral_eq_lintegral_ofReal hHp_int
        (hH_ae_nn.mono fun _ ht ↦ Real.rpow_nonneg ht p),
      lintegral_rpow_eq_lintegral_meas_lt_mul (volume.restrict (Ioc 0 κ))
        hH_ae_nn hH_meas.aemeasurable hp0,
      ← setLIntegral_congr hsplit_Ioi, lintegral_union measurableSet_Ioi hdisj_Ioi, mul_add]
    congr 1
    · have h1 : ∫⁻ s in Ioo 0 fκ,
            (volume.restrict (Ioc 0 κ)) {t | s < hardyAvg h t} * ENNReal.ofReal (s ^ (p - 1)) =
          ENNReal.ofReal κ * ∫⁻ s in Ioo 0 fκ, ENNReal.ofReal (s ^ (p - 1)) := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine setLIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
        rw [Measure.restrict_apply' measurableSet_Ioc, inter_comm]
        have hset : Ioc 0 κ ∩ {t | s < hardyAvg h t} = Ioc 0 κ := h_below_eq s hs
        rw [hset, Real.volume_Ioc, sub_zero]
      rw [h1, TauCeti.lintegral_ofReal_rpow_Ioo (by linarith) hfκ_nn, sub_add_cancel,
        ← mul_assoc, ← ENNReal.ofReal_mul hp0.le, ← ENNReal.ofReal_mul (by positivity)]
      congr 1; field_simp [hp0.ne']
    · congr 1
      refine setLIntegral_congr_fun measurableSet_Ioi fun s (hs : fκ < s) ↦ ?_
      have hs0 : 0 < s := hfκ_nn.trans_lt hs
      have hpow_split : ENNReal.ofReal (s ^ (p - 1)) =
          ENNReal.ofReal s * ENNReal.ofReal (s ^ (p - 2)) := by
        rw [← ENNReal.ofReal_mul hs0.le, ← Real.rpow_one_add' hs0.le (by linarith)]
        congr 2; ring
      rw [Measure.restrict_apply' measurableSet_Ioc, inter_comm, hpow_split, ← mul_assoc,
        mul_comm _ (ENNReal.ofReal s)]
      have hstop := hardyAvg_superlevel_stopping_lintegral hκ hh_nn hh_anti hh_int hs
      rw [show Ioc 0 κ ∩ {t | s < hardyAvg h t} = {t ∈ Ioc 0 κ | s < hardyAvg h t} from rfl, hstop]
  have hEq2 : ENNReal.ofReal (∫ t in Ioc 0 κ, hardyAvg h t ^ (p - 1) * h t) =
      ENNReal.ofReal (κ * fκ ^ p) + ENNReal.ofReal (p - 1) * T := by
    have hcross_ae_nn : 0 ≤ᵐ[volume.restrict (Ioc 0 κ)] fun t ↦ hardyAvg h t ^ (p - 1) * h t :=
      (ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦
        mul_nonneg (Real.rpow_nonneg (hH_nn t ht) (p - 1)) (hh_nn t ht)
    have h_tonelli_Ioi := hardyAvg_tonelli_superlevel_swap hκ hh_anti hh_int
      (S := Ioi (0 : ℝ)) measurableSet_Ioi (p := p)
    have h_inner : ∫⁻ t in Ioc 0 κ, ENNReal.ofReal (h t) *
          ∫⁻ s in Ioi (0 : ℝ) ∩ Iio (hardyAvg h t), ENNReal.ofReal (s ^ (p - 2)) =
        ENNReal.ofReal (1 / (p - 1)) *
          ENNReal.ofReal (∫ t in Ioc 0 κ, hardyAvg h t ^ (p - 1) * h t) := by
      rw [ofReal_integral_eq_lintegral_ofReal hcross_int hcross_ae_nn,
        ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine setLIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
      rw [Ioi_inter_Iio, TauCeti.lintegral_ofReal_rpow_Ioo (by linarith) (hH_nn t ht),
        show (p - 2 : ℝ) + 1 = p - 1 by ring, ← ENNReal.ofReal_mul (hh_nn t ht),
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1; field_simp [hp1.ne']
    have h_lhs_split : ∫⁻ s in Ioi (0 : ℝ),
          (∫⁻ t in {t ∈ Ioc 0 κ | s < hardyAvg h t}, ENNReal.ofReal (h t)) *
            ENNReal.ofReal (s ^ (p - 2)) =
        ENNReal.ofReal (κ * fκ ^ p / (p - 1)) + T := by
      rw [← setLIntegral_congr hsplit_Ioi, lintegral_union measurableSet_Ioi hdisj_Ioi]
      congr 1
      have h_below : ∫⁻ s in Ioo 0 fκ,
            (∫⁻ t in {t ∈ Ioc 0 κ | s < hardyAvg h t}, ENNReal.ofReal (h t)) *
              ENNReal.ofReal (s ^ (p - 2)) =
          ENNReal.ofReal (κ * fκ) * ∫⁻ s in Ioo 0 fκ, ENNReal.ofReal (s ^ (p - 2)) := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine setLIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
        rw [h_below_eq s hs, ← ofReal_integral_eq_lintegral_ofReal hh_int
          ((ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦ hh_nn t ht), hfκ_mul]
      rw [h_below, TauCeti.lintegral_ofReal_rpow_Ioo (by linarith) hfκ_nn,
        show (p - 2 : ℝ) + 1 = p - 1 by ring, ← ENNReal.ofReal_mul (mul_nonneg hκ.le hfκ_nn)]
      congr 1
      calc
        κ * fκ * (fκ ^ (p - 1) / (p - 1)) = κ * (fκ * fκ ^ (p - 1)) / (p - 1) := by ring
        _ = κ * fκ ^ p / (p - 1) := by rw [hfκ_rpow]
    have hcomb : ENNReal.ofReal (1 / (p - 1)) *
          ENNReal.ofReal (∫ t in Ioc 0 κ, hardyAvg h t ^ (p - 1) * h t) =
        ENNReal.ofReal (κ * fκ ^ p / (p - 1)) + T := by
      rw [← h_inner, ← h_tonelli_Ioi, h_lhs_split]
    have hmul := congrArg (ENNReal.ofReal (p - 1) * ·) hcomb
    rw [← mul_assoc, ← ENNReal.ofReal_mul hp1.le, mul_one_div_cancel hp1.ne', ENNReal.ofReal_one,
      one_mul, mul_add, ← ENNReal.ofReal_mul hp1.le, mul_div_cancel₀ _ hp1.ne'] at hmul
    exact hmul
  have hT_ne_top : T ≠ ⊤ := by
    intro htop
    rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hp0).ne', add_top] at hEq1
    exact ENNReal.ofReal_ne_top hEq1
  have h1_real : ∫ t in Ioc 0 κ, hardyAvg h t ^ p = κ * fκ ^ p + p * T.toReal := by
    have := congrArg ENNReal.toReal hEq1
    rw [ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioc fun t ht ↦
        Real.rpow_nonneg (hH_nn t ht) p),
      ENNReal.toReal_add ENNReal.ofReal_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hT_ne_top),
      ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_mul,
      ENNReal.toReal_ofReal hp0.le] at this
    exact this
  have h2_real : ∫ t in Ioc 0 κ, hardyAvg h t ^ (p - 1) * h t =
      κ * fκ ^ p + (p - 1) * T.toReal := by
    have := congrArg ENNReal.toReal hEq2
    rw [ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioc fun t ht ↦
        mul_nonneg (Real.rpow_nonneg (hH_nn t ht) (p - 1)) (hh_nn t ht)),
      ENNReal.toReal_add ENNReal.ofReal_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hT_ne_top),
      ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_mul,
      ENNReal.toReal_ofReal hp1.le] at this
    exact this
  rw [h1_real, h2_real]
  ring

/-- **Melas `(p, β)` inequality** for the Hardy averaging operator on `(0, κ]`: for `1 < p`,
`0 < β`, `0 < κ`, and a nonnegative antitone function `h ∈ L^p((0, κ])`,
`(β + 1) ^ (-(p - 1)) * κ ^ (-(p - 1)) * (∫ h) ^ p +
  ((p - 1) * β / (β + 1) ^ p) * ∫ (hardyAvg h) ^ p ≤ ∫ h ^ p`. -/
theorem melas_hardyAvg_ineq {β : ℝ} (hκ : 0 < κ) (hp : 1 < p) (hβ : 0 < β)
    (hh_nn : ∀ t ∈ Ioc 0 κ, 0 ≤ h t) (hh_anti : AntitoneOn h (Ioc 0 κ))
    (hp_int : IntegrableOn (fun t ↦ h t ^ p) (Ioc 0 κ)) :
    (β + 1) ^ (-(p - 1)) * κ ^ (-(p - 1)) * (∫ t in Ioc 0 κ, h t) ^ p +
        ((p - 1) * β / (β + 1) ^ p) * ∫ t in Ioc 0 κ, hardyAvg h t ^ p ≤
      ∫ t in Ioc 0 κ, h t ^ p := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hβ1 : 0 < β + 1 := by linarith
  have hHp_int := hardyAvg_integrableOn_rpow hκ hp hh_nn hh_anti hp_int
  have hcross_int := integrableOn_hardyAvg_rpow_mul hκ hp hh_nn hh_anti hp_int
  have hH_nn : ∀ t ∈ Ioc 0 κ, 0 ≤ hardyAvg h t := fun t ht ↦
    hardyAvg_nonneg ht.1.le fun s hs ↦ hh_nn s ⟨hs.1, hs.2.trans ht.2⟩
  have hpq : p.HolderConjugate (p / (p - 1)) := Real.HolderConjugate.conjExponent hp
  have h_ptwise : ∀ t ∈ Ioc 0 κ,
      (p / (β + 1) ^ (p - 1)) * (hardyAvg h t ^ (p - 1) * h t) ≤
        h t ^ p + ((p - 1) / (β + 1) ^ p) * hardyAvg h t ^ p := by
    intro t ht
    have hy := Real.young_inequality_of_nonneg (hh_nn t ht)
      (Real.rpow_nonneg (div_nonneg (hH_nn t ht) hβ1.le) (p - 1)) hpq
    have h_lhs : h t * (hardyAvg h t / (β + 1)) ^ (p - 1) =
        (hardyAvg h t ^ (p - 1) * h t) / (β + 1) ^ (p - 1) := by
      rw [Real.div_rpow (hH_nn t ht) hβ1.le]; ring
    have h_rhs : ((hardyAvg h t / (β + 1)) ^ (p - 1)) ^ (p / (p - 1)) =
        hardyAvg h t ^ p / (β + 1) ^ p := by
      rw [← Real.rpow_mul (div_nonneg (hH_nn t ht) hβ1.le), mul_div_cancel₀ _ hp1.ne',
        Real.div_rpow (hH_nn t ht) hβ1.le]
    rw [h_lhs, h_rhs] at hy
    have hy' := mul_le_mul_of_nonneg_left hy hp0.le
    have h1 : p * (hardyAvg h t ^ (p - 1) * h t / (β + 1) ^ (p - 1)) =
        (p / (β + 1) ^ (p - 1)) * (hardyAvg h t ^ (p - 1) * h t) := by ring
    have h2 : p * (h t ^ p / p + hardyAvg h t ^ p / (β + 1) ^ p / (p / (p - 1))) =
        h t ^ p + ((p - 1) / (β + 1) ^ p) * hardyAvg h t ^ p := by
      have hβp : (β + 1) ^ p ≠ 0 := (Real.rpow_pos_of_pos hβ1 p).ne'
      field_simp [hp0.ne', hp1.ne', hβp]
    linarith
  have h_int_ineq : (p / (β + 1) ^ (p - 1)) * ∫ t in Ioc 0 κ, hardyAvg h t ^ (p - 1) * h t ≤
      (∫ t in Ioc 0 κ, h t ^ p) + ((p - 1) / (β + 1) ^ p) * ∫ t in Ioc 0 κ, hardyAvg h t ^ p := by
    have hmono := setIntegral_mono_on (hcross_int.const_mul (p / (β + 1) ^ (p - 1)))
      (hp_int.add (hHp_int.const_mul ((p - 1) / (β + 1) ^ p))) measurableSet_Ioc h_ptwise
    dsimp only [Pi.add_apply] at hmono
    rw [integral_const_mul, integral_add hp_int (hHp_int.const_mul _),
      integral_const_mul] at hmono
    exact hmono
  have hibp := hardyAvg_ibp_identity hκ hp hh_nn hh_anti hp_int
  have h_endpt : κ * hardyAvg h κ ^ p = κ ^ (-(p - 1)) * (∫ t in Ioc 0 κ, h t) ^ p := by
    have hI_nn : 0 ≤ ∫ t in Ioc 0 κ, h t := setIntegral_nonneg measurableSet_Ioc hh_nn
    rw [hardyAvg_eq_div h hκ.le, intervalIntegral.integral_of_le hκ.le,
      Real.mul_rpow (inv_nonneg.mpr hκ.le) hI_nn, ← mul_assoc,
      Real.inv_rpow hκ.le, ← Real.rpow_neg hκ.le, ← Real.rpow_one_add' hκ.le (by linarith)]
    congr 2; ring
  have h_β_pow : (β + 1) ^ p = (β + 1) * (β + 1) ^ (p - 1) := by
    rw [← Real.rpow_one_add' hβ1.le (by linarith)]; congr 1; ring
  have h_β_neg : (β + 1) ^ (-(p - 1)) = ((β + 1) ^ (p - 1))⁻¹ := Real.rpow_neg hβ1.le (p - 1)
  have hβp1 : (β + 1) ^ (p - 1) ≠ 0 := (Real.rpow_pos_of_pos hβ1 (p - 1)).ne'
  have h_ibp_div : (p / (β + 1) ^ (p - 1)) * ∫ t in Ioc 0 κ, hardyAvg h t ^ (p - 1) * h t =
      ((p - 1) / (β + 1) ^ (p - 1)) * (∫ t in Ioc 0 κ, hardyAvg h t ^ p) +
        (β + 1) ^ (-(p - 1)) * κ ^ (-(p - 1)) * (∫ t in Ioc 0 κ, h t) ^ p := by
    calc
      (p / (β + 1) ^ (p - 1)) * ∫ t in Ioc 0 κ, hardyAvg h t ^ (p - 1) * h t
          = (p * ∫ t in Ioc 0 κ, hardyAvg h t ^ (p - 1) * h t) / (β + 1) ^ (p - 1) := by ring
      _ = ((p - 1) * (∫ t in Ioc 0 κ, hardyAvg h t ^ p) + κ * hardyAvg h κ ^ p) /
            (β + 1) ^ (p - 1) := by rw [hibp]
      _ = ((p - 1) / (β + 1) ^ (p - 1)) * (∫ t in Ioc 0 κ, hardyAvg h t ^ p) +
            (β + 1) ^ (-(p - 1)) * κ ^ (-(p - 1)) * (∫ t in Ioc 0 κ, h t) ^ p := by
          rw [h_endpt, h_β_neg]; field_simp [hβp1]
  have h_coeff : ((p - 1) / (β + 1) ^ (p - 1)) * (∫ t in Ioc 0 κ, hardyAvg h t ^ p) -
      ((p - 1) / (β + 1) ^ p) * (∫ t in Ioc 0 κ, hardyAvg h t ^ p) =
      ((p - 1) * β / (β + 1) ^ p) * ∫ t in Ioc 0 κ, hardyAvg h t ^ p := by
    rw [h_β_pow]; field_simp [hβ1.ne', hβp1]; ring
  linarith

/-- Rearranged form of Melas's `(p, β)` inequality bounding `∫ (hardyAvg h) ^ p` explicitly. -/
theorem integral_rpow_hardyAvg_le_melas {β : ℝ} (hκ : 0 < κ) (hp : 1 < p) (hβ : 0 < β)
    (hh_nn : ∀ t ∈ Ioc 0 κ, 0 ≤ h t) (hh_anti : AntitoneOn h (Ioc 0 κ))
    (hp_int : IntegrableOn (fun t ↦ h t ^ p) (Ioc 0 κ)) :
    ∫ t in Ioc 0 κ, hardyAvg h t ^ p ≤
      ((β + 1) / β) *
        (((β + 1) ^ (p - 1) * (∫ t in Ioc 0 κ, h t ^ p) -
          κ ^ (-(p - 1)) * (∫ t in Ioc 0 κ, h t) ^ p) / (p - 1)) := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hβ1 : 0 < β + 1 := by linarith
  have hβp : 0 < (β + 1) ^ p := Real.rpow_pos_of_pos hβ1 p
  have hβp1 : 0 < (β + 1) ^ (p - 1) := Real.rpow_pos_of_pos hβ1 (p - 1)
  have h_β_pow : (β + 1) ^ p = (β + 1) * (β + 1) ^ (p - 1) := by
    rw [← Real.rpow_one_add' hβ1.le (by linarith)]; congr 1; ring
  have h_β_neg : (β + 1) ^ (-(p - 1)) = ((β + 1) ^ (p - 1))⁻¹ := Real.rpow_neg hβ1.le (p - 1)
  have hmul := mul_le_mul_of_nonneg_left
    (melas_hardyAvg_ineq hκ hp hβ hh_nn hh_anti hp_int) (div_pos hβp (mul_pos hp1 hβ)).le
  have hL : ((β + 1) ^ p / ((p - 1) * β)) *
        ((β + 1) ^ (-(p - 1)) * κ ^ (-(p - 1)) * (∫ t in Ioc 0 κ, h t) ^ p +
          ((p - 1) * β / (β + 1) ^ p) * ∫ t in Ioc 0 κ, hardyAvg h t ^ p) =
      ((β + 1) / β) * (κ ^ (-(p - 1)) * (∫ t in Ioc 0 κ, h t) ^ p / (p - 1)) +
        ∫ t in Ioc 0 κ, hardyAvg h t ^ p := by
    rw [h_β_neg, h_β_pow]; field_simp [hβ1.ne', hβp1.ne', hp1.ne', hβ.ne']
  have hR : ((β + 1) ^ p / ((p - 1) * β)) * ∫ t in Ioc 0 κ, h t ^ p =
      ((β + 1) / β) * ((β + 1) ^ (p - 1) * (∫ t in Ioc 0 κ, h t ^ p) / (p - 1)) := by
    rw [h_β_pow]; field_simp [hβ1.ne', hβp1.ne', hp1.ne', hβ.ne']
  have hsub : ((β + 1) / β) *
        (((β + 1) ^ (p - 1) * (∫ t in Ioc 0 κ, h t ^ p) -
          κ ^ (-(p - 1)) * (∫ t in Ioc 0 κ, h t) ^ p) / (p - 1)) =
      ((β + 1) / β) * ((β + 1) ^ (p - 1) * (∫ t in Ioc 0 κ, h t ^ p) / (p - 1)) -
        ((β + 1) / β) * (κ ^ (-(p - 1)) * (∫ t in Ioc 0 κ, h t) ^ p / (p - 1)) := by
    field_simp [hβ.ne', hp1.ne']
  linarith

end AntitoneProperties

/-! ### Section 4: Power-Law Extremizer Family and Concrete Witnesses -/

section PowerProfileAndWitnesses

/-- The power-law extremizer profile `t ↦ c * t ^ (-1 + 1 / ε)` for the Hardy averaging operator
and Melas's inequality. -/
noncomputable def hardyPowerProfile (c ε t : ℝ) : ℝ :=
  c * t ^ (-1 + 1 / ε)

/-- Definitional formula for `hardyPowerProfile`. -/
theorem hardyPowerProfile_def (c ε t : ℝ) :
    hardyPowerProfile c ε t = c * t ^ (-1 + 1 / ε) :=
  rfl

/-- Positivity of `hardyPowerProfile c ε t` for `c > 0` and `t > 0`. -/
theorem hardyPowerProfile_pos {c ε t : ℝ} (hc : 0 < c) (ht : 0 < t) :
    0 < hardyPowerProfile c ε t :=
  mul_pos hc (Real.rpow_pos_of_pos ht _)

/-- Antitonicity of `hardyPowerProfile c ε` on `(0, κ]` for `0 < c` and `1 ≤ ε`. -/
theorem antitoneOn_hardyPowerProfile {c ε κ : ℝ} (hc : 0 < c) (hε : 1 ≤ ε) :
    AntitoneOn (hardyPowerProfile c ε) (Ioc 0 κ) := by
  intro a ha b _ hab
  have hexp : -1 + 1 / ε ≤ 0 := by linarith [(div_le_one (zero_lt_one.trans_le hε)).mpr hε]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos ha.1 hab hexp) hc.le

/-- `L^1`-integrability of `hardyPowerProfile c ε` on `(0, κ]` for `0 < ε` and `0 ≤ κ`. -/
theorem integrableOn_hardyPowerProfile {c ε κ : ℝ} (hε : 0 < ε) (hκ : 0 ≤ κ) :
    IntegrableOn (hardyPowerProfile c ε) (Ioc 0 κ) := by
  have hexp : -1 < -1 + 1 / ε := by linarith [one_div_pos.mpr hε]
  rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le hκ]
  exact (intervalIntegral.intervalIntegrable_rpow' hexp).const_mul c

/-- Exact `L^1` integral of `hardyPowerProfile c ε` on `(0, κ]` for `0 < ε` and `0 ≤ κ`:
`∫ t in Ioc 0 κ, hardyPowerProfile c ε t = c * ε * κ ^ (1 / ε)`. -/
theorem integral_hardyPowerProfile {c ε κ : ℝ} (hε : 0 < ε) (hκ : 0 ≤ κ) :
    ∫ t in Ioc 0 κ, hardyPowerProfile c ε t = c * ε * κ ^ (1 / ε) := by
  have hexp : -1 < -1 + 1 / ε := by linarith [one_div_pos.mpr hε]
  rw [← intervalIntegral.integral_of_le hκ]
  simp only [hardyPowerProfile_def]
  rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl hexp),
    show (-1 + 1 / ε) + 1 = 1 / ε by ring, Real.zero_rpow (one_div_pos.mpr hε).ne', sub_zero]
  field_simp [hε.ne']

/-- Eigenfunction identity for `hardyPowerProfile`: for `0 < ε` and `0 < t`,
`hardyAvg (hardyPowerProfile c ε) t = ε * hardyPowerProfile c ε t`. -/
theorem hardyAvg_hardyPowerProfile {c ε t : ℝ} (hε : 0 < ε) (ht : 0 < t) :
    hardyAvg (hardyPowerProfile c ε) t = ε * hardyPowerProfile c ε t := by
  rw [hardyAvg_eq_div _ ht.le, intervalIntegral.integral_of_le ht.le,
    integral_hardyPowerProfile hε ht.le, hardyPowerProfile_def]
  have hpow : t⁻¹ * t ^ (1 / ε) = t ^ (-1 + 1 / ε) := by
    rw [← Real.rpow_neg_one t, ← Real.rpow_add ht]
  calc
    t⁻¹ * (c * ε * t ^ (1 / ε)) = ε * (c * (t⁻¹ * t ^ (1 / ε))) := by ring
    _ = ε * (c * t ^ (-1 + 1 / ε)) := by rw [hpow]

/-- `L^p`-integrability of `hardyPowerProfile c ε` on `(0, κ]` for `0 < c`, `0 ≤ κ`, `1 < p`, and
`0 < ε < p / (p - 1)`. -/
theorem integrableOn_rpow_hardyPowerProfile {c ε κ p : ℝ} (hc : 0 < c) (hκ : 0 ≤ κ)
    (hp : 1 < p) (hε : 0 < ε) (hεp : ε < p / (p - 1)) :
    IntegrableOn (fun t ↦ hardyPowerProfile c ε t ^ p) (Ioc 0 κ) := by
  have hnum : 0 < p - (p - 1) * ε := by linarith [(lt_div_iff₀ (sub_pos.mpr hp)).mp hεp]
  have hexp : -1 < p * (-1 + 1 / ε) := by
    have : p * (-1 + 1 / ε) + 1 = (p - (p - 1) * ε) / ε := by field_simp [hε.ne']; ring
    linarith [div_pos hnum hε]
  have hI : IntegrableOn (fun t : ℝ ↦ c ^ p * t ^ (p * (-1 + 1 / ε))) (Ioc 0 κ) := by
    rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le hκ]
    exact (intervalIntegral.intervalIntegrable_rpow' hexp).const_mul (c ^ p)
  refine hI.congr_fun (fun t ht ↦ ?_) measurableSet_Ioc
  simp only [hardyPowerProfile_def]
  rw [Real.mul_rpow hc.le (Real.rpow_nonneg ht.1.le _), ← Real.rpow_mul ht.1.le,
    show (-1 + 1 / ε) * p = p * (-1 + 1 / ε) by ring]

/-- Exact `L^p` integral of `hardyPowerProfile c ε` on `(0, κ]` for `0 < c`, `0 ≤ κ`, `1 < p`, and
`0 < ε < p / (p - 1)`. -/
theorem integral_rpow_hardyPowerProfile {c ε κ p : ℝ} (hc : 0 < c) (hκ : 0 ≤ κ)
    (hp : 1 < p) (hε : 0 < ε) (hεp : ε < p / (p - 1)) :
    ∫ t in Ioc 0 κ, hardyPowerProfile c ε t ^ p =
      c ^ p * (ε / (p - (p - 1) * ε)) * κ ^ (p / ε - (p - 1)) := by
  have hnum : 0 < p - (p - 1) * ε := by linarith [(lt_div_iff₀ (sub_pos.mpr hp)).mp hεp]
  have hsum : p * (-1 + 1 / ε) + 1 = p / ε - (p - 1) := by field_simp [hε.ne']; ring
  have hdiv : p / ε - (p - 1) = (p - (p - 1) * ε) / ε := by field_simp [hε.ne']
  have hsum_pos : 0 < p / ε - (p - 1) := hdiv ▸ div_pos hnum hε
  have hcongr : ∫ t in Ioc 0 κ, hardyPowerProfile c ε t ^ p =
      ∫ t in Ioc 0 κ, c ^ p * t ^ (p * (-1 + 1 / ε)) := by
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
    simp only [hardyPowerProfile_def]
    rw [Real.mul_rpow hc.le (Real.rpow_nonneg ht.1.le _), ← Real.rpow_mul ht.1.le,
      show (-1 + 1 / ε) * p = p * (-1 + 1 / ε) by ring]
  rw [hcongr, ← intervalIntegral.integral_of_le hκ, intervalIntegral.integral_const_mul,
    integral_rpow (Or.inl (by linarith)), hsum, Real.zero_rpow hsum_pos.ne', sub_zero, hdiv]
  field_simp [hε.ne', hnum.ne']

/-- **Exact equality in Melas's `(p, β)` inequality** for `hardyPowerProfile c ε` at `β = ε - 1`,
for `0 < c`, `0 < κ`, `1 < p`, and `1 < ε < p / (p - 1)`. -/
theorem melas_hardyAvg_ineq_eq_powerProfile {c ε κ p : ℝ} (hc : 0 < c) (hκ : 0 < κ)
    (hp : 1 < p) (hε1 : 1 < ε) (hεp : ε < p / (p - 1)) :
    ((ε - 1) + 1) ^ (-(p - 1)) * κ ^ (-(p - 1)) *
        (∫ t in Ioc 0 κ, hardyPowerProfile c ε t) ^ p +
      ((p - 1) * (ε - 1) / ((ε - 1) + 1) ^ p) *
        ∫ t in Ioc 0 κ, hardyAvg (hardyPowerProfile c ε) t ^ p =
      ∫ t in Ioc 0 κ, hardyPowerProfile c ε t ^ p := by
  have hε0 : 0 < ε := zero_lt_one.trans hε1
  have hnum : 0 < p - (p - 1) * ε := by linarith [(lt_div_iff₀ (sub_pos.mpr hp)).mp hεp]
  have hH_int : ∫ t in Ioc 0 κ, hardyAvg (hardyPowerProfile c ε) t ^ p =
      ε ^ p * ∫ t in Ioc 0 κ, hardyPowerProfile c ε t ^ p := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
    rw [hardyAvg_hardyPowerProfile hε0 ht.1,
      Real.mul_rpow hε0.le (hardyPowerProfile_pos hc ht.1).le]
  rw [sub_add_cancel, hH_int, integral_hardyPowerProfile hε0 hκ.le,
    integral_rpow_hardyPowerProfile hc hκ.le hp hε0 hεp]
  have hterm1 : ε ^ (-(p - 1)) * κ ^ (-(p - 1)) * (c * ε * κ ^ (1 / ε)) ^ p =
      c ^ p * ε * κ ^ (p / ε - (p - 1)) := by
    rw [Real.mul_rpow (mul_nonneg hc.le hε0.le) (Real.rpow_nonneg hκ.le _),
      Real.mul_rpow hc.le hε0.le, ← Real.rpow_mul hκ.le, show 1 / ε * p = p / ε by ring]
    have hε_comb : ε ^ (-(p - 1)) * ε ^ p = ε := by
      rw [← Real.rpow_add hε0, show -(p - 1) + p = (1 : ℝ) by ring, Real.rpow_one]
    have hκ_comb : κ ^ (-(p - 1)) * κ ^ (p / ε) = κ ^ (p / ε - (p - 1)) := by
      rw [← Real.rpow_add hκ]; congr 1; ring
    calc
      ε ^ (-(p - 1)) * κ ^ (-(p - 1)) * (c ^ p * ε ^ p * κ ^ (p / ε))
          = c ^ p * (ε ^ (-(p - 1)) * ε ^ p) * (κ ^ (-(p - 1)) * κ ^ (p / ε)) := by ring
      _ = c ^ p * ε * κ ^ (p / ε - (p - 1)) := by rw [hε_comb, hκ_comb]
  rw [hterm1]
  have hεp_ne : ε ^ p ≠ 0 := (Real.rpow_pos_of_pos hε0 p).ne'
  have halg : 1 + (p - 1) * (ε - 1) / (p - (p - 1) * ε) = 1 / (p - (p - 1) * ε) := by
    field_simp [hnum.ne']; ring
  calc
    c ^ p * ε * κ ^ (p / ε - (p - 1)) +
        (p - 1) * (ε - 1) / ε ^ p *
          (ε ^ p * (c ^ p * (ε / (p - (p - 1) * ε)) * κ ^ (p / ε - (p - 1))))
        = c ^ p * ε * κ ^ (p / ε - (p - 1)) *
            (1 + (p - 1) * (ε - 1) / (p - (p - 1) * ε)) := by
          field_simp [hεp_ne, hnum.ne']
    _ = c ^ p * ε * κ ^ (p / ε - (p - 1)) * (1 / (p - (p - 1) * ε)) := by rw [halg]
    _ = c ^ p * (ε / (p - (p - 1) * ε)) * κ ^ (p / ε - (p - 1)) := by ring

/-- Rearranged Melas equality for `hardyPowerProfile c ε` at `β = ε - 1`. -/
theorem integral_rpow_hardyAvg_eq_melas_powerProfile {c ε κ p : ℝ} (hc : 0 < c) (hκ : 0 < κ)
    (hp : 1 < p) (hε1 : 1 < ε) (hεp : ε < p / (p - 1)) :
    ∫ t in Ioc 0 κ, hardyAvg (hardyPowerProfile c ε) t ^ p =
      (((ε - 1) + 1) / (ε - 1)) *
        ((((ε - 1) + 1) ^ (p - 1) * (∫ t in Ioc 0 κ, hardyPowerProfile c ε t ^ p) -
          κ ^ (-(p - 1)) * (∫ t in Ioc 0 κ, hardyPowerProfile c ε t) ^ p) / (p - 1)) := by
  have hε0 : 0 < ε := zero_lt_one.trans hε1
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hβ : 0 < ε - 1 := sub_pos.mpr hε1
  have heq := melas_hardyAvg_ineq_eq_powerProfile hc hκ hp hε1 hεp
  rw [sub_add_cancel] at heq ⊢
  have h_ε_pow : ε ^ p = ε * ε ^ (p - 1) := by
    rw [← Real.rpow_one_add' hε0.le (by linarith)]; congr 1; ring
  have h_ε_neg : ε ^ (-(p - 1)) = (ε ^ (p - 1))⁻¹ := Real.rpow_neg hε0.le (p - 1)
  have hεp1 : ε ^ (p - 1) ≠ 0 := (Real.rpow_pos_of_pos hε0 (p - 1)).ne'
  rw [h_ε_neg, h_ε_pow] at heq
  have hmul := congrArg (fun x ↦ (ε * ε ^ (p - 1) / ((p - 1) * (ε - 1))) * x) heq
  have hL : ε * ε ^ (p - 1) / ((p - 1) * (ε - 1)) *
        ((ε ^ (p - 1))⁻¹ * κ ^ (-(p - 1)) * (∫ t in Ioc 0 κ, hardyPowerProfile c ε t) ^ p +
          (p - 1) * (ε - 1) / (ε * ε ^ (p - 1)) *
            ∫ t in Ioc 0 κ, hardyAvg (hardyPowerProfile c ε) t ^ p) =
      (ε / (ε - 1)) * (κ ^ (-(p - 1)) * (∫ t in Ioc 0 κ, hardyPowerProfile c ε t) ^ p / (p - 1)) +
        ∫ t in Ioc 0 κ, hardyAvg (hardyPowerProfile c ε) t ^ p := by
    field_simp [hε0.ne', hεp1, hp1.ne', hβ.ne']
  have hR : ε * ε ^ (p - 1) / ((p - 1) * (ε - 1)) *
        ∫ t in Ioc 0 κ, hardyPowerProfile c ε t ^ p =
      (ε / (ε - 1)) *
        (ε ^ (p - 1) * (∫ t in Ioc 0 κ, hardyPowerProfile c ε t ^ p) / (p - 1)) := by
    field_simp [hε0.ne', hεp1, hp1.ne', hβ.ne']
  have hsub : ε / (ε - 1) * ((ε ^ (p - 1) * (∫ t in Ioc 0 κ, hardyPowerProfile c ε t ^ p) -
        κ ^ (-(p - 1)) * (∫ t in Ioc 0 κ, hardyPowerProfile c ε t) ^ p) / (p - 1)) =
      (ε / (ε - 1)) * (ε ^ (p - 1) * (∫ t in Ioc 0 κ, hardyPowerProfile c ε t ^ p) / (p - 1)) -
        (ε / (ε - 1)) *
          (κ ^ (-(p - 1)) * (∫ t in Ioc 0 κ, hardyPowerProfile c ε t) ^ p / (p - 1)) := by
    field_simp [hβ.ne', hp1.ne']
  linarith

/-- **Non-vacuity strict-inequality witness** on `(0, 1]`: for the two-step antitone profile
`h t = if t ≤ 1 / 2 then 2 else 1`, all hypotheses of the `L^2` strict Hardy theorem hold and
`∫ t in Ioc 0 1, h t ^ (2 : ℝ) < ∫ t in Ioc 0 1, hardyAvg h t ^ (2 : ℝ)`. -/
theorem hardyAvg_strict_step_witness :
    let h : ℝ → ℝ := fun t ↦ if t ≤ 1 / 2 then 2 else 1
    (∀ t ∈ Ioc 0 1, 0 ≤ h t) ∧ AntitoneOn h (Ioc 0 1) ∧
      IntegrableOn (fun t ↦ h t ^ (2 : ℝ)) (Ioc 0 1) ∧
      ∫ t in Ioc 0 1, h t ^ (2 : ℝ) < ∫ t in Ioc 0 1, hardyAvg h t ^ (2 : ℝ) := by
  intro h
  have h_nn : ∀ t ∈ Ioc 0 1, 0 ≤ h t := fun t _ ↦ by dsimp only [h]; split_ifs <;> norm_num
  have h_anti : AntitoneOn h (Ioc 0 1) := fun a _ b _ hab ↦ by
    dsimp only [h]; split_ifs <;> linarith
  have h_int2 : IntegrableOn (fun t ↦ h t ^ (2 : ℝ)) (Ioc 0 1) := by
    refine (integrableOn_const (C := (4 : ℝ)) (by simp)).mono'
      (((aemeasurable_restrict_of_antitoneOn measurableSet_Ioc h_anti).pow_const
        (2 : ℝ)).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (h_nn t ht) 2), Real.rpow_two]
    dsimp only [h]; split_ifs <;> norm_num
  have h_nc : ¬ ∃ c : ℝ, ∀ᵐ t ∂volume.restrict (Ioc 0 1), h t = c := by
    rintro ⟨c, hc⟩
    obtain ⟨t₁, ht₁, htc₁⟩ := exists_mem_Ioc_of_ae (by norm_num : (0 : ℝ) < 1 / 2)
      (ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_right (by norm_num)) hc)
    obtain ⟨t₂, ht₂, htc₂⟩ := exists_mem_Ioc_of_ae (by norm_num : (1 / 2 : ℝ) < 1)
      (ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_left (by norm_num)) hc)
    have h1 : h t₁ = 2 := by
      dsimp only [h]; rw [ite_eq_left_iff]; intro hnot; exact absurd ht₁.2 hnot
    have h2 : h t₂ = 1 := by
      dsimp only [h]; rw [ite_eq_right_iff]; intro hle; exact absurd hle (not_le.mpr ht₂.1)
    linarith
  exact ⟨h_nn, h_anti, h_int2,
    integral_rpow_lt_integral_rpow_hardyAvg zero_lt_one one_lt_two h_nn h_anti h_int2 h_nc⟩

/-- **Sharpness witness**: at the critical exponent `ε = 2 = p / (p - 1)` for `p = 2`, the
power-law profile `hardyPowerProfile 1 2` is positive, antitone, and `L^1`-integrable on `(0, 1]`,
yet fails to be `L^2`-integrable on `(0, 1]`. -/
theorem not_integrableOn_sq_hardyPowerProfile :
    ¬ IntegrableOn (fun t ↦ hardyPowerProfile 1 2 t ^ (2 : ℝ)) (Ioc 0 1) := by
  intro hint
  have hinv : IntegrableOn (fun t : ℝ ↦ t⁻¹) (Ioc 0 1) := by
    refine hint.congr_fun (fun t ht ↦ ?_) measurableSet_Ioc
    simp only [hardyPowerProfile_def, one_mul]
    rw [← Real.rpow_mul ht.1.le, show (-1 + 1 / (2 : ℝ)) * (2 : ℝ) = -1 by norm_num,
      Real.rpow_neg_one]
  have hI : IntervalIntegrable (fun t : ℝ ↦ t⁻¹) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr hinv
  rw [intervalIntegrable_inv_iff] at hI
  rcases hI with h01 | h0not
  · norm_num at h01
  · exact h0not (left_mem_uIcc (a := (0 : ℝ)) (b := 1))

end PowerProfileAndWitnesses

end MeasureTheory
