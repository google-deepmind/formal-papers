/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Fourier.ValleePoussin
public import PaperLib.Analysis.HarmonicAnalysis.PeriodicSchrodinger.Basic
public import PaperLib.MeasureTheory.Geometric.FrostmanLemma

import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Fractal-Measure Maximal Transfer and 1D Borel Frostman Lemma on the Circle

Fractal-measure transfer theory on `UnitAddCircle` (`𝕋 = ℝ/ℤ`) and `[0, 1] ⊂ ℝ`:
1. 1D Borel Frostman's lemma on `ℝ` and `UnitAddCircle`, and circle translation invariance.
2. De la Vallée Poussin kernel pointwise decay and dyadic-shell Frostman integral bound.
3. Unconditional frequency-localized fractal maximal transfer (`lintegral` and Bochner `L^p`).

## Main declarations

* `AddCircle.exists_frostmanMeasure_real_of_measurableSet`,
  `AddCircle.exists_frostmanMeasure_unitAddCircle_of_measurableSet`,
  `AddCircle.isFrostmanMeasure_map_add_left`, `AddCircle.isFrostmanMeasure_map_sub_left`,
  `AddCircle.integral_map_add_left`.
* `AddCircle.norm_valleePoussinKernel_le`, `AddCircle.lintegral_enorm_valleePoussinKernel_le`.
* `AddCircle.periodicSchrodingerCircle_eq_circleConv_valleePoussin`,
  `AddCircle.periodicSchrodingerMaxCircle_Ioo_eq_Icc`,
  `AddCircle.periodicSchrodingerMaxCircle_nonneg`,
  `AddCircle.lintegral_periodicSchrodingerMaxCircle_rpow_le`,
  `AddCircle.integral_periodicSchrodingerMaxCircle_rpow_le`,
  `AddCircle.integral_periodicSchrodingerMaxCircle_Icc_one_rpow_le`,
  `AddCircle.integral_periodicSchrodingerMaxCircle_four_le`.

## References

* Alex Barron, *An $L^4$ maximal estimate for quadratic Weyl sums*, arXiv:2011.09885 (2021)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal Real

namespace AddCircle

/-! ### Part 1: 1D Borel Frostman's Lemma on `ℝ` and `UnitAddCircle` -/

private def realToEuclidOneIso : ℝ ≃ᵢ EuclideanSpace ℝ (Fin 1) where
  toFun x := WithLp.toLp 2 (fun _ ↦ x)
  invFun v := v 0
  left_inv _ := rfl
  right_inv v := by ext i; rw [Fin.eq_zero i]
  isometry_toFun := Isometry.of_dist_eq fun a b ↦ by
    rw [EuclideanSpace.dist_eq]; simp [Real.dist_eq, Real.sqrt_sq_eq_abs]

private lemma measurable_coe_unitAddCircle : Measurable ((↑) : ℝ → UnitAddCircle) :=
  (AddCircle.continuous_mk' (1 : ℝ)).measurable

private lemma preimage_unitAddCircle_inter_Ico (S : Set UnitAddCircle) :
    ((↑) : ℝ → UnitAddCircle) '' (((↑) : ℝ → UnitAddCircle) ⁻¹' S ∩ Set.Ico 0 1) = S := by
  ext z; simp only [mem_image, mem_inter_iff, mem_preimage, mem_Ico]
  refine ⟨fun ⟨x, ⟨hxS, _⟩, hxz⟩ ↦ hxz ▸ hxS, fun hzS ↦ ?_⟩
  obtain ⟨b, hb, rfl⟩ := AddCircle.eq_coe_Ico (p := (1 : ℝ)) z
  exact ⟨b, ⟨hzS, hb⟩, rfl⟩

/-- **1D Borel Frostman's Lemma on `ℝ`**: for every `γ ≥ 0` and Borel measurable set `S ⊆ ℝ`
with `0 < μH[γ] S`, there exist a finite Borel measure `μ` on `ℝ` and a constant `C : ℝ≥0∞` with
`μ Sᶜ = 0`, `0 < μ S`, and `MeasureTheory.IsFrostmanMeasure μ γ C ⊤`. -/
theorem exists_frostmanMeasure_real_of_measurableSet {γ : ℝ} (hγ : 0 ≤ γ) {S : Set ℝ}
    (hS : MeasurableSet S) (hpos : 0 < μH[γ] S) :
    ∃ (μ : Measure ℝ) (C : ℝ≥0∞),
      IsFiniteMeasure μ ∧ μ Sᶜ = 0 ∧ 0 < μ S ∧ MeasureTheory.IsFrostmanMeasure μ γ C ⊤ := by
  let e := realToEuclidOneIso
  have hE_meas : MeasurableSet (e '' S) :=
    e.toHomeomorph.isClosedEmbedding.measurableEmbedding.measurableSet_image.mpr hS
  have hE_pos : 0 < μH[γ] (e '' S) := by rwa [e.hausdorffMeasure_image]
  obtain ⟨ν, C, _, hν_compl, hν_pos, hν_frost⟩ :=
    MeasureTheory.exists_frostmanMeasure_of_measurableSet hγ hE_meas hE_pos
  let μ : Measure ℝ := ν.map e.symm
  have hpre_S : e.symm ⁻¹' S = e '' S := by
    ext v; simp only [mem_preimage, mem_image]
    exact ⟨fun hv ↦ ⟨e.symm v, hv, e.apply_symm_apply v⟩,
      fun ⟨x, hx, hxv⟩ ↦ hxv ▸ (e.symm_apply_apply x).symm ▸ hx⟩
  refine ⟨μ, C, Measure.isFiniteMeasure_map ν e.symm, ?_, ?_,
    ENNReal.zero_lt_top, hν_frost.const_ne_top, fun x r _ ↦ ?_⟩
  · rw [Measure.map_apply e.symm.continuous.measurable hS.compl, preimage_compl, hpre_S]
    exact hν_compl
  · rw [Measure.map_apply e.symm.continuous.measurable hS, hpre_S]; exact hν_pos
  · rw [Measure.map_apply e.symm.continuous.measurable Metric.isClosed_closedEBall.measurableSet]
    have hpre_ball : e.symm ⁻¹' Metric.closedEBall x r = Metric.closedEBall (e x) r := by
      ext v; simp only [mem_preimage, Metric.mem_closedEBall]
      rw [← e.apply_symm_apply v, e.edist_eq, e.apply_symm_apply]
    rw [hpre_ball]; exact hν_frost.measure_closedEBall_le (e x) le_top

private lemma unitAddCircle_preimage_closedBall_inter_Ico_subset (z : UnitAddCircle) (r : ℝ) :
    ∃ x₁ x₂ x₃ : ℝ,
      ((↑) : ℝ → UnitAddCircle) ⁻¹' Metric.closedBall z r ∩ Set.Ico 0 1 ⊆
        Metric.closedBall x₁ r ∪ Metric.closedBall x₂ r ∪ Metric.closedBall x₃ r := by
  obtain ⟨x₀, hx₀, rfl⟩ := AddCircle.eq_coe_Ico (p := (1 : ℝ)) z
  rcases le_or_gt (1 / 2 : ℝ) r with hr | hr
  · refine ⟨1 / 2, 1 / 2, 1 / 2, fun y hy ↦ ?_⟩
    left; left; rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
    exact ⟨by linarith [hy.2.1, hy.2.2], by linarith [hy.2.1, hy.2.2]⟩
  · refine ⟨x₀ - 1, x₀, x₀ + 1, fun y ⟨hyB, hyI⟩ ↦ ?_⟩
    rw [mem_preimage, Metric.mem_closedBall, dist_eq_norm, ← AddCircle.coe_sub,
      AddCircle.norm_eq] at hyB
    simp only [inv_one, one_mul, mul_one] at hyB
    set k : ℤ := round (y - x₀)
    have hbd : |k| ≤ 1 := by
      have hk_le : |(k : ℝ)| ≤ |y - x₀| + |y - x₀ - (k : ℝ)| := by
        simpa [show (y - x₀) - (y - x₀ - (k : ℝ)) = (k : ℝ) by ring] using
          abs_sub (y - x₀) (y - x₀ - (k : ℝ))
      have habs_yx : |y - x₀| < 1 :=
        abs_lt.mpr ⟨by linarith [hyI.1, hx₀.2], by linarith [hyI.2, hx₀.1]⟩
      have hk_int : |k| < 2 := by exact_mod_cast (by linarith : |(k : ℝ)| < 2)
      omega
    have hk_cases : k = -1 ∨ k = 0 ∨ k = 1 := by
      rw [abs_le] at hbd
      omega
    rcases hk_cases with h | h | h
    · left; left; rw [Metric.mem_closedBall, Real.dist_eq,
        show y - (x₀ - 1) = y - x₀ - (k : ℝ) by rw [h]; push_cast; ring]
      exact hyB
    · left; right; rw [Metric.mem_closedBall, Real.dist_eq,
        show y - x₀ = y - x₀ - (k : ℝ) by rw [h]; simp]
      exact hyB
    · right; rw [Metric.mem_closedBall, Real.dist_eq,
        show y - (x₀ + 1) = y - x₀ - (k : ℝ) by rw [h]; push_cast; ring]
      exact hyB

/-- **1D Borel Frostman's Lemma on `UnitAddCircle`**: for every `γ ≥ 0` and Borel measurable set
`S ⊆ UnitAddCircle` with `0 < μH[γ] S`, there exist a finite Borel measure `μ` on `UnitAddCircle`
and a constant `C : ℝ≥0∞` with `μ Sᶜ = 0`, `0 < μ S`, and
`MeasureTheory.IsFrostmanMeasure μ γ C ⊤`. -/
theorem exists_frostmanMeasure_unitAddCircle_of_measurableSet {γ : ℝ} (hγ : 0 ≤ γ)
    {S : Set UnitAddCircle} (hS : MeasurableSet S) (hpos : 0 < μH[γ] S) :
    ∃ (μ : Measure UnitAddCircle) (C : ℝ≥0∞),
      IsFiniteMeasure μ ∧ μ Sᶜ = 0 ∧ 0 < μ S ∧ MeasureTheory.IsFrostmanMeasure μ γ C ⊤ := by
  let S₀ : Set ℝ := ((↑) : ℝ → UnitAddCircle) ⁻¹' S ∩ Set.Ico 0 1
  have hS₀_meas : MeasurableSet S₀ := (measurable_coe_unitAddCircle hS).inter measurableSet_Ico
  have hcoe_lip : LipschitzWith 1 ((↑) : ℝ → UnitAddCircle) :=
    LipschitzWith.of_dist_le_mul fun x y ↦ by
      rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, ← AddCircle.coe_sub]
      exact QuotientAddGroup.norm_mk_le_norm
  have hS₀_pos : 0 < μH[γ] S₀ := by
    have hle := hcoe_lip.hausdorffMeasure_image_le hγ S₀
    rw [preimage_unitAddCircle_inter_Ico S, ENNReal.coe_one, ENNReal.one_rpow, one_mul] at hle
    exact hpos.trans_le hle
  obtain ⟨ν, C, _, hν_compl, hν_pos, hν_frost⟩ :=
    exists_frostmanMeasure_real_of_measurableSet hγ hS₀_meas hS₀_pos
  let μ : Measure UnitAddCircle := ν.map ((↑) : ℝ → UnitAddCircle)
  refine ⟨μ, 3 * C, Measure.isFiniteMeasure_map ν _, ?_, ?_, ENNReal.zero_lt_top,
    ENNReal.mul_ne_top ENNReal.ofNat_ne_top hν_frost.const_ne_top, fun z r _ ↦ ?_⟩
  · rw [Measure.map_apply measurable_coe_unitAddCircle hS.compl, preimage_compl]
    exact measure_mono_null (compl_subset_compl.mpr inter_subset_left) hν_compl
  · rw [Measure.map_apply measurable_coe_unitAddCircle hS]
    exact hν_pos.trans_le (measure_mono inter_subset_left)
  · rcases eq_or_ne r ⊤ with rfl | hr_top
    · have hS₀_le : ν S₀ ≤ C := by
        have hsub : S₀ ⊆ Metric.closedEBall (0 : ℝ) 1 := fun x hx ↦ by
          rw [Metric.mem_closedEBall, edist_dist, Real.dist_eq, sub_zero, abs_of_nonneg hx.2.1]
          exact ENNReal.ofReal_le_one.mpr hx.2.2.le
        simpa using (measure_mono hsub).trans (hν_frost.measure_closedEBall_le 0 le_top)
      rcases eq_or_lt_of_le hγ with rfl | hγ_pos
      · have hball_le : μ (Metric.closedEBall z ⊤) ≤ ν S₀ := by
          rw [Measure.map_apply measurable_coe_unitAddCircle
            Metric.isClosed_closedEBall.measurableSet]
          calc ν (((↑) : ℝ → UnitAddCircle) ⁻¹' Metric.closedEBall z ⊤)
              ≤ ν (S₀ ∪ S₀ᶜ) := measure_mono fun x _ ↦ em (x ∈ S₀)
            _ ≤ ν S₀ + ν S₀ᶜ := measure_union_le _ _
            _ = ν S₀ := by rw [hν_compl, add_zero]
        simp only [ENNReal.rpow_zero, mul_one]
        exact hball_le.trans (hS₀_le.trans (le_mul_of_one_le_left (by simp) (by norm_num)))
      · by_cases hC0 : C = 0
        · subst hC0; exfalso; have h0 : ν S₀ = 0 := le_bot_iff.mp hS₀_le
          rw [h0] at hν_pos; exact lt_irrefl 0 hν_pos
        · rw [ENNReal.top_rpow_of_pos hγ_pos, ENNReal.mul_top (mul_ne_zero (by norm_num) hC0)]
          exact le_top
    · have hcb : Metric.closedEBall z r = Metric.closedBall z r.toReal := by
        ext y; simp only [Metric.mem_closedEBall, Metric.mem_closedBall, edist_dist]
        rw [← ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hr_top]
      rw [hcb, Measure.map_apply measurable_coe_unitAddCircle
        Metric.isClosed_closedBall.measurableSet]
      have h1 : ν (((↑) : ℝ → UnitAddCircle) ⁻¹' Metric.closedBall z r.toReal) ≤
          ν (((↑) : ℝ → UnitAddCircle) ⁻¹' Metric.closedBall z r.toReal ∩ Set.Ico 0 1) := by
        have hsub : ((↑) : ℝ → UnitAddCircle) ⁻¹' Metric.closedBall z r.toReal ⊆
            (((↑) : ℝ → UnitAddCircle) ⁻¹' Metric.closedBall z r.toReal ∩ Set.Ico 0 1) ∪ S₀ᶜ :=
          fun x hx ↦ by
            by_cases hxI : x ∈ Set.Ico 0 1
            · exact Or.inl ⟨hx, hxI⟩
            · exact Or.inr fun h ↦ hxI h.2
        calc ν (((↑) : ℝ → UnitAddCircle) ⁻¹' Metric.closedBall z r.toReal)
            ≤ ν ((((↑) : ℝ → UnitAddCircle) ⁻¹' Metric.closedBall z r.toReal ∩
                Set.Ico 0 1) ∪ S₀ᶜ) := measure_mono hsub
          _ ≤ ν (((↑) : ℝ → UnitAddCircle) ⁻¹' Metric.closedBall z r.toReal ∩
                Set.Ico 0 1) + ν S₀ᶜ := measure_union_le _ _
          _ = ν (((↑) : ℝ → UnitAddCircle) ⁻¹' Metric.closedBall z r.toReal ∩
                Set.Ico 0 1) := by rw [hν_compl, add_zero]
      obtain ⟨x₁, x₂, x₃, hcov⟩ := unitAddCircle_preimage_closedBall_inter_Ico_subset z r.toReal
      have hball_le (x : ℝ) : ν (Metric.closedBall x r.toReal) ≤ C * r ^ γ := by
        have hb := hν_frost.measure_closedBall_le_of_top x (r := r.toReal) ENNReal.toReal_nonneg
        rwa [ENNReal.ofReal_toReal hr_top] at hb
      calc ν (((↑) : ℝ → UnitAddCircle) ⁻¹' Metric.closedBall z r.toReal)
          ≤ ν (((↑) : ℝ → UnitAddCircle) ⁻¹' Metric.closedBall z r.toReal ∩ Set.Ico 0 1) := h1
        _ ≤ ν (Metric.closedBall x₁ r.toReal ∪ Metric.closedBall x₂ r.toReal ∪
              Metric.closedBall x₃ r.toReal) := measure_mono hcov
        _ ≤ ν (Metric.closedBall x₁ r.toReal ∪ Metric.closedBall x₂ r.toReal) +
              ν (Metric.closedBall x₃ r.toReal) := measure_union_le _ _
        _ ≤ (ν (Metric.closedBall x₁ r.toReal) + ν (Metric.closedBall x₂ r.toReal)) +
              ν (Metric.closedBall x₃ r.toReal) := add_le_add (measure_union_le _ _) le_rfl
        _ ≤ (C * r ^ γ + C * r ^ γ) + C * r ^ γ :=
            add_le_add (add_le_add (hball_le x₁) (hball_le x₂)) (hball_le x₃)
        _ = (3 * C) * r ^ γ := by ring

/-- Translation invariance of Frostman measures on `UnitAddCircle` under `x ↦ x + h`. -/
theorem isFrostmanMeasure_map_add_left {μ : Measure UnitAddCircle} {γ : ℝ} {C : ℝ≥0∞}
    (hμ : MeasureTheory.IsFrostmanMeasure μ γ C ⊤) (h : UnitAddCircle) :
    MeasureTheory.IsFrostmanMeasure (μ.map (fun x : UnitAddCircle ↦ x + h)) γ C ⊤ := by
  refine ⟨ENNReal.zero_lt_top, hμ.const_ne_top, fun z r _ ↦ ?_⟩
  have hmeas : Measurable (fun x : UnitAddCircle ↦ x + h) :=
    (continuous_id.add continuous_const).measurable
  rw [Measure.map_apply hmeas Metric.isClosed_closedEBall.measurableSet]
  have hpre : (fun x : UnitAddCircle ↦ x + h) ⁻¹' Metric.closedEBall z r =
      Metric.closedEBall (z - h) r := by
    ext x; simp only [mem_preimage, Metric.mem_closedEBall, edist_dist, dist_eq_norm]
    rw [show x + h - z = x - (z - h) by abel]
  rw [hpre]; exact hμ.measure_closedEBall_le (z - h) le_top

/-- Translation invariance of Frostman measures on `UnitAddCircle` under `x ↦ x - h`. -/
theorem isFrostmanMeasure_map_sub_left {μ : Measure UnitAddCircle} {γ : ℝ} {C : ℝ≥0∞}
    (hμ : MeasureTheory.IsFrostmanMeasure μ γ C ⊤) (h : UnitAddCircle) :
    MeasureTheory.IsFrostmanMeasure (μ.map (fun x : UnitAddCircle ↦ x - h)) γ C ⊤ := by
  simpa [sub_eq_add_neg] using isFrostmanMeasure_map_add_left hμ (-h)

/-- Change of variables for Bochner integration along a translation `x ↦ x + h` on
`UnitAddCircle`. -/
theorem integral_map_add_left {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Measure UnitAddCircle) (f : UnitAddCircle → E) (h : UnitAddCircle) :
    ∫ x : UnitAddCircle, f (x + h) ∂μ =
      ∫ x : UnitAddCircle, f x ∂(μ.map (fun x : UnitAddCircle ↦ x + h)) := by
  let e : UnitAddCircle ≃ᵐ UnitAddCircle := (Homeomorph.addRight h).toMeasurableEquiv
  exact (integral_map_equiv e f).symm

/-! ### Part 2: De la Vallée Poussin Kernel Decay & Dyadic-Shell Frostman Bound -/

private lemma sin_pi_mul_ge_two_mul {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2) :
    2 * u ≤ Real.sin (Real.pi * u) := by
  have h := Real.mul_le_sin (x := Real.pi * u) (by positivity) (by nlinarith [Real.pi_pos])
  rwa [show 2 / Real.pi * (Real.pi * u) = 2 * u by field_simp [Real.pi_ne_zero]] at h

private lemma norm_circleFejerKernel_le_inv_mul_dist_sq {N : ℕ} (hN : 0 < N)
    {x : UnitAddCircle} (hx : x ≠ 0) :
    ‖circleFejerKernel (T := 1) N x‖ ≤ 1 / (4 * (N : ℝ) * (dist x 0) ^ 2) := by
  obtain ⟨u, rfl⟩ := QuotientAddGroup.mk'_surjective _ x
  change (u : UnitAddCircle) ≠ 0 at hx
  change ‖circleFejerKernel (T := 1) N (u : UnitAddCircle)‖ ≤
    1 / (4 * (N : ℝ) * (dist (u : UnitAddCircle) 0) ^ 2)
  have hdist_pos : 0 < dist (u : UnitAddCircle) 0 := dist_pos.mpr hx
  have hdist_le : dist (u : UnitAddCircle) 0 ≤ 1 / 2 := by
    rw [dist_zero_right]
    simpa using AddCircle.norm_le_half_period (1 : ℝ) (x := (u : UnitAddCircle)) one_ne_zero
  set r : ℝ := u - round u
  have hr_coe : (r : UnitAddCircle) = (u : UnitAddCircle) := by
    dsimp [r]
    have hk : ((round u : ℝ) : UnitAddCircle) = 0 :=
      (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr ⟨round u, by simp⟩
    change (u : UnitAddCircle) - ((round u : ℝ) : UnitAddCircle) = _
    rw [hk, sub_zero]
  have hr_abs : |r| = dist (u : UnitAddCircle) 0 := by rw [dist_zero_right, UnitAddCircle.norm_eq]
  have hr_ne0 : r ≠ 0 := fun h0 ↦ by rw [h0, abs_zero] at hr_abs; linarith
  have hsin_ge : 2 * |r| ≤ |Real.sin (Real.pi * r)| := by
    have h1 := sin_pi_mul_ge_two_mul (abs_nonneg r) (hr_abs ▸ hdist_le)
    have hsin_nn : 0 ≤ Real.sin (Real.pi * |r|) := Real.sin_nonneg_of_nonneg_of_le_pi
      (by positivity) (by nlinarith [Real.pi_pos, hr_abs ▸ hdist_le])
    have habs_sin : |Real.sin (Real.pi * r)| = Real.sin (Real.pi * |r|) := by
      rcases le_total 0 r with hrp | hrn
      · rw [abs_of_nonneg hrp] at hsin_nn ⊢; exact abs_of_nonneg hsin_nn
      · rw [abs_of_nonpos hrn] at hsin_nn ⊢
        rw [mul_neg, Real.sin_neg] at hsin_nn ⊢
        exact abs_of_nonpos (by linarith)
    rwa [habs_sin]
  have hsin_ne : Real.sin (Real.pi * r / 1) ≠ 0 := by
    rw [div_one]; intro h0; rw [h0, abs_zero] at hsin_ge
    exact hr_ne0 (abs_nonpos_iff.mp (by linarith))
  have hker := circleFejerKernel_coe_of_sin_ne_zero (T := (1 : ℝ)) hN hsin_ne
  rw [hr_coe] at hker
  rw [hker, Complex.norm_real, Real.norm_of_nonneg (by positivity), div_one, div_one]
  have hsin_sq_ge : 4 * (dist (u : UnitAddCircle) 0) ^ 2 ≤ Real.sin (Real.pi * r) ^ 2 := by
    rw [← hr_abs, show 4 * |r| ^ 2 = (2 * |r|) ^ 2 by ring, ← sq_abs (Real.sin (Real.pi * r))]
    exact pow_le_pow_left₀ (by positivity) hsin_ge 2
  have hsin_sq_pos : 0 < Real.sin (Real.pi * r) ^ 2 := by
    rw [div_one] at hsin_ne; exact sq_pos_of_ne_zero hsin_ne
  calc (N : ℝ)⁻¹ * (Real.sin ((N : ℝ) * Real.pi * r) / Real.sin (Real.pi * r)) ^ 2
      = Real.sin ((N : ℝ) * Real.pi * r) ^ 2 / ((N : ℝ) * Real.sin (Real.pi * r) ^ 2) := by
        rw [div_pow]; ring
    _ ≤ 1 / ((N : ℝ) * Real.sin (Real.pi * r) ^ 2) :=
        div_le_div_of_nonneg_right (Real.sin_sq_le_one _) (by positivity)
    _ ≤ 1 / ((N : ℝ) * (4 * (dist (u : UnitAddCircle) 0) ^ 2)) :=
        one_div_le_one_div_of_le (by positivity)
          (mul_le_mul_of_nonneg_left hsin_sq_ge (Nat.cast_nonneg N))
    _ = 1 / (4 * (N : ℝ) * (dist (u : UnitAddCircle) 0) ^ 2) := by ring

private lemma norm_circleFejerKernel_le (N : ℕ) (x : UnitAddCircle) :
    ‖circleFejerKernel (T := 1) N x‖ ≤ N := by
  rw [circleFejerKernel_def]
  calc ‖∑ k ∈ Finset.Ioo (-(N : ℤ)) N, ((1 - |(k : ℝ)| / N : ℝ) : ℂ) * fourier k x‖
      ≤ ∑ k ∈ Finset.Ioo (-(N : ℤ)) N, ‖((1 - |(k : ℝ)| / N : ℝ) : ℂ) * fourier k x‖ :=
        norm_sum_le _ _
    _ = ∑ k ∈ Finset.Ioo (-(N : ℤ)) N, (1 - |(k : ℝ)| / N) := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [norm_mul, fourier_apply, Circle.norm_coe, mul_one, Complex.norm_real,
          Real.norm_of_nonneg]
        rcases eq_or_ne N 0 with rfl | hN
        · simp at hk
        · have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
          rw [Finset.mem_Ioo] at hk
          exact sub_nonneg.mpr ((div_le_one hN_pos).mpr
            (abs_le.mpr ⟨by exact_mod_cast hk.1.le, by exact_mod_cast hk.2.le⟩))
    _ = (circleFejerKernel (T := 1) N (0 : UnitAddCircle)).re := by
        rw [circleFejerKernel_def]; simp only [Complex.re_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_; simp
    _ = N := by rw [circleFejerKernel_zero_right, Complex.natCast_re]

/-- Pointwise upper bounds for the de la Vallée Poussin kernel on `UnitAddCircle`:
`‖valleePoussinKernel (T := 1) N x‖ ≤ 5 * N`, and for `x ≠ 0`,
`‖valleePoussinKernel (T := 1) N x‖ ≤ 5 / (N * (dist x 0) ^ 2)`. -/
theorem norm_valleePoussinKernel_le {N : ℕ} (hN : 0 < N) (x : UnitAddCircle) :
    ‖valleePoussinKernel (T := 1) N x‖ ≤ 5 * (N : ℝ) ∧
      (x ≠ 0 → ‖valleePoussinKernel (T := 1) N x‖ ≤ 5 / ((N : ℝ) * (dist x 0) ^ 2)) := by
  constructor
  · rw [valleePoussinKernel_apply]; refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num]
    have h1 := norm_circleFejerKernel_le (2 * N) x
    have h2 := norm_circleFejerKernel_le N x
    push_cast at h1; linarith
  · intro hx; rw [valleePoussinKernel_apply]; refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num]
    have h1 := norm_circleFejerKernel_le_inv_mul_dist_sq (by omega : 0 < 2 * N) hx
    have h2 := norm_circleFejerKernel_le_inv_mul_dist_sq hN hx
    have hdist_pos : 0 < dist x 0 := dist_pos.mpr hx
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    push_cast at h1
    calc 2 * ‖circleFejerKernel (T := 1) (2 * N) x‖ + ‖circleFejerKernel (T := 1) N x‖
        ≤ 2 * (1 / (4 * (2 * (N : ℝ)) * (dist x 0) ^ 2)) + 1 / (4 * (N : ℝ) * (dist x 0) ^ 2) :=
          add_le_add (by gcongr) h2
      _ = (1 / 2) / ((N : ℝ) * (dist x 0) ^ 2) := by field_simp [hN_pos.ne', hdist_pos.ne']; ring
      _ ≤ 5 / ((N : ℝ) * (dist x 0) ^ 2) := div_le_div_of_nonneg_right (by norm_num) (by positivity)

private lemma rpow_neg_two_sub_gamma_tsum {γ : ℝ} (hγ1 : γ ≤ 1) :
    ∑' k : ℕ, (2 : ℝ≥0∞) ^ (-((k + 1 : ℕ) : ℝ) * (2 - γ)) ≤ 1 := by
  set r : ℝ≥0∞ := (2 : ℝ≥0∞) ^ (-(2 - γ))
  have hr_le_half : r ≤ 2⁻¹ := by
    dsimp [r]; rw [ENNReal.rpow_neg, show (2⁻¹ : ℝ≥0∞) = ((2 : ℝ≥0∞) ^ (1 : ℝ))⁻¹ by simp]
    refine ENNReal.inv_le_inv.mpr ?_
    have hle := ENNReal.rpow_le_rpow_of_exponent_le
      (by norm_num : (1 : ℝ≥0∞) ≤ 2) (by linarith : 1 ≤ 2 - γ)
    simpa using hle
  have hterm (k : ℕ) : (2 : ℝ≥0∞) ^ (-((k + 1 : ℕ) : ℝ) * (2 - γ)) = r ^ (k + 1) := by
    dsimp [r]; rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; congr 1; push_cast; ring
  simp_rw [hterm, ENNReal.tsum_geometric_add_one]
  calc r * (1 - r)⁻¹
      ≤ 2⁻¹ * (1 - (2⁻¹ : ℝ≥0∞))⁻¹ :=
        mul_le_mul' hr_le_half (ENNReal.inv_le_inv.mpr (tsub_le_tsub_left hr_le_half 1))
    _ = 1 := by rw [ENNReal.one_sub_inv_two, inv_inv, ENNReal.inv_mul_cancel (by simp) (by simp)]

/-- **De la Vallée Poussin dyadic-shell integral bound against a `γ`-Frostman measure**:
for `1 ≤ N`, `0 < γ ≤ 1`, any global `(γ, C, ⊤)`-Frostman measure `μ` on `UnitAddCircle`, and
any `y : UnitAddCircle`, `∫⁻ x, ‖valleePoussinKernel (T := 1) N (x - y)‖ₑ ∂μ` is bounded by
`ENNReal.ofReal 25 * C * ENNReal.ofReal ((N : ℝ) ^ (1 - γ))`. -/
theorem lintegral_enorm_valleePoussinKernel_le {N : ℕ} (hN : 1 ≤ N) {γ : ℝ} (hγ0 : 0 < γ)
    (hγ1 : γ ≤ 1) {μ : Measure UnitAddCircle} {C : ℝ≥0∞}
    (hμ : MeasureTheory.IsFrostmanMeasure μ γ C ⊤) (y : UnitAddCircle) :
    ∫⁻ x : UnitAddCircle, ‖valleePoussinKernel (T := 1) N (x - y)‖ₑ ∂μ ≤
      ENNReal.ofReal 25 * C * ENNReal.ofReal ((N : ℝ) ^ (1 - γ)) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  let B0 : Set UnitAddCircle := Metric.closedBall y (N : ℝ)⁻¹
  let Bk : ℕ → Set UnitAddCircle := fun k ↦
    Metric.closedBall y ((2 : ℝ) ^ (k + 1) / (N : ℝ)) \ Metric.closedBall y ((2 : ℝ) ^ k / (N : ℝ))
  have hcov : (Set.univ : Set UnitAddCircle) ⊆ B0 ∪ ⋃ k : ℕ, Bk k := by
    intro x _
    by_cases hx0 : x ∈ B0
    · exact Or.inl hx0
    · right; rw [Metric.mem_closedBall, not_le] at hx0
      have hpos_prod : 1 < (N : ℝ) * dist x y := by
        rwa [← div_lt_iff₀' hN_pos, div_eq_mul_inv, one_mul]
      have hex : ∃ k : ℕ, (N : ℝ) * dist x y ≤ (2 : ℝ) ^ (k + 1) := by
        obtain ⟨k, hk⟩ := exists_nat_gt ((N : ℝ) * dist x y)
        exact ⟨k, hk.le.trans (by exact_mod_cast (by
          have : k < 2 ^ (k + 1) := lt_trans (Nat.lt_succ_self k) Nat.lt_two_pow_self; omega :
            k ≤ 2 ^ (k + 1)))⟩
      let k₀ := Nat.find hex
      have hk₀_le : (N : ℝ) * dist x y ≤ (2 : ℝ) ^ (k₀ + 1) := Nat.find_spec hex
      have hk₀_gt : (2 : ℝ) ^ k₀ < (N : ℝ) * dist x y := by
        rcases Nat.eq_zero_or_pos k₀ with hk0 | hkpos
        · simpa [hk0] using hpos_prod
        · have hmin := Nat.find_min hex (Nat.sub_lt hkpos zero_lt_one)
          push Not at hmin
          rwa [show Nat.find hex - 1 + 1 = k₀ by dsimp [k₀]; omega] at hmin
      refine mem_iUnion.mpr ⟨k₀, ?_, ?_⟩
      · rw [Metric.mem_closedBall, le_div_iff₀ hN_pos]; linarith
      · rw [Metric.mem_closedBall, not_le, div_lt_iff₀ hN_pos]; linarith
  let f : UnitAddCircle → ℝ≥0∞ := fun x ↦ ‖valleePoussinKernel (T := 1) N (x - y)‖ₑ
  have hsplit : ∫⁻ x, f x ∂μ ≤ (∫⁻ x in B0, f x ∂μ) + ∑' k : ℕ, ∫⁻ x in Bk k, f x ∂μ := by
    calc ∫⁻ x, f x ∂μ = ∫⁻ x in (Set.univ : Set UnitAddCircle), f x ∂μ := (setLIntegral_univ f).symm
      _ ≤ ∫⁻ x in (B0 ∪ ⋃ k : ℕ, Bk k), f x ∂μ := lintegral_mono_set hcov
      _ ≤ (∫⁻ x in B0, f x ∂μ) + ∫⁻ x in (⋃ k : ℕ, Bk k), f x ∂μ := lintegral_union_le _ _ _
      _ ≤ (∫⁻ x in B0, f x ∂μ) + ∑' k : ℕ, ∫⁻ x in Bk k, f x ∂μ :=
          add_le_add le_rfl (lintegral_iUnion_le _ _)
  have hB0_bound :
      ∫⁻ x in B0, f x ∂μ ≤ ENNReal.ofReal 5 * C * ENNReal.ofReal ((N : ℝ) ^ (1 - γ)) := by
    have hpt : ∀ x ∈ B0, f x ≤ ENNReal.ofReal (5 * (N : ℝ)) := fun x _ ↦ by
      dsimp [f]; rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (norm_valleePoussinKernel_le hN (x - y)).1
    have hball : μ B0 ≤ C * ENNReal.ofReal ((N : ℝ)⁻¹ ^ γ) := by
      have hb := hμ.measure_closedBall_le_of_top y (inv_nonneg.mpr hN_pos.le)
      rwa [ENNReal.ofReal_rpow_of_nonneg (inv_nonneg.mpr hN_pos.le) hγ0.le] at hb
    calc ∫⁻ x in B0, f x ∂μ
        ≤ ∫⁻ _ in B0, ENNReal.ofReal (5 * (N : ℝ)) ∂μ :=
          setLIntegral_mono' Metric.isClosed_closedBall.measurableSet hpt
      _ = ENNReal.ofReal (5 * (N : ℝ)) * μ B0 := setLIntegral_const B0 _
      _ ≤ ENNReal.ofReal (5 * (N : ℝ)) * (C * ENNReal.ofReal ((N : ℝ)⁻¹ ^ γ)) :=
          mul_le_mul_right hball _
      _ = ENNReal.ofReal 5 * C * ENNReal.ofReal ((N : ℝ) ^ (1 - γ)) := by
          rw [ENNReal.ofReal_mul (by norm_num), mul_assoc, mul_left_comm (ENNReal.ofReal (N : ℝ)) C,
            ← mul_assoc (ENNReal.ofReal 5) C, ← ENNReal.ofReal_mul hN_pos.le]
          congr 2; rw [Real.inv_rpow hN_pos.le, Real.rpow_sub hN_pos, Real.rpow_one, div_eq_mul_inv]
  have hBk_bound (k : ℕ) : ∫⁻ x in Bk k, f x ∂μ ≤
      ENNReal.ofReal 20 * C * ENNReal.ofReal ((N : ℝ) ^ (1 - γ)) *
        (2 : ℝ≥0∞) ^ (-((k + 1 : ℕ) : ℝ) * (2 - γ)) := by
    have hpt : ∀ x ∈ Bk k, f x ≤ ENNReal.ofReal (5 * (N : ℝ) / (2 : ℝ) ^ (2 * k)) := fun x hx ↦ by
      have hnot : (2 : ℝ) ^ k / (N : ℝ) < dist x y := by
        have := hx.2; rwa [Metric.mem_closedBall, not_le] at this
      have hker := (norm_valleePoussinKernel_le hN (x - y)).2
        (sub_ne_zero.mpr (dist_pos.mp (lt_trans (by positivity) hnot)))
      rw [show dist (x - y) 0 = dist x y by rw [dist_zero_right, dist_eq_norm]] at hker
      have hsq : (2 : ℝ) ^ (2 * k) / (N : ℝ) ≤ (N : ℝ) * (dist x y) ^ 2 := by
        have hpow_sq : ((2 : ℝ) ^ k) ^ 2 = (2 : ℝ) ^ (2 * k) := by rw [← pow_mul]; ring_nf
        have h2 := pow_le_pow_left₀ (by positivity : 0 ≤ (2 : ℝ) ^ k / N) hnot.le 2
        calc (2 : ℝ) ^ (2 * k) / (N : ℝ) = (N : ℝ) * ((2 : ℝ) ^ k / (N : ℝ)) ^ 2 := by
              rw [div_pow, hpow_sq]; field_simp [hN_pos.ne']
          _ ≤ (N : ℝ) * (dist x y) ^ 2 := mul_le_mul_of_nonneg_left h2 hN_pos.le
      have hdiv : 5 / ((N : ℝ) * (dist x y) ^ 2) ≤ 5 * (N : ℝ) / (2 : ℝ) ^ (2 * k) := by
        rw [le_div_iff₀ (by positivity)]
        calc 5 / ((N : ℝ) * (dist x y) ^ 2) * (2 : ℝ) ^ (2 * k)
            ≤ 5 / ((2 : ℝ) ^ (2 * k) / (N : ℝ)) * (2 : ℝ) ^ (2 * k) := by gcongr
          _ = 5 * (N : ℝ) := by field_simp
      dsimp [f]; rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hker.trans hdiv)
    have hball : μ (Bk k) ≤ C * ENNReal.ofReal (((2 : ℝ) ^ (k + 1) / (N : ℝ)) ^ γ) := by
      have hb := hμ.measure_closedBall_le_of_top y (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (k + 1) / N)
      rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hγ0.le] at hb
      exact (measure_mono Set.sdiff_subset).trans hb
    have hpow_eq : ENNReal.ofReal (5 * (N : ℝ) / (2 : ℝ) ^ (2 * k)) *
        (C * ENNReal.ofReal (((2 : ℝ) ^ (k + 1) / (N : ℝ)) ^ γ)) =
        ENNReal.ofReal 20 * C * ENNReal.ofReal ((N : ℝ) ^ (1 - γ)) *
          (2 : ℝ≥0∞) ^ (-((k + 1 : ℕ) : ℝ) * (2 - γ)) := by
      have hpow2 : (2 : ℝ≥0∞) ^ (-((k + 1 : ℕ) : ℝ) * (2 - γ)) =
          ENNReal.ofReal ((2 : ℝ) ^ (-((k + 1 : ℕ) : ℝ) * (2 - γ))) := by
        rw [← ENNReal.ofReal_rpow_of_pos (by norm_num : (0 : ℝ) < 2), ENNReal.ofReal_ofNat]
      have hR_eq : ENNReal.ofReal 20 * C * ENNReal.ofReal ((N : ℝ) ^ (1 - γ)) *
          ENNReal.ofReal ((2 : ℝ) ^ (-((k + 1 : ℕ) : ℝ) * (2 - γ))) =
          C * ENNReal.ofReal
            (20 * ((N : ℝ) ^ (1 - γ) * (2 : ℝ) ^ (-((k + 1 : ℕ) : ℝ) * (2 - γ)))) := by
        rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul (by positivity)]
        ring
      rw [hpow2, mul_left_comm (ENNReal.ofReal _) C, ← ENNReal.ofReal_mul (by positivity), hR_eq]
      congr 2
      have h2k : (2 : ℝ) ^ (2 * k) = (2 : ℝ) ^ ((2 * k : ℕ) : ℝ) := (Real.rpow_natCast 2 _).symm
      have h2k1 : (2 : ℝ) ^ (k + 1) = (2 : ℝ) ^ ((k + 1 : ℕ) : ℝ) := (Real.rpow_natCast 2 _).symm
      rw [Real.div_rpow (by positivity) hN_pos.le, h2k1, ← Real.rpow_mul (by positivity), h2k]
      have hNpow : (N : ℝ) * ((N : ℝ) ^ γ)⁻¹ = (N : ℝ) ^ (1 - γ) := by
        rw [Real.rpow_sub hN_pos, Real.rpow_one, div_eq_mul_inv]
      have h2pow : (2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) * γ) * ((2 : ℝ) ^ ((2 * k : ℕ) : ℝ))⁻¹ =
          4 * (2 : ℝ) ^ (-((k + 1 : ℕ) : ℝ) * (2 - γ)) := by
        rw [← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
          ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
          show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num,
          ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        congr 1; push_cast; ring
      calc 5 * (N : ℝ) / (2 : ℝ) ^ ((2 * k : ℕ) : ℝ) *
            ((2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) * γ) / (N : ℝ) ^ γ)
          = 5 * ((N : ℝ) * ((N : ℝ) ^ γ)⁻¹) *
              ((2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) * γ) * ((2 : ℝ) ^ ((2 * k : ℕ) : ℝ))⁻¹) := by ring
        _ = 5 * (N : ℝ) ^ (1 - γ) * (4 * (2 : ℝ) ^ (-((k + 1 : ℕ) : ℝ) * (2 - γ))) := by
            rw [hNpow, h2pow]
        _ = 20 * ((N : ℝ) ^ (1 - γ) * (2 : ℝ) ^ (-((k + 1 : ℕ) : ℝ) * (2 - γ))) := by ring
    calc ∫⁻ x in Bk k, f x ∂μ
        ≤ ∫⁻ _ in Bk k, ENNReal.ofReal (5 * (N : ℝ) / (2 : ℝ) ^ (2 * k)) ∂μ :=
          setLIntegral_mono' (Metric.isClosed_closedBall.measurableSet.diff
            Metric.isClosed_closedBall.measurableSet) hpt
      _ = ENNReal.ofReal (5 * (N : ℝ) / (2 : ℝ) ^ (2 * k)) * μ (Bk k) := setLIntegral_const (Bk k) _
      _ ≤ ENNReal.ofReal (5 * (N : ℝ) / (2 : ℝ) ^ (2 * k)) *
            (C * ENNReal.ofReal (((2 : ℝ) ^ (k + 1) / (N : ℝ)) ^ γ)) := mul_le_mul_right hball _
      _ = ENNReal.ofReal 20 * C * ENNReal.ofReal ((N : ℝ) ^ (1 - γ)) *
            (2 : ℝ≥0∞) ^ (-((k + 1 : ℕ) : ℝ) * (2 - γ)) := hpow_eq
  have htail : ∑' k : ℕ, ∫⁻ x in Bk k, f x ∂μ ≤
      ENNReal.ofReal 20 * C * ENNReal.ofReal ((N : ℝ) ^ (1 - γ)) := by
    calc ∑' k : ℕ, ∫⁻ x in Bk k, f x ∂μ
        ≤ ∑' k : ℕ, ENNReal.ofReal 20 * C * ENNReal.ofReal ((N : ℝ) ^ (1 - γ)) *
            (2 : ℝ≥0∞) ^ (-((k + 1 : ℕ) : ℝ) * (2 - γ)) := _root_.tsum_le_tsum hBk_bound
      _ = ENNReal.ofReal 20 * C * ENNReal.ofReal ((N : ℝ) ^ (1 - γ)) *
            ∑' k : ℕ, (2 : ℝ≥0∞) ^ (-((k + 1 : ℕ) : ℝ) * (2 - γ)) := ENNReal.tsum_mul_left
      _ ≤ ENNReal.ofReal 20 * C * ENNReal.ofReal ((N : ℝ) ^ (1 - γ)) * 1 :=
          mul_le_mul_right (rpow_neg_two_sub_gamma_tsum hγ1) _
      _ = ENNReal.ofReal 20 * C * ENNReal.ofReal ((N : ℝ) ^ (1 - γ)) := mul_one _
  calc ∫⁻ x, f x ∂μ ≤ (∫⁻ x in B0, f x ∂μ) + ∑' k : ℕ, ∫⁻ x in Bk k, f x ∂μ := hsplit
    _ ≤ ENNReal.ofReal 5 * C * ENNReal.ofReal ((N : ℝ) ^ (1 - γ)) +
          ENNReal.ofReal 20 * C * ENNReal.ofReal ((N : ℝ) ^ (1 - γ)) := add_le_add hB0_bound htail
    _ = ENNReal.ofReal 25 * C * ENNReal.ofReal ((N : ℝ) ^ (1 - γ)) := by
        rw [← add_mul, ← add_mul, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num

/-! ### Part 3: Unconditional Frequency-Localized Fractal Maximal Transfer -/

private lemma periodicSchrodingerCircle_fourierCoeff (a : ℤ → ℂ) (S : Finset ℤ) (t : ℝ) (k : ℤ) :
    fourierCoeff (fun y : UnitAddCircle ↦ periodicSchrodingerCircle a S y t) k =
      if k ∈ S then a k * Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) ^ 2 * (t : ℂ))
      else 0 := by
  let c : ℤ → ℂ := fun n ↦ a n * Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) ^ 2 * (t : ℂ))
  have hfun : (fun y : UnitAddCircle ↦ periodicSchrodingerCircle a S y t) =
      ∑ n ∈ S, c n • (fourier n : UnitAddCircle → ℂ) := by
    ext y; rw [periodicSchrodingerCircle_def, Finset.sum_apply]
    refine Finset.sum_congr rfl fun n _ ↦ ?_; simp [c, smul_eq_mul, mul_right_comm]
  have hint : ∀ n ∈ S, Integrable (c n • (fourier n : UnitAddCircle → ℂ)) haarAddCircle :=
    fun n _ ↦
      ((fourier n).continuous.integrable_of_hasCompactSupport (.of_compactSpace _)).smul (c n)
  rw [hfun, congr_fun (fourierCoeff_sum S _ hint) k, Finset.sum_apply]
  simp_rw [fourierCoeff_const_smul, fourierCoeff_fourier, Pi.single_apply, smul_eq_mul]
  by_cases hk : k ∈ S
  · rw [ite_eq_left hk, Finset.sum_eq_single k (fun n _ hnk ↦ by simp [hnk.symm])
      (fun h ↦ absurd hk h)]
    simp [c]
  · rw [ite_eq_right hk]
    exact Finset.sum_eq_zero fun n hn ↦ by simp [show k ≠ n from fun h ↦ hk (h ▸ hn)]

/-- Reproducing convolution identity: for `1 ≤ N`, `a : ℤ → ℂ`, `x : UnitAddCircle`, `t : ℝ`,
`periodicSchrodingerCircle a (Finset.Icc (-N) N) x t` equals the Haar integral against
`valleePoussinKernel (T := 1) N (x - y)`. -/
theorem periodicSchrodingerCircle_eq_circleConv_valleePoussin {N : ℕ} (hN : 1 ≤ N) (a : ℤ → ℂ)
    (x : UnitAddCircle) (t : ℝ) :
    periodicSchrodingerCircle a (Finset.Icc (-(N : ℤ)) (N : ℤ)) x t =
      ∫ y : UnitAddCircle,
        periodicSchrodingerCircle a (Finset.Icc (-(N : ℤ)) (N : ℤ)) y t *
          valleePoussinKernel (T := 1) N (x - y) ∂haarAddCircle := by
  let f : UnitAddCircle → ℂ :=
    fun y ↦ periodicSchrodingerCircle a (Finset.Icc (-(N : ℤ)) (N : ℤ)) y t
  have hf_int : Integrable f haarAddCircle :=
    ((continuous_periodicSchrodingerCircle a _).comp
      (continuous_id.prodMk continuous_const)).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hV_int : Integrable (valleePoussinKernel (T := 1) N) haarAddCircle :=
    (continuous_valleePoussinKernel N).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hconv_eq : ∫ y : UnitAddCircle, f y * valleePoussinKernel (T := 1) N (x - y) ∂haarAddCircle =
      circleConv (valleePoussinKernel (T := 1) N) f x := by
    rw [circleConv_eq_swap]
    exact integral_congr_ae (Eventually.of_forall fun y ↦ by dsimp only; rw [smul_eq_mul, mul_comm])
  rw [hconv_eq]
  have hsum : circleConv (valleePoussinKernel (T := 1) N) f x =
      ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), fourierCoeff f k * fourier k x := by
    have hdir : circlePartialSum N f x = circleConv (circleDirichletKernel (T := 1) N) f x :=
      circlePartialSum_eq_circleConv N hf_int x
    have hcoeff (k : ℤ) :
        fourierCoeff (circleConv (valleePoussinKernel (T := 1) N) f) k = fourierCoeff f k := by
      rw [fourierCoeff_circleConv_mul hV_int hf_int k, fourierCoeff_valleePoussinKernel]
      by_cases hk : k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ)
      · rw [Finset.mem_Icc] at hk
        rw [valleePoussinWeight_of_abs_le hN (abs_le.mpr ⟨by exact_mod_cast hk.1,
          by exact_mod_cast hk.2⟩), Complex.ofReal_one, one_mul]
      · simp [f, periodicSchrodingerCircle_fourierCoeff, hk]
    let g₁ : C(UnitAddCircle, ℂ) :=
      ⟨circleConv (valleePoussinKernel (T := 1) N) f,
        continuous_circleConv_left (continuous_valleePoussinKernel N) hf_int⟩
    let g₂ : C(UnitAddCircle, ℂ) :=
      ⟨circleConv (circleDirichletKernel (T := 1) N) f,
        continuous_circleConv_left (continuous_circleDirichletKernel N) hf_int⟩
    have hcg : g₁ = g₂ := sub_eq_zero.mp
      ((ContinuousMap.eq_zero_iff_forall_fourierCoeff_eq_zero (g₁ - g₂)).mpr fun k ↦ by
      have hg₁ : Integrable (⇑g₁) haarAddCircle :=
        g₁.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
      have hg₂ : Integrable (⇑g₂) haarAddCircle :=
        g₂.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
      have hneg_fc : fourierCoeff (-(⇑g₂)) k = -fourierCoeff (⇑g₂) k := by
        simp only [fourierCoeff, Pi.neg_apply, smul_neg, integral_neg]
      have hD_int : Integrable (circleDirichletKernel (T := 1) N) haarAddCircle :=
        (continuous_circleDirichletKernel N).integrable_of_hasCompactSupport (.of_compactSpace _)
      change fourierCoeff (fun y ↦ (g₁ - g₂) y) k = 0
      rw [show (fun y : UnitAddCircle ↦ (g₁ - g₂) y) = (⇑g₁) + (-(⇑g₂)) from rfl,
        fourierCoeff_add hg₁ hg₂.neg, Pi.add_apply, hneg_fc,
        show fourierCoeff (⇑g₁) k = fourierCoeff f k from hcoeff k,
        show fourierCoeff (⇑g₂) k =
          fourierCoeff (circleConv (circleDirichletKernel (T := 1) N) f) k from rfl,
        fourierCoeff_circleConv_mul hD_int hf_int k, fourierCoeff_circleDirichletKernel]
      by_cases hk : k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ)
      · simp [hk]
      · simp [f, periodicSchrodingerCircle_fourierCoeff, hk])
    change g₁ x = _
    rw [hcg]; change circleConv (circleDirichletKernel (T := 1) N) f x = _
    rw [← hdir, circlePartialSum_apply]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [smul_eq_mul, mul_comm]
  rw [hsum]
  change f x = _
  rw [show f x = periodicSchrodingerCircle a (Finset.Icc (-(N : ℤ)) (N : ℤ)) x t from rfl,
    periodicSchrodingerCircle_def]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  dsimp [f]; rw [periodicSchrodingerCircle_fourierCoeff, ite_eq_left hk]; ring

/-- The open-interval and closed-interval unit-time maximal functions on `UnitAddCircle`
coincide. -/
theorem periodicSchrodingerMaxCircle_Ioo_eq_Icc (a : ℤ → ℂ) (S : Finset ℤ)
    (x : UnitAddCircle) :
    periodicSchrodingerMaxCircle a S (Set.Ioo 0 1) x =
      periodicSchrodingerMaxCircle a S (Set.Icc 0 1) x := by
  obtain ⟨u, rfl⟩ := QuotientAddGroup.mk'_surjective _ x
  change periodicSchrodingerMaxCircle a S _ (u : UnitAddCircle) =
    periodicSchrodingerMaxCircle a S _ (u : UnitAddCircle)
  rw [periodicSchrodingerMaxCircle_coe, periodicSchrodingerMaxCircle_coe,
    periodicSchrodingerMaxOn_Ioo_eq_Icc a S zero_lt_one u]

/-- Nonnegativity of `AddCircle.periodicSchrodingerMaxCircle`. -/
theorem periodicSchrodingerMaxCircle_nonneg (a : ℤ → ℂ) (S : Finset ℤ) (I : Set ℝ)
    (x : UnitAddCircle) : 0 ≤ periodicSchrodingerMaxCircle a S I x := by
  obtain ⟨u, rfl⟩ := QuotientAddGroup.mk'_surjective _ x
  change 0 ≤ periodicSchrodingerMaxCircle a S I (u : UnitAddCircle)
  rw [periodicSchrodingerMaxCircle_coe]; exact periodicSchrodingerMaxOn_nonneg a S I u

private lemma periodicSchrodingerMaxCircle_le_integral_mul_valleePoussin {N : ℕ} (hN : 1 ≤ N)
    (a : ℤ → ℂ) (x : UnitAddCircle) :
    periodicSchrodingerMaxCircle a (Finset.Icc (-(N : ℤ)) (N : ℤ)) (Set.Icc 0 1) x ≤
      ∫ y : UnitAddCircle,
        periodicSchrodingerMaxCircle a (Finset.Icc (-(N : ℤ)) (N : ℤ)) (Set.Icc 0 1) y *
          ‖valleePoussinKernel (T := 1) N (x - y)‖ ∂haarAddCircle := by
  let M : UnitAddCircle → ℝ :=
    periodicSchrodingerMaxCircle a (Finset.Icc (-(N : ℤ)) (N : ℤ)) (Set.Icc 0 1)
  have hMV_int : Integrable (fun y : UnitAddCircle ↦
      M y * ‖valleePoussinKernel (T := 1) N (x - y)‖) haarAddCircle :=
    ((continuous_periodicSchrodingerMaxCircle_Icc a _ 0 1).mul
      ((continuous_valleePoussinKernel N).comp
        (continuous_const.sub continuous_id)).norm).integrable_of_hasCompactSupport
          (.of_compactSpace _)
  rw [periodicSchrodingerMaxCircle_def]
  refine csSup_le ((Set.nonempty_Icc.2 zero_le_one).image _) ?_
  rintro _ ⟨t, ht, rfl⟩; dsimp only
  rw [periodicSchrodingerCircle_eq_circleConv_valleePoussin hN a x t]
  have hint_t : Integrable (fun y : UnitAddCircle ↦
      periodicSchrodingerCircle a (Finset.Icc (-(N : ℤ)) (N : ℤ)) y t *
        valleePoussinKernel (T := 1) N (x - y)) haarAddCircle :=
    (((continuous_periodicSchrodingerCircle a _).comp (continuous_id.prodMk continuous_const)).mul
      ((continuous_valleePoussinKernel N).comp
        (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport (.of_compactSpace _)
  refine (norm_integral_le_integral_norm _).trans (integral_mono hint_t.norm hMV_int fun y ↦ ?_)
  rw [norm_mul]; refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  obtain ⟨u, rfl⟩ := QuotientAddGroup.mk'_surjective _ y
  dsimp [M]; change ‖periodicSchrodingerCircle a _ (u : UnitAddCircle) t‖ ≤
    periodicSchrodingerMaxCircle a _ _ (u : UnitAddCircle)
  rw [periodicSchrodingerCircle_coe, periodicSchrodingerMaxCircle_coe]
  exact norm_periodicSchrodingerSum_le_maxOn a _ u ht

private lemma periodicSchrodingerMaxCircle_rpow_le_integral {N : ℕ} (hN : 1 ≤ N) {p : ℝ}
    (hp : 1 ≤ p) (a : ℤ → ℂ) (x : UnitAddCircle) :
    (periodicSchrodingerMaxCircle a (Finset.Icc (-(N : ℤ)) (N : ℤ)) (Set.Ioo 0 1) x) ^ p ≤
      (3 : ℝ) ^ (p - 1) * ∫ y : UnitAddCircle,
        (periodicSchrodingerMaxCircle a (Finset.Icc (-(N : ℤ)) (N : ℤ)) (Set.Ioo 0 1) y) ^ p *
          ‖valleePoussinKernel (T := 1) N (x - y)‖ ∂haarAddCircle := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  simp_rw [periodicSchrodingerMaxCircle_Ioo_eq_Icc]
  let M : UnitAddCircle → ℝ :=
    periodicSchrodingerMaxCircle a (Finset.Icc (-(N : ℤ)) (N : ℤ)) (Set.Icc 0 1)
  have hM_cont : Continuous M := continuous_periodicSchrodingerMaxCircle_Icc a _ 0 1
  have hM_nn (y : UnitAddCircle) : 0 ≤ M y := periodicSchrodingerMaxCircle_nonneg a _ _ y
  let K : UnitAddCircle → ℝ := fun y ↦ ‖valleePoussinKernel (T := 1) N (x - y)‖
  have hK_cont : Continuous K :=
    ((continuous_valleePoussinKernel N).comp (continuous_const.sub continuous_id)).norm
  have hK_nn (y : UnitAddCircle) : 0 ≤ K y := norm_nonneg _
  have hK_int_le : ∫ y : UnitAddCircle, K y ∂haarAddCircle ≤ 3 := by
    have h1 : ∫ y : UnitAddCircle, K y ∂haarAddCircle =
        ∫ y : UnitAddCircle, ‖valleePoussinKernel (T := 1) N (y - x)‖ ∂haarAddCircle :=
      integral_congr_ae (Eventually.of_forall fun y ↦ by
        dsimp [K]; rw [show x - y = -(y - x) by abel, valleePoussinKernel_apply,
          valleePoussinKernel_apply, circleFejerKernel_neg, circleFejerKernel_neg])
    rw [h1, integral_sub_right_eq_self (μ := haarAddCircle)
      (fun z ↦ ‖valleePoussinKernel (T := 1) N z‖) x]
    exact integral_norm_valleePoussinKernel_le N
  have hK_int_nn : 0 ≤ ∫ y : UnitAddCircle, K y ∂haarAddCircle := integral_nonneg hK_nn
  have hpt_pow : (M x) ^ p ≤ (∫ y : UnitAddCircle, M y * K y ∂haarAddCircle) ^ p :=
    Real.rpow_le_rpow (hM_nn x)
      (periodicSchrodingerMaxCircle_le_integral_mul_valleePoussin hN a x) hp_pos.le
  refine hpt_pow.trans ?_
  rcases eq_or_lt_of_le hK_int_nn with hK0 | hK_pos
  · have hK_ae0 : K =ᵐ[haarAddCircle] 0 :=
      (integral_eq_zero_iff_of_nonneg hK_nn
        (hK_cont.integrable_of_hasCompactSupport (.of_compactSpace _))).mp hK0.symm
    have hMK0 : (fun y ↦ M y * K y) =ᵐ[haarAddCircle] (fun _ ↦ (0 : ℝ)) :=
      hK_ae0.mono fun y hy ↦ by change M y * K y = 0; rw [show K y = 0 from hy, mul_zero]
    have hMpK0 : (fun y ↦ (M y) ^ p * K y) =ᵐ[haarAddCircle] (fun _ ↦ (0 : ℝ)) :=
      hK_ae0.mono fun y hy ↦ by change (M y) ^ p * K y = 0; rw [show K y = 0 from hy, mul_zero]
    rw [integral_congr_ae hMK0, integral_congr_ae hMpK0, integral_zero,
      Real.zero_rpow hp_pos.ne', mul_zero]
  · set I_K : ℝ := ∫ y : UnitAddCircle, K y ∂haarAddCircle
    let ν : Measure UnitAddCircle :=
      (ENNReal.ofReal I_K⁻¹) • haarAddCircle.withDensity (fun y ↦ ENNReal.ofReal (K y))
    have hK_ae_int : Integrable K haarAddCircle :=
      hK_cont.integrable_of_hasCompactSupport (.of_compactSpace _)
    have hν_univ : ν univ = 1 := by
      dsimp [ν]; rw [smul_apply, smul_eq_mul, withDensity_apply _ MeasurableSet.univ,
        setLIntegral_univ,
        ← ofReal_integral_eq_lintegral_ofReal hK_ae_int (Eventually.of_forall hK_nn)]
      change ENNReal.ofReal I_K⁻¹ * ENNReal.ofReal I_K = 1
      rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hK_pos.le),
        inv_mul_cancel₀ hK_pos.ne', ENNReal.ofReal_one]
    have _ : IsProbabilityMeasure ν := ⟨hν_univ⟩
    have hν_int {g : UnitAddCircle → ℝ} (hg : Continuous g) :
        Integrable g ν ∧ ∫ y, g y ∂ν = I_K⁻¹ * ∫ y, g y * K y ∂haarAddCircle := by
      have hg_int : Integrable (fun y ↦ K y * g y) haarAddCircle :=
        (hK_cont.mul hg).integrable_of_hasCompactSupport (.of_compactSpace _)
      have hK_nn_meas : AEMeasurable (fun y ↦ Real.toNNReal (K y)) haarAddCircle :=
        hK_cont.measurable.real_toNNReal.aemeasurable
      have hdens_eq' : (fun y ↦ ENNReal.ofReal (K y)) =
          fun y ↦ ((Real.toNNReal (K y) : NNReal) : ℝ≥0∞) :=
        funext fun y ↦ by rw [← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal _ (hK_nn y)]
      have h1 : Integrable g (haarAddCircle.withDensity (fun y ↦ ENNReal.ofReal (K y))) := by
        rw [hdens_eq', integrable_withDensity_iff_integrable_smul₀ hK_nn_meas]
        exact hg_int.congr (Eventually.of_forall fun y ↦ by
          change K y * g y = Real.toNNReal (K y) • g y
          rw [NNReal.smul_def, Real.coe_toNNReal _ (hK_nn y), smul_eq_mul])
      refine ⟨h1.smul_measure ENNReal.ofReal_ne_top, ?_⟩
      dsimp [ν]; rw [integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.mpr hK_pos.le),
        smul_eq_mul, hdens_eq', integral_withDensity_eq_integral_smul₀ hK_nn_meas g]
      congr 1; exact integral_congr_ae (Eventually.of_forall fun y ↦ by
        change Real.toNNReal (K y) • g y = g y * K y
        rw [NNReal.smul_def, Real.coe_toNNReal _ (hK_nn y), smul_eq_mul, mul_comm])
    have hM_ν := hν_int hM_cont
    have hMp_ν := hν_int (hM_cont.rpow_const fun _ ↦ Or.inr hp_pos.le)
    have hjens := (convexOn_rpow hp).map_integral_le
      (continuousOn_id.rpow_const fun _ _ ↦ Or.inr hp_pos.le) isClosed_Ici
      (Eventually.of_forall hM_nn) hM_ν.1 hMp_ν.1
    change (∫ y, M y ∂ν) ^ p ≤ ∫ y, (M y) ^ p ∂ν at hjens
    rw [hM_ν.2, hMp_ν.2, Real.mul_rpow (inv_nonneg.mpr hK_pos.le)
      (integral_nonneg fun y ↦ mul_nonneg (hM_nn y) (hK_nn y))] at hjens
    have hmul := mul_le_mul_of_nonneg_left hjens (Real.rpow_nonneg hK_pos.le p)
    have hL : (I_K ^ p) * ((I_K⁻¹) ^ p * (∫ y, M y * K y ∂haarAddCircle) ^ p) =
        (∫ y, M y * K y ∂haarAddCircle) ^ p := by
      rw [← mul_assoc, ← Real.mul_rpow hK_pos.le (inv_nonneg.mpr hK_pos.le),
        mul_inv_cancel₀ hK_pos.ne', Real.one_rpow, one_mul]
    have hR : (I_K ^ p) * (I_K⁻¹ * ∫ y, (M y) ^ p * K y ∂haarAddCircle) =
        I_K ^ (p - 1) * ∫ y, (M y) ^ p * K y ∂haarAddCircle := by
      rw [← mul_assoc, ← Real.rpow_neg_one, ← Real.rpow_add hK_pos, sub_eq_add_neg]
    rw [hL, hR] at hmul
    exact hmul.trans (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow hK_pos.le hK_int_le (sub_nonneg.mpr hp))
      (integral_nonneg fun y ↦ mul_nonneg (Real.rpow_nonneg (hM_nn y) p) (hK_nn y)))

/-- **Unconditional frequency-localized fractal maximal transfer (`lintegral` form)**:
for `1 ≤ N`, `1 ≤ p`, `0 < γ ≤ 1`, any finite `(γ, C, ⊤)`-Frostman measure `μ` on
`UnitAddCircle`, and any `a : ℤ → ℂ`,
`∫⁻ x, (ENNReal.ofReal (periodicSchrodingerMaxCircle a (Finset.Icc (-N) N) (Set.Ioo 0 1) x)) ^ p ∂μ`
is bounded by `ENNReal.ofReal (3 ^ (p - 1) * 25) * C * ENNReal.ofReal ((N : ℝ) ^ (1 - γ))`
times its `haarAddCircle` integral. -/
theorem lintegral_periodicSchrodingerMaxCircle_rpow_le {N : ℕ} (hN : 1 ≤ N) {p : ℝ} (hp : 1 ≤ p)
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) {μ : Measure UnitAddCircle} {C : ℝ≥0∞}
    [IsFiniteMeasure μ] (hμ : MeasureTheory.IsFrostmanMeasure μ γ C ⊤) (a : ℤ → ℂ) :
    ∫⁻ x : UnitAddCircle,
        (ENNReal.ofReal
          (periodicSchrodingerMaxCircle a (Finset.Icc (-(N : ℤ)) (N : ℤ)) (Set.Ioo 0 1) x)) ^ p ∂μ ≤
      ENNReal.ofReal ((3 : ℝ) ^ (p - 1) * 25) * C * ENNReal.ofReal ((N : ℝ) ^ (1 - γ)) *
        ∫⁻ y : UnitAddCircle,
          (ENNReal.ofReal
            (periodicSchrodingerMaxCircle a (Finset.Icc (-(N : ℤ)) (N : ℤ)) (Set.Ioo 0 1) y)) ^ p
            ∂haarAddCircle := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  let M : UnitAddCircle → ℝ :=
    periodicSchrodingerMaxCircle a (Finset.Icc (-(N : ℤ)) (N : ℤ)) (Set.Ioo 0 1)
  have hM_cont : Continuous M := by
    rw [show M = periodicSchrodingerMaxCircle a _ (Set.Icc 0 1) from
      funext (periodicSchrodingerMaxCircle_Ioo_eq_Icc a _)]
    exact continuous_periodicSchrodingerMaxCircle_Icc a _ 0 1
  have hM_nn (y : UnitAddCircle) : 0 ≤ M y := periodicSchrodingerMaxCircle_nonneg a _ _ y
  have hV_cont : Continuous (fun q : UnitAddCircle × UnitAddCircle ↦
      ‖valleePoussinKernel (T := 1) N (q.1 - q.2)‖ₑ) :=
    ((continuous_valleePoussinKernel N).comp (continuous_fst.sub continuous_snd)).eNorm
  have hpt (x : UnitAddCircle) : (ENNReal.ofReal (M x)) ^ p ≤
      ENNReal.ofReal ((3 : ℝ) ^ (p - 1)) * ∫⁻ y : UnitAddCircle,
        (ENNReal.ofReal (M y)) ^ p * ‖valleePoussinKernel (T := 1) N (x - y)‖ₑ ∂haarAddCircle := by
    have hV_c : Continuous (fun y : UnitAddCircle ↦ ‖valleePoussinKernel (T := 1) N (x - y)‖) :=
      ((continuous_valleePoussinKernel N).comp (continuous_const.sub continuous_id)).norm
    have hint_y : Integrable (fun y : UnitAddCircle ↦
        (M y) ^ p * ‖valleePoussinKernel (T := 1) N (x - y)‖) haarAddCircle :=
      ((hM_cont.rpow_const fun _ ↦ Or.inr hp_pos.le).mul hV_c).integrable_of_hasCompactSupport
        (.of_compactSpace _)
    rw [ENNReal.ofReal_rpow_of_nonneg (hM_nn x) hp_pos.le]
    have hreal := periodicSchrodingerMaxCircle_rpow_le_integral hN hp a x
    refine (ENNReal.ofReal_le_ofReal hreal).trans ?_
    rw [ENNReal.ofReal_mul (by positivity), ofReal_integral_eq_lintegral_ofReal hint_y
      (Eventually.of_forall fun y ↦ mul_nonneg (Real.rpow_nonneg (hM_nn y) p) (norm_nonneg _))]
    refine mul_le_mul_right (lintegral_congr_ae (Eventually.of_forall fun y ↦ ?_)).le _
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg (hM_nn y) p),
      ENNReal.ofReal_rpow_of_nonneg (hM_nn y) hp_pos.le, ofReal_norm]
  have hmeas_prod : Measurable (fun q : UnitAddCircle × UnitAddCircle ↦
      (ENNReal.ofReal (M q.2)) ^ p * ‖valleePoussinKernel (T := 1) N (q.1 - q.2)‖ₑ) :=
    ((ENNReal.continuous_ofReal.comp (hM_cont.comp continuous_snd)).measurable.pow_const p).mul
      hV_cont.measurable
  have hl1 : ∫⁻ x : UnitAddCircle, (ENNReal.ofReal (M x)) ^ p ∂μ ≤
      ENNReal.ofReal ((3 : ℝ) ^ (p - 1)) * ∫⁻ x : UnitAddCircle, ∫⁻ y : UnitAddCircle,
        (ENNReal.ofReal (M y)) ^ p * ‖valleePoussinKernel (T := 1) N (x - y)‖ₑ ∂haarAddCircle ∂μ :=
    (lintegral_mono hpt).trans_eq (lintegral_const_mul _ hmeas_prod.lintegral_prod_right')
  have hswap : ∫⁻ x : UnitAddCircle, ∫⁻ y : UnitAddCircle,
      (ENNReal.ofReal (M y)) ^ p * ‖valleePoussinKernel (T := 1) N (x - y)‖ₑ ∂haarAddCircle ∂μ =
      ∫⁻ y : UnitAddCircle, (ENNReal.ofReal (M y)) ^ p *
        (∫⁻ x : UnitAddCircle, ‖valleePoussinKernel (T := 1) N (x - y)‖ₑ ∂μ) ∂haarAddCircle := by
    rw [lintegral_lintegral_swap hmeas_prod.aemeasurable]
    exact lintegral_congr_ae (Eventually.of_forall fun y ↦ lintegral_const_mul _
      (((continuous_valleePoussinKernel N).comp
        (continuous_id.sub continuous_const)).measurable.eNorm))
  have hinner : ∫⁻ y : UnitAddCircle, (ENNReal.ofReal (M y)) ^ p *
      (∫⁻ x : UnitAddCircle, ‖valleePoussinKernel (T := 1) N (x - y)‖ₑ ∂μ) ∂haarAddCircle ≤
      (ENNReal.ofReal 25 * C * ENNReal.ofReal ((N : ℝ) ^ (1 - γ))) *
        ∫⁻ y : UnitAddCircle, (ENNReal.ofReal (M y)) ^ p ∂haarAddCircle := by
    calc ∫⁻ y, (ENNReal.ofReal (M y)) ^ p * (∫⁻ x, ‖valleePoussinKernel (T := 1) N (x - y)‖ₑ ∂μ)
            ∂haarAddCircle
        ≤ ∫⁻ y, (ENNReal.ofReal (M y)) ^ p *
            (ENNReal.ofReal 25 * C * ENNReal.ofReal ((N : ℝ) ^ (1 - γ))) ∂haarAddCircle :=
          lintegral_mono fun y ↦
            mul_le_mul_right (lintegral_enorm_valleePoussinKernel_le hN hγ0 hγ1 hμ y) _
      _ = (ENNReal.ofReal 25 * C * ENNReal.ofReal ((N : ℝ) ^ (1 - γ))) *
            ∫⁻ y, (ENNReal.ofReal (M y)) ^ p ∂haarAddCircle := by
          simp_rw [mul_comm _ (ENNReal.ofReal 25 * C * ENNReal.ofReal ((N : ℝ) ^ (1 - γ)))]
          exact lintegral_const_mul _
            ((ENNReal.continuous_ofReal.comp hM_cont).measurable.pow_const p)
  calc ∫⁻ x, (ENNReal.ofReal (M x)) ^ p ∂μ
      ≤ ENNReal.ofReal ((3 : ℝ) ^ (p - 1)) *
          ((ENNReal.ofReal 25 * C * ENNReal.ofReal ((N : ℝ) ^ (1 - γ))) *
            ∫⁻ y, (ENNReal.ofReal (M y)) ^ p ∂haarAddCircle) :=
        hl1.trans (mul_le_mul_right (hswap ▸ hinner) _)
    _ = ENNReal.ofReal ((3 : ℝ) ^ (p - 1) * 25) * C * ENNReal.ofReal ((N : ℝ) ^ (1 - γ)) *
          ∫⁻ y, (ENNReal.ofReal (M y)) ^ p ∂haarAddCircle := by
        rw [ENNReal.ofReal_mul (by positivity)]; ring

/-- **Unconditional frequency-localized fractal maximal transfer (Bochner `L^p` form)**:
for `1 ≤ N`, `1 ≤ p`, `0 < γ ≤ 1`, any finite `(γ, C, ⊤)`-Frostman measure `μ` on
`UnitAddCircle`, and any `a : ℤ → ℂ`,
`(∫ x, (periodicSchrodingerMaxCircle a (Finset.Icc (-N) N) (Set.Ioo 0 1) x) ^ p ∂μ) ^ (1 / p)`
is bounded by `(3 ^ ((p - 1) / p) * 25 ^ (1 / p)) * C.toReal ^ (1 / p) * (N : ℝ) ^ ((1 - γ) / p)`
times the `haarAddCircle` `L^p` norm. -/
theorem integral_periodicSchrodingerMaxCircle_rpow_le {N : ℕ} (hN : 1 ≤ N) {p : ℝ} (hp : 1 ≤ p)
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) {μ : Measure UnitAddCircle} {C : ℝ≥0∞}
    [IsFiniteMeasure μ] (hμ : MeasureTheory.IsFrostmanMeasure μ γ C ⊤) (a : ℤ → ℂ) :
    (∫ x : UnitAddCircle,
        (periodicSchrodingerMaxCircle a (Finset.Icc (-(N : ℤ)) (N : ℤ)) (Set.Ioo 0 1) x) ^ p ∂μ) ^
        (1 / p) ≤
      ((3 : ℝ) ^ ((p - 1) / p) * (25 : ℝ) ^ (1 / p)) * C.toReal ^ (1 / p) *
          (N : ℝ) ^ ((1 - γ) / p) *
        (∫ x : UnitAddCircle,
          (periodicSchrodingerMaxCircle a (Finset.Icc (-(N : ℤ)) (N : ℤ)) (Set.Ioo 0 1) x) ^ p
            ∂haarAddCircle) ^ (1 / p) := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  let M : UnitAddCircle → ℝ :=
    periodicSchrodingerMaxCircle a (Finset.Icc (-(N : ℤ)) (N : ℤ)) (Set.Ioo 0 1)
  have hM_cont : Continuous M := by
    rw [show M = periodicSchrodingerMaxCircle a _ (Set.Icc 0 1) from
      funext (periodicSchrodingerMaxCircle_Ioo_eq_Icc a _)]
    exact continuous_periodicSchrodingerMaxCircle_Icc a _ 0 1
  have hM_nn (x : UnitAddCircle) : 0 ≤ M x := periodicSchrodingerMaxCircle_nonneg a _ _ x
  have hMp_cont : Continuous (fun x : UnitAddCircle ↦ (M x) ^ p) :=
    hM_cont.rpow_const fun _ ↦ Or.inr hp_pos.le
  have hL := lintegral_periodicSchrodingerMaxCircle_rpow_le hN hp hγ0 hγ1 hμ a
  have h_eq (ν : Measure UnitAddCircle) [IsFiniteMeasure ν] :
      ENNReal.ofReal (∫ x : UnitAddCircle, (M x) ^ p ∂ν) =
        ∫⁻ x : UnitAddCircle, (ENNReal.ofReal (M x)) ^ p ∂ν := by
    rw [ofReal_integral_eq_lintegral_ofReal (hMp_cont.integrable_of_hasCompactSupport
      (.of_compactSpace _)) (Eventually.of_forall fun x ↦ Real.rpow_nonneg (hM_nn x) p)]
    exact lintegral_congr_ae (Eventually.of_forall fun x ↦
      (ENNReal.ofReal_rpow_of_nonneg (hM_nn x) hp_pos.le).symm)
  rw [← h_eq μ, ← h_eq haarAddCircle, (ENNReal.ofReal_toReal hμ.const_ne_top).symm,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)] at hL
  have hreal_p : ∫ x : UnitAddCircle, (M x) ^ p ∂μ ≤
      (3 : ℝ) ^ (p - 1) * 25 * C.toReal * (N : ℝ) ^ (1 - γ) *
        ∫ x : UnitAddCircle, (M x) ^ p ∂haarAddCircle :=
    (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (mul_nonneg (mul_nonneg (by positivity)
      ENNReal.toReal_nonneg) (Real.rpow_nonneg hN_pos.le _))
      (integral_nonneg fun x ↦ Real.rpow_nonneg (hM_nn x) p))).1 hL
  refine (Real.rpow_le_rpow (integral_nonneg fun x ↦ Real.rpow_nonneg (hM_nn x) p)
    hreal_p (by positivity : (0 : ℝ) ≤ 1 / p)).trans_eq ?_
  rw [Real.mul_rpow (by positivity) (integral_nonneg fun x ↦ Real.rpow_nonneg (hM_nn x) p),
    Real.mul_rpow (by positivity) (Real.rpow_nonneg hN_pos.le _),
    Real.mul_rpow (by positivity) ENNReal.toReal_nonneg,
    Real.mul_rpow (by positivity) (by norm_num),
    ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3), ← Real.rpow_mul hN_pos.le,
    show (p - 1) * (1 / p) = (p - 1) / p by ring, show (1 - γ) * (1 / p) = (1 - γ) / p by ring]

/-- Specialization of `AddCircle.integral_periodicSchrodingerMaxCircle_rpow_le` to one-sided
frequencies `Finset.Icc (1 : ℤ) N`. -/
theorem integral_periodicSchrodingerMaxCircle_Icc_one_rpow_le {N : ℕ} (hN : 1 ≤ N) {p : ℝ}
    (hp : 1 ≤ p) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) {μ : Measure UnitAddCircle} {C : ℝ≥0∞}
    [IsFiniteMeasure μ] (hμ : MeasureTheory.IsFrostmanMeasure μ γ C ⊤) (a : ℤ → ℂ) :
    (∫ x : UnitAddCircle,
        (periodicSchrodingerMaxCircle a (Finset.Icc (1 : ℤ) (N : ℤ)) (Set.Ioo 0 1) x) ^ p ∂μ) ^
        (1 / p) ≤
      ((3 : ℝ) ^ ((p - 1) / p) * (25 : ℝ) ^ (1 / p)) * C.toReal ^ (1 / p) *
          (N : ℝ) ^ ((1 - γ) / p) *
        (∫ x : UnitAddCircle,
          (periodicSchrodingerMaxCircle a (Finset.Icc (1 : ℤ) (N : ℤ)) (Set.Ioo 0 1) x) ^ p
            ∂haarAddCircle) ^ (1 / p) := by
  let b : ℤ → ℂ := fun n ↦ if 1 ≤ n then a n else 0
  have hsub : Finset.Icc (1 : ℤ) (N : ℤ) ⊆ Finset.Icc (-(N : ℤ)) (N : ℤ) := fun _ hm ↦ by
    rw [Finset.mem_Icc] at hm ⊢; omega
  have hsum_eq (x : UnitAddCircle) (t : ℝ) :
      periodicSchrodingerCircle b (Finset.Icc (-(N : ℤ)) (N : ℤ)) x t =
        periodicSchrodingerCircle a (Finset.Icc (1 : ℤ) (N : ℤ)) x t := by
    simp only [periodicSchrodingerCircle_def]
    refine (Finset.sum_subset hsub fun m hm1 hm2 ↦ ?_).symm.trans
      (Finset.sum_congr rfl fun n hn ↦ ?_)
    · rw [Finset.mem_Icc] at hm1 hm2; simp [b, show ¬ (1 ≤ m) by omega]
    · simp [b, (Finset.mem_Icc.mp hn).1]
  have hmax_eq (x : UnitAddCircle) :
      periodicSchrodingerMaxCircle b (Finset.Icc (-(N : ℤ)) (N : ℤ)) (Set.Ioo 0 1) x =
        periodicSchrodingerMaxCircle a (Finset.Icc (1 : ℤ) (N : ℤ)) (Set.Ioo 0 1) x := by
    simp only [periodicSchrodingerMaxCircle_def]
    congr 1; exact Set.image_congr fun t _ ↦ congrArg norm (hsum_eq x t)
  simpa only [hmax_eq] using integral_periodicSchrodingerMaxCircle_rpow_le hN hp hγ0 hγ1 hμ b

/-- `p = 4` specialization of `AddCircle.integral_periodicSchrodingerMaxCircle_rpow_le`. -/
theorem integral_periodicSchrodingerMaxCircle_four_le {N : ℕ} (hN : 1 ≤ N) {γ : ℝ} (hγ0 : 0 < γ)
    (hγ1 : γ ≤ 1) {μ : Measure UnitAddCircle} {C : ℝ≥0∞} [IsFiniteMeasure μ]
    (hμ : MeasureTheory.IsFrostmanMeasure μ γ C ⊤) (a : ℤ → ℂ) :
    (∫ x : UnitAddCircle,
        (periodicSchrodingerMaxCircle a (Finset.Icc (-(N : ℤ)) (N : ℤ)) (Set.Ioo 0 1) x) ^ 4 ∂μ) ^
        ((1 : ℝ) / 4) ≤
      ((3 : ℝ) ^ ((3 : ℝ) / 4) * (25 : ℝ) ^ ((1 : ℝ) / 4)) * C.toReal ^ ((1 : ℝ) / 4) *
          (N : ℝ) ^ ((1 - γ) / 4) *
        (∫ x : UnitAddCircle,
          (periodicSchrodingerMaxCircle a (Finset.Icc (-(N : ℤ)) (N : ℤ)) (Set.Ioo 0 1) x) ^ 4
            ∂haarAddCircle) ^ ((1 : ℝ) / 4) := by
  have h := integral_periodicSchrodingerMaxCircle_rpow_le hN (p := 4) (by norm_num) hγ0 hγ1 hμ a
  norm_num at h ⊢; simpa using h

end AddCircle
end
end
