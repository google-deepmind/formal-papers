/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.SemigroupMultiplier.KernelRegularization

import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Multiscale Dobrushin Oscillation Contraction for Gaussian Heat Kernels

This file establishes multiscale oscillation contraction for ratios `f t / g t` of caloric
solutions propagated by a symmetric heat kernel `P` satisfying polynomial volume doubling `(D)`,
upper and lower Gaussian bounds `(UG)` and `(LG)`, joint measurability, and positive finite ball
volumes.

## Main declarations

* `MeasureTheory.oscillation_decay_dyadic`: dyadic multiscale oscillation contraction
  `|f t x / g t x - f t y / g t y| ≤ ρ ^ k * G` for `x, y ∈ ball z₀ (L⁻¹ ^ k * √t)`, proved via
  strong induction on `k` and the Dobrushin coupling inequality for normalized probability densities
  `q_s(x, w) = P s x w * g τ w / ∫ P s x u * g τ u dμ`, requiring neither separability nor
  Arzelà–Ascoli compactness.
* `MeasureTheory.oscillation_decay_holder`: continuous Hölder oscillation modulus
  `|f t x / g t x - f t y / g t y| ≤ C_osc * (dist x y / √t) ^ γ * G` for all `t > 0` and all
  `x, y : Y`, with constants `γ, C_osc > 0` depending only on `d, C_d, C₁, c₁, C₂, c₂, a_lo, a_hi`.
-/

noncomputable section

open scoped ENNReal NNReal Topology
open Filter Metric Set PaperLib.MeasureTheory

namespace MeasureTheory

variable {Y : Type*} [PseudoMetricSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
  {μ : Measure Y}

/-! ### 1. Finite Ball-Annuli Split and Midpoint Oscillation -/

/-- Finite telescoping split of an integral over nested balls `ball z₀ (R 0) ⊆ ... ⊆ ball z₀ (R k)`
and the exterior complement `(ball z₀ (R k))ᶜ`. -/
private lemma integral_eq_ball_add_sum_annuli_add_compl {h : Y → ℝ}
    (hh : Integrable h μ) (z₀ : Y) (R : ℕ → ℝ) (hR : Monotone R) (k : ℕ) :
    ∫ w, h w ∂μ =
      (∫ w in ball z₀ (R 0), h w ∂μ) +
      (∑ j ∈ Finset.range k, ∫ w in ball z₀ (R (j + 1)) \ ball z₀ (R j), h w ∂μ) +
      (∫ w in (ball z₀ (R k))ᶜ, h w ∂μ) := by
  induction k with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, add_zero]
    exact (integral_add_compl measurableSet_ball hh).symm
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    have hsub : ball z₀ (R k) ⊆ ball z₀ (R (k + 1)) := ball_subset_ball (hR (Nat.le_succ k))
    have hdisj : Disjoint (ball z₀ (R (k + 1)) \ ball z₀ (R k)) (ball z₀ (R (k + 1)))ᶜ :=
      disjoint_compl_right.mono_left sdiff_subset
    have hunion : (ball z₀ (R k))ᶜ =
        (ball z₀ (R (k + 1)) \ ball z₀ (R k)) ∪ (ball z₀ (R (k + 1)))ᶜ := by
      ext w
      simp only [mem_compl_iff, mem_union, Set.mem_sdiff]
      by_cases hw : w ∈ ball z₀ (R (k + 1))
      · simp [hw]
      · have hnk : w ∉ ball z₀ (R k) := fun hwk ↦ hw (hsub hwk)
        simp [hw, hnk]
    have hsplit : ∫ w in (ball z₀ (R k))ᶜ, h w ∂μ =
        (∫ w in ball z₀ (R (k + 1)) \ ball z₀ (R k), h w ∂μ) +
        (∫ w in (ball z₀ (R (k + 1)))ᶜ, h w ∂μ) := by
      rw [hunion]
      exact setIntegral_union hdisj measurableSet_ball.compl hh.integrableOn hh.integrableOn
    linarith

omit [PseudoMetricSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y] in
private lemma exists_midpoint_osc {φ : Y → ℝ} {S : Set Y} (hS : S.Nonempty) {D : ℝ}
    (hD : ∀ u ∈ S, ∀ v ∈ S, |φ u - φ v| ≤ D) :
    ∃ c₀ : ℝ, (∀ w ∈ S, |φ w - c₀| ≤ D / 2) ∧
      ∀ (T : Set Y), S ⊆ T → ∀ D' : ℝ,
        (∀ u ∈ T, ∀ v ∈ T, |φ u - φ v| ≤ D') → ∀ w ∈ T, |φ w - c₀| ≤ D' := by
  obtain ⟨z₀, hz₀⟩ := hS
  have hne : (φ '' S).Nonempty := ⟨φ z₀, z₀, hz₀, rfl⟩
  have hbddA : BddAbove (φ '' S) :=
    ⟨φ z₀ + D, by rintro _ ⟨u, hu, rfl⟩; linarith [(abs_le.mp (hD u hu z₀ hz₀)).2]⟩
  have hbddB : BddBelow (φ '' S) :=
    ⟨φ z₀ - D, by rintro _ ⟨u, hu, rfl⟩; linarith [(abs_le.mp (hD u hu z₀ hz₀)).1]⟩
  set M₀ : ℝ := sSup (φ '' S)
  set m₀ : ℝ := sInf (φ '' S)
  have hm_le_M0 : m₀ ≤ M₀ :=
    (csInf_le hbddB ⟨z₀, hz₀, rfl⟩).trans (le_csSup hbddA ⟨z₀, hz₀, rfl⟩)
  have hm_le_M : M₀ - m₀ ≤ D := by
    have hle : M₀ ≤ m₀ + D := csSup_le hne fun _ ⟨u, hu, hru⟩ ↦ by
      subst hru
      have : φ u - D ≤ m₀ := le_csInf hne fun _ ⟨v, hv, hrv⟩ ↦ by
        subst hrv; linarith [(abs_le.mp (hD u hu v hv)).2]
      linarith
    linarith
  refine ⟨(M₀ + m₀) / 2, fun w hw ↦ ?_, fun T hST D' hT w hw ↦ ?_⟩
  · have hlo : m₀ ≤ φ w := csInf_le hbddB ⟨w, hw, rfl⟩
    have hhi : φ w ≤ M₀ := le_csSup hbddA ⟨w, hw, rfl⟩
    rw [abs_le]; constructor <;> linarith
  · have hM_le : M₀ ≤ φ w + D' := csSup_le hne fun _ ⟨u, hu, hru⟩ ↦ by
      subst hru; linarith [(abs_le.mp (hT u (hST hu) w hw)).2]
    have hm_ge : φ w - D' ≤ m₀ := le_csInf hne fun _ ⟨u, hu, hru⟩ ↦ by
      subst hru; linarith [(abs_le.mp (hT w hw u (hST hu))).2]
    rw [abs_le]; constructor <;> linarith

private lemma abs_integral_mul_sub_le_of_densities
    {q₁ q₂ φ : Y → ℝ}
    (hq₁_nn : ∀ w, 0 ≤ q₁ w) (hq₂_nn : ∀ w, 0 ≤ q₂ w)
    (hq₁_int : Integrable q₁ μ) (hq₂_int : Integrable q₂ μ)
    (hq₁_one : ∫ w, q₁ w ∂μ = 1) (hq₂_one : ∫ w, q₂ w ∂μ = 1)
    {c_min : ℝ} (h_ov : c_min ≤ ∫ w, min (q₁ w) (q₂ w) ∂μ)
    (hφ_meas : Measurable φ) (hφ_bdd : ∃ M, ∀ w, |φ w| ≤ M)
    (z₀ : Y) (R : ℕ → ℝ) (hR_pos : 0 < R 0) (hR_mono : Monotone R) (k : ℕ)
    (D : ℕ → ℝ) {G : ℝ}
    (hD0 : ∀ u ∈ ball z₀ (R 0), ∀ v ∈ ball z₀ (R 0), |φ u - φ v| ≤ D 0)
    (hDj : ∀ j < k, ∀ u ∈ ball z₀ (R (j + 1)), ∀ v ∈ ball z₀ (R (j + 1)),
      |φ u - φ v| ≤ D (j + 1))
    (hG : ∀ u v : Y, |φ u - φ v| ≤ G) :
    |∫ w, φ w * q₁ w ∂μ - ∫ w, φ w * q₂ w ∂μ| ≤
      (1 - c_min) * D 0 +
      (∑ j ∈ Finset.range k,
        D (j + 1) * (∫ w in (ball z₀ (R j))ᶜ, (q₁ w + q₂ w) ∂μ)) +
      G * (∫ w in (ball z₀ (R k))ᶜ, (q₁ w + q₂ w) ∂μ) := by
  obtain ⟨c₀, hc₀_in, hc₀_out⟩ := exists_midpoint_osc ⟨z₀, mem_ball_self hR_pos⟩ hD0
  obtain ⟨Mφ, hMφ⟩ := hφ_bdd
  let p : Y → ℝ := fun w ↦ min (q₁ w) (q₂ w)
  let r₁ : Y → ℝ := fun w ↦ q₁ w - p w
  let r₂ : Y → ℝ := fun w ↦ q₂ w - p w
  have hp_int : Integrable p μ := hq₁_int.inf hq₂_int
  have hr₁_int : Integrable r₁ μ := hq₁_int.sub hp_int
  have hr₂_int : Integrable r₂ μ := hq₂_int.sub hp_int
  have hr₁_nn : ∀ w, 0 ≤ r₁ w := fun w ↦ sub_nonneg.mpr (min_le_left _ _)
  have hr₂_nn : ∀ w, 0 ≤ r₂ w := fun w ↦ sub_nonneg.mpr (min_le_right _ _)
  have hφ_int₁ : Integrable (fun w ↦ φ w * q₁ w) μ :=
    hq₁_int.bdd_mul (c := Mφ) hφ_meas.aestronglyMeasurable
      (.of_forall fun w ↦ by rw [Real.norm_eq_abs]; exact hMφ w)
  have hφ_int₂ : Integrable (fun w ↦ φ w * q₂ w) μ :=
    hq₂_int.bdd_mul (c := Mφ) hφ_meas.aestronglyMeasurable
      (.of_forall fun w ↦ by rw [Real.norm_eq_abs]; exact hMφ w)
  have hdiff_eq : ∫ w, φ w * q₁ w ∂μ - ∫ w, φ w * q₂ w ∂μ =
      ∫ w, (φ w - c₀) * (r₁ w - r₂ w) ∂μ := by
    have hzero : ∫ w, c₀ * (q₁ w - q₂ w) ∂μ = 0 := by
      rw [integral_const_mul, integral_sub hq₁_int hq₂_int, hq₁_one, hq₂_one, sub_self, mul_zero]
    rw [← integral_sub hφ_int₁ hφ_int₂, ← sub_zero (∫ w, (φ w * q₁ w - φ w * q₂ w) ∂μ), ← hzero]
    have hsub := (integral_sub (hφ_int₁.sub hφ_int₂)
      ((hq₁_int.sub hq₂_int).const_mul c₀)).symm
    exact hsub.trans (integral_congr_ae (.of_forall fun w ↦ by dsimp [r₁, r₂]; ring))
  have hmaj_int : Integrable (fun w ↦ |φ w - c₀| * (r₁ w + r₂ w)) μ :=
    (hr₁_int.add hr₂_int).bdd_mul (c := Mφ + |c₀|)
      (continuous_abs.measurable.comp (hφ_meas.sub measurable_const)).aestronglyMeasurable
      (.of_forall fun w ↦ by
        rw [Real.norm_eq_abs, abs_abs]; linarith [abs_sub (φ w) c₀, hMφ w])
  have h_abs : |∫ w, φ w * q₁ w ∂μ - ∫ w, φ w * q₂ w ∂μ| ≤
      ∫ w, |φ w - c₀| * (r₁ w + r₂ w) ∂μ := by
    rw [hdiff_eq]
    have hprod_int : Integrable (fun w ↦ (φ w - c₀) * (r₁ w - r₂ w)) μ :=
      (hr₁_int.sub hr₂_int).bdd_mul (c := Mφ + |c₀|)
        (hφ_meas.sub measurable_const).aestronglyMeasurable
        (.of_forall fun w ↦ by rw [Real.norm_eq_abs]; linarith [abs_sub (φ w) c₀, hMφ w])
    calc |∫ w, (φ w - c₀) * (r₁ w - r₂ w) ∂μ|
      _ ≤ ∫ w, |(φ w - c₀) * (r₁ w - r₂ w)| ∂μ := by
        simpa only [Real.norm_eq_abs] using
          norm_integral_le_integral_norm (fun w ↦ (φ w - c₀) * (r₁ w - r₂ w))
      _ ≤ ∫ w, |φ w - c₀| * (r₁ w + r₂ w) ∂μ :=
        integral_mono hprod_int.abs hmaj_int fun w ↦ by
          rw [abs_mul]
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          rw [abs_le]; constructor <;> linarith [hr₁_nn w, hr₂_nn w]
  have hsplit := integral_eq_ball_add_sum_annuli_add_compl hmaj_int z₀ R hR_mono k
  have hsum_r : ∫ w, (r₁ w + r₂ w) ∂μ ≤ 2 * (1 - c_min) := by
    rw [integral_add hr₁_int hr₂_int, integral_sub hq₁_int hp_int, integral_sub hq₂_int hp_int,
      hq₁_one, hq₂_one]
    linarith
  have hB0 : ∫ w in ball z₀ (R 0), |φ w - c₀| * (r₁ w + r₂ w) ∂μ ≤ (1 - c_min) * D 0 := by
    have hD0_nn : 0 ≤ D 0 := by
      simpa using hD0 z₀ (mem_ball_self hR_pos) z₀ (mem_ball_self hR_pos)
    have hle_full : ∫ w in ball z₀ (R 0), (r₁ w + r₂ w) ∂μ ≤ ∫ w, (r₁ w + r₂ w) ∂μ :=
      setIntegral_le_integral (hr₁_int.add hr₂_int)
        (.of_forall fun w ↦ add_nonneg (hr₁_nn w) (hr₂_nn w))
    calc ∫ w in ball z₀ (R 0), |φ w - c₀| * (r₁ w + r₂ w) ∂μ
      _ ≤ ∫ w in ball z₀ (R 0), (D 0 / 2) * (r₁ w + r₂ w) ∂μ :=
        setIntegral_mono_on hmaj_int.integrableOn
          ((hr₁_int.add hr₂_int).const_mul (D 0 / 2)).integrableOn measurableSet_ball fun w hw ↦
          mul_le_mul_of_nonneg_right (hc₀_in w hw) (add_nonneg (hr₁_nn w) (hr₂_nn w))
      _ = (D 0 / 2) * ∫ w in ball z₀ (R 0), (r₁ w + r₂ w) ∂μ := integral_const_mul _ _
      _ ≤ (D 0 / 2) * ∫ w, (r₁ w + r₂ w) ∂μ :=
        mul_le_mul_of_nonneg_left hle_full (by linarith)
      _ ≤ (D 0 / 2) * (2 * (1 - c_min)) := mul_le_mul_of_nonneg_left hsum_r (by linarith)
      _ = (1 - c_min) * D 0 := by ring
  have hle_q : ∀ w, r₁ w + r₂ w ≤ q₁ w + q₂ w := fun w ↦ by
    dsimp [r₁, r₂, p]
    linarith [min_le_left (q₁ w) (q₂ w), min_le_right (q₁ w) (q₂ w),
      le_min (hq₁_nn w) (hq₂_nn w)]
  have hAj : ∀ j ∈ Finset.range k,
      ∫ w in ball z₀ (R (j + 1)) \ ball z₀ (R j), |φ w - c₀| * (r₁ w + r₂ w) ∂μ ≤
        D (j + 1) * ∫ w in (ball z₀ (R j))ᶜ, (q₁ w + q₂ w) ∂μ := fun j hj ↦ by
    have hjk : j < k := Finset.mem_range.mp hj
    have hsub0 : ball z₀ (R 0) ⊆ ball z₀ (R (j + 1)) := ball_subset_ball (hR_mono (Nat.zero_le _))
    have hDj_nn : 0 ≤ D (j + 1) := by
      have hz := hsub0 (mem_ball_self hR_pos); simpa using hDj j hjk z₀ hz z₀ hz
    have hsub_s : ball z₀ (R (j + 1)) \ ball z₀ (R j) ⊆ (ball z₀ (R j))ᶜ := fun _ hw ↦ hw.2
    have hmono : ∫ w in ball z₀ (R (j + 1)) \ ball z₀ (R j), (q₁ w + q₂ w) ∂μ ≤
        ∫ w in (ball z₀ (R j))ᶜ, (q₁ w + q₂ w) ∂μ :=
      setIntegral_mono_set (hq₁_int.add hq₂_int).integrableOn
        (.of_forall fun w ↦ add_nonneg (hq₁_nn w) (hq₂_nn w))
        (.of_forall fun _ hw ↦ hsub_s hw)
    calc ∫ w in ball z₀ (R (j + 1)) \ ball z₀ (R j), |φ w - c₀| * (r₁ w + r₂ w) ∂μ
      _ ≤ ∫ w in ball z₀ (R (j + 1)) \ ball z₀ (R j), D (j + 1) * (q₁ w + q₂ w) ∂μ :=
        setIntegral_mono_on hmaj_int.integrableOn
          ((hq₁_int.add hq₂_int).const_mul (D (j + 1))).integrableOn
          (measurableSet_ball.diff measurableSet_ball) fun w hw ↦
            mul_le_mul (hc₀_out (ball z₀ (R (j + 1))) hsub0 (D (j + 1)) (hDj j hjk) w hw.1)
              (hle_q w) (add_nonneg (hr₁_nn w) (hr₂_nn w)) hDj_nn
      _ = D (j + 1) * ∫ w in ball z₀ (R (j + 1)) \ ball z₀ (R j), (q₁ w + q₂ w) ∂μ :=
        integral_const_mul _ _
      _ ≤ D (j + 1) * ∫ w in (ball z₀ (R j))ᶜ, (q₁ w + q₂ w) ∂μ :=
        mul_le_mul_of_nonneg_left hmono hDj_nn
  have htail : ∫ w in (ball z₀ (R k))ᶜ, |φ w - c₀| * (r₁ w + r₂ w) ∂μ ≤
      G * ∫ w in (ball z₀ (R k))ᶜ, (q₁ w + q₂ w) ∂μ := by
    have hG_nn : 0 ≤ G := by simpa using hG z₀ z₀
    calc ∫ w in (ball z₀ (R k))ᶜ, |φ w - c₀| * (r₁ w + r₂ w) ∂μ
      _ ≤ ∫ w in (ball z₀ (R k))ᶜ, G * (q₁ w + q₂ w) ∂μ :=
        setIntegral_mono_on hmaj_int.integrableOn
          ((hq₁_int.add hq₂_int).const_mul G).integrableOn measurableSet_ball.compl fun w _ ↦
            mul_le_mul (hc₀_out univ (subset_univ _) G (fun u _ v _ ↦ hG u v) w (mem_univ w))
              (hle_q w) (add_nonneg (hr₁_nn w) (hr₂_nn w)) hG_nn
      _ = G * ∫ w in (ball z₀ (R k))ᶜ, (q₁ w + q₂ w) ∂μ := integral_const_mul _ _
  linarith [h_abs, hsplit, hB0, Finset.sum_le_sum hAj, htail]

/-! ### 2. Normalized Kernel Densities: Overlap and Gaussian Tail Bounds -/

private lemma nat_mul_le_pow {L : ℝ} (hL : 2 ≤ L) (m : ℕ) :
    ((m + 1 : ℕ) : ℝ) * L ≤ L ^ (m + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    push_cast at ih ⊢
    rw [pow_succ']
    have hm1 : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) m]
    have hL_nn : 0 ≤ L := by linarith
    have hmL : 0 ≤ ((m : ℝ) + 1) * L := by positivity
    calc ((m : ℝ) + 1 + 1) * L
      _ ≤ (2 * ((m : ℝ) + 1)) * L := by nlinarith
      _ = 2 * (((m : ℝ) + 1) * L) := by ring
      _ ≤ L * (((m : ℝ) + 1) * L) := mul_le_mul_of_nonneg_right hL hmL
      _ ≤ L * L ^ (m + 1) := mul_le_mul_of_nonneg_left ih hL_nn

private lemma kernel_weight_bounds {P : ℝ → Y → Y → ℝ} {d C_d C₁ c₁ C₂ c₂ a_lo a_hi a₂ : ℝ}
    (hD : IsPolyDoublingMeasure μ d C_d) (hUG : HasUpperGaussianBound μ P C₂ c₂)
    (hLG : HasLowerGaussianBound μ P C₁ c₁)
    (hSymm : ∀ t : ℝ, 0 < t → ∀ x y : Y, P t x y = P t y x)
    (hMeas : ∀ t : ℝ, 0 < t → Measurable (Function.uncurry (P t)))
    (hBall : ∀ x : Y, ∀ r > 0, 0 < μ (ball x r) ∧ μ (ball x r) < ⊤)
    (ha₂ : ∀ t : ℝ, 0 < t → ∀ x : Y, heatMass μ P t x ≤ a₂)
    (halo : 0 < a_lo) (hahi : a_lo ≤ a_hi)
    {g : Y → ℝ} (hgm : Measurable g) (hgb : ∀ w, a_lo ≤ g w ∧ g w ≤ a_hi)
    {s : ℝ} (hs : 0 < s) (u : Y) :
    a_lo * (C₁ * Real.exp (-1 / c₁)) ≤ ∫ w, P s u w * g w ∂μ ∧
      ∫ w, P s u w * g w ∂μ ≤ a_hi * a₂ ∧
      Integrable (fun w ↦ P s u w * g w) μ := by
  have hahi_pos : 0 < a_hi := halo.trans_le hahi
  have hp_int := hUG.integrable_kernel_real hD hSymm hs u
    ((hMeas s hs).comp (measurable_const.prodMk measurable_id))
  have hpg_int : Integrable (fun w ↦ P s u w * g w) μ :=
    hp_int.mul_bdd (c := a_hi) hgm.aestronglyMeasurable
      (.of_forall fun w ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (halo.le.trans (hgb w).1)]; exact (hgb w).2)
  have hlo : a_lo * (C₁ * Real.exp (-1 / c₁)) ≤ ∫ w, P s u w * g w ∂μ := by
    have hm := le_heatMass hD hUG hLG hSymm hMeas hBall hs u
    calc a_lo * (C₁ * Real.exp (-1 / c₁))
      _ ≤ a_lo * heatMass μ P s u := by gcongr
      _ = ∫ w, a_lo * P s u w ∂μ := by rw [heatMass_def, integral_const_mul]
      _ ≤ ∫ w, P s u w * g w ∂μ :=
        integral_mono (hp_int.const_mul a_lo) hpg_int fun w ↦ by
          have := hLG.kernel_nonneg hs u w
          nlinarith [(hgb w).1]
  have hhi : ∫ w, P s u w * g w ∂μ ≤ a_hi * a₂ := by
    calc ∫ w, P s u w * g w ∂μ
      _ ≤ ∫ w, a_hi * P s u w ∂μ :=
        integral_mono hpg_int (hp_int.const_mul a_hi) fun w ↦ by
          have := hLG.kernel_nonneg hs u w
          nlinarith [(hgb w).2]
      _ = a_hi * heatMass μ P s u := by rw [integral_const_mul, heatMass_def]
      _ ≤ a_hi * a₂ := by have := ha₂ s hs u; gcongr
  exact ⟨hlo, hhi, hpg_int⟩

omit [OpensMeasurableSpace Y] in
private lemma kernel_density_lower_on_ball {P : ℝ → Y → Y → ℝ}
    {d C_d C₁ c₁ a_lo a_hi a₂ : ℝ}
    (hD : IsPolyDoublingMeasure μ d C_d) (hLG : HasLowerGaussianBound μ P C₁ c₁)
    (hSymm : ∀ t : ℝ, 0 < t → ∀ x y : Y, P t x y = P t y x)
    (hBall : ∀ x : Y, ∀ r > 0, 0 < μ (ball x r) ∧ μ (ball x r) < ⊤)
    (halo : 0 < a_lo) (hahi : a_lo ≤ a_hi) (ha₂ : 0 < a₂)
    {g : Y → ℝ} (hgb : ∀ w, a_lo ≤ g w ∧ g w ≤ a_hi)
    {s : ℝ} (hs : 0 < s) {z₀ u w : Y}
    (hu : u ∈ ball z₀ (Real.sqrt s)) (hw : w ∈ ball z₀ (Real.sqrt s))
    (hZu_pos : 0 < ∫ v, P s u v * g v ∂μ) (hZu_hi : ∫ v, P s u v * g v ∂μ ≤ a_hi * a₂) :
    (C₁ * Real.exp (-4 / c₁) * a_lo / (C_d * (2 : ℝ) ^ d * a_hi * a₂)) *
        (μ (ball z₀ (Real.sqrt s))).toReal⁻¹ ≤
      P s u w * g w / ∫ v, P s u v * g v ∂μ := by
  set r : ℝ := Real.sqrt s
  have hr : 0 < r := Real.sqrt_pos.mpr hs
  have hahi_pos : 0 < a_hi := halo.trans_le hahi
  have h2d : 0 < C_d * (2 : ℝ) ^ d := by
    have := hD.const_pos; have : 0 < (2 : ℝ) ^ d := Real.rpow_pos_of_pos two_pos d; positivity
  have hdw : dist w u < 2 * r :=
    (dist_triangle w z₀ u).trans_lt
      (by rw [dist_comm z₀ u]; linarith [mem_ball.mp hu, mem_ball.mp hw])
  have hsq : (dist w u) ^ 2 ≤ 4 * s := by
    have := pow_le_pow_left₀ dist_nonneg hdw.le 2
    have hrsq : r ^ 2 = s := Real.sq_sqrt hs.le
    nlinarith
  have hexp : Real.exp (-4 / c₁) ≤ Real.exp (-(dist w u) ^ 2 / (c₁ * s)) := by
    refine Real.exp_le_exp.mpr ?_
    have hc1 := hLG.2.1
    rw [neg_div, neg_div, neg_le_neg_iff, div_le_div_iff₀ (by positivity) hc1]
    nlinarith
  have hvol : μ (ball u r) ≤ ENNReal.ofReal (C_d * (2 : ℝ) ^ d) * μ (ball z₀ r) := by
    have hsub : ball u r ⊆ ball z₀ (2 * r) := fun v hv ↦ by
      rw [mem_ball] at hv hu ⊢
      exact (dist_triangle v u z₀).trans_lt (by linarith)
    exact (measure_mono hsub).trans (hD.measure_ball_mul_le z₀ hr (by norm_num))
  have hbz_pos : 0 < (μ (ball z₀ r)).toReal :=
    ENNReal.toReal_pos (hBall z₀ r hr).1.ne' (hBall z₀ r hr).2.ne
  have hbu_pos : 0 < (μ (ball u r)).toReal :=
    ENNReal.toReal_pos (hBall u r hr).1.ne' (hBall u r hr).2.ne
  have htr := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hBall z₀ r hr).2.ne) hvol
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal h2d.le] at htr
  have hinv : (C_d * (2 : ℝ) ^ d)⁻¹ * (μ (ball z₀ r)).toReal⁻¹ ≤ (μ (ball u r)).toReal⁻¹ := by
    rw [← mul_inv, inv_eq_one_div, inv_eq_one_div, div_le_div_iff₀ (by positivity) hbu_pos]
    nlinarith
  have hlg := hLG.2.2 s hs w u
  rw [hSymm s hs w u] at hlg
  have hP_lo : C₁ * (C_d * (2 : ℝ) ^ d)⁻¹ * (μ (ball z₀ r)).toReal⁻¹ * Real.exp (-4 / c₁) ≤
      P s u w := by
    have hC1 := hLG.1.le
    calc C₁ * (C_d * (2 : ℝ) ^ d)⁻¹ * (μ (ball z₀ r)).toReal⁻¹ * Real.exp (-4 / c₁)
      _ = C₁ * ((C_d * (2 : ℝ) ^ d)⁻¹ * (μ (ball z₀ r)).toReal⁻¹) * Real.exp (-4 / c₁) := by ring
      _ ≤ C₁ * (μ (ball u r)).toReal⁻¹ * Real.exp (-(dist w u) ^ 2 / (c₁ * s)) := by gcongr
      _ ≤ P s u w := hlg
  have hnum : C₁ * Real.exp (-4 / c₁) * a_lo / (C_d * (2 : ℝ) ^ d) * (μ (ball z₀ r)).toReal⁻¹ ≤
      P s u w * g w := by
    calc C₁ * Real.exp (-4 / c₁) * a_lo / (C_d * (2 : ℝ) ^ d) * (μ (ball z₀ r)).toReal⁻¹
      _ = (C₁ * (C_d * (2 : ℝ) ^ d)⁻¹ * (μ (ball z₀ r)).toReal⁻¹ * Real.exp (-4 / c₁)) * a_lo := by
        field_simp [h2d.ne']
      _ ≤ P s u w * g w := mul_le_mul hP_lo (hgb w).1 halo.le (hLG.kernel_nonneg hs u w)
  have hc_raw_nn : 0 ≤ C₁ * Real.exp (-4 / c₁) * a_lo / (C_d * (2 : ℝ) ^ d * a_hi * a₂) := by
    have := hLG.1.le; positivity
  rw [le_div_iff₀ hZu_pos]
  calc (C₁ * Real.exp (-4 / c₁) * a_lo / (C_d * (2 : ℝ) ^ d * a_hi * a₂)) *
        (μ (ball z₀ r)).toReal⁻¹ * (∫ v, P s u v * g v ∂μ)
    _ ≤ (C₁ * Real.exp (-4 / c₁) * a_lo / (C_d * (2 : ℝ) ^ d * a_hi * a₂)) *
          (μ (ball z₀ r)).toReal⁻¹ * (a_hi * a₂) := by gcongr
    _ = C₁ * Real.exp (-4 / c₁) * a_lo / (C_d * (2 : ℝ) ^ d) * (μ (ball z₀ r)).toReal⁻¹ := by
      field_simp [h2d.ne', ha₂.ne', hahi_pos.ne']
    _ ≤ P s u w * g w := hnum

private lemma kernel_density_tail_bound {P : ℝ → Y → Y → ℝ}
    {C₁ c₁ C₂ c₂ C_tail a_lo a_hi : ℝ}
    (hUG : HasUpperGaussianBound μ P C₂ c₂) (hLG : HasLowerGaussianBound μ P C₁ c₁)
    (hSymm : ∀ t : ℝ, 0 < t → ∀ x y : Y, P t x y = P t y x)
    (hBall : ∀ x : Y, ∀ r > 0, 0 < μ (ball x r) ∧ μ (ball x r) < ⊤)
    (hC_tail : 0 < C_tail)
    (htail : ∀ (x : Y) {r ρ : ℝ}, 0 < r → 0 ≤ ρ →
      ∫⁻ y in (ball x ρ)ᶜ, ENNReal.ofReal (Real.exp (-(dist x y) ^ 2 / (c₂ * r ^ 2))) ∂μ ≤
        ENNReal.ofReal (C_tail * Real.exp (-ρ ^ 2 / (2 * c₂ * r ^ 2))) * μ (ball x r))
    (halo : 0 < a_lo) (hahi : a_lo ≤ a_hi)
    {g : Y → ℝ} (hgb : ∀ w, a_lo ≤ g w ∧ g w ≤ a_hi)
    {s : ℝ} (hs : 0 < s) {z₀ u : Y} (hu : u ∈ ball z₀ (Real.sqrt s))
    (hZu_int : Integrable (fun w ↦ P s u w * g w) μ)
    (hZu_lo : a_lo * (C₁ * Real.exp (-1 / c₁)) ≤ ∫ v, P s u v * g v ∂μ)
    {R : ℝ} (hR : Real.sqrt s ≤ R) :
    ∫ w in (ball z₀ R)ᶜ, P s u w * g w / ∫ v, P s u v * g v ∂μ ∂μ ≤
      (C₂ * C_tail * a_hi / (a_lo * (C₁ * Real.exp (-1 / c₁)))) *
        Real.exp (-(R - Real.sqrt s) ^ 2 / (2 * c₂ * s)) := by
  set r : ℝ := Real.sqrt s
  have hr : 0 < r := Real.sqrt_pos.mpr hs
  set a₁ : ℝ := C₁ * Real.exp (-1 / c₁)
  have ha₁ : 0 < a₁ := by have := hLG.1; positivity
  have hahi_pos : 0 < a_hi := halo.trans_le hahi
  have hC2_pos : 0 < C₂ := hUG.1
  have hZu_pos : 0 < ∫ v, P s u v * g v ∂μ := lt_of_lt_of_le (by positivity) hZu_lo
  have hsub : (ball z₀ R)ᶜ ⊆ (ball u (R - r))ᶜ := fun w hw ↦ by
    rw [mem_compl_iff, mem_ball, not_lt] at hw ⊢
    have h1 := mem_ball.mp hu
    linarith [dist_triangle w u z₀]
  have hbu_pos : 0 < (μ (ball u r)).toReal :=
    ENNReal.toReal_pos (hBall u r hr).1.ne' (hBall u r hr).2.ne
  set C_q : ℝ := C₂ * C_tail * a_hi / (a_lo * a₁)
  have hCq_nn : 0 ≤ C_q := by positivity
  set Kq : ℝ := C₂ * (μ (ball u r)).toReal⁻¹ * a_hi / (a_lo * a₁)
  have hKq : 0 ≤ Kq := by positivity
  have hlin : ∫⁻ w in (ball u (R - r))ᶜ,
      ENNReal.ofReal (P s u w * g w / ∫ v, P s u v * g v ∂μ) ∂μ ≤
      ENNReal.ofReal (C_q * Real.exp (-(R - r) ^ 2 / (2 * c₂ * s))) := by
    calc ∫⁻ w in (ball u (R - r))ᶜ,
          ENNReal.ofReal (P s u w * g w / ∫ v, P s u v * g v ∂μ) ∂μ
      _ ≤ ∫⁻ w in (ball u (R - r))ᶜ,
            ENNReal.ofReal Kq * ENNReal.ofReal (Real.exp (-(dist u w) ^ 2 / (c₂ * r ^ 2))) ∂μ :=
        setLIntegral_mono' measurableSet_ball.compl fun w _ ↦ by
          rw [← ENNReal.ofReal_mul hKq]
          refine ENNReal.ofReal_le_ofReal ?_
          have hup := hUG.2.2 s hs w u
          rw [hSymm s hs w u, abs_of_nonneg (hLG.kernel_nonneg hs u w), dist_comm w u] at hup
          have hsq_s : c₂ * s = c₂ * r ^ 2 := by rw [Real.sq_sqrt hs.le]
          rw [hsq_s] at hup
          calc P s u w * g w / ∫ v, P s u v * g v ∂μ
            _ ≤ P s u w * a_hi / (a_lo * a₁) := by
              have hnn := hLG.kernel_nonneg hs u w
              exact div_le_div₀ (by positivity)
                (mul_le_mul_of_nonneg_left (hgb w).2 hnn) (by positivity) hZu_lo
            _ ≤ (C₂ * (μ (ball u r)).toReal⁻¹ *
                  Real.exp (-(dist u w) ^ 2 / (c₂ * r ^ 2))) * a_hi / (a_lo * a₁) := by gcongr
            _ = Kq * Real.exp (-(dist u w) ^ 2 / (c₂ * r ^ 2)) := by dsimp [Kq]; ring
      _ = ENNReal.ofReal Kq *
            ∫⁻ w in (ball u (R - r))ᶜ,
              ENNReal.ofReal (Real.exp (-(dist u w) ^ 2 / (c₂ * r ^ 2))) ∂μ :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal Kq *
            (ENNReal.ofReal (C_tail * Real.exp (-(R - r) ^ 2 / (2 * c₂ * r ^ 2))) *
              μ (ball u r)) := by
        gcongr
        exact htail u hr (sub_nonneg.mpr hR)
      _ = ENNReal.ofReal (C_q * Real.exp (-(R - r) ^ 2 / (2 * c₂ * s))) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul hKq, ← ENNReal.ofReal_toReal (hBall u r hr).2.ne,
          ← ENNReal.ofReal_mul (by positivity), Real.sq_sqrt hs.le]
        congr 1; dsimp [Kq, C_q]; field_simp [hbu_pos.ne', halo.ne', ha₁.ne']
  have hq_nn : ∀ w, 0 ≤ P s u w * g w / ∫ v, P s u v * g v ∂μ := fun w ↦
    div_nonneg (mul_nonneg (hLG.kernel_nonneg hs u w) (halo.le.trans (hgb w).1)) hZu_pos.le
  calc ∫ w in (ball z₀ R)ᶜ, P s u w * g w / ∫ v, P s u v * g v ∂μ ∂μ
    _ ≤ ∫ w in (ball u (R - r))ᶜ, P s u w * g w / ∫ v, P s u v * g v ∂μ ∂μ :=
      setIntegral_mono_set (hZu_int.div_const _).integrableOn (.of_forall hq_nn)
        (.of_forall fun w hw ↦ hsub hw)
    _ = (∫⁻ w in (ball u (R - r))ᶜ,
          ENNReal.ofReal (P s u w * g w / ∫ v, P s u v * g v ∂μ) ∂μ).toReal :=
      integral_eq_lintegral_of_nonneg_ae (.of_forall hq_nn)
        (hZu_int.div_const _).aestronglyMeasurable.restrict
    _ ≤ (ENNReal.ofReal (C_q * Real.exp (-(R - r) ^ 2 / (2 * c₂ * s)))).toReal :=
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hlin
    _ = C_q * Real.exp (-(R - r) ^ 2 / (2 * c₂ * s)) :=
      ENNReal.toReal_ofReal (by positivity)

private lemma kernel_density_overlap_and_tail {P : ℝ → Y → Y → ℝ}
    {d C_d C₁ c₁ C₂ c₂ a_lo a_hi : ℝ}
    (hD : IsPolyDoublingMeasure μ d C_d) (hUG : HasUpperGaussianBound μ P C₂ c₂)
    (hLG : HasLowerGaussianBound μ P C₁ c₁)
    (hSymm : ∀ t : ℝ, 0 < t → ∀ x y : Y, P t x y = P t y x)
    (hMeas : ∀ t : ℝ, 0 < t → Measurable (Function.uncurry (P t)))
    (hBall : ∀ x : Y, ∀ r > 0, 0 < μ (ball x r) ∧ μ (ball x r) < ⊤)
    (halo : 0 < a_lo) (hahi : a_lo ≤ a_hi) :
    ∃ c_min C_q : ℝ, 0 < c_min ∧ c_min ≤ 1 ∧ 0 < C_q ∧
      ∀ (g : Y → ℝ), Measurable g → (∀ w, a_lo ≤ g w ∧ g w ≤ a_hi) →
      ∀ (s : ℝ), 0 < s → ∀ (z₀ x y : Y),
        x ∈ ball z₀ (Real.sqrt s) → y ∈ ball z₀ (Real.sqrt s) →
        let Z := fun u : Y ↦ ∫ w, P s u w * g w ∂μ
        let q := fun u w : Y ↦ P s u w * g w / Z u
        (∀ w, 0 ≤ q x w) ∧ (∀ w, 0 ≤ q y w) ∧
        Integrable (q x) μ ∧ Integrable (q y) μ ∧
        (∫ w, q x w ∂μ = 1) ∧ (∫ w, q y w ∂μ = 1) ∧
        c_min ≤ ∫ w, min (q x w) (q y w) ∂μ ∧
        ∀ R : ℝ, Real.sqrt s ≤ R →
          ∫ w in (ball z₀ R)ᶜ, (q x w + q y w) ∂μ ≤
            2 * C_q * Real.exp (-(R - Real.sqrt s) ^ 2 / (2 * c₂ * s)) := by
  obtain ⟨a₂, ha₂, ha₂_le⟩ := exists_heatMass_le hD hUG hSymm
  obtain ⟨C_tail, hC_tail, htail⟩ := setLIntegral_compl_ball_exp_le hD hUG.2.1
  have hahi_pos : 0 < a_hi := halo.trans_le hahi
  set a₁ : ℝ := C₁ * Real.exp (-1 / c₁)
  have ha₁ : 0 < a₁ := by have := hLG.1; positivity
  set c_raw : ℝ := C₁ * Real.exp (-4 / c₁) * a_lo / (C_d * (2 : ℝ) ^ d * a_hi * a₂)
  have hc_raw : 0 < c_raw := by
    have := hLG.1; have := hD.const_pos
    have : 0 < (2 : ℝ) ^ d := Real.rpow_pos_of_pos two_pos d
    positivity
  set c_min : ℝ := min 1 c_raw
  set C_q : ℝ := C₂ * C_tail * a_hi / (a_lo * a₁)
  refine ⟨c_min, C_q, lt_min zero_lt_one hc_raw, min_le_left _ _,
    by have := hUG.1; positivity, fun g hgm hgb s hs z₀ x y hx hy ↦ ?_⟩
  set r : ℝ := Real.sqrt s
  have hr : 0 < r := Real.sqrt_pos.mpr hs
  obtain ⟨hZx_lo, hZx_hi, hZx_int⟩ :=
    kernel_weight_bounds hD hUG hLG hSymm hMeas hBall (fun t ht u ↦ (ha₂_le t ht u).2)
      halo hahi hgm hgb hs x
  obtain ⟨hZy_lo, hZy_hi, hZy_int⟩ :=
    kernel_weight_bounds hD hUG hLG hSymm hMeas hBall (fun t ht u ↦ (ha₂_le t ht u).2)
      halo hahi hgm hgb hs y
  have hZx_pos : 0 < ∫ w, P s x w * g w ∂μ := lt_of_lt_of_le (by positivity) hZx_lo
  have hZy_pos : 0 < ∫ w, P s y w * g w ∂μ := lt_of_lt_of_le (by positivity) hZy_lo
  have hqx_nn : ∀ w, 0 ≤ P s x w * g w / ∫ u, P s x u * g u ∂μ := fun w ↦
    div_nonneg (mul_nonneg (hLG.kernel_nonneg hs x w) (halo.le.trans (hgb w).1)) hZx_pos.le
  have hqy_nn : ∀ w, 0 ≤ P s y w * g w / ∫ u, P s y u * g u ∂μ := fun w ↦
    div_nonneg (mul_nonneg (hLG.kernel_nonneg hs y w) (halo.le.trans (hgb w).1)) hZy_pos.le
  have hqx_int : Integrable (fun w ↦ P s x w * g w / ∫ u, P s x u * g u ∂μ) μ :=
    hZx_int.div_const _
  have hqy_int : Integrable (fun w ↦ P s y w * g w / ∫ u, P s y u * g u ∂μ) μ :=
    hZy_int.div_const _
  have hqx_one : ∫ w, P s x w * g w / ∫ u, P s x u * g u ∂μ ∂μ = 1 := by
    rw [integral_div, div_self hZx_pos.ne']
  have hqy_one : ∫ w, P s y w * g w / ∫ u, P s y u * g u ∂μ ∂μ = 1 := by
    rw [integral_div, div_self hZy_pos.ne']
  have hov : c_min ≤ ∫ w, min (P s x w * g w / ∫ u, P s x u * g u ∂μ)
      (P s y w * g w / ∫ u, P s y u * g u ∂μ) ∂μ := by
    have hbz_pos : 0 < (μ (ball z₀ r)).toReal :=
      ENNReal.toReal_pos (hBall z₀ r hr).1.ne' (hBall z₀ r hr).2.ne
    calc c_min
      _ ≤ c_raw := min_le_right _ _
      _ = ∫ _ in ball z₀ r, c_raw * (μ (ball z₀ r)).toReal⁻¹ ∂μ := by
        rw [setIntegral_const, smul_eq_mul, Measure.real]; field_simp [hbz_pos.ne']
      _ ≤ ∫ w in ball z₀ r, min (P s x w * g w / ∫ u, P s x u * g u ∂μ)
            (P s y w * g w / ∫ u, P s y u * g u ∂μ) ∂μ :=
        setIntegral_mono_on (integrableOn_const (hBall z₀ r hr).2.ne)
          (hqx_int.inf hqy_int).integrableOn measurableSet_ball fun w hw ↦
          le_min
            (kernel_density_lower_on_ball hD hLG hSymm hBall halo hahi ha₂ hgb hs hx hw
              hZx_pos hZx_hi)
            (kernel_density_lower_on_ball hD hLG hSymm hBall halo hahi ha₂ hgb hs hy hw
              hZy_pos hZy_hi)
      _ ≤ ∫ w, min (P s x w * g w / ∫ u, P s x u * g u ∂μ)
            (P s y w * g w / ∫ u, P s y u * g u ∂μ) ∂μ :=
        setIntegral_le_integral (hqx_int.inf hqy_int)
          (.of_forall fun w ↦ le_min (hqx_nn w) (hqy_nn w))
  refine ⟨hqx_nn, hqy_nn, hqx_int, hqy_int, hqx_one, hqy_one, hov, fun R hR ↦ ?_⟩
  rw [integral_add hqx_int.integrableOn hqy_int.integrableOn]
  have hx_t := kernel_density_tail_bound hUG hLG hSymm hBall hC_tail htail halo hahi hgb hs hx
    hZx_int hZx_lo hR
  have hy_t := kernel_density_tail_bound hUG hLG hSymm hBall hC_tail htail halo hahi hgb hs hy
    hZy_int hZy_lo hR
  linarith

/-! ### 3. Dyadic and Hölder Multiscale Oscillation Decay -/

private lemma tail_exp_le_pow {L c₂ δ r : ℝ} (hL4 : 4 ≤ L) (hc2 : 0 < c₂) (hr : 0 < r)
    (hexp_L : Real.exp (-L ^ 2 / (32 * c₂)) ≤ δ) (j : ℕ) :
    Real.exp (-((1 / 2) * L ^ (j + 1) * r - r) ^ 2 / (2 * c₂ * r ^ 2)) ≤ δ ^ (j + 1) := by
  have hLj_ge : (4 : ℝ) ≤ L ^ (j + 1) := by
    calc (4 : ℝ) ≤ L := hL4
      _ = L ^ 1 := (pow_one L).symm
      _ ≤ L ^ (j + 1) := pow_le_pow_right₀ (by linarith) (Nat.succ_pos j)
  have hdiff_ge : (1 / 4) * L ^ (j + 1) * r ≤ (1 / 2) * L ^ (j + 1) * r - r := by nlinarith
  have hsq1 : ((1 / 4) * L ^ (j + 1) * r) ^ 2 ≤ ((1 / 2) * L ^ (j + 1) * r - r) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hdiff_ge 2
  have hpow_ge : ((j + 1 : ℕ) : ℝ) * L ^ 2 ≤ (L ^ (j + 1)) ^ 2 := by
    have h1 := nat_mul_le_pow (by linarith : 2 ≤ L) j
    have h2 := pow_le_pow_left₀ (by positivity) h1 2
    have h3 : ((j + 1 : ℕ) : ℝ) ≤ ((j + 1 : ℕ) : ℝ) ^ 2 := by
      have : (1 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos j
      nlinarith
    nlinarith [mul_pow ((j + 1 : ℕ) : ℝ) L 2, sq_nonneg L]
  have hexp_le : -((1 / 2) * L ^ (j + 1) * r - r) ^ 2 / (2 * c₂ * r ^ 2) ≤
      ((j + 1 : ℕ) : ℝ) * (-L ^ 2 / (32 * c₂)) := by
    rw [div_le_iff₀ (by positivity)]
    have : (1 / 16) * (L ^ (j + 1)) ^ 2 * r ^ 2 ≤ ((1 / 2) * L ^ (j + 1) * r - r) ^ 2 := by
      linarith [show ((1 / 4) * L ^ (j + 1) * r) ^ 2 = (1 / 16) * (L ^ (j + 1)) ^ 2 * r ^ 2
        by ring]
    have hcancel : ((j + 1 : ℕ) : ℝ) * (-L ^ 2 / (32 * c₂)) * (2 * c₂ * r ^ 2) =
        -((j + 1 : ℕ) : ℝ) * L ^ 2 * r ^ 2 / 16 := by
      field_simp [hc2.ne']; ring
    rw [hcancel]
    nlinarith [sq_nonneg r]
  calc Real.exp (-((1 / 2) * L ^ (j + 1) * r - r) ^ 2 / (2 * c₂ * r ^ 2))
    _ ≤ Real.exp (((j + 1 : ℕ) : ℝ) * (-L ^ 2 / (32 * c₂))) := Real.exp_le_exp.mpr hexp_le
    _ = (Real.exp (-L ^ 2 / (32 * c₂))) ^ (j + 1) := by rw [Real.exp_natCast_mul]
    _ ≤ δ ^ (j + 1) := pow_le_pow_left₀ (Real.exp_pos _).le hexp_L (j + 1)

private lemma sum_tail_terms_le {c_min C_q ρ ε δ G : ℝ} (hc_min_pos : 0 < c_min)
    (hCq_pos : 0 < C_q) (hρ_pos : 0 < ρ) (hρ_lt : ρ < 1)
    (hε_pos : 0 < ε) (hε_le1 : ε ≤ 1) (hε_Cq : 2 * C_q * ε ≤ c_min / 2)
    (hδ_eq : δ = (ρ / 2) * ε) (hG : 0 ≤ G) (k : ℕ) (T : ℕ → ℝ)
    (hT : ∀ j : ℕ, T j ≤ 2 * C_q * δ ^ (j + 1)) :
    (∑ j ∈ Finset.range k, (ρ ^ (k - (j + 1)) * G) * T j) + G * T k ≤
      ρ ^ k * G * (c_min / 2) := by
  have hterm_le : ∀ m : ℕ, (ρ⁻¹) ^ (m + 1) * δ ^ (m + 1) ≤ ε * (1 / 2 : ℝ) ^ (m + 1) :=
    fun m ↦ by
      have hmul : (ρ⁻¹) ^ (m + 1) * δ ^ (m + 1) = ε ^ (m + 1) * (1 / 2 : ℝ) ^ (m + 1) := by
        rw [← mul_pow, ← mul_pow]; congr 1; rw [hδ_eq]; field_simp [hρ_pos.ne']
      rw [hmul]
      gcongr
      exact pow_le_of_le_one hε_pos.le hε_le1 (Nat.succ_ne_zero m)
  have hsum_mid : ∑ j ∈ Finset.range k, (ρ ^ (k - (j + 1)) * G) * T j ≤
      ρ ^ k * G * (2 * C_q * ∑ j ∈ Finset.range k, ε * (1 / 2 : ℝ) ^ (j + 1)) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    have hjk : j < k := Finset.mem_range.mp hj
    have hpow_ρ : ρ ^ (k - (j + 1)) = ρ ^ k * (ρ⁻¹) ^ (j + 1) := by
      have hk_eq : k = (k - (j + 1)) + (j + 1) := by omega
      conv_rhs => rw [hk_eq, pow_add, mul_assoc, ← mul_pow, mul_inv_cancel₀ hρ_pos.ne',
        one_pow, mul_one]
    calc (ρ ^ (k - (j + 1)) * G) * T j
      _ ≤ (ρ ^ (k - (j + 1)) * G) * (2 * C_q * δ ^ (j + 1)) :=
        mul_le_mul_of_nonneg_left (hT j) (by positivity)
      _ = ρ ^ k * G * (2 * C_q * ((ρ⁻¹) ^ (j + 1) * δ ^ (j + 1))) := by rw [hpow_ρ]; ring
      _ ≤ ρ ^ k * G * (2 * C_q * (ε * (1 / 2 : ℝ) ^ (j + 1))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hterm_le j) (by positivity))
          (by positivity)
  have hlast : G * T k ≤ ρ ^ k * G * (2 * C_q * (ε * (1 / 2 : ℝ) ^ (k + 1))) := by
    have h1_le : (1 : ℝ) ≤ ρ⁻¹ := (one_le_inv₀ hρ_pos).mpr hρ_lt.le
    have hG_le : G ≤ ρ ^ k * G * (ρ⁻¹) ^ (k + 1) := by
      have hcancel : ρ ^ k * (ρ⁻¹) ^ (k + 1) = ρ⁻¹ := by
        rw [pow_succ, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hρ_pos.ne', one_pow, one_mul]
      calc G = G * 1 := (mul_one G).symm
        _ ≤ G * ρ⁻¹ := by gcongr
        _ = G * (ρ ^ k * (ρ⁻¹) ^ (k + 1)) := by rw [hcancel]
        _ = ρ ^ k * G * (ρ⁻¹) ^ (k + 1) := by ring
    have hδ_nn : 0 ≤ δ := by rw [hδ_eq]; positivity
    calc G * T k
      _ ≤ G * (2 * C_q * δ ^ (k + 1)) := mul_le_mul_of_nonneg_left (hT k) hG
      _ ≤ (ρ ^ k * G * (ρ⁻¹) ^ (k + 1)) * (2 * C_q * δ ^ (k + 1)) := by gcongr
      _ = ρ ^ k * G * (2 * C_q * ((ρ⁻¹) ^ (k + 1) * δ ^ (k + 1))) := by ring
      _ ≤ ρ ^ k * G * (2 * C_q * (ε * (1 / 2 : ℝ) ^ (k + 1))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hterm_le k) (by positivity))
          (by positivity)
  have hgeom : ∑ j ∈ Finset.range (k + 1), (1 / 2 : ℝ) ^ (j + 1) ≤ 1 := by
    have h1 : ∑ j ∈ Finset.range (k + 1), (1 / 2 : ℝ) ^ (j + 1) =
        (1 / 2 : ℝ) * ∑ j ∈ Finset.range (k + 1), (1 / 2 : ℝ) ^ j := by
      rw [Finset.mul_sum]; congr 1; ext j; rw [pow_succ']
    rw [h1, geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
    have hsimp : (1 / 2 : ℝ) * (((1 / 2 : ℝ) ^ (k + 1) - 1) / (1 / 2 - 1)) =
        1 - (1 / 2 : ℝ) ^ (k + 1) := by ring
    rw [hsimp]
    linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (k + 1)]
  have hcomb : (∑ j ∈ Finset.range k, ε * (1 / 2 : ℝ) ^ (j + 1)) +
      ε * (1 / 2 : ℝ) ^ (k + 1) ≤ ε := by
    rw [← Finset.sum_range_succ, ← Finset.mul_sum]
    calc ε * ∑ j ∈ Finset.range (k + 1), (1 / 2 : ℝ) ^ (j + 1)
      _ ≤ ε * 1 := by gcongr
      _ = ε := mul_one ε
  have : 0 ≤ c_min := hc_min_pos.le
  calc (∑ j ∈ Finset.range k, (ρ ^ (k - (j + 1)) * G) * T j) + G * T k
    _ ≤ ρ ^ k * G * (2 * C_q * ∑ j ∈ Finset.range k, ε * (1 / 2 : ℝ) ^ (j + 1)) +
        ρ ^ k * G * (2 * C_q * (ε * (1 / 2 : ℝ) ^ (k + 1))) := add_le_add hsum_mid hlast
    _ = ρ ^ k * G * (2 * C_q * ((∑ j ∈ Finset.range k, ε * (1 / 2 : ℝ) ^ (j + 1)) +
          ε * (1 / 2 : ℝ) ^ (k + 1))) := by ring
    _ ≤ ρ ^ k * G * (2 * C_q * ε) := by gcongr
    _ ≤ ρ ^ k * G * (c_min / 2) := by gcongr

/-- Dyadic multiscale oscillation contraction: under `(D)`, `(UG)`, `(LG)`, symmetry, measurability,
and positive finite ball volumes, there exist `L ≥ 4` and `ρ ∈ (0, 1)` (depending only on
`d, C_d, C₁, c₁, C₂, c₂, a_lo, a_hi`) such that for every caloric pair `(f, g)` with
`a_lo ≤ g ≤ a_hi` and global ratio oscillation `≤ G`, and every `k : ℕ`, `t > 0`, `z₀ : Y`,
and `x, y ∈ ball z₀ (L⁻¹ ^ k * √t)`:
`|f t x / g t x - f t y / g t y| ≤ ρ ^ k * G`. -/
public theorem oscillation_decay_dyadic {P : ℝ → Y → Y → ℝ} {d C_d C₁ c₁ C₂ c₂ a_lo a_hi : ℝ}
    (hD : IsPolyDoublingMeasure μ d C_d) (hUG : HasUpperGaussianBound μ P C₂ c₂)
    (hLG : HasLowerGaussianBound μ P C₁ c₁)
    (hSymm : ∀ t : ℝ, 0 < t → ∀ x y : Y, P t x y = P t y x)
    (hMeas : ∀ t : ℝ, 0 < t → Measurable (Function.uncurry (P t)))
    (hBall : ∀ x : Y, ∀ r > 0, 0 < μ (ball x r) ∧ μ (ball x r) < ⊤)
    (halo : 0 < a_lo) (hahi : a_lo ≤ a_hi) :
    ∃ L ρ : ℝ, 4 ≤ L ∧ 0 < ρ ∧ ρ < 1 ∧
      ∀ (f g : ℝ → Y → ℝ) (G : ℝ), 0 ≤ G →
        (∀ τ > 0, Measurable (g τ)) →
        (∀ τ > 0, Measurable (f τ)) →
        (∀ τ > 0, ∀ w : Y, a_lo ≤ g τ w ∧ g τ w ≤ a_hi) →
        (∀ s > 0, ∀ τ > 0, ∀ x : Y, g (s + τ) x = ∫ w, P s x w * g τ w ∂μ) →
        (∀ s > 0, ∀ τ > 0, ∀ x : Y, f (s + τ) x = ∫ w, P s x w * f τ w ∂μ) →
        (∀ τ > 0, ∀ u v : Y, |f τ u / g τ u - f τ v / g τ v| ≤ G) →
        ∀ k : ℕ, ∀ t > 0, ∀ z₀ : Y,
          ∀ x ∈ ball z₀ (L⁻¹ ^ k * Real.sqrt t), ∀ y ∈ ball z₀ (L⁻¹ ^ k * Real.sqrt t),
            |f t x / g t x - f t y / g t y| ≤ ρ ^ k * G := by
  obtain ⟨c_min, C_q, hc_min_pos, hc_min_le, hCq_pos, hker⟩ :=
    kernel_density_overlap_and_tail hD hUG hLG hSymm hMeas hBall halo hahi
  set ρ : ℝ := 1 - c_min / 2 with hρ_def
  have hρ_pos : 0 < ρ := by rw [hρ_def]; linarith
  have hρ_lt : ρ < 1 := by rw [hρ_def]; linarith
  set ε : ℝ := min 1 (c_min / (4 * C_q))
  have hε_pos : 0 < ε := lt_min zero_lt_one (by positivity)
  have hε_le1 : ε ≤ 1 := min_le_left _ _
  have hε_Cq : 2 * C_q * ε ≤ c_min / 2 := by
    have := mul_le_mul_of_nonneg_left (min_le_right 1 (c_min / (4 * C_q)))
      (show (0 : ℝ) ≤ 2 * C_q by positivity)
    linarith [show 2 * C_q * (c_min / (4 * C_q)) = c_min / 2 by field_simp [hCq_pos.ne']; ring]
  set δ : ℝ := (ρ / 2) * ε with hδ_def
  have hδ_pos : 0 < δ := by positivity
  have hδ_lt1 : δ < 1 := by rw [hδ_def]; nlinarith
  have hlog_pos : 0 < Real.log (δ⁻¹) := Real.log_pos ((one_lt_inv₀ hδ_pos).mpr hδ_lt1)
  have hc2 : 0 < c₂ := hUG.2.1
  set L : ℝ := max 4 (Real.sqrt (32 * c₂ * Real.log (δ⁻¹)) + 1)
  have hL4 : 4 ≤ L := le_max_left _ _
  have hL_pos : 0 < L := by linarith
  have hexp_L : Real.exp (-L ^ 2 / (32 * c₂)) ≤ δ := by
    have hLgt : Real.sqrt (32 * c₂ * Real.log (δ⁻¹)) < L :=
      lt_of_lt_of_le (lt_add_one _) (le_max_right _ _)
    have hsq : 32 * c₂ * Real.log (δ⁻¹) ≤ L ^ 2 := by
      have := pow_le_pow_left₀ (Real.sqrt_nonneg _) hLgt.le 2
      rwa [Real.sq_sqrt (by positivity)] at this
    rw [← Real.exp_log hδ_pos]
    refine Real.exp_le_exp.mpr ?_
    rw [Real.log_inv] at hsq
    rw [div_le_iff₀ (show 0 < 32 * c₂ by positivity)]
    linarith
  refine ⟨L, ρ, hL4, hρ_pos, hρ_lt, ?_⟩
  intro f g G hG hgm hfm hgb hgp hfp hosc k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    cases k with
    | zero =>
      intro t ht _ x _ y _
      simpa only [pow_zero, one_mul] using hosc t ht x y
    | succ k =>
      intro t ht z₀ x hx y hy
      set r : ℝ := L⁻¹ ^ (k + 1) * Real.sqrt t
      have hr_pos : 0 < r := by positivity
      set s : ℝ := r ^ 2
      have hs_pos : 0 < s := sq_pos_of_pos hr_pos
      have hs_rt : Real.sqrt s = r := Real.sqrt_sq hr_pos.le
      have hLinv_le : L⁻¹ ≤ 1 / 4 := by
        rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) hL4
      have hs_le : s ≤ t / 4 := by
        have h1 : (L⁻¹ ^ (k + 1)) ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by
          refine pow_le_pow_left₀ (by positivity) ?_ 2
          exact (pow_le_pow_left₀ (by positivity) hLinv_le (k + 1)).trans
            (pow_le_of_le_one (by norm_num) (by norm_num) (Nat.succ_ne_zero k))
        dsimp [s, r]; rw [mul_pow, Real.sq_sqrt ht.le]; nlinarith
      set τ : ℝ := t - s
      have hτ_pos : 0 < τ := by linarith
      have hst : s + τ = t := by dsimp [τ]; ring
      have hsqrt_τ : Real.sqrt t / 2 ≤ Real.sqrt τ := by
        have hsq4 : Real.sqrt 4 = 2 := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq two_pos.le]
        calc Real.sqrt t / 2 = Real.sqrt (t / 4) := by rw [Real.sqrt_div ht.le, hsq4]
          _ ≤ Real.sqrt τ := Real.sqrt_le_sqrt (by linarith)
      obtain ⟨hqx_nn, hqy_nn, hqx_int, hqy_int, hqx_one, hqy_one, hov, htail_q⟩ :=
        hker (g τ) (hgm τ hτ_pos) (hgb τ hτ_pos) s hs_pos z₀ x y
          (by rwa [hs_rt]) (by rwa [hs_rt])
      set φ : Y → ℝ := fun w ↦ f τ w / g τ w
      have hφ_meas : Measurable φ := (hfm τ hτ_pos).div (hgm τ hτ_pos)
      have hφ_bdd : ∃ M, ∀ w, |φ w| ≤ M := ⟨|φ z₀| + G, fun w ↦ by
        linarith [hosc τ hτ_pos w z₀, abs_sub_abs_le_abs_sub (φ w) (φ z₀)]⟩
      have hfg_eq : ∀ u : Y, f t u / g t u =
          ∫ w, φ w * (P s u w * g τ w / ∫ v, P s u v * g τ v ∂μ) ∂μ := fun u ↦ by
        rw [← hst, hgp s hs_pos τ hτ_pos u, hfp s hs_pos τ hτ_pos u, ← integral_div]
        congr 1; ext w
        have hgu : 0 < g τ w := halo.trans_le (hgb τ hτ_pos w).1
        dsimp [φ]; field_simp [hgu.ne']
      set R : ℕ → ℝ := fun j ↦ (1 / 2) * L ^ (j + 1) * r
      have hR_pos : 0 < R 0 := by dsimp [R]; positivity
      have hR_mono : Monotone R := fun i j hij ↦ by
        dsimp [R]
        have := pow_le_pow_right₀ (by linarith : 1 ≤ L) (Nat.add_le_add_right hij 1)
        nlinarith
      have hR_ge : ∀ j : ℕ, r ≤ R j := fun j ↦ by
        dsimp [R]
        have : (4 : ℝ) ≤ L ^ (j + 1) :=
          hL4.trans (by simpa using pow_le_pow_right₀ (by linarith : 1 ≤ L) (Nat.succ_pos j))
        nlinarith
      have hR_le_scale : ∀ j ≤ k, R j ≤ L⁻¹ ^ (k - j) * Real.sqrt τ := fun j hj ↦ by
        dsimp [R, r]
        have hpow : L ^ (j + 1) * L⁻¹ ^ (k + 1) = L⁻¹ ^ (k - j) := by
          have hk1 : k + 1 = (k - j) + (j + 1) := by omega
          rw [hk1, pow_add L⁻¹ (k - j) (j + 1), mul_comm (L⁻¹ ^ (k - j)), ← mul_assoc, ← mul_pow,
            mul_inv_cancel₀ hL_pos.ne', one_pow, one_mul]
        calc (1 / 2) * L ^ (j + 1) * (L⁻¹ ^ (k + 1) * Real.sqrt t)
          _ = L⁻¹ ^ (k - j) * (Real.sqrt t / 2) := by rw [← hpow]; ring
          _ ≤ L⁻¹ ^ (k - j) * Real.sqrt τ := by gcongr
      set D : ℕ → ℝ := fun j ↦ ρ ^ (k - j) * G
      have hD0 : ∀ u ∈ ball z₀ (R 0), ∀ v ∈ ball z₀ (R 0), |φ u - φ v| ≤ D 0 := fun u hu v hv ↦
        ih k (Nat.lt_succ_self k) τ hτ_pos z₀ u
          (ball_subset_ball (hR_le_scale 0 (Nat.zero_le k)) hu) v
          (ball_subset_ball (hR_le_scale 0 (Nat.zero_le k)) hv)
      have hDj : ∀ j < k, ∀ u ∈ ball z₀ (R (j + 1)), ∀ v ∈ ball z₀ (R (j + 1)),
          |φ u - φ v| ≤ D (j + 1) := fun j hj u hu v hv ↦
        ih (k - (j + 1)) (by omega) τ hτ_pos z₀ u
          (ball_subset_ball (hR_le_scale (j + 1) hj) hu) v
          (ball_subset_ball (hR_le_scale (j + 1) hj) hv)
      have hcoupl := abs_integral_mul_sub_le_of_densities hqx_nn hqy_nn hqx_int hqy_int
        hqx_one hqy_one hov hφ_meas hφ_bdd z₀ R hR_pos hR_mono k D hD0 hDj
        (hosc τ hτ_pos)
      rw [← hfg_eq x, ← hfg_eq y] at hcoupl
      set T : ℕ → ℝ := fun j ↦ ∫ w in (ball z₀ (R j))ᶜ,
        (P s x w * g τ w / (∫ u, P s x u * g τ u ∂μ) +
         P s y w * g τ w / (∫ u, P s y u * g τ u ∂μ)) ∂μ
      have hT : ∀ j : ℕ, T j ≤ 2 * C_q * δ ^ (j + 1) := fun j ↦ by
        have htq := htail_q (R j) (by rw [hs_rt]; exact hR_ge j)
        rw [hs_rt] at htq
        exact htq.trans (mul_le_mul_of_nonneg_left
          (tail_exp_le_pow hL4 hc2 hr_pos hexp_L j) (by positivity))
      have hsum := sum_tail_terms_le hc_min_pos hCq_pos hρ_pos hρ_lt hε_pos hε_le1 hε_Cq
        hδ_def hG k T hT
      have hcoupl' : |f t x / g t x - f t y / g t y| ≤
          (1 - c_min) * (ρ ^ k * G) +
            (∑ j ∈ Finset.range k, (ρ ^ (k - (j + 1)) * G) * T j) + G * T k := by
        simpa only [D, T, Nat.sub_zero] using hcoupl
      have hstep : (1 - c_min) * (ρ ^ k * G) + ρ ^ k * G * (c_min / 2) = ρ ^ (k + 1) * G := by
        rw [pow_succ, hρ_def]; ring
      linarith [hcoupl', hsum, hstep]

/-- Continuous Hölder-type oscillation decay deduced directly from `oscillation_decay_dyadic`:
there exist `γ > 0` and `C_osc > 0` (depending only on `d, C_d, C₁, c₁, C₂, c₂, a_lo, a_hi`)
such that for every caloric pair `(f, g)` with `a_lo ≤ g ≤ a_hi` and global ratio oscillation
`≤ G`, and every `t > 0` and `x, y : Y`,
`|f t x / g t x - f t y / g t y| ≤ C_osc * (dist x y / √t) ^ γ * G`. -/
public theorem oscillation_decay_holder {P : ℝ → Y → Y → ℝ} {d C_d C₁ c₁ C₂ c₂ a_lo a_hi : ℝ}
    (hD : IsPolyDoublingMeasure μ d C_d) (hUG : HasUpperGaussianBound μ P C₂ c₂)
    (hLG : HasLowerGaussianBound μ P C₁ c₁)
    (hSymm : ∀ t : ℝ, 0 < t → ∀ x y : Y, P t x y = P t y x)
    (hMeas : ∀ t : ℝ, 0 < t → Measurable (Function.uncurry (P t)))
    (hBall : ∀ x : Y, ∀ r > 0, 0 < μ (ball x r) ∧ μ (ball x r) < ⊤)
    (halo : 0 < a_lo) (hahi : a_lo ≤ a_hi) :
    ∃ γ C_osc : ℝ, 0 < γ ∧ 0 < C_osc ∧
      ∀ (f g : ℝ → Y → ℝ) (G : ℝ), 0 ≤ G →
        (∀ τ > 0, Measurable (g τ)) →
        (∀ τ > 0, Measurable (f τ)) →
        (∀ τ > 0, ∀ w : Y, a_lo ≤ g τ w ∧ g τ w ≤ a_hi) →
        (∀ s > 0, ∀ τ > 0, ∀ x : Y, g (s + τ) x = ∫ w, P s x w * g τ w ∂μ) →
        (∀ s > 0, ∀ τ > 0, ∀ x : Y, f (s + τ) x = ∫ w, P s x w * f τ w ∂μ) →
        (∀ τ > 0, ∀ u v : Y, |f τ u / g τ u - f τ v / g τ v| ≤ G) →
        ∀ t > 0, ∀ x y : Y,
          |f t x / g t x - f t y / g t y| ≤ C_osc * (dist x y / Real.sqrt t) ^ γ * G := by
  obtain ⟨L, ρ, hL4, hρ_pos, hρ_lt, hdyad⟩ :=
    oscillation_decay_dyadic hD hUG hLG hSymm hMeas hBall halo hahi
  have hL_gt1 : 1 < L := by linarith
  have hL_pos : 0 < L := by linarith
  have hlogL : 0 < Real.log L := Real.log_pos hL_gt1
  have hlogρ : 0 < Real.log (ρ⁻¹) := Real.log_pos ((one_lt_inv₀ hρ_pos).mpr hρ_lt)
  set γ : ℝ := Real.log (ρ⁻¹) / Real.log L
  have hγ_pos : 0 < γ := div_pos hlogρ hlogL
  have hL_rpow : (L⁻¹) ^ γ = ρ := by
    rw [Real.inv_rpow hL_pos.le, Real.rpow_def_of_pos hL_pos]
    have hmul : Real.log L * γ = Real.log (ρ⁻¹) := by
      dsimp [γ]; field_simp [hlogL.ne']
    rw [hmul, Real.exp_log (inv_pos.mpr hρ_pos), inv_inv]
  refine ⟨γ, ρ⁻¹, hγ_pos, inv_pos.mpr hρ_pos, ?_⟩
  intro f g G hG hgm hfm hgb hgp hfp hosc t ht x y
  set u : ℝ := dist x y / Real.sqrt t
  have hu_nn : 0 ≤ u := div_nonneg dist_nonneg (Real.sqrt_nonneg t)
  have hrt : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  by_cases hu0 : u = 0
  · have hd0 : dist x y = 0 := (div_eq_zero_iff.mp hu0).resolve_right hrt.ne'
    have hall : ∀ k : ℕ, |f t x / g t x - f t y / g t y| ≤ ρ ^ k * G := fun k ↦ by
      have hrad : 0 < L⁻¹ ^ k * Real.sqrt t := by positivity
      exact hdyad f g G hG hgm hfm hgb hgp hfp hosc k t ht x x
        (mem_ball_self hrad) y (by rw [mem_ball, dist_comm, hd0]; exact hrad)
    have hzero : |f t x / g t x - f t y / g t y| = 0 := by
      refine le_antisymm ?_ (abs_nonneg _)
      have hten : Tendsto (fun k : ℕ ↦ ρ ^ k * G) atTop (𝓝 0) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ_pos.le hρ_lt).mul_const G
      exact ge_of_tendsto' hten hall
    rw [hzero, hu0, Real.zero_rpow hγ_pos.ne', mul_zero, zero_mul]
  · have hu_pos : 0 < u := lt_of_le_of_ne hu_nn (Ne.symm hu0)
    by_cases hge : L⁻¹ ≤ u
    · have hrp : ρ ≤ u ^ γ := by
        rw [← hL_rpow]
        exact Real.rpow_le_rpow (inv_nonneg.mpr hL_pos.le) hge hγ_pos.le
      calc |f t x / g t x - f t y / g t y|
        _ ≤ G := hosc t ht x y
        _ = ρ⁻¹ * ρ * G := by field_simp [hρ_pos.ne']
        _ ≤ ρ⁻¹ * u ^ γ * G := by gcongr
    · have hten : Tendsto (fun n : ℕ ↦ L⁻¹ ^ n) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr hL_pos.le)
          (inv_lt_one_of_one_lt₀ hL_gt1)
      have hex : ∃ n : ℕ, L⁻¹ ^ n ≤ u := by
        obtain ⟨n, hn⟩ := (hten.eventually (gt_mem_nhds hu_pos)).exists
        exact ⟨n, hn.le⟩
      classical
      set m : ℕ := Nat.find hex
      have hm_le : L⁻¹ ^ m ≤ u := Nat.find_spec hex
      have hm_pos : 0 < m := by
        by_contra h0
        have hm0 : m = 0 := Nat.eq_zero_of_not_pos h0
        rw [hm0, pow_zero] at hm_le
        have : L⁻¹ < 1 := inv_lt_one_of_one_lt₀ hL_gt1
        linarith
      set k : ℕ := m - 1
      have hkm : k + 1 = m := Nat.sub_add_cancel hm_pos
      have hu_lt_k : u < L⁻¹ ^ k :=
        lt_of_not_ge (Nat.find_min hex (Nat.sub_lt hm_pos Nat.one_pos))
      have hd_lt : dist y x < L⁻¹ ^ k * Real.sqrt t := by
        rw [dist_comm]; exact (div_lt_iff₀ hrt).mp hu_lt_k
      have hbound := hdyad f g G hG hgm hfm hgb hgp hfp hosc k t ht x x
        (mem_ball_self (by positivity)) y hd_lt
      have hrp : ρ ^ (k + 1) ≤ u ^ γ := by
        rw [← hL_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (inv_nonneg.mpr hL_pos.le),
          mul_comm γ ((k + 1 : ℕ) : ℝ), Real.rpow_mul (inv_nonneg.mpr hL_pos.le),
          Real.rpow_natCast]
        exact Real.rpow_le_rpow (by positivity) (hkm ▸ hm_le) hγ_pos.le
      calc |f t x / g t x - f t y / g t y|
        _ ≤ ρ ^ k * G := hbound
        _ = ρ⁻¹ * ρ ^ (k + 1) * G := by rw [pow_succ']; field_simp [hρ_pos.ne']
        _ ≤ ρ⁻¹ * u ^ γ * G := by gcongr

end MeasureTheory
