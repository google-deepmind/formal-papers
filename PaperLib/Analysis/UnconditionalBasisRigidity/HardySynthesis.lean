/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.UnconditionalBasisRigidity.LittlewoodPaley
public import PaperLib.Analysis.UnconditionalBasisRigidity.WaveletDecay

/-!
# 1D Hilbert-Valued Analytic Wavelet Synthesis in `$H^p(\mathbb{T})$` (`0 < p < 1`)

This module proves the uniform 1D Hilbert-valued wavelet synthesis inequality:
for `0 < p < 1` and `N = waveletOrder p`, there is a constant `C > 0` independent of both the
Hilbert dimension `M` and the dyadic truncation level `L` such that
`∫ θ in 0..1, vecNorm (∑ I ∈ F, waveletPoly N I (unitCircle θ) • c I) ^ p ≤
  C * ((2^L)⁻¹ * ∑ x : Fin (2 ^ L), (dyadicSq1D F c x) ^ (p / 2))`.

The proof follows the Frazier–Jawerth / Wojtaszczyk atomic layer decomposition:
1. Partition the active wavelets into dyadic levels `layerOf I = m ∈ [m_min, m_max)` using maximal
   intervals `J` where `dyadicIntervalAvg J 1_{S > 2^m} > 1/2`.
2. On the 2-packet dilate
   `U_J = {θ | torusDist θ (halfCenter J) ≤ J.len ∨ torusDist θ (1 - halfCenter J) ≤ J.len}`,
   bound `∫_{U_J} vecNorm(A_{m,J})^p` by weighted AM–GM (`p / 2`, `(2 - p) / 2`) + `$L^2$`
   orthogonality (`integral_waveletPoly_mul_star`).
3. Outside `U_J`, apply `p`-power subadditivity (`0 < p < 1`) + `exists_wavelet_decay N` with
   `N * p > 8` and sum geometrically over subintervals of `J`.
-/

@[expose] public section

open scoped BigOperators Real
open Complex Finset Real MeasureTheory HardyMaximal HardyLittlewood PolydiscHardy
  PolydiscWavelet WaveletDecay SmoothRamp

namespace HardySynthesis

/-! ### Section 1: Wavelet smoothness order, 1D dyadic square function, and helpers -/

/-- Smoothness order `N = ⌈8 / p⌉ + 8` ensuring both `N * p > 8` (synthesis) and
`2 * (N - 1) ≥ lam` (Littlewood–Paley analysis). -/
noncomputable def waveletOrder (p : ℝ) : ℕ :=
  Nat.ceil (8 / p) + 8

theorem eight_div_add_eight_le_waveletOrder (p : ℝ) :
    8 / p + 8 ≤ (waveletOrder p : ℝ) := by
  unfold waveletOrder
  push_cast
  linarith [Nat.le_ceil (8 / p)]

theorem eight_lt_waveletOrder_mul {p : ℝ} (hp0 : 0 < p) :
    (8 : ℝ) < (waveletOrder p : ℝ) * p := by
  have h1 := eight_div_add_eight_le_waveletOrder p
  have h2 : (8 / p + 8) * p ≤ (waveletOrder p : ℝ) * p :=
    mul_le_mul_of_nonneg_right h1 hp0.le
  have h3 : (8 / p + 8) * p = 8 + 8 * p := by field_simp [hp0.ne']
  linarith

/-- 1D Hilbert-valued dyadic square function at level `L`. -/
noncomputable def dyadicSq1D {M L : ℕ} (F : Finset DyadicInterval)
    (c : DyadicInterval → Fin M → ℂ) (x : Fin (2 ^ L)) : ℝ :=
  ∑ I ∈ F, if I.memGrid x then vecNorm (c I) ^ 2 * I.len⁻¹ else 0

theorem dyadicSq1D_def {M L : ℕ} (F : Finset DyadicInterval)
    (c : DyadicInterval → Fin M → ℂ) (x : Fin (2 ^ L)) :
    dyadicSq1D F c x = ∑ I ∈ F, if I.memGrid x then vecNorm (c I) ^ 2 * I.len⁻¹ else 0 := rfl

@[simp] theorem dyadicSq1D_empty {M L : ℕ} (c : DyadicInterval → Fin M → ℂ) (x : Fin (2 ^ L)) :
    dyadicSq1D (∅ : Finset DyadicInterval) c x = 0 := by
  simp [dyadicSq1D]

theorem dyadicSq1D_nonneg {M L : ℕ} (F : Finset DyadicInterval)
    (c : DyadicInterval → Fin M → ℂ) (x : Fin (2 ^ L)) :
    0 ≤ dyadicSq1D F c x := by
  refine sum_nonneg fun I _ ↦ ?_
  split_ifs
  · exact mul_nonneg (sq_nonneg _) (inv_nonneg.mpr I.len_nonneg)
  · exact le_rfl

/-- `p`-power subadditivity for finite sums of `Fin M → ℂ` vectors (`0 < p ≤ 1`). -/
theorem vecNorm_sum_rpow_le {ι : Type*} {M : ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (s : Finset ι) (f : ι → Fin M → ℂ) :
    vecNorm (∑ i ∈ s, f i) ^ p ≤ ∑ i ∈ s, vecNorm (f i) ^ p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Real.zero_rpow hp0.ne']
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      have htri : vecNorm (f a + ∑ i ∈ s, f i) ≤ vecNorm (f a) + vecNorm (∑ i ∈ s, f i) :=
        vecNorm_add_le _ _
      have h1 := Real.rpow_le_rpow (vecNorm_nonneg _) htri hp0.le
      have h2 := Real.rpow_add_le_add_rpow (vecNorm_nonneg (f a))
        (vecNorm_nonneg (∑ i ∈ s, f i)) hp0.le hp1
      linarith

/-- Exact `$L^2$` orthogonality for finite Hilbert-valued wavelet sums on `[0, 1]`. -/
theorem integral_vecNorm_wavelet_sq {M : ℕ} (N : ℕ) (F : Finset DyadicInterval)
    (c : DyadicInterval → Fin M → ℂ) :
    ∫ θ in (0 : ℝ)..1,
        vecNorm (∑ I ∈ F, waveletPoly N I (unitCircle θ) • c I) ^ 2 =
      ∑ I ∈ F, vecNorm (c I) ^ 2 := by
  classical
  have hpt : ∀ θ : ℝ,
      vecNorm (∑ I ∈ F, waveletPoly N I (unitCircle θ) • c I) ^ 2 =
        (∑ m : Fin M, ∑ I ∈ F, ∑ J ∈ F,
          (c I m * star (c J m)) *
            (waveletPoly N I (unitCircle θ) * star (waveletPoly N J (unitCircle θ)))).re := by
    intro θ
    rw [vecNorm_sq, Complex.re_sum]
    refine sum_congr rfl fun m _ ↦ ?_
    have hnorm : ‖(∑ I ∈ F, waveletPoly N I (unitCircle θ) • c I) m‖ ^ 2 =
        ((∑ I ∈ F, waveletPoly N I (unitCircle θ) * c I m) *
          star (∑ J ∈ F, waveletPoly N J (unitCircle θ) * c J m)).re := by
      have hsum : (∑ I ∈ F, waveletPoly N I (unitCircle θ) • c I) m =
          ∑ I ∈ F, waveletPoly N I (unitCircle θ) * c I m := by
        simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [hsum, Complex.star_def, Complex.mul_conj']
      norm_cast
    rw [hnorm]
    congr 1
    rw [star_sum, sum_mul]
    refine sum_congr rfl fun I _ ↦ ?_
    rw [mul_sum]
    refine sum_congr rfl fun J _ ↦ ?_
    rw [star_mul']; ring
  simp_rw [hpt]
  have hcont_term : ∀ (m : Fin M) (I J : DyadicInterval),
      Continuous fun θ : ℝ ↦
        ((c I m * star (c J m)) *
          (waveletPoly N I (unitCircle θ) * star (waveletPoly N J (unitCircle θ)))).re := by
    intro m I J
    refine Complex.continuous_re.comp (continuous_const.mul ?_)
    exact ((continuous_waveletPoly N I).comp continuous_unitCircle).mul
      (continuous_star.comp ((continuous_waveletPoly N J).comp continuous_unitCircle))
  have hre : ∀ θ : ℝ,
      (∑ m : Fin M, ∑ I ∈ F, ∑ J ∈ F,
        (c I m * star (c J m)) *
          (waveletPoly N I (unitCircle θ) * star (waveletPoly N J (unitCircle θ)))).re =
      ∑ m : Fin M, ∑ I ∈ F, ∑ J ∈ F,
        ((c I m * star (c J m)) *
          (waveletPoly N I (unitCircle θ) * star (waveletPoly N J (unitCircle θ)))).re := by
    intro θ; simp [Complex.re_sum]
  simp_rw [hre]
  rw [intervalIntegral.integral_finsetSum fun m _ ↦
    (continuous_finsetSum F fun I _ ↦ continuous_finsetSum F fun J _ ↦
      hcont_term m I J).intervalIntegrable 0 1]
  have hrhs : ∑ I ∈ F, vecNorm (c I) ^ 2 = ∑ m : Fin M, ∑ I ∈ F, ‖c I m‖ ^ 2 := by
    simp_rw [vecNorm_sq]; exact Finset.sum_comm
  rw [hrhs]
  refine sum_congr rfl fun m _ ↦ ?_
  rw [intervalIntegral.integral_finsetSum fun I _ ↦
    (continuous_finsetSum F fun J _ ↦ hcont_term m I J).intervalIntegrable 0 1]
  refine sum_congr rfl fun I hI ↦ ?_
  rw [intervalIntegral.integral_finsetSum fun J _ ↦ (hcont_term m I J).intervalIntegrable 0 1]
  have hinner : ∀ J ∈ F,
      ∫ θ in (0 : ℝ)..1,
          ((c I m * star (c J m)) *
            (waveletPoly N I (unitCircle θ) * star (waveletPoly N J (unitCircle θ)))).re =
        if I = J then ‖c I m‖ ^ 2 else 0 := by
    intro J _
    have hcontC : Continuous fun θ : ℝ ↦
        (c I m * star (c J m)) *
          (waveletPoly N I (unitCircle θ) * star (waveletPoly N J (unitCircle θ))) :=
      continuous_const.mul (((continuous_waveletPoly N I).comp continuous_unitCircle).mul
        (continuous_star.comp ((continuous_waveletPoly N J).comp continuous_unitCircle)))
    have hre_int := Complex.reCLM.intervalIntegral_comp_comm
      (hcontC.intervalIntegrable (μ := volume) 0 1)
    change ∫ θ in (0 : ℝ)..1,
      Complex.reCLM ((c I m * star (c J m)) *
        (waveletPoly N I (unitCircle θ) * star (waveletPoly N J (unitCircle θ)))) = _
    rw [hre_int, Complex.reCLM_apply, intervalIntegral.integral_const_mul]
    have horth := integral_waveletPoly_mul_star N I J
    change (c I m * star (c J m) *
      ∫ θ in (0 : ℝ)..1,
        waveletPoly N I (Complex.exp (2 * π * Complex.I * (θ : ℂ))) *
          star (waveletPoly N J (Complex.exp (2 * π * Complex.I * (θ : ℂ))))).re = _
    rw [horth]
    split_ifs with hIJ
    · subst hIJ
      rw [mul_one, Complex.star_def, Complex.mul_conj']
      norm_cast
    · simp
  rw [sum_congr rfl hinner, Finset.sum_ite_eq F I, ite_eq_left hI]

/-- Integral of the indicator of `{θ | torusDist θ c ≤ δ}` over `[0, 1]` is at most `2 * δ`. -/
theorem integral_indicator_torusDist_le {δ : ℝ} (hδ : 0 ≤ δ) (c : ℝ) :
    ∫ θ in (0 : ℝ)..1, Set.indicator {θ : ℝ | torusDist θ c ≤ δ} (fun _ ↦ (1 : ℝ)) θ ≤
      2 * δ := by
  let f : ℝ → ℝ := Set.indicator {θ : ℝ | torusDist θ c ≤ δ} (fun _ ↦ (1 : ℝ))
  have hper : Function.Periodic f 1 := fun θ ↦ by
    dsimp only [f]
    have h1 : torusDist (θ + 1) c = torusDist θ c := by
      simpa using torusDist_add_int_left θ c 1
    simp [Set.indicator, h1]
  have hshift : ∫ θ in (0 : ℝ)..1, f θ =
      ∫ u in (-(1 / 2) : ℝ)..(1 / 2),
        Set.indicator (Set.Icc (-min δ (1 / 2)) (min δ (1 / 2))) (fun _ ↦ (1 : ℝ)) u := by
    have hpeq := hper.intervalIntegral_add_eq (c - 1 / 2) 0
    have hadd : c - 1 / 2 + 1 = c + 1 / 2 := by ring
    rw [hadd, zero_add] at hpeq
    rw [← hpeq]
    have hcomp := intervalIntegral.integral_comp_add_left (f := f) c
      (a := (-(1 / 2) : ℝ)) (b := (1 / 2 : ℝ))
    have hsub : c + -(1 / 2 : ℝ) = c - 1 / 2 := by ring
    rw [hsub] at hcomp
    rw [← hcomp]
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [Set.uIcc_of_le (by norm_num : (-(1 / 2) : ℝ) ≤ 1 / 2)] at hu
    have habs : |c + u - c| ≤ 1 / 2 := by rw [add_sub_cancel_left]; exact abs_le.mpr hu
    dsimp only [f]
    have htd : torusDist (c + u) c = |u| := by
      rw [torusDist_eq_abs_of_abs_le_half habs, add_sub_cancel_left]
    have hiff : torusDist (c + u) c ≤ δ ↔ u ∈ Set.Icc (-min δ (1 / 2)) (min δ (1 / 2)) := by
      rw [htd, Set.mem_Icc, ← abs_le, le_min_iff]
      exact ⟨fun h ↦ ⟨h, abs_le.mpr hu⟩, fun h ↦ h.1⟩
    simp [Set.indicator, hiff]
  rw [hshift]
  set r : ℝ := min δ (1 / 2)
  have hr0 : 0 ≤ r := le_min hδ (by norm_num)
  have hr1 : r ≤ 1 / 2 := min_le_right _ _
  have h1 : (fun u : ℝ ↦ Set.indicator (Set.Icc (-r) r) (fun _ ↦ (1 : ℝ)) u) =ᵐ[
      volume.restrict (Set.Ioc (-(1 / 2) : ℝ) (1 / 2))]
      fun u ↦ Set.indicator (Set.Ioc (-r) r) (fun _ ↦ (1 : ℝ)) u :=
    MeasureTheory.ae_restrict_of_ae
      ((MeasureTheory.Ioc_ae_eq_Icc (a := -r) (b := r)).symm.mono fun u hu ↦ by
        dsimp only; by_cases h : u ∈ Set.Ioc (-r) r
        · rw [Set.indicator_of_mem (hu.mpr h), Set.indicator_of_mem h]
        · rw [Set.indicator_of_notMem (mt hu.mp h), Set.indicator_of_notMem h])
  rw [intervalIntegral.integral_of_le (by norm_num : (-(1 / 2) : ℝ) ≤ 1 / 2),
    MeasureTheory.integral_congr_ae h1, MeasureTheory.integral_indicator measurableSet_Ioc,
    MeasureTheory.Measure.restrict_restrict measurableSet_Ioc]
  have hinter : Set.Ioc (-r) r ∩ Set.Ioc (-(1 / 2) : ℝ) (1 / 2) = Set.Ioc (-r) r :=
    Set.inter_eq_left.mpr (Set.Ioc_subset_Ioc (by linarith) hr1)
  rw [hinter, ← intervalIntegral.integral_of_le (by linarith : -r ≤ r),
    intervalIntegral.integral_const, smul_eq_mul, mul_one]
  linarith [min_le_left δ (1 / 2 : ℝ)]

/-- Tail integral bound for `(1 + s * torusDist θ c)^(-α)` outside `{torusDist θ c ≤ R}`
(`s > 0`, `α > 1`, `R > 0`). -/
theorem integral_indicator_torusDist_gt_decay {s α R : ℝ} (hs : 0 < s) (hα : 1 < α)
    (hR : 0 < R) (c : ℝ) :
    ∫ θ in (0 : ℝ)..1,
        Set.indicator {θ : ℝ | R < torusDist θ c}
          (fun θ ↦ (1 + s * torusDist θ c) ^ (-α)) θ ≤
      (2 / (α - 1)) * s⁻¹ * (s * R) ^ (1 - α) := by
  by_cases hRhalf : 1 / 2 ≤ R
  · have hzero : ∀ θ : ℝ,
        Set.indicator {θ : ℝ | R < torusDist θ c}
          (fun θ ↦ (1 + s * torusDist θ c) ^ (-α)) θ = 0 := fun θ ↦ by
      refine Set.indicator_of_notMem ?_ _
      simp only [Set.mem_ofPred_eq, not_lt]
      exact (torusDist_le_half θ c).trans hRhalf
    simp_rw [hzero, intervalIntegral.integral_zero]
    have h1 : 0 < α - 1 := sub_pos.mpr hα
    exact mul_nonneg (mul_nonneg (by positivity) (inv_nonneg.mpr hs.le))
      (Real.rpow_nonneg (mul_nonneg hs.le hR.le) _)
  · push Not at hRhalf
    let f : ℝ → ℝ := Set.indicator {θ : ℝ | R < torusDist θ c}
      (fun θ ↦ (1 + s * torusDist θ c) ^ (-α))
    have hper : Function.Periodic f 1 := fun θ ↦ by
      dsimp only [f]
      have h1 : torusDist (θ + 1) c = torusDist θ c := by
        simpa using torusDist_add_int_left θ c 1
      simp [Set.indicator, h1]
    have hshift : ∫ θ in (0 : ℝ)..1, f θ =
        ∫ u in (-(1 / 2) : ℝ)..(1 / 2),
          Set.indicator {u : ℝ | R < |u|} (fun u ↦ (1 + s * |u|) ^ (-α)) u := by
      have hpeq := hper.intervalIntegral_add_eq (c - 1 / 2) 0
      have hadd : c - 1 / 2 + 1 = c + 1 / 2 := by ring
      rw [hadd, zero_add] at hpeq
      rw [← hpeq]
      have hcomp := intervalIntegral.integral_comp_add_left (f := f) c
        (a := (-(1 / 2) : ℝ)) (b := (1 / 2 : ℝ))
      have hsub : c + -(1 / 2 : ℝ) = c - 1 / 2 := by ring
      rw [hsub] at hcomp
      rw [← hcomp]
      refine intervalIntegral.integral_congr fun u hu ↦ ?_
      rw [Set.uIcc_of_le (by norm_num : (-(1 / 2) : ℝ) ≤ 1 / 2)] at hu
      have habs : |c + u - c| ≤ 1 / 2 := by rw [add_sub_cancel_left]; exact abs_le.mpr hu
      dsimp only [f]
      have htd : torusDist (c + u) c = |u| := by
        rw [torusDist_eq_abs_of_abs_le_half habs, add_sub_cancel_left]
      simp [Set.indicator, htd]
    rw [hshift]
    let g : ℝ → ℝ := Set.indicator {u : ℝ | R < |u|} (fun u ↦ (1 + s * |u|) ^ (-α))
    have hg_int : ∀ a b : ℝ, IntervalIntegrable g volume a b := fun a b ↦ by
      have hcont : Continuous fun u : ℝ ↦ (1 + s * |u|) ^ (-α) :=
        (continuous_const.add (continuous_const.mul continuous_abs)).rpow_const fun u ↦
          Or.inl (ne_of_gt (by
            change (0 : ℝ) < 1 + s * |u|
            linarith [mul_nonneg hs.le (abs_nonneg u)]))
      have hopen : IsOpen {u : ℝ | R < |u|} := isOpen_lt continuous_const continuous_abs
      refine intervalIntegrable_of_measurable_bounded
        (hcont.measurable.indicator hopen.measurableSet)
        (B := 1) (fun u ↦ ?_) a b
      by_cases hu : R < |u|
      · rw [Set.indicator_of_mem hu]
        have hge1 : 1 ≤ 1 + s * |u| := by linarith [mul_nonneg hs.le (abs_nonneg u)]
        rw [abs_of_nonneg (Real.rpow_nonneg (by linarith) _)]
        exact Real.rpow_le_one_of_one_le_of_nonpos hge1 (by linarith)
      · rw [Set.indicator_of_notMem hu, abs_zero]; norm_num
    have hsplit1 := (intervalIntegral.integral_add_adjacent_intervals
      (a := (-(1 / 2) : ℝ)) (b := -R) (c := (1 / 2 : ℝ)) (hg_int _ _) (hg_int _ _)).symm
    have hsplit2 := (intervalIntegral.integral_add_adjacent_intervals
      (a := -R) (b := R) (c := (1 / 2 : ℝ)) (hg_int _ _) (hg_int _ _)).symm
    change ∫ u in (-(1 / 2) : ℝ)..(1 / 2), g u ≤ _
    rw [hsplit1, hsplit2]
    have hmid : ∫ u in (-R)..R, g u = 0 := by
      have h0 : ∀ u ∈ Set.uIcc (-R) R, g u = 0 := fun u hu ↦ by
        rw [Set.uIcc_of_le (by linarith : -R ≤ R)] at hu
        exact Set.indicator_of_notMem
          (by simp only [Set.mem_ofPred_eq, not_lt]; exact abs_le.mpr hu) _
      rw [intervalIntegral.integral_congr h0, intervalIntegral.integral_zero]
    have heven : ∫ u in (-(1 / 2) : ℝ)..(-R), g u = ∫ u in R..(1 / 2 : ℝ), g u := by
      have hneg := intervalIntegral.integral_comp_neg (f := g) (a := R) (b := (1 / 2 : ℝ))
      rw [← hneg]
      refine intervalIntegral.integral_congr fun u _ ↦ ?_
      simp [g, Set.indicator]
    rw [hmid, zero_add, heven]
    have hpos_int : ∫ u in R..(1 / 2 : ℝ), g u ≤
        ∫ u in R..(1 / 2 : ℝ), (s * u) ^ (-α) := by
      have hR_cont : ContinuousOn (fun u : ℝ ↦ (s * u) ^ (-α)) (Set.Icc R (1 / 2)) :=
        (continuousOn_const.mul continuousOn_id).rpow_const fun u hu ↦
          Or.inl (mul_pos hs (lt_of_lt_of_le hR hu.1)).ne'
      refine intervalIntegral.integral_mono_on hRhalf.le (hg_int _ _)
        (hR_cont.intervalIntegrable_of_Icc hRhalf.le) fun u hu ↦ ?_
      dsimp only [g]
      have hu_pos : 0 < u := lt_of_lt_of_le hR hu.1
      by_cases hmem : R < |u|
      · rw [Set.indicator_of_mem hmem, abs_of_pos hu_pos]
        exact Real.rpow_le_rpow_of_nonpos (mul_pos hs hu_pos) (by linarith) (by linarith)
      · rw [Set.indicator_of_notMem hmem]
        exact Real.rpow_nonneg (mul_nonneg hs.le hu_pos.le) _
    have hftc : ∫ u in R..(1 / 2 : ℝ), (s * u) ^ (-α) =
        s ^ (-α) * (((1 / 2 : ℝ) ^ (1 - α) - R ^ (1 - α)) / (1 - α)) := by
      have hrew : ∀ u ∈ Set.uIcc R (1 / 2 : ℝ),
          (s * u) ^ (-α) = s ^ (-α) * u ^ (-α) := fun u hu ↦ by
        rw [Set.uIcc_of_le hRhalf.le] at hu
        exact Real.mul_rpow hs.le (le_trans hR.le hu.1)
      rw [intervalIntegral.integral_congr hrew, intervalIntegral.integral_const_mul]
      congr 1
      have hne : 1 - α ≠ 0 := by linarith
      have hftc1 := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun u : ℝ ↦ u ^ (1 - α) / (1 - α)) (f' := fun u : ℝ ↦ u ^ (-α))
        (a := R) (b := (1 / 2 : ℝ))
        (fun u hu ↦ by
          rw [Set.uIcc_of_le hRhalf.le] at hu
          have hu_pos : 0 < u := lt_of_lt_of_le hR hu.1
          have hd := (Real.hasDerivAt_rpow_const (p := 1 - α) (Or.inl hu_pos.ne')).div_const (1 - α)
          convert hd using 1
          rw [mul_div_cancel_left₀ _ hne]; congr 1; ring)
        (ContinuousOn.intervalIntegrable_of_Icc hRhalf.le
          (continuousOn_id.rpow_const fun u hu ↦ Or.inl (lt_of_lt_of_le hR hu.1).ne'))
      rw [hftc1, ← sub_div]
    have hbound : s ^ (-α) * (((1 / 2 : ℝ) ^ (1 - α) - R ^ (1 - α)) / (1 - α)) ≤
        (1 / (α - 1)) * s⁻¹ * (s * R) ^ (1 - α) := by
      have h1 : ((1 / 2 : ℝ) ^ (1 - α) - R ^ (1 - α)) / (1 - α) ≤ R ^ (1 - α) / (α - 1) := by
        have hpos : 0 < (1 / 2 : ℝ) ^ (1 - α) := Real.rpow_pos_of_pos (by norm_num) _
        have hrew_div : ((1 / 2 : ℝ) ^ (1 - α) - R ^ (1 - α)) / (1 - α) =
            (R ^ (1 - α) - (1 / 2 : ℝ) ^ (1 - α)) / (α - 1) := by
          have hne1 : (1 - α : ℝ) ≠ 0 := by linarith
          have hne2 : (α - 1 : ℝ) ≠ 0 := by linarith
          field_simp [hne1, hne2]; ring
        rw [hrew_div]
        exact div_le_div_of_nonneg_right (by linarith) (sub_pos.mpr hα).le
      have h2 : s ^ (-α) * (R ^ (1 - α) / (α - 1)) = (1 / (α - 1)) * s⁻¹ * (s * R) ^ (1 - α) := by
        rw [Real.mul_rpow hs.le hR.le]
        have hs_eq : s⁻¹ * s ^ (1 - α) = s ^ (-α) := by
          rw [← Real.rpow_neg_one, ← Real.rpow_add hs]; congr 1; ring
        rw [← hs_eq]; ring
      calc s ^ (-α) * (((1 / 2 : ℝ) ^ (1 - α) - R ^ (1 - α)) / (1 - α))
          ≤ s ^ (-α) * (R ^ (1 - α) / (α - 1)) :=
            mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hs.le _)
        _ = (1 / (α - 1)) * s⁻¹ * (s * R) ^ (1 - α) := h2
    have h2eq : 2 * ((1 / (α - 1)) * s⁻¹ * (s * R) ^ (1 - α)) =
        (2 / (α - 1)) * s⁻¹ * (s * R) ^ (1 - α) := by ring
    linarith [hpos_int, hftc, hbound, h2eq]

/-- Containment implies half-centers are within `J.len / 4` in torus distance. -/
theorem torusDist_halfCenter_le_of_contains {I J : DyadicInterval} (h : J.contains I) :
    torusDist (halfCenter I) (halfCenter J) ≤ J.len / 4 ∧
      torusDist (1 - halfCenter I) (1 - halfCenter J) ≤ J.len / 4 := by
  set s : ℕ := 2 ^ (I.level - J.level)
  have hs_pos : 0 < s := by positivity
  have hpow : 2 ^ J.level * s = 2 ^ I.level := by
    dsimp only [s]; rw [← pow_add, Nat.add_sub_of_le h.1]
  have hlo_nat : J.pos.val * s ≤ I.pos.val := by
    rw [← h.2]; exact Nat.div_mul_le_self I.pos.val s
  have hhi_nat : I.pos.val + 1 ≤ (J.pos.val + 1) * s := by
    have hlt := Nat.lt_div_mul_add hs_pos (a := I.pos.val)
    rw [h.2] at hlt
    nlinarith
  have habs : |halfCenter I - halfCenter J| ≤ J.len / 4 := by
    change |((I.pos.val : ℝ) + 1 / 2) / (2 ^ (I.level + 1) : ℝ) -
        ((J.pos.val : ℝ) + 1 / 2) / (2 ^ (J.level + 1) : ℝ)| ≤ J.len / 4
    rw [DyadicInterval.len_def]
    have hpowR : (2 ^ (I.level + 1) : ℝ) = (2 ^ (J.level + 1) : ℝ) * (s : ℝ) := by
      rw [pow_succ, pow_succ]
      have : (2 ^ I.level : ℝ) = (2 ^ J.level : ℝ) * (s : ℝ) := by exact_mod_cast hpow.symm
      rw [this]; ring
    have hloR : (J.pos.val : ℝ) * (s : ℝ) ≤ (I.pos.val : ℝ) := by exact_mod_cast hlo_nat
    have hhiR : (I.pos.val : ℝ) + 1 ≤ ((J.pos.val : ℝ) + 1) * (s : ℝ) := by exact_mod_cast hhi_nat
    have hden_pos : (0 : ℝ) < (2 ^ (J.level + 1) : ℝ) * (s : ℝ) := by positivity
    rw [hpowR, abs_le]
    have hdiff : ((I.pos.val : ℝ) + 1 / 2) / ((2 ^ (J.level + 1) : ℝ) * (s : ℝ)) -
        ((J.pos.val : ℝ) + 1 / 2) / (2 ^ (J.level + 1) : ℝ) =
        ((I.pos.val : ℝ) + 1 / 2 - ((J.pos.val : ℝ) + 1 / 2) * (s : ℝ)) /
          ((2 ^ (J.level + 1) : ℝ) * (s : ℝ)) := by
      field_simp [hden_pos.ne']
    have hlen4 : ((2 : ℝ) ^ J.level)⁻¹ / 4 =
        ((s : ℝ) / 2) / ((2 ^ (J.level + 1) : ℝ) * (s : ℝ)) := by
      have hsR : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs_pos.ne'
      rw [pow_succ]; field_simp [hsR]; ring
    rw [hdiff, hlen4, ← neg_div]
    constructor
    · exact div_le_div_of_nonneg_right (by linarith) hden_pos.le
    · exact div_le_div_of_nonneg_right (by linarith) hden_pos.le
  constructor
  · have h0 : torusDist (halfCenter I) (halfCenter J) ≤ |halfCenter I - halfCenter J| := by
      simpa using torusDist_le_abs_sub_int (halfCenter I) (halfCenter J) 0
    exact h0.trans habs
  · have h1 : torusDist (1 - halfCenter I) (1 - halfCenter J) ≤ |halfCenter I - halfCenter J| := by
      simpa [abs_sub_comm] using torusDist_le_abs_sub_int (1 - halfCenter I) (1 - halfCenter J) 0
    exact h1.trans habs

/-! ### Section 2: Local maximal covering and 1D Hilbert-valued synthesis -/

/-- Maximal dyadic intervals up to level `L` with average strictly greater than `1/2`. -/
private noncomputable def maximalHalf {L : ℕ} (g : Fin (2 ^ L) → ℝ) : Finset DyadicInterval := by
  classical
  let S := (dyadicIntervalsUpTo L).filter fun I ↦ (1 / 2 : ℝ) < dyadicIntervalAvg I g
  exact S.filter fun J ↦ ∀ K ∈ S, K.contains J → K = J

private lemma maximalHalf_props {L : ℕ} {g : Fin (2 ^ L) → ℝ} (hg : ∀ x, 0 ≤ g x) :
    (∀ J ∈ maximalHalf g, J.level ≤ L ∧ (1 / 2 : ℝ) < dyadicIntervalAvg J g) ∧
    (∀ J₁ ∈ maximalHalf g, ∀ J₂ ∈ maximalHalf g, J₁ ≠ J₂ →
      Disjoint (univ.filter fun x : Fin (2 ^ L) ↦ J₁.memGrid x)
               (univ.filter fun x : Fin (2 ^ L) ↦ J₂.memGrid x)) ∧
    (∀ I : DyadicInterval, I.level ≤ L → (1 / 2 : ℝ) < dyadicIntervalAvg I g →
      ∃! J, J ∈ maximalHalf g ∧ J.contains I) ∧
    (∑ J ∈ maximalHalf g, J.len ≤ 2 * (((2 : ℝ) ^ L)⁻¹ * ∑ x : Fin (2 ^ L), g x)) := by
  classical
  let S := (dyadicIntervalsUpTo L).filter fun I ↦ (1 / 2 : ℝ) < dyadicIntervalAvg I g
  have hM : maximalHalf g = S.filter fun J ↦ ∀ K ∈ S, K.contains J → K = J := by
    simp [maximalHalf, S]
  have h1 : ∀ J ∈ maximalHalf g, J.level ≤ L ∧ (1 / 2 : ℝ) < dyadicIntervalAvg J g := fun J hJ ↦ by
    rw [hM, mem_filter] at hJ
    have hJS := mem_filter.mp hJ.1
    exact ⟨mem_dyadicIntervalsUpTo_iff.mp hJS.1, hJS.2⟩
  have h2 : ∀ J₁ ∈ maximalHalf g, ∀ J₂ ∈ maximalHalf g, J₁ ≠ J₂ →
      Disjoint (univ.filter fun x : Fin (2 ^ L) ↦ J₁.memGrid x)
               (univ.filter fun x : Fin (2 ^ L) ↦ J₂.memGrid x) := by
    intro J₁ hJ₁ J₂ hJ₂ hne
    rw [hM, mem_filter] at hJ₁ hJ₂
    rw [disjoint_left]; intro x hx₁ hx₂
    rcases DyadicInterval.contains_or_contains_of_memGrid
      (mem_filter.mp hx₁).2 (mem_filter.mp hx₂).2 with h12 | h21
    · exact hne (hJ₂.2 J₁ hJ₁.1 h12)
    · exact hne (hJ₁.2 J₂ hJ₂.1 h21).symm
  have h3 : ∀ I : DyadicInterval, I.level ≤ L → (1 / 2 : ℝ) < dyadicIntervalAvg I g →
      ∃! J, J ∈ maximalHalf g ∧ J.contains I := by
    intro I hIL hIavg
    have hIS : I ∈ S := mem_filter.mpr ⟨mem_dyadicIntervalsUpTo_iff.mpr hIL, hIavg⟩
    let anc := S.filter fun K ↦ K.contains I
    obtain ⟨J, hJ, hmin⟩ := anc.exists_min_image DyadicInterval.level
      ⟨I, mem_filter.mpr ⟨hIS, I.contains_refl⟩⟩
    rw [mem_filter] at hJ
    have hJM : J ∈ maximalHalf g := by
      rw [hM, mem_filter]
      refine ⟨hJ.1, fun K hK hKJ ↦ ?_⟩
      have hle : J.level ≤ K.level :=
        hmin K (mem_filter.mpr ⟨hK, DyadicInterval.contains_trans hKJ hJ.2⟩)
      exact DyadicInterval.eq_of_contains_and_level_eq hKJ (le_antisymm hKJ.1 hle)
    refine ⟨J, ⟨hJM, hJ.2⟩, fun J' ⟨hJ'M, hJ'I⟩ ↦ ?_⟩
    by_contra hne
    have hcard := DyadicInterval.card_filter_memGrid I hIL
    have hne_I : (univ.filter fun x : Fin (2 ^ L) ↦ I.memGrid x).Nonempty := by
      rw [← Finset.card_pos, hcard]; positivity
    obtain ⟨x, hx⟩ := hne_I
    have hxI : I.memGrid x := (mem_filter.mp hx).2
    exact (disjoint_left.mp (h2 J' hJ'M J hJM hne))
      (mem_filter.mpr ⟨mem_univ x, DyadicInterval.memGrid_of_contains hJ'I hxI⟩)
      (mem_filter.mpr ⟨mem_univ x, DyadicInterval.memGrid_of_contains hJ.2 hxI⟩)
  have h4 : ∑ J ∈ maximalHalf g, J.len ≤ 2 * (((2 : ℝ) ^ L)⁻¹ * ∑ x : Fin (2 ^ L), g x) := by
    have hterm : ∀ J ∈ maximalHalf g,
        J.len ≤ 2 * (((2 : ℝ) ^ L)⁻¹ *
          ∑ x ∈ univ.filter (fun x : Fin (2 ^ L) ↦ J.memGrid x), g x) := by
      intro J hJ
      have havg := (h1 J hJ).2.le
      rw [dyadicIntervalAvg_def, inv_mul_eq_div, le_div_iff₀ J.len_pos] at havg
      linarith
    have hpair : Set.PairwiseDisjoint (maximalHalf g : Set DyadicInterval)
        (fun J ↦ univ.filter fun x : Fin (2 ^ L) ↦ J.memGrid x) :=
      fun J₁ hJ₁ J₂ hJ₂ hne ↦ h2 J₁ hJ₁ J₂ hJ₂ hne
    calc ∑ J ∈ maximalHalf g, J.len
        ≤ ∑ J ∈ maximalHalf g, 2 * (((2 : ℝ) ^ L)⁻¹ *
            ∑ x ∈ univ.filter (fun x : Fin (2 ^ L) ↦ J.memGrid x), g x) :=
          sum_le_sum hterm
      _ = 2 * (((2 : ℝ) ^ L)⁻¹ *
            ∑ x ∈ (maximalHalf g).biUnion (fun J ↦ univ.filter fun x : Fin (2 ^ L) ↦ J.memGrid x),
              g x) := by
          rw [← mul_sum, ← mul_sum, sum_biUnion hpair]
      _ ≤ 2 * (((2 : ℝ) ^ L)⁻¹ * ∑ x : Fin (2 ^ L), g x) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity))
            (by norm_num)
          exact sum_le_univ_sum_of_nonneg hg
  exact ⟨h1, h2, h3, h4⟩

/-- **1D Hilbert-valued analytic wavelet synthesis inequality** for `0 < p < 1`, with an explicit
constant independent of both Hilbert dimension `M` and truncation level `L`. -/
theorem exists_wavelet_synthesis_1D {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (M L : ℕ) (F : Finset DyadicInterval),
      (∀ I ∈ F, I.level ≤ L) → ∀ (c : DyadicInterval → Fin M → ℂ),
        ∫ θ in (0 : ℝ)..1,
            vecNorm (∑ I ∈ F, waveletPoly (waveletOrder p) I (unitCircle θ) • c I) ^ p ≤
          C * (((2 : ℝ) ^ L)⁻¹ * ∑ x : Fin (2 ^ L), (dyadicSq1D F c x) ^ (p / 2)) := by
  classical
  set N : ℕ := waveletOrder p
  obtain ⟨Cw, hCw_pos, hCw⟩ := exists_wavelet_decay N
  set α : ℝ := (N : ℝ) * p
  have hα_gt8 : 8 < α := eight_lt_waveletOrder_mul hp0
  have hα_gt1 : 1 < α := by linarith
  set C_atom : ℝ := 8 + 8 * Cw ^ p * (2 : ℝ) ^ p * (2 / (α - 1)) * (2 : ℝ) ^ (α - 1)
  have hC_atom_pos : 0 < C_atom := by
    have : 0 ≤ 8 * Cw ^ p * (2 : ℝ) ^ p * (2 / (α - 1)) * (2 : ℝ) ^ (α - 1) := by
      have h1 : 0 < α - 1 := by linarith
      positivity
    dsimp only [C_atom]; linarith
  have h2p_gt1 : (1 : ℝ) < (2 : ℝ) ^ p := Real.one_lt_rpow (by norm_num) hp0
  set C_geom : ℝ := (2 : ℝ) ^ p / ((2 : ℝ) ^ p - 1)
  have hC_geom_pos : 0 < C_geom := div_pos (by positivity) (sub_pos.mpr h2p_gt1)
  refine ⟨2 * C_atom * C_geom, by positivity, fun M L F hFL c ↦ ?_⟩
  -- Restrict to active wavelets `Fpos = {I ∈ F | vecNorm (c I) ≠ 0}`.
  let Fpos : Finset DyadicInterval := F.filter fun I ↦ vecNorm (c I) ≠ 0
  have hsum_eq : ∀ θ : ℝ,
      ∑ I ∈ F, waveletPoly N I (unitCircle θ) • c I =
        ∑ I ∈ Fpos, waveletPoly N I (unitCircle θ) • c I := fun θ ↦ by
    refine (Finset.sum_filter_of_ne fun I _ hne ↦ ?_).symm
    intro h0; apply hne
    have hc0 : c I = 0 := by
      ext m
      have := norm_apply_le_vecNorm (c I) m
      rw [h0] at this
      exact norm_le_zero_iff.mp this
    simp [hc0]
  have hsq_eq : ∀ x : Fin (2 ^ L), dyadicSq1D F c x = dyadicSq1D Fpos c x := fun x ↦ by
    unfold dyadicSq1D
    refine (Finset.sum_filter_of_ne fun I _ hne ↦ ?_).symm
    intro h0; apply hne; split_ifs <;> simp [h0]
  simp_rw [hsum_eq, hsq_eq]
  rcases Fpos.eq_empty_or_nonempty with hEmp | hNe
  · rw [hEmp]; simp [Real.zero_rpow hp0.ne', Real.zero_rpow (half_pos hp0).ne']
  -- Define `S x = sqrt (dyadicSq1D Fpos c x)` and finite integer level bounds `m_min < m_max`.
  let S : Fin (2 ^ L) → ℝ := fun x ↦ Real.sqrt (dyadicSq1D Fpos c x)
  have hS_nn : ∀ x, 0 ≤ S x := fun x ↦ Real.sqrt_nonneg _
  have hS_sq : ∀ x, S x ^ 2 = dyadicSq1D Fpos c x := fun x ↦
    Real.sq_sqrt (dyadicSq1D_nonneg Fpos c x)
  have hS_rpow : ∀ x, S x ^ p = (dyadicSq1D Fpos c x) ^ (p / 2) := fun x ↦ by
    dsimp only [S]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (dyadicSq1D_nonneg Fpos c x)]
    congr 1; ring
  have hI_le_S : ∀ I ∈ Fpos, ∀ x : Fin (2 ^ L), I.memGrid x →
      vecNorm (c I) / Real.sqrt I.len ≤ S x := by
    intro I hI x hx
    have h1 : vecNorm (c I) ^ 2 * I.len⁻¹ ≤ dyadicSq1D Fpos c x := by
      have := Finset.single_le_sum (f := fun J ↦ if J.memGrid x then
        vecNorm (c J) ^ 2 * J.len⁻¹ else 0) (fun J _ ↦ by
          split_ifs
          · exact mul_nonneg (sq_nonneg _) (inv_nonneg.mpr J.len_nonneg)
          · exact le_rfl) hI
      change vecNorm (c I) ^ 2 * I.len⁻¹ ≤
        ∑ J ∈ Fpos, if J.memGrid x then vecNorm (c J) ^ 2 * J.len⁻¹ else 0
      simpa only [hx, ↓reduceIte] using this
    have hsq : (vecNorm (c I) / Real.sqrt I.len) ^ 2 = vecNorm (c I) ^ 2 * I.len⁻¹ := by
      rw [div_pow, Real.sq_sqrt I.len_nonneg, div_eq_mul_inv]
    rw [← Real.sqrt_sq (div_nonneg (vecNorm_nonneg _) (Real.sqrt_nonneg _)), hsq]
    exact Real.sqrt_le_sqrt h1
  -- Choose `m_min : ℤ` below `min_{I ∈ Fpos} vecNorm (c I) / sqrt I.len`
  -- and `m_max : ℤ` above `max S`.
  set sMin : ℝ := Fpos.inf' hNe fun I ↦ vecNorm (c I) / Real.sqrt I.len
  have hsMin_pos : 0 < sMin := by
    obtain ⟨I₀, hI₀, hEq⟩ := Fpos.exists_mem_eq_inf' hNe fun I ↦ vecNorm (c I) / Real.sqrt I.len
    rw [show sMin = vecNorm (c I₀) / Real.sqrt I₀.len from hEq]
    have hne : vecNorm (c I₀) ≠ 0 := (mem_filter.mp hI₀).2
    have hpos : 0 < vecNorm (c I₀) := lt_of_le_of_ne (vecNorm_nonneg _) hne.symm
    exact div_pos hpos (Real.sqrt_pos.mpr I₀.len_pos)
  set sMax : ℝ := univ.sup' univ_nonempty S
  obtain ⟨kMin, hkMin⟩ := exists_nat_gt sMin⁻¹
  set m_min : ℤ := -((kMin : ℤ) + 1)
  have hm_min_lt : (2 : ℝ) ^ m_min < sMin := by
    have h1 : sMin⁻¹ < (2 : ℝ) ^ (kMin + 1) :=
      hkMin.trans (by exact_mod_cast Nat.lt_two_pow_self (n := kMin + 1) |>.trans_le' (by omega))
    have h2 : ((2 : ℝ) ^ (kMin + 1))⁻¹ < sMin := by
      rw [inv_lt_comm₀ (by positivity) hsMin_pos]; exact h1
    have hmeq : m_min = -((kMin + 1 : ℕ) : ℤ) := by dsimp only [m_min]; push_cast; ring
    rw [hmeq, zpow_neg, zpow_natCast]; exact h2
  obtain ⟨kMax, hkMax⟩ := exists_nat_gt sMax
  set m_max : ℤ := (kMax : ℤ) + 1
  have hm_max_ge : sMax ≤ (2 : ℝ) ^ m_max := by
    have h1 : (kMax : ℝ) ≤ (2 : ℝ) ^ (kMax + 1) := by
      have : kMax ≤ 2 ^ (kMax + 1) := le_trans (Nat.le_succ kMax) (Nat.lt_two_pow_self.le)
      exact_mod_cast this
    have hmeq : m_max = ((kMax + 1 : ℕ) : ℤ) := by dsimp only [m_max]; push_cast; ring
    rw [hmeq, zpow_natCast]; exact hkMax.le.trans h1
  have hm_lt : m_min < m_max := by dsimp only [m_min, m_max]; omega
  -- Level-set indicator `indΩ m` and maximal intervals `ℳ m = maximalHalf (indΩ m)`.
  let indΩ : ℤ → Fin (2 ^ L) → ℝ := fun m x ↦ if (2 : ℝ) ^ m < S x then 1 else 0
  have hindΩ_nn : ∀ m x, 0 ≤ indΩ m x := fun m x ↦ by dsimp only [indΩ]; split_ifs <;> norm_num
  let ℳ : ℤ → Finset DyadicInterval := fun m ↦ maximalHalf (indΩ m)
  -- Assign each active `I ∈ Fpos` to its highest level `m ∈ Ico m_min m_max` with avg > 1/2.
  have hB_ne : ∀ I ∈ Fpos,
      ((Finset.Ico m_min m_max).filter fun m ↦
        (1 / 2 : ℝ) < dyadicIntervalAvg I (indΩ m)).Nonempty := by
    intro I hI
    refine ⟨m_min, mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨le_rfl, hm_lt⟩, ?_⟩⟩
    have hIL : I.level ≤ L := hFL I (mem_filter.mp hI).1
    have hall : ∀ x ∈ univ.filter (fun x : Fin (2 ^ L) ↦ I.memGrid x), indΩ m_min x = 1 := by
      intro x hx
      have h1 : sMin ≤ vecNorm (c I) / Real.sqrt I.len := Finset.inf'_le _ hI
      have h2 := hI_le_S I hI x (mem_filter.mp hx).2
      dsimp only [indΩ]; rw [ite_eq_left (hm_min_lt.trans_le (h1.trans h2))]
    rw [dyadicIntervalAvg_def, Finset.sum_congr rfl hall, Finset.sum_const, nsmul_eq_mul, mul_one,
      DyadicInterval.card_filter_memGrid_real I hIL, inv_mul_cancel₀ I.len_pos.ne']
    norm_num
  let layerOf : DyadicInterval → ℤ := fun I ↦
    if hI : I ∈ Fpos then
      ((Finset.Ico m_min m_max).filter fun m ↦
        (1 / 2 : ℝ) < dyadicIntervalAvg I (indΩ m)).max' (hB_ne I hI)
    else m_min
  have hlayer_mem : ∀ I ∈ Fpos, layerOf I ∈ Finset.Ico m_min m_max ∧
      (1 / 2 : ℝ) < dyadicIntervalAvg I (indΩ (layerOf I)) ∧
      dyadicIntervalAvg I (indΩ (layerOf I + 1)) ≤ 1 / 2 := by
    intro I hI
    have hdef : layerOf I = ((Finset.Ico m_min m_max).filter fun m ↦
        (1 / 2 : ℝ) < dyadicIntervalAvg I (indΩ m)).max' (hB_ne I hI) := dite_eq_left hI
    have hmem := Finset.max'_mem _ (hB_ne I hI)
    rw [← hdef, mem_filter] at hmem
    refine ⟨hmem.1, hmem.2, ?_⟩
    by_cases htop : layerOf I + 1 < m_max
    · by_contra hgt; push Not at hgt
      have hsucc : layerOf I + 1 ∈ (Finset.Ico m_min m_max).filter fun m ↦
          (1 / 2 : ℝ) < dyadicIntervalAvg I (indΩ m) :=
        mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by linarith [(Finset.mem_Ico.mp hmem.1).1], htop⟩, hgt⟩
      have hle := Finset.le_max' _ (layerOf I + 1) hsucc
      rw [← hdef] at hle; omega
    · have heq : layerOf I + 1 = m_max := by
        have := (Finset.mem_Ico.mp hmem.1).2; omega
      rw [heq]
      have hzero : ∀ x : Fin (2 ^ L), indΩ m_max x = 0 := fun x ↦ by
        dsimp only [indΩ]
        rw [ite_eq_right (not_lt.mpr ((Finset.le_sup' S (mem_univ x)).trans hm_max_ge))]
      rw [dyadicIntervalAvg_def]
      simp [hzero]
  -- For each `m` and `J ∈ ℳ m`, define the atom cluster `atomSet m J`.
  let atomSet : ℤ → DyadicInterval → Finset DyadicInterval := fun m J ↦
    Fpos.filter fun I ↦ layerOf I = m ∧ J.contains I
  -- Exact partition of `Fpos` into disjoint clusters `atomSet m J` (`m ∈ Ico`, `J ∈ ℳ m`).
  have hpart : ∀ θ : ℝ,
      ∑ I ∈ Fpos, waveletPoly N I (unitCircle θ) • c I =
        ∑ m ∈ Finset.Ico m_min m_max, ∑ J ∈ ℳ m,
          ∑ I ∈ atomSet m J, waveletPoly N I (unitCircle θ) • c I := by
    intro θ
    have hdisj_m : ∀ m ∈ Finset.Ico m_min m_max,
        ∑ I ∈ Fpos.filter (fun I ↦ layerOf I = m), waveletPoly N I (unitCircle θ) • c I =
          ∑ J ∈ ℳ m, ∑ I ∈ atomSet m J, waveletPoly N I (unitCircle θ) • c I := by
      intro m _
      have hunion : Fpos.filter (fun I ↦ layerOf I = m) = (ℳ m).biUnion (atomSet m) := by
        ext I
        simp only [mem_filter, mem_biUnion, atomSet]
        constructor
        · rintro ⟨hI, rfl⟩
          obtain ⟨_, havg, _⟩ := hlayer_mem I hI
          obtain ⟨J, ⟨hJM, hJI⟩, _⟩ := (maximalHalf_props (hindΩ_nn (layerOf I))).2.2.1 I
            (hFL I (mem_filter.mp hI).1) havg
          exact ⟨J, hJM, hI, rfl, hJI⟩
        · rintro ⟨J, _, hI, hm, _⟩; exact ⟨hI, hm⟩
      have hpair : Set.PairwiseDisjoint (ℳ m : Set DyadicInterval) (atomSet m) := by
        intro J₁ hJ₁ J₂ hJ₂ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]; intro I hI₁ hI₂
        have hI : I ∈ Fpos := (mem_filter.mp hI₁).1
        have hm1 : layerOf I = m := (mem_filter.mp hI₁).2.1
        have hIL : I.level ≤ L := hFL I (mem_filter.mp hI).1
        have havg : (1 / 2 : ℝ) < dyadicIntervalAvg I (indΩ m) := hm1 ▸ (hlayer_mem I hI).2.1
        obtain ⟨J, _, huniq⟩ := (maximalHalf_props (hindΩ_nn m)).2.2.1 I hIL havg
        exact hne ((huniq J₁ ⟨hJ₁, (mem_filter.mp hI₁).2.2⟩).trans
          (huniq J₂ ⟨hJ₂, (mem_filter.mp hI₂).2.2⟩).symm)
      rw [hunion, Finset.sum_biUnion hpair]
    have houter : Fpos =
        (Finset.Ico m_min m_max).biUnion (fun m ↦ Fpos.filter (fun I ↦ layerOf I = m)) := by
      ext I; simp only [mem_biUnion, mem_filter]
      exact ⟨fun hI ↦ ⟨layerOf I, (hlayer_mem I hI).1, hI, rfl⟩, fun ⟨_, _, hI, _⟩ ↦ hI⟩
    have hpair_m : Set.PairwiseDisjoint (Finset.Ico m_min m_max : Set ℤ)
        (fun m ↦ Fpos.filter fun I ↦ layerOf I = m) := by
      intro m₁ _ m₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]; intro I h1 h2
      exact hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
    conv_lhs => rw [houter, Finset.sum_biUnion hpair_m]
    exact sum_congr rfl hdisj_m
  -- Atom integral bound for fixed `m ∈ Ico m_min m_max` and `J ∈ ℳ m`.
  have hatom : ∀ m ∈ Finset.Ico m_min m_max, ∀ J ∈ ℳ m,
      ∫ θ in (0 : ℝ)..1,
          vecNorm (∑ I ∈ atomSet m J, waveletPoly N I (unitCircle θ) • c I) ^ p ≤
        C_atom * ((2 : ℝ) ^ m) ^ p * J.len := by
    intro m _ J hJM
    have hJL : J.level ≤ L := (maximalHalf_props (hindΩ_nn m)).1 J hJM |>.1
    -- Sub-claim A: for each `I ∈ atomSet m J`, `vecNorm (c I) ≤ 2^(m+1) * sqrt (I.len)`.
    have hc_le : ∀ I ∈ atomSet m J, vecNorm (c I) ≤ (2 : ℝ) ^ (m + 1) * Real.sqrt I.len := by
      intro I hIA
      have hI : I ∈ Fpos := (mem_filter.mp hIA).1
      have hmI : layerOf I = m := (mem_filter.mp hIA).2.1
      have hIL : I.level ≤ L := hFL I (mem_filter.mp hI).1
      have havg1 : dyadicIntervalAvg I (indΩ (m + 1)) ≤ 1 / 2 := hmI ▸ (hlayer_mem I hI).2.2
      have hex : ∃ x : Fin (2 ^ L), I.memGrid x ∧ S x ≤ (2 : ℝ) ^ (m + 1) := by
        by_contra hnot; push Not at hnot
        have hall : ∀ x ∈ univ.filter (fun x : Fin (2 ^ L) ↦ I.memGrid x), indΩ (m + 1) x = 1 := by
          intro x hx; dsimp only [indΩ]; rw [ite_eq_left (hnot x (mem_filter.mp hx).2)]
        rw [dyadicIntervalAvg_def, Finset.sum_congr rfl hall, Finset.sum_const, nsmul_eq_mul,
          mul_one, DyadicInterval.card_filter_memGrid_real I hIL,
          inv_mul_cancel₀ I.len_pos.ne'] at havg1
        linarith
      obtain ⟨x, hxI, hxS⟩ := hex
      have h1 := (hI_le_S I hI x hxI).trans hxS
      exact (div_le_iff₀ (Real.sqrt_pos.mpr I.len_pos)).mp h1
    -- Sub-claim B: `$L^2$` energy bound `∑ vecNorm (c I)^2 ≤ 8 * ((2:ℝ)^m)^2 * J.len`.
    have hL2 : ∑ I ∈ atomSet m J, vecNorm (c I) ^ 2 ≤ 8 * ((2 : ℝ) ^ m) ^ 2 * J.len := by
      let compSet : Finset (Fin (2 ^ L)) :=
        (univ.filter fun x : Fin (2 ^ L) ↦ J.memGrid x).filter fun x ↦ S x ≤ (2 : ℝ) ^ (m + 1)
      have hhalf : ∀ I ∈ atomSet m J,
          (1 / 2 : ℝ) * I.len ≤
            ((2 : ℝ) ^ L)⁻¹ * ∑ x ∈ compSet, if I.memGrid x then (1 : ℝ) else 0 := by
        intro I hIA
        have hI : I ∈ Fpos := (mem_filter.mp hIA).1
        have hmI : layerOf I = m := (mem_filter.mp hIA).2.1
        have hJI : J.contains I := (mem_filter.mp hIA).2.2
        have hIL : I.level ≤ L := hFL I (mem_filter.mp hI).1
        have havg1 : dyadicIntervalAvg I (indΩ (m + 1)) ≤ 1 / 2 := hmI ▸ (hlayer_mem I hI).2.2
        rw [dyadicIntervalAvg_def, inv_mul_eq_div, div_le_iff₀ I.len_pos] at havg1
        have hsum_split :
            ∑ x ∈ univ.filter (fun x : Fin (2 ^ L) ↦ I.memGrid x), (1 : ℝ) =
              (∑ x ∈ univ.filter (fun x : Fin (2 ^ L) ↦ I.memGrid x), indΩ (m + 1) x) +
              (∑ x ∈ compSet, if I.memGrid x then (1 : ℝ) else 0) := by
          have hsub : ∑ x ∈ compSet, (if I.memGrid x then (1 : ℝ) else 0) =
              ∑ x ∈ univ.filter (fun x : Fin (2 ^ L) ↦ I.memGrid x),
                (1 - indΩ (m + 1) x) := by
            rw [← Finset.sum_filter]
            have heq_set : compSet.filter (fun x ↦ I.memGrid x) =
                (univ.filter (fun x : Fin (2 ^ L) ↦ I.memGrid x)).filter
                  (fun x ↦ S x ≤ (2 : ℝ) ^ (m + 1)) := by
              ext x; simp only [compSet, mem_filter, mem_univ, true_and]
              exact ⟨fun ⟨⟨_, hs⟩, hi⟩ ↦ ⟨hi, hs⟩,
                fun ⟨hi, hs⟩ ↦ ⟨⟨DyadicInterval.memGrid_of_contains hJI hi, hs⟩, hi⟩⟩
            rw [heq_set, Finset.sum_filter]
            refine sum_congr rfl fun x _ ↦ ?_
            dsimp only [indΩ]; split_ifs <;> linarith
          rw [hsub, ← Finset.sum_add_distrib]
          refine sum_congr rfl fun x _ ↦ by ring
        have hcardI : ((2 : ℝ) ^ L)⁻¹ *
            ∑ x ∈ univ.filter (fun x : Fin (2 ^ L) ↦ I.memGrid x), (1 : ℝ) = I.len := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_one,
            DyadicInterval.card_filter_memGrid_real I hIL]
        have hmul := congrArg (((2 : ℝ) ^ L)⁻¹ * ·) hsum_split
        rw [hcardI, mul_add] at hmul
        linarith
      have h1 : (1 / 2 : ℝ) * ∑ I ∈ atomSet m J, vecNorm (c I) ^ 2 ≤
          ((2 : ℝ) ^ L)⁻¹ * ∑ x ∈ compSet, (S x) ^ 2 := by
        calc (1 / 2 : ℝ) * ∑ I ∈ atomSet m J, vecNorm (c I) ^ 2
            = ∑ I ∈ atomSet m J, (vecNorm (c I) ^ 2 * I.len⁻¹) * ((1 / 2 : ℝ) * I.len) := by
              rw [Finset.mul_sum]
              refine sum_congr rfl fun I _ ↦ ?_
              have := I.len_pos.ne'; field_simp
          _ ≤ ∑ I ∈ atomSet m J, (vecNorm (c I) ^ 2 * I.len⁻¹) *
                (((2 : ℝ) ^ L)⁻¹ * ∑ x ∈ compSet, if I.memGrid x then (1 : ℝ) else 0) :=
              sum_le_sum fun I hI ↦ mul_le_mul_of_nonneg_left (hhalf I hI)
                (mul_nonneg (sq_nonneg _) (inv_nonneg.mpr I.len_nonneg))
          _ = ((2 : ℝ) ^ L)⁻¹ * ∑ x ∈ compSet,
                ∑ I ∈ atomSet m J, if I.memGrid x then vecNorm (c I) ^ 2 * I.len⁻¹ else 0 := by
              rw [Finset.mul_sum]
              have hrew : ∀ I ∈ atomSet m J,
                  (vecNorm (c I) ^ 2 * I.len⁻¹) *
                    (((2 : ℝ) ^ L)⁻¹ * ∑ x ∈ compSet, if I.memGrid x then (1 : ℝ) else 0) =
                  ∑ x ∈ compSet, ((2 : ℝ) ^ L)⁻¹ *
                    (if I.memGrid x then vecNorm (c I) ^ 2 * I.len⁻¹ else 0) := by
                intro I _; rw [Finset.mul_sum, Finset.mul_sum]
                refine sum_congr rfl fun x _ ↦ ?_; split_ifs <;> ring
              rw [sum_congr rfl hrew, Finset.sum_comm]
              refine sum_congr rfl fun x _ ↦ by rw [← Finset.mul_sum]
          _ ≤ ((2 : ℝ) ^ L)⁻¹ * ∑ x ∈ compSet, (S x) ^ 2 := by
              refine mul_le_mul_of_nonneg_left (sum_le_sum fun x _ ↦ ?_) (by positivity)
              rw [hS_sq x]; unfold dyadicSq1D
              exact sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun I _ _ ↦ by
                split_ifs
                · exact mul_nonneg (sq_nonneg _) (inv_nonneg.mpr I.len_nonneg)
                · exact le_rfl
      have h2 : ((2 : ℝ) ^ L)⁻¹ * ∑ x ∈ compSet, (S x) ^ 2 ≤ 4 * ((2 : ℝ) ^ m) ^ 2 * J.len := by
        have hcomp_le : ∑ x ∈ compSet, (S x) ^ 2 ≤
            ∑ x ∈ univ.filter (fun x : Fin (2 ^ L) ↦ J.memGrid x), ((2 : ℝ) ^ (m + 1)) ^ 2 := by
          refine (sum_le_sum fun x hx ↦ pow_le_pow_left₀ (hS_nn x) (mem_filter.mp hx).2 2).trans ?_
          exact sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ sq_nonneg _
        have hcardJ : ((2 : ℝ) ^ L)⁻¹ *
            ∑ x ∈ univ.filter (fun x : Fin (2 ^ L) ↦ J.memGrid x), ((2 : ℝ) ^ (m + 1)) ^ 2 =
            4 * ((2 : ℝ) ^ m) ^ 2 * J.len := by
          rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc,
            DyadicInterval.card_filter_memGrid_real J hJL,
            zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]
          ring
        calc ((2 : ℝ) ^ L)⁻¹ * ∑ x ∈ compSet, (S x) ^ 2
            ≤ ((2 : ℝ) ^ L)⁻¹ *
                ∑ x ∈ univ.filter (fun x : Fin (2 ^ L) ↦ J.memGrid x), ((2 : ℝ) ^ (m + 1)) ^ 2 :=
              mul_le_mul_of_nonneg_left hcomp_le (by positivity)
          _ = 4 * ((2 : ℝ) ^ m) ^ 2 * J.len := hcardJ
      linarith
    -- Split `[0, 1]` into the 2-packet dilate `U_J` and its complement `U_Jᶜ`.
    let A : ℝ → Fin M → ℂ := fun θ ↦ ∑ I ∈ atomSet m J, waveletPoly N I (unitCircle θ) • c I
    have hA_cont : Continuous fun θ : ℝ ↦ vecNorm (A θ) ^ p := by
      refine (continuous_vecNorm fun k ↦ ?_).rpow_const fun _ ↦ Or.inr hp0.le
      have : (fun θ : ℝ ↦ A θ k) = fun θ ↦ ∑ I ∈ atomSet m J,
          waveletPoly N I (unitCircle θ) * c I k := by
        ext θ; simp [A, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [this]
      exact continuous_finsetSum _ fun I _ ↦
        ((continuous_waveletPoly N I).comp continuous_unitCircle).mul continuous_const
    let U : Set ℝ := {θ : ℝ | torusDist θ (halfCenter J) ≤ J.len} ∪
      {θ : ℝ | torusDist θ (1 - halfCenter J) ≤ J.len}
    have hU_closed : IsClosed U :=
      (isClosed_le (continuous_torusDist.comp (continuous_id.prodMk continuous_const))
        continuous_const).union
      (isClosed_le (continuous_torusDist.comp (continuous_id.prodMk continuous_const))
        continuous_const)
    have hU_meas : MeasurableSet U := hU_closed.measurableSet
    have hA_int_U : IntervalIntegrable (Set.indicator U fun θ ↦ vecNorm (A θ) ^ p) volume 0 1 := by
      have hcomp : IsCompact (Set.Icc (0 : ℝ) 1) := isCompact_Icc
      obtain ⟨B, hB⟩ := hcomp.exists_bound_of_continuousOn hA_cont.continuousOn
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
      refine (integrableOn_const (C := max B 0) (by simp)).mono'
        (hA_cont.measurable.indicator hU_meas).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ
      by_cases hmem : θ ∈ U
      · rw [Set.indicator_of_mem hmem]
        exact (hB θ (Set.Ioc_subset_Icc_self hθ)).trans (le_max_left _ _)
      · rw [Set.indicator_of_notMem hmem, norm_zero]; exact le_max_right _ _
    have hA_int_Uc :
        IntervalIntegrable (Set.indicator Uᶜ fun θ ↦ vecNorm (A θ) ^ p) volume 0 1 := by
      have hcomp : IsCompact (Set.Icc (0 : ℝ) 1) := isCompact_Icc
      obtain ⟨B, hB⟩ := hcomp.exists_bound_of_continuousOn hA_cont.continuousOn
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
      refine (integrableOn_const (C := max B 0) (by simp)).mono'
        (hA_cont.measurable.indicator hU_meas.compl).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ
      by_cases hmem : θ ∈ Uᶜ
      · rw [Set.indicator_of_mem hmem]
        exact (hB θ (Set.Ioc_subset_Icc_self hθ)).trans (le_max_left _ _)
      · rw [Set.indicator_of_notMem hmem, norm_zero]; exact le_max_right _ _
    have hsplit_int : ∫ θ in (0 : ℝ)..1, vecNorm (A θ) ^ p =
        (∫ θ in (0 : ℝ)..1, Set.indicator U (fun θ ↦ vecNorm (A θ) ^ p) θ) +
        (∫ θ in (0 : ℝ)..1, Set.indicator Uᶜ (fun θ ↦ vecNorm (A θ) ^ p) θ) := by
      rw [← intervalIntegral.integral_add hA_int_U hA_int_Uc]
      refine intervalIntegral.integral_congr fun θ _ ↦ ?_
      by_cases hmem : θ ∈ U
      · simp [Set.indicator_of_mem hmem, Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hmem)]
      · simp [Set.indicator_of_notMem hmem, Set.indicator_of_mem (Set.mem_compl hmem)]
    -- Part 1: Inside `U`, apply weighted AM–GM with weights `p / 2` and `(2 - p) / 2`.
    have hIn : ∫ θ in (0 : ℝ)..1, Set.indicator U (fun θ ↦ vecNorm (A θ) ^ p) θ ≤
        8 * ((2 : ℝ) ^ m) ^ p * J.len := by
      set t : ℝ := (2 : ℝ) ^ m
      have ht_pos : 0 < t := zpow_pos two_pos m
      let rhsU : ℝ → ℝ := fun θ ↦
        (p / 2) * t ^ (p - 2) * vecNorm (A θ) ^ 2 +
          ((2 - p) / 2) * t ^ p *
            (Set.indicator {θ : ℝ | torusDist θ (halfCenter J) ≤ J.len} (fun _ ↦ (1 : ℝ)) θ +
             Set.indicator {θ : ℝ | torusDist θ (1 - halfCenter J) ≤ J.len} (fun _ ↦ (1 : ℝ)) θ)
      have hind1_int : IntervalIntegrable
          (Set.indicator {θ : ℝ | torusDist θ (halfCenter J) ≤ J.len} (fun _ ↦ (1 : ℝ)))
          volume 0 1 :=
        intervalIntegrable_of_measurable_bounded
          (measurable_const.indicator
            (isClosed_le (continuous_torusDist.comp (continuous_id.prodMk continuous_const))
              continuous_const).measurableSet)
          (B := 1)
          (fun θ ↦ by
            by_cases h : torusDist θ (halfCenter J) ≤ J.len
            · rw [Set.indicator_of_mem h]; norm_num
            · rw [Set.indicator_of_notMem h]; norm_num) 0 1
      have hind2_int : IntervalIntegrable
          (Set.indicator {θ : ℝ | torusDist θ (1 - halfCenter J) ≤ J.len} (fun _ ↦ (1 : ℝ)))
          volume 0 1 :=
        intervalIntegrable_of_measurable_bounded
          (measurable_const.indicator
            (isClosed_le (continuous_torusDist.comp (continuous_id.prodMk continuous_const))
              continuous_const).measurableSet)
          (B := 1)
          (fun θ ↦ by
            by_cases h : torusDist θ (1 - halfCenter J) ≤ J.len
            · rw [Set.indicator_of_mem h]; norm_num
            · rw [Set.indicator_of_notMem h]; norm_num) 0 1
      have hA2_cont : Continuous fun θ : ℝ ↦ vecNorm (A θ) ^ 2 := by
        refine (continuous_vecNorm fun k ↦ ?_).pow 2
        have : (fun θ : ℝ ↦ A θ k) = fun θ ↦ ∑ I ∈ atomSet m J,
            waveletPoly N I (unitCircle θ) * c I k := by
          ext θ; simp [A, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        rw [this]
        exact continuous_finsetSum _ fun I _ ↦
          ((continuous_waveletPoly N I).comp continuous_unitCircle).mul continuous_const
      have hrhsU_int : IntervalIntegrable rhsU volume 0 1 :=
        ((hA2_cont.intervalIntegrable 0 1).const_mul ((p / 2) * t ^ (p - 2))).add
          ((hind1_int.add hind2_int).const_mul (((2 - p) / 2) * t ^ p))
      have hpt_U : ∀ θ : ℝ, Set.indicator U (fun θ ↦ vecNorm (A θ) ^ p) θ ≤ rhsU θ := by
        intro θ
        by_cases hmem : θ ∈ U
        · rw [Set.indicator_of_mem hmem]
          have hamgm := Real.geom_mean_le_arith_mean2_weighted
            (w₁ := p / 2) (w₂ := (2 - p) / 2) (p₁ := vecNorm (A θ) ^ 2 / t ^ 2) (p₂ := 1)
            (by positivity) (by linarith) (div_nonneg (sq_nonneg _) (sq_nonneg _)) zero_le_one
            (by ring)
          have hlhs : (vecNorm (A θ) ^ 2 / t ^ 2) ^ (p / 2) * (1 : ℝ) ^ ((2 - p) / 2) * t ^ p =
              vecNorm (A θ) ^ p := by
            rw [Real.one_rpow, mul_one, Real.div_rpow (sq_nonneg _) (sq_nonneg _),
              ← Real.rpow_natCast (vecNorm (A θ)) 2, ← Real.rpow_natCast t 2,
              ← Real.rpow_mul (vecNorm_nonneg _), ← Real.rpow_mul ht_pos.le]
            have h2p : ((2 : ℕ) : ℝ) * (p / 2) = p := by push_cast; ring
            rw [h2p, div_mul_cancel₀ _ (Real.rpow_pos_of_pos ht_pos p).ne']
          have hmul := mul_le_mul_of_nonneg_right hamgm (Real.rpow_nonneg ht_pos.le p)
          rw [hlhs, add_mul] at hmul
          have hterm1 : p / 2 * (vecNorm (A θ) ^ 2 / t ^ 2) * t ^ p =
              (p / 2) * t ^ (p - 2) * vecNorm (A θ) ^ 2 := by
            have ht2 : t ^ (p - 2) = t ^ p / t ^ 2 := by
              rw [Real.rpow_sub ht_pos, Real.rpow_two]
            rw [ht2]; ring
          have hind_ge1 : (1 : ℝ) ≤
              Set.indicator {θ : ℝ | torusDist θ (halfCenter J) ≤ J.len} (fun _ ↦ (1 : ℝ)) θ +
              Set.indicator {θ : ℝ | torusDist θ (1 - halfCenter J) ≤ J.len}
                (fun _ ↦ (1 : ℝ)) θ := by
            rcases hmem with h1 | h2
            · rw [Set.indicator_of_mem h1]
              linarith [Set.indicator_nonneg (s := {θ : ℝ | torusDist θ (1 - halfCenter J) ≤ J.len})
                (f := fun _ ↦ (1 : ℝ)) (fun _ _ ↦ zero_le_one) θ]
            · rw [Set.indicator_of_mem h2]
              linarith [Set.indicator_nonneg (s := {θ : ℝ | torusDist θ (halfCenter J) ≤ J.len})
                (f := fun _ ↦ (1 : ℝ)) (fun _ _ ↦ zero_le_one) θ]
          dsimp only [rhsU]
          rw [hterm1, mul_one] at hmul
          have hterm2 : (2 - p) / 2 * t ^ p ≤ (2 - p) / 2 * t ^ p *
              (Set.indicator {θ : ℝ | torusDist θ (halfCenter J) ≤ J.len} (fun _ ↦ (1 : ℝ)) θ +
               Set.indicator {θ : ℝ | torusDist θ (1 - halfCenter J) ≤ J.len}
                 (fun _ ↦ (1 : ℝ)) θ) :=
            le_mul_of_one_le_right
              (mul_nonneg (by linarith) (Real.rpow_nonneg ht_pos.le p)) hind_ge1
          linarith
        · rw [Set.indicator_of_notMem hmem]
          dsimp only [rhsU]
          have h1 : 0 ≤ (p / 2) * t ^ (p - 2) * vecNorm (A θ) ^ 2 :=
            mul_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg ht_pos.le _)) (sq_nonneg _)
          have h2 : 0 ≤ ((2 - p) / 2) * t ^ p *
              (Set.indicator {θ : ℝ | torusDist θ (halfCenter J) ≤ J.len} (fun _ ↦ (1 : ℝ)) θ +
               Set.indicator {θ : ℝ | torusDist θ (1 - halfCenter J) ≤ J.len}
                 (fun _ ↦ (1 : ℝ)) θ) :=
            mul_nonneg (mul_nonneg (by linarith) (Real.rpow_nonneg ht_pos.le _))
              (add_nonneg (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) θ)
                (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) θ))
          linarith
      have hmono :=
        intervalIntegral.integral_mono_on zero_le_one hA_int_U hrhsU_int fun θ _ ↦ hpt_U θ
      dsimp only [rhsU] at hmono
      rw [intervalIntegral.integral_add
            ((hA2_cont.intervalIntegrable 0 1).const_mul ((p / 2) * t ^ (p - 2)))
            ((hind1_int.add hind2_int).const_mul (((2 - p) / 2) * t ^ p)),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_add hind1_int hind2_int] at hmono
      have horth : ∫ θ in (0 : ℝ)..1, vecNorm (A θ) ^ 2 = ∑ I ∈ atomSet m J, vecNorm (c I) ^ 2 :=
        integral_vecNorm_wavelet_sq N (atomSet m J) c
      rw [horth] at hmono
      have ht_cancel : t ^ (p - 2) * t ^ 2 = t ^ p := by
        rw [← Real.rpow_natCast t 2, ← Real.rpow_add ht_pos]; congr 1; push_cast; ring
      have hpart1 : (p / 2) * t ^ (p - 2) * ∑ I ∈ atomSet m J, vecNorm (c I) ^ 2 ≤
          4 * p * t ^ p * J.len := by
        calc (p / 2) * t ^ (p - 2) * ∑ I ∈ atomSet m J, vecNorm (c I) ^ 2
            ≤ (p / 2) * t ^ (p - 2) * (8 * t ^ 2 * J.len) :=
              mul_le_mul_of_nonneg_left hL2
                (mul_nonneg (by positivity) (Real.rpow_nonneg ht_pos.le _))
          _ = 4 * p * (t ^ (p - 2) * t ^ 2) * J.len := by ring
          _ = 4 * p * t ^ p * J.len := by rw [ht_cancel]
      have hpart2 : ((2 - p) / 2) * t ^ p *
            ((∫ θ in (0 : ℝ)..1,
                Set.indicator {θ : ℝ | torusDist θ (halfCenter J) ≤ J.len} (fun _ ↦ (1 : ℝ)) θ) +
             (∫ θ in (0 : ℝ)..1,
                Set.indicator {θ : ℝ | torusDist θ (1 - halfCenter J) ≤ J.len}
                  (fun _ ↦ (1 : ℝ)) θ)) ≤
          2 * (2 - p) * t ^ p * J.len := by
        have hb1 := integral_indicator_torusDist_le J.len_nonneg (halfCenter J)
        have hb2 := integral_indicator_torusDist_le J.len_nonneg (1 - halfCenter J)
        calc ((2 - p) / 2) * t ^ p *
              ((∫ θ in (0 : ℝ)..1,
                  Set.indicator {θ : ℝ | torusDist θ (halfCenter J) ≤ J.len} (fun _ ↦ (1 : ℝ)) θ) +
               (∫ θ in (0 : ℝ)..1,
                  Set.indicator {θ : ℝ | torusDist θ (1 - halfCenter J) ≤ J.len}
                    (fun _ ↦ (1 : ℝ)) θ))
            ≤ ((2 - p) / 2) * t ^ p * (4 * J.len) :=
              mul_le_mul_of_nonneg_left (by linarith [hb1, hb2])
                (mul_nonneg (by linarith) (Real.rpow_nonneg ht_pos.le _))
          _ = 2 * (2 - p) * t ^ p * J.len := by ring
      have hcoef8 : 4 * p * t ^ p * J.len + 2 * (2 - p) * t ^ p * J.len ≤ 8 * t ^ p * J.len := by
        have hnn : 0 ≤ t ^ p * J.len := mul_nonneg (Real.rpow_nonneg ht_pos.le _) J.len_nonneg
        nlinarith
      linarith
    -- Part 2: Outside `U`, apply `p`-power subadditivity + `exists_wavelet_decay N`.
    have hOut : ∫ θ in (0 : ℝ)..1, Set.indicator Uᶜ (fun θ ↦ vecNorm (A θ) ^ p) θ ≤
        8 * Cw ^ p * (2 : ℝ) ^ p * (2 / (α - 1)) * (2 : ℝ) ^ (α - 1) *
          ((2 : ℝ) ^ m) ^ p * J.len := by
      let termFn : DyadicInterval → ℝ → ℝ := fun I θ ↦
        Cw ^ p * (2 ^ I.level : ℝ) ^ (p / 2) * vecNorm (c I) ^ p *
          (Set.indicator {θ : ℝ | J.len / 2 < torusDist θ (halfCenter I)}
              (fun θ ↦ (1 + (2 ^ I.level : ℝ) * torusDist θ (halfCenter I)) ^ (-α)) θ +
           Set.indicator {θ : ℝ | J.len / 2 < torusDist θ (1 - halfCenter I)}
              (fun θ ↦ (1 + (2 ^ I.level : ℝ) * torusDist θ (1 - halfCenter I)) ^ (-α)) θ)
      have hterm_int : ∀ I ∈ atomSet m J, IntervalIntegrable (termFn I) volume 0 1 := fun I _ ↦ by
        have hmk : ∀ center : ℝ, IntervalIntegrable
            (Set.indicator {θ : ℝ | J.len / 2 < torusDist θ center}
              (fun θ ↦ (1 + (2 ^ I.level : ℝ) * torusDist θ center) ^ (-α))) volume 0 1 := by
          intro center
          have htd : Continuous fun θ : ℝ ↦ torusDist θ center :=
            continuous_torusDist.comp (continuous_id.prodMk continuous_const)
          have hcont : Continuous fun θ : ℝ ↦ (1 + (2 ^ I.level : ℝ) * torusDist θ center) ^ (-α) :=
            (continuous_const.add (continuous_const.mul htd)).rpow_const fun θ ↦
              Or.inl (ne_of_gt (by
                change (0 : ℝ) < 1 + (2 ^ I.level : ℝ) * torusDist θ center
                have hmul_nn : 0 ≤ (2 ^ I.level : ℝ) * torusDist θ center :=
                  mul_nonneg (by positivity) (torusDist_nonneg θ center)
                linarith))
          refine intervalIntegrable_of_measurable_bounded
            (hcont.measurable.indicator (isOpen_lt continuous_const htd).measurableSet)
            (B := 1) (fun θ ↦ ?_) 0 1
          by_cases hmem : J.len / 2 < torusDist θ center
          · rw [Set.indicator_of_mem hmem]
            have hge1 : 1 ≤ 1 + (2 ^ I.level : ℝ) * torusDist θ center := by
              have hmul_nn : 0 ≤ (2 ^ I.level : ℝ) * torusDist θ center :=
                mul_nonneg (by positivity) (torusDist_nonneg θ center)
              linarith
            rw [abs_of_nonneg (Real.rpow_nonneg (by linarith) _)]
            exact Real.rpow_le_one_of_one_le_of_nonpos hge1 (by linarith)
          · rw [Set.indicator_of_notMem hmem, abs_zero]; norm_num
        exact ((hmk (halfCenter I)).add (hmk (1 - halfCenter I))).const_mul _
      have hpt_Uc : ∀ θ : ℝ,
          Set.indicator Uᶜ (fun θ ↦ vecNorm (A θ) ^ p) θ ≤ ∑ I ∈ atomSet m J, termFn I θ := by
        intro θ
        by_cases hmem : θ ∈ Uᶜ
        · rw [Set.indicator_of_mem hmem]
          have hnotU : θ ∉ U := hmem
          have hfar1 : J.len < torusDist θ (halfCenter J) := by
            by_contra hle; push Not at hle; exact hnotU (Or.inl hle)
          have hfar2 : J.len < torusDist θ (1 - halfCenter J) := by
            by_contra hle; push Not at hle; exact hnotU (Or.inr hle)
          refine (vecNorm_sum_rpow_le hp0 hp1.le (atomSet m J)
            (fun I ↦ waveletPoly N I (unitCircle θ) • c I)).trans (sum_le_sum fun I hIA ↦ ?_)
          have hJI : J.contains I := (mem_filter.mp hIA).2.2
          have hdist := torusDist_halfCenter_le_of_contains hJI
          have hI_far1 : J.len / 2 < torusDist θ (halfCenter I) := by
            have htri := torusDist_triangle θ (halfCenter I) (halfCenter J)
            linarith [hdist.1, J.len_pos]
          have hI_far2 : J.len / 2 < torusDist θ (1 - halfCenter I) := by
            have htri := torusDist_triangle θ (1 - halfCenter I) (1 - halfCenter J)
            linarith [hdist.2, J.len_pos]
          rw [vecNorm_smul, Real.mul_rpow (norm_nonneg _) (vecNorm_nonneg _)]
          have hwp : waveletPoly N I (unitCircle θ) = waveletPos N I θ + waveletNeg N I θ :=
            waveletPoly_eq_pos_add_neg N I θ
          have hnorm_p : ‖waveletPoly N I (unitCircle θ)‖ ^ p ≤
              ‖waveletNeg N I θ‖ ^ p + ‖waveletPos N I θ‖ ^ p := by
            rw [hwp]
            have h1 := Real.rpow_le_rpow (norm_nonneg _)
              (norm_add_le (waveletPos N I θ) (waveletNeg N I θ)) hp0.le
            have h2 := Real.rpow_add_le_add_rpow (norm_nonneg (waveletPos N I θ))
              (norm_nonneg (waveletNeg N I θ)) hp0.le hp1.le
            linarith
          obtain ⟨hdNeg, hdPos⟩ := hCw I θ
          have hpowNeg : ‖waveletNeg N I θ‖ ^ p ≤
              Cw ^ p * (2 ^ I.level : ℝ) ^ (p / 2) *
                (1 + (2 ^ I.level : ℝ) * torusDist θ (halfCenter I)) ^ (-α) := by
            have hbase_pos : 0 < 1 + (2 ^ I.level : ℝ) * torusDist θ (halfCenter I) := by
              linarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 2 ^ I.level)
                (torusDist_nonneg θ (halfCenter I))]
            have h1 := Real.rpow_le_rpow (norm_nonneg _) hdNeg hp0.le
            rw [Real.mul_rpow (mul_nonneg hCw_pos.le (Real.rpow_nonneg (by positivity) _))
                  (Real.rpow_nonneg hbase_pos.le _),
              Real.mul_rpow hCw_pos.le (Real.rpow_nonneg (by positivity) _),
              ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 2 ^ I.level),
              ← Real.rpow_mul hbase_pos.le] at h1
            have he1 : (1 / 2 : ℝ) * p = p / 2 := by ring
            have he2 : -(N : ℝ) * p = -α := by dsimp only [α]; ring
            rwa [he1, he2] at h1
          have hpowPos : ‖waveletPos N I θ‖ ^ p ≤
              Cw ^ p * (2 ^ I.level : ℝ) ^ (p / 2) *
                (1 + (2 ^ I.level : ℝ) * torusDist θ (1 - halfCenter I)) ^ (-α) := by
            have hbase_pos : 0 < 1 + (2 ^ I.level : ℝ) * torusDist θ (1 - halfCenter I) := by
              linarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 2 ^ I.level)
                (torusDist_nonneg θ (1 - halfCenter I))]
            have h1 := Real.rpow_le_rpow (norm_nonneg _) hdPos hp0.le
            rw [Real.mul_rpow (mul_nonneg hCw_pos.le (Real.rpow_nonneg (by positivity) _))
                  (Real.rpow_nonneg hbase_pos.le _),
              Real.mul_rpow hCw_pos.le (Real.rpow_nonneg (by positivity) _),
              ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 2 ^ I.level),
              ← Real.rpow_mul hbase_pos.le] at h1
            have he1 : (1 / 2 : ℝ) * p = p / 2 := by ring
            have he2 : -(N : ℝ) * p = -α := by dsimp only [α]; ring
            rwa [he1, he2] at h1
          dsimp only [termFn]
          rw [Set.indicator_of_mem hI_far1, Set.indicator_of_mem hI_far2]
          have hcomb : ‖waveletPoly N I (unitCircle θ)‖ ^ p ≤
              Cw ^ p * (2 ^ I.level : ℝ) ^ (p / 2) *
                ((1 + (2 ^ I.level : ℝ) * torusDist θ (halfCenter I)) ^ (-α) +
                 (1 + (2 ^ I.level : ℝ) * torusDist θ (1 - halfCenter I)) ^ (-α)) := by
            linarith [hnorm_p, hpowNeg, hpowPos]
          calc ‖waveletPoly N I (unitCircle θ)‖ ^ p * vecNorm (c I) ^ p
              ≤ Cw ^ p * (2 ^ I.level : ℝ) ^ (p / 2) *
                  ((1 + (2 ^ I.level : ℝ) * torusDist θ (halfCenter I)) ^ (-α) +
                   (1 + (2 ^ I.level : ℝ) * torusDist θ (1 - halfCenter I)) ^ (-α)) *
                  vecNorm (c I) ^ p :=
                mul_le_mul_of_nonneg_right hcomb (Real.rpow_nonneg (vecNorm_nonneg _) _)
            _ = _ := by ring
        · rw [Set.indicator_of_notMem hmem]
          refine sum_nonneg fun I _ ↦ mul_nonneg
            (mul_nonneg (mul_nonneg (Real.rpow_nonneg hCw_pos.le _)
              (Real.rpow_nonneg (by positivity) _)) (Real.rpow_nonneg (vecNorm_nonneg _) _))
            (add_nonneg
              (Set.indicator_nonneg (fun ψ _ ↦ Real.rpow_nonneg (by
                have hnn : 0 ≤ (2 ^ I.level : ℝ) * torusDist ψ (halfCenter I) :=
                  mul_nonneg (by positivity) (torusDist_nonneg ψ (halfCenter I))
                linarith) _) _)
              (Set.indicator_nonneg (fun ψ _ ↦ Real.rpow_nonneg (by
                have hnn : 0 ≤ (2 ^ I.level : ℝ) * torusDist ψ (1 - halfCenter I) :=
                  mul_nonneg (by positivity) (torusDist_nonneg ψ (1 - halfCenter I))
                linarith) _) _))
      have hsum_int : IntervalIntegrable (fun θ ↦ ∑ I ∈ atomSet m J, termFn I θ) volume 0 1 := by
        convert IntervalIntegrable.sum (atomSet m J) hterm_int using 1
        ext θ; simp
      have hmono_out : ∫ θ in (0 : ℝ)..1, Set.indicator Uᶜ (fun θ ↦ vecNorm (A θ) ^ p) θ ≤
          ∑ I ∈ atomSet m J, ∫ θ in (0 : ℝ)..1, termFn I θ := by
        rw [← intervalIntegral.integral_finsetSum hterm_int]
        exact intervalIntegral.integral_mono_on zero_le_one hA_int_Uc hsum_int fun θ _ ↦ hpt_Uc θ
      have hterm_bd : ∀ I ∈ atomSet m J,
          ∫ θ in (0 : ℝ)..1, termFn I θ ≤
            4 * Cw ^ p * (2 : ℝ) ^ p * (2 / (α - 1)) * (2 : ℝ) ^ (α - 1) * ((2 : ℝ) ^ m) ^ p *
              (I.len * (I.len / J.len) ^ (α - 1)) := by
        intro I hIA
        dsimp only [termFn]
        have hmk_int : ∀ center : ℝ, IntervalIntegrable
            (Set.indicator {θ : ℝ | J.len / 2 < torusDist θ center}
              (fun θ ↦ (1 + (2 ^ I.level : ℝ) * torusDist θ center) ^ (-α))) volume 0 1 := by
          intro center
          have htd : Continuous fun θ : ℝ ↦ torusDist θ center :=
            continuous_torusDist.comp (continuous_id.prodMk continuous_const)
          have hcont : Continuous fun θ : ℝ ↦ (1 + (2 ^ I.level : ℝ) * torusDist θ center) ^ (-α) :=
            (continuous_const.add (continuous_const.mul htd)).rpow_const fun θ ↦
              Or.inl (ne_of_gt (by
                change (0 : ℝ) < 1 + (2 ^ I.level : ℝ) * torusDist θ center
                have hmul_nn : 0 ≤ (2 ^ I.level : ℝ) * torusDist θ center :=
                  mul_nonneg (by positivity) (torusDist_nonneg θ center)
                linarith))
          refine intervalIntegrable_of_measurable_bounded
            (hcont.measurable.indicator (isOpen_lt continuous_const htd).measurableSet)
            (B := 1) (fun θ ↦ ?_) 0 1
          by_cases hmem : J.len / 2 < torusDist θ center
          · rw [Set.indicator_of_mem hmem]
            have hge1 : 1 ≤ 1 + (2 ^ I.level : ℝ) * torusDist θ center := by
              have hmul_nn : 0 ≤ (2 ^ I.level : ℝ) * torusDist θ center :=
                mul_nonneg (by positivity) (torusDist_nonneg θ center)
              linarith
            rw [abs_of_nonneg (Real.rpow_nonneg (by linarith) _)]
            exact Real.rpow_le_one_of_one_le_of_nonpos hge1 (by linarith)
          · rw [Set.indicator_of_notMem hmem, abs_zero]; norm_num
        rw [intervalIntegral.integral_const_mul,
          intervalIntegral.integral_add (hmk_int _) (hmk_int _)]
        have hb1 := integral_indicator_torusDist_gt_decay (s := (2 ^ I.level : ℝ)) (by positivity)
          hα_gt1 (half_pos J.len_pos) (halfCenter I)
        have hb2 := integral_indicator_torusDist_gt_decay (s := (2 ^ I.level : ℝ)) (by positivity)
          hα_gt1 (half_pos J.len_pos) (1 - halfCenter I)
        have hcI_p : vecNorm (c I) ^ p ≤ (2 : ℝ) ^ p * ((2 : ℝ) ^ m) ^ p * I.len ^ (p / 2) := by
          have h1 := Real.rpow_le_rpow (vecNorm_nonneg _) (hc_le I hIA) hp0.le
          rw [Real.mul_rpow (zpow_pos two_pos _).le (Real.sqrt_nonneg _),
            zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one,
            Real.mul_rpow (zpow_pos two_pos m).le zero_le_two,
            Real.sqrt_eq_rpow, ← Real.rpow_mul I.len_nonneg] at h1
          have hhalf : (1 / 2 : ℝ) * p = p / 2 := by ring
          rw [hhalf] at h1; linarith
        have hlen_cancel : (2 ^ I.level : ℝ) ^ (p / 2) * I.len ^ (p / 2) = 1 := by
          rw [DyadicInterval.len_def, ← Real.mul_rpow (by positivity) (by positivity),
            mul_inv_cancel₀ (by positivity), Real.one_rpow]
        have hsr : ((2 ^ I.level : ℝ) * (J.len / 2)) ^ (1 - α) =
            (2 : ℝ) ^ (α - 1) * (I.len / J.len) ^ (α - 1) := by
          have hpos : 0 < (2 ^ I.level : ℝ) * (J.len / 2) :=
            mul_pos (by positivity) (half_pos J.len_pos)
          have hinv : ((2 ^ I.level : ℝ) * (J.len / 2))⁻¹ = 2 * (I.len / J.len) := by
            have hIlen : (2 ^ I.level : ℝ) * I.len = 1 := by
              rw [DyadicInterval.len_def]; exact mul_inv_cancel₀ (by positivity)
            field_simp [J.len_pos.ne']; linarith
          rw [show (1 - α : ℝ) = -(α - 1) by ring, Real.rpow_neg hpos.le, ← Real.inv_rpow hpos.le,
            hinv, Real.mul_rpow zero_le_two (div_nonneg I.len_nonneg J.len_nonneg)]
        have hpref_nn : 0 ≤ Cw ^ p * (2 ^ I.level : ℝ) ^ (p / 2) * vecNorm (c I) ^ p :=
          mul_nonneg (mul_nonneg (Real.rpow_nonneg hCw_pos.le _)
            (Real.rpow_nonneg (by positivity) _)) (Real.rpow_nonneg (vecNorm_nonneg _) _)
        have htail_nn : 0 ≤ 2 * ((2 / (α - 1)) * ((2 ^ I.level : ℝ)⁻¹ *
            ((2 ^ I.level : ℝ) * (J.len / 2)) ^ (1 - α))) := by
          have h1 : 0 < α - 1 := by linarith
          have hJpos := J.len_pos
          exact mul_nonneg zero_le_two (mul_nonneg (by positivity)
            (mul_nonneg (by positivity) (Real.rpow_nonneg (by positivity) _)))
        have htail_le :
            (∫ θ in (0 : ℝ)..1,
                Set.indicator {θ : ℝ | J.len / 2 < torusDist θ (halfCenter I)}
                  (fun θ ↦ (1 + (2 ^ I.level : ℝ) * torusDist θ (halfCenter I)) ^ (-α)) θ) +
            (∫ θ in (0 : ℝ)..1,
                Set.indicator {θ : ℝ | J.len / 2 < torusDist θ (1 - halfCenter I)}
                  (fun θ ↦ (1 + (2 ^ I.level : ℝ) * torusDist θ (1 - halfCenter I)) ^ (-α)) θ) ≤
            2 * ((2 / (α - 1)) * ((2 ^ I.level : ℝ)⁻¹ *
              ((2 ^ I.level : ℝ) * (J.len / 2)) ^ (1 - α))) := by
          linarith [hb1, hb2]
        have hstep1 := mul_le_mul_of_nonneg_left htail_le hpref_nn
        have hstep2 : Cw ^ p * (2 ^ I.level : ℝ) ^ (p / 2) * vecNorm (c I) ^ p ≤
            Cw ^ p * (2 : ℝ) ^ p * ((2 : ℝ) ^ m) ^ p := by
          calc Cw ^ p * (2 ^ I.level : ℝ) ^ (p / 2) * vecNorm (c I) ^ p
              ≤ Cw ^ p * (2 ^ I.level : ℝ) ^ (p / 2) *
                  ((2 : ℝ) ^ p * ((2 : ℝ) ^ m) ^ p * I.len ^ (p / 2)) :=
                mul_le_mul_of_nonneg_left hcI_p (mul_nonneg (Real.rpow_nonneg hCw_pos.le _)
                  (Real.rpow_nonneg (by positivity) _))
            _ = Cw ^ p * (2 : ℝ) ^ p * ((2 : ℝ) ^ m) ^ p *
                  ((2 ^ I.level : ℝ) ^ (p / 2) * I.len ^ (p / 2)) := by ring
            _ = Cw ^ p * (2 : ℝ) ^ p * ((2 : ℝ) ^ m) ^ p := by rw [hlen_cancel, mul_one]
        have hstep3 := mul_le_mul_of_nonneg_right hstep2 htail_nn
        rw [hsr, ← DyadicInterval.len_def] at hstep1 hstep3
        have hstep4 : Cw ^ p * (2 : ℝ) ^ p * ((2 : ℝ) ^ m) ^ p *
            (2 * ((2 / (α - 1)) * (I.len * ((2 : ℝ) ^ (α - 1) * (I.len / J.len) ^ (α - 1))))) =
            2 * Cw ^ p * (2 : ℝ) ^ p * (2 / (α - 1)) * (2 : ℝ) ^ (α - 1) * ((2 : ℝ) ^ m) ^ p *
              (I.len * (I.len / J.len) ^ (α - 1)) := by ring
        have hnonneg_final : 0 ≤ Cw ^ p * (2 : ℝ) ^ p * (2 / (α - 1)) * (2 : ℝ) ^ (α - 1) *
            ((2 : ℝ) ^ m) ^ p * (I.len * (I.len / J.len) ^ (α - 1)) := by
          have h1 : 0 < α - 1 := by linarith
          exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
            (Real.rpow_nonneg hCw_pos.le _) (Real.rpow_nonneg zero_le_two _)) (by positivity))
            (Real.rpow_nonneg zero_le_two _)) (Real.rpow_nonneg (zpow_pos two_pos m).le _))
            (mul_nonneg I.len_nonneg (Real.rpow_nonneg (div_nonneg I.len_nonneg J.len_nonneg) _))
        linarith [hstep1.trans hstep3, hstep4, hnonneg_final]
      -- Geometric sum over subintervals `I ⊆ J`: `∑ I.len * (I.len/J.len)^(α-1) ≤ 2 * J.len`.
      have hsub_sum : ∑ I ∈ atomSet m J, I.len * (I.len / J.len) ^ (α - 1) ≤ 2 * J.len := by
        have hsub_bi : atomSet m J ⊆ (Finset.range (L - J.level + 1)).biUnion
            fun k ↦ J.subIntervals k := by
          intro I hIA
          have hI : I ∈ Fpos := (mem_filter.mp hIA).1
          have hJI : J.contains I := (mem_filter.mp hIA).2.2
          have hIL : I.level ≤ L := hFL I (mem_filter.mp hI).1
          refine mem_biUnion.mpr ⟨I.level - J.level, mem_range.mpr (by omega), ?_⟩
          exact DyadicInterval.mem_subIntervals_iff.mpr ⟨by have := hJI.1; omega, hJI⟩
        have hpair_k : Set.PairwiseDisjoint (Finset.range (L - J.level + 1) : Set ℕ)
            (fun k ↦ J.subIntervals k) := by
          intro k₁ _ k₂ _ hne
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]; intro I h1 h2
          have hl1 := (DyadicInterval.mem_subIntervals_iff.mp h1).1
          have hl2 := (DyadicInterval.mem_subIntervals_iff.mp h2).1
          omega
        have hle1 := Finset.sum_le_sum_of_subset_of_nonneg
          (f := fun I ↦ I.len * (I.len / J.len) ^ (α - 1)) hsub_bi fun I _ _ ↦
          mul_nonneg I.len_nonneg (Real.rpow_nonneg (div_nonneg I.len_nonneg J.len_nonneg) (α - 1))
        rw [Finset.sum_biUnion hpair_k] at hle1
        have hlevel_k : ∀ k ∈ Finset.range (L - J.level + 1),
            ∑ I ∈ J.subIntervals k, I.len * (I.len / J.len) ^ (α - 1) ≤
              J.len * ((2 : ℝ)⁻¹) ^ k := by
          intro k _
          have hterm_k : ∀ I ∈ J.subIntervals k,
              I.len * (I.len / J.len) ^ (α - 1) ≤
                ((2 : ℝ) ^ k)⁻¹ * J.len * ((2 : ℝ)⁻¹) ^ k := by
            intro I hIk
            have hlen := DyadicInterval.len_of_mem_subIntervals hIk
            have hratio : I.len / J.len = ((2 : ℝ)⁻¹) ^ k := by
              rw [hlen, inv_pow, mul_div_cancel_right₀ _ J.len_pos.ne']
            rw [hratio, hlen]
            have hle_pow : (((2 : ℝ)⁻¹) ^ k) ^ (α - 1) ≤ ((2 : ℝ)⁻¹) ^ k := by
              have h01 : ((2 : ℝ)⁻¹) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
              have hnn : 0 ≤ ((2 : ℝ)⁻¹) ^ k := by positivity
              exact Real.rpow_le_self_of_le_one hnn h01 (by linarith)
            have hnn2 : 0 ≤ ((2 : ℝ) ^ k)⁻¹ * J.len := mul_nonneg (by positivity) J.len_nonneg
            exact mul_le_mul_of_nonneg_left hle_pow hnn2
          calc ∑ I ∈ J.subIntervals k, I.len * (I.len / J.len) ^ (α - 1)
              ≤ ∑ _I ∈ J.subIntervals k, ((2 : ℝ) ^ k)⁻¹ * J.len * ((2 : ℝ)⁻¹) ^ k :=
                sum_le_sum hterm_k
            _ = (2 ^ k : ℝ) * (((2 : ℝ) ^ k)⁻¹ * J.len * ((2 : ℝ)⁻¹) ^ k) := by
                rw [Finset.sum_const, DyadicInterval.card_subIntervals, nsmul_eq_mul]
                push_cast; rfl
            _ = J.len * ((2 : ℝ)⁻¹) ^ k := by
                rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
        have hgeom : ∑ k ∈ Finset.range (L - J.level + 1), ((2 : ℝ)⁻¹) ^ k ≤ 2 := by
          rw [geom_sum_eq (by norm_num : (2 : ℝ)⁻¹ ≠ 1)]
          have hnn : 0 ≤ ((2 : ℝ)⁻¹) ^ (L - J.level + 1) := by positivity
          have heq : (((2 : ℝ)⁻¹) ^ (L - J.level + 1) - 1) / ((2 : ℝ)⁻¹ - 1) =
              2 * (1 - ((2 : ℝ)⁻¹) ^ (L - J.level + 1)) := by ring
          rw [heq]; linarith
        calc ∑ I ∈ atomSet m J, I.len * (I.len / J.len) ^ (α - 1)
            ≤ ∑ k ∈ Finset.range (L - J.level + 1),
                ∑ I ∈ J.subIntervals k, I.len * (I.len / J.len) ^ (α - 1) := hle1
          _ ≤ ∑ k ∈ Finset.range (L - J.level + 1), J.len * ((2 : ℝ)⁻¹) ^ k :=
              sum_le_sum hlevel_k
          _ = J.len * ∑ k ∈ Finset.range (L - J.level + 1), ((2 : ℝ)⁻¹) ^ k := by
              rw [← Finset.mul_sum]
          _ ≤ J.len * 2 := mul_le_mul_of_nonneg_left hgeom J.len_nonneg
          _ = 2 * J.len := by ring
      have hK_nn : 0 ≤ 4 * Cw ^ p * (2 : ℝ) ^ p * (2 / (α - 1)) * (2 : ℝ) ^ (α - 1) *
          ((2 : ℝ) ^ m) ^ p := by
        have h1 : 0 < α - 1 := by linarith
        exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by positivity)
          (Real.rpow_nonneg hCw_pos.le _)) (Real.rpow_nonneg zero_le_two _)) (by positivity))
          (Real.rpow_nonneg zero_le_two _)) (Real.rpow_nonneg (zpow_pos two_pos m).le _)
      calc ∫ θ in (0 : ℝ)..1, Set.indicator Uᶜ (fun θ ↦ vecNorm (A θ) ^ p) θ
          ≤ ∑ I ∈ atomSet m J, ∫ θ in (0 : ℝ)..1, termFn I θ := hmono_out
        _ ≤ ∑ I ∈ atomSet m J, 4 * Cw ^ p * (2 : ℝ) ^ p * (2 / (α - 1)) * (2 : ℝ) ^ (α - 1) *
              ((2 : ℝ) ^ m) ^ p * (I.len * (I.len / J.len) ^ (α - 1)) :=
            sum_le_sum hterm_bd
        _ = 4 * Cw ^ p * (2 : ℝ) ^ p * (2 / (α - 1)) * (2 : ℝ) ^ (α - 1) * ((2 : ℝ) ^ m) ^ p *
              ∑ I ∈ atomSet m J, I.len * (I.len / J.len) ^ (α - 1) := by rw [← Finset.mul_sum]
        _ ≤ 4 * Cw ^ p * (2 : ℝ) ^ p * (2 / (α - 1)) * (2 : ℝ) ^ (α - 1) * ((2 : ℝ) ^ m) ^ p *
              (2 * J.len) := mul_le_mul_of_nonneg_left hsub_sum hK_nn
        _ = 8 * Cw ^ p * (2 : ℝ) ^ p * (2 / (α - 1)) * (2 : ℝ) ^ (α - 1) *
              ((2 : ℝ) ^ m) ^ p * J.len := by ring
    dsimp only [C_atom]; linarith [hsplit_int, hIn, hOut]
  -- Sum over all `m ∈ Ico m_min m_max` and `J ∈ ℳ m` via `p`-power subadditivity.
  have hcont_tot : Continuous fun θ : ℝ ↦
      vecNorm (∑ I ∈ Fpos, waveletPoly N I (unitCircle θ) • c I) ^ p := by
    refine (continuous_vecNorm fun k ↦ ?_).rpow_const fun _ ↦ Or.inr hp0.le
    have : (fun θ : ℝ ↦ (∑ I ∈ Fpos, waveletPoly N I (unitCircle θ) • c I) k) =
        fun θ ↦ ∑ I ∈ Fpos, waveletPoly N I (unitCircle θ) * c I k := by
      ext θ; simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [this]
    exact continuous_finsetSum _ fun I _ ↦
      ((continuous_waveletPoly N I).comp continuous_unitCircle).mul continuous_const
  have hcont_mJ : ∀ (m : ℤ) (J : DyadicInterval),
      Continuous fun θ : ℝ ↦
        vecNorm (∑ I ∈ atomSet m J, waveletPoly N I (unitCircle θ) • c I) ^ p := fun m J ↦ by
    refine (continuous_vecNorm fun k ↦ ?_).rpow_const fun _ ↦ Or.inr hp0.le
    have : (fun θ : ℝ ↦ (∑ I ∈ atomSet m J, waveletPoly N I (unitCircle θ) • c I) k) =
        fun θ ↦ ∑ I ∈ atomSet m J, waveletPoly N I (unitCircle θ) * c I k := by
      ext θ; simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [this]
    exact continuous_finsetSum _ fun I _ ↦
      ((continuous_waveletPoly N I).comp continuous_unitCircle).mul continuous_const
  have hpt_all : ∀ θ : ℝ,
      vecNorm (∑ I ∈ Fpos, waveletPoly N I (unitCircle θ) • c I) ^ p ≤
        ∑ m ∈ Finset.Ico m_min m_max, ∑ J ∈ ℳ m,
          vecNorm (∑ I ∈ atomSet m J, waveletPoly N I (unitCircle θ) • c I) ^ p := fun θ ↦ by
    rw [hpart θ]
    refine (vecNorm_sum_rpow_le hp0 hp1.le _ _).trans (sum_le_sum fun m _ ↦ ?_)
    exact vecNorm_sum_rpow_le hp0 hp1.le _ _
  have hstep1 : ∫ θ in (0 : ℝ)..1,
        vecNorm (∑ I ∈ Fpos, waveletPoly N I (unitCircle θ) • c I) ^ p ≤
      ∑ m ∈ Finset.Ico m_min m_max, ∑ J ∈ ℳ m,
        ∫ θ in (0 : ℝ)..1,
          vecNorm (∑ I ∈ atomSet m J, waveletPoly N I (unitCircle θ) • c I) ^ p := by
    have h1 := intervalIntegral.integral_mono_on (μ := volume) zero_le_one
      (hcont_tot.intervalIntegrable (μ := volume) 0 1)
      ((continuous_finsetSum _ fun m _ ↦ continuous_finsetSum _ fun J _ ↦
        hcont_mJ m J).intervalIntegrable (μ := volume) 0 1) fun θ _ ↦ hpt_all θ
    rw [intervalIntegral.integral_finsetSum fun m _ ↦
      (continuous_finsetSum _ fun J _ ↦ hcont_mJ m J).intervalIntegrable 0 1] at h1
    refine h1.trans_eq (sum_congr rfl fun m _ ↦ ?_)
    exact intervalIntegral.integral_finsetSum fun J _ ↦ (hcont_mJ m J).intervalIntegrable 0 1
  have hstep2 : ∑ m ∈ Finset.Ico m_min m_max, ∑ J ∈ ℳ m,
        ∫ θ in (0 : ℝ)..1,
          vecNorm (∑ I ∈ atomSet m J, waveletPoly N I (unitCircle θ) • c I) ^ p ≤
      2 * C_atom * (((2 : ℝ) ^ L)⁻¹ *
        ∑ x : Fin (2 ^ L), ∑ m ∈ Finset.Ico m_min m_max, ((2 : ℝ) ^ m) ^ p * indΩ m x) := by
    calc ∑ m ∈ Finset.Ico m_min m_max, ∑ J ∈ ℳ m,
            ∫ θ in (0 : ℝ)..1,
              vecNorm (∑ I ∈ atomSet m J, waveletPoly N I (unitCircle θ) • c I) ^ p
        ≤ ∑ m ∈ Finset.Ico m_min m_max, ∑ J ∈ ℳ m, C_atom * ((2 : ℝ) ^ m) ^ p * J.len :=
          sum_le_sum fun m hm ↦ sum_le_sum fun J hJ ↦ hatom m hm J hJ
      _ = ∑ m ∈ Finset.Ico m_min m_max, (C_atom * ((2 : ℝ) ^ m) ^ p) * ∑ J ∈ ℳ m, J.len :=
          sum_congr rfl fun m _ ↦ by rw [← Finset.mul_sum]
      _ ≤ ∑ m ∈ Finset.Ico m_min m_max,
            (C_atom * ((2 : ℝ) ^ m) ^ p) *
              (2 * (((2 : ℝ) ^ L)⁻¹ * ∑ x : Fin (2 ^ L), indΩ m x)) :=
          sum_le_sum fun m _ ↦ mul_le_mul_of_nonneg_left (maximalHalf_props (hindΩ_nn m)).2.2.2
            (mul_nonneg hC_atom_pos.le (Real.rpow_nonneg (zpow_pos two_pos m).le _))
      _ = 2 * C_atom * (((2 : ℝ) ^ L)⁻¹ *
            ∑ m ∈ Finset.Ico m_min m_max, ∑ x : Fin (2 ^ L), ((2 : ℝ) ^ m) ^ p * indΩ m x) := by
          rw [Finset.mul_sum, Finset.mul_sum]
          refine sum_congr rfl fun m _ ↦ ?_
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          refine sum_congr rfl fun x _ ↦ by ring
      _ = 2 * C_atom * (((2 : ℝ) ^ L)⁻¹ *
            ∑ x : Fin (2 ^ L), ∑ m ∈ Finset.Ico m_min m_max, ((2 : ℝ) ^ m) ^ p * indΩ m x) := by
          rw [Finset.sum_comm]
  -- Pointwise geometric series in `m`: `∑_{2^m < S x} (2^m)^p ≤ C_geom * (S x)^p`.
  have hpt_geom : ∀ x : Fin (2 ^ L),
      ∑ m ∈ Finset.Ico m_min m_max, ((2 : ℝ) ^ m) ^ p * indΩ m x ≤ C_geom * (S x) ^ p := by
    intro x
    let T := (Finset.Ico m_min m_max).filter fun m ↦ (2 : ℝ) ^ m < S x
    have hsumT : ∑ m ∈ Finset.Ico m_min m_max, ((2 : ℝ) ^ m) ^ p * indΩ m x =
        ∑ m ∈ T, ((2 : ℝ) ^ m) ^ p := by
      dsimp only [T, indΩ]
      simp only [mul_ite, mul_one, mul_zero]
      rw [← Finset.sum_filter]
    rw [hsumT]
    rcases T.eq_empty_or_nonempty with hTe | hTne
    · rw [hTe, Finset.sum_empty]; exact mul_nonneg hC_geom_pos.le (Real.rpow_nonneg (hS_nn x) _)
    · set m₀ : ℤ := T.max' hTne
      have hm₀ : m₀ ∈ T := Finset.max'_mem T hTne
      have hm₀_lt : (2 : ℝ) ^ m₀ < S x := (mem_filter.mp hm₀).2
      have hsubT : T ⊆ (Finset.range ((m₀ - m_min).toNat + 1)).image
          fun k : ℕ ↦ m₀ - (k : ℤ) := by
        intro m hm
        have hle1 : m_min ≤ m := (Finset.mem_Ico.mp (mem_filter.mp hm).1).1
        have hle2 : m ≤ m₀ := Finset.le_max' T m hm
        refine mem_image.mpr ⟨(m₀ - m).toNat, mem_range.mpr (by omega), ?_⟩
        omega
      have hle_img := Finset.sum_le_sum_of_subset_of_nonneg
        (f := fun m : ℤ ↦ ((2 : ℝ) ^ m) ^ p) hsubT fun m _ _ ↦
        Real.rpow_nonneg (zpow_pos two_pos m).le p
      rw [Finset.sum_image (fun a _ b _ hab ↦ by omega)] at hle_img
      set r : ℝ := ((2 : ℝ) ^ p)⁻¹
      have hr_lt1 : r < 1 := inv_lt_one_of_one_lt₀ h2p_gt1
      have hrew_k : ∀ k : ℕ, ((2 : ℝ) ^ (m₀ - (k : ℤ))) ^ p = ((2 : ℝ) ^ m₀) ^ p * r ^ k := by
        intro k
        rw [zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast,
          Real.div_rpow (zpow_pos two_pos m₀).le (by positivity),
          div_eq_mul_inv, ← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_mul zero_le_two,
          mul_comm (k : ℝ) p, Real.rpow_mul zero_le_two, Real.rpow_natCast, ← inv_pow]
      simp_rw [hrew_k, ← Finset.mul_sum] at hle_img
      have hgeom_r : ∑ k ∈ Finset.range ((m₀ - m_min).toNat + 1), r ^ k ≤ C_geom := by
        rw [geom_sum_eq hr_lt1.ne]
        have hnn : 0 ≤ r ^ ((m₀ - m_min).toNat + 1) := by positivity
        have hden : 0 < 1 - r := sub_pos.mpr hr_lt1
        have h1 : (r ^ ((m₀ - m_min).toNat + 1) - 1) / (r - 1) =
            (1 - r ^ ((m₀ - m_min).toNat + 1)) / (1 - r) := by
          rw [show r - 1 = -(1 - r) by ring, div_neg]; ring
        have h2 : (1 - r ^ ((m₀ - m_min).toNat + 1)) / (1 - r) ≤ 1 / (1 - r) :=
          div_le_div_of_nonneg_right (by linarith) hden.le
        have h3 : 1 / (1 - r) = C_geom := by
          dsimp only [C_geom, r]
          have h2p_pos : (0 : ℝ) < (2 : ℝ) ^ p := by positivity
          field_simp [h2p_pos.ne', (sub_pos.mpr h2p_gt1).ne']
        linarith
      have hpow_m₀ : ((2 : ℝ) ^ m₀) ^ p ≤ (S x) ^ p :=
        Real.rpow_le_rpow (zpow_pos two_pos m₀).le hm₀_lt.le hp0.le
      calc ∑ m ∈ T, ((2 : ℝ) ^ m) ^ p
          ≤ ((2 : ℝ) ^ m₀) ^ p * ∑ k ∈ Finset.range ((m₀ - m_min).toNat + 1), r ^ k := hle_img
        _ ≤ ((2 : ℝ) ^ m₀) ^ p * C_geom :=
            mul_le_mul_of_nonneg_left hgeom_r (Real.rpow_nonneg (zpow_pos two_pos m₀).le _)
        _ ≤ (S x) ^ p * C_geom := mul_le_mul_of_nonneg_right hpow_m₀ hC_geom_pos.le
        _ = C_geom * (S x) ^ p := mul_comm _ _
  have hstep3 : 2 * C_atom * (((2 : ℝ) ^ L)⁻¹ *
        ∑ x : Fin (2 ^ L), ∑ m ∈ Finset.Ico m_min m_max, ((2 : ℝ) ^ m) ^ p * indΩ m x) ≤
      2 * C_atom * C_geom * (((2 : ℝ) ^ L)⁻¹ *
        ∑ x : Fin (2 ^ L), (dyadicSq1D Fpos c x) ^ (p / 2)) := by
    have hsum_le : ∑ x : Fin (2 ^ L), ∑ m ∈ Finset.Ico m_min m_max, ((2 : ℝ) ^ m) ^ p * indΩ m x ≤
        C_geom * ∑ x : Fin (2 ^ L), (dyadicSq1D Fpos c x) ^ (p / 2) := by
      rw [Finset.mul_sum]
      exact sum_le_sum fun x _ ↦ by rw [← hS_rpow x]; exact hpt_geom x
    calc 2 * C_atom * (((2 : ℝ) ^ L)⁻¹ * _)
        ≤ 2 * C_atom * (((2 : ℝ) ^ L)⁻¹ *
            (C_geom * ∑ x : Fin (2 ^ L), (dyadicSq1D Fpos c x) ^ (p / 2))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum_le (by positivity))
            (by positivity)
      _ = 2 * C_atom * C_geom * (((2 : ℝ) ^ L)⁻¹ *
            ∑ x : Fin (2 ^ L), (dyadicSq1D Fpos c x) ^ (p / 2)) := by ring
  exact hstep1.trans (hstep2.trans hstep3)

end HardySynthesis
