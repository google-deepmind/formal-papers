module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.NumberTheory.Harmonic.ZetaAsymp
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import TauCeti.Analysis.Complex.PhragmenLindelof.VerticalStrip
public import TauCeti.Analysis.SpecialFunctions.Gamma.Stirling.Basic
public import TauCeti.NumberTheory.LSeries.RiemannZeta.Basic
public import TauCeti.NumberTheory.LSeries.SumCoeff
import TauCeti.Analysis.SpecialFunctions.Gamma.Stirling.Sector
import TauCeti.NumberTheory.LSeries.RiemannZeta.Bounds

/-!
# Quantitative Bounds for the Riemann Zeta and Gamma Functions

This module establishes the quantitative Euler–Maclaurin continuation formula, Stirling
vertical-strip upper and lower bounds, polynomial vertical-strip growth, and the convexity bound
on the imaginary axis for `riemannZeta`, serving as shared analytic foundations for the
Vinogradov zero-free region, truncated explicit formula, and Huxley zero-density estimate.
-/

@[expose] public section

open Complex Real Filter Set Finset MeasureTheory
open scoped Topology

namespace RiemannZeta

/-! ### Section 1: Half-plane `Re s > 1` bounds -/

/-- On `Re s > 1`, `‖riemannZeta s‖ ≤ 1 + 1 / (s.re - 1)`. -/
theorem norm_riemannZeta_le_one_add_inv {s : ℂ} (hs : 1 < s.re) :
    ‖riemannZeta s‖ ≤ 1 + 1 / (s.re - 1) :=
  (TauCeti.norm_riemannZeta_lt_one_add_one_div_sub_one hs).le

/-- On `Re s ≥ 2`, `1 / 4 ≤ ‖riemannZeta s‖` and hence `‖riemannZeta s‖⁻¹ ≤ 4`. -/
theorem one_fourth_le_norm_riemannZeta_of_two_le_re {s : ℂ} (hs : 2 ≤ s.re) :
    (1 / 4 : ℝ) ≤ ‖riemannZeta s‖ := by
  have hs1 : 1 < s.re := by linarith
  have hsum : Summable (fun n : ℕ ↦ (1 : ℂ) / ((n : ℂ) + 1) ^ s) := by
    refine Summable.of_norm ?_
    have h := (TauCeti.hasSum_nat_add_one_rpow_neg_riemannZeta_re hs1).summable
    refine h.congr fun n ↦ ?_
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hcast : ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) := by push_cast; ring
    rw [hcast, one_div, norm_inv, Complex.norm_cpow_eq_rpow_re_of_pos hn, Real.rpow_neg hn.le]
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow hs1, hsum.tsum_eq_zero_add]
  simp only [Nat.cast_zero, zero_add, Complex.one_cpow, div_one]
  have htail_le : ‖∑' n : ℕ, (1 : ℂ) / (((n + 1 : ℕ) : ℂ) + 1) ^ s‖ ≤ 3 / 4 := by
    have hshift_norm :
        Summable (fun n : ℕ ↦ ‖(1 : ℂ) / (((n + 1 : ℕ) : ℂ) + 1) ^ s‖) :=
      (summable_nat_add_iff 1).mpr hsum.norm
    refine (norm_tsum_le_tsum_norm hshift_norm).trans ?_
    rw [hshift_norm.tsum_eq_zero_add]
    have h0 : ‖(1 : ℂ) / (((0 + 1 : ℕ) : ℂ) + 1) ^ s‖ ≤ 1 / 4 := by
      have h2 : (((0 + 1 : ℕ) : ℂ) + 1) = ((2 : ℝ) : ℂ) := by norm_num
      rw [h2, one_div, norm_inv, Complex.norm_cpow_eq_rpow_re_of_pos zero_lt_two,
        show (1 / 4 : ℝ) = (4 : ℝ)⁻¹ by norm_num]
      refine inv_anti₀ (by norm_num) ?_
      calc (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
        _ ≤ (2 : ℝ) ^ s.re := Real.rpow_le_rpow_of_exponent_le one_le_two hs
    have hshift2 :
        Summable (fun n : ℕ ↦ ‖(1 : ℂ) / (((n + 1 + 1 : ℕ) : ℂ) + 1) ^ s‖) :=
      (summable_nat_add_iff 1).mpr hshift_norm
    have hrest : ∑' n : ℕ, ‖(1 : ℂ) / (((n + 1 + 1 : ℕ) : ℂ) + 1) ^ s‖ ≤ 1 / 2 := by
      have htele2 :
          HasSum (fun n : ℕ ↦ (1 : ℝ) / (((n : ℝ) + 2) * ((n : ℝ) + 3))) (1 / 2) := by
        have h1 : ∀ n : ℕ, (1 : ℝ) / (((n : ℝ) + 2) * ((n : ℝ) + 3)) =
            1 / ((n : ℝ) + 2) - 1 / ((n : ℝ) + 3) := fun n ↦ by
          have ha : (n : ℝ) + 2 ≠ 0 := by positivity
          have hb : (n : ℝ) + 3 ≠ 0 := by positivity
          field_simp; ring
        simp_rw [h1]
        refine (hasSum_iff_tendsto_nat_of_nonneg
          (fun n ↦ by rw [← h1 n]; positivity) (1 / 2)).mpr ?_
        have hpar : ∀ N : ℕ, ∑ n ∈ range N, (1 / ((n : ℝ) + 2) - 1 / ((n : ℝ) + 3)) =
            1 / 2 - 1 / ((N : ℝ) + 2) := by
          intro N
          induction N with
          | zero => simp
          | succ k ih =>
            rw [Finset.sum_range_succ, ih, Nat.cast_succ]
            ring
        simp_rw [hpar]
        have hlim : Tendsto (fun N : ℕ ↦ (1 : ℝ) / ((N : ℝ) + 2)) atTop (𝓝 0) := by
          have h :=
            (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
          refine h.congr fun N ↦ ?_
          simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]
          ring_nf
        simpa using tendsto_const_nhds.sub hlim
      rw [← htele2.tsum_eq]
      refine Summable.tsum_le_tsum (fun n ↦ ?_) hshift2 htele2.summable
      have hn : (0 : ℝ) < (n : ℝ) + 3 := by positivity
      have hcast : (((n + 1 + 1 : ℕ) : ℂ) + 1) = (((n : ℝ) + 3 : ℝ) : ℂ) := by
        push_cast; ring
      rw [hcast, one_div, norm_inv, Complex.norm_cpow_eq_rpow_re_of_pos hn, one_div]
      refine inv_anti₀ (by positivity) ?_
      calc ((n : ℝ) + 2) * ((n : ℝ) + 3) ≤ ((n : ℝ) + 3) ^ (2 : ℝ) := by
              rw [Real.rpow_two, sq]
              nlinarith [Nat.cast_nonneg (α := ℝ) n]
        _ ≤ ((n : ℝ) + 3) ^ s.re :=
              Real.rpow_le_rpow_of_exponent_le (by linarith [Nat.cast_nonneg (α := ℝ) n]) hs
    linarith
  have htri :=
    norm_sub_norm_le (1 : ℂ) (-∑' n : ℕ, (1 : ℂ) / (((n + 1 : ℕ) : ℂ) + 1) ^ s)
  rw [sub_neg_eq_add, norm_neg, norm_one] at htri
  linarith

/-- On `Re s ≥ 2`, `‖riemannZeta s‖⁻¹ ≤ 4`. -/
theorem inv_norm_riemannZeta_le_four_of_two_le_re {s : ℂ} (hs : 2 ≤ s.re) :
    ‖riemannZeta s‖⁻¹ ≤ 4 := by
  have h := one_fourth_le_norm_riemannZeta_of_two_le_re hs
  rw [show (4 : ℝ) = (1 / 4 : ℝ)⁻¹ by norm_num]
  exact inv_anti₀ (by norm_num) h

/-! ### Section 2: Euler–Maclaurin continuation formula for `riemannZeta` -/

private noncomputable def sawtoothTail (N : ℕ) (t : ℝ) : ℂ :=
  if (N : ℝ) ≤ t then ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) else 0

private lemma norm_sawtoothTail_le (N : ℕ) (t : ℝ) : ‖sawtoothTail N t‖ ≤ 1 := by
  dsimp only [sawtoothTail]
  split_ifs with h
  · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (Nat.floor_le
      (le_trans (Nat.cast_nonneg N) h)))]
    have hlt := Nat.lt_floor_add_one t
    linarith
  · simp

private lemma measurable_sawtoothTail (N : ℕ) : Measurable (sawtoothTail N) := by
  change Measurable (fun t : ℝ ↦ if (N : ℝ) ≤ t then ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) else 0)
  refine Measurable.ite measurableSet_Ici ?_ measurable_const
  have hfloor : Measurable (fun t : ℝ ↦ (⌊t⌋₊ : ℝ)) :=
    (measurable_from_top.comp Nat.measurable_floor)
  exact Complex.continuous_ofReal.measurable.comp (measurable_id.sub hfloor)

private lemma locallyIntegrableOn_sawtoothTail (N : ℕ) :
    LocallyIntegrableOn (sawtoothTail N) (Set.Ioi 0) volume := by
  have hconst : LocallyIntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Set.Ioi 0) volume :=
    locallyIntegrableOn_const 1
  refine hconst.mono (measurable_sawtoothTail N).aestronglyMeasurable ?_
  filter_upwards with t
  simpa using norm_sawtoothTail_le N t

private lemma integral_Ioi_sawtooth_eq_mellin {N : ℕ} (hN : 1 ≤ N) (s : ℂ) :
    ∫ t in Set.Ioi (N : ℝ), ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1)) =
      mellin (sawtoothTail N) (-s) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hEq : Set.EqOn (fun t : ℝ ↦ (t : ℂ) ^ (-s - 1) • sawtoothTail N t)
      ((Set.Ici (N : ℝ)).indicator fun t ↦
        ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1))) (Set.Ioi 0) := by
    intro t _
    dsimp only [sawtoothTail]
    by_cases h : (N : ℝ) ≤ t
    · simp only [Set.indicator_of_mem (Set.mem_Ici.mpr h), h, ↓reduceIte, smul_eq_mul, mul_comm,
        neg_add']
    · have hnot : t ∉ Set.Ici (N : ℝ) := fun ht ↦ h ht
      simp only [Set.indicator_of_notMem hnot, h, ↓reduceIte, smul_zero]
  rw [mellin, setIntegral_congr_fun measurableSet_Ioi hEq,
    setIntegral_indicator measurableSet_Ici,
    Set.inter_eq_right.mpr (Set.Ici_subset_Ioi.mpr hNpos), integral_Ici_eq_integral_Ioi]

private lemma differentiableOn_sawtooth_integral {N : ℕ} (hN : 1 ≤ N) :
    DifferentiableOn ℂ
      (fun s : ℂ ↦
        ∫ t in Set.Ioi (N : ℝ), ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1)))
      {s : ℂ | 0 < s.re} := by
  intro s hs
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hO_inf : sawtoothTail N =O[atTop] fun t : ℝ ↦ t ^ (-(0 : ℝ)) :=
    Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun t ↦ by
      simpa using norm_sawtoothTail_le N t)
  have hO_zero :
      sawtoothTail N =O[𝓝[>] (0 : ℝ)] fun t : ℝ ↦ t ^ (-((-s.re - 1) : ℝ)) := by
    refine Asymptotics.IsBigO.of_bound 0 ?_
    filter_upwards [Ioo_mem_nhdsGT hNpos] with t ht
    have hlt : ¬ (N : ℝ) ≤ t := not_le.mpr ht.2
    simp [sawtoothTail, hlt]
  have hmellin : DifferentiableAt ℂ (fun z : ℂ ↦ mellin (sawtoothTail N) (-z)) s :=
    (mellin_differentiableAt_of_isBigO_rpow (a := (0 : ℝ)) (b := -s.re - 1)
      (locallyIntegrableOn_sawtoothTail N) hO_inf (by simpa using hs) hO_zero
      (by simp only [neg_re]; linarith)).comp s differentiableAt_id.neg
  simp_rw [integral_Ioi_sawtooth_eq_mellin hN]
  exact hmellin.differentiableWithinAt

private lemma aestronglyMeasurable_ofReal_cpow_Ioi {N : ℕ} (hN : 1 ≤ N) (c : ℂ) :
    AEStronglyMeasurable (fun t : ℝ ↦ (t : ℂ) ^ c) (volume.restrict (Set.Ioi (N : ℝ))) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
  intro t ht
  exact (Complex.continuousAt_ofReal_cpow_const t c
    (Or.inr (hNpos.trans ht).ne')).continuousWithinAt

private lemma integrableOn_sawtooth_mul_cpow {N : ℕ} (hN : 1 ≤ N) {s : ℂ} (hs : 0 < s.re) :
    IntegrableOn (fun t : ℝ ↦ ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1)))
      (Set.Ioi (N : ℝ)) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hdom : IntegrableOn (fun t : ℝ ↦ t ^ (-(s.re + 1))) (Set.Ioi (N : ℝ)) :=
    integrableOn_Ioi_rpow_of_lt (by linarith) hNpos
  refine hdom.mono' ?_ ?_
  · have hm : Measurable (fun t : ℝ ↦ ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.measurable.comp
        (measurable_id.sub (measurable_from_top.comp Nat.measurable_floor))
    exact hm.aestronglyMeasurable.mul (aestronglyMeasurable_ofReal_cpow_Ioi hN (-(s + 1)))
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht_pos : 0 < t := hNpos.trans ht
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr (Nat.floor_le ht_pos.le)),
      Complex.norm_cpow_eq_rpow_re_of_pos ht_pos]
    simp only [neg_re, add_re, one_re]
    have hlt : t - (⌊t⌋₊ : ℝ) ≤ 1 := by linarith [Nat.lt_floor_add_one t]
    exact mul_le_of_le_one_left (Real.rpow_nonneg ht_pos.le _) hlt

private lemma integral_Ioi_cpow_eq {N : ℕ} (hN : 1 ≤ N) {s : ℂ} (hs : 1 < s.re) :
    ∫ t in Set.Ioi (N : ℝ), (t : ℂ) ^ (-s) = (N : ℂ) ^ (1 - s) / (s - 1) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have h1 : (-(s.re)) < -1 := by linarith
  have hint : IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (-s)) (Set.Ioi (N : ℝ)) := by
    refine (integrableOn_Ioi_rpow_of_lt h1 hNpos).mono'
      (aestronglyMeasurable_ofReal_cpow_Ioi hN (-s)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (hNpos.trans ht)]
    simp
  have hlim : Tendsto (fun R : ℝ ↦ ∫ t in (N : ℝ)..R, (t : ℂ) ^ (-s)) atTop
      (𝓝 (∫ t in Set.Ioi (N : ℝ), (t : ℂ) ^ (-s))) :=
    intervalIntegral_tendsto_integral_Ioi (N : ℝ) hint tendsto_id
  have heval : ∀ᶠ R : ℝ in atTop,
      ∫ t in (N : ℝ)..R, (t : ℂ) ^ (-s) =
        ((R : ℂ) ^ (1 - s) - (N : ℂ) ^ (1 - s)) / (1 - s) := by
    filter_upwards [eventually_ge_atTop (N : ℝ)] with R hR
    have hF : ∀ t ∈ Set.uIcc (N : ℝ) R,
        HasDerivAt (fun x : ℝ ↦ (x : ℂ) ^ (1 - s) / (1 - s)) ((t : ℂ) ^ (-s)) t := by
      intro t ht
      rw [Set.uIcc_of_le hR] at ht
      have ht_pos : 0 < t := hNpos.trans_le ht.1
      have hne : -s ≠ -1 := fun h ↦ by
        have := congrArg Complex.re h; simp at this; linarith
      have hd := hasDerivAt_ofReal_cpow_const' ht_pos.ne' hne
      simpa only [show -s + 1 = 1 - s by ring] using hd
    have hcont : IntervalIntegrable (fun t : ℝ ↦ (t : ℂ) ^ (-s)) volume (N : ℝ) R := by
      refine ContinuousOn.intervalIntegrable fun t ht ↦ ?_
      rw [Set.uIcc_of_le hR] at ht
      have ht_pos : 0 < t := hNpos.trans_le ht.1
      exact ((Complex.continuousAt_ofReal_cpow_const t (-s)
        (Or.inr ht_pos.ne')).continuousWithinAt)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hcont]
    simp only [Complex.ofReal_natCast]
    ring
  have hlim2 : Tendsto (fun R : ℝ ↦ ((R : ℂ) ^ (1 - s) - (N : ℂ) ^ (1 - s)) / (1 - s)) atTop
      (𝓝 ((N : ℂ) ^ (1 - s) / (s - 1))) := by
    have hR0 : Tendsto (fun R : ℝ ↦ (R : ℂ) ^ (1 - s)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hre : (1 - s).re < 0 := by simp; linarith
      refine (tendsto_rpow_neg_atTop (neg_pos.mpr hre)).congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hR, neg_neg]
    have hlim' := (hR0.sub_const ((N : ℂ) ^ (1 - s))).div_const (1 - s)
    convert hlim' using 2
    have hne : s - 1 ≠ 0 := sub_ne_zero.mpr fun h ↦ by simp [h] at hs
    have hne' : 1 - s ≠ 0 := sub_ne_zero.mpr fun h ↦ by simp [← h] at hs
    field_simp [hne, hne']
    ring
  exact tendsto_nhds_unique hlim (hlim2.congr' (heval.mono fun _ h ↦ h.symm))

/-- **Euler–Maclaurin continuation formula for `riemannZeta`** on `Re s > 0, s ≠ 1`:
for any `N ≥ 1`,
`ζ(s) = ∑_{1 ≤ n ≤ N} n^{-s} + N^{1 - s} / (s - 1) - s ∫_N^∞ {t} t^{-(s + 1)} dt`. -/
theorem riemannZeta_eq_sum_add_div_sub_mul_integral {N : ℕ} (hN : 1 ≤ N) {s : ℂ}
    (hs : 0 < s.re) (hs1 : s ≠ 1) :
    riemannZeta s =
      (∑ n ∈ Icc 1 N, (n : ℂ) ^ (-s)) + (N : ℂ) ^ (1 - s) / (s - 1) -
        s * ∫ t in Set.Ioi (N : ℝ),
          ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1)) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  set RHS : ℂ → ℂ := fun z ↦
    (z - 1) * (∑ n ∈ Icc 1 N, (n : ℂ) ^ (-z)) + (N : ℂ) ^ (1 - z) -
      (z - 1) * z * ∫ t in Set.Ioi (N : ℝ),
        ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-(z + 1))
  have hopen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const continuous_re
  have hRHS_an : AnalyticOnNhd ℂ RHS {z : ℂ | 0 < z.re} := by
    refine DifferentiableOn.analyticOnNhd ?_ hopen
    have hsum_d : Differentiable ℂ (fun z : ℂ ↦ ∑ n ∈ Icc 1 N, (n : ℂ) ^ (-z)) := by
      refine Differentiable.fun_sum fun n hn ↦ ?_
      have hn0 : (n : ℂ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (by have := (Finset.mem_Icc.mp hn).1; omega)
      exact (differentiable_id.neg).const_cpow (Or.inl hn0)
    have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hNpow : Differentiable ℂ (fun z : ℂ ↦ (N : ℂ) ^ (1 - z)) :=
      (differentiable_const 1 |>.sub differentiable_id).const_cpow (Or.inl hN0)
    exact (((differentiable_id.sub_const 1).mul hsum_d).add hNpow).differentiableOn.sub
      ((((differentiable_id.sub_const 1).mul differentiable_id).differentiableOn).mul
        (differentiableOn_sawtooth_integral hN))
  have hZ_an : AnalyticOnNhd ℂ riemannZeta₁ {z : ℂ | 0 < z.re} :=
    differentiable_riemannZeta₁.differentiableOn.analyticOnNhd hopen
  have heq : RHS =ᶠ[𝓝 2] riemannZeta₁ := by
    filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds
      (by norm_num : (2 : ℂ) ∈ {z : ℂ | 1 < z.re})] with z hz
    have hz1 : z ≠ 1 := fun h ↦ by simp [h] at hz
    have hz1' : z - 1 ≠ 0 := sub_ne_zero.mpr hz1
    have hz0 : z ≠ 0 := fun h ↦ by rw [h, zero_re] at hz; linarith
    -- Prove the identity on Re z > 1
    have hO1 : (fun n : ℕ ↦ ∑ k ∈ Icc 1 n, (1 : ℂ)) =O[atTop]
        fun n ↦ (n : ℝ) ^ (1 : ℝ) := by
      refine Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun n ↦ ?_)
      simp
    have hL1 : riemannZeta z =
        z * ∫ t in Set.Ioi (1 : ℝ), (⌊t⌋₊ : ℂ) * (t : ℂ) ^ (-(z + 1)) := by
      have h := LSeries_eq_mul_integral (1 : ℕ → ℂ) (r := 1) zero_le_one hz
        (LSeriesSummable_one_iff.mpr hz) hO1
      rw [LSeries_one_eq_riemannZeta hz] at h
      rw [h]
      congr 1
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
      simp
    have hfloor_int :
        IntegrableOn (fun t : ℝ ↦ (⌊t⌋₊ : ℂ) * (t : ℂ) ^ (-(z + 1))) (Set.Ioi 1) := by
      have h := TauCeti.LSeries.integrableOn_sum_mul_cpow_of_isBigO (1 : ℕ → ℂ) hO1 hz
      refine h.congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
      simp
    have hsplit : ∫ t in Set.Ioi (1 : ℝ), (⌊t⌋₊ : ℂ) * (t : ℂ) ^ (-(z + 1)) =
        (∫ t in Set.Ioc (1 : ℝ) (N : ℝ), (⌊t⌋₊ : ℂ) * (t : ℂ) ^ (-(z + 1))) +
        (∫ t in Set.Ioi (N : ℝ), (⌊t⌋₊ : ℂ) * (t : ℂ) ^ (-(z + 1))) := by
      have hunion : Set.Ioi (1 : ℝ) = Set.Ioc (1 : ℝ) (N : ℝ) ∪ Set.Ioi (N : ℝ) :=
        (Set.Ioc_union_Ioi_eq_Ioi (by exact_mod_cast hN)).symm
      rw [hunion, setIntegral_union (Set.Ioc_disjoint_Ioi_same) measurableSet_Ioi
        (hfloor_int.mono_set (Set.Ioc_subset_Ioi_self))
        (hfloor_int.mono_set (Set.Ioi_subset_Ioi (by exact_mod_cast hN)))]
    -- Compute finite part on Ioc 1 N
    have hfin :
        z * ∫ t in Set.Ioc (1 : ℝ) (N : ℝ), (⌊t⌋₊ : ℂ) * (t : ℂ) ^ (-(z + 1)) =
          (∑ n ∈ Icc 1 N, (n : ℂ) ^ (-z)) - (N : ℂ) ^ (1 - z) := by
      have hrec : ∀ M : ℕ, 1 ≤ M →
          z * ∫ t in (1 : ℝ)..(M : ℝ), (⌊t⌋₊ : ℂ) * (t : ℂ) ^ (-(z + 1)) =
            (∑ n ∈ Icc 1 M, (n : ℂ) ^ (-z)) - (M : ℂ) ^ (1 - z) := by
        intro M hM
        induction M with
        | zero => omega
        | succ k ih =>
          rcases eq_or_ne k 0 with rfl | hk0
          · simp
          · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
            have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
            have hstep : ∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ),
                (⌊t⌋₊ : ℂ) * (t : ℂ) ^ (-(z + 1)) =
                (k : ℂ) * ∫ t in (k : ℝ)..((k : ℝ) + 1), (t : ℂ) ^ (-(z + 1)) := by
              rw [Nat.cast_succ, ← intervalIntegral.integral_const_mul]
              rw [intervalIntegral.integral_of_le (by linarith),
                intervalIntegral.integral_of_le (by linarith)]
              have hae :
                  ∀ᵐ (t : ℝ) ∂(volume.restrict (Set.Ioc (k : ℝ) ((k : ℝ) + 1))),
                    (⌊t⌋₊ : ℂ) * (t : ℂ) ^ (-(z + 1)) =
                      (k : ℂ) * (t : ℂ) ^ (-(z + 1)) := by
                have hne_pt : ({(k : ℝ) + 1} : Set ℝ)ᶜ ∈ ae volume :=
                  compl_mem_ae_iff.mpr (measure_singleton _)
                filter_upwards [ae_restrict_mem measurableSet_Ioc,
                  ae_restrict_of_ae hne_pt] with t ht hneq
                have hlt : t < (k : ℝ) + 1 := lt_of_le_of_ne ht.2 hneq
                have hfl : ⌊t⌋₊ = k := (Nat.floor_eq_iff (by linarith [ht.1])).mpr
                  ⟨ht.1.le, hlt⟩
                rw [hfl]
              exact integral_congr_ae hae
            have hpow_int : z * ∫ t in (k : ℝ)..((k : ℝ) + 1), (t : ℂ) ^ (-(z + 1)) =
                (k : ℂ) ^ (-z) - ((k : ℂ) + 1) ^ (-z) := by
              have hF : ∀ t ∈ Set.uIcc (k : ℝ) ((k : ℝ) + 1),
                  HasDerivAt (fun x : ℝ ↦ -((x : ℂ) ^ (-z)) / z)
                    ((t : ℂ) ^ (-(z + 1))) t := by
                intro t ht
                rw [Set.uIcc_of_le (by linarith)] at ht
                have ht_pos : 0 < t := hk_pos.trans_le ht.1
                have hne : -(z + 1) ≠ -1 := fun h ↦ hz0 (by linear_combination -h)
                have hd := hasDerivAt_ofReal_cpow_const' ht_pos.ne' hne
                convert hd using 1
                ext x
                rw [show -(z + 1) + 1 = -z by ring, div_neg, neg_div]
              have hci : IntervalIntegrable (fun t : ℝ ↦ (t : ℂ) ^ (-(z + 1))) volume
                  (k : ℝ) ((k : ℝ) + 1) := by
                refine ContinuousOn.intervalIntegrable fun t ht ↦ ?_
                rw [Set.uIcc_of_le (by linarith)] at ht
                exact (Complex.continuousAt_ofReal_cpow_const t (-(z + 1))
                  (Or.inr (hk_pos.trans_le ht.1).ne')).continuousWithinAt
              rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hci]
              have hcast : (((k : ℝ) + 1 : ℝ) : ℂ) = (k : ℂ) + 1 := by push_cast; ring
              rw [hcast, Complex.ofReal_natCast]
              field_simp [hz0]
              ring
            have hint1 : IntervalIntegrable
                (fun t : ℝ ↦ (⌊t⌋₊ : ℂ) * (t : ℂ) ^ (-(z + 1)))
                volume (1 : ℝ) (k : ℝ) :=
              (intervalIntegrable_iff_integrableOn_Ioc_of_le (by exact_mod_cast hk1)).mpr
                (hfloor_int.mono_set Set.Ioc_subset_Ioi_self)
            have hint2 : IntervalIntegrable
                (fun t : ℝ ↦ (⌊t⌋₊ : ℂ) * (t : ℂ) ^ (-(z + 1))) volume
                (k : ℝ) ((k + 1 : ℕ) : ℝ) :=
              (intervalIntegrable_iff_integrableOn_Ioc_of_le (by push_cast; linarith)).mpr
                (hfloor_int.mono_set fun t ht ↦ by
                  have : (1 : ℝ) ≤ k := by exact_mod_cast hk1
                  exact lt_of_le_of_lt this ht.1)
            have hassoc :
                z * ((k : ℂ) * ∫ t in (k : ℝ)..((k : ℝ) + 1), (t : ℂ) ^ (-(z + 1))) =
                (k : ℂ) * (z * ∫ t in (k : ℝ)..((k : ℝ) + 1), (t : ℂ) ^ (-(z + 1))) := by
              ring
            rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2, mul_add, ih hk1,
              hstep, hassoc, hpow_int]
            rw [show Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) by
                  ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
              Finset.sum_insert (by simp)]
            have hk_ne : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk0
            have hk1_ne : ((k : ℂ) + 1) ≠ 0 := by
              have : (0 : ℝ) < (k : ℝ) + 1 := by positivity
              exact_mod_cast this.ne'
            have hkp : (k : ℂ) ^ (1 - z) = (k : ℂ) * (k : ℂ) ^ (-z) := by
              rw [sub_eq_add_neg, Complex.cpow_add _ _ hk_ne, Complex.cpow_one]
            have hk1p :
                ((k + 1 : ℕ) : ℂ) ^ (1 - z) = ((k : ℂ) + 1) * ((k : ℂ) + 1) ^ (-z) := by
              push_cast
              rw [sub_eq_add_neg, Complex.cpow_add _ _ hk1_ne, Complex.cpow_one]
            rw [hkp, hk1p]
            push_cast
            ring
      rw [← intervalIntegral.integral_of_le (by exact_mod_cast hN : (1 : ℝ) ≤ N)]
      exact hrec N hN
    -- Compute tail part on Ioi N
    have htail : z * ∫ t in Set.Ioi (N : ℝ), (⌊t⌋₊ : ℂ) * (t : ℂ) ^ (-(z + 1)) =
        z * ((N : ℂ) ^ (1 - z) / (z - 1)) -
        z * ∫ t in Set.Ioi (N : ℝ),
          ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-(z + 1)) := by
      have ht_int : IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (-z)) (Set.Ioi (N : ℝ)) := by
        refine (integrableOn_Ioi_rpow_of_lt (by linarith : -z.re < -1) hNpos).mono'
          (aestronglyMeasurable_ofReal_cpow_Ioi hN (-z)) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        rw [Complex.norm_cpow_eq_rpow_re_of_pos (hNpos.trans ht)]; simp
      have hsub_eq : Set.EqOn (fun t : ℝ ↦ (⌊t⌋₊ : ℂ) * (t : ℂ) ^ (-(z + 1)))
          (fun t : ℝ ↦
            (t : ℂ) ^ (-z) - ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-(z + 1)))
          (Set.Ioi (N : ℝ)) := by
        intro t ht
        dsimp only
        have ht_pos : 0 < t := hNpos.trans ht
        have ht_ne : (t : ℂ) ≠ 0 := by exact_mod_cast ht_pos.ne'
        have hpow : (t : ℂ) ^ (-z) = (t : ℂ) * (t : ℂ) ^ (-(z + 1)) := by
          rw [show (-z : ℂ) = 1 + -(z + 1) by ring, Complex.cpow_add _ _ ht_ne, Complex.cpow_one]
        rw [hpow, Complex.ofReal_sub, Complex.ofReal_natCast]
        ring
      rw [setIntegral_congr_fun measurableSet_Ioi hsub_eq,
        integral_sub ht_int (integrableOn_sawtooth_mul_cpow hN (zero_lt_one.trans hz)),
        integral_Ioi_cpow_eq hN hz, mul_sub]
    rw [hsplit, mul_add, hfin, htail] at hL1
    have hzeta1 : riemannZeta₁ z = (z - 1) * riemannZeta z := by
      rw [riemannZeta_eq_inv_sub_mul hz1]; field_simp [hz1']
    rw [hzeta1, hL1]
    dsimp only [RHS]
    field_simp [hz1']
    ring
  have hident := hRHS_an.eqOn_of_preconnected_of_eventuallyEq hZ_an
    (convex_halfSpace_re_gt 0).isPreconnected
    (by norm_num : (2 : ℂ) ∈ {z : ℂ | 0 < z.re}) heq hs
  dsimp only [RHS] at hident
  rw [riemannZeta_eq_inv_sub_mul hs1, ← hident]
  have hs1' : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  field_simp [hs1']

/-- Quantitative error bound for the Euler–Maclaurin partial sum of `riemannZeta s` on
`Re s > 0`, `Im s ≠ 0`. -/
theorem norm_riemannZeta_sub_sum_le {N : ℕ} (hN : 1 ≤ N) {s : ℂ}
    (hs : 0 < s.re) (ht : s.im ≠ 0) :
    ‖riemannZeta s - ∑ n ∈ Icc 1 N, (n : ℂ) ^ (-s)‖ ≤
      (N : ℝ) ^ (1 - s.re) / |s.im| + ‖s‖ / s.re * (N : ℝ) ^ (-s.re) := by
  have hs1 : s ≠ 1 := fun h ↦ ht (by simp [h])
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [riemannZeta_eq_sum_add_div_sub_mul_integral hN hs hs1, add_sub_assoc, add_sub_cancel_left]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_div, ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hNpos]
    simp only [sub_re, one_re]
    have him : |s.im| ≤ ‖s - 1‖ := by
      simpa using Complex.abs_im_le_norm (s - 1)
    exact div_le_div_of_nonneg_left (Real.rpow_nonneg hNpos.le _) (abs_pos.mpr ht) him
  · rw [norm_mul]
    set I_saw : ℂ :=
      ∫ t in Set.Ioi (N : ℝ), ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1))
    have hint_le : ‖I_saw‖ ≤ (N : ℝ) ^ (-s.re) / s.re := by
      have hdom : IntegrableOn (fun t : ℝ ↦ t ^ (-(s.re + 1))) (Set.Ioi (N : ℝ)) :=
        integrableOn_Ioi_rpow_of_lt (by linarith) hNpos
      have hle : ‖I_saw‖ ≤ ∫ t in Set.Ioi (N : ℝ), t ^ (-(s.re + 1)) := by
        refine (norm_integral_le_integral_norm _).trans ?_
        refine setIntegral_mono_on (integrableOn_sawtooth_mul_cpow hN hs).norm hdom
          measurableSet_Ioi fun t ht ↦ ?_
        have ht_pos : 0 < t := hNpos.trans ht
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (sub_nonneg.mpr (Nat.floor_le ht_pos.le)),
          Complex.norm_cpow_eq_rpow_re_of_pos ht_pos]
        simp only [neg_re, add_re, one_re]
        exact mul_le_of_le_one_left (Real.rpow_nonneg ht_pos.le _)
          (by linarith [Nat.lt_floor_add_one t])
      refine hle.trans_eq ?_
      rw [integral_Ioi_rpow_of_lt (by linarith) hNpos]
      have h1 : -(s.re + 1) + 1 = -s.re := by ring
      rw [h1]
      ring
    calc ‖s‖ * ‖I_saw‖ ≤ ‖s‖ * ((N : ℝ) ^ (-s.re) / s.re) :=
          mul_le_mul_of_nonneg_left hint_le (norm_nonneg s)
      _ = ‖s‖ / s.re * (N : ℝ) ^ (-s.re) := by ring

/-- Crude linear growth bound on the right half-plane `Re s ≥ 1 / 2`, `|Im s| ≥ 1`:
`‖riemannZeta s‖ ≤ 4 * (1 + |s.im|) + 2 * s.re`. -/
theorem norm_riemannZeta_le_of_half_le_re {s : ℂ} (hre : (1 / 2 : ℝ) ≤ s.re)
    (him : 1 ≤ |s.im|) :
    ‖riemannZeta s‖ ≤ 4 * (1 + |s.im|) + 2 * s.re := by
  have hs_pos : 0 < s.re := by linarith
  have ht_ne : s.im ≠ 0 := by intro h; rw [h, abs_zero] at him; linarith
  have h := norm_riemannZeta_sub_sum_le (N := 1) le_rfl hs_pos ht_ne
  simp only [Nat.cast_one, Real.one_rpow, Finset.Icc_self, Finset.sum_singleton, Complex.one_cpow,
    mul_one] at h
  have hnorm_le : ‖riemannZeta s‖ ≤ 1 + (1 / |s.im| + ‖s‖ / s.re) := by
    have htri2 := norm_le_norm_sub_add (riemannZeta s) (1 : ℂ)
    rw [norm_one] at htri2
    linarith
  have hs_le : ‖s‖ ≤ s.re + |s.im| := by
    calc ‖s‖ ≤ |s.re| + |s.im| := Complex.norm_le_abs_re_add_abs_im s
      _ = s.re + |s.im| := by rw [abs_of_pos hs_pos]
  have hdiv1 : 1 / |s.im| ≤ 1 := by
    rw [div_le_one (by linarith)]; exact him
  have hdiv2 : ‖s‖ / s.re ≤ 2 * (s.re + |s.im|) := by
    calc ‖s‖ / s.re ≤ (s.re + |s.im|) / s.re := div_le_div_of_nonneg_right hs_le hs_pos.le
      _ ≤ (s.re + |s.im|) / (1 / 2) := div_le_div_of_nonneg_left (by positivity) (by norm_num) hre
      _ = 2 * (s.re + |s.im|) := by ring
  linarith

/-! ### Section 3: Stirling vertical-strip bounds for `Complex.Gamma` -/

private lemma abs_arg_le_of_re_ge {s : ℂ} (hre : (1 / 4 : ℝ) ≤ s.re) :
    |s.arg| ≤ π / 2 := by
  rw [Complex.arg_of_re_nonneg (by linarith)]
  exact abs_le.mpr ⟨Real.neg_pi_div_two_le_arcsin _, Real.arcsin_le_pi_div_two _⟩

private lemma im_mul_arg_sub_pi_div_two_abs_le {s : ℂ} (hre : 0 < s.re) :
    |s.im * s.arg - (π / 2) * (|s.im|)| ≤ s.re := by
  rcases eq_or_ne s.im 0 with him0 | him_ne
  · simp [him0, hre.le]
  · have hpos : 0 < |s.im| := abs_pos.mpr him_ne
    have hs_ne : s ≠ 0 := fun h ↦ by rw [h, zero_re] at hre; exact lt_irrefl 0 hre
    have hnorm_pos : 0 < ‖s‖ := norm_pos_iff.mpr hs_ne
    have harg_nonneg : ∀ z : ℂ, 0 < z.im → 0 ≤ z.arg := fun z hz ↦
      Complex.arg_nonneg_iff.mpr hz.le
    have hsign : s.im * s.arg = |s.im| * |s.arg| := by
      rcases lt_or_gt_of_ne him_ne with hneg | hpos'
      · have harg_neg : s.arg < 0 := Complex.arg_neg_iff.mpr hneg
        rw [abs_of_neg hneg, abs_of_neg harg_neg]; ring
      · have harg_nn : 0 ≤ s.arg := harg_nonneg s hpos'
        rw [abs_of_pos hpos', abs_of_nonneg harg_nn]
    have habs_arg_le : |s.arg| ≤ π / 2 := by
      rw [Complex.arg_of_re_nonneg hre.le]
      exact abs_le.mpr ⟨Real.neg_pi_div_two_le_arcsin _, Real.arcsin_le_pi_div_two _⟩
    have hsin_abs : Real.sin |s.arg| = |s.im| / ‖s‖ := by
      rcases lt_or_gt_of_ne him_ne with hneg | hpos'
      · have harg_neg : s.arg < 0 := Complex.arg_neg_iff.mpr hneg
        rw [abs_of_neg harg_neg, Real.sin_neg, Complex.sin_arg, abs_of_neg hneg, neg_div]
      · have harg_nn : 0 ≤ s.arg := harg_nonneg s hpos'
        rw [abs_of_nonneg harg_nn, Complex.sin_arg, abs_of_pos hpos']
    have hcos_abs : Real.cos |s.arg| = s.re / ‖s‖ := by
      rw [Real.cos_abs, Complex.cos_arg hs_ne]
    set θ : ℝ := π / 2 - |s.arg|
    have hθ_nonneg : 0 ≤ θ := by dsimp only [θ]; linarith
    have hθ_lt : θ < π / 2 := by
      have harg_pos : 0 < |s.arg| := by
        by_contra h0
        have hzero : |s.arg| = 0 := le_antisymm (not_lt.mp h0) (abs_nonneg _)
        rw [hzero, Real.sin_zero] at hsin_abs
        exact (div_pos hpos hnorm_pos).ne' hsin_abs.symm
      dsimp only [θ]; linarith
    have htan_θ : Real.tan θ = s.re / |s.im| := by
      rw [Real.tan_eq_sin_div_cos, Real.sin_pi_div_two_sub, Real.cos_pi_div_two_sub,
        hcos_abs, hsin_abs, div_div_div_cancel_right₀ hnorm_pos.ne']
    have hθ_eq : θ = Real.arctan (s.re / |s.im|) := by
      rw [← htan_θ, Real.arctan_tan (by linarith [Real.pi_pos]) hθ_lt]
    rw [hsign, show |s.im| * |s.arg| - π / 2 * |s.im| = -(|s.im| * θ) by ring, abs_neg,
      abs_of_nonneg (mul_nonneg hpos.le hθ_nonneg), hθ_eq]
    have harctan : Real.arctan (s.re / |s.im|) ≤ s.re / |s.im| := by
      have hderiv : ∀ x ∈ Set.Icc (0 : ℝ) (s.re / |s.im|),
          HasDerivAt (fun u : ℝ ↦ u - Real.arctan u) (1 - 1 / (1 + x ^ 2)) x := fun x _ ↦
        (hasDerivAt_id x).sub (Real.hasDerivAt_arctan x)
      have hmono : MonotoneOn (fun u : ℝ ↦ u - Real.arctan u) (Set.Icc 0 (s.re / |s.im|)) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
          (fun x _ ↦ (continuousAt_id.sub Real.continuous_arctan.continuousAt).continuousWithinAt)
          (fun x hx ↦ (hderiv x (interior_subset hx)).differentiableAt.differentiableWithinAt)
          fun x hx ↦ ?_
        rw [(hderiv x (interior_subset hx)).deriv, one_div]
        have : (1 + x ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg x])
        linarith
      have h0 := hmono (Set.left_mem_Icc.mpr (div_pos hre hpos).le)
        (Set.right_mem_Icc.mpr (div_pos hre hpos).le) (div_pos hre hpos).le
      simp only [Real.arctan_zero, sub_zero] at h0
      linarith
    calc |s.im| * Real.arctan (s.re / |s.im|) ≤ |s.im| * (s.re / |s.im|) :=
            mul_le_mul_of_nonneg_left harctan hpos.le
      _ = s.re := mul_div_cancel₀ s.re hpos.ne'

/-- Explicit two-sided Stirling bound for `Complex.Gamma s` on any vertical strip
`1 / 4 ≤ s.re ≤ B`: there exist constants `0 < c₁ ≤ c₂` depending only on `B` bounding
`‖Complex.Gamma s‖` by `(1 + |s.im|) ^ (s.re - 1/2) * exp (-π * |s.im| / 2)`. -/
theorem exists_stirling_bounds_on_strip {B : ℝ} (hB : (1 / 4 : ℝ) ≤ B) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ s : ℂ, (1 / 4 : ℝ) ≤ s.re → s.re ≤ B →
        c₁ * (1 + |s.im|) ^ (s.re - 1 / 2) * Real.exp (-π * |s.im| / 2) ≤
          ‖Complex.Gamma s‖ ∧
        ‖Complex.Gamma s‖ ≤
          c₂ * (1 + |s.im|) ^ (s.re - 1 / 2) * Real.exp (-π * |s.im| / 2) := by
  -- Use `TauCeti.abs_log_norm_Gamma_sub_stirling_lt` with `δ = π / 2`!
  -- Since `1/4 ≤ s.re`, `|s.arg| ≤ π / 2 = π - π / 2`, and `‖s‖ ≥ 1/4`.
  set K : ℝ := 8 + 2 * B + |Real.log (2 * π) / 2| + (B + 1) * (Real.log (B + 1) + Real.log 8)
  refine ⟨Real.exp (-K), Real.exp K, Real.exp_pos _, Real.exp_pos _, fun s hs_lo hs_hi ↦ ?_⟩
  have hs_pos : 0 < s.re := by linarith
  have hs_ne : s ≠ 0 := fun h ↦ by rw [h, zero_re] at hs_lo; linarith
  have hnorm_lo : (1 / 4 : ℝ) ≤ ‖s‖ :=
    hs_lo.trans (le_trans (le_abs_self _) (Complex.abs_re_le_norm s))
  have hst : |Real.log ‖Complex.Gamma s‖ -
      ((s.re - 1 / 2) * Real.log ‖s‖ - s.im * s.arg - s.re + Real.log (2 * π) / 2)| ≤
      2 / ‖s‖ := by
    have hlt := TauCeti.abs_log_norm_Gamma_sub_stirling_lt (s := s) (δ := π / 2)
      (by positivity)
      (by rw [show π - π / 2 = π / 2 by ring]; exact abs_arg_le_of_re_ge hs_lo) hs_ne
    have hsin : Real.sin (π / 2 / 2) ^ 2 = 1 / 2 := by
      rw [show (π / 2 / 2 : ℝ) = π / 4 by ring, Real.sin_pi_div_four, div_pow,
        Real.sq_sqrt (by norm_num)]
      norm_num
    rw [hsin] at hlt
    refine hlt.le.trans ?_
    have hns : (0 : ℝ) < ‖s‖ := by linarith
    rw [div_le_div_iff₀ (by positivity) hns]
    linarith
  have h2div : 2 / ‖s‖ ≤ 8 := by
    rw [div_le_iff₀ (by linarith)]; linarith
  have harg := im_mul_arg_sub_pi_div_two_abs_le hs_pos
  -- Compare `Real.log ‖s‖` with `Real.log (1 + |s.im|)`
  have hnorm_upper : ‖s‖ ≤ (B + 1) * (1 + |s.im|) := by
    have h1 : ‖s‖ ≤ s.re + |s.im| := by
      calc ‖s‖ ≤ |s.re| + |s.im| := Complex.norm_le_abs_re_add_abs_im s
        _ = s.re + |s.im| := by rw [abs_of_pos hs_pos]
    nlinarith [abs_nonneg s.im]
  have hnorm_lower : (1 / 8 : ℝ) * (1 + |s.im|) ≤ ‖s‖ := by
    have h1 : (1 / 4 : ℝ) ≤ ‖s‖ := hnorm_lo
    have h2 : |s.im| ≤ ‖s‖ := Complex.abs_im_le_norm s
    linarith
  have hlog_diff :
      |Real.log ‖s‖ - Real.log (1 + |s.im|)| ≤ Real.log (B + 1) + Real.log 8 := by
    have h1 : Real.log ‖s‖ - Real.log (1 + |s.im|) ≤ Real.log (B + 1) := by
      rw [← Real.log_div (by linarith) (by positivity)]
      exact Real.log_le_log (div_pos (by linarith) (by positivity))
        ((div_le_iff₀ (by positivity)).mpr hnorm_upper)
    have h2 : -(Real.log 8) ≤ Real.log ‖s‖ - Real.log (1 + |s.im|) := by
      rw [← Real.log_div (by linarith) (by positivity), ← Real.log_inv]
      refine Real.log_le_log (by norm_num) ?_
      rw [le_div_iff₀ (by positivity)]
      linarith
    have hlogB : 0 ≤ Real.log (B + 1) := Real.log_nonneg (by linarith)
    have hlog8 : 0 ≤ Real.log 8 := Real.log_nonneg (by norm_num)
    rw [abs_le]
    constructor <;> linarith
  have hcoeff_abs : |s.re - 1 / 2| ≤ B + 1 := by
    rw [abs_le]; constructor <;> linarith
  have hlog_err : |Real.log ‖Complex.Gamma s‖ -
      ((s.re - 1 / 2) * Real.log (1 + |s.im|) - π * |s.im| / 2)| ≤ K := by
    have h1 := (abs_sub_le_iff.mp hst)
    have h2 := abs_le.mp harg
    have h3 : |(s.re - 1 / 2) * (Real.log ‖s‖ - Real.log (1 + |s.im|))| ≤
        (B + 1) * (Real.log (B + 1) + Real.log 8) := by
      rw [abs_mul]
      exact mul_le_mul hcoeff_abs hlog_diff (abs_nonneg _) (by linarith)
    have h3' := abs_le.mp h3
    have h4 : |Real.log (2 * π) / 2| ≥ Real.log (2 * π) / 2 := le_abs_self _
    have h4' : -|Real.log (2 * π) / 2| ≤ Real.log (2 * π) / 2 := neg_abs_le _
    rw [abs_le]
    dsimp only [K]
    constructor <;> linarith
  have hGamma_ne : Complex.Gamma s ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hs_pos
  have hGamma_pos : 0 < ‖Complex.Gamma s‖ := norm_pos_iff.mpr hGamma_ne
  have hexp_eq : (1 + |s.im|) ^ (s.re - 1 / 2) * Real.exp (-π * |s.im| / 2) =
      Real.exp ((s.re - 1 / 2) * Real.log (1 + |s.im|) - π * |s.im| / 2) := by
    rw [Real.rpow_def_of_pos (by positivity), ← Real.exp_add]
    congr 1; ring
  have hbounds := abs_le.mp hlog_err
  constructor
  · rw [mul_assoc, hexp_eq, ← Real.exp_add, ← Real.exp_log hGamma_pos]
    exact Real.exp_le_exp.mpr (by linarith)
  · rw [mul_assoc, hexp_eq, ← Real.exp_add, ← Real.exp_log hGamma_pos]
    exact Real.exp_le_exp.mpr (by linarith)

/-- Ratio bound for `π^{-w} (Γ((s + w)/2) / Γ(s/2))^2` on `s = 1/2 + i t`, `0 ≤ Re w ≤ B`,
needed for the smoothed approximate functional equation of `ζ(s)^2`. -/
theorem exists_norm_gamma_ratio_sq_le {B : ℝ} (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∀ (t : ℝ) (w : ℂ), 0 ≤ w.re → w.re ≤ B →
      ‖(π : ℂ) ^ (-w) * (Complex.Gamma (((1 / 2 : ℂ) + (t : ℂ) * I + w) / 2) /
          Complex.Gamma (((1 / 2 : ℂ) + (t : ℂ) * I) / 2)) ^ 2‖ ≤
        C * (1 + |t|) ^ w.re * (1 + |w.im|) ^ (w.re + 1 / 2) * Real.exp (π * |w.im| / 2) := by
  obtain ⟨c₁, c₂, hc₁, hc₂, hst⟩ :=
    exists_stirling_bounds_on_strip (B := (1 / 2 + B) / 2) (by linarith)
  refine ⟨(c₂ / c₁) ^ 2 * max 1 (π ^ (-B)), by positivity, fun t w hw_lo hw_hi ↦ ?_⟩
  set s : ℂ := (1 / 2 : ℂ) + (t : ℂ) * I
  have hs_re : (s / 2).re = 1 / 4 := by simp [s]; norm_num
  have hs_im : (s / 2).im = t / 2 := by simp [s]
  have hsw_re : ((s + w) / 2).re = 1 / 4 + w.re / 2 := by simp [s]; ring
  have hsw_im : ((s + w) / 2).im = (t + w.im) / 2 := by simp [s]
  have hlo := (hst (s / 2) (by linarith) (by linarith)).1
  have hhi := (hst ((s + w) / 2) (by linarith) (by linarith)).2
  rw [hs_re, hs_im] at hlo
  rw [hsw_re, hsw_im] at hhi
  have hden_pos : 0 < ‖Complex.Gamma (s / 2)‖ :=
    lt_of_lt_of_le (by positivity) hlo
  have hratio : ‖Complex.Gamma ((s + w) / 2) / Complex.Gamma (s / 2)‖ ≤
      (c₂ / c₁) * (1 + |t|) ^ (w.re / 2) * (1 + |w.im|) ^ (w.re / 2 + 1 / 4) *
        Real.exp (π * |w.im| / 4) := by
    rw [norm_div]
    have hquot := div_le_div₀ (by positivity) hhi (by positivity) hlo
    refine hquot.trans ?_
    have h_abs1 : 1 + |(t + w.im) / 2| ≤ (1 + |t|) * (1 + |w.im|) := by
      rw [abs_div, show |(2 : ℝ)| = 2 by norm_num]
      have := abs_add_le t w.im
      nlinarith [abs_nonneg t, abs_nonneg w.im]
    have h_abs2 : 1 + |t / 2| ≤ (1 + |w.im|) * (1 + |(t + w.im) / 2|) := by
      rw [abs_div, abs_div, show |(2 : ℝ)| = 2 by norm_num]
      have htri : |t| ≤ |t + w.im| + |w.im| := by
        calc |t| = |(t + w.im) - w.im| := by ring_nf
          _ ≤ |t + w.im| + |w.im| := abs_sub _ _
      nlinarith [abs_nonneg t, abs_nonneg (t + w.im), abs_nonneg w.im]
    have hpow1 : (1 + |(t + w.im) / 2|) ^ (w.re / 2) ≤
        (1 + |t|) ^ (w.re / 2) * (1 + |w.im|) ^ (w.re / 2) := by
      rw [← Real.mul_rpow (by positivity) (by positivity)]
      exact Real.rpow_le_rpow (by positivity) h_abs1 (by linarith)
    have hpow2 : (1 + |t / 2|) ^ (1 / 4 : ℝ) / (1 + |(t + w.im) / 2|) ^ (1 / 4 : ℝ) ≤
        (1 + |w.im|) ^ (1 / 4 : ℝ) := by
      rw [div_le_iff₀ (by positivity), ← Real.mul_rpow (by positivity) (by positivity)]
      exact Real.rpow_le_rpow (by positivity) h_abs2 (by norm_num)
    have hexp_ratio : Real.exp (-π * |(t + w.im) / 2| / 2) / Real.exp (-π * |t / 2| / 2) ≤
        Real.exp (π * |w.im| / 4) := by
      rw [← Real.exp_sub]
      refine Real.exp_le_exp.mpr ?_
      rw [abs_div, abs_div, show |(2 : ℝ)| = 2 by norm_num]
      have htri : |t| - |t + w.im| ≤ |w.im| := by
        have h2 : |t| ≤ |t + w.im| + |w.im| := by
          calc |t| = |(t + w.im) - w.im| := by ring_nf
            _ ≤ |t + w.im| + |w.im| := abs_sub _ _
        linarith
      nlinarith [Real.pi_pos]
    have hsplit : (1 + |(t + w.im) / 2|) ^ (1 / 4 + w.re / 2 - 1 / 2) =
        (1 + |(t + w.im) / 2|) ^ (w.re / 2) / (1 + |(t + w.im) / 2|) ^ (1 / 4 : ℝ) := by
      rw [show (1 / 4 : ℝ) + w.re / 2 - 1 / 2 = w.re / 2 - 1 / 4 by ring,
        Real.rpow_sub (by positivity)]
    have hsplit2 : (1 + |t / 2|) ^ ((1 / 4 : ℝ) - 1 / 2) =
        ((1 + |t / 2|) ^ (1 / 4 : ℝ))⁻¹ := by
      rw [show (1 / 4 : ℝ) - 1 / 2 = -(1 / 4 : ℝ) by norm_num, Real.rpow_neg (by positivity)]
    rw [hsplit, hsplit2]
    have hrearr :
        c₂ * ((1 + |(t + w.im) / 2|) ^ (w.re / 2) / (1 + |(t + w.im) / 2|) ^ (1 / 4 : ℝ)) *
          Real.exp (-π * |(t + w.im) / 2| / 2) /
        (c₁ * ((1 + |t / 2|) ^ (1 / 4 : ℝ))⁻¹ * Real.exp (-π * |t / 2| / 2)) =
        (c₂ / c₁) * (1 + |(t + w.im) / 2|) ^ (w.re / 2) *
          ((1 + |t / 2|) ^ (1 / 4 : ℝ) / (1 + |(t + w.im) / 2|) ^ (1 / 4 : ℝ)) *
          (Real.exp (-π * |(t + w.im) / 2| / 2) / Real.exp (-π * |t / 2| / 2)) := by
      have ha : (1 + |(t + w.im) / 2|) ^ (1 / 4 : ℝ) ≠ 0 := by positivity
      have hb : (1 + |t / 2|) ^ (1 / 4 : ℝ) ≠ 0 := by positivity
      have hc : Real.exp (-π * |t / 2| / 2) ≠ 0 := (Real.exp_pos _).ne'
      field_simp [hc₁.ne', ha, hb, hc]
    rw [hrearr]
    calc (c₂ / c₁) * (1 + |(t + w.im) / 2|) ^ (w.re / 2) *
          ((1 + |t / 2|) ^ (1 / 4 : ℝ) / (1 + |(t + w.im) / 2|) ^ (1 / 4 : ℝ)) *
          (Real.exp (-π * |(t + w.im) / 2| / 2) / Real.exp (-π * |t / 2| / 2))
        ≤ (c₂ / c₁) * ((1 + |t|) ^ (w.re / 2) * (1 + |w.im|) ^ (w.re / 2)) *
          (1 + |w.im|) ^ (1 / 4 : ℝ) * Real.exp (π * |w.im| / 4) := by
          gcongr
      _ = (c₂ / c₁) * (1 + |t|) ^ (w.re / 2) * (1 + |w.im|) ^ (w.re / 2 + 1 / 4) *
          Real.exp (π * |w.im| / 4) := by
          rw [Real.rpow_add (by positivity)]; ring
  have hpi : ‖(π : ℂ) ^ (-w)‖ ≤ max 1 (π ^ (-B)) := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos, neg_re]
    refine (Real.rpow_le_rpow_of_exponent_le (by linarith [Real.two_le_pi])
      (neg_nonpos.mpr hw_lo)).trans ?_
    rw [Real.rpow_zero]
    exact le_max_left _ _
  rw [norm_mul, norm_pow]
  calc ‖(π : ℂ) ^ (-w)‖ * ‖Complex.Gamma ((s + w) / 2) / Complex.Gamma (s / 2)‖ ^ 2
      ≤ max 1 (π ^ (-B)) * ((c₂ / c₁) * (1 + |t|) ^ (w.re / 2) *
          (1 + |w.im|) ^ (w.re / 2 + 1 / 4) * Real.exp (π * |w.im| / 4)) ^ 2 := by
        gcongr
    _ = (c₂ / c₁) ^ 2 * max 1 (π ^ (-B)) * (1 + |t|) ^ w.re *
          (1 + |w.im|) ^ (w.re + 1 / 2) * Real.exp (π * |w.im| / 2) := by
        have h1 : ((1 + |t|) ^ (w.re / 2)) ^ 2 = (1 + |t|) ^ w.re := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; congr 1; ring
        have h2 : ((1 + |w.im|) ^ (w.re / 2 + 1 / 4)) ^ 2 = (1 + |w.im|) ^ (w.re + 1 / 2) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; congr 1; ring
        have h3 : (Real.exp (π * |w.im| / 4)) ^ 2 = Real.exp (π * |w.im| / 2) := by
          rw [sq, ← Real.exp_add]; congr 1; ring
        calc max 1 (π ^ (-B)) * ((c₂ / c₁) * (1 + |t|) ^ (w.re / 2) *
              (1 + |w.im|) ^ (w.re / 2 + 1 / 4) * Real.exp (π * |w.im| / 4)) ^ 2
            = (c₂ / c₁) ^ 2 * max 1 (π ^ (-B)) * ((1 + |t|) ^ (w.re / 2)) ^ 2 *
              ((1 + |w.im|) ^ (w.re / 2 + 1 / 4)) ^ 2 * (Real.exp (π * |w.im| / 4)) ^ 2 := by ring
          _ = _ := by rw [h1, h2, h3]

/-! ### Section 4: Functional-equation growth and imaginary-axis convexity bound -/

/-- Upper bound for the functional-equation factor `2 * (2π)^{-s} * Γ(s) * cos(π s / 2)`
on `1 / 2 ≤ Re s ≤ B`. -/
theorem exists_norm_chi_factor_le {B : ℝ} (hB : (1 / 2 : ℝ) ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, (1 / 2 : ℝ) ≤ s.re → s.re ≤ B →
      ‖(2 : ℂ) * (2 * (π : ℂ)) ^ (-s) * Complex.Gamma s * Complex.cos (π * s / 2)‖ ≤
        C * (1 + |s.im|) ^ (s.re - 1 / 2) := by
  obtain ⟨_, c₂, _, hc₂, hst⟩ := exists_stirling_bounds_on_strip (B := B) (by linarith)
  refine ⟨2 * c₂, by positivity, fun s hs_lo hs_hi ↦ ?_⟩
  have hGamma := (hst s (by linarith) hs_hi).2
  have h2pi : ‖(2 * (π : ℂ)) ^ (-s)‖ ≤ 1 := by
    have h2pi_pos : (0 : ℝ) < 2 * π := by positivity
    rw [show (2 * (π : ℂ)) = ((2 * π : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_cpow_eq_rpow_re_of_pos h2pi_pos, neg_re]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Real.two_le_pi]) (by linarith)
  have hcos : ‖Complex.cos (π * s / 2)‖ ≤ Real.exp (π * |s.im| / 2) := by
    rw [Complex.cos]
    have him1 : (π * s / 2 * I).re = -(π * s.im / 2) := by
      simp [Complex.mul_re, Complex.div_ofNat_re]
    have him2 : (-(π * s / 2) * I).re = π * s.im / 2 := by
      simp [Complex.mul_re, Complex.div_ofNat_re]
    calc ‖(Complex.exp (π * s / 2 * I) + Complex.exp (-(π * s / 2) * I)) / 2‖
        = ‖Complex.exp (π * s / 2 * I) + Complex.exp (-(π * s / 2) * I)‖ / 2 := by
            rw [norm_div, Complex.norm_ofNat]
      _ ≤ (‖Complex.exp (π * s / 2 * I)‖ + ‖Complex.exp (-(π * s / 2) * I)‖) / 2 := by
            gcongr; exact norm_add_le _ _
      _ = (Real.exp (-(π * s.im / 2)) + Real.exp (π * s.im / 2)) / 2 := by
            rw [Complex.norm_exp, Complex.norm_exp, him1, him2]
      _ ≤ (Real.exp (π * |s.im| / 2) + Real.exp (π * |s.im| / 2)) / 2 := by
            gcongr
            · have : -s.im ≤ |s.im| := neg_le_abs s.im
              nlinarith [Real.pi_pos]
            · have : s.im ≤ |s.im| := le_abs_self s.im
              nlinarith [Real.pi_pos]
      _ = Real.exp (π * |s.im| / 2) := by ring
  rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat]
  calc 2 * ‖(2 * (π : ℂ)) ^ (-s)‖ * ‖Complex.Gamma s‖ * ‖Complex.cos (π * s / 2)‖
      ≤ 2 * 1 * (c₂ * (1 + |s.im|) ^ (s.re - 1 / 2) * Real.exp (-π * |s.im| / 2)) *
          Real.exp (π * |s.im| / 2) := by gcongr
    _ = 2 * c₂ * (1 + |s.im|) ^ (s.re - 1 / 2) *
          (Real.exp (-π * |s.im| / 2) * Real.exp (π * |s.im| / 2)) := by ring
    _ = 2 * c₂ * (1 + |s.im|) ^ (s.re - 1 / 2) := by
          rw [← Real.exp_add, show -π * |s.im| / 2 + π * |s.im| / 2 = 0 by ring, Real.exp_zero,
            mul_one]

/-- Polynomial vertical-strip bound for `riemannZeta` on any strip `a ≤ s.re ≤ b` at height
`1 ≤ |s.im|`. -/
theorem exists_norm_riemannZeta_le_on_strip (a b : ℝ) :
    ∃ C A : ℝ, 0 < C ∧ 0 ≤ A ∧ ∀ s : ℂ, a ≤ s.re → s.re ≤ b → 1 ≤ |s.im| →
      ‖riemannZeta s‖ ≤ C * (1 + |s.im|) ^ A := by
  set B : ℝ := max (1 / 2) (max b (1 - a))
  obtain ⟨Cχ, hCχ, hχ⟩ := exists_norm_chi_factor_le (B := B) (le_max_left _ _)
  set C₀ : ℝ := max (4 + 2 * B) (Cχ * (4 + 2 * B))
  set A₀ : ℝ := max 1 (B + 1 / 2)
  refine ⟨C₀, A₀, by positivity, by positivity, fun s hsa hsb him ↦ ?_⟩
  rcases le_or_gt (1 / 2 : ℝ) s.re with hge | hlt
  · have h1 := norm_riemannZeta_le_of_half_le_re hge him
    have hsb' : s.re ≤ B := hsb.trans ((le_max_left _ _).trans (le_max_right _ _))
    have hbase : 1 ≤ 1 + |s.im| := by linarith [abs_nonneg s.im]
    calc ‖riemannZeta s‖ ≤ 4 * (1 + |s.im|) + 2 * B * (1 + |s.im|) := by
            nlinarith [abs_nonneg s.im]
      _ = (4 + 2 * B) * (1 + |s.im|) ^ (1 : ℝ) := by rw [Real.rpow_one]; ring
      _ ≤ C₀ * (1 + |s.im|) ^ A₀ := by
            gcongr
            · exact le_max_left _ _
            · exact le_max_left _ _
  · -- Use functional equation `ζ(s) = χ(1 - s) * ζ(1 - s)`
    set w : ℂ := 1 - s
    have hw_re_lo : (1 / 2 : ℝ) ≤ w.re := by simp [w]; linarith
    have hw_re_hi : w.re ≤ B := by
      simp only [w, sub_re, one_re]
      exact (by linarith : 1 - s.re ≤ 1 - a).trans ((le_max_right _ _).trans (le_max_right _ _))
    have hw_im : |w.im| = |s.im| := by simp [w]
    have hw_not_neg : ∀ n : ℕ, w ≠ -n := fun n h ↦ by
      have := congrArg Complex.re h
      simp only [neg_re, natCast_re] at this
      linarith [Nat.cast_nonneg (α := ℝ) n]
    have hw_ne_one : w ≠ 1 := fun h ↦ by
      have := congrArg Complex.im h
      simp only [w, sub_im, one_im, zero_sub, neg_eq_zero] at this
      rw [this, abs_zero] at him; linarith
    have hfe := riemannZeta_one_sub hw_not_neg hw_ne_one
    rw [show 1 - w = s by simp [w]] at hfe
    rw [hfe, norm_mul]
    have hχ_bd := hχ w hw_re_lo hw_re_hi
    have hζ_bd := norm_riemannZeta_le_of_half_le_re hw_re_lo (by rwa [hw_im])
    rw [hw_im] at hχ_bd hζ_bd
    have hbase : 1 ≤ 1 + |s.im| := by linarith [abs_nonneg s.im]
    calc ‖(2 : ℂ) * (2 * (π : ℂ)) ^ (-w) * Complex.Gamma w * Complex.cos (π * w / 2)‖ *
          ‖riemannZeta w‖
        ≤ (Cχ * (1 + |s.im|) ^ (w.re - 1 / 2)) * ((4 + 2 * B) * (1 + |s.im|)) := by
          gcongr; nlinarith [abs_nonneg s.im]
      _ = (Cχ * (4 + 2 * B)) * (1 + |s.im|) ^ (w.re + 1 / 2) := by
          rw [show (1 + |s.im|) ^ (w.re + 1 / 2) =
            (1 + |s.im|) ^ (w.re - 1 / 2) * (1 + |s.im|) by
              rw [show w.re + 1 / 2 = (w.re - 1 / 2) + 1 by ring,
                Real.rpow_add (by positivity), Real.rpow_one]]
          ring
      _ ≤ C₀ * (1 + |s.im|) ^ A₀ := by
          gcongr
          · exact le_max_right _ _
          · exact (by linarith : w.re + 1 / 2 ≤ B + 1 / 2).trans (le_max_right _ _)

/-- **Convexity bound on the imaginary axis**: there exists an absolute constant `C > 0` such
that for all `t : ℝ`,
`‖riemannZeta (t * I)‖ ≤ C * (1 + |t|) ^ (1 / 2 : ℝ) * Real.log (2 + |t|)`. -/
theorem exists_norm_riemannZeta_im_le :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ,
      ‖riemannZeta ((t : ℂ) * I)‖ ≤ C * (1 + |t|) ^ (1 / 2 : ℝ) * Real.log (2 + |t|) := by
  -- Get Stirling functional-equation constant on `[1/2, 2]`
  obtain ⟨Cχ, hCχ, hχ⟩ := exists_norm_chi_factor_le (B := 2) (by norm_num)
  -- Get polynomial bound on `[-1/2, 3/2]` for `|Im s| ≥ 1`
  obtain ⟨Cs, As, hCs, hAs, hstrip⟩ := exists_norm_riemannZeta_le_on_strip (-1 / 2) (3 / 2)
  -- Compact bound for `riemannZeta₁` on `[-1/2, 3/2] × [-2, 2]`
  have hcomp : IsCompact (Set.Icc (-1 / 2 : ℝ) (3 / 2) ×ℂ Set.Icc (-2 : ℝ) 2) :=
    isCompact_Icc.reProdIm isCompact_Icc
  obtain ⟨M₀, hM₀⟩ := hcomp.exists_bound_of_continuousOn
    differentiable_riemannZeta₁.continuous.continuousOn
  set M₁ : ℝ := max 1 M₀
  -- Compact bound for `riemannZeta (t * I)` on `|t| ≤ 3`
  have hcomp0 : IsCompact (Set.Icc (-3 : ℝ) 3) := isCompact_Icc
  have hcont0 :
      ContinuousOn (fun t : ℝ ↦ riemannZeta ((t : ℂ) * I)) (Set.Icc (-3 : ℝ) 3) := by
    intro t _
    have hne : (t : ℂ) * I ≠ 1 := fun h ↦ by
      have := congrArg Complex.re h; simp at this
    exact ((differentiableAt_riemannZeta hne).continuousAt.comp
      (f := fun u : ℝ ↦ (u : ℂ) * I) (by fun_prop)).continuousWithinAt
  obtain ⟨M₂, hM₂⟩ := hcomp0.exists_bound_of_continuousOn hcont0
  -- Gaussian peak bound: `∀ u ≥ 0, exp (-u^2) * (1 + u) ≤ 2`
  have hgauss : ∀ u : ℝ, 0 ≤ u → Real.exp (-(u ^ 2)) * (1 + u) ≤ 2 := by
    intro u hu
    have h1 : 1 + u ^ 2 ≤ Real.exp (u ^ 2) := by
      linarith [Real.add_one_le_exp (u ^ 2)]
    have h2 : 1 + u ≤ 2 * (1 + u ^ 2) := by nlinarith [sq_nonneg (u - 1)]
    rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)]
    linarith
  set C_big : ℝ := max (M₂ / Real.log 2 + 1)
    (2 * Real.exp 4 * max 1 (Cχ * 2) * (2 * Real.exp 1) * 4)
  refine ⟨C_big, by positivity, fun t ↦ ?_⟩
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog_ge : Real.log 2 ≤ Real.log (2 + |t|) :=
    Real.log_le_log zero_lt_two (by linarith [abs_nonneg t])
  by_cases ht3 : |t| ≤ 3
  · have hmem : t ∈ Set.Icc (-3 : ℝ) 3 := abs_le.mp ht3
    have hb := hM₂ t hmem
    have hpow1 : (1 : ℝ) ≤ (1 + |t|) ^ (1 / 2 : ℝ) :=
      Real.one_le_rpow (by linarith [abs_nonneg t]) (by norm_num)
    calc ‖riemannZeta ((t : ℂ) * I)‖ ≤ M₂ := hb
      _ ≤ (M₂ / Real.log 2 + 1) * 1 * Real.log 2 := by
          have : M₂ / Real.log 2 * Real.log 2 = M₂ := div_mul_cancel₀ M₂ hlog2.ne'
          nlinarith
      _ ≤ C_big * (1 + |t|) ^ (1 / 2 : ℝ) * Real.log (2 + |t|) := by
          gcongr
          exact le_max_left _ _
  · push Not at ht3
    set δ : ℝ := 1 / (2 * Real.log (2 + |t|))
    have hlog_gt1 : 1 < Real.log (2 + |t|) := by
      have : Real.exp 1 < 2 + |t| := by linarith [Real.exp_one_lt_d9]
      simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) this
    have hδ_pos : 0 < δ := by positivity
    have hδ_le : δ ≤ 1 / 2 := by
      dsimp only [δ]
      rw [div_le_iff₀ (by positivity)]
      linarith
    -- Define `h z = exp ((z - t * I)^2) * riemannZeta₁ z / (z + 2)` on strip `[-δ, 1 + δ]`
    set h : ℂ → ℂ := fun z ↦
      Complex.exp ((z - (t : ℂ) * I) ^ 2) * riemannZeta₁ z / (z + 2)
    have ha_lt_b : -δ < 1 + δ := by linarith
    have h_diff_strip : DifferentiableOn ℂ h (Complex.re ⁻¹' Set.Icc (-δ) (1 + δ)) := by
      intro z hz
      have hz2 : z + 2 ≠ 0 := fun h0 ↦ by
        have := congrArg Complex.re h0
        simp only [add_re, re_ofNat, zero_re] at this
        have : -δ ≤ z.re := hz.1
        linarith
      refine DifferentiableAt.differentiableWithinAt ?_
      exact (((differentiableAt_id.sub_const _).pow 2).cexp.mul
        (differentiable_riemannZeta₁ z)).div (differentiableAt_id.add_const 2) hz2
    have h_diffCont : DiffContOnCl ℂ h (Complex.re ⁻¹' Set.Ioo (-δ) (1 + δ)) := by
      have hcl : closure (Complex.re ⁻¹' Set.Ioo (-δ) (1 + δ)) ⊆
          Complex.re ⁻¹' Set.Icc (-δ) (1 + δ) := by
        refine closure_minimal (Set.preimage_mono Set.Ioo_subset_Icc_self) ?_
        exact isClosed_Icc.preimage Complex.continuous_re
      exact ⟨h_diff_strip.mono (Set.preimage_mono Set.Ioo_subset_Icc_self),
        (h_diff_strip.continuousOn).mono hcl⟩
    -- Helper bound on `‖(w - 1) / (w + 2)‖ ≤ 1` for `w.re ≥ -1/2`
    have hrat_le : ∀ w : ℂ, (-1 / 2 : ℝ) ≤ w.re → ‖(w - 1) / (w + 2)‖ ≤ 1 := by
      intro w hw
      rw [norm_div, div_le_one (by
        rw [norm_pos_iff]; intro h0; have := congrArg Complex.re h0; simp at this; linarith)]
      rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm,
        Complex.normSq_apply, Complex.normSq_apply]
      simp only [sub_re, one_re, sub_im, one_im, sub_zero, add_re, re_ofNat, add_im, im_ofNat,
        add_zero]
      nlinarith
    -- Growth bound on strip `[-δ, 1 + δ]`
    have h_growth : ∃ A B : ℝ,
        h =O[Bornology.cobounded ℂ ⊓ 𝓟 (Complex.re ⁻¹' Set.Ioo (-δ) (1 + δ))]
          (fun w ↦ Real.exp (B * ‖w‖ ^ A)) := by
      refine ⟨1, As, Asymptotics.IsBigO.of_bound (Real.exp 4 * (M₁ + Cs * 2 ^ As)) ?_⟩
      rw [Filter.eventually_inf_principal]
      filter_upwards [tendsto_norm_cobounded_atTop.eventually_ge_atTop (1 : ℝ)]
        with w hw_norm hw_mem
      have hw_re_lo : (-1 / 2 : ℝ) ≤ w.re := by linarith [hw_mem.1]
      have hw_re_hi : w.re ≤ 3 / 2 := by linarith [hw_mem.2]
      have hexp_bd : ‖Complex.exp ((w - (t : ℂ) * I) ^ 2)‖ ≤ Real.exp 4 := by
        rw [Complex.norm_exp]
        refine Real.exp_le_exp.mpr ?_
        have hsq : ((w - (t : ℂ) * I) ^ 2).re = w.re ^ 2 - (w.im - t) ^ 2 := by
          simp [sq, Complex.mul_re]
        rw [hsq]
        nlinarith [sq_nonneg (w.im - t)]
      have hzeta_bd : ‖riemannZeta₁ w / (w + 2)‖ ≤ M₁ + Cs * (1 + |w.im|) ^ As := by
        by_cases him1 : |w.im| ≤ 1
        · have hmem : w ∈ Set.Icc (-1 / 2 : ℝ) (3 / 2) ×ℂ Set.Icc (-2 : ℝ) 2 :=
            ⟨⟨hw_re_lo, hw_re_hi⟩, by have := abs_le.mp him1; constructor <;> linarith⟩
          have hw2 : (1 : ℝ) ≤ ‖w + 2‖ := by
            calc (1 : ℝ) ≤ w.re + 2 := by linarith
              _ ≤ |w.re + 2| := le_abs_self _
              _ ≤ ‖w + 2‖ := by simpa using Complex.abs_re_le_norm (w + 2)
          rw [norm_div]
          have hM0_nn : 0 ≤ M₀ := (norm_nonneg _).trans (hM₀ w hmem)
          calc ‖riemannZeta₁ w‖ / ‖w + 2‖ ≤ M₀ / 1 :=
                  div_le_div₀ hM0_nn (hM₀ w hmem) zero_lt_one hw2
            _ = M₀ := div_one _
            _ ≤ M₁ + Cs * (1 + |w.im|) ^ As := by
                  have : 0 ≤ Cs * (1 + |w.im|) ^ As := by positivity
                  linarith [le_max_right 1 M₀]
        · push Not at him1
          have hw1 : w ≠ 1 := fun h0 ↦ by rw [h0, one_im, abs_zero] at him1; linarith
          have hz1 : riemannZeta₁ w = (w - 1) * riemannZeta w := by
            rw [riemannZeta_eq_inv_sub_mul hw1]; field_simp [sub_ne_zero.mpr hw1]
          rw [hz1, mul_div_right_comm, norm_mul]
          calc ‖(w - 1) / (w + 2)‖ * ‖riemannZeta w‖
              ≤ 1 * (Cs * (1 + |w.im|) ^ As) :=
                mul_le_mul (hrat_le w hw_re_lo) (hstrip w hw_re_lo hw_re_hi him1.le)
                  (norm_nonneg _) zero_le_one
            _ ≤ M₁ + Cs * (1 + |w.im|) ^ As := by linarith [le_max_left 1 M₀]
      have hpow_le_exp : (1 + |w.im|) ^ As ≤ 2 ^ As * Real.exp (As * ‖w‖ ^ (1 : ℝ)) := by
        have h1 : 1 + |w.im| ≤ 2 * ‖w‖ := by linarith [Complex.abs_im_le_norm w]
        have h2 : ‖w‖ ^ As ≤ Real.exp (As * ‖w‖) := by
          rw [Real.rpow_def_of_pos (by linarith : 0 < ‖w‖)]
          refine Real.exp_le_exp.mpr ?_
          have hlog : Real.log ‖w‖ ≤ ‖w‖ :=
            (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_left hlog hAs
        calc (1 + |w.im|) ^ As ≤ (2 * ‖w‖) ^ As := Real.rpow_le_rpow (by positivity) h1 hAs
          _ = 2 ^ As * ‖w‖ ^ As := Real.mul_rpow zero_le_two (by linarith)
          _ ≤ 2 ^ As * Real.exp (As * ‖w‖ ^ (1 : ℝ)) := by rw [Real.rpow_one]; gcongr
      have hexp_ge1 : 1 ≤ Real.exp (As * ‖w‖ ^ (1 : ℝ)) :=
        Real.one_le_exp (by positivity)
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      dsimp only [h]
      rw [mul_div_assoc, norm_mul]
      calc ‖Complex.exp ((w - (t : ℂ) * I) ^ 2)‖ * ‖riemannZeta₁ w / (w + 2)‖
          ≤ Real.exp 4 * (M₁ + Cs * (1 + |w.im|) ^ As) := by gcongr
        _ ≤ Real.exp 4 * (M₁ * Real.exp (As * ‖w‖ ^ (1 : ℝ)) +
            Cs * (2 ^ As * Real.exp (As * ‖w‖ ^ (1 : ℝ)))) := by
            gcongr
            exact le_mul_of_one_le_right (by positivity) hexp_ge1
        _ = Real.exp 4 * (M₁ + Cs * 2 ^ As) * Real.exp (As * ‖w‖ ^ (1 : ℝ)) := by ring
    -- Unified edge constant `C_edge`
    set C_edge : ℝ := 2 * Real.exp 4 * max 1 Cχ * (1 + |t|) ^ (1 / 2 + δ) * (1 + 1 / δ)
    have h_right : ∀ w : ℂ, w.re = 1 + δ → ‖h w‖ ≤ C_edge := by
      intro w hw
      have hw1 : w ≠ 1 := fun h0 ↦ by rw [h0, one_re] at hw; linarith
      have hw_gt1 : 1 < w.re := by linarith
      have hzeta := norm_riemannZeta_le_one_add_inv hw_gt1
      rw [hw, add_sub_cancel_left] at hzeta
      have hz1 : riemannZeta₁ w = (w - 1) * riemannZeta w := by
        rw [riemannZeta_eq_inv_sub_mul hw1]; field_simp [sub_ne_zero.mpr hw1]
      have hexp_bd : ‖Complex.exp ((w - (t : ℂ) * I) ^ 2)‖ ≤ Real.exp 4 := by
        rw [Complex.norm_exp]
        refine Real.exp_le_exp.mpr ?_
        have hsq : ((w - (t : ℂ) * I) ^ 2).re = w.re ^ 2 - (w.im - t) ^ 2 := by
          simp [sq, Complex.mul_re]
        rw [hsq, hw]
        nlinarith [sq_nonneg (w.im - t)]
      dsimp only [h]
      rw [hz1, show Complex.exp ((w - (t : ℂ) * I) ^ 2) * ((w - 1) * riemannZeta w) / (w + 2) =
          Complex.exp ((w - (t : ℂ) * I) ^ 2) * ((w - 1) / (w + 2)) * riemannZeta w by ring,
        norm_mul, norm_mul]
      have hpow1 : 1 ≤ (1 + |t|) ^ (1 / 2 + δ) :=
        Real.one_le_rpow (by linarith [abs_nonneg t]) (by linarith)
      calc ‖Complex.exp ((w - (t : ℂ) * I) ^ 2)‖ *
              ‖(w - 1) / (w + 2)‖ * ‖riemannZeta w‖
          ≤ Real.exp 4 * 1 * (1 + 1 / δ) := by
            gcongr
            exact hrat_le w (by linarith)
        _ ≤ 2 * Real.exp 4 * max 1 Cχ * (1 + |t|) ^ (1 / 2 + δ) * (1 + 1 / δ) := by
            have h1 : 1 ≤ max 1 Cχ := le_max_left _ _
            have h2 : 0 ≤ 1 + 1 / δ := by positivity
            have h3 : Real.exp 4 ≤ 2 * Real.exp 4 * max 1 Cχ * (1 + |t|) ^ (1 / 2 + δ) := by
              have hexp_pos : 0 < Real.exp 4 := Real.exp_pos 4
              calc Real.exp 4 = 1 * Real.exp 4 * 1 * 1 := by ring
                _ ≤ 2 * Real.exp 4 * max 1 Cχ * (1 + |t|) ^ (1 / 2 + δ) := by gcongr; norm_num
            nlinarith
    have h_left : ∀ w : ℂ, w.re = -δ → ‖h w‖ ≤ C_edge := by
      intro w hw
      have hw1 : w ≠ 1 := fun h0 ↦ by rw [h0, one_re] at hw; linarith
      have hz1 : riemannZeta₁ w = (w - 1) * riemannZeta w := by
        rw [riemannZeta_eq_inv_sub_mul hw1]; field_simp [sub_ne_zero.mpr hw1]
      set v : ℂ := 1 - w
      have hv_re : v.re = 1 + δ := by simp [v, hw]
      have hv_im : |v.im| = |w.im| := by simp [v]
      have hv_not_neg : ∀ n : ℕ, v ≠ -n := fun n h0 ↦ by
        have := congrArg Complex.re h0
        simp only [neg_re, natCast_re] at this
        linarith [Nat.cast_nonneg (α := ℝ) n]
      have hv_ne_one : v ≠ 1 := fun h0 ↦ by
        have := congrArg Complex.re h0; simp at this; linarith
      have hfe := riemannZeta_one_sub hv_not_neg hv_ne_one
      rw [show 1 - v = w by simp [v]] at hfe
      have hχ_bd := hχ v (by linarith) (by linarith)
      rw [hv_re, hv_im, show 1 + δ - 1 / 2 = 1 / 2 + δ by ring] at hχ_bd
      have hζ_bd := norm_riemannZeta_le_one_add_inv (by linarith : 1 < v.re)
      rw [hv_re, add_sub_cancel_left] at hζ_bd
      have hζw : ‖riemannZeta w‖ ≤ Cχ * (1 + |w.im|) ^ (1 / 2 + δ) * (1 + 1 / δ) := by
        rw [hfe, norm_mul]
        exact mul_le_mul hχ_bd hζ_bd (norm_nonneg _) (by positivity)
      have hexp_bd : ‖Complex.exp ((w - (t : ℂ) * I) ^ 2)‖ ≤
          Real.exp 4 * Real.exp (-((w.im - t) ^ 2)) := by
        rw [Complex.norm_exp, ← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        have hsq : ((w - (t : ℂ) * I) ^ 2).re = w.re ^ 2 - (w.im - t) ^ 2 := by
          simp [sq, Complex.mul_re]
        rw [hsq, hw]
        nlinarith
      have him_split : (1 + |w.im|) ^ (1 / 2 + δ) ≤
          (1 + |t|) ^ (1 / 2 + δ) * (1 + |w.im - t|) := by
        have h1 : 1 + |w.im| ≤ (1 + |t|) * (1 + |w.im - t|) := by
          have htri : |w.im| ≤ |t| + |w.im - t| := by
            calc |w.im| = |t + (w.im - t)| := by ring_nf
              _ ≤ |t| + |w.im - t| := abs_add_le _ _
          nlinarith [abs_nonneg t, abs_nonneg (w.im - t)]
        calc (1 + |w.im|) ^ (1 / 2 + δ)
            ≤ ((1 + |t|) * (1 + |w.im - t|)) ^ (1 / 2 + δ) :=
              Real.rpow_le_rpow (by positivity) h1 (by linarith)
          _ = (1 + |t|) ^ (1 / 2 + δ) * (1 + |w.im - t|) ^ (1 / 2 + δ) :=
              Real.mul_rpow (by positivity) (by positivity)
          _ ≤ (1 + |t|) ^ (1 / 2 + δ) * (1 + |w.im - t|) := by
              gcongr
              exact (Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg (w.im - t)])
                (by linarith : 1 / 2 + δ ≤ 1)).trans_eq (Real.rpow_one _)
      have hgauss_w : Real.exp (-((w.im - t) ^ 2)) * (1 + |w.im - t|) ≤ 2 := by
        simpa [sq_abs] using hgauss |w.im - t| (abs_nonneg _)
      dsimp only [h]
      rw [hz1, show Complex.exp ((w - (t : ℂ) * I) ^ 2) * ((w - 1) * riemannZeta w) / (w + 2) =
          Complex.exp ((w - (t : ℂ) * I) ^ 2) * ((w - 1) / (w + 2)) * riemannZeta w by ring,
        norm_mul, norm_mul]
      calc ‖Complex.exp ((w - (t : ℂ) * I) ^ 2)‖ *
              ‖(w - 1) / (w + 2)‖ * ‖riemannZeta w‖
          ≤ (Real.exp 4 * Real.exp (-((w.im - t) ^ 2))) * 1 *
              (Cχ * ((1 + |t|) ^ (1 / 2 + δ) * (1 + |w.im - t|)) * (1 + 1 / δ)) := by
            gcongr
            · exact hrat_le w (by linarith)
            · exact hζw.trans (by gcongr)
        _ = (Real.exp (-((w.im - t) ^ 2)) * (1 + |w.im - t|)) * Real.exp 4 * Cχ *
              (1 + |t|) ^ (1 / 2 + δ) * (1 + 1 / δ) := by ring
        _ ≤ 2 * Real.exp 4 * max 1 Cχ * (1 + |t|) ^ (1 / 2 + δ) * (1 + 1 / δ) := by
            gcongr
            exact le_max_right _ _
    have h_mid := TauCeti.PhragmenLindelof.vertical_strip_of_isBigO_exp_rpow ha_lt_b h_diffCont
      h_growth h_left h_right (z := (t : ℂ) * I) (by
        simp only [mul_re, ofReal_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
          Set.mem_Icc, Left.neg_nonpos_iff]
        exact ⟨by linarith, by linarith⟩)
    -- Unpack `‖h (t * I)‖`
    have ht_ne1 : (t : ℂ) * I ≠ 1 := fun h0 ↦ by
      have := congrArg Complex.re h0; simp at this
    have hz1 :
        riemannZeta₁ ((t : ℂ) * I) = ((t : ℂ) * I - 1) * riemannZeta ((t : ℂ) * I) := by
      rw [riemannZeta_eq_inv_sub_mul ht_ne1]; field_simp [sub_ne_zero.mpr ht_ne1]
    have hrat_ge : (1 / 2 : ℝ) ≤ ‖((t : ℂ) * I - 1) / ((t : ℂ) * I + 2)‖ := by
      rw [norm_div, div_le_div_iff₀ (by norm_num) (by
        rw [norm_pos_iff]; intro h0; have := congrArg Complex.re h0; simp at this)]
      rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow, Complex.sq_norm,
        Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
      simp only [sub_re, mul_re, ofReal_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
        one_re, zero_sub, sub_im, mul_im, add_zero, one_im, add_re, re_ofNat, add_im, im_ofNat]
      nlinarith
    have hexp_mid : Complex.exp (((t : ℂ) * I - (t : ℂ) * I) ^ 2) = 1 := by simp
    have h_norm_mid : (1 / 2 : ℝ) * ‖riemannZeta ((t : ℂ) * I)‖ ≤ C_edge := by
      have heq_h : h ((t : ℂ) * I) = (((t : ℂ) * I - 1) / ((t : ℂ) * I + 2)) *
          riemannZeta ((t : ℂ) * I) := by
        dsimp only [h]; rw [hexp_mid, one_mul, hz1]; ring
      rw [heq_h, norm_mul] at h_mid
      exact (mul_le_mul_of_nonneg_right hrat_ge (norm_nonneg _)).trans h_mid
    -- Bound `(1 + |t|)^δ ≤ exp 1` and `1 + 1/δ ≤ 4 * log (2 + |t|)`
    have hpow_delta : (1 + |t|) ^ δ ≤ Real.exp 1 := by
      rw [Real.rpow_def_of_pos (by positivity)]
      refine Real.exp_le_exp.mpr ?_
      have hlog_le : Real.log (1 + |t|) ≤ Real.log (2 + |t|) :=
        Real.log_le_log (by positivity) (by linarith)
      dsimp only [δ]
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      linarith
    have hinv_delta : 1 + 1 / δ ≤ 4 * Real.log (2 + |t|) := by
      dsimp only [δ]
      rw [one_div_one_div]
      linarith
    have hC_edge_le : C_edge ≤ (C_big / 2) * (1 + |t|) ^ (1 / 2 : ℝ) * Real.log (2 + |t|) := by
      dsimp only [C_edge]
      rw [Real.rpow_add (by positivity)]
      have h1 : 2 * Real.exp 4 * max 1 Cχ * ((1 + |t|) ^ (1 / 2 : ℝ) * (1 + |t|) ^ δ) *
          (1 + 1 / δ) ≤
          2 * Real.exp 4 * max 1 Cχ * ((1 + |t|) ^ (1 / 2 : ℝ) * Real.exp 1) *
          (4 * Real.log (2 + |t|)) := by gcongr
      refine h1.trans ?_
      have hCbig : 2 * Real.exp 4 * max 1 (Cχ * 2) * (2 * Real.exp 1) * 4 ≤ C_big :=
        le_max_right _ _
      have hmax : max 1 Cχ ≤ max 1 (Cχ * 2) := max_le_max_left 1 (by linarith)
      have hcoef : 2 * Real.exp 4 * max 1 Cχ * Real.exp 1 * 4 ≤ C_big / 2 := by
        have hstep : 2 * Real.exp 4 * max 1 Cχ * (2 * Real.exp 1) * 4 ≤ C_big := by
          calc 2 * Real.exp 4 * max 1 Cχ * (2 * Real.exp 1) * 4
              ≤ 2 * Real.exp 4 * max 1 (Cχ * 2) * (2 * Real.exp 1) * 4 := by gcongr
            _ ≤ C_big := hCbig
        linarith
      calc 2 * Real.exp 4 * max 1 Cχ * ((1 + |t|) ^ (1 / 2 : ℝ) * Real.exp 1) *
            (4 * Real.log (2 + |t|))
          = (2 * Real.exp 4 * max 1 Cχ * Real.exp 1 * 4) *
              (1 + |t|) ^ (1 / 2 : ℝ) * Real.log (2 + |t|) := by ring
        _ ≤ (C_big / 2) * (1 + |t|) ^ (1 / 2 : ℝ) * Real.log (2 + |t|) := by gcongr
    linarith

end RiemannZeta
