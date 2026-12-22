module

public import PaperLib.MeasureTheory.OptimalTransport.DiscreteCoupling

import PaperLib.MeasureTheory.OptimalTransport.SignedSquareReduction
import PaperLib.Probability.Concentration.Bennett
import PaperLib.Probability.Concentration.Cantelli
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Independence.Integration

/-!
# Small-Deviation Empirical $1$-Wasserstein Concentration on `ℝ`

This module proves uniform small-deviation concentration (`0 < u ≤ 1 / 2`) for the empirical
$1$-Wasserstein distance `TauCeti.wassersteinEDist 1 μ (uniformProbMeasure z)` on `ℝ` under
stretched-exponential tail integrability `∫⁻ z, ENNReal.ofReal (Real.exp (|z| ^ β)) ∂μ ≤
ENNReal.ofReal A` with `β > 1`, under standard Lean axioms:

1. **Stretched-exponential small-deviation $W_1$ bound**: via outer-tail Chernoff truncation,
   dyadic CDF telescoping on `(-M₁, M₁]`, tiny/active unit-cell splitting, and Bennett–Bernstein
   concentration across dyadic levels and integer grid points,
   `MeasureTheory.wassersteinEDist_one_empirical_small_exp_rpow_tail` establishes
   `P_N {W₁(μ, μ̂_N) > u} ≤ c₁ * Real.exp (-c₂ * N * u ^ 2)` uniformly over `N ≥ 1` and
   `0 < u ≤ 1 / 2`.
2. **Bounded-support specialization**:
   `MeasureTheory.wassersteinEDist_one_empirical_bounded_small_tail` deduces the corresponding
   sub-Gaussian small-deviation tail bound on any compact interval `[a, b]`.

## Main declarations

- `MeasureTheory.wassersteinEDist_one_empirical_small_exp_rpow_tail`.
- `MeasureTheory.wassersteinEDist_one_empirical_bounded_small_tail`.

## References

* Panayotis P. Papavassilopoulos, Grani A. Hanasusanto, Yijie Wang, *A Distributionally Robust
  Optimization Approach to Quick Response Models under Demand Uncertainty*, arXiv:2508.00541
  (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Function ProbabilityTheory Set
open scoped ENNReal NNReal

namespace MeasureTheory

private lemma integrableOn_abs_cdf_sub_Ioc (μ ν : Measure ℝ) (a b : ℝ) :
    IntegrableOn (fun s ↦ |cdf μ s - cdf ν s|) (Set.Ioc a b) volume := by
  have hm : Measurable fun s ↦ |cdf μ s - cdf ν s| :=
    continuous_abs.measurable.comp ((monotone_cdf μ).measurable.sub (monotone_cdf ν).measurable)
  have : Fact (volume (Set.Ioc a b) < ⊤) := ⟨measure_Ioc_lt_top⟩
  refine Integrable.of_bound hm.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun s ↦ ?_)
  rw [Real.norm_eq_abs, abs_abs]
  exact abs_le.2 ⟨by linarith [cdf_nonneg μ s, cdf_le_one ν s],
    by linarith [cdf_le_one μ s, cdf_nonneg ν s]⟩

private lemma empirical_bernstein_abs_integral_le (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {N : ℕ} (hN : 1 ≤ N) {g : ℝ → ℝ} (hg_meas : Measurable g) {b B V t : ℝ} (hb : 0 < b)
    (hV : 0 ≤ V) (ht : 0 < t) (hg_bound : ∀ x, |g x| ≤ B)
    (hgb : ∀ x, |g x - ∫ y, g y ∂μ| ≤ b) (hgV : ∫ x, (g x) ^ 2 ∂μ ≤ V) :
    (Measure.pi fun _ : Fin N ↦ μ).real
      {z : Fin N → ℝ | t ≤ |∫ x, g x ∂uniformProbMeasure z - ∫ x, g x ∂μ|} ≤
      2 * Real.exp (-(N : ℝ) * t ^ 2 / (2 * (V + b * t / 3))) := by
  have : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
  let m := ∫ y, g y ∂μ
  have hg_L2 : MemLp g 2 μ := MemLp.of_bound hg_meas.aestronglyMeasurable B
    (Filter.Eventually.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hg_bound x)
  have hg_int : Integrable g μ := hg_L2.integrable one_le_two
  have hg_var_le : ∫ x, (g x - m) ^ 2 ∂μ ≤ V := by
    have h0 := ProbabilityTheory.integral_sub_const_sq hg_L2 0
    have hm_sq := ProbabilityTheory.integral_sub_const_sq hg_L2 m
    simp only [sub_zero] at h0
    dsimp [m] at hm_sq
    rw [sub_self, zero_pow two_ne_zero, add_zero] at hm_sq
    linarith [sq_nonneg (μ[g]), hgV]
  let P_N := Measure.pi fun _ : Fin N ↦ μ
  let X : Fin N → (Fin N → ℝ) → ℝ := fun i z ↦ g (z i) - m
  have hX_meas : ∀ i, Measurable (X i) := fun i ↦
    (hg_meas.comp (measurable_pi_apply i)).sub measurable_const
  have h_indep : iIndepFun X P_N := ProbabilityTheory.iIndepFun_pi fun _ ↦
    (hg_meas.sub measurable_const).aemeasurable
  have hX_mean : ∀ i ∈ (Finset.univ : Finset (Fin N)), P_N[X i] = 0 := fun i _ ↦ by
    have hc := MeasureTheory.integral_comp_eval (μ := fun _ : Fin N ↦ μ) (i := i)
      (f := fun x : ℝ ↦ g x - m) (hg_meas.sub measurable_const).aestronglyMeasurable
    change ∫ z, (g (z i) - m) ∂P_N = 0
    rw [hc, integral_sub hg_int (integrable_const m), integral_const, probReal_univ, one_smul,
      sub_self]
  have hX_bdd : ∀ i ∈ (Finset.univ : Finset (Fin N)), ∀ᵐ z ∂P_N, |X i z| ≤ b :=
    fun i _ ↦ Filter.Eventually.of_forall fun z ↦ hgb (z i)
  have hX_L2 : ∀ i ∈ (Finset.univ : Finset (Fin N)), MemLp (X i) 2 P_N := fun i hi ↦
    MemLp.of_bound (hX_meas i).aestronglyMeasurable b
      (by filter_upwards [hX_bdd i hi] with z hz; rwa [Real.norm_eq_abs])
  have hX_sq : ∀ i : Fin N, ∫ z, (X i z) ^ 2 ∂P_N = ∫ x, (g x - m) ^ 2 ∂μ := fun i ↦
    MeasureTheory.integral_comp_eval (μ := fun _ : Fin N ↦ μ) (i := i)
      (f := fun x : ℝ ↦ (g x - m) ^ 2)
      ((hg_meas.sub measurable_const).pow_const 2).aestronglyMeasurable
  let v := ∑ i : Fin N, ∫ z, (X i z) ^ 2 ∂P_N
  have hv_nn : 0 ≤ v := Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  have hv_le : v ≤ (N : ℝ) * V := by
    calc v = ∑ _i : Fin N, ∫ x, (g x - m) ^ 2 ∂μ := Finset.sum_congr rfl fun i _ ↦ hX_sq i
      _ = (N : ℝ) * ∫ x, (g x - m) ^ 2 ∂μ := by simp
      _ ≤ (N : ℝ) * V := mul_le_mul_of_nonneg_left hg_var_le hN_pos.le
  have hev_eq : {z : Fin N → ℝ | t ≤ |∫ x, g x ∂uniformProbMeasure z - m|} =
      {z : Fin N → ℝ | (N : ℝ) * t ≤ |∑ i : Fin N, X i z|} := by
    ext z
    simp only [Set.mem_ofPred_eq, integral_uniformProbMeasure, Fintype.card_fin, smul_eq_mul]
    have hlin : (N : ℝ)⁻¹ * (∑ i : Fin N, g (z i)) - m = (N : ℝ)⁻¹ * ∑ i : Fin N, X i z := by
      dsimp [X]
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_sub, ← mul_assoc, inv_mul_cancel₀ hN_pos.ne', one_mul]
    rw [hlin, abs_mul, abs_of_pos (inv_pos.2 hN_pos), inv_mul_eq_div, le_div_iff₀ hN_pos, mul_comm]
  rw [hev_eq]
  rcases eq_or_lt_of_le hv_nn with hv0 | hv_pos
  · have hsub : {z : Fin N → ℝ | (N : ℝ) * t ≤ |∑ i : Fin N, X i z|} ⊆
        {z | (N : ℝ) * t ≤ ∑ i : Fin N, X i z} ∪ {z | (N : ℝ) * t ≤ ∑ i : Fin N, -X i z} := by
      intro z hz
      simp only [Set.mem_union, Set.mem_ofPred_eq, Finset.sum_neg_distrib]
      exact le_abs.1 hz
    have hz1 := h_indep.measureReal_sum_ge_eq_zero_of_sum_integral_sq_eq_zero hX_L2 hv0.symm
      (mul_pos hN_pos ht)
    have hneg_ind : iIndepFun (fun i z ↦ -X i z) P_N :=
      h_indep.comp (fun _ ↦ Neg.neg) fun _ ↦ measurable_neg
    have hz2 := hneg_ind.measureReal_sum_ge_eq_zero_of_sum_integral_sq_eq_zero
      (fun i hi ↦ (hX_L2 i hi).neg) (by simpa only [neg_sq] using hv0.symm) (mul_pos hN_pos ht)
    have hle0 := (MeasureTheory.measureReal_mono (μ := P_N) hsub (measure_ne_top P_N _)).trans
      (MeasureTheory.measureReal_union_le _ _)
    rw [hz1, hz2, add_zero] at hle0
    exact hle0.trans (by positivity)
  · have hbenn := h_indep.measureReal_abs_sum_ge_le_two_mul_exp_bennettRate
      (fun i _ ↦ (hX_meas i).aemeasurable) hX_mean hX_bdd hb hv_pos (mul_pos hN_pos ht).le
    have hbern := ProbabilityTheory.exp_neg_bennettRate_le_exp_neg_bernstein hb hv_pos
      (mul_pos hN_pos ht).le
    refine (hbenn.trans (mul_le_mul_of_nonneg_left hbern zero_le_two)).trans ?_
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) zero_le_two
    have hden1 : 0 < 2 * (v + b * ((N : ℝ) * t) / 3) := by positivity
    have hden2 : 0 < 2 * (V + b * t / 3) := by positivity
    have hfrac : (N : ℝ) * t ^ 2 / (2 * (V + b * t / 3)) ≤
        ((N : ℝ) * t) ^ 2 / (2 * (v + b * ((N : ℝ) * t) / 3)) := by
      rw [div_le_div_iff₀ hden2 hden1]
      nlinarith [sq_pos_of_pos hN_pos, sq_pos_of_pos ht]
    rw [neg_div, show -(N : ℝ) * t ^ 2 / (2 * (V + b * t / 3)) =
      -((N : ℝ) * t ^ 2 / (2 * (V + b * t / 3))) by ring]
    exact neg_le_neg hfrac

private lemma empirical_bernstein_indicator_le (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {N : ℕ} (hN : 1 ≤ N) {S : Set ℝ} (hS : MeasurableSet S) {V t : ℝ}
    (hV : μ.real S ≤ V) (ht : 0 < t) :
    (Measure.pi fun _ : Fin N ↦ μ).real
      {z : Fin N → ℝ | t ≤ |(uniformProbMeasure z).real S - μ.real S|} ≤
      2 * Real.exp (-(N : ℝ) * t ^ 2 / (2 * (V + t / 3))) := by
  let g : ℝ → ℝ := S.indicator 1
  have hg_meas : Measurable g := measurable_const.indicator hS
  have hg_int_eq : ∀ η : Measure ℝ, ∫ x, g x ∂η = η.real S := fun η ↦ integral_indicator_one hS
  have hp0 : 0 ≤ μ.real S := measureReal_nonneg
  have hp1 : μ.real S ≤ 1 := measureReal_le_one
  have hg_bound : ∀ x, |g x| ≤ 1 := fun x ↦ by by_cases hx : x ∈ S <;> simp [g, hx]
  have hgb : ∀ x, |g x - ∫ y, g y ∂μ| ≤ 1 := fun x ↦ by
    rw [hg_int_eq μ]
    by_cases hx : x ∈ S <;> simp only [g, hx, Set.indicator_of_mem, Set.indicator_of_notMem,
      not_false_eq_true, Pi.one_apply] <;> exact abs_le.2 ⟨by linarith, by linarith⟩
  have hgV : ∫ x, (g x) ^ 2 ∂μ ≤ V := by
    have hg2 : (fun x ↦ (g x) ^ 2) = g := by ext x; by_cases hx : x ∈ S <;> simp [g, hx]
    rw [hg2, hg_int_eq μ]
    exact hV
  simpa only [hg_int_eq, one_mul] using empirical_bernstein_abs_integral_le μ hN hg_meas
    zero_lt_one (hp0.trans hV) ht hg_bound hgb hgV

private def dyadicCell (m : ℤ) (k j : ℕ) : Set ℝ :=
  Set.Ioc ((m : ℝ) + (j : ℝ) * (2 : ℝ)⁻¹ ^ k) ((m : ℝ) + ((j : ℝ) + 1) * (2 : ℝ)⁻¹ ^ k)

private lemma empirical_bernstein_dyadic_l1_le (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {N : ℕ} (hN : 1 ≤ N) (m : ℤ) (k : ℕ) {t : ℝ} (ht : 0 < t) :
    (Measure.pi fun _ : Fin N ↦ μ).real
      {z : Fin N → ℝ | t ≤ ∑ j ∈ Finset.range (2 ^ k),
        |μ.real (dyadicCell m k j) - (uniformProbMeasure z).real (dyadicCell m k j)|} ≤
      2 * (2 : ℝ) ^ (2 ^ k) *
        Real.exp (-(N : ℝ) * t ^ 2 / (2 * (μ.real (Set.Ioc (m : ℝ) (m + 1)) + 2 * t / 3))) := by
  let Jm : Set ℝ := Set.Ioc (m : ℝ) (m + 1)
  let P_N := Measure.pi fun _ : Fin N ↦ μ
  have hcell_sub : ∀ j : Fin (2 ^ k), dyadicCell m k j.val ⊆ Jm := by
    intro ⟨j, hj⟩ x hx
    have hj1 : (j : ℝ) + 1 ≤ (2 : ℝ) ^ k := by exact_mod_cast Nat.succ_le_of_lt hj
    have hpow_nn : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ k := by positivity
    have htop : (2 : ℝ) ^ k * (2 : ℝ)⁻¹ ^ k = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ two_ne_zero, one_pow]
    refine ⟨lt_of_le_of_lt (by linarith [mul_nonneg (Nat.cast_nonneg j) hpow_nn]) hx.1, ?_⟩
    exact hx.2.trans ((by linarith [mul_le_mul_of_nonneg_right hj1 hpow_nn] :
      (m : ℝ) + ((j : ℝ) + 1) * (2 : ℝ)⁻¹ ^ k ≤ (m : ℝ) + (2 : ℝ) ^ k * (2 : ℝ)⁻¹ ^ k).trans_eq
      (by rw [htop]))
  have hcell_disj : ∀ i j : Fin (2 ^ k), i ≠ j →
      Disjoint (dyadicCell m k i.val) (dyadicCell m k j.val) := by
    intro ⟨i, hi⟩ ⟨j, hj⟩ hij
    rw [Set.disjoint_left]
    intro x hxi hxj
    have hpow_nn : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ k := by positivity
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · have hij1 : (i : ℝ) + 1 ≤ j := by exact_mod_cast Nat.succ_le_of_lt hlt
      linarith [hxi.2, hxj.1, mul_le_mul_of_nonneg_right hij1 hpow_nn]
    · exact hij rfl
    · have hji1 : (j : ℝ) + 1 ≤ i := by exact_mod_cast Nat.succ_le_of_lt hgt
      linarith [hxj.2, hxi.1, mul_le_mul_of_nonneg_right hji1 hpow_nn]
  let g : (Fin (2 ^ k) → Bool) → ℝ → ℝ := fun σ x ↦
    ∑ j : Fin (2 ^ k), (if σ j then (1 : ℝ) else -1) * (dyadicCell m k j.val).indicator 1 x
  have hg_props : ∀ σ : Fin (2 ^ k) → Bool,
      Measurable (g σ) ∧ (∀ x, |g σ x| ≤ 1 ∧ (g σ x) ^ 2 ≤ Jm.indicator 1 x) ∧
        ∀ (η : Measure ℝ) [IsFiniteMeasure η], ∫ x, g σ x ∂η =
          ∑ j : Fin (2 ^ k), (if σ j then (1 : ℝ) else -1) * η.real (dyadicCell m k j.val) := by
    intro σ
    refine ⟨Finset.measurable_sum Finset.univ fun j _ ↦
      measurable_const.mul (measurable_const.indicator measurableSet_Ioc), ⟨fun x ↦ ?_, ?_⟩⟩
    · by_cases hex : ∃ j₀ : Fin (2 ^ k), x ∈ dyadicCell m k j₀.val
      · rcases hex with ⟨j₀, hj₀⟩
        have hsingle : g σ x = if σ j₀ then (1 : ℝ) else -1 := by
          dsimp [g]
          rw [Finset.sum_eq_single j₀ (fun j _ hne ↦ by
            simp [Set.disjoint_left.1 (hcell_disj j₀ j hne.symm) hj₀])
            (fun hmem ↦ False.elim (hmem (Finset.mem_univ j₀)))]
          simp [hj₀]
        rw [hsingle, Set.indicator_of_mem (hcell_sub j₀ hj₀), Pi.one_apply]
        cases σ j₀ <;> norm_num
      · push Not at hex
        rw [show g σ x = 0 from Finset.sum_eq_zero fun j _ ↦ by simp [hex j]]
        by_cases hxJm : x ∈ Jm <;> simp [hxJm]
    · intro η _
      dsimp [g]
      rw [MeasureTheory.integral_finsetSum Finset.univ fun j _ ↦
        ((integrable_indicator_iff measurableSet_Ioc).2
          (integrableOn_const (measure_ne_top η _))).const_mul _]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp [dyadicCell]
      rw [integral_const_mul, integral_indicator_one measurableSet_Ioc]
  have hbern_σ : ∀ σ : Fin (2 ^ k) → Bool,
      P_N.real {z : Fin N → ℝ | t ≤ |∫ x, g σ x ∂uniformProbMeasure z - ∫ x, g σ x ∂μ|} ≤
        2 * Real.exp (-(N : ℝ) * t ^ 2 / (2 * (μ.real Jm + 2 * t / 3))) := by
    intro σ
    rcases hg_props σ with ⟨hg_m, hg_pt, _⟩
    have hg_int : Integrable (g σ) μ := Integrable.of_bound hg_m.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact (hg_pt x).1)
    have hm_le : |∫ y, g σ y ∂μ| ≤ 1 :=
      abs_integral_le_integral_abs.trans
        ((integral_mono hg_int.abs (integrable_const 1) fun x ↦ (hg_pt x).1).trans_eq (by simp))
    have hgb : ∀ x, |g σ x - ∫ y, g σ y ∂μ| ≤ 2 := fun x ↦
      (abs_sub _ _).trans (by linarith [(hg_pt x).1])
    have hgV : ∫ x, (g σ x) ^ 2 ∂μ ≤ μ.real Jm := by
      have hg2_int : Integrable (fun x ↦ (g σ x) ^ 2) μ :=
        Integrable.of_bound (hg_m.pow_const 2).aestronglyMeasurable 1
          (Filter.Eventually.of_forall fun x ↦ by
            rw [Real.norm_eq_abs, abs_pow]; exact pow_le_one₀ (abs_nonneg _) (hg_pt x).1)
      have hJm_int : Integrable (Jm.indicator (1 : ℝ → ℝ)) μ :=
        (integrable_indicator_iff measurableSet_Ioc).2 (integrableOn_const (measure_ne_top μ _))
      exact (integral_mono hg2_int hJm_int fun x ↦ (hg_pt x).2).trans_eq
        (integral_indicator_one measurableSet_Ioc)
    exact empirical_bernstein_abs_integral_le μ hN hg_m zero_lt_two measureReal_nonneg
      ht (fun x ↦ (hg_pt x).1) hgb hgV
  have hsub : {z : Fin N → ℝ | t ≤ ∑ j ∈ Finset.range (2 ^ k),
        |μ.real (dyadicCell m k j) - (uniformProbMeasure z).real (dyadicCell m k j)|} ⊆
      ⋃ σ ∈ (Finset.univ : Finset (Fin (2 ^ k) → Bool)),
        {z : Fin N → ℝ | t ≤ |∫ x, g σ x ∂uniformProbMeasure z - ∫ x, g σ x ∂μ|} := by
    intro z hz
    let ν := uniformProbMeasure z
    let σ : Fin (2 ^ k) → Bool := fun j ↦ decide (0 ≤ ν.real (dyadicCell m k j.val) -
      μ.real (dyadicCell m k j.val))
    refine Set.mem_biUnion (Finset.mem_univ σ) ?_
    change t ≤ |∫ x, g σ x ∂ν - ∫ x, g σ x ∂μ|
    rw [(hg_props σ).2.2 ν, (hg_props σ).2.2 μ, ← Finset.sum_sub_distrib]
    have hsum_eq : ∑ j : Fin (2 ^ k),
        ((if σ j then (1 : ℝ) else -1) * ν.real (dyadicCell m k j.val) -
          (if σ j then (1 : ℝ) else -1) * μ.real (dyadicCell m k j.val)) =
        ∑ j ∈ Finset.range (2 ^ k), |μ.real (dyadicCell m k j) - ν.real (dyadicCell m k j)| := by
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← mul_sub, abs_sub_comm]
      by_cases hnn : 0 ≤ ν.real (dyadicCell m k j.val) - μ.real (dyadicCell m k j.val)
      · have hdec : σ j = true := decide_eq_true hnn
        rw [hdec]
        simp [abs_of_nonneg hnn]
      · have hdec : σ j = false := decide_eq_false hnn
        push Not at hnn
        rw [hdec]
        norm_num [abs_of_neg hnn]
    rw [hsum_eq]
    exact (Set.mem_ofPred_eq ▸ hz).trans (le_abs_self _)
  calc P_N.real {z : Fin N → ℝ | t ≤ ∑ j ∈ Finset.range (2 ^ k),
          |μ.real (dyadicCell m k j) - (uniformProbMeasure z).real (dyadicCell m k j)|}
      ≤ ∑ σ ∈ (Finset.univ : Finset (Fin (2 ^ k) → Bool)),
          P_N.real {z : Fin N → ℝ | t ≤ |∫ x, g σ x ∂uniformProbMeasure z - ∫ x, g σ x ∂μ|} :=
        (MeasureTheory.measureReal_mono (μ := P_N) hsub (measure_ne_top P_N _)).trans
          (MeasureTheory.measureReal_biUnion_finset_le _ _)
    _ ≤ ∑ _σ ∈ (Finset.univ : Finset (Fin (2 ^ k) → Bool)),
          2 * Real.exp (-(N : ℝ) * t ^ 2 / (2 * (μ.real Jm + 2 * t / 3))) :=
        Finset.sum_le_sum fun σ _ ↦ hbern_σ σ
    _ = 2 * (2 : ℝ) ^ (2 ^ k) *
          Real.exp (-(N : ℝ) * t ^ 2 / (2 * (μ.real Jm + 2 * t / 3))) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
          Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
        ring

private lemma sum_geom_Icc_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (K : ℕ) :
    ∑ k ∈ Finset.Icc 1 K, q ^ k ≤ q / (1 - q) := by
  rw [le_div_iff₀ (sub_pos.2 hq1), mul_comm]
  have htel : ∀ n : ℕ, (1 - q) * ∑ k ∈ Finset.Icc 1 n, q ^ k =
      if n = 0 then 0 else q - q ^ (n + 1) := by
    intro n
    induction n with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 m), mul_add, ih]
      rcases m with _ | m <;> simp [pow_succ] <;> ring
  rw [htel K]
  split_ifs
  · exact hq0
  · linarith [pow_nonneg hq0 (K + 1)]

private lemma sum_Ico_exp_rpow_le {β c : ℝ} (hβ : 1 < β) (hc : 0 < c) (M : ℕ) :
    ∑ m ∈ Finset.Ico (-(M : ℤ)) (M : ℤ),
      Real.exp (-c * max (|(m : ℝ)| - 1) 0 ^ β) ≤
      3 + 2 * (Real.exp (-c) / (1 - Real.exp (-c))) := by
  classical
  let f : ℤ → ℝ := fun m ↦ Real.exp (-c * max (|(m : ℝ)| - 1) 0 ^ β)
  have hf_nn : ∀ m : ℤ, 0 ≤ f m := fun _ ↦ (Real.exp_pos _).le
  let s_pos : Finset ℤ := (Finset.Icc 1 M).image (fun k : ℕ ↦ (k : ℤ) + 1)
  let s_neg : Finset ℤ := (Finset.Icc 1 M).image (fun k : ℕ ↦ -((k : ℤ) + 1))
  have hsub : Finset.Ico (-(M : ℤ)) (M : ℤ) ⊆ ({-1, 0, 1} : Finset ℤ) ∪ (s_pos ∪ s_neg) := by
    intro m hm
    rw [Finset.mem_Ico] at hm
    simp only [s_pos, s_neg, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_image, Finset.mem_Icc]
    by_cases hm1 : m = -1 ∨ m = 0 ∨ m = 1
    · exact Or.inl hm1
    · right
      rcases lt_or_gt_of_ne (show m ≠ 0 by tauto) with hneg | hpos
      · exact Or.inr ⟨(-m - 1).toNat, ⟨by omega, by omega⟩, by omega⟩
      · exact Or.inl ⟨(m - 1).toNat, ⟨by omega, by omega⟩, by omega⟩
  have hmid : ∑ m ∈ ({-1, 0, 1} : Finset ℤ), f m ≤ 3 := by
    have hle1 : ∀ m : ℤ, f m ≤ 1 := fun m ↦ Real.exp_le_one_iff.2
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 hc.le) (Real.rpow_nonneg (le_max_right _ _) _))
    refine (Finset.sum_le_sum fun m _ ↦ hle1 m).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast (Finset.card_insert_le _ _).trans
      (Nat.add_le_add_right ((Finset.card_insert_le _ _).trans (by simp)) 1)
  have hray_term : ∀ k : ℕ, 1 ≤ k →
      f ((k : ℤ) + 1) ≤ Real.exp (-c) ^ k ∧ f (-((k : ℤ) + 1)) ≤ Real.exp (-c) ^ k := by
    intro k hk
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hrpow : (k : ℝ) ≤ (k : ℝ) ^ β := by
      simpa using Real.rpow_le_rpow_of_exponent_le hk1 hβ.le
    have hexp_k : Real.exp (-c * (k : ℝ) ^ β) ≤ Real.exp (-c) ^ k := by
      rw [← Real.exp_natCast_mul]; exact Real.exp_le_exp.2 (by nlinarith)
    have hpos_eq : max (|(((k : ℤ) + 1 : ℤ) : ℝ)| - 1) 0 = (k : ℝ) := by
      push_cast
      rw [abs_of_nonneg (by positivity), add_sub_cancel_right, max_eq_left (by positivity)]
    have hneg_eq : max (|((-((k : ℤ) + 1) : ℤ) : ℝ)| - 1) 0 = (k : ℝ) := by
      push_cast; rw [abs_neg, abs_of_nonneg (by positivity), add_sub_cancel_right,
        max_eq_left (by positivity)]
    exact ⟨by dsimp [f]; rw [hpos_eq]; exact hexp_k, by dsimp [f]; rw [hneg_eq]; exact hexp_k⟩
  have hq0 : 0 ≤ Real.exp (-c) := (Real.exp_pos _).le
  have hq1 : Real.exp (-c) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have hray1 : ∑ m ∈ s_pos, f m ≤ Real.exp (-c) / (1 - Real.exp (-c)) := by
    dsimp [s_pos]
    rw [Finset.sum_image (fun a _ b _ hab ↦ by omega)]
    exact (Finset.sum_le_sum fun k hk ↦ (hray_term k (Finset.mem_Icc.1 hk).1).1).trans
      (sum_geom_Icc_le hq0 hq1 M)
  have hray2 : ∑ m ∈ s_neg, f m ≤ Real.exp (-c) / (1 - Real.exp (-c)) := by
    dsimp [s_neg]
    rw [Finset.sum_image (fun a _ b _ hab ↦ by omega)]
    exact (Finset.sum_le_sum fun k hk ↦ (hray_term k (Finset.mem_Icc.1 hk).1).2).trans
      (sum_geom_Icc_le hq0 hq1 M)
  have hunion_le (s₁ s₂ : Finset ℤ) : ∑ m ∈ s₁ ∪ s₂, f m ≤ ∑ m ∈ s₁, f m + ∑ m ∈ s₂, f m := by
    linarith [Finset.sum_union_inter (s₁ := s₁) (s₂ := s₂) (f := f),
      Finset.sum_nonneg fun m (_ : m ∈ s₁ ∩ s₂) ↦ hf_nn m]
  have h1 := Finset.sum_le_sum_of_subset_of_nonneg hsub fun m _ _ ↦ hf_nn m
  linarith [hunion_le ({-1, 0, 1} : Finset ℤ) (s_pos ∪ s_neg), hunion_le s_pos s_neg]

private lemma integrable_and_markov_exp_rpow {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {β A : ℝ} (hβ : 0 ≤ β) (hA : 0 ≤ A)
    (hlight : ∫⁻ z, ENNReal.ofReal (Real.exp (|z| ^ β)) ∂μ ≤ ENNReal.ofReal A) :
    Integrable (fun z ↦ Real.exp (|z| ^ β)) μ ∧
      (∫ z, Real.exp (|z| ^ β) ∂μ ≤ A) ∧
      ∀ {S : Set ℝ}, MeasurableSet S → ∀ {r : ℝ}, 0 ≤ r → (∀ z ∈ S, r ≤ |z|) →
        μ.real S ≤ A * Real.exp (-r ^ β) := by
  have hm : Measurable fun z : ℝ ↦ Real.exp (|z| ^ β) :=
    Real.continuous_exp.measurable.comp (continuous_abs.measurable.pow_const β)
  have hlt_top : ∫⁻ z, ‖Real.exp (|z| ^ β)‖ₑ ∂μ < ⊤ := by
    have heq : (fun z : ℝ ↦ ‖Real.exp (|z| ^ β)‖ₑ) = fun z ↦ ENNReal.ofReal (Real.exp (|z| ^ β)) :=
      funext fun z ↦ by rw [Real.eNorm_eq_ofReal_abs, abs_of_pos (Real.exp_pos _)]
    rw [heq]; exact hlight.trans_lt ENNReal.ofReal_lt_top
  have hint : Integrable (fun z ↦ Real.exp (|z| ^ β)) μ := ⟨hm.aestronglyMeasurable, hlt_top⟩
  have hint_le : ∫ z, Real.exp (|z| ^ β) ∂μ ≤ A := by
    refine (ENNReal.ofReal_le_ofReal_iff hA).1 ?_
    rw [ofReal_integral_eq_lintegral_ofReal hint
      (Filter.Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)]
    exact hlight
  refine ⟨hint, hint_le, fun {S} hS {r} hr hSr ↦ ?_⟩
  have hmarkov : Real.exp (r ^ β) * μ.real S ≤ ∫ z, Real.exp (|z| ^ β) ∂μ := by
    calc Real.exp (r ^ β) * μ.real S
        = ∫ _z in S, Real.exp (r ^ β) ∂μ := by rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ z in S, Real.exp (|z| ^ β) ∂μ :=
          setIntegral_mono_on (integrableOn_const (measure_ne_top μ S)) hint.integrableOn hS
            fun z hz ↦ Real.exp_le_exp.2 (Real.rpow_le_rpow hr (hSr z hz) hβ)
      _ ≤ ∫ z, Real.exp (|z| ^ β) ∂μ :=
          setIntegral_le_integral hint (Filter.Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)
  rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _), mul_comm]
  exact hmarkov.trans hint_le

private lemma outer_tail_concentration {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {β A u : ℝ} (hβ : 1 < β) (hA : 1 ≤ A)
    (hlight : ∫⁻ z, ENNReal.ofReal (Real.exp (|z| ^ β)) ∂μ ≤ ENNReal.ofReal A)
    {N M₁ : ℕ} (hN : 1 ≤ N) (hu0 : 0 < u) (hu1 : u ≤ 1 / 2) (hM₁_ge : 2 ≤ M₁)
    (hM₁_rpow : 4 * Real.log (1 / u) + 2 * Real.log (64 * A) + 1 ≤ (M₁ : ℝ) ^ β) :
    (∫⁻ z, ENNReal.ofReal (max (|z| - M₁) 0) ∂μ ≤ ENNReal.ofReal (u / 64)) ∧
      (Measure.pi fun _ : Fin N ↦ μ).real
        {z : Fin N → ℝ | ENNReal.ofReal (u / 16) ≤
          ∫⁻ x, ENNReal.ofReal (max (|x| - M₁) 0) ∂uniformProbMeasure z} ≤
        Real.exp (-(N : ℝ) * u ^ 2 / 32) := by
  have : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
  have hM_pos : (0 : ℝ) < M₁ := by exact_mod_cast (by omega : 0 < M₁)
  rcases integrable_and_markov_exp_rpow (by linarith) (by linarith) hlight with ⟨hint, hint_le, _⟩
  let g : ℝ → ℝ := fun z ↦ max (|z| - M₁) 0
  have hg_meas : Measurable g := (continuous_abs.measurable.sub measurable_const).max
    measurable_const
  have hpt : ∀ z : ℝ, Real.exp (g z / 2) - 1 ≤
      Real.exp (-(M₁ : ℝ) ^ β / 2) * Real.exp (|z| ^ β) := by
    intro z
    by_cases hz : |z| ≤ M₁
    · rw [show g z = 0 from max_eq_right (by linarith), zero_div, Real.exp_zero, sub_self]
      positivity
    · push Not at hz
      have hg_eq : g z = |z| - M₁ := max_eq_left (by linarith)
      have hrpow_div : |z| / (M₁ : ℝ) ≤ |z| ^ β / (M₁ : ℝ) ^ β := by
        calc |z| / (M₁ : ℝ) = (|z| / (M₁ : ℝ)) ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ (|z| / (M₁ : ℝ)) ^ β :=
              Real.rpow_le_rpow_of_exponent_le ((one_le_div hM_pos).2 hz.le) hβ.le
          _ = |z| ^ β / (M₁ : ℝ) ^ β := Real.div_rpow (abs_nonneg z) hM_pos.le β
      have hM_rpow_ge : (M₁ : ℝ) ≤ (M₁ : ℝ) ^ β := by
        simpa using Real.rpow_le_rpow_of_exponent_le
          (by exact_mod_cast (by omega : 1 ≤ M₁) : (1 : ℝ) ≤ M₁) hβ.le
      have hslope : 1 ≤ (M₁ : ℝ) ^ β / (M₁ : ℝ) := (one_le_div hM_pos).2 hM_rpow_ge
      have hmul : (M₁ : ℝ) ^ β / (M₁ : ℝ) * |z| ≤ |z| ^ β := by
        have h := mul_le_mul_of_nonneg_left hrpow_div (Real.rpow_nonneg hM_pos.le β)
        rw [mul_div_cancel₀ _ (Real.rpow_pos_of_pos hM_pos β).ne'] at h
        linarith [show (M₁ : ℝ) ^ β * (|z| / (M₁ : ℝ)) = (M₁ : ℝ) ^ β / (M₁ : ℝ) * |z| by ring]
      have hdiff : |z| - M₁ ≤ |z| ^ β - (M₁ : ℝ) ^ β := by
        have h1 : |z| - M₁ ≤ (M₁ : ℝ) ^ β / (M₁ : ℝ) * (|z| - M₁) :=
          le_mul_of_one_le_left (by linarith) hslope
        rw [mul_sub, div_mul_cancel₀ _ hM_pos.ne'] at h1
        linarith
      have hexp_le : Real.exp (g z / 2) ≤ Real.exp (-(M₁ : ℝ) ^ β / 2) * Real.exp (|z| ^ β) := by
        rw [hg_eq, ← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
      linarith
  have hfactor : Real.exp (-(M₁ : ℝ) ^ β / 2) * A ≤ u / 128 := by
    have hlog_2u : Real.log (2 / u) ≤ 2 * Real.log (1 / u) := by
      rw [show 2 * Real.log (1 / u) = Real.log ((1 / u) ^ 2) by rw [Real.log_pow, Nat.cast_ofNat]]
      refine Real.log_le_log (by positivity) ?_
      rw [div_le_iff₀ hu0, show (1 / u) ^ 2 * u = 1 / u by field_simp, le_div_iff₀ hu0]
      linarith
    have hlog_sum : Real.log (128 * A / u) ≤ (M₁ : ℝ) ^ β / 2 := by
      rw [show 128 * A / u = (2 / u) * (64 * A) by ring,
        Real.log_mul (by positivity) (by positivity)]
      linarith
    have hexp_lb : 128 * A / u ≤ Real.exp ((M₁ : ℝ) ^ β / 2) :=
      (Real.log_le_iff_le_exp (by positivity)).1 hlog_sum
    rw [show -(M₁ : ℝ) ^ β / 2 = -((M₁ : ℝ) ^ β / 2) by ring, Real.exp_neg,
      inv_mul_eq_div, div_le_iff₀ (Real.exp_pos _)]
    linarith [(div_le_iff₀ hu0).1 hexp_lb]
  let C : ℝ := Real.exp (-(M₁ : ℝ) ^ β / 2)
  have hexp_g_int : Integrable (fun z ↦ Real.exp (g z / 2)) μ :=
    Integrable.mono' ((integrable_const 1).add (hint.const_mul C))
      (Real.continuous_exp.measurable.comp (hg_meas.div_const 2)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun z ↦ by
        dsimp [C]; rw [abs_of_pos (Real.exp_pos _)]; linarith [hpt z])
  have hg_lint_le : ∫⁻ z, ENNReal.ofReal (g z) ∂μ ≤ ENNReal.ofReal (u / 64) := by
    calc ∫⁻ z, ENNReal.ofReal (g z) ∂μ
        ≤ ∫⁻ z, ENNReal.ofReal (2 * (C * Real.exp (|z| ^ β))) ∂μ :=
          lintegral_mono fun z ↦ ENNReal.ofReal_le_ofReal
            (by dsimp [C]; linarith [Real.add_one_le_exp (g z / 2), hpt z])
      _ = ENNReal.ofReal (2 * (C * ∫ z, Real.exp (|z| ^ β) ∂μ)) := by
          rw [← ofReal_integral_eq_lintegral_ofReal ((hint.const_mul C).const_mul 2)
            (Filter.Eventually.of_forall fun _ ↦ by dsimp [C]; positivity), integral_const_mul,
            integral_const_mul]
      _ ≤ ENNReal.ofReal (u / 64) :=
          ENNReal.ofReal_le_ofReal (by dsimp [C]; nlinarith [Real.exp_pos (-(M₁ : ℝ) ^ β / 2)])
  refine ⟨hg_lint_le, ?_⟩
  have hmgf_le : ∫ z, Real.exp (g z / 2) ∂μ ≤ Real.exp (u / 128) := by
    have h1 : ∫ z, Real.exp (g z / 2) ∂μ ≤ ∫ z, (1 + C * Real.exp (|z| ^ β)) ∂μ :=
      integral_mono hexp_g_int ((integrable_const 1).add (hint.const_mul C))
        fun z ↦ by dsimp [C]; linarith [hpt z]
    rw [integral_add (integrable_const 1) (hint.const_mul C), integral_const, probReal_univ,
      one_smul, integral_const_mul] at h1
    exact (h1.trans (by dsimp [C]; nlinarith [Real.exp_pos (-(M₁ : ℝ) ^ β / 2)] :
      _ ≤ 1 + u / 128)).trans (by linarith [Real.add_one_le_exp (u / 128)])
  let P_N := Measure.pi fun _ : Fin N ↦ μ
  let F : (Fin N → ℝ) → ℝ := fun d ↦ ∏ i : Fin N, Real.exp (g (d i) / 2)
  have hF_int : Integrable F P_N :=
    MeasureTheory.Integrable.fintype_prod (f := fun _ z ↦ Real.exp (g z / 2)) fun _ ↦ hexp_g_int
  have hF_mean : ∫ d, F d ∂P_N ≤ Real.exp ((N : ℝ) * u / 128) := by
    have heq := MeasureTheory.integral_fintype_prod_eq_pow (ι := Fin N)
      (fun z ↦ Real.exp (g z / 2)) (μ := μ)
    rw [Fintype.card_fin] at heq
    exact (heq.trans_le (pow_le_pow_left₀ (integral_nonneg fun _ ↦ (Real.exp_pos _).le) hmgf_le
      N)).trans_eq (by rw [← Real.exp_natCast_mul]; ring_nf)
  let Bad₁ : Set (Fin N → ℝ) := {d : Fin N → ℝ | u / 16 ≤ (N : ℝ)⁻¹ * ∑ i : Fin N, g (d i)}
  have hBad₁_meas : MeasurableSet Bad₁ := measurableSet_le measurable_const
    (measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ ↦
      hg_meas.comp (measurable_pi_apply i)))
  have hev_sub : {z : Fin N → ℝ | ENNReal.ofReal (u / 16) ≤
      ∫⁻ x, ENNReal.ofReal (g x) ∂uniformProbMeasure z} ⊆ Bad₁ := by
    intro d hd
    have hlint_d : ∫⁻ x, ENNReal.ofReal (g x) ∂uniformProbMeasure d =
        ENNReal.ofReal ((N : ℝ)⁻¹ * ∑ i : Fin N, g (d i)) := by
      rw [uniformProbMeasure_def, lintegral_finiteProbMeasure, Fintype.card_fin]
      rw [Finset.sum_congr rfl fun i _ ↦ (ENNReal.ofReal_mul (by positivity)).symm,
        ← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ mul_nonneg (by positivity) (le_max_right _ _),
        ← Finset.mul_sum]
    have hd' : ENNReal.ofReal (u / 16) ≤ ∫⁻ x, ENNReal.ofReal (g x) ∂uniformProbMeasure d := hd
    rw [hlint_d] at hd'
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by positivity)
      (Finset.sum_nonneg fun _ _ ↦ le_max_right _ _))).1 hd'
  have hmarkov : Real.exp ((N : ℝ) * u / 32) * P_N.real Bad₁ ≤ ∫ d, F d ∂P_N := by
    calc Real.exp ((N : ℝ) * u / 32) * P_N.real Bad₁
        = ∫ _d in Bad₁, Real.exp ((N : ℝ) * u / 32) ∂P_N := by
          rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ d in Bad₁, F d ∂P_N := by
          refine setIntegral_mono_on (integrableOn_const (measure_ne_top P_N _)) hF_int.integrableOn
            hBad₁_meas fun d hd ↦ ?_
          dsimp [F]
          rw [← Real.exp_sum]
          refine Real.exp_le_exp.2 ?_
          rw [← Finset.sum_div]
          have hd' : u / 16 ≤ (N : ℝ)⁻¹ * ∑ i : Fin N, g (d i) := hd
          have hmul := mul_le_mul_of_nonneg_left hd' hN_pos.le
          rw [← mul_assoc, mul_inv_cancel₀ hN_pos.ne', one_mul] at hmul
          linarith
      _ ≤ ∫ d, F d ∂P_N := setIntegral_le_integral hF_int
          (Filter.Eventually.of_forall fun _ ↦ Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le)
  have hBad₁_le : P_N.real Bad₁ ≤ Real.exp (-(N : ℝ) * u ^ 2 / 32) := by
    have h1 : P_N.real Bad₁ ≤ Real.exp ((N : ℝ) * u / 128) / Real.exp ((N : ℝ) * u / 32) := by
      rw [le_div_iff₀ (Real.exp_pos _), mul_comm]; exact hmarkov.trans hF_mean
    rw [← Real.exp_sub] at h1
    refine h1.trans (Real.exp_le_exp.2 ?_)
    have hu2 : u ^ 2 ≤ u / 2 := by nlinarith
    have hNu2 : (N : ℝ) * u ^ 2 ≤ (N : ℝ) * u / 2 := by
      linarith [mul_le_mul_of_nonneg_left hu2 hN_pos.le,
        show (N : ℝ) * (u / 2) = (N : ℝ) * u / 2 by ring]
    linarith [mul_pos hN_pos hu0, show -(N : ℝ) * u ^ 2 / 32 = -((N : ℝ) * u ^ 2) / 32 by ring]
  exact (MeasureTheory.measureReal_mono (μ := P_N) hev_sub (measure_ne_top P_N _)).trans hBad₁_le

private lemma sum_Ico_weights_le {β : ℝ} (hβ : 1 < β) (M : ℕ) :
    (∑ m ∈ Finset.Ico (-(M : ℤ)) (M : ℤ),
        Real.exp (-(1 / 4 : ℝ) * max (|(m : ℝ)| - 1) 0 ^ β) ≤ 12) ∧
      (∑ m ∈ Finset.Ico (-(M : ℤ)) (M : ℤ),
        Real.exp (-max (|(m : ℝ)| - 1) 0 ^ β) ≤ 5) := by
  have h1 := sum_Ico_exp_rpow_le hβ (by norm_num : (0 : ℝ) < 1 / 4) M
  have h2 := sum_Ico_exp_rpow_le hβ zero_lt_one M
  simp only [neg_one_mul] at h2
  have hp4 : Real.exp (-(1 / 4 : ℝ)) * Real.exp (1 / 4) = 1 := by rw [← Real.exp_add]; norm_num
  have he4 : Real.exp (-(1 / 4 : ℝ)) ≤ 4 / 5 := by
    nlinarith [Real.exp_pos (-(1 / 4 : ℝ)), Real.add_one_le_exp (1 / 4 : ℝ), hp4]
  have hq4 : Real.exp (-(1 / 4 : ℝ)) / (1 - Real.exp (-(1 / 4 : ℝ))) ≤ 4 :=
    (div_le_iff₀ (by linarith)).2 (by linarith)
  have hp1 : Real.exp (-1 : ℝ) * Real.exp 1 = 1 := by rw [← Real.exp_add]; norm_num
  have he1 : Real.exp (-1 : ℝ) ≤ 1 / 2 := by
    nlinarith [Real.exp_pos (-1 : ℝ), Real.add_one_le_exp (1 : ℝ), hp1]
  have hq1 : Real.exp (-1 : ℝ) / (1 - Real.exp (-1 : ℝ)) ≤ 1 :=
    (div_le_iff₀ (by linarith)).2 (by linarith)
  exact ⟨by linarith, by linarith⟩

private lemma grid_point_concentration {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {β A u C_A : ℝ} (hβ : 1 < β) (hA : 1 ≤ A)
    (hlight : ∫⁻ z, ENNReal.ofReal (Real.exp (|z| ^ β)) ∂μ ≤ ENNReal.ofReal A)
    {N M₁ : ℕ} (hN : 1 ≤ N) (hu0 : 0 < u) (hu1 : u ≤ 1 / 2)
    (hC_A : 0 < 8 + C_A) (huM : (M₁ : ℝ) + 1 ≤ (8 + C_A) / Real.sqrt u)
    (hNu2 : max (8 / ((1 / 768 : ℝ) ^ 2 / (4 * A))) (2048 * (8 + C_A) ^ 2) ≤ (N : ℝ) * u ^ 2) :
    let c₀ : ℝ := 1 / 768
    let κ : ℝ := c₀ ^ 2 / (4 * A)
    let c_lin : ℝ := 3 / (256 * (8 + C_A))
    let t₀ : ℤ → ℝ := fun m ↦
      max (c₀ * Real.exp (-(1 / 4 : ℝ) * max (|(m : ℝ)| - 1) 0 ^ β) * u)
        (u / (32 * ((M₁ : ℝ) + 1)))
    (∑ m ∈ Finset.Ico (-(M₁ : ℤ)) (M₁ : ℤ), t₀ m ≤ 5 * u / 64) ∧
      (Measure.pi fun _ : Fin N ↦ μ).real
        (⋃ m ∈ Finset.Ico (-(M₁ : ℤ)) (M₁ : ℤ),
          {z : Fin N → ℝ | t₀ m ≤ |cdf μ m - cdf (uniformProbMeasure z) m|}) ≤
        10 * Real.exp (-(κ / 2) * ((N : ℝ) * u ^ 2)) +
          2 * Real.exp (-c_lin * ((N : ℝ) * u ^ 2)) := by
  intro c₀ κ c_lin t₀
  have : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
  have hsu_pos : 0 < Real.sqrt u := Real.sqrt_pos.2 hu0
  have hsu_le1 : Real.sqrt u ≤ 1 := Real.sqrt_le_one.2 (by linarith only [hu1])
  rcases integrable_and_markov_exp_rpow (by linarith only [hβ]) (by linarith only [hA]) hlight with
    ⟨_, _, hmarkov⟩
  rcases sum_Ico_weights_le hβ M₁ with ⟨hw_sum, hr_sum⟩
  let r : ℤ → ℝ := fun m ↦ max (|(m : ℝ)| - 1) 0
  let w : ℤ → ℝ := fun m ↦ Real.exp (-(1 / 4 : ℝ) * r m ^ β)
  let Grid : Finset ℤ := Finset.Ico (-(M₁ : ℤ)) (M₁ : ℤ)
  have hcard : (Grid.card : ℝ) = 2 * (M₁ : ℝ) := by
    dsimp [Grid]
    rw [Int.card_Ico, show (M₁ : ℤ) - -(M₁ : ℤ) = ↑(2 * M₁) by omega, Int.toNat_natCast]
    push_cast; ring
  have ht₀_sum : ∑ m ∈ Grid, t₀ m ≤ 5 * u / 64 := by
    have hpt : ∀ m ∈ Grid, t₀ m ≤ c₀ * u * w m + u / (32 * ((M₁ : ℝ) + 1)) := fun m _ ↦ by
      have h1 : 0 ≤ c₀ * w m * u := by dsimp [c₀, w]; positivity
      have h2 : 0 ≤ u / (32 * ((M₁ : ℝ) + 1)) := by positivity
      exact (max_le_add_of_nonneg h1 h2).trans_eq (by ring)
    refine (Finset.sum_le_sum hpt).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, hcard]
    have hdiv : 2 * (M₁ : ℝ) * (u / (32 * ((M₁ : ℝ) + 1))) ≤ 4 * u / 64 := by
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith only [hu0]
    have hw' : c₀ * u * ∑ m ∈ Grid, w m ≤ u / 64 := by
      dsimp [c₀, Grid, w, r]
      linarith only [mul_le_mul_of_nonneg_left hw_sum (by positivity : (0 : ℝ) ≤ 1 / 768 * u)]
    linarith only [hw', hdiv]
  refine ⟨ht₀_sum, ?_⟩
  let P_N := Measure.pi fun _ : Fin N ↦ μ
  have hκ_pos : 0 < κ := by dsimp [κ, c₀]; positivity
  have hX_ge : 8 ≤ κ * ((N : ℝ) * u ^ 2) :=
    (div_le_iff₀' hκ_pos).1 ((le_max_left _ _).trans hNu2)
  have hlin_ge : 2048 * (8 + C_A) ^ 2 ≤ (N : ℝ) * u ^ 2 := (le_max_right _ _).trans hNu2
  have hm_bound : ∀ m ∈ Grid, P_N.real {z | t₀ m ≤ |cdf μ m - cdf (uniformProbMeasure z) m|} ≤
      2 * Real.exp (-(κ / 2) * ((N : ℝ) * u ^ 2)) * Real.exp (-r m ^ β) +
        2 * Real.exp (-2 * (M₁ : ℝ)) * Real.exp (-c_lin * ((N : ℝ) * u ^ 2)) := by
    intro m _
    let Sm : Set ℝ := if 0 ≤ m then Set.Ioi (m : ℝ) else Set.Iic (m : ℝ)
    have hSm : MeasurableSet Sm := by
      dsimp [Sm]; split_ifs <;> [exact measurableSet_Ioi; exact measurableSet_Iic]
    have hSm_eq : ∀ (η : Measure ℝ) [IsProbabilityMeasure η],
        |cdf μ m - cdf η m| = |η.real Sm - μ.real Sm| := fun η _ ↦ by
      dsimp [Sm]; split_ifs with hm0
      · rw [Measure.measureReal_Ioi_eq_one_sub_cdf, Measure.measureReal_Ioi_eq_one_sub_cdf]
        exact congrArg abs (by ring)
      · rw [← cdf_eq_real, ← cdf_eq_real, abs_sub_comm]
    have hqm_le : μ.real Sm ≤ A * Real.exp (-r m ^ β) := by
      refine hmarkov hSm (le_max_right _ _) fun x hx ↦ ?_
      dsimp [Sm, r] at hx ⊢
      split_ifs at hx with hm0
      · rw [Set.mem_Ioi] at hx
        have hm_nn : (0 : ℝ) ≤ m := by exact_mod_cast hm0
        rw [abs_of_nonneg hm_nn, abs_of_pos (hm_nn.trans_lt hx)]
        exact max_le (by linarith only [hx]) (by linarith only [hm_nn, hx])
      · rw [Set.mem_Iic] at hx
        have hm1 : (m : ℝ) ≤ -1 := by exact_mod_cast (show m ≤ -1 by omega)
        rw [abs_of_nonpos (by linarith only [hm1]), abs_of_nonpos (by linarith only [hx, hm1])]
        exact max_le (by linarith only [hx]) (by linarith only [hx, hm1])
    have ht₀_pos : 0 < t₀ m := lt_of_lt_of_le (by positivity) (le_max_right _ _)
    have hev : {z : Fin N → ℝ | t₀ m ≤ |cdf μ m - cdf (uniformProbMeasure z) m|} =
        {z | t₀ m ≤ |(uniformProbMeasure z).real Sm - μ.real Sm|} := by
      ext z
      have : IsProbabilityMeasure (uniformProbMeasure z) :=
        isProbabilityMeasure_uniformProbMeasure z
      simp only [Set.mem_ofPred_eq, hSm_eq (uniformProbMeasure z)]
    rw [hev]
    have hbern := empirical_bernstein_indicator_le μ hN hSm le_rfl ht₀_pos
    rcases le_or_gt (t₀ m / 3) (μ.real Sm) with hvar | hlin
    · have hqm_pos : 0 < μ.real Sm := (by positivity : 0 < t₀ m / 3).trans_le hvar
      have hden_le : 2 * (μ.real Sm + t₀ m / 3) ≤ 4 * A * Real.exp (-r m ^ β) := by
        linarith only [hvar, hqm_le]
      have ht₀_sq : c₀ ^ 2 * Real.exp (-(1 / 2 : ℝ) * r m ^ β) * u ^ 2 ≤ (t₀ m) ^ 2 := by
        have h1 : c₀ * w m * u ≤ t₀ m := le_max_left _ _
        calc c₀ ^ 2 * Real.exp (-(1 / 2 : ℝ) * r m ^ β) * u ^ 2
            = (c₀ * w m * u) ^ 2 := by
              dsimp [w]; rw [mul_pow, mul_pow, ← Real.exp_natCast_mul]; ring_nf
          _ ≤ (t₀ m) ^ 2 := pow_le_pow_left₀ (by dsimp [c₀, w]; positivity) h1 2
      have hrat : κ * Real.exp (r m ^ β / 2) * ((N : ℝ) * u ^ 2) ≤
          (N : ℝ) * (t₀ m) ^ 2 / (2 * (μ.real Sm + t₀ m / 3)) := by
        rw [le_div_iff₀ (by positivity)]
        calc κ * Real.exp (r m ^ β / 2) * ((N : ℝ) * u ^ 2) * (2 * (μ.real Sm + t₀ m / 3))
            ≤ κ * Real.exp (r m ^ β / 2) * ((N : ℝ) * u ^ 2) * (4 * A * Real.exp (-r m ^ β)) :=
              mul_le_mul_of_nonneg_left hden_le (by positivity)
          _ = (N : ℝ) * (c₀ ^ 2 * Real.exp (-(1 / 2 : ℝ) * r m ^ β) * u ^ 2) := by
              dsimp [κ]
              have hexp_eq : Real.exp (r m ^ β / 2) * Real.exp (-r m ^ β) =
                  Real.exp (-(1 / 2 : ℝ) * r m ^ β) := by rw [← Real.exp_add]; ring_nf
              calc c₀ ^ 2 / (4 * A) * Real.exp (r m ^ β / 2) * ((N : ℝ) * u ^ 2) *
                    (4 * A * Real.exp (-r m ^ β))
                  = (N : ℝ) * (c₀ ^ 2 * (Real.exp (r m ^ β / 2) * Real.exp (-r m ^ β)) * u ^ 2) *
                      ((4 * A) / (4 * A)) := by ring
                _ = _ := by rw [hexp_eq, div_self (by positivity), mul_one]
          _ ≤ (N : ℝ) * (t₀ m) ^ 2 := mul_le_mul_of_nonneg_left ht₀_sq hN_pos.le
      set E := Real.exp (r m ^ β / 2)
      set X := κ * ((N : ℝ) * u ^ 2)
      set R := r m ^ β
      have hE1 : 1 + R / 2 ≤ E := by linarith only [Real.add_one_le_exp (R / 2)]
      have hrm_nn : 0 ≤ R := Real.rpow_nonneg (le_max_right _ _) β
      have hexp_dom : (κ / 2) * ((N : ℝ) * u ^ 2) + R ≤ E * X := by
        have h1 : X / 2 + R ≤ (1 + R / 2) * X := by nlinarith only [hX_ge, hrm_nn]
        have h2 : (1 + R / 2) * X ≤ E * X :=
          mul_le_mul_of_nonneg_right hE1 (by linarith only [hX_ge])
        linarith only [h1, h2, show (κ / 2) * ((N : ℝ) * u ^ 2) = X / 2 by dsimp [X]; ring]
      have hterm1 : 2 * Real.exp (-(N : ℝ) * (t₀ m) ^ 2 / (2 * (μ.real Sm + t₀ m / 3))) ≤
          2 * Real.exp (-(κ / 2) * ((N : ℝ) * u ^ 2)) * Real.exp (-R) := by
        rw [mul_assoc, ← Real.exp_add]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) zero_le_two
        have hrat' : E * X ≤ (N : ℝ) * (t₀ m) ^ 2 / (2 * (μ.real Sm + t₀ m / 3)) := by
          simpa only [E, X, mul_assoc, mul_left_comm κ] using hrat
        linarith only [hexp_dom, hrat', show -(N : ℝ) * (t₀ m) ^ 2 / (2 * (μ.real Sm + t₀ m / 3)) =
          -((N : ℝ) * (t₀ m) ^ 2 / (2 * (μ.real Sm + t₀ m / 3))) by ring]
      exact (hbern.trans hterm1).trans (le_add_of_nonneg_right (by positivity))
    · have hden_le : 2 * (μ.real Sm + t₀ m / 3) ≤ (4 / 3 : ℝ) * t₀ m := by linarith only [hlin]
      have ht₀_lb : u * Real.sqrt u / (32 * (8 + C_A)) ≤ t₀ m := by
        refine le_trans ?_ (le_max_right _ _)
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have hmul := mul_le_mul_of_nonneg_left ((le_div_iff₀ hsu_pos).1 huM)
          (by positivity : 0 ≤ 32 * u)
        linarith only [hmul, show 32 * u * (((M₁ : ℝ) + 1) * Real.sqrt u) =
          u * Real.sqrt u * (32 * ((M₁ : ℝ) + 1)) by ring,
          show 32 * u * (8 + C_A) = u * (32 * (8 + C_A)) by ring]
      have hrat : 2 * c_lin * (N : ℝ) * u * Real.sqrt u ≤
          (N : ℝ) * (t₀ m) ^ 2 / (2 * (μ.real Sm + t₀ m / 3)) := by
        have hden_pos : 0 < 2 * (μ.real Sm + t₀ m / 3) := by
          linarith only [measureReal_nonneg (μ := μ) (s := Sm), ht₀_pos]
        rw [le_div_iff₀ hden_pos]
        have h1 : 2 * c_lin * (N : ℝ) * u * Real.sqrt u ≤ (3 / 4 : ℝ) * (N : ℝ) * t₀ m := by
          have hmul := mul_le_mul_of_nonneg_left ht₀_lb (by positivity : 0 ≤ (3 / 4 : ℝ) * N)
          have heq : (3 / 4 : ℝ) * N * (u * Real.sqrt u / (32 * (8 + C_A))) =
              2 * c_lin * N * u * Real.sqrt u := by dsimp [c_lin]; field_simp; ring
          linarith only [hmul, heq]
        calc 2 * c_lin * (N : ℝ) * u * Real.sqrt u * (2 * (μ.real Sm + t₀ m / 3))
            ≤ ((3 / 4 : ℝ) * (N : ℝ) * t₀ m) * ((4 / 3 : ℝ) * t₀ m) :=
              mul_le_mul h1 hden_le hden_pos.le (by positivity)
          _ = (N : ℝ) * (t₀ m) ^ 2 := by ring
      have hu_su : u ^ 2 ≤ u * Real.sqrt u := by
        calc u ^ 2 = u * (Real.sqrt u * Real.sqrt u) := by rw [Real.mul_self_sqrt hu0.le, sq]
          _ ≤ u * (Real.sqrt u * 1) := mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hsu_le1 hsu_pos.le) hu0.le
          _ = u * Real.sqrt u := by ring
      have hhalf1 : c_lin * ((N : ℝ) * u ^ 2) ≤ c_lin * (N : ℝ) * u * Real.sqrt u := by
        have hcN : 0 ≤ c_lin * (N : ℝ) := by dsimp [c_lin]; positivity
        calc c_lin * ((N : ℝ) * u ^ 2) = c_lin * (N : ℝ) * u ^ 2 := by ring
          _ ≤ c_lin * (N : ℝ) * (u * Real.sqrt u) := mul_le_mul_of_nonneg_left hu_su hcN
          _ = c_lin * (N : ℝ) * u * Real.sqrt u := by ring
      have hhalf2 : 2 * (M₁ : ℝ) ≤ c_lin * (N : ℝ) * u * Real.sqrt u := by
        have h1 : 24 * (8 + C_A) ≤ c_lin * ((N : ℝ) * u ^ 2) := by
          calc 24 * (8 + C_A) = c_lin * (2048 * (8 + C_A) ^ 2) := by
                dsimp [c_lin]; field_simp; ring
            _ ≤ c_lin * ((N : ℝ) * u ^ 2) :=
                mul_le_mul_of_nonneg_left hlin_ge (by dsimp [c_lin]; positivity)
        have h2 : 2 * (M₁ : ℝ) * Real.sqrt u ≤ 24 * (8 + C_A) := by
          have hm := (le_div_iff₀ hsu_pos).1 huM
          linarith only [hm, hsu_pos, hC_A]
        have h3 : (c_lin * (N : ℝ) * u * Real.sqrt u) * Real.sqrt u =
            c_lin * ((N : ℝ) * u ^ 2) := by
          calc (c_lin * (N : ℝ) * u * Real.sqrt u) * Real.sqrt u
              = c_lin * (N : ℝ) * u * (Real.sqrt u * Real.sqrt u) := by ring
            _ = c_lin * ((N : ℝ) * u ^ 2) := by rw [Real.mul_self_sqrt hu0.le]; ring
        exact le_of_mul_le_mul_right (by linarith only [h1, h2, h3]) hsu_pos
      have hterm2 : 2 * Real.exp (-(N : ℝ) * (t₀ m) ^ 2 / (2 * (μ.real Sm + t₀ m / 3))) ≤
          2 * Real.exp (-2 * (M₁ : ℝ)) * Real.exp (-c_lin * ((N : ℝ) * u ^ 2)) := by
        rw [mul_assoc, ← Real.exp_add]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) zero_le_two
        linarith only [hhalf1, hhalf2, hrat,
          show -(N : ℝ) * (t₀ m) ^ 2 / (2 * (μ.real Sm + t₀ m / 3)) =
            -((N : ℝ) * (t₀ m) ^ 2 / (2 * (μ.real Sm + t₀ m / 3))) by ring,
          show 2 * c_lin * (N : ℝ) * u * Real.sqrt u =
            c_lin * (N : ℝ) * u * Real.sqrt u + c_lin * (N : ℝ) * u * Real.sqrt u by ring]
      exact (hbern.trans hterm2).trans (le_add_of_nonneg_left (by positivity))
  calc P_N.real (⋃ m ∈ Grid, {z | t₀ m ≤ |cdf μ m - cdf (uniformProbMeasure z) m|})
      ≤ ∑ m ∈ Grid, P_N.real {z | t₀ m ≤ |cdf μ m - cdf (uniformProbMeasure z) m|} :=
        MeasureTheory.measureReal_biUnion_finset_le _ _
    _ ≤ ∑ m ∈ Grid, (2 * Real.exp (-(κ / 2) * ((N : ℝ) * u ^ 2)) * Real.exp (-r m ^ β) +
          2 * Real.exp (-2 * (M₁ : ℝ)) * Real.exp (-c_lin * ((N : ℝ) * u ^ 2))) :=
        Finset.sum_le_sum hm_bound
    _ ≤ 10 * Real.exp (-(κ / 2) * ((N : ℝ) * u ^ 2)) +
          2 * Real.exp (-c_lin * ((N : ℝ) * u ^ 2)) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, hcard]
        have hM_exp : 2 * (M₁ : ℝ) * Real.exp (-2 * (M₁ : ℝ)) ≤ 1 := by
          have hp : Real.exp (-2 * (M₁ : ℝ)) * Real.exp (2 * (M₁ : ℝ)) = 1 := by
            rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
          nlinarith only [Real.exp_pos (-2 * (M₁ : ℝ)), Real.add_one_le_exp (2 * (M₁ : ℝ)), hp]
        have hs1 : 2 * Real.exp (-(κ / 2) * ((N : ℝ) * u ^ 2)) * ∑ m ∈ Grid, Real.exp (-r m ^ β) ≤
            10 * Real.exp (-(κ / 2) * ((N : ℝ) * u ^ 2)) := by
          have hr' : ∑ m ∈ Grid, Real.exp (-r m ^ β) ≤ 5 := hr_sum
          linarith only [mul_le_mul_of_nonneg_left hr'
            (by positivity : 0 ≤ 2 * Real.exp (-(κ / 2) * ((N : ℝ) * u ^ 2)))]
        have hs2 : 2 * (M₁ : ℝ) *
            (2 * Real.exp (-2 * (M₁ : ℝ)) * Real.exp (-c_lin * ((N : ℝ) * u ^ 2))) ≤
            2 * Real.exp (-c_lin * ((N : ℝ) * u ^ 2)) := by
          calc 2 * (M₁ : ℝ) *
                (2 * Real.exp (-2 * (M₁ : ℝ)) * Real.exp (-c_lin * ((N : ℝ) * u ^ 2)))
              = (2 * (M₁ : ℝ) * Real.exp (-2 * (M₁ : ℝ))) *
                  (2 * Real.exp (-c_lin * ((N : ℝ) * u ^ 2))) := by ring
            _ ≤ 1 * (2 * Real.exp (-c_lin * ((N : ℝ) * u ^ 2))) :=
                mul_le_mul_of_nonneg_right hM_exp (by positivity)
            _ = _ := one_mul _
        linarith only [hs1, hs2]

private lemma dyadic_middle_concentration {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {β A u C_A : ℝ} (hβ : 1 < β) (hA : 1 ≤ A)
    (hlight : ∫⁻ z, ENNReal.ofReal (Real.exp (|z| ^ β)) ∂μ ≤ ENNReal.ofReal A)
    {N M₁ : ℕ} (hN : 1 ≤ N) (hu0 : 0 < u) (hu1 : u ≤ 1 / 2)
    (hC_A : 0 < 8 + C_A) (huM : (M₁ : ℝ) + 1 ≤ (8 + C_A) / Real.sqrt u)
    (hNu2 : max (8 / ((1 / 768 : ℝ) ^ 2 / (4 * A))) (2048 * (8 + C_A) ^ 2) ≤ (N : ℝ) * u ^ 2) :
    (Measure.pi fun _ : Fin N ↦ μ).real
      {z : Fin N → ℝ | ENNReal.ofReal (u / 2) <
        ∫⁻ s in Set.Ioc (-(M₁ : ℝ)) (M₁ : ℝ),
          ‖cdf μ s - cdf (uniformProbMeasure z) s‖ₑ ∂volume} ≤
      24 * Real.exp (-min (min (3 / 128) (((1 / 768 : ℝ) ^ 2 / (4 * A)) / 2))
        (3 / (256 * (8 + C_A))) * ((N : ℝ) * u ^ 2)) := by
  classical
  have : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
  rcases integrable_and_markov_exp_rpow (by linarith only [hβ]) (by linarith only [hA]) hlight with
    ⟨_, _, hmarkov⟩
  rcases sum_Ico_weights_le hβ M₁ with ⟨hw_sum, hr_sum⟩
  rcases grid_point_concentration hβ hA hlight hN hu0 hu1 hC_A huM hNu2 with ⟨ht₀_sum, hgrid_prob⟩
  let c₀ : ℝ := 1 / 768
  let κ : ℝ := c₀ ^ 2 / (4 * A)
  let c_lin : ℝ := 3 / (256 * (8 + C_A))
  let c₂ : ℝ := min (min (3 / 128) (κ / 2)) c_lin
  let r : ℤ → ℝ := fun m ↦ max (|(m : ℝ)| - 1) 0
  let w : ℤ → ℝ := fun m ↦ Real.exp (-(1 / 4 : ℝ) * r m ^ β)
  let Jm : ℤ → Set ℝ := fun m ↦ Set.Ioc (m : ℝ) (m + 1)
  let p : ℤ → ℝ := fun m ↦ μ.real (Jm m)
  let Grid : Finset ℤ := Finset.Ico (-(M₁ : ℤ)) (M₁ : ℤ)
  let t₀ : ℤ → ℝ := fun m ↦ max (c₀ * w m * u) (u / (32 * ((M₁ : ℝ) + 1)))
  let P_N := Measure.pi fun _ : Fin N ↦ μ
  have hp_le : ∀ m : ℤ, p m ≤ A * Real.exp (-r m ^ β) := fun m ↦ by
    refine hmarkov measurableSet_Ioc (le_max_right _ _) fun x hx ↦ ?_
    dsimp [r]
    rcases le_or_gt 0 m with hm0 | hm0
    · have hm_nn : (0 : ℝ) ≤ m := by exact_mod_cast hm0
      rw [abs_of_nonneg hm_nn, abs_of_pos (hm_nn.trans_lt hx.1)]
      exact max_le (by linarith only [hx.1]) (by linarith only [hm_nn, hx.1])
    · have hm1 : (m : ℝ) ≤ -1 := by exact_mod_cast (by omega : m ≤ -1)
      rw [abs_of_nonpos (by linarith only [hm1]), abs_of_nonpos (by linarith only [hx.2, hm1])]
      exact max_le (by linarith only [hx.2]) (by linarith only [hx.2, hm1])
  have hJm_disj : ∀ (S : Finset ℤ), (S : Set ℤ).PairwiseDisjoint Jm := by
    intro S m₁ _ m₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro x hx1 hx2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle : (m₁ : ℝ) + 1 ≤ m₂ := by exact_mod_cast Int.add_one_le_iff.2 hlt
      linarith only [hx1.2, hx2.1, hle]
    · have hle : (m₂ : ℝ) + 1 ≤ m₁ := by exact_mod_cast Int.add_one_le_iff.2 hgt
      linarith only [hx2.2, hx1.1, hle]
  let Tiny : Finset ℤ := Grid.filter fun m ↦ p m < 2 * c₀ * w m * u
  let Act : Finset ℤ := Grid.filter fun m ↦ ¬p m < 2 * c₀ * w m * u
  let Tset : Set ℝ := ⋃ m ∈ Tiny, Jm m
  have hT_meas : MeasurableSet Tset := Finset.measurableSet_biUnion _ fun _ _ ↦ measurableSet_Ioc
  have hT_sum : ∀ (η : Measure ℝ) [IsFiniteMeasure η],
      η.real Tset = ∑ m ∈ Tiny, η.real (Jm m) := fun η _ ↦
    MeasureTheory.measureReal_biUnion_finset (hJm_disj Tiny) (fun _ _ ↦ measurableSet_Ioc)
  have hμT_le : μ.real Tset ≤ u / 32 := by
    rw [hT_sum μ]
    calc ∑ m ∈ Tiny, p m ≤ ∑ m ∈ Tiny, 2 * c₀ * u * w m := Finset.sum_le_sum fun m hm ↦ by
          linarith only [(Finset.mem_filter.1 hm).2,
            show 2 * c₀ * w m * u = 2 * c₀ * u * w m by ring]
      _ ≤ 2 * c₀ * u * ∑ m ∈ Grid, w m := by
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              fun _ _ _ ↦ (Real.exp_pos _).le) (by dsimp [c₀]; positivity)
      _ ≤ u / 32 := by
          dsimp [c₀, Grid, w, r]
          linarith only [mul_le_mul_of_nonneg_left hw_sum
            (by positivity : (0 : ℝ) ≤ 2 * (1 / 768) * u)]
  let Bad_tiny : Set (Fin N → ℝ) := {z | u / 32 ≤ |(uniformProbMeasure z).real Tset - μ.real Tset|}
  have htiny_prob : P_N.real Bad_tiny ≤ 2 * Real.exp (-(3 / 128 : ℝ) * ((N : ℝ) * u ^ 2)) := by
    refine (empirical_bernstein_indicator_le μ hN hT_meas hμT_le (by positivity)).trans ?_
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) zero_le_two
    have hu2 : 2 * u ^ 2 ≤ u := by nlinarith only [hu0, hu1]
    have hNu : 2 * ((N : ℝ) * u ^ 2) ≤ (N : ℝ) * u := by
      linarith only [mul_le_mul_of_nonneg_left hu2 hN_pos.le,
        show (N : ℝ) * (2 * u ^ 2) = 2 * ((N : ℝ) * u ^ 2) by ring]
    have hsimp : -(N : ℝ) * (u / 32) ^ 2 / (2 * (u / 32 + u / 32 / 3)) =
        -(3 / 256 : ℝ) * ((N : ℝ) * u) := by field_simp; ring
    rw [hsimp]; linarith only [hNu]
  let Km : ℤ → ℕ := fun m ↦ Nat.log 2 ⌊p m / (c₀ * w m * u)⌋₊
  let t_act : ℤ → ℕ → ℝ := fun m k ↦ c₀ * w m * Real.sqrt 2 ^ k * u
  let Δ : (Fin N → ℝ) → ℤ → ℕ → ℝ := fun z m k ↦
    ∑ j ∈ Finset.range (2 ^ k),
      |μ.real (dyadicCell m k j) - (uniformProbMeasure z).real (dyadicCell m k j)|
  let Bad_act : Set (Fin N → ℝ) :=
    ⋃ m ∈ Act, ⋃ k ∈ Finset.Icc 1 (Km m), {z | t_act m k ≤ Δ z m k}
  have hAct_props : ∀ m ∈ Act, 1 ≤ Km m ∧
      (2 : ℝ) ^ Km m ≤ p m / (c₀ * w m * u) ∧ p m / (c₀ * w m * u) < 2 * (2 : ℝ) ^ Km m := by
    intro m hm
    have hge : 2 * c₀ * w m * u ≤ p m := not_lt.1 (Finset.mem_filter.1 hm).2
    have hden_pos : 0 < c₀ * w m * u := by dsimp [c₀, w]; positivity
    have hdiv2 : 2 ≤ p m / (c₀ * w m * u) := (le_div_iff₀ hden_pos).2 (by linarith only [hge])
    set Q := ⌊p m / (c₀ * w m * u)⌋₊
    have hQ2 : 2 ≤ Q := Nat.le_floor hdiv2
    have hK1 : 1 ≤ Km m := Nat.le_log_of_pow_le (by norm_num) (by simpa using hQ2)
    have hpow_le : (2 : ℝ) ^ Km m ≤ p m / (c₀ * w m * u) := by
      have h1 : (2 ^ Km m : ℕ) ≤ Q := Nat.pow_log_le_self 2 (by omega)
      exact (show (2 : ℝ) ^ Km m ≤ (Q : ℝ) by exact_mod_cast h1).trans
        (Nat.floor_le (by positivity))
    have hpow_gt : p m / (c₀ * w m * u) < 2 * (2 : ℝ) ^ Km m := by
      have h1 : Q + 1 ≤ 2 ^ (Km m + 1) :=
        Nat.succ_le_of_lt (Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) Q)
      exact (Nat.lt_floor_add_one _).trans_le
        ((show (Q : ℝ) + 1 ≤ (2 : ℝ) ^ (Km m + 1) by exact_mod_cast h1).trans_eq
          (by rw [pow_succ']))
    exact ⟨hK1, hpow_le, hpow_gt⟩
  have hκ_pos : 0 < κ := by dsimp [κ, c₀]; positivity
  have hX_ge : 8 ≤ κ * ((N : ℝ) * u ^ 2) :=
    (div_le_iff₀' hκ_pos).1 ((le_max_left _ _).trans hNu2)
  have hact_prob : P_N.real Bad_act ≤ 10 * Real.exp (-(κ / 2) * ((N : ℝ) * u ^ 2)) := by
    have hmk_le : ∀ m ∈ Act, ∀ k ∈ Finset.Icc 1 (Km m),
        P_N.real {z | t_act m k ≤ Δ z m k} ≤
          2 * Real.exp (-(κ / 2) * ((N : ℝ) * u ^ 2)) * Real.exp (-r m ^ β) *
            Real.exp (-(1 : ℝ)) ^ k := by
      intro m hm k hk
      rcases hAct_props m hm with ⟨_, hpow_le, _⟩
      rcases Finset.mem_Icc.1 hk with ⟨hk1, hkK⟩
      have ht_pos : 0 < t_act m k := by dsimp [t_act, c₀, w]; positivity
      have hsqrt_le : Real.sqrt 2 ^ k ≤ (2 : ℝ) ^ Km m :=
        (pow_le_pow_left₀ (Real.sqrt_nonneg 2)
          (by rw [← Real.sqrt_sq zero_le_two]; exact Real.sqrt_le_sqrt (by norm_num)) k).trans
          (pow_le_pow_right₀ one_le_two hkK)
      have ht_le_p : t_act m k ≤ p m := by
        have hden_pos : 0 < c₀ * w m * u := by dsimp [c₀, w]; positivity
        have h1 := (le_div_iff₀ hden_pos).1 (hsqrt_le.trans hpow_le)
        dsimp [t_act]; linarith only [h1, show Real.sqrt 2 ^ k * (c₀ * w m * u) =
          c₀ * w m * Real.sqrt 2 ^ k * u by ring]
      have hp_pos : 0 < p m := ht_pos.trans_le ht_le_p
      have hbern := empirical_bernstein_dyadic_l1_le μ hN m k ht_pos
      have h2pow : (2 : ℝ) ^ (2 ^ k) ≤ Real.exp ((2 : ℝ) ^ k) := by
        calc (2 : ℝ) ^ (2 ^ k) ≤ Real.exp 1 ^ (2 ^ k) :=
              pow_le_pow_left₀ zero_le_two (by linarith only [Real.add_one_le_exp (1 : ℝ)]) _
          _ = Real.exp ((2 : ℝ) ^ k) := by rw [← Real.exp_natCast_mul]; simp
      have ht_sq : (t_act m k) ^ 2 =
          c₀ ^ 2 * Real.exp (-(1 / 2 : ℝ) * r m ^ β) * (2 : ℝ) ^ k * u ^ 2 := by
        dsimp [t_act, w]
        have hs2 : (Real.sqrt 2 ^ k) ^ 2 = (2 : ℝ) ^ k := by
          rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt zero_le_two]
        rw [mul_pow, mul_pow, mul_pow, hs2, ← Real.exp_natCast_mul]; ring_nf
      have hden_le : 2 * (p m + 2 * t_act m k / 3) ≤ 4 * A * Real.exp (-r m ^ β) := by
        linarith only [ht_le_p, hp_le m, hp_pos]
      have hrat : Real.exp (r m ^ β / 2) * (2 : ℝ) ^ k * (κ * ((N : ℝ) * u ^ 2)) ≤
          (N : ℝ) * (t_act m k) ^ 2 / (2 * (p m + 2 * t_act m k / 3)) := by
        rw [le_div_iff₀ (by positivity)]
        calc Real.exp (r m ^ β / 2) * (2 : ℝ) ^ k * (κ * ((N : ℝ) * u ^ 2)) *
              (2 * (p m + 2 * t_act m k / 3))
            ≤ Real.exp (r m ^ β / 2) * (2 : ℝ) ^ k * (κ * ((N : ℝ) * u ^ 2)) *
                (4 * A * Real.exp (-r m ^ β)) :=
              mul_le_mul_of_nonneg_left hden_le (by positivity)
          _ = (N : ℝ) * (t_act m k) ^ 2 := by
              rw [ht_sq]; dsimp [κ]
              have hexp_eq : Real.exp (r m ^ β / 2) * Real.exp (-r m ^ β) =
                  Real.exp (-(1 / 2 : ℝ) * r m ^ β) := by rw [← Real.exp_add]; ring_nf
              calc Real.exp (r m ^ β / 2) * (2 : ℝ) ^ k *
                    (c₀ ^ 2 / (4 * A) * ((N : ℝ) * u ^ 2)) * (4 * A * Real.exp (-r m ^ β))
                  = (N : ℝ) * (c₀ ^ 2 * (Real.exp (r m ^ β / 2) * Real.exp (-r m ^ β)) *
                      (2 : ℝ) ^ k * u ^ 2) * ((4 * A) / (4 * A)) := by ring
                _ = _ := by rw [hexp_eq, div_self (by positivity), mul_one]
      have hk_le_2k' : (k : ℝ) ≤ (2 : ℝ) ^ k := by exact_mod_cast Nat.lt_two_pow_self.le
      set E := Real.exp (r m ^ β / 2)
      set X := κ * ((N : ℝ) * u ^ 2)
      set P2 := (2 : ℝ) ^ k
      set R := r m ^ β
      have hrm_nn : 0 ≤ R := Real.rpow_nonneg (le_max_right _ _) β
      have hE1 : 1 + R / 2 ≤ E := by linarith only [Real.add_one_le_exp (R / 2)]
      have h2k_ge2 : (2 : ℝ) ≤ P2 := by simpa [P2] using pow_le_pow_right₀ one_le_two hk1
      have hk_le_2k : (k : ℝ) ≤ P2 := hk_le_2k'
      have hexp_dom : X / 2 + R + (P2 + (k : ℝ)) ≤ E * P2 * X := by
        set PX := P2 * X
        have hPX : 16 ≤ PX := by dsimp [PX]; nlinarith only [hX_ge, h2k_ge2]
        have hlin : X / 2 + (P2 + (k : ℝ)) ≤ PX := by
          dsimp [PX]; nlinarith only [hX_ge, h2k_ge2, hk_le_2k]
        have hquad : R ≤ (R / 2) * PX := by nlinarith only [hrm_nn, hPX]
        have h1 : X / 2 + R + (P2 + (k : ℝ)) ≤ (1 + R / 2) * PX := by
          linarith only [hlin, hquad, show PX + (R / 2) * PX = (1 + R / 2) * PX by ring]
        have h2 : (1 + R / 2) * PX ≤ E * PX :=
          mul_le_mul_of_nonneg_right hE1 (by linarith only [hPX])
        linarith only [h1, h2, show E * PX = E * P2 * X by dsimp [PX]; ring]
      refine hbern.trans ?_
      calc 2 * (2 : ℝ) ^ (2 ^ k) *
              Real.exp (-(N : ℝ) * (t_act m k) ^ 2 / (2 * (p m + 2 * t_act m k / 3)))
          ≤ 2 * Real.exp P2 * Real.exp (-(E * P2 * X)) := by
            refine mul_le_mul (mul_le_mul_of_nonneg_left h2pow zero_le_two)
              (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (by positivity)
            linarith only [hrat,
              show -(N : ℝ) * (t_act m k) ^ 2 / (2 * (p m + 2 * t_act m k / 3)) =
                -((N : ℝ) * (t_act m k) ^ 2 / (2 * (p m + 2 * t_act m k / 3))) by ring]
        _ ≤ 2 * Real.exp (-(κ / 2) * ((N : ℝ) * u ^ 2)) * Real.exp (-R) *
              Real.exp (-(1 : ℝ)) ^ k := by
            rw [← Real.exp_natCast_mul, mul_assoc (2 : ℝ), ← Real.exp_add,
              show 2 * Real.exp (-(κ / 2) * ((N : ℝ) * u ^ 2)) * Real.exp (-R) *
                  Real.exp ((k : ℝ) * -(1 : ℝ)) =
                2 * Real.exp (-(κ / 2) * ((N : ℝ) * u ^ 2) + -R + (k : ℝ) * -(1 : ℝ)) by
                rw [Real.exp_add, Real.exp_add]; ring]
            refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) zero_le_two
            linarith only [hexp_dom,
              show -(κ / 2) * ((N : ℝ) * u ^ 2) = -(X / 2) by dsimp [X]; ring,
              show (k : ℝ) * -(1 : ℝ) = -(k : ℝ) by ring,
              show -(E * (P2 * X)) = -(E * P2 * X) by ring]
    have hgeom_e1 : ∀ K, ∑ k ∈ Finset.Icc 1 K, Real.exp (-(1 : ℝ)) ^ k ≤ 1 := fun K ↦ by
      refine (sum_geom_Icc_le (Real.exp_pos _).le (Real.exp_lt_one_iff.2 (by norm_num)) K).trans ?_
      have hp : Real.exp (-(1 : ℝ)) * Real.exp 1 = 1 := by rw [← Real.exp_add]; norm_num
      have he1 : Real.exp (-(1 : ℝ)) ≤ 1 / 2 := by
        nlinarith only [Real.exp_pos (-(1 : ℝ)), Real.add_one_le_exp (1 : ℝ), hp]
      exact (div_le_iff₀ (by linarith only [he1])).2 (by linarith only [he1])
    calc P_N.real Bad_act
        ≤ ∑ m ∈ Act, P_N.real (⋃ k ∈ Finset.Icc 1 (Km m), {z | t_act m k ≤ Δ z m k}) :=
          MeasureTheory.measureReal_biUnion_finset_le _ _
      _ ≤ ∑ m ∈ Act, ∑ k ∈ Finset.Icc 1 (Km m), P_N.real {z | t_act m k ≤ Δ z m k} :=
          Finset.sum_le_sum fun m _ ↦ MeasureTheory.measureReal_biUnion_finset_le _ _
      _ ≤ ∑ m ∈ Act, 2 * Real.exp (-(κ / 2) * ((N : ℝ) * u ^ 2)) * Real.exp (-r m ^ β) := by
          refine Finset.sum_le_sum fun m hm ↦ ?_
          calc ∑ k ∈ Finset.Icc 1 (Km m), P_N.real {z | t_act m k ≤ Δ z m k}
              ≤ ∑ k ∈ Finset.Icc 1 (Km m),
                  (2 * Real.exp (-(κ / 2) * ((N : ℝ) * u ^ 2)) * Real.exp (-r m ^ β)) *
                    Real.exp (-(1 : ℝ)) ^ k :=
                Finset.sum_le_sum fun k hk ↦ hmk_le m hm k hk
            _ ≤ 2 * Real.exp (-(κ / 2) * ((N : ℝ) * u ^ 2)) * Real.exp (-r m ^ β) * 1 := by
                rw [← Finset.mul_sum]
                exact mul_le_mul_of_nonneg_left (hgeom_e1 (Km m)) (by positivity)
            _ = _ := mul_one _
      _ ≤ 2 * Real.exp (-(κ / 2) * ((N : ℝ) * u ^ 2)) * ∑ m ∈ Grid, Real.exp (-r m ^ β) := by
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              fun _ _ _ ↦ (Real.exp_pos _).le) (by positivity)
      _ ≤ 10 * Real.exp (-(κ / 2) * ((N : ℝ) * u ^ 2)) := by
          have hr' : ∑ m ∈ Grid, Real.exp (-r m ^ β) ≤ 5 := hr_sum
          linarith only [mul_le_mul_of_nonneg_left hr'
            (by positivity : 0 ≤ 2 * Real.exp (-(κ / 2) * ((N : ℝ) * u ^ 2)))]
  let Bad_grid : Set (Fin N → ℝ) :=
    ⋃ m ∈ Grid, {z | t₀ m ≤ |cdf μ m - cdf (uniformProbMeasure z) m|}
  have hev_sub : {z : Fin N → ℝ | ENNReal.ofReal (u / 2) <
      ∫⁻ s in Set.Ioc (-(M₁ : ℝ)) (M₁ : ℝ),
        ‖cdf μ s - cdf (uniformProbMeasure z) s‖ₑ ∂volume} ⊆
      (Bad_grid ∪ Bad_tiny) ∪ Bad_act := by
    intro z hz
    by_contra hgood
    simp only [Set.mem_union, not_or] at hgood
    rcases hgood with ⟨⟨hng, hnt⟩, hna⟩
    let ν := uniformProbMeasure z
    have : IsProbabilityMeasure ν := isProbabilityMeasure_uniformProbMeasure z
    have hng' : ∀ m ∈ Grid, |cdf μ m - cdf ν m| < t₀ m := fun m hm ↦
      lt_of_not_ge fun hge ↦ hng (Set.mem_biUnion hm hge)
    have hnt' : |ν.real Tset - μ.real Tset| < u / 32 := lt_of_not_ge hnt
    have hna' : ∀ m ∈ Act, ∀ k ∈ Finset.Icc 1 (Km m), Δ z m k < t_act m k := fun m hm k hk ↦
      lt_of_not_ge fun hge ↦ hna (Set.mem_biUnion hm (Set.mem_biUnion hk hge))
    have hIoc_sub : Set.Ioc (-(M₁ : ℝ)) (M₁ : ℝ) ⊆ ⋃ m ∈ Grid, Jm m := by
      intro s hs
      let m : ℤ := ⌈s⌉ - 1
      have hm_mem : m ∈ Grid := by
        rw [Finset.mem_Ico]
        have h1 : -(M₁ : ℤ) < ⌈s⌉ := Int.lt_ceil.2 (by simpa using hs.1)
        have h2 : ⌈s⌉ ≤ (M₁ : ℤ) := Int.ceil_le.2 hs.2
        omega
      refine Set.mem_biUnion hm_mem ⟨?_, ?_⟩
      · dsimp [m]; push_cast; linarith only [Int.ceil_lt_add_one s]
      · dsimp [m]; push_cast; linarith only [Int.le_ceil s]
    have hlint_mid : ∫⁻ s in Set.Ioc (-(M₁ : ℝ)) (M₁ : ℝ), ‖cdf μ s - cdf ν s‖ₑ ∂volume ≤
        ENNReal.ofReal (∑ m ∈ Grid, ∫ s in Jm m, |cdf μ s - cdf ν s|) := by
      calc ∫⁻ s in Set.Ioc (-(M₁ : ℝ)) (M₁ : ℝ), ‖cdf μ s - cdf ν s‖ₑ ∂volume
          ≤ ∫⁻ s in ⋃ m ∈ Grid, Jm m, ‖cdf μ s - cdf ν s‖ₑ ∂volume := lintegral_mono_set hIoc_sub
        _ = ∑ m ∈ Grid, ∫⁻ s in Jm m, ‖cdf μ s - cdf ν s‖ₑ ∂volume :=
            lintegral_biUnion_finset (hJm_disj Grid) (fun _ _ ↦ measurableSet_Ioc) _
        _ = ∑ m ∈ Grid, ENNReal.ofReal (∫ s in Jm m, |cdf μ s - cdf ν s|) := by
            refine Finset.sum_congr rfl fun m _ ↦ ?_
            dsimp [Jm]
            rw [lintegral_congr fun s ↦ Real.eNorm_eq_ofReal_abs _,
              ← ofReal_integral_eq_lintegral_ofReal (integrableOn_abs_cdf_sub_Ioc μ ν _ _)
                (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)]
        _ = ENNReal.ofReal (∑ m ∈ Grid, ∫ s in Jm m, |cdf μ s - cdf ν s|) :=
            (ENNReal.ofReal_sum_of_nonneg fun _ _ ↦
              integral_nonneg fun _ ↦ abs_nonneg _).symm
    have htiny_int : ∑ m ∈ Tiny, ∫ s in Jm m, |cdf μ s - cdf ν s| ≤
        (∑ m ∈ Tiny, |cdf μ m - cdf ν m|) + 3 * u / 32 := by
      calc ∑ m ∈ Tiny, ∫ s in Jm m, |cdf μ s - cdf ν s|
          ≤ ∑ m ∈ Tiny, (|cdf μ m - cdf ν m| + (μ.real (Jm m) + ν.real (Jm m))) :=
            Finset.sum_le_sum fun m _ ↦ by
              simpa using setIntegral_abs_cdf_sub_Ioc_le_dyadic μ ν m 0
        _ = (∑ m ∈ Tiny, |cdf μ m - cdf ν m|) + (μ.real Tset + ν.real Tset) := by
            rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hT_sum μ, hT_sum ν]
        _ ≤ (∑ m ∈ Tiny, |cdf μ m - cdf ν m|) + 3 * u / 32 := by
            linarith only [(abs_lt.1 hnt').2, hμT_le]
    have hact_int : ∑ m ∈ Act, ∫ s in Jm m, |cdf μ s - cdf ν s| ≤
        (∑ m ∈ Act, |cdf μ m - cdf ν m|) + 10 * u / 64 := by
      have hm_act : ∀ m ∈ Act, ∫ s in Jm m, |cdf μ s - cdf ν s| ≤
          |cdf μ m - cdf ν m| + 10 * (c₀ * w m * u) := by
        intro m hm
        rcases hAct_props m hm with ⟨hK1, _, hpow_gt⟩
        have hdy := setIntegral_abs_cdf_sub_Ioc_le_dyadic μ ν m (Km m)
        have hfold_J : |ν.real (Jm m) - μ.real (Jm m)| ≤ Δ z m 1 := by
          have hJ_eq : Jm m = dyadicCell m 1 0 ∪ dyadicCell m 1 1 := by
            ext x; simp only [Jm, dyadicCell, pow_one, Nat.cast_zero, zero_mul, add_zero,
              Nat.cast_one, Set.mem_Ioc, Set.mem_union]
            constructor
            · intro ⟨h1, h2⟩
              rcases le_or_gt x ((m : ℝ) + 2⁻¹) with hle | hgt
              · exact Or.inl ⟨h1, by linarith only [hle]⟩
              · exact Or.inr ⟨by linarith only [hgt], by linarith only [h2]⟩
            · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> refine ⟨by linarith only [h1], by linarith only [h2]⟩
          have hdisj01 : Disjoint (dyadicCell m 1 0) (dyadicCell m 1 1) := by
            rw [Set.disjoint_left]; intro x hx0 hx1
            simp only [dyadicCell, Set.mem_Ioc] at hx0 hx1; norm_num at hx0 hx1
            linarith only [hx0.2, hx1.1]
          have hadd : ∀ (η : Measure ℝ) [IsFiniteMeasure η],
              η.real (Jm m) = η.real (dyadicCell m 1 0) + η.real (dyadicCell m 1 1) := fun η _ ↦ by
            rw [hJ_eq, measureReal_union hdisj01 measurableSet_Ioc]
          have hΔ1 : Δ z m 1 = |μ.real (dyadicCell m 1 0) - ν.real (dyadicCell m 1 0)| +
              |μ.real (dyadicCell m 1 1) - ν.real (dyadicCell m 1 1)| := by
            dsimp [Δ]; rw [Finset.sum_range_succ, Finset.sum_range_one]
          rw [hadd ν, hadd μ, hΔ1]
          have hsplit : (ν.real (dyadicCell m 1 0) + ν.real (dyadicCell m 1 1)) -
              (μ.real (dyadicCell m 1 0) + μ.real (dyadicCell m 1 1)) =
              (ν.real (dyadicCell m 1 0) - μ.real (dyadicCell m 1 0)) +
                (ν.real (dyadicCell m 1 1) - μ.real (dyadicCell m 1 1)) := by ring
          rw [hsplit]
          exact (abs_add_le _ _).trans_eq (by rw [abs_sub_comm, abs_sub_comm (ν.real _)])
        have h2K_p : 2 * (2 : ℝ)⁻¹ ^ Km m * p m ≤ 4 * (c₀ * w m * u) := by
          have hden_pos : 0 < c₀ * w m * u := by dsimp [c₀, w]; positivity
          have hp_lt := (div_lt_iff₀ hden_pos).1 hpow_gt
          have hinv : (2 : ℝ)⁻¹ ^ Km m * (2 : ℝ) ^ Km m = 1 := by
            rw [← mul_pow, inv_mul_cancel₀ two_ne_zero, one_pow]
          have hm1 := mul_le_mul_of_nonneg_left hp_lt.le
            (by positivity : 0 ≤ 2 * (2 : ℝ)⁻¹ ^ Km m)
          linarith only [hm1, show 2 * (2 : ℝ)⁻¹ ^ Km m * (2 * (2 : ℝ) ^ Km m * (c₀ * w m * u)) =
            4 * ((2 : ℝ)⁻¹ ^ Km m * (2 : ℝ) ^ Km m) * (c₀ * w m * u) by ring,
            show 4 * (1 : ℝ) * (c₀ * w m * u) = 4 * (c₀ * w m * u) by ring,
            congrArg (fun t ↦ 4 * t * (c₀ * w m * u)) hinv]
        have hrem_le : (2 : ℝ)⁻¹ ^ Km m * (p m + ν.real (Jm m)) ≤
            4 * (c₀ * w m * u) + ∑ k ∈ Finset.Icc 1 (Km m), (2 : ℝ)⁻¹ ^ k * Δ z m k := by
          have hpow_le1 : (2 : ℝ)⁻¹ ^ Km m ≤ (2 : ℝ)⁻¹ ^ 1 :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) hK1
          have h1_mem : 1 ∈ Finset.Icc 1 (Km m) := Finset.mem_Icc.2 ⟨le_rfl, hK1⟩
          have h1_le_sum : (2 : ℝ)⁻¹ ^ 1 * Δ z m 1 ≤
              ∑ k ∈ Finset.Icc 1 (Km m), (2 : ℝ)⁻¹ ^ k * Δ z m k :=
            Finset.single_le_sum (f := fun k ↦ (2 : ℝ)⁻¹ ^ k * Δ z m k)
              (fun k _ ↦ mul_nonneg (by positivity)
                (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)) h1_mem
          have hdiff : ν.real (Jm m) - p m ≤ |ν.real (Jm m) - p m| := le_abs_self _
          have hprod : (2 : ℝ)⁻¹ ^ Km m * (ν.real (Jm m) - p m) ≤ (2 : ℝ)⁻¹ ^ 1 * Δ z m 1 := by
            calc (2 : ℝ)⁻¹ ^ Km m * (ν.real (Jm m) - p m)
                ≤ (2 : ℝ)⁻¹ ^ Km m * |ν.real (Jm m) - p m| :=
                  mul_le_mul_of_nonneg_left hdiff (by positivity)
              _ ≤ (2 : ℝ)⁻¹ ^ 1 * Δ z m 1 :=
                  mul_le_mul hpow_le1 hfold_J (abs_nonneg _) (by positivity)
          linarith only [h2K_p, hprod, h1_le_sum,
            show (2 : ℝ)⁻¹ ^ Km m * (p m + ν.real (Jm m)) =
              2 * (2 : ℝ)⁻¹ ^ Km m * p m + (2 : ℝ)⁻¹ ^ Km m * (ν.real (Jm m) - p m) by ring]
        have hsum_dy : 2 * ∑ k ∈ Finset.Icc 1 (Km m), (2 : ℝ)⁻¹ ^ k * Δ z m k ≤
            6 * (c₀ * w m * u) := by
          let q : ℝ := (2 : ℝ)⁻¹ * Real.sqrt 2
          have hq0 : 0 ≤ q := by positivity
          have hq_le : 4 * q ≤ 3 := by
            dsimp [q]
            have hsq : (2 * Real.sqrt 2) ^ 2 ≤ 3 ^ 2 := by
              rw [mul_pow, Real.sq_sqrt zero_le_two]; norm_num
            have hlt := le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) (by norm_num) hsq
            linarith only [hlt]
          have hq_geom : ∑ k ∈ Finset.Icc 1 (Km m), q ^ k ≤ 3 :=
            (sum_geom_Icc_le hq0 (by linarith only [hq_le]) (Km m)).trans
              ((div_le_iff₀ (by linarith only [hq_le])).2 (by linarith only [hq_le]))
          calc 2 * ∑ k ∈ Finset.Icc 1 (Km m), (2 : ℝ)⁻¹ ^ k * Δ z m k
              ≤ 2 * ∑ k ∈ Finset.Icc 1 (Km m), (2 : ℝ)⁻¹ ^ k * t_act m k :=
                mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k hk ↦
                  mul_le_mul_of_nonneg_left (hna' m hm k hk).le (by positivity)) zero_le_two
            _ = 2 * (c₀ * w m * u) * ∑ k ∈ Finset.Icc 1 (Km m), q ^ k := by
                have hterm : ∀ k, (2 : ℝ)⁻¹ ^ k * t_act m k = c₀ * w m * u * q ^ k := fun k ↦ by
                  dsimp [t_act, q]; rw [mul_pow]; ring
                simp only [hterm, ← Finset.mul_sum]; ring
            _ ≤ 6 * (c₀ * w m * u) := by
                linarith only [mul_le_mul_of_nonneg_left hq_geom
                  (by dsimp [c₀, w]; positivity : 0 ≤ 2 * (c₀ * w m * u))]
        calc ∫ s in Jm m, |cdf μ s - cdf ν s|
            ≤ |cdf μ m - cdf ν m| + (∑ k ∈ Finset.Icc 1 (Km m), (2 : ℝ)⁻¹ ^ k * Δ z m k) +
                (4 * (c₀ * w m * u) + ∑ k ∈ Finset.Icc 1 (Km m), (2 : ℝ)⁻¹ ^ k * Δ z m k) :=
              hdy.trans (add_le_add le_rfl hrem_le)
          _ = |cdf μ m - cdf ν m| + 4 * (c₀ * w m * u) +
                2 * ∑ k ∈ Finset.Icc 1 (Km m), (2 : ℝ)⁻¹ ^ k * Δ z m k := by ring
          _ ≤ |cdf μ m - cdf ν m| + 4 * (c₀ * w m * u) + 6 * (c₀ * w m * u) :=
              add_le_add le_rfl hsum_dy
          _ = |cdf μ m - cdf ν m| + 10 * (c₀ * w m * u) := by ring
      calc ∑ m ∈ Act, ∫ s in Jm m, |cdf μ s - cdf ν s|
          ≤ ∑ m ∈ Act, (|cdf μ m - cdf ν m| + 10 * (c₀ * w m * u)) := Finset.sum_le_sum hm_act
        _ ≤ (∑ m ∈ Act, |cdf μ m - cdf ν m|) + 10 * c₀ * u * ∑ m ∈ Grid, w m := by
            rw [Finset.sum_add_distrib]
            have hrew : (∑ m ∈ Act, 10 * (c₀ * w m * u)) = 10 * c₀ * u * ∑ m ∈ Act, w m := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ ↦ by ring
            rw [hrew]
            exact add_le_add_right (mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                fun _ _ _ ↦ (Real.exp_pos _).le) (by dsimp [c₀]; positivity)) _
        _ ≤ (∑ m ∈ Act, |cdf μ m - cdf ν m|) + 10 * u / 64 := by
            have hw' : 10 * c₀ * u * ∑ m ∈ Grid, w m ≤ 10 * u / 64 := by
              dsimp [c₀, Grid, w, r]
              linarith only [mul_le_mul_of_nonneg_left hw_sum
                (by positivity : (0 : ℝ) ≤ 10 * (1 / 768) * u)]
            linarith only [hw']
    have hsplit_int := (Finset.sum_filter_add_sum_filter_not Grid
      (fun m ↦ p m < 2 * c₀ * w m * u) (fun m ↦ ∫ s in Jm m, |cdf μ s - cdf ν s|)).symm
    have hsplit_cdf := Finset.sum_filter_add_sum_filter_not Grid
      (fun m ↦ p m < 2 * c₀ * w m * u) (fun m ↦ |cdf μ m - cdf ν m|)
    have hcdf_sum : ∑ m ∈ Grid, |cdf μ m - cdf ν m| ≤ 5 * u / 64 :=
      (Finset.sum_le_sum fun m hm ↦ (hng' m hm).le).trans ht₀_sum
    have htot : ∑ m ∈ Grid, ∫ s in Jm m, |cdf μ s - cdf ν s| ≤ u / 2 := by
      calc ∑ m ∈ Grid, ∫ s in Jm m, |cdf μ s - cdf ν s|
          = (∑ m ∈ Tiny, ∫ s in Jm m, |cdf μ s - cdf ν s|) +
              ∑ m ∈ Act, ∫ s in Jm m, |cdf μ s - cdf ν s| := by
            convert hsplit_int using 2
        _ ≤ ((∑ m ∈ Tiny, |cdf μ m - cdf ν m|) + 3 * u / 32) +
              ((∑ m ∈ Act, |cdf μ m - cdf ν m|) + 10 * u / 64) :=
            add_le_add htiny_int hact_int
        _ = ((∑ m ∈ Tiny, |cdf μ m - cdf ν m|) + ∑ m ∈ Act, |cdf μ m - cdf ν m|) +
              16 * u / 64 := by ring
        _ = (∑ m ∈ Grid, |cdf μ m - cdf ν m|) + 16 * u / 64 :=
            congrArg (· + 16 * u / 64) hsplit_cdf
        _ ≤ 5 * u / 64 + 16 * u / 64 := add_le_add hcdf_sum le_rfl
        _ ≤ u / 2 := by
            linarith only [hu0, show 5 * u / 64 + 16 * u / 64 = (21 / 64 : ℝ) * u by ring,
              show u / 2 = (32 / 64 : ℝ) * u by ring]
    exact not_le_of_gt hz (hlint_mid.trans (ENNReal.ofReal_le_ofReal htot))
  have hc₂_1 : c₂ ≤ 3 / 128 := (min_le_left _ _).trans (min_le_left _ _)
  have hc₂_2 : c₂ ≤ κ / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hc₂_3 : c₂ ≤ c_lin := min_le_right _ _
  have hNu2_nn : 0 ≤ (N : ℝ) * u ^ 2 := by positivity
  have hexp1 : Real.exp (-(3 / 128 : ℝ) * ((N : ℝ) * u ^ 2)) ≤
      Real.exp (-c₂ * ((N : ℝ) * u ^ 2)) := Real.exp_le_exp.2 (by nlinarith only [hc₂_1, hNu2_nn])
  have hexp2 : Real.exp (-(κ / 2) * ((N : ℝ) * u ^ 2)) ≤
      Real.exp (-c₂ * ((N : ℝ) * u ^ 2)) := Real.exp_le_exp.2 (by nlinarith only [hc₂_2, hNu2_nn])
  have hexp3 : Real.exp (-c_lin * ((N : ℝ) * u ^ 2)) ≤
      Real.exp (-c₂ * ((N : ℝ) * u ^ 2)) := Real.exp_le_exp.2 (by nlinarith only [hc₂_3, hNu2_nn])
  have hunion := (MeasureTheory.measureReal_mono (μ := P_N) hev_sub (measure_ne_top P_N _)).trans
    ((MeasureTheory.measureReal_union_le _ _).trans
      (add_le_add (MeasureTheory.measureReal_union_le _ _) le_rfl))
  have hgp : P_N.real Bad_grid ≤
      10 * Real.exp (-(κ / 2) * ((N : ℝ) * u ^ 2)) +
        2 * Real.exp (-c_lin * ((N : ℝ) * u ^ 2)) := hgrid_prob
  dsimp [P_N, c₂, κ, c₀, c_lin] at hunion hgp htiny_prob hact_prob hexp1 hexp2 hexp3 ⊢
  linarith only [hunion, hgp, htiny_prob, hact_prob, hexp1, hexp2, hexp3]

private lemma small_dev_w1_exp_rpow_tail {β A : ℝ} (hβ : 1 < β) (hA : 1 ≤ A) :
    ∃ c₁ > (0 : ℝ), ∃ c₂ > (0 : ℝ), ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ],
      ∫⁻ z, ENNReal.ofReal (Real.exp (|z| ^ β)) ∂μ ≤ ENNReal.ofReal A →
      ∀ N ≥ 1, ∀ {u : ℝ}, 0 < u → u ≤ 1 / 2 →
        (Measure.pi fun _ : Fin N ↦ μ).real
          {z : Fin N → ℝ | ENNReal.ofReal u <
            TauCeti.wassersteinEDist 1 μ (uniformProbMeasure z)} ≤
          c₁ * Real.exp (-c₂ * (N : ℝ) * u ^ 2) := by
  let c₀ : ℝ := 1 / 768
  let κ : ℝ := c₀ ^ 2 / (4 * A)
  let C_A : ℝ := 2 * Real.log (64 * A) + 3
  let c_lin : ℝ := 3 / (256 * (8 + C_A))
  let c₂ : ℝ := min (min (3 / 128) (κ / 2)) c_lin
  let R₁ : ℝ := max (8 / κ) (2048 * (8 + C_A) ^ 2)
  have hlogA_nn : 0 ≤ Real.log (64 * A) := Real.log_nonneg (by linarith)
  have hC_A : 0 < 8 + C_A := by dsimp [C_A]; linarith
  have hκ : 0 < κ := by dsimp [κ, c₀]; positivity
  have hc₂ : 0 < c₂ := lt_min (lt_min (by norm_num) (by positivity)) (by dsimp [c_lin]; positivity)
  refine ⟨max 25 (Real.exp (c₂ * R₁)), by positivity, c₂, hc₂,
    fun μ _ hlight N hN {u} hu0 hu1 ↦ ?_⟩
  let P_N := Measure.pi fun _ : Fin N ↦ μ
  rcases lt_or_ge ((N : ℝ) * u ^ 2) R₁ with hsmall | hlarge
  · calc P_N.real {z | ENNReal.ofReal u < TauCeti.wassersteinEDist 1 μ (uniformProbMeasure z)}
        ≤ 1 := measureReal_le_one
      _ = Real.exp (c₂ * R₁ - c₂ * R₁) := by rw [sub_self, Real.exp_zero]
      _ ≤ Real.exp (c₂ * R₁ - c₂ * (N : ℝ) * u ^ 2) := Real.exp_le_exp.2 (by nlinarith)
      _ = Real.exp (c₂ * R₁) * Real.exp (-c₂ * (N : ℝ) * u ^ 2) := by
          rw [← Real.exp_add]; congr 1; ring
      _ ≤ max 25 (Real.exp (c₂ * R₁)) * Real.exp (-c₂ * (N : ℝ) * u ^ 2) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le
  · let L_u : ℝ := 4 * Real.log (1 / u) + 2 * Real.log (64 * A) + 1
    have hlog_u_nn : 0 ≤ Real.log (1 / u) := Real.log_nonneg ((one_le_div hu0).2 (by linarith))
    have hLu_ge1 : 1 ≤ L_u := by dsimp [L_u]; linarith
    let M₁ : ℕ := max 2 ⌈L_u ^ (1 / β)⌉₊
    have hM₁_ge2 : 2 ≤ M₁ := le_max_left _ _
    have hM₁_rpow : L_u ≤ (M₁ : ℝ) ^ β := by
      have hceil : L_u ^ (1 / β) ≤ (M₁ : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 2 _)
      calc L_u = (L_u ^ (1 / β)) ^ β := by
            rw [← Real.rpow_mul (by linarith), one_div_mul_cancel (by linarith), Real.rpow_one]
        _ ≤ (M₁ : ℝ) ^ β := Real.rpow_le_rpow (by positivity) hceil (by linarith)
    have hsu_pos : 0 < Real.sqrt u := Real.sqrt_pos.2 hu0
    have hsu_le1 : Real.sqrt u ≤ 1 := Real.sqrt_le_one.2 (by linarith)
    have huM : (M₁ : ℝ) + 1 ≤ (8 + C_A) / Real.sqrt u := by
      rw [le_div_iff₀ hsu_pos]
      have hLu_pow : L_u ^ (1 / β) ≤ L_u := by
        simpa using Real.rpow_le_rpow_of_exponent_le hLu_ge1
          ((div_le_one (by linarith only [hβ])).2 hβ.le)
      have hceil_lt : (⌈L_u ^ (1 / β)⌉₊ : ℝ) ≤ L_u + 1 := by
        linarith only [Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ L_u ^ (1 / β)), hLu_pow]
      have hM_le : (M₁ : ℝ) ≤ L_u + 1 := by
        rw [show (M₁ : ℝ) = max (2 : ℝ) (⌈L_u ^ (1 / β)⌉₊ : ℝ) by dsimp [M₁]; push_cast; rfl]
        exact max_le (by linarith only [hLu_ge1]) hceil_lt
      have hlog_su : Real.log (1 / u) * Real.sqrt u ≤ 2 := by
        have h1 : Real.log (1 / u) = 2 * Real.log (1 / Real.sqrt u) := by
          rw [show 1 / u = (1 / Real.sqrt u) ^ 2 by
            rw [div_pow, one_pow, Real.sq_sqrt hu0.le], Real.log_pow, Nat.cast_ofNat]
        have h2 : Real.log (1 / Real.sqrt u) + 1 ≤ 1 / Real.sqrt u := by
          linarith only [Real.add_one_le_exp (Real.log (1 / Real.sqrt u)),
            Real.exp_log (by positivity : 0 < 1 / Real.sqrt u)]
        have h3 := mul_le_mul_of_nonneg_right h2 hsu_pos.le
        rw [add_mul, one_mul, one_div_mul_cancel hsu_pos.ne'] at h3
        nlinarith only [h1, h3, hsu_pos]
      have hCA_nn : 0 ≤ C_A := by dsimp [C_A]; linarith only [hlogA_nn]
      have hCA_su : C_A * Real.sqrt u ≤ C_A := by nlinarith only [hCA_nn, hsu_le1]
      have hML : (M₁ : ℝ) + 1 ≤ 4 * Real.log (1 / u) + C_A := by
        dsimp [C_A, L_u] at hM_le ⊢; linarith only [hM_le]
      have hmul := mul_le_mul_of_nonneg_right hML hsu_pos.le
      linarith only [hmul, hlog_su, hCA_su,
        show (4 * Real.log (1 / u) + C_A) * Real.sqrt u =
          4 * (Real.log (1 / u) * Real.sqrt u) + C_A * Real.sqrt u by ring]
    rcases outer_tail_concentration hβ hA hlight hN hu0 hu1 hM₁_ge2 hM₁_rpow with ⟨hμ_tail, htail_p⟩
    have hmid_p := dyadic_middle_concentration hβ hA hlight hN hu0 hu1 hC_A huM hlarge
    let Bad_out : Set (Fin N → ℝ) := {z | ENNReal.ofReal (u / 16) ≤
      ∫⁻ x, ENNReal.ofReal (max (|x| - M₁) 0) ∂uniformProbMeasure z}
    let Bad_mid : Set (Fin N → ℝ) := {z | ENNReal.ofReal (u / 2) <
      ∫⁻ s in Set.Ioc (-(M₁ : ℝ)) (M₁ : ℝ), ‖cdf μ s - cdf (uniformProbMeasure z) s‖ₑ ∂volume}
    have hsub : {z | ENNReal.ofReal u < TauCeti.wassersteinEDist 1 μ (uniformProbMeasure z)} ⊆
        Bad_out ∪ Bad_mid := by
      intro z hz
      by_contra hgood
      simp only [Set.mem_union, not_or] at hgood
      have : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
      let ν := uniformProbMeasure z
      have : IsProbabilityMeasure ν := isProbabilityMeasure_uniformProbMeasure z
      have huniv : (Set.univ : Set ℝ) =
          (Set.Iic (-(M₁ : ℝ)) ∪ Set.Ioi (M₁ : ℝ)) ∪ Set.Ioc (-(M₁ : ℝ)) (M₁ : ℝ) := by
        ext s; simp only [Set.mem_univ, Set.mem_union, Set.mem_Iic, Set.mem_Ioi, Set.mem_Ioc,
          true_iff]
        rcases le_or_gt s (-(M₁ : ℝ)) with h1 | h1
        · exact Or.inl (Or.inl h1)
        · rcases le_or_gt s (M₁ : ℝ) with h2 | h2
          · exact Or.inr ⟨h1, h2⟩
          · exact Or.inl (Or.inr h2)
      have hw1 : TauCeti.wassersteinEDist 1 μ ν ≤ ENNReal.ofReal u := by
        rw [TauCeti.wassersteinEDist_one_eq_lintegral_enorm_cdf_sub,
          ← MeasureTheory.setLIntegral_univ, huniv]
        refine (lintegral_union_le _ _ _).trans ?_
        have hout_le : ∫⁻ s in Set.Iic (-(M₁ : ℝ)) ∪ Set.Ioi (M₁ : ℝ),
            ‖cdf μ s - cdf ν s‖ₑ ∂volume ≤ ENNReal.ofReal (5 * u / 64) :=
          (lintegral_enorm_cdf_sub_tail_le μ ν (Nat.cast_nonneg M₁)).trans
            ((add_le_add hμ_tail (le_of_not_ge hgood.1)).trans_eq
              (by rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring))
        exact (add_le_add hout_le (le_of_not_gt hgood.2)).trans
          (by rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
              exact ENNReal.ofReal_le_ofReal
                (by linarith only [hu0, show 5 * u / 64 + u / 2 = (37 / 64 : ℝ) * u by ring]))
      exact not_le_of_gt hz hw1
    have hc₂_32 : c₂ ≤ 1 / 32 := ((min_le_left _ _).trans (min_le_left _ _)).trans (by norm_num)
    have htail_p' : P_N.real Bad_out ≤ Real.exp (-c₂ * (N : ℝ) * u ^ 2) :=
      htail_p.trans (Real.exp_le_exp.2 (by
        have hNu2_nn : 0 ≤ (N : ℝ) * u ^ 2 := by positivity
        nlinarith only [hc₂_32, hNu2_nn,
          show -(N : ℝ) * u ^ 2 / 32 = -(1 / 32 : ℝ) * ((N : ℝ) * u ^ 2) by ring,
          show -c₂ * (N : ℝ) * u ^ 2 = -c₂ * ((N : ℝ) * u ^ 2) by ring]))
    have hmid_p' : P_N.real Bad_mid ≤ 24 * Real.exp (-c₂ * (N : ℝ) * u ^ 2) := by
      simpa only [mul_assoc] using hmid_p
    calc P_N.real {z | ENNReal.ofReal u < TauCeti.wassersteinEDist 1 μ (uniformProbMeasure z)}
        ≤ P_N.real Bad_out + P_N.real Bad_mid :=
          (MeasureTheory.measureReal_mono (μ := P_N) hsub (measure_ne_top P_N _)).trans
            (MeasureTheory.measureReal_union_le _ _)
      _ ≤ 25 * Real.exp (-c₂ * (N : ℝ) * u ^ 2) := by linarith only [htail_p', hmid_p']
      _ ≤ max 25 (Real.exp (c₂ * R₁)) * Real.exp (-c₂ * (N : ℝ) * u ^ 2) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le

/-- **Small-deviation empirical $1$-Wasserstein concentration on `ℝ` ($\beta > 1$).** Given
$\beta > 1$ and $A > 0$, there exist constants $c_1 > 0$ and $c_2 > 0$ depending only on $\beta$
and $A$ such that for every Borel probability measure $\mu$ on `ℝ` satisfying
`∫⁻ z, ENNReal.ofReal (Real.exp (|z| ^ β)) ∂μ ≤ ENNReal.ofReal A`, every `N ≥ 1`, and every
`0 < u ≤ 1 / 2`, the empirical $1$-Wasserstein tail probability is at most
`c₁ * Real.exp (-c₂ * N * u ^ 2)`. -/
theorem wassersteinEDist_one_empirical_small_exp_rpow_tail {β A : ℝ} (hβ : 1 < β) (hA : 0 < A) :
    ∃ c₁ > (0 : ℝ), ∃ c₂ > (0 : ℝ), ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ],
      ∫⁻ z, ENNReal.ofReal (Real.exp (|z| ^ β)) ∂μ ≤ ENNReal.ofReal A →
      ∀ N ≥ 1, ∀ {u : ℝ}, 0 < u → u ≤ 1 / 2 →
        (Measure.pi fun _ : Fin N ↦ μ).real
          {z : Fin N → ℝ | ENNReal.ofReal u <
            TauCeti.wassersteinEDist 1 μ (uniformProbMeasure z)} ≤
          c₁ * Real.exp (-c₂ * (N : ℝ) * u ^ 2) := by
  obtain ⟨c₁, hc₁, c₂, hc₂, hsmall⟩ := small_dev_w1_exp_rpow_tail hβ (le_max_right A 1)
  refine ⟨c₁, hc₁, c₂, hc₂, fun μ _ hlight N hN {u} hu0 hu1 ↦
    hsmall μ (hlight.trans ((ENNReal.ofReal_le_ofReal_iff (hA.le.trans (le_max_left A 1))).2
      (le_max_left A 1))) N hN hu0 hu1⟩

/-- **Bounded-support small-deviation empirical $1$-Wasserstein concentration on `ℝ`.** Given
`a, b : ℝ`, there exist constants `c₁ > 0` and `c₂ > 0` depending only on `a` and `b` such that
for every Borel probability measure `μ` on `ℝ` supported on `Set.Icc a b` (`μ (Set.Icc a b)ᶜ = 0`),
every `N ≥ 1`, and every `0 < u ≤ 1 / 2`, the empirical $1$-Wasserstein tail probability is at most
`c₁ * Real.exp (-c₂ * N * u ^ 2)`. -/
theorem wassersteinEDist_one_empirical_bounded_small_tail (a b : ℝ) :
    ∃ c₁ > (0 : ℝ), ∃ c₂ > (0 : ℝ), ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ],
      μ (Set.Icc a b)ᶜ = 0 → ∀ N ≥ 1, ∀ {u : ℝ}, 0 < u → u ≤ 1 / 2 →
        (Measure.pi fun _ : Fin N ↦ μ).real
          {z : Fin N → ℝ | ENNReal.ofReal u <
            TauCeti.wassersteinEDist 1 μ (uniformProbMeasure z)} ≤
          c₁ * Real.exp (-c₂ * (N : ℝ) * u ^ 2) := by
  let M : ℝ := max |a| |b|
  let A : ℝ := Real.exp (M ^ (2 : ℝ))
  obtain ⟨c₁, hc₁, c₂, hc₂, hfg⟩ :=
    wassersteinEDist_one_empirical_small_exp_rpow_tail (β := 2) (A := A) one_lt_two (Real.exp_pos _)
  refine ⟨c₁, hc₁, c₂, hc₂, fun μ _ hsupp N hN {u} hu0 hu1 ↦ ?_⟩
  have hae : ∀ᵐ z ∂μ, z ∈ Set.Icc a b := ae_iff.2 hsupp
  have hlight : ∫⁻ z, ENNReal.ofReal (Real.exp (|z| ^ (2 : ℝ))) ∂μ ≤ ENNReal.ofReal A := by
    calc ∫⁻ z, ENNReal.ofReal (Real.exp (|z| ^ (2 : ℝ))) ∂μ
        ≤ ∫⁻ _z, ENNReal.ofReal A ∂μ := lintegral_mono_ae (hae.mono fun z hz ↦ by
          have hzM : |z| ≤ M := abs_le.2
            ⟨by linarith [le_max_left |a| |b|, neg_abs_le a, hz.1],
              by linarith [le_max_right |a| |b|, le_abs_self b, hz.2]⟩
          exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2
            (Real.rpow_le_rpow (abs_nonneg z) hzM zero_le_two)))
      _ = ENNReal.ofReal A := by rw [lintegral_const, measure_univ, mul_one]
  exact hfg μ hlight N hN hu0 hu1

end MeasureTheory
