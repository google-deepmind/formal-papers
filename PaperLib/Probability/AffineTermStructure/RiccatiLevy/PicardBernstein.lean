module

public import PaperLib.Probability.AffineTermStructure.Riccati
public import TauCeti.Analysis.CompletelyMonotone.Bernstein.Basic

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.CompletelyMonotone.Bernstein.Limits
import TauCeti.Analysis.CompletelyMonotone.Composition

/-!
# Integral Closure and Picard Iteration for Bernstein Riccati Flows

This module formalizes, proving
parameter-integral closure of Bernstein functions, elementary exponential Taylor bounds, smooth
Grönwall stability, and variation-of-constants Picard iteration for Lipschitz Bernstein ODEs.

## Main declarations

* `ProbabilityTheory.isBernsteinFunction_integral_of_continuous`,
  `ProbabilityTheory.smooth_gronwall_sq`,
  `ProbabilityTheory.picardIter`,
  `ProbabilityTheory.picardIter_props`.
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped ContDiff ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### 1. Integral Closure of Bernstein Functions -/

lemma isBernsteinFunction_integral_of_continuous {T : ℝ} (hT : 0 ≤ T)
    {G : ℝ → ℝ → ℝ} (hG_bern : ∀ s ∈ Icc 0 T, TauCeti.IsBernsteinFunction (G s))
    (hG_cont : ∀ lam ≥ 0, ContinuousOn (fun s ↦ G s lam) (Icc 0 T)) :
    TauCeti.IsBernsteinFunction (fun lam ↦ ∫ s in (0 : ℝ)..T, G s lam) := by
  rcases eq_or_lt_of_le hT with rfl | hT_pos
  · simpa using TauCeti.isBernsteinFunction_zero
  · let F_m (m : ℕ) (lam : ℝ) : ℝ :=
      (T / ((m : ℝ) + 1)) * ∑ k ∈ Finset.range (m + 1),
        G ((k : ℝ) * (T / ((m : ℝ) + 1))) lam
    have hp_mem : ∀ m : ℕ, ∀ k ∈ Finset.range (m + 1),
        (k : ℝ) * (T / ((m : ℝ) + 1)) ∈ Icc 0 T := fun m k hk ↦ by
      have hk_le : (k : ℝ) ≤ (m : ℝ) + 1 := by
        exact_mod_cast (Finset.mem_range.mp hk).le
      have hδ_pos : 0 < T / ((m : ℝ) + 1) := div_pos hT_pos (by positivity)
      refine ⟨mul_nonneg k.cast_nonneg hδ_pos.le, ?_⟩
      calc (k : ℝ) * (T / ((m : ℝ) + 1))
          ≤ ((m : ℝ) + 1) * (T / ((m : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_right hk_le hδ_pos.le
        _ = T := mul_div_cancel₀ T (by positivity)
    have hFm_bern : ∀ m : ℕ, TauCeti.IsBernsteinFunction (F_m m) := fun m ↦ by
      have hsum : TauCeti.IsBernsteinFunction
          (fun lam ↦ ∑ k ∈ Finset.range (m + 1), G ((k : ℝ) * (T / ((m : ℝ) + 1))) lam) :=
        TauCeti.IsBernsteinFunction.sum fun k hk ↦ hG_bern _ (hp_mem m k hk)
      exact (hsum.smul (div_pos hT_pos (by positivity)).le).congr fun _ _ ↦ rfl
    have hlim : ∀ lam : ℝ, 0 < lam →
        Tendsto (fun m ↦ F_m m lam) atTop (𝓝 (∫ s in (0 : ℝ)..T, G s lam)) := fun lam hlam ↦ by
      let g : ℝ → ℝ := fun s ↦ G s lam
      have hg_uc : UniformContinuousOn g (Icc 0 T) :=
        isCompact_Icc.uniformContinuousOn_of_continuous (hG_cont lam hlam.le)
      rw [Metric.tendsto_atTop]
      intro ε hε
      have hεT : 0 < ε / (T + 1) := div_pos hε (by positivity)
      obtain ⟨δ₀, hδ₀_pos, hδ₀_uc⟩ := Metric.uniformContinuousOn_iff.mp hg_uc (ε / (T + 1)) hεT
      have hδ_tend : Tendsto (fun m : ℕ ↦ T / ((m : ℝ) + 1)) atTop (𝓝 0) := by
        have h0 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul T
        rw [mul_zero] at h0
        exact h0.congr fun m ↦ (div_eq_mul_one_div T ((m : ℝ) + 1)).symm
      obtain ⟨M₀, hM₀⟩ := (Metric.tendsto_atTop.mp hδ_tend) δ₀ hδ₀_pos
      refine ⟨M₀, fun m hm ↦ ?_⟩
      let δ : ℝ := T / ((m : ℝ) + 1)
      have hδ_pos : 0 < δ := div_pos hT_pos (by positivity)
      have hδ_lt : δ < δ₀ := by
        have hd := hM₀ m hm
        rwa [Real.dist_eq, sub_zero, abs_of_pos hδ_pos] at hd
      let p (k : ℕ) : ℝ := (k : ℝ) * δ
      have hp_step : ∀ k : ℕ, p (k + 1) - p k = δ := fun k ↦ by
        dsimp only [p]
        push_cast
        ring
      have hp_le : ∀ k ≤ m, p k ≤ p (k + 1) ∧ p (k + 1) ≤ T := fun k hk ↦ by
        refine ⟨by linarith [hp_step k], ?_⟩
        dsimp only [p, δ]
        calc ((k + 1 : ℕ) : ℝ) * (T / ((m : ℝ) + 1))
            ≤ ((m : ℝ) + 1) * (T / ((m : ℝ) + 1)) :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_succ hk) hδ_pos.le
          _ = T := mul_div_cancel₀ T (by positivity)
      have hint_part : ∫ s in (0 : ℝ)..T, g s =
          ∑ k ∈ Finset.range (m + 1), ∫ s in (p k)..(p (k + 1)), g s := by
        have hrec : ∀ j ≤ m + 1, ∫ s in (0 : ℝ)..(p j), g s =
            ∑ k ∈ Finset.range j, ∫ s in (p k)..(p (k + 1)), g s := by
          intro j hj
          induction j with
          | zero => simp [p]
          | succ j ih =>
              have hj_m : j ≤ m := Nat.le_of_succ_le_succ hj
              have hi1 : IntervalIntegrable g volume 0 (p j) :=
                ((hG_cont lam hlam.le).mono fun s (hs : s ∈ Icc 0 (p j)) ↦
                  ⟨hs.1, hs.2.trans ((hp_le j hj_m).1.trans (hp_le j hj_m).2)⟩)
                  |>.intervalIntegrable_of_Icc (mul_nonneg j.cast_nonneg hδ_pos.le)
              have hi2 : IntervalIntegrable g volume (p j) (p (j + 1)) :=
                ((hG_cont lam hlam.le).mono fun s (hs : s ∈ Icc (p j) (p (j + 1))) ↦
                  ⟨(mul_nonneg j.cast_nonneg hδ_pos.le).trans hs.1,
                    hs.2.trans (hp_le j hj_m).2⟩)
                  |>.intervalIntegrable_of_Icc (hp_le j hj_m).1
              rw [Finset.sum_range_succ, ← ih (Nat.le_of_succ_le hj),
                intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
        have hpm : p (m + 1) = T := by
          dsimp only [p, δ]
          push_cast
          exact mul_div_cancel₀ T (by positivity)
        rw [← hpm]
        exact hrec (m + 1) le_rfl
      have hFm_rw : F_m m lam =
          ∑ k ∈ Finset.range (m + 1), ∫ _ in (p k)..(p (k + 1)), g (p k) := by
        dsimp only [F_m]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [intervalIntegral.integral_const, smul_eq_mul, hp_step k]
      rw [Real.dist_eq, hFm_rw, hint_part, ← Finset.sum_sub_distrib]
      have hterm_bd : ∀ k ∈ Finset.range (m + 1),
          |(∫ _ in (p k)..(p (k + 1)), g (p k)) - ∫ s in (p k)..(p (k + 1)), g s| ≤
            δ * (ε / (T + 1)) := fun k hk ↦ by
        have hk_m : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        have hi_g : IntervalIntegrable g volume (p k) (p (k + 1)) :=
          ((hG_cont lam hlam.le).mono fun s (hs : s ∈ Icc (p k) (p (k + 1))) ↦
            ⟨(mul_nonneg k.cast_nonneg hδ_pos.le).trans hs.1, hs.2.trans (hp_le k hk_m).2⟩)
            |>.intervalIntegrable_of_Icc (hp_le k hk_m).1
        rw [← intervalIntegral.integral_sub intervalIntegrable_const hi_g, ← Real.norm_eq_abs]
        refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := ε / (T + 1))
          fun s hs ↦ ?_).trans_eq ?_
        · rw [uIoc_of_le (hp_le k hk_m).1] at hs
          have hs_mem : s ∈ Icc 0 T :=
            ⟨(mul_nonneg k.cast_nonneg hδ_pos.le).trans hs.1.le, hs.2.trans (hp_le k hk_m).2⟩
          have hpk_mem : p k ∈ Icc 0 T := hp_mem m k hk
          have hdist : dist (p k) s < δ₀ := by
            rw [Real.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.mpr hs.1)]
            linarith [hs.2, hp_step k]
          exact le_of_lt (hδ₀_uc (p k) hpk_mem s hs_mem hdist)
        · rw [abs_of_pos (by linarith [hp_step k]), hp_step k, mul_comm]
      have hsum_le := (Finset.abs_sum_le_sum_abs
        (fun k ↦ (∫ _ in (p k)..(p (k + 1)), g (p k)) - ∫ s in (p k)..(p (k + 1)), g s)
        (Finset.range (m + 1))).trans (Finset.sum_le_sum hterm_bd)
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum_le
      have htot : ((m + 1 : ℕ) : ℝ) * (δ * (ε / (T + 1))) = T * (ε / (T + 1)) := by
        dsimp only [δ]
        push_cast
        rw [← mul_assoc, mul_div_cancel₀ T (by positivity)]
      rw [htot] at hsum_le
      have hlt_ε : T * (ε / (T + 1)) < ε := by
        rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
        linarith
      exact hsum_le.trans_lt hlt_ε
    have hzero : ContinuousWithinAt (fun lam ↦ ∫ s in (0 : ℝ)..T, G s lam) (Ici 0) 0 := by
      have hrew : (fun lam ↦ ∫ s in (0 : ℝ)..T, G s lam) =
          fun lam ↦ ∫ s in Ioc 0 T, G s lam := funext fun lam ↦
        intervalIntegral.integral_of_le hT
      rw [hrew]
      have hlt1 : Iio (1 : ℝ) ∈ 𝓝[Ici 0] (0 : ℝ) :=
        nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)
      have hbound_int : Integrable (fun s ↦ G s 1) (volume.restrict (Ioc 0 T)) :=
        ((hG_cont 1 zero_le_one).integrableOn_Icc).mono_set Ioc_subset_Icc_self
      refine continuousWithinAt_of_dominated (μ := volume.restrict (Ioc 0 T))
        (bound := fun s ↦ G s 1) ?_ ?_ hbound_int ?_
      · filter_upwards [self_mem_nhdsWithin] with lam hlam
        exact ((hG_cont lam hlam).mono Ioc_subset_Icc_self).aestronglyMeasurable
          measurableSet_Ioc
      · filter_upwards [self_mem_nhdsWithin, hlt1] with lam hlam hlam1
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        have hs_Icc : s ∈ Icc 0 T := Ioc_subset_Icc_self hs
        rw [Real.norm_of_nonneg ((hG_bern s hs_Icc).nonneg hlam)]
        exact (hG_bern s hs_Icc).monotoneOn hlam zero_le_one hlam1.le
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        exact (hG_bern s (Ioc_subset_Icc_self hs)).continuousOn 0 self_mem_Ici
    exact TauCeti.isBernsteinFunction_of_tendsto (Eventually.of_forall hFm_bern) hlim hzero

/-! ### 2. Elementary Kernel Estimates and Smooth Grönwall Inequality -/

lemma abs_exp_neg_sub_le_abs {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |Real.exp (-a) - Real.exp (-b)| ≤ |a - b| := by
  have hord : ∀ {u v : ℝ}, 0 ≤ u → u ≤ v → |Real.exp (-u) - Real.exp (-v)| ≤ |u - v| :=
    fun {u v} _ huv ↦ by
      have hsub_nn : 0 ≤ v - u := sub_nonneg.mpr huv
      have he1 : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      have hfac : Real.exp (-u) - Real.exp (-v) =
          Real.exp (-u) * (1 - Real.exp (-(v - u))) := by
        rw [mul_sub, mul_one, ← Real.exp_add]
        exact congrArg (fun z ↦ Real.exp (-u) - z) (congrArg Real.exp (by linarith))
      have h1_nn : 0 ≤ 1 - Real.exp (-(v - u)) :=
        sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
      have h1_le : 1 - Real.exp (-(v - u)) ≤ v - u := by
        linarith [Real.add_one_le_exp (-(v - u))]
      rw [hfac, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le h1_nn),
        abs_sub_comm u v, abs_of_nonneg hsub_nn]
      exact (mul_le_of_le_one_left h1_nn he1).trans h1_le
  rcases le_total a b with hab | hba
  · exact hord ha hab
  · rw [abs_sub_comm (Real.exp (-a)), abs_sub_comm a b]
    exact hord hb hba

lemma abs_diff_approx_quad_bounds {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ 1 - Real.exp (-u) - u + u ^ 2 / 2 ∧
      |1 - Real.exp (-u) - u + u ^ 2 / 2| ≤ u ^ 3 := by
  let f1 : ℝ → ℝ := fun t ↦ t ^ 2 / 2 - (Real.exp (-t) - 1 + t)
  have hf1_deriv : ∀ t : ℝ, HasDerivAt f1 (t - (1 - Real.exp (-t))) t := fun t ↦ by
    have h1 := ((hasDerivAt_pow 2 t).div_const 2).congr_deriv
      (show 2 * t ^ (2 - 1) / 2 = t by ring)
    have h2 := ((((hasDerivAt_id' t).neg.exp).sub_const 1).add (hasDerivAt_id' t)).congr_deriv
      (show Real.exp (-t) * -1 + 1 = -Real.exp (-t) + 1 by ring)
    exact (h1.sub h2).congr_deriv (by ring)
  have hf1_mono : MonotoneOn f1 (Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun t _ ↦ (hf1_deriv t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hf1_deriv t).differentiableAt.differentiableWithinAt)
      (fun t _ ↦ by
        rw [(hf1_deriv t).deriv]
        linarith [Real.add_one_le_exp (-t)])
  have hf1_nn : ∀ t : ℝ, 0 ≤ t → 0 ≤ f1 t := fun t ht ↦ by
    have hle := hf1_mono (mem_Ici.mpr le_rfl) ht ht
    have h0 : f1 0 = 0 := by simp [f1]
    linarith
  let f2 : ℝ → ℝ := fun t ↦ t ^ 3 - f1 t
  have hf2_deriv : ∀ t : ℝ, HasDerivAt f2 (3 * t ^ 2 - (t - (1 - Real.exp (-t)))) t := fun t ↦ by
    have h1 := (hasDerivAt_pow 3 t).congr_deriv (show 3 * t ^ (3 - 1) = 3 * t ^ 2 by ring)
    exact h1.sub (hf1_deriv t)
  have hf2_mono : MonotoneOn f2 (Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun t _ ↦ (hf2_deriv t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hf2_deriv t).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ by
        rw [interior_Ici] at ht
        rw [(hf2_deriv t).deriv]
        have hle := hf1_nn t (mem_Ioi.mp ht).le
        dsimp only [f1] at hle
        nlinarith [Real.add_one_le_exp (-t), sq_nonneg t])
  have h2 := hf2_mono (mem_Ici.mpr le_rfl) hu hu
  have hf2_0 : f2 0 = 0 := by simp [f2, f1]
  have h1 := hf1_nn u hu
  have heq : 1 - Real.exp (-u) - u + u ^ 2 / 2 = f1 u := by
    dsimp only [f1]
    ring
  refine ⟨by linarith, ?_⟩
  rw [heq, abs_of_nonneg h1]
  dsimp only [f2] at h2
  linarith

lemma abs_diff_approx_quad_le {u : ℝ} (hu : 0 ≤ u) :
    |1 - Real.exp (-u) - u + u ^ 2 / 2| ≤ u ^ 3 :=
  (abs_diff_approx_quad_bounds hu).2

lemma abs_branchKernel_le_unif {B y z : ℝ} (hy : y ∈ Icc 0 B) (hz : 0 < z) :
    |1 - Real.exp (-y * z) - y * min 1 z| ≤ (B ^ 2 + B + 1) * min 1 (z ^ 2) := by
  rcases le_total z 1 with hz1 | hz1
  · have hz2 : z ^ 2 ≤ 1 := by nlinarith
    rw [min_eq_right hz1, min_eq_right hz2]
    have hu_nn : 0 ≤ y * z := mul_nonneg hy.1 hz.le
    have hnn : 0 ≤ Real.exp (-(y * z)) - 1 + y * z := by
      linarith [Real.add_one_le_exp (-(y * z))]
    have hquad : Real.exp (-(y * z)) - 1 + y * z ≤ (y * z) ^ 2 / 2 := by
      linarith [(abs_diff_approx_quad_bounds hu_nn).1]
    have hrw : 1 - Real.exp (-y * z) - y * z = -(Real.exp (-(y * z)) - 1 + y * z) := by
      rw [neg_mul]
      ring
    rw [hrw, abs_neg, abs_of_nonneg hnn]
    have hu_le : (y * z) ^ 2 ≤ B ^ 2 * z ^ 2 := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hy.1 hy.2 2) (sq_nonneg z)
    nlinarith [sq_nonneg z]
  · have hz2 : 1 ≤ z ^ 2 := by nlinarith
    rw [min_eq_left hz1, min_eq_left hz2, mul_one, mul_one]
    have h01 : 0 ≤ 1 - Real.exp (-y * z) ∧ 1 - Real.exp (-y * z) ≤ 1 :=
      ⟨sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith [hy.1])),
        by linarith [Real.exp_pos (-y * z)]⟩
    rw [abs_le]
    exact ⟨by nlinarith [hy.1, hy.2, sq_nonneg B, h01.1],
      by nlinarith [hy.1, hy.2, sq_nonneg B, h01.2]⟩

lemma smooth_gronwall_sq {T L δ : ℝ} (hT : 0 ≤ T) (hL : 0 ≤ L) (hδ : 0 ≤ δ)
    {e : ℝ → ℝ} (he_cont : ContinuousOn e (Icc 0 T))
    (he_diff : ∀ t ∈ Ioo 0 T, DifferentiableAt ℝ e t ∧ |deriv e t| ≤ δ + L * |e t|) :
    ∀ t ∈ Icc 0 T, |e t| ≤ Real.exp ((L + 1) * T) * (|e 0| + δ) := by
  let M : ℝ := 2 * L + 1
  have hM_pos : 1 ≤ M := by
    dsimp [M]
    linarith
  let u : ℝ → ℝ := fun s ↦ Real.exp (-M * s) * ((e s) ^ 2 + δ ^ 2 / M)
  have hu_cont : ContinuousOn u (Icc 0 T) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
      ((he_cont.pow 2).add continuousOn_const)
  have hu_deriv : ∀ s ∈ Ioo 0 T, HasDerivAt u
      (Real.exp (-M * s) * (2 * e s * deriv e s - M * (e s) ^ 2 - δ ^ 2)) s := fun s hs ↦ by
    have he_d := (he_diff s hs).1.hasDerivAt
    have hsq_d : HasDerivAt (fun r ↦ (e r) ^ 2 + δ ^ 2 / M) (2 * e s * deriv e s) s :=
      ((he_d.pow 2).add_const (δ ^ 2 / M)).congr_deriv (by ring)
    have hexp_d : HasDerivAt (fun r ↦ Real.exp (-M * r)) (-M * Real.exp (-M * s)) s := by
      simpa [mul_comm] using ((hasDerivAt_id' s).const_mul (-M)).exp
    refine (hexp_d.mul hsq_d).congr_deriv ?_
    have hM_ne : M ≠ 0 := by linarith
    field_simp [hM_ne]
    ring
  have hu_anti : AntitoneOn u (Icc 0 T) :=
    antitoneOn_of_deriv_nonpos (convex_Icc 0 T) hu_cont
      (fun s hs ↦ by
        rw [interior_Icc] at hs
        exact (hu_deriv s hs).differentiableAt.differentiableWithinAt)
      (fun s hs ↦ by
        rw [interior_Icc] at hs
        rw [(hu_deriv s hs).deriv]
        refine mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le ?_
        have hbd := (he_diff s hs).2
        have hprod : 2 * e s * deriv e s ≤ 2 * |e s| * |deriv e s| := by
          have h1 := le_abs_self (e s * deriv e s)
          rw [abs_mul] at h1
          linarith
        have hmul_bd : 2 * |e s| * |deriv e s| ≤ 2 * |e s| * (δ + L * |e s|) :=
          mul_le_mul_of_nonneg_left hbd (by positivity)
        have hsq_abs : |e s| * |e s| = (e s) ^ 2 := by rw [← sq, sq_abs]
        have hyoung : 2 * |e s| * δ ≤ (e s) ^ 2 + δ ^ 2 := by
          nlinarith [sq_nonneg (|e s| - δ), hsq_abs]
        dsimp only [M]
        nlinarith)
  intro t ht
  have hle0 := hu_anti ⟨le_rfl, hT⟩ ht ht.1
  dsimp only [u] at hle0
  rw [mul_zero, Real.exp_zero, one_mul] at hle0
  have h1 : (e t) ^ 2 + δ ^ 2 / M ≤ Real.exp (M * t) * ((e 0) ^ 2 + δ ^ 2 / M) := by
    have hm := mul_le_mul_of_nonneg_left hle0 (Real.exp_pos (M * t)).le
    rwa [← mul_assoc, ← Real.exp_add, show M * t + -M * t = 0 by ring, Real.exp_zero,
      one_mul] at hm
  have hdiv_le : δ ^ 2 / M ≤ δ ^ 2 := div_le_self (sq_nonneg δ) hM_pos
  have hexp_le : Real.exp (M * t) ≤ Real.exp (2 * ((L + 1) * T)) := by
    refine Real.exp_le_exp.mpr ?_
    dsimp only [M]
    nlinarith [ht.1, ht.2]
  have hsum_sq : (e 0) ^ 2 + δ ^ 2 ≤ (|e 0| + δ) ^ 2 := by
    have h0 : |e 0| ^ 2 = (e 0) ^ 2 := sq_abs (e 0)
    nlinarith [abs_nonneg (e 0), h0]
  have hsq_bound : |e t| ^ 2 ≤ (Real.exp ((L + 1) * T) * (|e 0| + δ)) ^ 2 := by
    rw [sq_abs, mul_pow, ← Real.exp_natCast_mul, Nat.cast_two]
    have hdiv_nn : 0 ≤ δ ^ 2 / M := div_nonneg (sq_nonneg δ) (by linarith)
    have h2 : Real.exp (M * t) * ((e 0) ^ 2 + δ ^ 2 / M) ≤
        Real.exp (2 * ((L + 1) * T)) * (|e 0| + δ) ^ 2 :=
      mul_le_mul hexp_le (by linarith) (add_nonneg (sq_nonneg _) hdiv_nn) (Real.exp_pos _).le
    linarith
  have hrhs_nn : 0 ≤ Real.exp ((L + 1) * T) * (|e 0| + δ) :=
    mul_nonneg (Real.exp_pos _).le (add_nonneg (abs_nonneg _) hδ)
  nlinarith [abs_nonneg (e t)]

/-! ### 3. Variation-of-Constants Picard Iteration -/

private lemma tendsto_pow_div_factorial_zero {M : ℝ} (hM : 0 ≤ M) :
    Tendsto (fun k : ℕ ↦ M ^ k / (k.factorial : ℝ)) atTop (𝓝 0) := by
  let N : ℕ := ⌊2 * M⌋₊ + 1
  have h2M_lt : 2 * M < (N : ℝ) := by
    dsimp only [N]
    exact_mod_cast Nat.lt_floor_add_one (2 * M)
  let C : ℝ := M ^ N / (N.factorial : ℝ)
  have hC_nn : 0 ≤ C := div_nonneg (pow_nonneg hM N) (Nat.cast_nonneg _)
  have hrec : ∀ m : ℕ,
      M ^ (N + m) / ((N + m).factorial : ℝ) ≤ C * (1 / 2 : ℝ) ^ m := by
    intro m
    induction m with
    | zero => simp [C]
    | succ m ih =>
        have hstep : N + (m + 1) = (N + m) + 1 := by omega
        rw [hstep, pow_succ, Nat.factorial_succ, Nat.cast_mul, mul_comm ((N + m + 1 : ℕ) : ℝ),
          mul_div_mul_comm]
        have hratio : M / (((N + m : ℕ) + 1 : ℕ) : ℝ) ≤ 1 / 2 := by
          have hpos_den : (0 : ℝ) < (((N + m : ℕ) + 1 : ℕ) : ℝ) := by positivity
          rw [div_le_iff₀ hpos_den]
          have hN_le : (N : ℝ) ≤ (((N + m : ℕ) + 1 : ℕ) : ℝ) := by
            exact_mod_cast Nat.le_add_right N (m + 1)
          linarith
        calc (M ^ (N + m) / ((N + m).factorial : ℝ)) * (M / (((N + m : ℕ) + 1 : ℕ) : ℝ))
            ≤ (C * (1 / 2 : ℝ) ^ m) * (1 / 2 : ℝ) :=
              mul_le_mul ih hratio (div_nonneg hM (by positivity))
                (mul_nonneg hC_nn (pow_nonneg (by norm_num) m))
          _ = C * (1 / 2 : ℝ) ^ (m + 1) := by rw [pow_succ, mul_assoc]
  have hgeom : Tendsto (fun k : ℕ ↦ C * (1 / 2 : ℝ) ^ (k - N)) atTop (𝓝 0) := by
    have h0 : Tendsto (fun m : ℕ ↦ C * (1 / 2 : ℝ) ^ m) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1)).const_mul C
    exact h0.comp (tendsto_sub_atTop_nat N)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hgeom
    (Eventually.of_forall fun k ↦ div_nonneg (pow_nonneg hM k) (Nat.cast_nonneg _)) ?_
  filter_upwards [eventually_ge_atTop N] with k hk
  have hk_eq : N + (k - N) = k := Nat.add_sub_of_le hk
  simpa only [hk_eq] using hrec (k - N)

/-- Variation-of-constants Picard iterates for $y'(t) = -K y(t) + \Phi(y(t))$, $y(0) = \lambda$. -/
def picardIter (K : ℝ) (Φ : ℝ → ℝ) : ℕ → ℝ → ℝ → ℝ
  | 0, _, _ => 0
  | k + 1, t, lam =>
      Real.exp (-K * max 0 t) * max 0 lam +
        ∫ s in (0 : ℝ)..max 0 t, Real.exp (-K * (max 0 t - s)) * Φ (picardIter K Φ k s lam)

lemma picardIter_props {K L : ℝ} (hK : 0 ≤ K) (hL : 0 ≤ L) {Φ : ℝ → ℝ}
    (hΦ_bern : TauCeti.IsBernsteinFunction Φ)
    (hΦ_nn : ∀ y, 0 ≤ Φ y)
    (hΦ_lip : ∀ y₁ y₂, |Φ y₁ - Φ y₂| ≤ L * |y₁ - y₂|) :
    (∀ (k : ℕ) (t lam : ℝ), 0 ≤ picardIter K Φ k t lam) ∧
    (∀ (k : ℕ) (lam : ℝ), Continuous (fun t ↦ picardIter K Φ k t lam)) ∧
    (∀ (k : ℕ) {t : ℝ}, 0 ≤ t → TauCeti.IsBernsteinFunction (picardIter K Φ k t)) ∧
    ∀ {lam : ℝ}, 0 ≤ lam → ∀ {y : ℝ → ℝ},
      ODE.IsGlobalODESolutionIci (fun _ z ↦ -K * z + Φ z) lam y →
      ∀ {t : ℝ}, 0 ≤ t →
        Tendsto (fun k ↦ picardIter K Φ k t lam) atTop (𝓝 (y t)) := by
  have hΦ_cont : Continuous Φ := continuous_iff_continuousAt.mpr fun x ↦ by
    rw [Metric.continuousAt_iff]
    intro ε hε
    refine ⟨ε / (L + 1), div_pos hε (by positivity), fun z hz ↦ ?_⟩
    rw [Real.dist_eq] at hz ⊢
    have hle := hΦ_lip z x
    have h1 : L * |z - x| ≤ (L + 1) * |z - x| :=
      mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
    have h2 : (L + 1) * |z - x| < ε := by
      have hm := mul_lt_mul_of_pos_left hz (show 0 < L + 1 by positivity)
      rwa [mul_div_cancel₀ ε (by positivity)] at hm
    linarith
  have hnn : ∀ (k : ℕ) (t lam : ℝ), 0 ≤ picardIter K Φ k t lam := by
    intro k
    induction k with
    | zero =>
        intro _ _
        exact le_rfl
    | succ k _ =>
        intro t lam
        dsimp only [picardIter]
        refine add_nonneg (mul_nonneg (Real.exp_pos _).le (le_max_left 0 lam)) ?_
        exact intervalIntegral.integral_nonneg (le_max_left 0 t) fun s _ ↦
          mul_nonneg (Real.exp_pos _).le (hΦ_nn _)
  have hcont_t : ∀ (k : ℕ) (lam : ℝ), Continuous (fun t ↦ picardIter K Φ k t lam) := by
    intro k
    induction k with
    | zero =>
        intro _
        exact continuous_const
    | succ k ih =>
        intro lam
        have hrw : (fun t ↦ picardIter K Φ (k + 1) t lam) =
            fun t ↦ Real.exp (-K * max 0 t) * max 0 lam +
              Real.exp (-K * max 0 t) *
                ∫ s in (0 : ℝ)..max 0 t, Real.exp (K * s) * Φ (picardIter K Φ k s lam) := by
          funext t
          dsimp only [picardIter]
          congr 1
          rw [← intervalIntegral.integral_const_mul]
          refine intervalIntegral.integral_congr fun s _ ↦ ?_
          rw [← mul_assoc, ← Real.exp_add]
          exact congrArg (· * Φ (picardIter K Φ k s lam)) (congrArg Real.exp (by ring))
        rw [hrw]
        have hmax_c : Continuous (fun t : ℝ ↦ max 0 t) := continuous_const.max continuous_id
        have hexp_c : Continuous (fun t : ℝ ↦ Real.exp (-K * max 0 t)) :=
          Real.continuous_exp.comp (continuous_const.mul hmax_c)
        have h_ig : Continuous (fun s : ℝ ↦ Real.exp (K * s) * Φ (picardIter K Φ k s lam)) :=
          (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
            (hΦ_cont.comp (ih lam))
        have hprim : Continuous (fun u : ℝ ↦
            ∫ s in (0 : ℝ)..u, Real.exp (K * s) * Φ (picardIter K Φ k s lam)) :=
          intervalIntegral.continuous_primitive (fun u v ↦ h_ig.intervalIntegrable u v) 0
        exact (hexp_c.mul continuous_const).add (hexp_c.mul (hprim.comp hmax_c))
  have hbern : ∀ (k : ℕ) {t : ℝ}, 0 ≤ t → TauCeti.IsBernsteinFunction (picardIter K Φ k t) := by
    intro k
    induction k with
    | zero =>
        intro _ _
        exact TauCeti.isBernsteinFunction_zero
    | succ k ih =>
        intro t ht
        have hb1 : TauCeti.IsBernsteinFunction (fun lam ↦ Real.exp (-K * t) * lam) :=
          (TauCeti.isBernsteinFunction_id.smul (Real.exp_pos (-K * t)).le).congr fun _ _ ↦ rfl
        have hb2 : TauCeti.IsBernsteinFunction
            (fun lam ↦ ∫ s in (0 : ℝ)..t, Real.exp (-K * (t - s)) * Φ (picardIter K Φ k s lam)) :=
          isBernsteinFunction_integral_of_continuous ht
            (fun s hs ↦ ((hΦ_bern.comp (ih hs.1)).smul
              (Real.exp_pos (-K * (t - s))).le).congr fun _ _ ↦ rfl)
            (fun lam _ ↦ ((Real.continuous_exp.comp
              (continuous_const.mul (continuous_const.sub continuous_id))).mul
              (hΦ_cont.comp (hcont_t k lam))).continuousOn)
        refine (hb1.add hb2).congr fun lam (hlam : 0 ≤ lam) ↦ ?_
        dsimp only [picardIter, Pi.add_apply]
        rw [max_eq_right ht, max_eq_right hlam]
  refine ⟨hnn, hcont_t, hbern, fun {lam} hlam {y} hy_ode {t} ht ↦ ?_⟩
  have hy_voc : ∀ u ≥ 0, y u = Real.exp (-K * u) * lam +
      ∫ s in (0 : ℝ)..u, Real.exp (-K * (u - s)) * Φ (y s) := fun u hu ↦ by
    let w : ℝ → ℝ := fun s ↦ Real.exp (K * s) * y s
    have hw_cont : ContinuousOn w (Icc 0 u) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
        (hy_ode.continuousOn_Icc u)
    have hw_deriv : ∀ s ∈ Ioo 0 u, HasDerivAt w (Real.exp (K * s) * Φ (y s)) s := fun s hs ↦ by
      have he : HasDerivAt (fun r : ℝ ↦ Real.exp (K * r)) (K * Real.exp (K * s)) s := by
        simpa [mul_comm] using ((hasDerivAt_id' s).const_mul K).exp
      have hy_d := hy_ode.hasDerivAt hs.1
      exact (he.mul hy_d).congr_deriv (by ring)
    have h_ig : IntervalIntegrable (fun s ↦ Real.exp (K * s) * Φ (y s)) volume 0 u :=
      (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
        (hΦ_cont.continuousOn.comp hy_ode.continuousOn (mapsTo_univ _ _))).mono
        fun s (hs : s ∈ Icc 0 u) ↦ hs.1).intervalIntegrable_of_Icc hu
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hu hw_cont hw_deriv h_ig
    dsimp only [w] at hftc
    rw [mul_zero, Real.exp_zero, one_mul, hy_ode.apply_zero] at hftc
    have hm : Real.exp (-K * u) * (Real.exp (K * u) * y u - lam) =
        Real.exp (-K * u) * ∫ s in (0 : ℝ)..u, Real.exp (K * s) * Φ (y s) :=
      congrArg (fun z ↦ Real.exp (-K * u) * z) hftc.symm
    rw [mul_sub, ← mul_assoc, ← Real.exp_add, show -K * u + K * u = 0 by ring, Real.exp_zero,
      one_mul, ← intervalIntegral.integral_const_mul] at hm
    have heq_int : ∫ s in (0 : ℝ)..u, Real.exp (-K * u) * (Real.exp (K * s) * Φ (y s)) =
        ∫ s in (0 : ℝ)..u, Real.exp (-K * (u - s)) * Φ (y s) :=
      intervalIntegral.integral_congr fun s _ ↦ by
        rw [← mul_assoc, ← Real.exp_add]
        exact congrArg (· * Φ (y s)) (congrArg Real.exp (by ring))
    rw [heq_int] at hm
    linarith
  obtain ⟨M_y, hM_pos, hM_bd⟩ :=
    (isCompact_Icc.image_of_continuousOn (hy_ode.continuousOn_Icc t)).isBounded.exists_pos_norm_le
  have herr : ∀ (k : ℕ), ∀ u ∈ Icc 0 t,
      |picardIter K Φ k u lam - y u| ≤ M_y * ((L * u) ^ k / (k.factorial : ℝ)) := by
    intro k
    induction k with
    | zero =>
        intro u hu
        simp only [picardIter, zero_sub, abs_neg, pow_zero, Nat.factorial_zero, Nat.cast_one,
          div_one, mul_one]
        simpa [Real.norm_eq_abs] using hM_bd (y u) ⟨u, hu, rfl⟩
    | succ k ih =>
        intro u hu
        dsimp only [picardIter]
        rw [max_eq_right hu.1, max_eq_right hlam, hy_voc u hu.1, add_sub_add_left_eq_sub]
        have hi1 : IntervalIntegrable
            (fun s ↦ Real.exp (-K * (u - s)) * Φ (picardIter K Φ k s lam)) volume 0 u :=
          (((Real.continuous_exp.comp
            (continuous_const.mul (continuous_const.sub continuous_id))).mul
            (hΦ_cont.comp (hcont_t k lam)))).intervalIntegrable 0 u
        have hi2 : IntervalIntegrable (fun s ↦ Real.exp (-K * (u - s)) * Φ (y s)) volume 0 u :=
          ((((Real.continuous_exp.comp
            (continuous_const.mul (continuous_const.sub continuous_id))).continuousOn).mul
            (hΦ_cont.continuousOn.comp hy_ode.continuousOn (mapsTo_univ _ _))).mono
            fun s (hs : s ∈ Icc 0 u) ↦ hs.1).intervalIntegrable_of_Icc hu.1
        rw [← intervalIntegral.integral_sub hi1 hi2, ← Real.norm_eq_abs]
        have hdom_int : IntervalIntegrable
            (fun s : ℝ ↦ L * (M_y * ((L * s) ^ k / (k.factorial : ℝ)))) volume 0 u :=
          (continuous_const.mul (continuous_const.mul
            (((continuous_const.mul continuous_id).pow k).div_const _))).intervalIntegrable 0 u
        have hle_int := intervalIntegral.norm_integral_le_of_norm_le hu.1
          (f := fun s ↦ Real.exp (-K * (u - s)) * Φ (picardIter K Φ k s lam) -
            Real.exp (-K * (u - s)) * Φ (y s))
          (g := fun s ↦ L * (M_y * ((L * s) ^ k / (k.factorial : ℝ))))
          ?_ hdom_int
        · have heval : ∫ s in (0 : ℝ)..u, L * (M_y * ((L * s) ^ k / (k.factorial : ℝ))) =
              M_y * ((L * u) ^ (k + 1) / ((k + 1).factorial : ℝ)) := by
            let P_prim : ℝ → ℝ := fun s ↦ M_y * ((L * s) ^ (k + 1) / ((k + 1).factorial : ℝ))
            have hp_d : ∀ s : ℝ, HasDerivAt P_prim
                (L * (M_y * ((L * s) ^ k / (k.factorial : ℝ)))) s := fun s ↦ by
              have h1 : HasDerivAt (fun r : ℝ ↦ (L * r) ^ (k + 1))
                  (((k + 1 : ℕ) : ℝ) * (L * s) ^ k * L) s := by
                have hc : HasDerivAt (fun r : ℝ ↦ L ^ (k + 1) * r ^ (k + 1))
                    (L ^ (k + 1) * (((k + 1 : ℕ) : ℝ) * s ^ (k + 1 - 1))) s :=
                  (hasDerivAt_pow (k + 1) s).const_mul (L ^ (k + 1))
                refine (hc.congr_of_eventuallyEq
                  (Eventually.of_forall fun r ↦ mul_pow L r (k + 1))).congr_deriv ?_
                rw [Nat.add_sub_cancel, pow_succ L k, mul_pow]
                ring
              have h2 := (h1.div_const ((k + 1).factorial : ℝ)).const_mul M_y
              refine h2.congr_deriv ?_
              rw [Nat.factorial_succ, Nat.cast_mul]
              have hne1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
              have hne2 : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
              field_simp [hne1, hne2]
            have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
              (fun s _ ↦ hp_d s) hdom_int
            have hp0 : P_prim 0 = 0 := by simp [P_prim]
            rw [hftc, hp0, sub_zero]
          exact hle_int.trans_eq heval
        · refine Eventually.of_forall fun s hs ↦ ?_
          have hs_Icc : s ∈ Icc 0 t := ⟨hs.1.le, hs.2.trans hu.2⟩
          have hexp_le1 : Real.exp (-K * (u - s)) ≤ 1 :=
            Real.exp_le_one_iff.mpr (by nlinarith [hs.2])
          rw [← mul_sub, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
          calc Real.exp (-K * (u - s)) * |Φ (picardIter K Φ k s lam) - Φ (y s)|
              ≤ 1 * |Φ (picardIter K Φ k s lam) - Φ (y s)| :=
                mul_le_mul_of_nonneg_right hexp_le1 (abs_nonneg _)
            _ = |Φ (picardIter K Φ k s lam) - Φ (y s)| := one_mul _
            _ ≤ L * |picardIter K Φ k s lam - y s| := hΦ_lip _ _
            _ ≤ L * (M_y * ((L * s) ^ k / (k.factorial : ℝ))) :=
                mul_le_mul_of_nonneg_left (ih s hs_Icc) hL
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hfac_lim : Tendsto (fun k : ℕ ↦ (L * t) ^ k / (k.factorial : ℝ)) atTop (𝓝 0) :=
    tendsto_pow_div_factorial_zero (mul_nonneg hL ht)
  obtain ⟨K₀, hK₀⟩ := (Metric.tendsto_atTop.mp hfac_lim) (ε / M_y) (div_pos hε hM_pos)
  refine ⟨K₀, fun k hk ↦ ?_⟩
  have hbd_k := herr k t ⟨ht, le_rfl⟩
  have hlt_k : M_y * ((L * t) ^ k / (k.factorial : ℝ)) < ε := by
    have hd := hK₀ k hk
    rw [Real.dist_eq, sub_zero,
      abs_of_nonneg (div_nonneg (pow_nonneg (mul_nonneg hL ht) k) (Nat.cast_nonneg _))] at hd
    have hm := mul_lt_mul_of_pos_left hd hM_pos
    rwa [mul_div_cancel₀ ε hM_pos.ne'] at hm
  rw [Real.dist_eq]
  exact hbd_k.trans_lt hlt_k

end ProbabilityTheory

end
