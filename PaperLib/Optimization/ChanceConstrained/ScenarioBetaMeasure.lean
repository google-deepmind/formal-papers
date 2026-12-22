module

public import PaperLib.Optimization.ChanceConstrained.ScenarioBetaBound
public import Mathlib.Analysis.Convex.Function
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.ContinuousMap.Weierstrass

/-!
# Moment-Uniqueness Beta-Tail Inequality for Scenario Measures

Reusable analytic-measure infrastructure proving the binomial-tail lower bound
`ChanceConstrained.scenario_measure_tail_bound` for any family of finite measures on `ℝ`
satisfying the binomial-moment normalization.

## Main declarations

- `ChanceConstrained.scenario_measure_tail_bound`.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Polynomial Topology

namespace ChanceConstrained

/-! ### 1. Moment-uniqueness Beta-tail inequality -/

section MeasureTailBound
private lemma intervalIntegral_pow_mul_one_sub_pow (a b : ℕ) :
    ∫ t in (0 : ℝ)..1, t ^ a * (1 - t) ^ b =
      ((Nat.factorial a * Nat.factorial b : ℕ) : ℝ) /
        ((Nat.factorial (a + b + 1) : ℕ) : ℝ) := by
  have hfn : (fun t : ℝ ↦ t ^ a * (1 - t) ^ b) =
      fun t : ℝ ↦ (((a + 1 : ℕ) : ℝ) * (((a + b + 1).choose (a + 1) : ℕ) : ℝ))⁻¹ *
        scenarioBetaDensity (a + b + 1) (a + 1) t := by
    ext t
    have hne1 : ((a + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero a)
    have hne2 : (((a + b + 1).choose (a + 1) : ℕ) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
    rw [scenarioBetaDensity_def, Nat.add_sub_cancel, show a + b + 1 - (a + 1) = b by omega]
    field_simp [hne1, hne2]
  rw [hfn, intervalIntegral.integral_const_mul,
    integral_scenarioBetaDensity (Nat.succ_pos a) (by omega), mul_one]
  have hc : (((a + b + 1).choose (a + 1) : ℕ) : ℝ) * (Nat.factorial (a + 1) : ℝ) *
      (Nat.factorial b : ℝ) = (Nat.factorial (a + b + 1) : ℝ) := by
    have h := Nat.choose_mul_factorial_mul_factorial (by omega : a + 1 ≤ a + b + 1)
    rw [show a + b + 1 - (a + 1) = b by omega] at h; exact_mod_cast h
  have hfa : (Nat.factorial (a + 1) : ℝ) = ((a + 1 : ℕ) : ℝ) * (Nat.factorial a : ℝ) := by
    exact_mod_cast Nat.factorial_succ a
  have hne1 : ((a + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero a)
  have hne2 : (((a + b + 1).choose (a + 1) : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  have hne3 : (Nat.factorial (a + b + 1) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  push_cast at hfa ⊢; field_simp [hne1, hne2, hne3]
  calc (Nat.factorial (a + b + 1) : ℝ)
      = (((a + b + 1).choose (a + 1) : ℕ) : ℝ) * (Nat.factorial (a + 1) : ℝ) *
          (Nat.factorial b : ℝ) := hc.symm
    _ = ((a : ℝ) + 1) * (((a + b + 1).choose (a + 1) : ℕ) : ℝ) *
          (Nat.factorial a : ℝ) * (Nat.factorial b : ℝ) := by rw [hfa]; ring

private lemma integrableOn_sub_pow_Icc (μ : Measure ℝ) [IsFiniteMeasure μ] (n : ℕ) (v : ℝ) :
    IntegrableOn (fun u : ℝ ↦ (v - u) ^ n) (Set.Icc 0 v) μ :=
  ((continuous_const.sub continuous_id).pow n).continuousOn.integrableOn_compact isCompact_Icc

private lemma stronglyMeasurable_setIntegral_sub_pow (μ : Measure ℝ) [IsFiniteMeasure μ] (n : ℕ) :
    StronglyMeasurable fun v : ℝ ↦ ∫ u in Set.Icc (0 : ℝ) v, (v - u) ^ n ∂μ := by
  have hs : Measurable fun p : ℝ × ℝ ↦
      if p.2 ∈ Set.Icc (0 : ℝ) p.1 then (p.1 - p.2) ^ n else 0 :=
    Measurable.ite
      ((measurableSet_le measurable_const measurable_snd).inter
        (measurableSet_le measurable_snd measurable_fst))
      ((measurable_fst.sub measurable_snd).pow_const _) measurable_const
  have h1 : ∀ v : ℝ, ∫ u in Set.Icc (0 : ℝ) v, (v - u) ^ n ∂μ =
      ∫ u, (if u ∈ Set.Icc (0 : ℝ) v then (v - u) ^ n else 0) ∂μ := fun v ↦ by
    rw [← integral_indicator measurableSet_Icc]
    exact integral_congr_ae (ae_of_all _ fun _ ↦ by simp [Set.indicator_apply])
  simp_rw [h1]
  exact hs.stronglyMeasurable.integral_prod_right'

private lemma fubini_setIntegral_sub_pow (μ : Measure ℝ) [IsFiniteMeasure μ]
    (a b : ℕ) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    ∫ v in (0 : ℝ)..c, (∫ u in Set.Icc (0 : ℝ) v, (v - u) ^ a ∂μ) * (1 - v) ^ b =
      ∫ u in Set.Icc (0 : ℝ) c, (∫ v in u..c, (v - u) ^ a * (1 - v) ^ b) ∂μ := by
  rw [intervalIntegral.integral_of_le hc0]
  have hs1 : ∫ v in Set.Ioc (0 : ℝ) c,
      (∫ u in Set.Icc (0 : ℝ) v, (v - u) ^ a ∂μ) * (1 - v) ^ b =
      ∫ v in Set.Ioc (0 : ℝ) c, ∫ u in Set.Icc (0 : ℝ) c,
        (if u ≤ v then (v - u) ^ a * (1 - v) ^ b else 0) ∂μ := by
    refine setIntegral_congr_fun measurableSet_Ioc fun v hv ↦ ?_
    rw [← integral_mul_const, ← integral_indicator measurableSet_Icc,
      ← integral_indicator measurableSet_Icc]
    refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
    by_cases hu0 : 0 ≤ u <;> by_cases huv : u ≤ v <;> by_cases huc : u ≤ c
    · simp [hu0, huv, huc]
    · exact absurd (huv.trans hv.2) huc
    all_goals simp [hu0, huv, huc]
  rw [hs1]
  let f : ℝ × ℝ → ℝ := fun p ↦ if p.2 ≤ p.1 then (p.1 - p.2) ^ a * (1 - p.1) ^ b else 0
  have hf_int : IntegrableOn f (Set.Ioc (0 : ℝ) c ×ˢ Set.Icc (0 : ℝ) c)
      ((volume : Measure ℝ).prod μ) := by
    have hf_meas : Measurable f :=
      Measurable.ite (measurableSet_le measurable_snd measurable_fst)
        (((measurable_fst.sub measurable_snd).pow_const _).mul
          ((measurable_const.sub measurable_fst).pow_const _)) measurable_const
    have hfin_prod : ((volume : Measure ℝ).prod μ)
        (Set.Ioc (0 : ℝ) c ×ˢ Set.Icc (0 : ℝ) c) < ∞ := by
      rw [Measure.prod_prod]
      exact ENNReal.mul_lt_top (by simp [Real.volume_Ioc]) (measure_lt_top _ _)
    refine IntegrableOn.of_bound hfin_prod hf_meas.aestronglyMeasurable 1 ?_
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Icc)] with p hp
    rcases hp with ⟨⟨hp10, hp1c⟩, ⟨hp20, _⟩⟩
    dsimp only [f]
    split_ifs with h21
    · have hsub1 : 0 ≤ p.1 - p.2 := sub_nonneg.mpr h21
      have h1p1 : 0 ≤ 1 - p.1 := sub_nonneg.mpr (hp1c.trans hc1)
      rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg hsub1 _) (pow_nonneg h1p1 _))]
      exact (mul_le_mul (pow_le_one₀ hsub1 (by linarith)) (pow_le_one₀ h1p1 (by linarith))
        (pow_nonneg h1p1 _) zero_le_one).trans_eq (mul_one 1)
    · simp
  have hf_swap : ∫ x in Set.Ioc (0 : ℝ) c, ∫ y in Set.Icc (0 : ℝ) c, f (x, y) ∂μ =
      ∫ y in Set.Icc (0 : ℝ) c, ∫ x in Set.Ioc (0 : ℝ) c, f (x, y) ∂volume ∂μ := by
    have h2 : ∫ z in Set.Ioc (0 : ℝ) c ×ˢ Set.Icc (0 : ℝ) c, f z ∂((volume : Measure ℝ).prod μ) =
        ∫ y in Set.Icc (0 : ℝ) c, ∫ x in Set.Ioc (0 : ℝ) c, f (x, y) ∂volume ∂μ := by
      rw [← setIntegral_prod_swap (Set.Ioc (0 : ℝ) c) (Set.Icc (0 : ℝ) c) f]
      exact setIntegral_prod (fun z : ℝ × ℝ ↦ f z.swap) hf_int.swap
    exact (setIntegral_prod f hf_int).symm.trans h2
  rw [hf_swap]
  refine setIntegral_congr_fun measurableSet_Icc fun u hu ↦ ?_
  rw [intervalIntegral.integral_of_le hu.2, ← integral_indicator measurableSet_Ioc,
    ← integral_indicator measurableSet_Ioc]
  refine integral_congr_ae ?_
  have hne : ∀ᵐ x : ℝ ∂volume, x ≠ u := by
    rw [eventually_iff, ← compl_ofPred, mem_ae_iff, compl_compl]; simp
  filter_upwards [hne] with x hxu_ne
  by_cases hx0 : 0 < x <;> by_cases hxu : u < x <;> by_cases hxc : x ≤ c
  · simp [f, hxu.le, hx0, hxc, hxu]
  · simp [f, hxc]
  · simp [f, (lt_of_le_of_ne (not_lt.mp hxu) hxu_ne).not_ge, hxu, hx0, hxc]
  · simp [f, hxc]
  · exact absurd (hu.1.trans_lt hxu) hx0
  all_goals simp [f, hx0, hxu, hxc]

private lemma intervalIntegrable_setIntegral_sub_pow_mul (μ : Measure ℝ) [IsFiniteMeasure μ]
    (a b : ℕ) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    IntervalIntegrable (fun v : ℝ ↦
      (∫ u in Set.Icc (0 : ℝ) v, (v - u) ^ a ∂μ) * (1 - v) ^ b) volume 0 c := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hc0]
  have hsm : StronglyMeasurable fun v : ℝ ↦
      (∫ u in Set.Icc (0 : ℝ) v, (v - u) ^ a ∂μ) * (1 - v) ^ b :=
    (stronglyMeasurable_setIntegral_sub_pow μ a).mul
      ((continuous_const.sub continuous_id).pow b).measurable.stronglyMeasurable
  refine IntegrableOn.of_bound (by simp [Real.volume_Ioc]) hsm.aestronglyMeasurable
    (μ.real (Set.Icc 0 1)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
  have hv1 : v ≤ 1 := hv.2.trans hc1
  have hint_le : ∫ u in Set.Icc (0 : ℝ) v, (v - u) ^ a ∂μ ≤ μ.real (Set.Icc 0 1) := by
    calc ∫ u in Set.Icc (0 : ℝ) v, (v - u) ^ a ∂μ
        ≤ ∫ _ in Set.Icc (0 : ℝ) v, (1 : ℝ) ∂μ :=
          setIntegral_mono_on (integrableOn_sub_pow_Icc μ a v)
            (integrableOn_const (hs := measure_ne_top _ _)) measurableSet_Icc
            fun u hu ↦ pow_le_one₀ (sub_nonneg.mpr hu.2) (by linarith [hu.1, hv1])
      _ = μ.real (Set.Icc 0 v) := by
          simp only [integral_const, MeasurableSet.univ, measureReal_restrict_apply,
            subset_univ, inf_of_le_right, smul_eq_mul, mul_one]
      _ ≤ μ.real (Set.Icc 0 1) :=
          measureReal_mono (Set.Icc_subset_Icc_right hv1) (measure_ne_top _ _)
  have hpos_int : 0 ≤ ∫ u in Set.Icc (0 : ℝ) v, (v - u) ^ a ∂μ :=
    setIntegral_nonneg measurableSet_Icc fun u hu ↦ pow_nonneg (sub_nonneg.mpr hu.2) _
  have h1v : 0 ≤ 1 - v := sub_nonneg.mpr hv1
  rw [Real.norm_of_nonneg (mul_nonneg hpos_int (pow_nonneg h1v _))]
  simpa only [mul_one] using mul_le_mul hint_le (pow_le_one₀ h1v (by linarith [hv.1]))
    (pow_nonneg h1v _) measureReal_nonneg

private lemma integral_sub_pow_mul_one_sub_pow_affine (a b : ℕ) {u : ℝ} (c : ℝ) (hu1 : u < 1) :
    ∫ v in u..c, (v - u) ^ a * (1 - v) ^ b =
      (1 - u) ^ (a + b + 1) *
        ∫ t in (0 : ℝ)..((c - u) / (1 - u)), t ^ a * (1 - t) ^ b := by
  have h1u_pos : 0 < 1 - u := sub_pos.mpr hu1
  let t₀ : ℝ := (c - u) / (1 - u)
  have hsub1 : c - u = (1 - u) * t₀ := (mul_div_cancel₀ (c - u) h1u_pos.ne').symm
  have hcomp := intervalIntegral.integral_comp_mul_add
    (fun v : ℝ ↦ (v - u) ^ a * (1 - v) ^ b) h1u_pos.ne' u (a := (0 : ℝ)) (b := t₀)
  have hfn : (fun t : ℝ ↦ (((1 - u) * t + u) - u) ^ a * (1 - ((1 - u) * t + u)) ^ b) =
      fun t : ℝ ↦ (1 - u) ^ (a + b) * (t ^ a * (1 - t) ^ b) := by
    ext t
    rw [show (1 - u) * t + u - u = (1 - u) * t by ring,
      show 1 - ((1 - u) * t + u) = (1 - u) * (1 - t) by ring, mul_pow, mul_pow]
    calc (1 - u) ^ a * t ^ a * ((1 - u) ^ b * (1 - t) ^ b)
        = ((1 - u) ^ a * (1 - u) ^ b) * (t ^ a * (1 - t) ^ b) := by ring
      _ = (1 - u) ^ (a + b) * (t ^ a * (1 - t) ^ b) := by rw [← pow_add]
  have h1 : ∫ t in (0 : ℝ)..t₀,
      (((1 - u) * t + u) - u) ^ a * (1 - ((1 - u) * t + u)) ^ b =
      (1 - u) ^ (a + b) * ∫ t in (0 : ℝ)..t₀, t ^ a * (1 - t) ^ b := by
    rw [hfn, intervalIntegral.integral_const_mul]
  have h2 : ∫ t in (0 : ℝ)..t₀,
      (((1 - u) * t + u) - u) ^ a * (1 - ((1 - u) * t + u)) ^ b =
      (1 - u)⁻¹ * ∫ v in u..c, (v - u) ^ a * (1 - v) ^ b := by
    have hend : (1 - u) * t₀ + u = c := by rw [← hsub1]; ring
    simpa [smul_eq_mul, mul_zero, zero_add, hend] using hcomp
  have h3' : ∫ v in u..c, (v - u) ^ a * (1 - v) ^ b =
      (1 - u) * ((1 - u) ^ (a + b) * ∫ t in (0 : ℝ)..t₀, t ^ a * (1 - t) ^ b) := by
    simpa only [← mul_assoc, mul_inv_cancel₀ h1u_pos.ne', one_mul] using
      congrArg (fun x : ℝ ↦ (1 - u) * x) (h2.symm.trans h1)
  rw [h3', pow_succ']; ring

private lemma integral_one_sub_pow_of_measure_sub {d j : ℕ} {μ : Fin (d + 1) → Measure ℝ}
    (hfin : ∀ k : Fin (d + 1), IsFiniteMeasure (μ k))
    (hmom : ∀ m ≥ d,
      (∑ k : Fin (d + 1), (m.choose k.val : ℝ) *
        ∫ u in Set.Icc (0 : ℝ) 1, (1 - u) ^ (m - k.val) ∂(μ k)) = 1) :
    let H : ℝ → ℝ := fun v ↦ ∑ k : Fin (d + 1),
      (d.choose k.val : ℝ) * ∫ u in Set.Icc (0 : ℝ) v, (v - u) ^ (d - k.val) ∂(μ k)
    ∫ v in (0 : ℝ)..1, (H v - v ^ d) * (1 - v) ^ j = 0 := by
  intro H
  have hjne : ((j + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j)
  have hcne : (((d + j + 1).choose d : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega : d ≤ d + j + 1)).ne'
  have hterm_int : ∀ k : Fin (d + 1),
      IntervalIntegrable (fun v ↦ (d.choose k.val : ℝ) *
        ((∫ u in Set.Icc (0 : ℝ) v, (v - u) ^ (d - k.val) ∂(μ k)) * (1 - v) ^ j)) volume 0 1 :=
    fun k ↦ have _ := hfin k
      (intervalIntegrable_setIntegral_sub_pow_mul (μ k) (d -
        k.val) j zero_le_one le_rfl).const_mul _
  have hH_fun : (fun v : ℝ ↦ H v * (1 - v) ^ j) =
      fun v : ℝ ↦ ∑ k : Fin (d + 1), (d.choose k.val : ℝ) *
        ((∫ u in Set.Icc (0 : ℝ) v, (v - u) ^ (d - k.val) ∂(μ k)) * (1 - v) ^ j) := by
    ext v; simp only [H, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hH_int : ∫ v in (0 : ℝ)..1, H v * (1 - v) ^ j =
      (1 : ℝ) / (((j + 1 : ℕ) : ℝ) * (((d + j + 1).choose d : ℕ) : ℝ)) := by
    rw [hH_fun, intervalIntegral.integral_finsetSum (fun k _ ↦ hterm_int k)]
    have hsum_eq : ∑ k : Fin (d + 1),
        ∫ v in (0 : ℝ)..1, (d.choose k.val : ℝ) *
          ((∫ u in Set.Icc (0 : ℝ) v, (v - u) ^ (d - k.val) ∂(μ k)) * (1 - v) ^ j) =
        (1 : ℝ) / (((j + 1 : ℕ) : ℝ) * (((d + j + 1).choose d : ℕ) : ℝ)) *
          ∑ k : Fin (d + 1), ((d + j + 1).choose k.val : ℝ) *
            ∫ u in Set.Icc (0 : ℝ) 1, (1 - u) ^ (d + j + 1 - k.val) ∂(μ k) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have _ := hfin k
      rw [intervalIntegral.integral_const_mul,
        fubini_setIntegral_sub_pow (μ k) (d - k.val) j zero_le_one le_rfl]
      have hinner : ∫ u in Set.Icc (0 : ℝ) 1,
          (∫ v in u..1, (v - u) ^ (d - k.val) * (1 - v) ^ j) ∂(μ k) =
          ((Nat.factorial (d - k.val) * Nat.factorial j : ℕ) : ℝ) /
            ((Nat.factorial (d + j + 1 - k.val) : ℕ) : ℝ) *
            ∫ u in Set.Icc (0 : ℝ) 1, (1 - u) ^ (d + j + 1 - k.val) ∂(μ k) := by
        rw [← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Icc fun u hu ↦ ?_
        by_cases hu1 : u = 1
        · subst hu1; simp [zero_pow (by omega : d + j + 1 - k.val ≠ 0)]
        · have haff := integral_sub_pow_mul_one_sub_pow_affine (d - k.val) j 1
            (lt_of_le_of_ne hu.2 hu1)
          rw [div_self (sub_ne_zero.mpr (ne_comm.mpr hu1)),
            intervalIntegral_pow_mul_one_sub_pow (d - k.val) j] at haff
          rw [haff, show d - k.val + j + 1 = d + j + 1 - k.val by omega]; ring
      rw [hinner]
      have hk_le : k.val ≤ d := Nat.lt_succ_iff.mp k.isLt
      have hchoose_id : (d.choose k.val : ℝ) *
          (((Nat.factorial (d - k.val) * Nat.factorial j : ℕ) : ℝ) /
            ((Nat.factorial (d + j + 1 - k.val) : ℕ) : ℝ)) =
          (1 : ℝ) / (((j + 1 : ℕ) : ℝ) * (((d + j + 1).choose d : ℕ) : ℝ)) *
            ((d + j + 1).choose k.val : ℝ) := by
        have hc1 : (d.choose k.val : ℝ) * (Nat.factorial k.val : ℝ) *
            (Nat.factorial (d - k.val) : ℝ) = (Nat.factorial d : ℝ) := by
          exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk_le
        have hc2 : (((d + j + 1).choose d : ℕ) : ℝ) * (Nat.factorial d : ℝ) *
            (Nat.factorial (j + 1) : ℝ) = (Nat.factorial (d + j + 1) : ℝ) := by
          have h := Nat.choose_mul_factorial_mul_factorial (by omega : d ≤ d + j + 1)
          rw [show d + j + 1 - d = j + 1 by omega] at h; exact_mod_cast h
        have hc3 : (((d + j + 1).choose k.val : ℕ) : ℝ) * (Nat.factorial k.val : ℝ) *
            (Nat.factorial (d + j + 1 - k.val) : ℝ) = (Nat.factorial (d + j + 1) : ℝ) := by
          exact_mod_cast Nat.choose_mul_factorial_mul_factorial (by omega : k.val ≤ d + j + 1)
        have hfj : (Nat.factorial (j + 1) : ℝ) = ((j + 1 : ℕ) : ℝ) * (Nat.factorial j : ℝ) := by
          exact_mod_cast Nat.factorial_succ j
        have hf1 : (Nat.factorial k.val : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hf5 : (Nat.factorial (d + j + 1 - k.val) : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        field_simp [hjne, hcne, hf5]
        exact mul_right_cancel₀ hf1 (by
          calc (d.choose k.val : ℝ) * ((Nat.factorial (d - k.val) * Nat.factorial j : ℕ) : ℝ) *
                ((j + 1 : ℕ) : ℝ) * (((d + j + 1).choose d : ℕ) : ℝ) * (Nat.factorial k.val : ℝ)
              = ((d.choose k.val : ℝ) * (Nat.factorial k.val : ℝ) * (Nat.factorial (d -
                k.val) : ℝ)) *
                  (((d + j + 1).choose d : ℕ) : ℝ) *
                  (((j + 1 : ℕ) : ℝ) * (Nat.factorial j : ℝ)) := by push_cast; ring
            _ = (((d + j + 1).choose d : ℕ) : ℝ) * (Nat.factorial d : ℝ) *
                  (Nat.factorial (j + 1) : ℝ) := by rw [hc1, hfj]; ring
            _ = (Nat.factorial (d + j + 1 - k.val) : ℝ) * ((d + j + 1).choose k.val : ℝ) *
                  (Nat.factorial k.val : ℝ) := by rw [hc2, ← hc3]; ring)
      calc (d.choose k.val : ℝ) * (((Nat.factorial (d - k.val) * Nat.factorial j : ℕ) : ℝ) /
              ((Nat.factorial (d + j + 1 - k.val) : ℕ) : ℝ) *
              ∫ u in Set.Icc (0 : ℝ) 1, (1 - u) ^ (d + j + 1 - k.val) ∂(μ k))
          = (1 / (((j + 1 : ℕ) : ℝ) * (((d + j + 1).choose d : ℕ) : ℝ)) *
              ((d + j + 1).choose k.val : ℝ)) *
              ∫ u in Set.Icc (0 : ℝ) 1, (1 - u) ^ (d + j + 1 - k.val) ∂(μ k) := by
            rw [← mul_assoc, hchoose_id]
        _ = _ := by ring
    rw [hsum_eq, hmom (d + j + 1) (by omega), mul_one]
  have hvd_int : ∫ v in (0 : ℝ)..1, v ^ d * (1 - v) ^ j =
      (1 : ℝ) / (((j + 1 : ℕ) : ℝ) * (((d + j + 1).choose d : ℕ) : ℝ)) := by
    rw [intervalIntegral_pow_mul_one_sub_pow d j]
    have hc2 : (((d + j + 1).choose d : ℕ) : ℝ) * (Nat.factorial d : ℝ) *
        (Nat.factorial (j + 1) : ℝ) = (Nat.factorial (d + j + 1) : ℝ) := by
      have h := Nat.choose_mul_factorial_mul_factorial (by omega : d ≤ d + j + 1)
      rw [show d + j + 1 - d = j + 1 by omega] at h; exact_mod_cast h
    have hfj : (Nat.factorial (j + 1) : ℝ) = ((j + 1 : ℕ) : ℝ) * (Nat.factorial j : ℝ) := by
      exact_mod_cast Nat.factorial_succ j
    have hf3 : (Nat.factorial (d + j + 1) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp [hjne, hcne, hf3]
    calc ((Nat.factorial d * Nat.factorial j : ℕ) : ℝ) *
          ((j + 1 : ℕ) : ℝ) * (((d + j + 1).choose d : ℕ) : ℝ)
        = (((d + j + 1).choose d : ℕ) : ℝ) * (Nat.factorial d : ℝ) *
            (((j + 1 : ℕ) : ℝ) * (Nat.factorial j : ℝ)) := by push_cast; ring
      _ = (Nat.factorial (d + j + 1) : ℝ) := by rw [← hfj, hc2]
  have h1 : IntervalIntegrable (fun v ↦ H v * (1 - v) ^ j) volume 0 1 := by
    have hfn : (fun v ↦ H v * (1 - v) ^ j) =
        ∑ k : Fin (d + 1), fun v ↦ (d.choose k.val : ℝ) *
          ((∫ u in Set.Icc (0 : ℝ) v, (v - u) ^ (d - k.val) ∂(μ k)) * (1 - v) ^ j) := by
      ext v; simp [H, Finset.sum_mul, mul_assoc]
    rw [hfn]; exact IntervalIntegrable.sum Finset.univ fun k _ ↦ hterm_int k
  have h2 : IntervalIntegrable (fun v ↦ v ^ d * (1 - v) ^ j) volume 0 1 :=
    ((continuous_pow d).mul ((continuous_const.sub continuous_id).pow j)).intervalIntegrable 0 1
  have hsub : (fun v ↦ (H v - v ^ d) * (1 - v) ^ j) =
      fun v ↦ H v * (1 - v) ^ j - v ^ d * (1 - v) ^ j := funext fun _ ↦ by ring
  rw [hsub, intervalIntegral.integral_sub h1 h2, hH_int, hvd_int, sub_self]

private lemma tendsto_right_sub_pow_integral (μ : Measure ℝ) [IsFiniteMeasure μ] (n : ℕ)
    (v₀ : ℝ) :
    Tendsto (fun v : ℝ ↦ ∫ u in Set.Icc (0 : ℝ) v, (v - u) ^ n ∂μ) (𝓝[≥] v₀)
      (𝓝 (∫ u in Set.Icc (0 : ℝ) v₀, (v₀ - u) ^ n ∂μ)) := by
  have h1 : ∀ v : ℝ, ∫ u in Set.Icc (0 : ℝ) v, (v - u) ^ n ∂μ =
      ∫ u : ℝ, (if u ∈ Set.Icc (0 : ℝ) v then (v - u) ^ n else 0) ∂μ := fun v ↦ by
    rw [← integral_indicator measurableSet_Icc]
    exact integral_congr_ae (ae_of_all _ fun _ ↦ by simp [Set.indicator_apply])
  simp_rw [h1]
  refine tendsto_integral_filter_of_dominated_convergence (F := fun v u ↦
      if u ∈ Set.Icc (0 : ℝ) v then (v - u) ^ n else 0)
    (f := fun u ↦ if u ∈ Set.Icc (0 : ℝ) v₀ then (v₀ - u) ^ n else 0)
    (l := 𝓝[≥] v₀) (μ := μ) (fun _ ↦ (|v₀| + 1) ^ n) ?_ ?_ (integrable_const _) ?_
  · exact Eventually.of_forall fun _ ↦
      (Measurable.ite measurableSet_Icc ((measurable_const.sub measurable_id).pow_const n)
        measurable_const).aestronglyMeasurable
  · filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds v₀ zero_lt_one)] with v hv
    filter_upwards with u
    have hv_abs : |v| ≤ |v₀| + 1 := by
      rw [Metric.mem_ball, Real.dist_eq] at hv; linarith [abs_sub_abs_le_abs_sub v v₀]
    split_ifs with hu
    · rw [Real.norm_of_nonneg (pow_nonneg (sub_nonneg.mpr hu.2) n)]
      exact pow_le_pow_left₀ (sub_nonneg.mpr hu.2)
        ((sub_le_self v hu.1).trans ((le_abs_self v).trans hv_abs)) n
    · rw [norm_zero]; exact pow_nonneg (by positivity) n
  · filter_upwards with u
    by_cases hu0 : 0 ≤ u
    · rcases lt_trichotomy u v₀ with huv | rfl | huv
      · simp only [show u ∈ Set.Icc (0 : ℝ) v₀ from ⟨hu0, huv.le⟩, ↓reduceIte]
        exact (((continuous_id.sub continuous_const).pow n).continuousAt.mono_left
          nhdsWithin_le_nhds).congr'
          (by filter_upwards [self_mem_nhdsWithin] with v (hv : v₀ ≤ v)
              simp [Set.mem_Icc, hu0, huv.le.trans hv])
      · simp only [show u ∈ Set.Icc (0 : ℝ) u from ⟨hu0, le_rfl⟩, ↓reduceIte]
        exact (((continuous_id.sub continuous_const).pow n).continuousAt.mono_left
          nhdsWithin_le_nhds).congr'
          (by filter_upwards [self_mem_nhdsWithin] with v (hv : u ≤ v)
              simp [Set.mem_Icc, hu0, hv])
      · simp only [show u ∉ Set.Icc (0 : ℝ) v₀ from fun h ↦ huv.not_ge h.2, ↓reduceIte]
        exact tendsto_const_nhds.congr'
          (by filter_upwards [nhdsWithin_le_nhds (isOpen_Iio.mem_nhds huv)] with v hv
              simp [Set.mem_Icc, not_le.mpr hv])
    · simp only [show ∀ v, u ∉ Set.Icc (0 : ℝ) v from fun _ h ↦ hu0 h.1, ↓reduceIte,
        tendsto_const_nhds]

private lemma eq_pow_of_integral_one_sub_pow_eq_zero {d : ℕ} {μ : Fin (d + 1) → Measure ℝ}
    (hfin : ∀ k : Fin (d + 1), IsFiniteMeasure (μ k))
    (hmom : ∀ m ≥ d,
      (∑ k : Fin (d + 1), (m.choose k.val : ℝ) *
        ∫ u in Set.Icc (0 : ℝ) 1, (1 - u) ^ (m - k.val) ∂(μ k)) = 1)
    {v : ℝ} (hv : v ∈ Set.Ico (0 : ℝ) 1) :
    (∑ k : Fin (d + 1),
      (d.choose k.val : ℝ) * ∫ u in Set.Icc (0 : ℝ) v, (v - u) ^ (d - k.val) ∂(μ k)) = v ^ d := by
  let H : ℝ → ℝ := fun t ↦ ∑ k : Fin (d + 1),
    (d.choose k.val : ℝ) * ∫ u in Set.Icc (0 : ℝ) t, (t - u) ^ (d - k.val) ∂(μ k)
  let C : ℝ := ∑ k : Fin (d + 1), (d.choose k.val : ℝ) * (μ k).real (Set.Icc 0 1)
  have hC : ∀ t ∈ Set.Icc (0 : ℝ) 1, |H t| ≤ C := fun t ht ↦ by
    have hH_nonneg : 0 ≤ H t := Finset.sum_nonneg fun k _ ↦ mul_nonneg (Nat.cast_nonneg _)
      (setIntegral_nonneg measurableSet_Icc fun u hu ↦ pow_nonneg (sub_nonneg.mpr hu.2) _)
    rw [abs_of_nonneg hH_nonneg]
    refine Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    have _ := hfin k
    calc ∫ u in Set.Icc (0 : ℝ) t, (t - u) ^ (d - k.val) ∂(μ k)
        ≤ ∫ _ in Set.Icc (0 : ℝ) t, (1 : ℝ) ∂(μ k) :=
          setIntegral_mono_on (integrableOn_sub_pow_Icc (μ k) (d - k.val) t)
            (integrableOn_const (hs := measure_ne_top _ _)) measurableSet_Icc
            fun u hu ↦ pow_le_one₀ (sub_nonneg.mpr hu.2) (by linarith [hu.1, ht.2])
      _ = (μ k).real (Set.Icc 0 t) := by
          simp only [integral_const, MeasurableSet.univ, measureReal_restrict_apply,
            subset_univ, inf_of_le_right, smul_eq_mul, mul_one]
      _ ≤ (μ k).real (Set.Icc 0 1) :=
          measureReal_mono (Set.Icc_subset_Icc_right ht.2) (measure_ne_top _ _)
  have hH_meas : StronglyMeasurable H := by
    have hfun : H = ∑ k : Fin (d + 1), fun t ↦
        (d.choose k.val : ℝ) * ∫ u in Set.Icc (0 : ℝ) t, (t - u) ^ (d - k.val) ∂(μ k) := by
      ext t; simp [H]
    rw [hfun]
    exact Finset.stronglyMeasurable_sum Finset.univ fun k _ ↦
      (stronglyMeasurable_setIntegral_sub_pow (μ k) (d - k.val)).const_mul _
  have hint_diff : IntervalIntegrable (fun t ↦ H t - t ^ d) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    refine IntegrableOn.of_bound (by simp [Real.volume_Ioc])
      (hH_meas.sub (continuous_pow d).measurable.stronglyMeasurable).aestronglyMeasurable
      (C + 1) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have ht_icc : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2⟩
    refine (norm_sub_le _ _).trans ?_
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (pow_nonneg ht_icc.1 _)]
    exact add_le_add (hC t ht_icc) (pow_le_one₀ ht_icc.1 ht_icc.2)
  have hpoly : ∀ p : ℝ[X], ∫ t in (0 : ℝ)..1, (H t - t ^ d) * p.eval t = 0 := fun p ↦ by
    let q : ℝ[X] := p.comp (1 - Polynomial.X)
    have hp_eq : (fun t : ℝ ↦ (H t - t ^ d) * p.eval t) =
        fun t : ℝ ↦ ∑ i ∈ q.support, q.coeff i * ((H t - t ^ d) * (1 - t) ^ i) := by
      ext t
      have hq : q.eval (1 - t) = p.eval t := by simp [q, Polynomial.eval_comp]
      rw [← hq, Polynomial.eval_eq_sum]; simp only [Polynomial.sum_def, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hp_eq, intervalIntegral.integral_finsetSum]
    · exact Finset.sum_eq_zero fun i _ ↦ by
        rw [intervalIntegral.integral_const_mul,
          integral_one_sub_pow_of_measure_sub hfin hmom, mul_zero]
    · exact fun i _ ↦ (hint_diff.mul_continuousOn
        (((continuous_const.sub continuous_id).pow i).continuousOn)).const_mul _
  have hcont_test : ∀ f : ℝ → ℝ, ContinuousOn f (Set.Icc 0 1) →
      ∫ t in (0 : ℝ)..1, (H t - t ^ d) * f t = 0 := fun f hf ↦ by
    by_contra hne
    set δ : ℝ := |∫ t in (0 : ℝ)..1, (H t - t ^ d) * f t|
    have hδ : 0 < δ := abs_pos.mpr hne
    have hMpos : 0 < C + 1 := by linarith [abs_nonneg (H 0), hC 0 ⟨le_rfl, zero_le_one⟩]
    obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn 0 1 f hf (δ / (2 * (C + 1)))
      (by positivity)
    have hint_f := hint_diff.mul_continuousOn (by rwa [Set.uIcc_of_le zero_le_one])
    have hint_p := hint_diff.mul_continuousOn p.continuous.continuousOn
    have hsub_eq : ∫ t in (0 : ℝ)..1, (H t - t ^ d) * f t =
        ∫ t in (0 : ℝ)..1, (H t - t ^ d) * (f t - p.eval t) := by
      have hfn : (fun t ↦ (H t - t ^ d) * (f t - p.eval t)) =
          fun t ↦ (H t - t ^ d) * f t - (H t - t ^ d) * p.eval t := funext fun _ ↦ by ring
      rw [hfn, intervalIntegral.integral_sub hint_f hint_p, hpoly p, sub_zero]
    have hnorm_le : |∫ t in (0 : ℝ)..1, (H t - t ^ d) * (f t - p.eval t)| ≤
        ∫ _ in (0 : ℝ)..1, δ / 2 := by
      rw [← Real.norm_eq_abs, intervalIntegral.integral_of_le zero_le_one,
        intervalIntegral.integral_of_le zero_le_one]
      refine (norm_integral_le_integral_norm _).trans ?_
      have hint_sub : IntegrableOn (fun t ↦ (H t - t ^ d) * (f t - p.eval t))
          (Set.Ioc 0 1) volume :=
        (hint_f.sub hint_p).1.congr_fun (fun _ _ ↦ by ring) measurableSet_Ioc
      refine setIntegral_mono_on hint_sub.norm (integrableOn_const (hs := by simp))
        measurableSet_Ioc fun t ht ↦ ?_
      have ht_icc : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2⟩
      have h1 : |H t - t ^ d| ≤ C + 1 := (abs_sub _ _).trans (by
        rw [abs_of_nonneg (pow_nonneg ht_icc.1 _)]
        exact add_le_add (hC t ht_icc) (pow_le_one₀ ht_icc.1 ht_icc.2))
      have h2 : |f t - p.eval t| ≤ δ / (2 * (C + 1)) := by
        rw [abs_sub_comm]; exact (hp t ht_icc).le
      rw [Real.norm_eq_abs, abs_mul]
      exact (mul_le_mul h1 h2 (abs_nonneg _) hMpos.le).trans_eq (by field_simp [hMpos.ne'])
    linarith [show δ ≤ δ / 2 from by
      calc δ = |∫ t in (0 : ℝ)..1, (H t - t ^ d) * (f t - p.eval t)| := by rw [← hsub_eq]
        _ ≤ ∫ _ in (0 : ℝ)..1, δ / 2 := hnorm_le
        _ = δ / 2 := by simp]
  have hdiff_right : ContinuousWithinAt (fun t ↦ H t - t ^ d) (Set.Ici v) v :=
    (tendsto_finsetSum Finset.univ fun k _ ↦
      tendsto_const_nhds.mul (tendsto_right_sub_pow_integral (μ k) (d - k.val) v)).sub
      ((continuous_pow d).continuousAt.mono_left nhdsWithin_le_nhds)
  have hinterval_zero : ∀ {r : ℝ} (hvr : v < r) (hr1 : r ≤ 1),
      ∫ t in v..r, (H t - t ^ d) * max 0 ((t - v) * (r - t)) = 0 := by
    intro r hvr hr1
    let f : ℝ → ℝ := fun t ↦ max 0 ((t - v) * (r - t))
    have hf_cont : Continuous f :=
      continuous_const.max ((continuous_id.sub continuous_const).mul
        (continuous_const.sub continuous_id))
    have hf_zero : ∀ t, t ∉ Set.Ioo v r → f t = 0 := fun t ht ↦ by
      simp only [Set.mem_Ioo, not_and, not_lt] at ht
      rcases le_or_gt t v with htv | htv
      · exact max_eq_left (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr htv) (by linarith))
      · exact max_eq_left (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr htv.le)
          (sub_nonpos.mpr (ht htv)))
    have h01 := hcont_test f hf_cont.continuousOn
    rw [intervalIntegral.integral_of_le zero_le_one, ← integral_indicator measurableSet_Ioc] at h01
    rw [intervalIntegral.integral_of_le hvr.le, ← integral_indicator measurableSet_Ioc]
    refine Eq.trans ?_ h01
    refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
    by_cases htv : t ∈ Set.Ioc v r
    · rw [Set.indicator_of_mem htv, Set.indicator_of_mem
        (show t ∈ Set.Ioc (0 : ℝ) 1 from ⟨hv.1.trans_lt htv.1, htv.2.trans hr1⟩)]
    · rw [Set.indicator_of_notMem htv]
      by_cases ht01 : t ∈ Set.Ioc (0 : ℝ) 1
      · rw [Set.indicator_of_mem ht01, hf_zero t fun h ↦ htv (Set.Ioo_subset_Ioc_self h), mul_zero]
      · rw [Set.indicator_of_notMem ht01]
  have hcontra_of_pos : ∀ {g_fn : ℝ → ℝ} (hg_int : IntervalIntegrable g_fn volume 0 1)
      (hmem : {t | 0 < g_fn t} ∩ Set.Iio 1 ∈ 𝓝[≥] v)
      (hzero_int : ∀ {r : ℝ}, v < r → r ≤ 1 →
        ∫ t in v..r, g_fn t * max 0 ((t - v) * (r - t)) = 0), False := by
    intro g_fn hg_int hmem hzero_int
    obtain ⟨u, hvu, hu_sub⟩ := (nhdsGE_basis v).mem_iff.mp hmem
    let r : ℝ := min u 1
    have hvr : v < r := lt_min hvu hv.2
    have hr1 : r ≤ 1 := min_le_right _ _
    let f : ℝ → ℝ := fun t ↦ max 0 ((t - v) * (r - t))
    have hf_cont : Continuous f :=
      continuous_const.max ((continuous_id.sub continuous_const).mul
        (continuous_const.sub continuous_id))
    have hint_vr : IntervalIntegrable (fun t ↦ g_fn t * f t) volume v r := by
      refine (hg_int.mul_continuousOn hf_cont.continuousOn).mono_set fun x hx ↦ ?_
      rw [Set.uIcc_of_le hvr.le] at hx; rw [Set.uIcc_of_le zero_le_one]
      exact ⟨hv.1.trans hx.1, hx.2.trans hr1⟩
    have hstrict : 0 < ∫ t in v..r, g_fn t * f t := by
      rw [intervalIntegral.integral_pos_iff_support_of_nonneg_ae' ?_ hint_vr]
      · refine ⟨hvr, ((Measure.measure_Ioo_pos _).mpr hvr).trans_le (measure_mono fun t ht ↦ ?_)⟩
        have hf_pos : 0 < f t := lt_max_of_lt_right (mul_pos (sub_pos.mpr ht.1) (sub_pos.mpr ht.2))
        exact ⟨Function.mem_support.mpr
          (mul_pos (hu_sub ⟨ht.1.le, ht.2.trans_le (min_le_left _ _)⟩).1 hf_pos).ne',
          Set.Ioo_subset_Ioc_self ht⟩
      · rw [EventuallyLE, Set.uIoc_of_le hvr.le, ae_restrict_iff' measurableSet_Ioc]
        refine Eventually.of_forall fun t ht ↦ ?_
        rcases eq_or_lt_of_le ht.2 with rfl | htr
        · simp [f]
        · exact mul_nonneg (hu_sub ⟨ht.1.le, htr.trans_le (min_le_left _ _)⟩).1.le
            (le_max_left _ _)
    exact (lt_irrefl 0) (hzero_int hvr hr1 ▸ hstrict)
  by_contra hne
  rcases ne_iff_lt_or_gt.mp hne with hlt | hgt
  · have hlt' : H v < v ^ d := hlt
    refine hcontra_of_pos (g_fn := fun t ↦ -(H t - t ^ d)) hint_diff.neg ?_ fun {r} hvr hr1 ↦ ?_
    · refine Filter.inter_mem ?_ (nhdsWithin_le_nhds (Iio_mem_nhds hv.2))
      have hev : ∀ᶠ t in 𝓝[≥] v, H t - t ^ d < (H v - v ^ d) / 2 :=
        hdiff_right (Iio_mem_nhds (by linarith))
      filter_upwards [hev] with t ht
      linarith
    · have hfn : (fun t ↦ -(H t - t ^ d) * max 0 ((t - v) * (r - t))) =
          fun t ↦ -((H t - t ^ d) * max 0 ((t - v) * (r - t))) := funext fun _ ↦ by ring
      change ∫ t in v..r, -(H t - t ^ d) * max 0 ((t - v) * (r - t)) = 0
      rw [hfn, intervalIntegral.integral_neg, hinterval_zero hvr hr1, neg_zero]
  · have hgt' : v ^ d < H v := hgt
    refine hcontra_of_pos (g_fn := fun t ↦ H t - t ^ d) hint_diff ?_
      fun {r} hvr hr1 ↦ hinterval_zero hvr hr1
    refine Filter.inter_mem ?_ (nhdsWithin_le_nhds (Iio_mem_nhds hv.2))
    have hev : ∀ᶠ t in 𝓝[≥] v, (H v - v ^ d) / 2 < H t - t ^ d :=
      hdiff_right (Ioi_mem_nhds (by linarith))
    filter_upwards [hev] with t ht
    linarith

private lemma phi_le_choose_div_choose {d N k : ℕ} (hk : k ≤ d) (hdN : d < N)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc (0 : ℝ) 1) :
    t₀ ^ (d - k) * (1 - t₀) ^ (N - d) +
        ((N - d : ℕ) : ℝ) * ∫ t in (0 : ℝ)..t₀, t ^ (d - k) * (1 - t) ^ (N - d - 1) ≤
      (N.choose k : ℝ) / ((N.choose d : ℝ) * (d.choose k : ℝ)) := by
  let φ : ℝ → ℝ := fun x ↦ x ^ (d - k) * (1 - x) ^ (N - d) +
    ((N - d : ℕ) : ℝ) * ∫ t in (0 : ℝ)..x, t ^ (d - k) * (1 - t) ^ (N - d - 1)
  have hcont_int : Continuous fun t : ℝ ↦ t ^ (d - k) * (1 - t) ^ (N - d - 1) :=
    (continuous_pow (d - k)).mul ((continuous_const.sub continuous_id).pow (N - d - 1))
  have hderiv : ∀ x : ℝ, HasDerivAt φ
      (((d - k : ℕ) : ℝ) * x ^ (d - k - 1) * (1 - x) ^ (N - d)) x := fun x ↦ by
    have hint_deriv : HasDerivAt
        (fun y : ℝ ↦ ∫ t in (0 : ℝ)..y, t ^ (d - k) * (1 - t) ^ (N - d - 1))
        (x ^ (d - k) * (1 - x) ^ (N - d - 1)) x :=
      intervalIntegral.integral_hasDerivAt_right (hcont_int.intervalIntegrable 0 x)
        (hcont_int.stronglyMeasurableAtFilter volume (𝓝 x)) hcont_int.continuousAt
    have hsub : HasDerivAt (fun y : ℝ ↦ 1 - y) (-1) x := by
      simpa using (hasDerivAt_id x).const_sub (1 : ℝ)
    have hpow2 : HasDerivAt (fun y : ℝ ↦ (1 - y) ^ (N - d))
        (((N - d : ℕ) : ℝ) * (1 - x) ^ (N - d - 1) * (-1)) x := hsub.pow (N - d)
    exact (((hasDerivAt_pow (d - k) x).mul hpow2).add
      (hint_deriv.const_mul ((N - d : ℕ) : ℝ))).congr_deriv (by ring)
  have hmono : MonotoneOn φ (Set.Icc (0 : ℝ) 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) ?_
      (fun x _ ↦ (hderiv x).differentiableAt.differentiableWithinAt) fun x hx ↦ ?_
    · refine ((continuous_pow (d - k)).mul
        ((continuous_const.sub continuous_id).pow (N - d))).continuousOn.add ?_
      exact continuousOn_const.mul
        (intervalIntegral.continuous_primitive
          (fun a b ↦ hcont_int.intervalIntegrable a b) 0).continuousOn
    · rw [(hderiv x).deriv]
      have hx_icc : x ∈ Set.Icc (0 : ℝ) 1 := interior_subset hx
      exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hx_icc.1 _))
        (pow_nonneg (sub_nonneg.mpr hx_icc.2) _)
  refine (hmono ht₀ ⟨zero_le_one, le_rfl⟩ ht₀.2).trans_eq ?_
  have h1_eq : φ 1 = ((N - d : ℕ) : ℝ) *
      ∫ t in (0 : ℝ)..1, t ^ (d - k) * (1 - t) ^ (N - d - 1) := by
    simp [φ, zero_pow (Nat.sub_pos_of_lt hdN).ne']
  rw [h1_eq, intervalIntegral_pow_mul_one_sub_pow (d - k) (N - d - 1),
    show d - k + (N - d - 1) + 1 = N - k by omega]
  have hNd_pos : ((N - d : ℕ) : ℝ) * (Nat.factorial (N - d - 1) : ℝ) =
      (Nat.factorial (N - d) : ℝ) := by
    have hsucc : N - d = (N - d - 1) + 1 := by omega
    have hfac := Nat.factorial_succ (N - d - 1); rw [← hsucc] at hfac; exact_mod_cast hfac.symm
  have hc1 : (d.choose k : ℝ) * (Nat.factorial k : ℝ) *
      (Nat.factorial (d - k) : ℝ) = (Nat.factorial d : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk
  have hc2 : (N.choose d : ℝ) * (Nat.factorial d : ℝ) *
      (Nat.factorial (N - d) : ℝ) = (Nat.factorial N : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hdN.le
  have hc3 : (N.choose k : ℝ) * (Nat.factorial k : ℝ) *
      (Nat.factorial (N - k) : ℝ) = (Nat.factorial N : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial (hk.trans hdN.le)
  have hcN_ne : (N.choose d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hdN.le).ne'
  have hcd_ne : (d.choose k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hk).ne'
  have hf1 : (Nat.factorial k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hf5 : (Nat.factorial (N - k) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  field_simp [hcN_ne, hcd_ne, hf5]
  exact mul_right_cancel₀ hf1 (by
    calc ((N - d : ℕ) : ℝ) * ((Nat.factorial (d - k) * Nat.factorial (N - d - 1) : ℕ) : ℝ) *
          (N.choose d : ℝ) * (d.choose k : ℝ) * (Nat.factorial k : ℝ)
        = ((d.choose k : ℝ) * (Nat.factorial k : ℝ) * (Nat.factorial (d - k) : ℝ)) *
            (N.choose d : ℝ) * (((N - d : ℕ) : ℝ) * (Nat.factorial (N - d - 1) : ℝ)) := by
          push_cast; ring
      _ = (Nat.factorial d : ℝ) * (N.choose d : ℝ) * (Nat.factorial (N - d) : ℝ) := by
          rw [hc1, hNd_pos]
      _ = (Nat.factorial N : ℝ) := by rw [← hc2]; ring
      _ = (Nat.factorial (N - k) : ℝ) * (N.choose k : ℝ) * (Nat.factorial k : ℝ) := by
          rw [← hc3]; ring)

/-- **Moment-uniqueness Beta-tail inequality**: if `μ : Fin (d + 1) → Measure ℝ` is a family of
finite measures satisfying the binomial-moment normalization
`∑ k, m.choose k * ∫ u in [0, 1], (1 - u)^(m - k) d(μ k) = 1` for every `m ≥ d`, then for all
`N ≥ d` and `ε ∈ [0, 1]`,
`1 - scenarioTailBound N d ε ≤ ∑ k, N.choose k * ∫ u in [0, ε], (1 - u)^(N - k) d(μ k)`. -/
theorem scenario_measure_tail_bound {d N : ℕ} (hdN : d ≤ N) {μ : Fin (d + 1) → Measure ℝ}
    (hfin : ∀ k : Fin (d + 1), IsFiniteMeasure (μ k))
    (hmom : ∀ m ≥ d,
      (∑ k : Fin (d + 1), (m.choose k.val : ℝ) *
        ∫ u in Set.Icc (0 : ℝ) 1, (1 - u) ^ (m - k.val) ∂(μ k)) = 1)
    {ε : ℝ} (hε : ε ∈ Set.Icc (0 : ℝ) 1) :
    1 - scenarioTailBound N d ε ≤
      ∑ k : Fin (d + 1), (N.choose k.val : ℝ) *
        ∫ u in Set.Icc (0 : ℝ) ε, (1 - u) ^ (N - k.val) ∂(μ k) := by
  by_cases hε1 : ε = 1
  · subst hε1; rw [scenarioTailBound_at_one hdN, sub_zero, hmom N hdN]
  have hε_lt : ε < 1 := lt_of_le_of_ne hε.2 hε1
  have hε_ico : ε ∈ Set.Ico (0 : ℝ) 1 := ⟨hε.1, hε_lt⟩
  cases d with
  | zero =>
    have _ := hfin 0
    rw [scenarioTailBound_zero_dim, sub_zero]
    have hH0 := eq_pow_of_integral_one_sub_pow_eq_zero hfin hmom (v := (0 : ℝ))
      ⟨le_rfl, zero_lt_one⟩
    rw [Fin.sum_univ_one] at hH0 ⊢
    simp only [Fin.val_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero,
      pow_zero] at hH0 ⊢
    have hsing : ∫ _ in Set.Icc (0 : ℝ) 0, (1 : ℝ) ∂(μ 0) =
        ∫ u in Set.Icc (0 : ℝ) 0, (1 - u) ^ N ∂(μ 0) :=
      setIntegral_congr_fun measurableSet_Icc fun u hu ↦ by
        rw [le_antisymm hu.2 hu.1, sub_zero, one_pow]
    have hmono : ∫ u in Set.Icc (0 : ℝ) 0, (1 - u) ^ N ∂(μ 0) ≤
        ∫ u in Set.Icc (0 : ℝ) ε, (1 - u) ^ N ∂(μ 0) := by
      refine setIntegral_mono_set
        (((continuous_const.sub continuous_id).pow N).continuousOn.integrableOn_compact
          isCompact_Icc) ?_ (Eventually.of_forall (Set.Icc_subset_Icc_right hε.1))
      filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
      exact pow_nonneg (sub_nonneg.mpr (hu.2.trans hε.2)) N
    linarith [hH0, hsing, hmono]
  | succ d' =>
    let d := d' + 1
    rcases eq_or_lt_of_le hdN with rfl | hdN_lt
    · have hHε := eq_pow_of_integral_one_sub_pow_eq_zero hfin hmom hε_ico
      have htail : 1 - scenarioTailBound d d ε = ε ^ d := by
        rw [← sum_binomPMF_eq_one d ε, scenarioTailBound_def]
        have hsplit := Finset.sum_range_add (fun i ↦ binomPMF d i ε) d 1
        rw [Finset.sum_range_one, binomPMF_def, Nat.choose_self, Nat.sub_self, pow_zero,
          Nat.cast_one, one_mul, mul_one] at hsplit
        linarith
      rw [htail, ← hHε]
      refine Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      have _ := hfin k
      exact setIntegral_mono_on (integrableOn_sub_pow_Icc (μ k) (d - k.val) ε)
        (((continuous_const.sub continuous_id).pow (d - k.val)).continuousOn.integrableOn_compact
          isCompact_Icc) measurableSet_Icc fun u hu ↦
        pow_le_pow_left₀ (sub_nonneg.mpr hu.2) (by linarith [hu.1, hε.2]) _
    · have hd1 : 1 ≤ d := Nat.succ_pos d'
      let H : ℝ → ℝ := fun v ↦ ∑ k : Fin (d + 1),
        (d.choose k.val : ℝ) * ∫ u in Set.Icc (0 : ℝ) v, (v - u) ^ (d - k.val) ∂(μ k)
      have hH_eq : ∀ v ∈ Set.Ico (0 : ℝ) 1, H v = v ^ d :=
        fun _ hv ↦ eq_pow_of_integral_one_sub_pow_eq_zero hfin hmom hv
      have htail_eq : 1 - scenarioTailBound N d ε =
          (N.choose d : ℝ) *
            (H ε * (1 - ε) ^ (N - d) +
              ((N - d : ℕ) : ℝ) * ∫ v in (0 : ℝ)..ε, H v * (1 - v) ^ (N - d - 1)) := by
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun v _ ↦ hasDerivAt_one_sub_scenarioTailBound hd1 hdN v)
          ((continuous_scenarioBetaDensity N d).intervalIntegrable 0 ε)
        rw [scenarioTailBound_at_zero hd1, sub_self, sub_zero] at hftc
        have huv := intervalIntegral.integral_mul_deriv_eq_deriv_mul
          (a := (0 : ℝ)) (b := ε)
          (u := fun v ↦ v ^ d) (u' := fun v ↦ (d : ℝ) * v ^ (d - 1))
          (v := fun v ↦ -(1 - v) ^ (N - d))
          (v' := fun v ↦ ((N - d : ℕ) : ℝ) * (1 - v) ^ (N - d - 1))
          (fun v _ ↦ hasDerivAt_pow d v)
          (fun v _ ↦ by
            have hsub : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) v := by
              simpa using (hasDerivAt_id v).const_sub (1 : ℝ)
            exact (hsub.pow (N - d)).neg.congr_deriv (by ring))
          ((continuous_const.mul (continuous_pow (d - 1))).intervalIntegrable 0 ε)
          ((continuous_const.mul ((continuous_const.sub continuous_id).pow
            (N - d - 1))).intervalIntegrable 0 ε)
        have hbeta : ∫ v in (0 : ℝ)..ε, scenarioBetaDensity N d v =
            (N.choose d : ℝ) * ∫ v in (0 : ℝ)..ε,
              ((d : ℝ) * v ^ (d - 1)) * (1 - v) ^ (N - d) := by
          have hfn : scenarioBetaDensity N d =
              fun v ↦ (N.choose d : ℝ) * (((d : ℝ) * v ^ (d - 1)) * (1 - v) ^ (N - d)) :=
            funext fun v ↦ by rw [scenarioBetaDensity_def]; ring
          rw [hfn, intervalIntegral.integral_const_mul]
        have hneg_l : ∫ v in (0 : ℝ)..ε, ((d : ℝ) * v ^ (d - 1)) * (-(1 - v) ^ (N - d)) =
            -∫ v in (0 : ℝ)..ε, ((d : ℝ) * v ^ (d - 1)) * (1 - v) ^ (N - d) := by
          simp_rw [mul_neg, intervalIntegral.integral_neg]
        have hconst_r : ∫ v in (0 : ℝ)..ε, v ^ d * (((N - d : ℕ) : ℝ) * (1 - v) ^ (N - d - 1)) =
            ((N - d : ℕ) : ℝ) * ∫ v in (0 : ℝ)..ε, v ^ d * (1 - v) ^ (N - d - 1) := by
          have hfn : (fun v : ℝ ↦ v ^ d * (((N - d : ℕ) : ℝ) * (1 - v) ^ (N - d - 1))) =
              fun v : ℝ ↦ ((N - d : ℕ) : ℝ) * (v ^ d * (1 - v) ^ (N - d - 1)) :=
            funext fun _ ↦ by ring
          rw [hfn, intervalIntegral.integral_const_mul]
        rw [zero_pow (Nat.succ_ne_zero d'), zero_mul, sub_zero, hneg_l, hconst_r] at huv
        have hint_H : ∫ v in (0 : ℝ)..ε, H v * (1 - v) ^ (N - d - 1) =
            ∫ v in (0 : ℝ)..ε, v ^ d * (1 - v) ^ (N - d - 1) :=
          intervalIntegral.integral_congr fun v hv ↦ by
            rw [Set.uIcc_of_le hε.1] at hv
            rw [hH_eq v ⟨hv.1, hv.2.trans_lt hε_lt⟩]
        have huv' : ∫ v in (0 : ℝ)..ε, ((d : ℝ) * v ^ (d - 1)) * (1 - v) ^ (N - d) =
            ε ^ d * (1 - ε) ^ (N - d) +
              ((N - d : ℕ) : ℝ) * ∫ v in (0 : ℝ)..ε, v ^ d * (1 - v) ^ (N - d - 1) := by
          linarith [huv]
        rw [← hftc, hbeta, hH_eq ε hε_ico, hint_H, huv']
      rw [htail_eq]
      have hterm_int_ε : ∀ k : Fin (d + 1),
          IntervalIntegrable (fun v ↦ (d.choose k.val : ℝ) *
            ((∫ u in Set.Icc (0 : ℝ) v, (v - u) ^ (d - k.val) ∂(μ k)) *
              (1 - v) ^ (N - d - 1))) volume 0 ε :=
        fun k ↦ have _ := hfin k
          (intervalIntegrable_setIntegral_sub_pow_mul (μ k) (d - k.val) (N - d - 1)
            hε.1 hε.2).const_mul _
      have hH_fun_ε : (fun v : ℝ ↦ H v * (1 - v) ^ (N - d - 1)) =
          fun v : ℝ ↦ ∑ k : Fin (d + 1), (d.choose k.val : ℝ) *
            ((∫ u in Set.Icc (0 : ℝ) v, (v - u) ^ (d - k.val) ∂(μ k)) *
              (1 - v) ^ (N - d - 1)) := by
        ext v; simp only [H, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hH_fun_ε, intervalIntegral.integral_finsetSum (fun k _ ↦ hterm_int_ε k)]
      have hHε_mul : H ε * (1 - ε) ^ (N - d) =
          ∑ k : Fin (d + 1), (d.choose k.val : ℝ) *
            ∫ u in Set.Icc (0 : ℝ) ε, (ε - u) ^ (d - k.val) * (1 - ε) ^ (N - d) ∂(μ k) := by
        simp only [H, Finset.sum_mul]
        exact Finset.sum_congr rfl fun k _ ↦ by rw [mul_assoc, ← integral_mul_const]
      rw [hHε_mul, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      have _ := hfin k
      rw [intervalIntegral.integral_const_mul,
        fubini_setIntegral_sub_pow (μ k) (d - k.val) (N - d - 1) hε.1 hε.2]
      have hint1 : IntegrableOn (fun u : ℝ ↦ (ε - u) ^ (d - k.val) * (1 - ε) ^ (N - d))
          (Set.Icc 0 ε) (μ k) :=
        (integrableOn_sub_pow_Icc (μ k) (d - k.val) ε).mul_const _
      have hint2 : IntegrableOn (fun u : ℝ ↦
            ∫ v in u..ε, (v - u) ^ (d - k.val) * (1 - v) ^ (N - d - 1))
          (Set.Icc 0 ε) (μ k) := by
        have hcont_u : Continuous fun u : ℝ ↦
            ∫ v in u..ε, (v - u) ^ (d - k.val) * (1 - v) ^ (N - d - 1) := by
          have heq : (fun u : ℝ ↦ ∫ v in u..ε, (v - u) ^ (d - k.val) * (1 - v) ^ (N - d - 1)) =
              fun u : ℝ ↦ ∑ i ∈ Finset.range (d - k.val + 1),
                ((d - k.val).choose i : ℝ) * (-u) ^ (d - k.val - i) *
                  (∫ v in u..ε, v ^ i * (1 - v) ^ (N - d - 1)) := by
            ext u
            have hpoly : (fun v : ℝ ↦ (v - u) ^ (d - k.val) * (1 - v) ^ (N - d - 1)) =
                fun v : ℝ ↦ ∑ i ∈ Finset.range (d - k.val + 1),
                  ((d - k.val).choose i : ℝ) * (-u) ^ (d - k.val - i) *
                    (v ^ i * (1 - v) ^ (N - d - 1)) := by
              ext v; rw [sub_eq_add_neg, add_pow, Finset.sum_mul]
              exact Finset.sum_congr rfl fun _ _ ↦ by ring
            rw [hpoly, intervalIntegral.integral_finsetSum]
            · exact Finset.sum_congr rfl fun i _ ↦ by rw [intervalIntegral.integral_const_mul]
            · exact fun i _ ↦ (continuous_const.mul ((continuous_pow i).mul
                ((continuous_const.sub continuous_id).pow _))).intervalIntegrable u ε
          rw [heq]
          refine continuous_finsetSum _ fun i _ ↦
            (continuous_const.mul (continuous_neg.pow _)).mul ?_
          have hcf : Continuous fun v : ℝ ↦ v ^ i * (1 - v) ^ (N - d - 1) :=
            (continuous_pow i).mul ((continuous_const.sub continuous_id).pow _)
          have hsplit : (fun u : ℝ ↦ ∫ v in u..ε, v ^ i * (1 - v) ^ (N - d - 1)) =
              fun u : ℝ ↦ (∫ v in (0 : ℝ)..ε, v ^ i * (1 - v) ^ (N - d - 1)) -
                (∫ v in (0 : ℝ)..u, v ^ i * (1 - v) ^ (N - d - 1)) := funext fun u ↦ by
            linarith [intervalIntegral.integral_add_adjacent_intervals
              (hcf.intervalIntegrable (μ := volume) 0 u)
              (hcf.intervalIntegrable (μ := volume) u ε)]
          rw [hsplit]
          exact continuous_const.sub
            (intervalIntegral.continuous_primitive
              (fun a b ↦ hcf.intervalIntegrable (μ := volume) a b) 0)
        exact hcont_u.continuousOn.integrableOn_compact isCompact_Icc
      have hcomb : (N.choose d : ℝ) *
          ((d.choose k.val : ℝ) *
            ∫ u in Set.Icc (0 : ℝ) ε, (ε - u) ^ (d - k.val) * (1 - ε) ^ (N - d) ∂(μ k) +
          ((N - d : ℕ) : ℝ) * ((d.choose k.val : ℝ) *
            ∫ u in Set.Icc (0 : ℝ) ε,
              (∫ v in u..ε, (v - u) ^ (d - k.val) * (1 - v) ^ (N - d - 1)) ∂(μ k))) =
          ∫ u in Set.Icc (0 : ℝ) ε,
            (N.choose d : ℝ) * (d.choose k.val : ℝ) *
              ((ε - u) ^ (d - k.val) * (1 - ε) ^ (N - d) +
                ((N - d : ℕ) : ℝ) *
                  ∫ v in u..ε, (v - u) ^ (d - k.val) * (1 - v) ^ (N - d - 1)) ∂(μ k) := by
        rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul, ← integral_add]
        · rw [← integral_const_mul]
          exact setIntegral_congr_fun measurableSet_Icc fun _ _ ↦ by ring
        · exact hint1.const_mul _
        · exact (hint2.const_mul _).const_mul _
      rw [hcomb, ← integral_const_mul]
      refine setIntegral_mono_on ?_ ?_ measurableSet_Icc fun u hu ↦ ?_
      · exact (hint1.add (hint2.const_mul _)).const_mul _
      · exact (continuous_const.mul
          ((continuous_const.sub continuous_id).pow (N - k.val))).continuousOn.integrableOn_compact
            isCompact_Icc
      · have hk_le : k.val ≤ d := Nat.lt_succ_iff.mp k.isLt
        have hu_lt : u < 1 := lt_of_le_of_lt hu.2 hε_lt
        have h1u_pos : 0 < 1 - u := sub_pos.mpr hu_lt
        let t₀ : ℝ := (ε - u) / (1 - u)
        have ht₀ : t₀ ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨div_nonneg (sub_nonneg.mpr hu.2) h1u_pos.le,
            (div_le_one h1u_pos).mpr (by linarith [hu.1, hε.2])⟩
        have hsub1 : ε - u = (1 - u) * t₀ := (mul_div_cancel₀ (ε - u) h1u_pos.ne').symm
        have hsub2 : 1 - ε = (1 - u) * (1 - t₀) := by
          dsimp only [t₀]; field_simp [h1u_pos.ne']; ring
        have haff := integral_sub_pow_mul_one_sub_pow_affine (d - k.val) (N - d - 1) ε hu_lt
        rw [show d - k.val + (N - d - 1) + 1 = N - k.val by omega] at haff
        have ht₀_def : (ε - u) / (1 - u) = t₀ := rfl
        rw [haff, ht₀_def, hsub1, hsub2, mul_pow, mul_pow]
        have hpow_eq : (1 - u) ^ (d - k.val) * t₀ ^ (d - k.val) *
            ((1 - u) ^ (N - d) * (1 - t₀) ^ (N - d)) =
            (1 - u) ^ (N - k.val) * (t₀ ^ (d - k.val) * (1 - t₀) ^ (N - d)) := by
          have hexp : d - k.val + (N - d) = N - k.val := by omega
          calc _ = ((1 - u) ^ (d - k.val) * (1 - u) ^ (N - d)) *
                (t₀ ^ (d - k.val) * (1 - t₀) ^ (N - d)) := by ring
            _ = _ := by rw [← pow_add, hexp]
        rw [hpow_eq]
        have hcN_ne : (N.choose d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hdN).ne'
        have hcd_ne : (d.choose k.val : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hk_le).ne'
        calc (N.choose d : ℝ) * (d.choose k.val : ℝ) *
              ((1 - u) ^ (N - k.val) * (t₀ ^ (d - k.val) * (1 - t₀) ^ (N - d)) +
                ((N - d : ℕ) : ℝ) * ((1 - u) ^ (N - k.val) *
                  ∫ t in (0 : ℝ)..t₀, t ^ (d - k.val) * (1 - t) ^ (N - d - 1)))
            = (N.choose d : ℝ) * (d.choose k.val : ℝ) * (1 - u) ^ (N - k.val) *
                (t₀ ^ (d - k.val) * (1 - t₀) ^ (N - d) +
                  ((N - d : ℕ) : ℝ) *
                    ∫ t in (0 : ℝ)..t₀, t ^ (d - k.val) * (1 - t) ^ (N - d - 1)) := by ring
          _ ≤ (N.choose d : ℝ) * (d.choose k.val : ℝ) * (1 - u) ^ (N - k.val) *
                ((N.choose k.val : ℝ) / ((N.choose d : ℝ) * (d.choose k.val : ℝ))) :=
                mul_le_mul_of_nonneg_left (phi_le_choose_div_choose hk_le hdN_lt ht₀)
                  (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
                    (pow_nonneg h1u_pos.le _))
          _ = (N.choose k.val : ℝ) * (1 - u) ^ (N - k.val) := by field_simp [hcN_ne, hcd_ne]

end MeasureTailBound

end ChanceConstrained
