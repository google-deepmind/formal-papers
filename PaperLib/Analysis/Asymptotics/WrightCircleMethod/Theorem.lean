module

public import PaperLib.Analysis.Asymptotics.WrightCircleMethod.Saddle
public import Mathlib.Analysis.Asymptotics.Defs

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Wright's Circle Method: Main Asymptotic Theorem

This module proves Wright's all-orders circle method theorem `Asymptotics.wrightCircleMethod`
and its specializations `Asymptotics.wrightCircleMethod_of_taylor` and
`Asymptotics.wrightCircleMethod_orderZero`.

## Main declarations

- **Wright's circle method (`Asymptotics`)**: `wrightCircleMethod`,
  `wrightCircleMethod_of_taylor`, `wrightCircleMethod_orderZero`.

## References

* Catherine H. Cossaboom, *Hook length biases for self-conjugate partitions and partitions with
  distinct odd parts*, arXiv:2406.18480 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology BigOperators NNReal

namespace Asymptotics

/-! ### 1. Cauchy Coefficient Extraction and Stolz-Sector Helpers -/

section Helpers

private lemma isBigO_finset_sum' {ι α E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    {l : Filter α} {s : Finset ι} {f : ι → α → E} {g : α → F}
    (hf : ∀ i ∈ s, f i =O[l] g) :
    (fun x ↦ ∑ i ∈ s, f i x) =O[l] g := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Asymptotics.isBigO_zero]
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma summable_norm_cexp_coeff {c : ℕ → ℂ}
    (hc_sum : ∀ q : ℂ, ‖q‖ < 1 → Summable fun n : ℕ ↦ c n * q ^ n)
    {y : ℝ} (hy : 0 < y) :
    Summable fun m : ℕ ↦ ‖c m‖ * Real.exp (-y) ^ m := by
  set e : ℝ := Real.exp (-y)
  have he_pos : 0 < e := Real.exp_pos (-y)
  have he_lt : e < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hy)
  set r : ℝ := (e + 1) / 2
  have hr_gt : e < r := by dsimp only [r]; linarith
  have hr_pos : 0 < r := lt_trans he_pos hr_gt
  have hr_lt : r < 1 := by dsimp only [r]; linarith
  have hsum_r : Summable fun m : ℕ ↦ c m * (r : ℂ) ^ m :=
    hc_sum (r : ℂ) (by simpa [Complex.norm_real, Real.norm_of_nonneg hr_pos.le] using hr_lt)
  obtain ⟨B, hB⟩ := (hsum_r.tendsto_atTop_zero.norm).bddAbove_range
  refine Summable.of_nonneg_of_le (fun m ↦ by positivity) (fun m ↦ ?_)
    ((summable_geometric_of_lt_one (div_nonneg he_pos.le hr_pos.le)
      ((div_lt_one hr_pos).mpr hr_gt)).mul_left B)
  have hm_le : ‖c m * (r : ℂ) ^ m‖ ≤ B := hB ⟨m, rfl⟩
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr_pos.le] at hm_le
  calc ‖c m‖ * e ^ m
      = (‖c m‖ * r ^ m) * (e / r) ^ m := by
          rw [show (e / r) ^ m = e ^ m / r ^ m from div_pow e r m, mul_assoc,
            mul_comm (r ^ m), div_mul_cancel₀ _ (pow_ne_zero m hr_pos.ne')]
    _ ≤ B * (e / r) ^ m :=
        mul_le_mul_of_nonneg_right hm_le (pow_nonneg (div_nonneg he_pos.le hr_pos.le) m)

private lemma continuous_tsum_cexp_circle {c : ℕ → ℂ}
    (hc_sum : ∀ q : ℂ, ‖q‖ < 1 → Summable fun n : ℕ ↦ c n * q ^ n)
    {y : ℝ} (hy : 0 < y) :
    Continuous fun t : ℝ ↦
      ∑' m : ℕ, c m * Complex.exp (-(m : ℂ) * ((y : ℂ) - (t : ℂ) * Complex.I)) := by
  have hnorm_sum : Summable fun m : ℕ ↦ ‖c m‖ * Real.exp (-y) ^ m :=
    summable_norm_cexp_coeff hc_sum hy
  refine continuous_tsum (fun m ↦ by fun_prop) hnorm_sum fun m t ↦ ?_
  have hre : (-(m : ℂ) * ((y : ℂ) - (t : ℂ) * Complex.I)).re = -(m : ℝ) * y := by simp
  rw [norm_mul, Complex.norm_exp, hre, show -(m : ℝ) * y =
      (m : ℝ) * (-y) by ring, Real.exp_natCast_mul]

private lemma integral_cexp_int_mul_I (k : ℤ) :
    (∫ t in (-Real.pi)..Real.pi, Complex.exp ((k : ℂ) * (t : ℂ) * Complex.I)) =
      if k = 0 then (2 * Real.pi : ℂ) else 0 := by
  split_ifs with hk
  · subst hk
    simp only [Int.cast_zero, zero_mul, Complex.exp_zero, intervalIntegral.integral_const,
      Complex.real_smul, sub_neg_eq_add, ← two_mul]
    push_cast; ring
  · have hki : (k : ℂ) * Complex.I ≠ 0 :=
      mul_ne_zero (Int.cast_ne_zero.mpr hk) Complex.I_ne_zero
    let F : ℝ → ℂ := fun t ↦ Complex.exp ((k : ℂ) * (t : ℂ) * Complex.I) / ((k : ℂ) * Complex.I)
    have hF : ∀ t ∈ uIcc (-Real.pi) Real.pi,
        HasDerivAt F (Complex.exp ((k : ℂ) * (t : ℂ) * Complex.I)) t := fun t _ ↦ by
      have hd :
          HasDerivAt (fun s : ℝ ↦ ((k : ℂ) * Complex.I) * (s : ℂ))
            ((k : ℂ) * Complex.I) t := by
        simpa using ((hasDerivAt_id t).ofReal_comp).const_mul ((k : ℂ) * Complex.I)
      have hderiv := hd.cexp.div_const ((k : ℂ) * Complex.I)
      rw [mul_div_assoc, div_self hki, mul_one] at hderiv
      have heq_F :
          (fun s : ℝ ↦ Complex.exp (((k : ℂ) * Complex.I) * (s : ℂ)) / ((k : ℂ) * Complex.I)) =
            F := by
        ext s; dsimp only [F]; congr 2; ring
      have heq_d :
          Complex.exp (((k : ℂ) * Complex.I) * (t : ℂ)) =
            Complex.exp ((k : ℂ) * (t : ℂ) * Complex.I) := by
        congr 1; ring
      rwa [heq_F, heq_d] at hderiv
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    have hper : F Real.pi = F (-Real.pi) := by
      dsimp only [F]
      have h1 : (k : ℂ) * (Real.pi : ℂ) * Complex.I =
          (k : ℂ) * ((-Real.pi : ℝ) : ℂ) * Complex.I + (k : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast; ring
      rw [h1, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    rw [hper, sub_self]

private lemma cauchy_coeff_eq_circleIntegral {c : ℕ → ℂ}
    (hc_sum : ∀ q : ℂ, ‖q‖ < 1 → Summable fun n : ℕ ↦ c n * q ^ n)
    {y : ℝ} (hy : 0 < y) (n : ℕ) :
    c n = (1 / (2 * Real.pi : ℂ)) *
      ∫ t in (-Real.pi)..Real.pi,
        (∑' m : ℕ, c m * Complex.exp (-(m : ℂ) * ((y : ℂ) - (t : ℂ) * Complex.I))) *
          Complex.exp ((n : ℂ) * ((y : ℂ) - (t : ℂ) * Complex.I)) := by
  have hnorm_sum : Summable fun m : ℕ ↦ ‖c m‖ * Real.exp (-y) ^ m :=
    summable_norm_cexp_coeff hc_sum hy
  have hq_sum : ∀ t : ℝ,
      Summable fun m : ℕ ↦ c m * Complex.exp (-(m : ℂ) * ((y : ℂ) - (t : ℂ) * Complex.I)) :=
    fun t ↦ by
      have hq_norm : ‖Complex.exp (-((y : ℂ) - (t : ℂ) * Complex.I))‖ < 1 := by
        have hre : (-((y : ℂ) - (t : ℂ) * Complex.I)).re = -y := by simp
        rw [Complex.norm_exp, hre]
        exact Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hy)
      have hq_pow : (fun m : ℕ ↦ c m * (Complex.exp (-((y : ℂ) - (t : ℂ) * Complex.I))) ^ m) =
          fun m : ℕ ↦ c m * Complex.exp (-(m : ℂ) * ((y : ℂ) - (t : ℂ) * Complex.I)) := by
        ext m; rw [← Complex.exp_natCast_mul]; congr 2; ring
      rw [← hq_pow]; exact hc_sum _ hq_norm
  have hmul_eq : ∀ t : ℝ,
      (∑' m : ℕ, c m * Complex.exp (-(m : ℂ) * ((y : ℂ) - (t : ℂ) * Complex.I))) *
          Complex.exp ((n : ℂ) * ((y : ℂ) - (t : ℂ) * Complex.I)) =
        ∑' m : ℕ, c m * Complex.exp (-(m : ℂ) * ((y : ℂ) - (t : ℂ) * Complex.I)) *
          Complex.exp ((n : ℂ) * ((y : ℂ) - (t : ℂ) * Complex.I)) :=
    fun t ↦ (Summable.tsum_mul_right _ (hq_sum t)).symm
  simp_rw [hmul_eq]
  rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
  have hf_meas : ∀ m : ℕ, AEStronglyMeasurable
      (fun t : ℝ ↦ c m * Complex.exp (-(m : ℂ) * ((y : ℂ) - (t : ℂ) * Complex.I)) *
        Complex.exp ((n : ℂ) * ((y : ℂ) - (t : ℂ) * Complex.I)))
      (volume.restrict (Ioc (-Real.pi) Real.pi)) :=
    fun m ↦ (Continuous.aestronglyMeasurable (by fun_prop)).restrict
  have hf_norm : ∀ m : ℕ, ∀ t : ℝ,
      ‖c m * Complex.exp (-(m : ℂ) * ((y : ℂ) - (t : ℂ) * Complex.I)) *
          Complex.exp ((n : ℂ) * ((y : ℂ) - (t : ℂ) * Complex.I))‖ =
        Real.exp (n * y) * (‖c m‖ * Real.exp (-y) ^ m) := fun m t ↦ by
    have h1 : (-(m : ℂ) * ((y : ℂ) - (t : ℂ) * Complex.I)).re = -(m : ℝ) * y := by simp
    have h2 : ((n : ℂ) * ((y : ℂ) - (t : ℂ) * Complex.I)).re = (n : ℝ) * y := by simp
    rw [norm_mul, norm_mul, Complex.norm_exp, Complex.norm_exp, h1, h2,
      show -(m : ℝ) * y = (m : ℝ) * (-y) by ring, Real.exp_natCast_mul]
    ring
  have hf_sum_fin : (∑' m : ℕ, ∫⁻ t : ℝ in Ioc (-Real.pi) Real.pi,
      ‖c m * Complex.exp (-(m : ℂ) * ((y : ℂ) - (t : ℂ) * Complex.I)) *
        Complex.exp ((n : ℂ) * ((y : ℂ) - (t : ℂ) * Complex.I))‖ₑ) ≠ ⊤ := by
    have h_enorm : ∀ m : ℕ, (∫⁻ t : ℝ in Ioc (-Real.pi) Real.pi,
        ‖c m * Complex.exp (-(m : ℂ) * ((y : ℂ) - (t : ℂ) * Complex.I)) *
          Complex.exp ((n : ℂ) * ((y : ℂ) - (t : ℂ) * Complex.I))‖ₑ) =
        ENNReal.ofReal (2 * Real.pi) *
          ENNReal.ofReal (Real.exp (n * y) * (‖c m‖ * Real.exp (-y) ^ m)) := fun m ↦ by
      simp_rw [← ofReal_norm, hf_norm]
      rw [setLIntegral_const, Real.volume_Ioc, sub_neg_eq_add, ← two_mul, mul_comm]
    simp_rw [h_enorm]
    rw [ENNReal.tsum_mul_left,
      ← ENNReal.ofReal_tsum_of_nonneg (f := fun m ↦ Real.exp (n * y) * (‖c m‖ * Real.exp (-y) ^ m))
        (fun m ↦ by positivity) (hnorm_sum.mul_left _)]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  rw [integral_tsum hf_meas hf_sum_fin]
  have hterm : ∀ m : ℕ,
      (∫ t in Ioc (-Real.pi) Real.pi,
        c m * Complex.exp (-(m : ℂ) * ((y : ℂ) - (t : ℂ) * Complex.I)) *
          Complex.exp ((n : ℂ) * ((y : ℂ) - (t : ℂ) * Complex.I))) =
        if m = n then (2 * Real.pi : ℂ) * c n else 0 := fun m ↦ by
    rw [← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
    have hexp_eq : ∀ t : ℝ,
        c m * Complex.exp (-(m : ℂ) * ((y : ℂ) - (t : ℂ) * Complex.I)) *
            Complex.exp ((n : ℂ) * ((y : ℂ) - (t : ℂ) * Complex.I)) =
          (c m * Complex.exp ((((n : ℤ) - (m : ℤ) : ℤ) : ℂ) * (y : ℂ))) *
            Complex.exp ((((m : ℤ) - (n : ℤ) : ℤ) : ℂ) * (t : ℂ) * Complex.I) := fun t ↦ by
      rw [mul_assoc, ← Complex.exp_add]
      have harg : -(m : ℂ) * ((y : ℂ) - (t : ℂ) * Complex.I) +
            (n : ℂ) * ((y : ℂ) - (t : ℂ) * Complex.I) =
          (((n : ℤ) - (m : ℤ) : ℤ) : ℂ) * (y : ℂ) +
            (((m : ℤ) - (n : ℤ) : ℤ) : ℂ) * (t : ℂ) * Complex.I := by
        push_cast; ring
      rw [harg, Complex.exp_add, ← mul_assoc, mul_assoc (c m)]
    simp_rw [hexp_eq, intervalIntegral.integral_const_mul, integral_cexp_int_mul_I]
    by_cases hmn : m = n
    · subst hmn
      rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h rfl)),
        ite_eq_left_iff.mpr (fun h ↦ False.elim (h (sub_self _)))]
      simp [mul_comm]
    · have hne : (m : ℤ) - (n : ℤ) ≠ 0 := by omega
      rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hne h)),
        ite_eq_right_iff.mpr (fun h ↦ False.elim (hmn h)), mul_zero]
  simp_rw [hterm]
  rw [tsum_eq_single n fun m hm ↦ ite_eq_right_iff.mpr fun h ↦ False.elim (hm h)]
  simp only [↓reduceIte]
  have hpi : (2 * Real.pi : ℂ) ≠ 0 :=
    mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')
  field_simp [hpi]

private lemma stolz_sector_eventually {A Δ : ℝ} (hA : 0 < A) (_hΔ : 0 < Δ)
    {P : ℂ → Prop} (hP : ∀ᶠ z : ℂ in 𝓝[{z : ℂ | 0 < z.re ∧ |z.im| ≤ Δ * z.re}] 0, P z) :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ u ∈ Icc (-Δ) Δ,
      P ((Real.sqrt (A / (n : ℝ)) : ℂ) * (1 + (u : ℂ) * Complex.I)) := by
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hP
  obtain ⟨ε, hε_pos, hε⟩ := hP
  have htend : Filter.Tendsto
      (fun n : ℕ ↦ Real.sqrt (1 + Δ ^ 2) * Real.sqrt (A / (n : ℝ))) Filter.atTop (𝓝 0) := by
    have h0 : Filter.Tendsto (fun n : ℕ ↦ A / (n : ℝ)) Filter.atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    simpa [Real.sqrt_zero, mul_zero] using
      tendsto_const_nhds.mul (Real.continuous_sqrt.continuousAt.tendsto.comp h0)
  filter_upwards [eventually_ge_atTop 1, htend.eventually (gt_mem_nhds hε_pos)] with n hn hlt
  intro u hu
  set y := Real.sqrt (A / (n : ℝ))
  have hy_pos : 0 < y := Real.sqrt_pos.mpr (div_pos hA (by positivity))
  set z : ℂ := (y : ℂ) * (1 + (u : ℂ) * Complex.I)
  have hmem : z ∈ {z : ℂ | 0 < z.re ∧ |z.im| ≤ Δ * z.re} := by
    have hre : z.re = y := by simp [z]
    have him : z.im = y * u := by simp [z]
    refine ⟨by rw [hre]; exact hy_pos, ?_⟩
    rw [hre, him, abs_mul, abs_of_pos hy_pos, mul_comm y |u|]
    exact mul_le_mul_of_nonneg_right (abs_le.mpr hu) hy_pos.le
  have hdist : dist z 0 < ε := by
    rw [dist_zero_right]
    have hnorm1 : ‖1 + (u : ℂ) * Complex.I‖ = Real.sqrt (1 + u ^ 2) := by
      rw [Complex.norm_eq_sqrt_sq_add_sq]; simp [one_pow]
    have hnorm : ‖z‖ = Real.sqrt (1 + u ^ 2) * y := by
      dsimp only [z]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hy_pos.le, hnorm1, mul_comm]
    have husq : u ^ 2 ≤ Δ ^ 2 := by nlinarith [hu.1, hu.2]
    have hle : Real.sqrt (1 + u ^ 2) * y ≤ Real.sqrt (1 + Δ ^ 2) * y :=
      mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (by linarith)) hy_pos.le
    exact hnorm ▸ hle.trans_lt hlt
  exact hε hdist hmem

private lemma circleIntegral_split_major_minor {f : ℝ → ℂ} {y Δ : ℝ}
    (hf_int : IntervalIntegrable f volume (-Real.pi) Real.pi)
    (hy : 0 < y) (hyΔ : 0 ≤ Δ * y) (hΔy_le : Δ * y ≤ Real.pi) :
    (∫ t in (-Real.pi)..Real.pi, f t) =
      (∫ u in (-Δ)..Δ, (y : ℂ) * f (-(y * u))) +
        ((∫ t in (-Real.pi)..(-Δ * y), f t) + (∫ t in (Δ * y)..Real.pi, f t)) := by
  have h_all : IntervalIntegrable f volume (-Real.pi) (Δ * y) :=
    hf_int.mono_set (by
      rw [uIcc_of_le (by linarith [Real.pi_pos, hyΔ]), uIcc_of_le (by linarith [Real.pi_pos])]
      exact Icc_subset_Icc le_rfl hΔy_le)
  have h_1 : IntervalIntegrable f volume (-Real.pi) (-Δ * y) :=
    h_all.mono_set (by
      rw [uIcc_of_le (by linarith [Real.pi_pos, hyΔ, hΔy_le]),
        uIcc_of_le (by linarith [Real.pi_pos, hyΔ])]
      exact Icc_subset_Icc le_rfl (by linarith))
  have h_2 : IntervalIntegrable f volume (-Δ * y) (Δ * y) :=
    h_all.mono_set (by
      rw [uIcc_of_le (by linarith [hyΔ]), uIcc_of_le (by linarith [Real.pi_pos, hyΔ])]
      exact Icc_subset_Icc (by linarith) le_rfl)
  have h_3 : IntervalIntegrable f volume (Δ * y) Real.pi :=
    hf_int.mono_set (by
      rw [uIcc_of_le hΔy_le, uIcc_of_le (by linarith [Real.pi_pos])]
      exact Icc_subset_Icc (by linarith) le_rfl)
  have hsplit : (∫ t in (-Real.pi)..Real.pi, f t) =
      (∫ t in (-Real.pi)..(-Δ * y), f t) +
        (∫ t in (-Δ * y)..(Δ * y), f t) +
        (∫ t in (Δ * y)..Real.pi, f t) := by
    rw [intervalIntegral.integral_add_adjacent_intervals h_1 h_2,
      intervalIntegral.integral_add_adjacent_intervals h_all h_3]
  have hmajor : (∫ t in (-Δ * y)..(Δ * y), f t) =
      ∫ u in (-Δ)..Δ, (y : ℂ) * f (-(y * u)) := by
    have hcomp := intervalIntegral.integral_comp_mul_left (fun t ↦ f (-t)) hy.ne' (a := -Δ) (b := Δ)
    simp only [Complex.real_smul, show y * -Δ = -Δ * y by ring,
      show y * Δ = Δ * y by ring] at hcomp
    have hcomp2 : (∫ t in (-Δ)..Δ, (y : ℂ) * f (-(y * t))) =
        (y : ℂ) * ∫ t in (-Δ)..Δ, f (-(y * t)) :=
      intervalIntegral.integral_const_mul _ _
    have hy_ne : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
    rw [hcomp2, hcomp, Complex.ofReal_inv, ← mul_assoc, mul_inv_cancel₀ hy_ne, one_mul,
      intervalIntegral.integral_comp_neg (fun t ↦ f t)]
    congr 1; all_goals ring
  rw [hsplit, hmajor]; ring

end Helpers

/-! ### 2. Major-Arc Expansion, Remainder Bound, and Minor-Arc Decay -/

section MajorMinor

private lemma major_arc_error_isBigO {A Δ : ℝ} (hA : 0 < A) (hΔ : 0 < Δ) (R : ℕ)
    {E_rem : ℕ → ℝ → ℂ}
    (hE_int : ∀ᶠ n : ℕ in Filter.atTop, IntervalIntegrable (E_rem n) volume (-Δ) Δ)
    (hE_bd : ∃ C ≥ 0, ∀ᶠ n : ℕ in Filter.atTop, ∀ u ∈ Icc (-Δ) Δ,
      ‖E_rem n u‖ ≤ C * (Real.sqrt (A / (n : ℝ))) ^ R *
        Real.exp (Real.sqrt (A * (n : ℝ)) * (2 - u ^ 2 / (1 + Δ ^ 2)))) :
    (fun n : ℕ ↦ (1 / (2 * Real.pi : ℂ)) * ∫ u in (-Δ)..Δ, E_rem n u)
      =O[Filter.atTop]
        (fun n : ℕ ↦ Real.exp (2 * Real.sqrt (A * (n : ℝ))) *
          (n : ℝ) ^ (-(1 / 4 : ℝ) - (R : ℝ) / 2)) := by
  obtain ⟨C, hC0, hbd⟩ := hE_bd
  have hg_int : Integrable (fun u : ℝ ↦ Real.exp (-u ^ 2 / (1 + Δ ^ 2))) := by
    simpa [div_eq_inv_mul, mul_comm, mul_assoc, neg_mul] using
      integrable_exp_neg_mul_sq (by positivity : 0 < (1 + Δ ^ 2)⁻¹)
  set G₀ : ℝ := ∫ u : ℝ, Real.exp (-u ^ 2 / (1 + Δ ^ 2))
  have hG₀_nn : 0 ≤ G₀ := integral_nonneg fun _ ↦ (Real.exp_pos _).le
  set K : ℝ := (1 / (2 * Real.pi)) * C * A ^ ((R : ℝ) / 2) * A ^ (-(1 / 4 : ℝ)) * G₀
  rw [Asymptotics.isBigO_iff]
  refine ⟨K, ?_⟩
  filter_upwards [eventually_ge_atTop 1, hE_int, hbd] with n hn hInt hbd_n
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  set y : ℝ := Real.sqrt (A / (n : ℝ))
  set M : ℝ := Real.sqrt (A * (n : ℝ))
  have hy_pos : 0 < y := Real.sqrt_pos.mpr (div_pos hA hn_pos)
  have hM_pos : 0 < M := Real.sqrt_pos.mpr (mul_pos hA hn_pos)
  have h_le_norm : ‖∫ u in (-Δ)..Δ, E_rem n u‖ ≤
      ∫ u in (-Δ)..Δ, C * y ^ R * Real.exp (M * (2 - u ^ 2 / (1 + Δ ^ 2))) := by
    calc ‖∫ u in (-Δ)..Δ, E_rem n u‖
        ≤ ∫ u in (-Δ)..Δ, ‖E_rem n u‖ :=
          intervalIntegral.norm_integral_le_integral_norm (by linarith)
      _ ≤ ∫ u in (-Δ)..Δ, C * y ^ R * Real.exp (M * (2 - u ^ 2 / (1 + Δ ^ 2))) := by
          refine intervalIntegral.integral_mono_on (by linarith) hInt.norm
            (Continuous.intervalIntegrable (by fun_prop) _ _) fun u hu ↦ hbd_n u hu
  have h_gauss : (∫ u in (-Δ)..Δ, Real.exp (-M * u ^ 2 / (1 + Δ ^ 2))) ≤
      M ^ (-(1 / 2 : ℝ)) * G₀ := by
    set s : ℝ := Real.sqrt M
    have hs_pos : 0 < s := Real.sqrt_pos.mpr hM_pos
    have hs_sq : s ^ 2 = M := Real.sq_sqrt hM_pos.le
    have hcomp := Measure.integral_comp_mul_left (fun v : ℝ ↦ Real.exp (-v ^ 2 / (1 + Δ ^ 2))) s
    rw [abs_of_pos (inv_pos.mpr hs_pos), smul_eq_mul] at hcomp
    have heq : (fun u : ℝ ↦ Real.exp (-M * u ^ 2 / (1 + Δ ^ 2))) =
        fun u : ℝ ↦ Real.exp (-(s * u) ^ 2 / (1 + Δ ^ 2)) := by
      ext u; congr 1; rw [mul_pow, hs_sq]; ring
    have h_all : (∫ u : ℝ, Real.exp (-M * u ^ 2 / (1 + Δ ^ 2))) = M ^ (-(1 / 2 : ℝ)) * G₀ := by
      rw [heq, hcomp]; congr 1
      rw [show s = M ^ (1 / 2 : ℝ) from Real.sqrt_eq_rpow M, ← Real.rpow_neg_one,
        ← Real.rpow_mul hM_pos.le]
      congr 1; ring
    rw [← h_all, intervalIntegral.integral_of_le (by linarith)]
    exact setIntegral_le_integral (by
      have hi := integrable_exp_neg_mul_sq (by positivity : 0 < M * (1 + Δ ^ 2)⁻¹)
      have hfn : (fun u : ℝ ↦ Real.exp (-(M * (1 + Δ ^ 2)⁻¹) * u ^ 2)) =
          fun u : ℝ ↦ Real.exp (-M * u ^ 2 / (1 + Δ ^ 2)) := by
        ext u; congr 1; ring
      rwa [← hfn])
      (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)
  have h_split : (∫ u in (-Δ)..Δ, C * y ^ R * Real.exp (M * (2 - u ^ 2 / (1 + Δ ^ 2)))) =
      C * y ^ R * Real.exp (2 * M) * ∫ u in (-Δ)..Δ, Real.exp (-M * u ^ 2 / (1 + Δ ^ 2)) := by
    have hfn : (fun u : ℝ ↦ C * y ^ R * Real.exp (M * (2 - u ^ 2 / (1 + Δ ^ 2)))) =
        fun u : ℝ ↦ (C * y ^ R * Real.exp (2 * M)) * Real.exp (-M * u ^ 2 / (1 + Δ ^ 2)) := by
      ext u
      rw [mul_assoc (C * y ^ R), ← Real.exp_add]
      congr 2; ring
    rw [hfn, intervalIntegral.integral_const_mul]
  have hy_pow : y ^ R = A ^ ((R : ℝ) / 2) * (n : ℝ) ^ (-(R : ℝ) / 2) := by
    dsimp only [y]
    rw [← Real.rpow_natCast, Real.sqrt_eq_rpow, ← Real.rpow_mul (div_pos hA hn_pos).le,
      div_eq_mul_inv, Real.mul_rpow hA.le (inv_nonneg.mpr hn_pos.le),
      Real.inv_rpow hn_pos.le, ← Real.rpow_neg hn_pos.le]
    congr 2 <;> ring
  have hM_pow : M ^ (-(1 / 2 : ℝ)) = A ^ (-(1 / 4 : ℝ)) * (n : ℝ) ^ (-(1 / 4 : ℝ)) := by
    dsimp only [M]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (mul_pos hA hn_pos).le,
      Real.mul_rpow hA.le hn_pos.le]
    congr 2 <;> ring
  rw [norm_mul, one_div, norm_inv, Complex.norm_mul, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le,
    Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hn_pos.le _))]
  calc (2 * Real.pi)⁻¹ * ‖∫ u in (-Δ)..Δ, E_rem n u‖
      ≤ (2 * Real.pi)⁻¹ * (C * y ^ R * Real.exp (2 * M) * (M ^ (-(1 / 2 : ℝ)) * G₀)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          calc ‖∫ u in (-Δ)..Δ, E_rem n u‖
              ≤ C * y ^ R * Real.exp (2 * M) *
                    ∫ u in (-Δ)..Δ, Real.exp (-M * u ^ 2 / (1 + Δ ^ 2)) :=
                  h_split ▸ h_le_norm
            _ ≤ C * y ^ R * Real.exp (2 * M) * (M ^ (-(1 / 2 : ℝ)) * G₀) :=
                  mul_le_mul_of_nonneg_left h_gauss (by positivity)
    _ = K * (Real.exp (2 * M) * (n : ℝ) ^ (-(1 / 4 : ℝ) - (R : ℝ) / 2)) := by
          dsimp only [K]
          rw [hy_pow, hM_pow, show -(1 / 4 : ℝ) - (R : ℝ) / 2 = -(1 / 4 : ℝ) + -(R : ℝ) / 2 by ring,
            Real.rpow_add hn_pos]
          ring

private lemma wrightPolyCoeff_triangle_sum {A : ℝ} (hA : 0 < A) (R : ℕ) (a : ℕ → ℂ) (n : ℝ)
    (hn : 0 < n) :
    (∑ j ∈ Finset.range R, a j *
        ((Real.sqrt (A / n) : ℂ) ^ j * Complex.exp (2 * (Real.sqrt (A * n) : ℂ)) *
          ∑ r ∈ Finset.range (R - j), ((wrightCoeff 1 j r : ℝ) : ℂ) *
            (((Real.sqrt (A * n)) ^ (-(1 / 2 : ℝ) - (r : ℝ)) : ℝ) : ℂ))) =
      Complex.exp (2 * (Real.sqrt (A * n) : ℂ)) *
        ∑ k ∈ Finset.range R, wrightPolyCoeff A a k *
          (((n ^ (-(1 / 4 : ℝ) - (k : ℝ) / 2) : ℝ) : ℂ)) := by
  have hterm : ∀ j r : ℕ,
      a j * ((Real.sqrt (A / n) : ℂ) ^ j * Complex.exp (2 * (Real.sqrt (A * n) : ℂ)) *
        (((wrightCoeff 1 j r : ℝ) : ℂ) *
          (((Real.sqrt (A * n)) ^ (-(1 / 2 : ℝ) - (r : ℝ)) : ℝ) : ℂ))) =
        Complex.exp (2 * (Real.sqrt (A * n) : ℂ)) *
          (a j * ((wrightCoeff A j r : ℝ) : ℂ) *
            ((n ^ (-(1 / 4 : ℝ) - ((j + r : ℕ) : ℝ) / 2) : ℝ) : ℂ)) := fun j r ↦ by
    have hy : Real.sqrt (A / n) ^ j = A ^ ((j : ℝ) / 2) * n ^ (-(j : ℝ) / 2) := by
      rw [← Real.rpow_natCast, Real.sqrt_eq_rpow, ← Real.rpow_mul (div_pos hA hn).le,
        div_eq_mul_inv, Real.mul_rpow hA.le (inv_nonneg.mpr hn.le), Real.inv_rpow hn.le,
        ← Real.rpow_neg hn.le]
      congr 2 <;> ring
    have hM : Real.sqrt (A * n) ^ (-(1 / 2 : ℝ) - (r : ℝ)) =
        A ^ (-(1 / 4 : ℝ) - (r : ℝ) / 2) * n ^ (-(1 / 4 : ℝ) - (r : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (mul_pos hA hn).le, Real.mul_rpow hA.le hn.le]
      congr 2 <;> ring
    have hA_pow : A ^ ((j : ℝ) / 2) * A ^ (-(1 / 4 : ℝ) - (r : ℝ) / 2) * wrightCoeff 1 j r =
        wrightCoeff A j r := by
      rw [← Real.rpow_add hA, wrightCoeff_scale hA j r]
      congr 2; ring
    have hn_pow : n ^ (-(j : ℝ) / 2) * n ^ (-(1 / 4 : ℝ) - (r : ℝ) / 2) =
        n ^ (-(1 / 4 : ℝ) - ((j + r : ℕ) : ℝ) / 2) := by
      rw [← Real.rpow_add hn]
      congr 1; push_cast; ring
    calc a j * ((Real.sqrt (A / n) : ℂ) ^ j * Complex.exp (2 * (Real.sqrt (A * n) : ℂ)) *
          (((wrightCoeff 1 j r : ℝ) : ℂ) *
            (((Real.sqrt (A * n)) ^ (-(1 / 2 : ℝ) - (r : ℝ)) : ℝ) : ℂ)))
        = Complex.exp (2 * (Real.sqrt (A * n) : ℂ)) *
            (a j * ((((Real.sqrt (A / n) ^ j * Real.sqrt (A * n) ^ (-(1 / 2 : ℝ) - (r : ℝ)) *
                wrightCoeff 1 j r : ℝ) : ℂ)))) := by
            push_cast; ring
      _ = Complex.exp (2 * (Real.sqrt (A * n) : ℂ)) *
            (a j * ((wrightCoeff A j r : ℝ) : ℂ) *
              ((n ^ (-(1 / 4 : ℝ) - ((j + r : ℕ) : ℝ) / 2) : ℝ) : ℂ)) := by
            rw [hy, hM, show A ^ ((j : ℝ) / 2) * n ^ (-(j : ℝ) / 2) *
                (A ^ (-(1 / 4 : ℝ) - (r : ℝ) / 2) * n ^ (-(1 / 4 : ℝ) - (r : ℝ) / 2)) *
                wrightCoeff 1 j r =
              (A ^ ((j : ℝ) / 2) * A ^ (-(1 / 4 : ℝ) - (r : ℝ) / 2) * wrightCoeff 1 j r) *
                (n ^ (-(j : ℝ) / 2) * n ^ (-(1 / 4 : ℝ) - (r : ℝ) / 2)) by ring,
              hA_pow, hn_pow]
            push_cast; ring
  simp_rw [Finset.mul_sum, hterm, ← Finset.mul_sum]
  congr 1
  induction R with
  | zero => simp
  | succ R ih =>
    have hsplit : ∀ j ∈ Finset.range (R + 1),
        (∑ r ∈ Finset.range (R + 1 - j), a j * ((wrightCoeff A j r : ℝ) : ℂ) *
            ((n ^ (-(1 / 4 : ℝ) - ((j + r : ℕ) : ℝ) / 2) : ℝ) : ℂ)) =
          (if j < R then
              ∑ r ∈ Finset.range (R - j), a j * ((wrightCoeff A j r : ℝ) : ℂ) *
                ((n ^ (-(1 / 4 : ℝ) - ((j + r : ℕ) : ℝ) / 2) : ℝ) : ℂ)
            else 0) +
            a j * ((wrightCoeff A j (R - j) : ℝ) : ℂ) *
              ((n ^ (-(1 / 4 : ℝ) - (R : ℝ) / 2) : ℝ) : ℂ) := by
      intro j hj
      rw [Finset.mem_range] at hj
      split_ifs with hjR
      · rw [show R + 1 - j = (R - j) + 1 by omega, Finset.sum_range_succ,
          show j + (R - j) = R by omega]
      · have hj_eq : j = R := by omega
        subst hj_eq; simp
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_range_succ]
    simp only [lt_self_iff_false, ↓reduceIte, add_zero]
    have hR_term : wrightPolyCoeff A a R * ((n ^ (-(1 / 4 : ℝ) - (R : ℝ) / 2) : ℝ) : ℂ) =
        (∑ j ∈ Finset.range R, a j * ((wrightCoeff A j (R - j) : ℝ) : ℂ) *
            ((n ^ (-(1 / 4 : ℝ) - (R : ℝ) / 2) : ℝ) : ℂ)) +
          a R * ((wrightCoeff A R 0 : ℝ) : ℂ) *
            ((n ^ (-(1 / 4 : ℝ) - (R : ℝ) / 2) : ℝ) : ℂ) := by
      rw [wrightPolyCoeff_def, Finset.sum_range_succ, Nat.sub_self, add_mul, Finset.sum_mul]
    rw [Finset.sum_congr rfl fun j hj ↦
        ite_eq_left_iff.mpr (fun h ↦ False.elim (h (Finset.mem_range.mp hj))),
      ih, Finset.sum_range_succ (n := R), Nat.sub_self, ← hR_term,
      Finset.sum_range_succ (n := R)]

private lemma minor_arc_isBigO {A Δ : ℝ} (hA : 0 < A) (hΔ : 0 < Δ) (R : ℕ)
    (c : ℕ → ℂ)
    (hF_minor : ∃ C_min ≥ 0, ∃ c_min > 0, ∀ᶠ y : ℝ in 𝓝[>] 0, ∀ t ∈ Icc (-Real.pi) Real.pi,
      Δ * y ≤ |t| →
        ‖∑' n : ℕ, c n * Complex.exp (-(n : ℂ) * ((y : ℂ) + (t : ℂ) * Complex.I))‖ ≤
          C_min * Real.exp ((A - c_min) / y)) :
    (fun n : ℕ ↦ (1 / (2 * Real.pi : ℂ)) *
        ((∫ t in (-Real.pi)..(-Δ * Real.sqrt (A / (n : ℝ))),
            (∑' m : ℕ, c m *
              Complex.exp (-(m : ℂ) * ((Real.sqrt (A / (n : ℝ)) : ℂ) - (t : ℂ) * Complex.I))) *
              Complex.exp ((n : ℂ) * ((Real.sqrt (A / (n : ℝ)) : ℂ) - (t : ℂ) * Complex.I))) +
          (∫ t in (Δ * Real.sqrt (A / (n : ℝ)))..Real.pi,
            (∑' m : ℕ, c m *
              Complex.exp (-(m : ℂ) * ((Real.sqrt (A / (n : ℝ)) : ℂ) - (t : ℂ) * Complex.I))) *
              Complex.exp ((n : ℂ) * ((Real.sqrt (A / (n : ℝ)) : ℂ) - (t : ℂ) * Complex.I)))))
      =O[Filter.atTop]
        (fun n : ℕ ↦ Real.exp (2 * Real.sqrt (A * (n : ℝ))) *
          (n : ℝ) ^ (-(1 / 4 : ℝ) - (R : ℝ) / 2)) := by
  obtain ⟨C_min, hC0, c_min, hcmin_pos, hy_ev⟩ := hF_minor
  have htend_y : Filter.Tendsto (fun n : ℕ ↦ Real.sqrt (A / (n : ℝ))) Filter.atTop (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, (eventually_ge_atTop 1).mono fun n hn ↦
      Real.sqrt_pos.mpr (div_pos hA (Nat.cast_pos.mpr (by omega)))⟩
    have h0 : Filter.Tendsto (fun n : ℕ ↦ A / (n : ℝ)) Filter.atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    simpa [Function.comp_def, Real.sqrt_zero, zero_div] using
      Real.continuous_sqrt.continuousAt.tendsto.comp h0
  have hn_ev : ∀ᶠ n : ℕ in Filter.atTop, ∀ t ∈ Icc (-Real.pi) Real.pi,
      Δ * Real.sqrt (A / (n : ℝ)) ≤ |t| →
        ‖∑' m : ℕ, c m * Complex.exp (-(m : ℂ) *
            ((Real.sqrt (A / (n : ℝ)) : ℂ) + (t : ℂ) * Complex.I))‖ ≤
          C_min * Real.exp ((A - c_min) / Real.sqrt (A / (n : ℝ))) :=
    htend_y.eventually hy_ev
  have hy_small : ∀ᶠ n : ℕ in Filter.atTop, Δ * Real.sqrt (A / (n : ℝ)) ≤ Real.pi := by
    have hlim : Filter.Tendsto (fun n : ℕ ↦ Δ * Real.sqrt (A / (n : ℝ))) Filter.atTop (𝓝 0) := by
      have h0 : Filter.Tendsto (fun n : ℕ ↦ A / (n : ℝ)) Filter.atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      simpa [Real.sqrt_zero, mul_zero] using
        tendsto_const_nhds.mul (Real.continuous_sqrt.continuousAt.tendsto.comp h0)
    exact hlim.eventually (ge_mem_nhds Real.pi_pos)
  have hexp_o : (fun n : ℕ ↦ Real.exp (-(c_min / Real.sqrt A) * Real.sqrt (n : ℝ)))
      =o[Filter.atTop] (fun n : ℕ ↦ (n : ℝ) ^ (-(1 / 4 : ℝ) - (R : ℝ) / 2)) := by
    have ho_r := isLittleO_exp_neg_mul_rpow_atTop (div_pos hcmin_pos (Real.sqrt_pos.mpr hA))
      (-(1 / 2 : ℝ) - (R : ℝ))
    have htend_sqrt : Filter.Tendsto (fun n : ℕ ↦ Real.sqrt (n : ℝ)) Filter.atTop Filter.atTop :=
      Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
    refine (ho_r.comp_tendsto htend_sqrt).congr' (Eventually.of_forall fun _ ↦ rfl) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    dsimp only [Function.comp_def]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hn_pos.le]
    congr 1; ring
  have h1 : (fun n : ℕ ↦ (1 / (2 * Real.pi : ℂ)) *
      ((∫ t in (-Real.pi)..(-Δ * Real.sqrt (A / (n : ℝ))),
          (∑' m : ℕ, c m *
            Complex.exp (-(m : ℂ) * ((Real.sqrt (A / (n : ℝ)) : ℂ) - (t : ℂ) * Complex.I))) *
            Complex.exp ((n : ℂ) * ((Real.sqrt (A / (n : ℝ)) : ℂ) - (t : ℂ) * Complex.I))) +
        (∫ t in (Δ * Real.sqrt (A / (n : ℝ)))..Real.pi,
          (∑' m : ℕ, c m *
            Complex.exp (-(m : ℂ) * ((Real.sqrt (A / (n : ℝ)) : ℂ) - (t : ℂ) * Complex.I))) *
            Complex.exp ((n : ℂ) * ((Real.sqrt (A / (n : ℝ)) : ℂ) - (t : ℂ) * Complex.I)))))
      =O[Filter.atTop]
        (fun n : ℕ ↦ Real.exp (2 * Real.sqrt (A * (n : ℝ))) *
          Real.exp (-(c_min / Real.sqrt A) * Real.sqrt (n : ℝ))) := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨C_min, ?_⟩
    filter_upwards [eventually_ge_atTop 1, hn_ev, hy_small] with n hn hbd_n hΔy
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    set y : ℝ := Real.sqrt (A / (n : ℝ))
    have hy_pos : 0 < y := Real.sqrt_pos.mpr (div_pos hA hn_pos)
    have hpt : ∀ t ∈ Icc (-Real.pi) Real.pi, Δ * y ≤ |t| →
        ‖(∑' m : ℕ, c m * Complex.exp (-(m : ℂ) * ((y : ℂ) - (t : ℂ) * Complex.I))) *
            Complex.exp ((n : ℂ) * ((y : ℂ) - (t : ℂ) * Complex.I))‖ ≤
          C_min * Real.exp
            (2 * Real.sqrt (A * (n : ℝ)) - (c_min / Real.sqrt A) * Real.sqrt (n : ℝ)) := by
      intro t ht hty
      have hneg_t : -t ∈ Icc (-Real.pi) Real.pi := ⟨by linarith [ht.2], by linarith [ht.1]⟩
      have hbd_neg := hbd_n (-t) hneg_t (by simpa [abs_neg] using hty)
      have hre_n : ((n : ℂ) * ((y : ℂ) - (t : ℂ) * Complex.I)).re = (n : ℝ) * y := by simp
      have hsum_eq : (y : ℂ) - (t : ℂ) * Complex.I = (y : ℂ) + ((-t : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      have h_alg : (A - c_min) / y + (n : ℝ) * y =
          2 * Real.sqrt (A * (n : ℝ)) - (c_min / Real.sqrt A) * Real.sqrt (n : ℝ) := by
        dsimp only [y]
        rw [Real.sqrt_div hA.le, Real.sqrt_mul hA.le]
        have hsA : Real.sqrt A ≠ 0 := (Real.sqrt_pos.mpr hA).ne'
        have hsn : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
        field_simp [hsA, hsn]
        rw [Real.sq_sqrt hA.le, Real.sq_sqrt hn_pos.le]
        ring
      rw [norm_mul, Complex.norm_exp, hre_n, hsum_eq]
      calc ‖∑' m : ℕ, c m * Complex.exp (-(m : ℂ) * ((y : ℂ) + ((-t : ℝ) : ℂ) * Complex.I))‖ *
            Real.exp ((n : ℝ) * y)
          ≤ (C_min * Real.exp ((A - c_min) / y)) * Real.exp ((n : ℝ) * y) :=
              mul_le_mul_of_nonneg_right hbd_neg (Real.exp_pos _).le
        _ = C_min * Real.exp ((A - c_min) / y + (n : ℝ) * y) := by
              rw [mul_assoc, ← Real.exp_add]
        _ = C_min * Real.exp
              (2 * Real.sqrt (A * (n : ℝ)) - (c_min / Real.sqrt A) * Real.sqrt (n : ℝ)) := by
              rw [h_alg]
    set B : ℝ :=
        C_min * Real.exp (2 * Real.sqrt (A * (n : ℝ)) - (c_min / Real.sqrt A) * Real.sqrt (n : ℝ))
    have hB_nn : 0 ≤ B := mul_nonneg hC0 (Real.exp_pos _).le
    have hΔy_nn : 0 ≤ Δ * y := mul_nonneg hΔ.le hy_pos.le
    have hΔy' : Δ * y ≤ Real.pi := hΔy
    have hL : ‖∫ t in (-Real.pi)..(-Δ * y),
        (∑' m : ℕ, c m * Complex.exp (-(m : ℂ) * ((y : ℂ) - (t : ℂ) * Complex.I))) *
          Complex.exp ((n : ℂ) * ((y : ℂ) - (t : ℂ) * Complex.I))‖ ≤
        B * (Real.pi - Δ * y) := by
      have h_n := intervalIntegral.norm_integral_le_of_norm_le_const (a := -Real.pi) (b := -Δ * y)
        (C := B) fun t ht ↦ by
          rw [uIoc_of_le (by linarith [hΔy'])] at ht
          exact hpt t ⟨ht.1.le, by linarith [ht.2, hΔy_nn, Real.pi_pos]⟩
            (by rw [abs_of_nonpos (by linarith [ht.2, hΔy_nn])]; linarith [ht.2])
      have hlen : |-Δ * y - -Real.pi| = Real.pi - Δ * y := by
        rw [show -Δ * y - -Real.pi = Real.pi - Δ * y by ring]
        exact abs_of_nonneg (by linarith [hΔy'])
      rwa [hlen] at h_n
    have hR : ‖∫ t in (Δ * y)..Real.pi,
        (∑' m : ℕ, c m * Complex.exp (-(m : ℂ) * ((y : ℂ) - (t : ℂ) * Complex.I))) *
          Complex.exp ((n : ℂ) * ((y : ℂ) - (t : ℂ) * Complex.I))‖ ≤
        B * (Real.pi - Δ * y) := by
      have h_n := intervalIntegral.norm_integral_le_of_norm_le_const (a := Δ * y) (b := Real.pi)
        (C := B) fun t ht ↦ by
          rw [uIoc_of_le hΔy'] at ht
          exact hpt t ⟨by linarith [ht.1, hΔy_nn, Real.pi_pos], ht.2⟩
            (by rw [abs_of_nonneg (by linarith [ht.1, hΔy_nn])]; linarith [ht.1])
      have hlen : |Real.pi - Δ * y| = Real.pi - Δ * y := abs_of_nonneg (by linarith [hΔy'])
      rwa [hlen] at h_n
    rw [norm_mul, one_div, norm_inv, Complex.norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le,
      Real.norm_of_nonneg (mul_pos (Real.exp_pos _) (Real.exp_pos _)).le]
    calc (2 * Real.pi)⁻¹ *
          ‖(∫ t in (-Real.pi)..(-Δ * y), _) + (∫ t in (Δ * y)..Real.pi, _)‖
        ≤ (2 * Real.pi)⁻¹ * (B * (Real.pi - Δ * y) + B * (Real.pi - Δ * y)) := by
            gcongr; exact (norm_add_le _ _).trans (add_le_add hL hR)
      _ ≤ (2 * Real.pi)⁻¹ * (2 * Real.pi * B) := by
            gcongr; nlinarith [hΔy_nn]
      _ = B := by field_simp [Real.pi_pos.ne']
      _ = C_min * (Real.exp (2 * Real.sqrt (A * (n : ℝ))) *
            Real.exp (-(c_min / Real.sqrt A) * Real.sqrt (n : ℝ))) := by
            dsimp only [B]
            rw [sub_eq_add_neg, Real.exp_add, neg_mul]
  exact h1.trans ((Asymptotics.isBigO_refl _ Filter.atTop).mul hexp_o.isBigO)

end MajorMinor

/-! ### 3. Main Theorem: Wright's Circle Method -/

section MainTheorem

/-- **Wright's Circle Method**.

Suppose $F(q) = \sum_{n=0}^{\infty} c_n q^n$ converges on the unit disk $\|q\| < 1$, admits on a
Stolz sector $|\mathrm{Im}\, z| \le \Delta \mathrm{Re}\, z$ ($\Delta > 0$) near $z = 0$
the representation
\[
  F(\mathrm{e}^{-z}) = \frac{\mathrm{e}^{A / z}}{z} L(z) \xi(z)
\]
with $A > 0$, $L(z) = \sum_{j=0}^{R-1} a_j z^j + O(\|z\|^R)$, and $\xi(z) = 1 + O(\|z\|^R)$,
and satisfies an exponentially smaller minor-arc bound
$\|F(\mathrm{e}^{-y + i t})\| \le C_{\min} \mathrm{e}^{(A - c_{\min})/y}$ for
$\Delta y \le |t| \le \pi$ as $y \to 0^+$. Then for any expansion order $R \in \mathbb{N}$,
\[
  c_n = \mathrm{e}^{2\sqrt{A n}} \sum_{k=0}^{R-1}
    \mathrm{wrightPolyCoeff}(A, a, k)\, n^{-1/4 - k/2}
    + O\!\left(\mathrm{e}^{2\sqrt{A n}} n^{-1/4 - R/2}\right)
  \quad (n \to \infty).
\] -/
theorem wrightCircleMethod
    {A Δ : ℝ} (hA : 0 < A) (hΔ : 0 < Δ) (R : ℕ)
    (c a : ℕ → ℂ) (L ξ : ℂ → ℂ)
    (hc_sum : ∀ q : ℂ, ‖q‖ < 1 → Summable fun n : ℕ ↦ c n * q ^ n)
    (hF_eq : ∀ᶠ z : ℂ in 𝓝[{z : ℂ | 0 < z.re ∧ |z.im| ≤ Δ * z.re}] 0,
      (∑' n : ℕ, c n * Complex.exp (-(n : ℂ) * z)) =
        z⁻¹ * Complex.exp ((A : ℂ) / z) * L z * ξ z)
    (hL_taylor : (fun z : ℂ ↦ L z - ∑ j ∈ Finset.range R, a j * z ^ j)
      =O[𝓝[{z : ℂ | 0 < z.re ∧ |z.im| ≤ Δ * z.re}] 0] fun z : ℂ ↦ ‖z‖ ^ R)
    (hξ_taylor : (fun z : ℂ ↦ ξ z - 1)
      =O[𝓝[{z : ℂ | 0 < z.re ∧ |z.im| ≤ Δ * z.re}] 0] fun z : ℂ ↦ ‖z‖ ^ R)
    (hF_minor : ∃ C_min ≥ 0, ∃ c_min > 0, ∀ᶠ y : ℝ in 𝓝[>] 0, ∀ t ∈ Icc (-Real.pi) Real.pi,
      Δ * y ≤ |t| →
        ‖∑' n : ℕ, c n * Complex.exp (-(n : ℂ) * ((y : ℂ) + (t : ℂ) * Complex.I))‖ ≤
          C_min * Real.exp ((A - c_min) / y)) :
    (fun n : ℕ ↦
      c n - Complex.exp (2 * (Real.sqrt (A * (n : ℝ)) : ℂ)) *
        ∑ k ∈ Finset.range R, wrightPolyCoeff A a k *
          (((n : ℝ) ^ (-(1 / 4 : ℝ) - (k : ℝ) / 2) : ℝ) : ℂ))
      =O[Filter.atTop]
        (fun n : ℕ ↦ Real.exp (2 * Real.sqrt (A * (n : ℝ))) *
          (n : ℝ) ^ (-(1 / 4 : ℝ) - (R : ℝ) / 2)) := by
  set S : Set ℂ := {z : ℂ | 0 < z.re ∧ |z.im| ≤ Δ * z.re}
  have hL_bd : L =O[𝓝[S] 0] (fun _ : ℂ ↦ (1 : ℝ)) := by
    have hpoly : (fun z : ℂ ↦ ∑ j ∈ Finset.range R, a j * z ^ j) =O[𝓝[S] 0]
        (fun _ : ℂ ↦ (1 : ℝ)) :=
      isBigO_finset_sum' fun j _ ↦
        ((continuousAt_const.mul (continuousAt_id.pow j)).tendsto.mono_left
          nhdsWithin_le_nhds).isBigO_one ℝ
    have hrem : (fun z : ℂ ↦ L z - ∑ j ∈ Finset.range R, a j * z ^ j) =O[𝓝[S] 0]
        (fun _ : ℂ ↦ (1 : ℝ)) :=
      hL_taylor.trans
        (((continuousAt_id.norm.pow R).tendsto.mono_left nhdsWithin_le_nhds).isBigO_one ℝ)
    simpa using hrem.add hpoly
  have hLξ_taylor : (fun z : ℂ ↦ L z * ξ z - ∑ j ∈ Finset.range R, a j * z ^ j) =O[𝓝[S] 0]
      (fun z : ℂ ↦ ‖z‖ ^ R) := by
    have h1 : (fun z : ℂ ↦ L z * (ξ z - 1)) =O[𝓝[S] 0] (fun z : ℂ ↦ ‖z‖ ^ R) := by
      simpa using hL_bd.mul hξ_taylor
    simpa [mul_sub, mul_one, add_sub_cancel] using hL_taylor.add h1
  have hF_approx : (fun z : ℂ ↦
        (∑' m : ℕ, c m * Complex.exp (-(m : ℂ) * z)) -
          z⁻¹ * Complex.exp ((A : ℂ) / z) * ∑ j ∈ Finset.range R, a j * z ^ j)
      =O[𝓝[S] 0] (fun z : ℂ ↦ ‖z⁻¹ * Complex.exp ((A : ℂ) / z)‖ * ‖z‖ ^ R) := by
    have hmul := ((Asymptotics.isBigO_refl (fun z : ℂ ↦ z⁻¹ * Complex.exp ((A : ℂ) / z))
      (𝓝[S] 0)).norm_right.mul hLξ_taylor)
    rw [Asymptotics.isBigO_iff] at hmul ⊢
    obtain ⟨C, hC⟩ := hmul
    refine ⟨C, ?_⟩
    filter_upwards [hF_eq, hC] with z hz hCz
    rw [hz]
    have hsub : z⁻¹ * Complex.exp ((A : ℂ) / z) * L z * ξ z -
          z⁻¹ * Complex.exp ((A : ℂ) / z) * ∑ j ∈ Finset.range R, a j * z ^ j =
        (z⁻¹ * Complex.exp ((A : ℂ) / z)) *
          (L z * ξ z - ∑ j ∈ Finset.range R, a j * z ^ j) := by ring
    rw [hsub]
    exact hCz
  rw [Asymptotics.isBigO_iff] at hF_approx
  obtain ⟨C_F, hCF_ev⟩ := hF_approx
  have hCF0 : 0 ≤ C_F := by
    have hz_ev := (stolz_sector_eventually hA hΔ hCF_ev).and (eventually_ge_atTop 1)
    obtain ⟨n, hn_u, hn1⟩ := hz_ev.exists
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hy_p : 0 < Real.sqrt (A / (n : ℝ)) := Real.sqrt_pos.mpr (div_pos hA hn_pos)
    have h0 := hn_u 0 ⟨by linarith, by linarith⟩
    have hpos : 0 < ‖‖((Real.sqrt (A / (n : ℝ)) : ℂ) * (1 + (0 : ℝ) * Complex.I))⁻¹ *
        Complex.exp ((A : ℂ) / ((Real.sqrt (A / (n : ℝ)) : ℂ) * (1 + (0 : ℝ) * Complex.I)))‖ *
        ‖(Real.sqrt (A / (n : ℝ)) : ℂ) * (1 + (0 : ℝ) * Complex.I)‖ ^ R‖ := by
      have hz0 : (Real.sqrt (A / (n : ℝ)) : ℂ) * (1 + ((0 : ℝ) : ℂ) * Complex.I) ≠ 0 := by
        simpa using Complex.ofReal_ne_zero.mpr hy_p.ne'
      rw [Real.norm_of_nonneg (by positivity)]
      exact mul_pos (norm_pos_iff.mpr (mul_ne_zero (inv_ne_zero hz0) (Complex.exp_ne_zero _)))
        (pow_pos (norm_pos_iff.mpr hz0) R)
    exact nonneg_of_mul_nonneg_left (le_trans (norm_nonneg _) h0) hpos
  have h_stolz_bd := stolz_sector_eventually hA hΔ hCF_ev
  have hy_small : ∀ᶠ n : ℕ in Filter.atTop, Δ * Real.sqrt (A / (n : ℝ)) ≤ Real.pi := by
    have hlim : Filter.Tendsto (fun n : ℕ ↦ Δ * Real.sqrt (A / (n : ℝ))) Filter.atTop (𝓝 0) := by
      have h0 : Filter.Tendsto (fun n : ℕ ↦ A / (n : ℝ)) Filter.atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      simpa [Real.sqrt_zero, mul_zero] using
        tendsto_const_nhds.mul (Real.continuous_sqrt.continuousAt.tendsto.comp h0)
    exact hlim.eventually (ge_mem_nhds Real.pi_pos)
  let E_rem : ℕ → ℝ → ℂ := fun n u ↦
    let y : ℝ := Real.sqrt (A / (n : ℝ))
    let z : ℂ := (y : ℂ) * (1 + (u : ℂ) * Complex.I)
    (y : ℂ) * ((∑' m : ℕ, c m * Complex.exp (-(m : ℂ) * z)) -
        z⁻¹ * Complex.exp ((A : ℂ) / z) * ∑ j ∈ Finset.range R, a j * z ^ j) *
      Complex.exp ((n : ℂ) * z)
  have hE_int : ∀ᶠ n : ℕ in Filter.atTop, IntervalIntegrable (E_rem n) volume (-Δ) Δ := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    set y : ℝ := Real.sqrt (A / (n : ℝ))
    have hy_pos : 0 < y := Real.sqrt_pos.mpr (div_pos hA hn_pos)
    have h1 : Continuous fun u : ℝ ↦
        ∑' m : ℕ, c m * Complex.exp (-(m : ℂ) * ((y : ℂ) - (-(y * u) : ℝ) * Complex.I)) :=
      (continuous_tsum_cexp_circle hc_sum hy_pos).comp (continuous_const.mul continuous_id).neg
    have hsum_cont : Continuous fun u : ℝ ↦
        ∑ j ∈ Finset.range R, a j * ((y : ℂ) * (1 + (u : ℂ) * Complex.I)) ^ j := by
      clear * -
      induction R with
      | zero => simp [continuous_const]
      | succ R ih => simp_rw [Finset.sum_range_succ]; exact ih.add (by fun_prop)
    have h2 : Continuous fun u : ℝ ↦
        ((y : ℂ) * (1 + (u : ℂ) * Complex.I))⁻¹ *
          Complex.exp ((A : ℂ) / ((y : ℂ) * (1 + (u : ℂ) * Complex.I))) *
          ∑ j ∈ Finset.range R, a j * ((y : ℂ) * (1 + (u : ℂ) * Complex.I)) ^ j := by
      refine (Continuous.mul ?_ hsum_cont)
      have hne : ∀ u : ℝ, (y : ℂ) * (1 + (u : ℂ) * Complex.I) ≠ 0 := fun u h0 ↦ by
        have := congrArg Complex.re h0
        simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
          Complex.one_re, Complex.I_re, Complex.I_im, mul_zero, sub_zero, add_zero, zero_mul,
          mul_one, Complex.zero_re] at this
        linarith
      refine (Continuous.inv₀ (by fun_prop) hne).mul
        (Complex.continuous_exp.comp (Continuous.div continuous_const (by fun_prop) hne))
    have heq : (fun u : ℝ ↦ E_rem n u) = fun u : ℝ ↦
        (y : ℂ) * ((∑' m : ℕ, c m *
            Complex.exp (-(m : ℂ) * ((y : ℂ) - (-(y * u) : ℝ) * Complex.I))) -
          ((y : ℂ) * (1 + (u : ℂ) * Complex.I))⁻¹ *
            Complex.exp ((A : ℂ) / ((y : ℂ) * (1 + (u : ℂ) * Complex.I))) *
            ∑ j ∈ Finset.range R, a j * ((y : ℂ) * (1 + (u : ℂ) * Complex.I)) ^ j) *
          Complex.exp ((n : ℂ) * ((y : ℂ) * (1 + (u : ℂ) * Complex.I))) := by
      ext u; dsimp only [E_rem]
      rw [show (y : ℂ) * (1 + (u : ℂ) * Complex.I) = (y : ℂ) - (-(y * u) : ℝ) * Complex.I by
        push_cast; ring]
    change IntervalIntegrable (fun u ↦ E_rem n u) volume (-Δ) Δ
    rw [heq]
    exact ((continuous_const.mul (h1.sub h2)).mul (by fun_prop)).intervalIntegrable _ _
  have hE_bd : ∃ C ≥ 0, ∀ᶠ n : ℕ in Filter.atTop, ∀ u ∈ Icc (-Δ) Δ,
      ‖E_rem n u‖ ≤ C * (Real.sqrt (A / (n : ℝ))) ^ R *
        Real.exp (Real.sqrt (A * (n : ℝ)) * (2 - u ^ 2 / (1 + Δ ^ 2))) := by
    refine ⟨C_F * Real.sqrt (1 + Δ ^ 2) ^ R, mul_nonneg hCF0 (by positivity), ?_⟩
    filter_upwards [eventually_ge_atTop 1, h_stolz_bd] with n hn hstolz
    intro u hu
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    set y : ℝ := Real.sqrt (A / (n : ℝ))
    set M : ℝ := Real.sqrt (A * (n : ℝ))
    have hy_pos : 0 < y := Real.sqrt_pos.mpr (div_pos hA hn_pos)
    set z : ℂ := (y : ℂ) * (1 + (u : ℂ) * Complex.I)
    have hnorm1 : ‖1 + (u : ℂ) * Complex.I‖ = Real.sqrt (1 + u ^ 2) := by
      rw [Complex.norm_eq_sqrt_sq_add_sq]; simp [one_pow]
    have hnorm_z : ‖z‖ = Real.sqrt (1 + u ^ 2) * y := by
      dsimp only [z]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hy_pos.le, hnorm1, mul_comm]
    have hnorm_ge_y : y ≤ ‖z‖ := by
      rw [hnorm_z]
      exact le_mul_of_one_le_left hy_pos.le (Real.one_le_sqrt.mpr (by nlinarith [sq_nonneg u]))
    have hnorm_le_D : ‖z‖ ≤ Real.sqrt (1 + Δ ^ 2) * y := by
      rw [hnorm_z]
      exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (by nlinarith [hu.1, hu.2])) hy_pos.le
    have hre_sum : ((A : ℂ) / z + (n : ℂ) * z).re =
        M * (1 + (1 + u ^ 2)⁻¹) := by
      have hz_inv : z⁻¹ = ((y * (1 + u ^ 2))⁻¹ : ℝ) * (1 - (u : ℂ) * Complex.I) := by
        dsimp only [z]
        apply inv_eq_of_mul_eq_one_right
        have hden : ((y * (1 + u ^ 2) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
        rw [Complex.ofReal_inv, Complex.ofReal_mul]
        push_cast
        have h1 : (y : ℂ) * (1 + (u : ℂ) * Complex.I) *
            (((y : ℂ) * (1 + (u : ℂ) ^ 2))⁻¹ * (1 - (u : ℂ) * Complex.I)) =
            ((y : ℂ) * ((1 + (u : ℂ) * Complex.I) * (1 - (u : ℂ) * Complex.I))) /
              ((y : ℂ) * (1 + (u : ℂ) ^ 2)) := by ring
        rw [h1]
        have hprod : (1 + (u : ℂ) * Complex.I) * (1 - (u : ℂ) * Complex.I) = 1 + (u : ℂ) ^ 2 := by
          linear_combination -((u : ℂ) ^ 2) * Complex.I_sq
        rw [hprod, div_self]
        push_cast at hden; exact hden
      have hre1 : ((A : ℂ) / z).re = A / (y * (1 + u ^ 2)) := by
        rw [div_eq_mul_inv, hz_inv]
        simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re,
          Complex.one_re, Complex.I_re, Complex.I_im, mul_zero, sub_zero, zero_mul, mul_one]
        ring
      have hre2 : ((n : ℂ) * z).re = (n : ℝ) * y := by
        dsimp only [z]; simp
      have hAy : A / y = M := by
        dsimp only [y, M]
        rw [Real.sqrt_div hA.le, div_div_eq_mul_div, Real.sqrt_mul hA.le]
        have hsA : Real.sqrt A ≠ 0 := (Real.sqrt_pos.mpr hA).ne'
        have hsn : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
        field_simp [hsA, hsn]; rw [Real.sq_sqrt hA.le]
      have hny : (n : ℝ) * y = M := by
        dsimp only [y, M]
        rw [Real.sqrt_div hA.le, Real.sqrt_mul hA.le]
        have hsn : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
        field_simp [hsn]; rw [Real.sq_sqrt hn_pos.le]
      rw [Complex.add_re, hre1, hre2, hny, div_mul_eq_div_div, hAy]
      ring
    have hre_le : ((A : ℂ) / z + (n : ℂ) * z).re ≤ M * (2 - u ^ 2 / (1 + Δ ^ 2)) := by
      rw [hre_sum]
      refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
      have h1u : 1 + (1 + u ^ 2)⁻¹ = 2 - u ^ 2 / (1 + u ^ 2) := by
        field_simp [(by positivity : 1 + u ^ 2 ≠ 0)]; ring
      rw [h1u]
      have husq : u ^ 2 / (1 + Δ ^ 2) ≤ u ^ 2 / (1 + u ^ 2) :=
        div_le_div_of_nonneg_left (sq_nonneg u) (by positivity) (by nlinarith [hu.1, hu.2])
      linarith
    have hCF_u := hstolz u hu
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (pow_nonneg (norm_nonneg _) R)),
      norm_mul, norm_inv] at hCF_u
    dsimp only [E_rem]
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hy_pos.le]
    calc y * ‖(∑' m : ℕ, c m * Complex.exp (-(m : ℂ) * z)) -
            z⁻¹ * Complex.exp ((A : ℂ) / z) * ∑ j ∈ Finset.range R, a j * z ^ j‖ *
          ‖Complex.exp ((n : ℂ) * z)‖
        ≤ y * (C_F * (‖z‖⁻¹ * ‖Complex.exp ((A : ℂ) / z)‖ * ‖z‖ ^ R)) *
            ‖Complex.exp ((n : ℂ) * z)‖ := by
            gcongr
      _ = C_F * (y * ‖z‖⁻¹) * ‖z‖ ^ R *
            (‖Complex.exp ((A : ℂ) / z)‖ * ‖Complex.exp ((n : ℂ) * z)‖) := by ring
      _ ≤ C_F * 1 * (Real.sqrt (1 + Δ ^ 2) * y) ^ R *
            Real.exp (M * (2 - u ^ 2 / (1 + Δ ^ 2))) := by
            have hyz : y * ‖z‖⁻¹ ≤ 1 := by
              rw [mul_comm, ← div_eq_inv_mul]
              exact div_le_one_of_le₀ hnorm_ge_y (norm_nonneg z)
            have hexp_prod : ‖Complex.exp ((A : ℂ) / z)‖ * ‖Complex.exp ((n : ℂ) * z)‖ ≤
                Real.exp (M * (2 - u ^ 2 / (1 + Δ ^ 2))) := by
              rw [← norm_mul, ← Complex.exp_add, Complex.norm_exp]
              exact Real.exp_le_exp.mpr hre_le
            have hz_pow : ‖z‖ ^ R ≤ (Real.sqrt (1 + Δ ^ 2) * y) ^ R :=
              pow_le_pow_left₀ (norm_nonneg _) hnorm_le_D R
            gcongr
      _ = C_F * Real.sqrt (1 + Δ ^ 2) ^ R * y ^ R * Real.exp (M * (2 - u ^ 2 / (1 + Δ ^ 2))) := by
            rw [mul_pow]; ring
  have hE_bigO := major_arc_error_isBigO hA hΔ R hE_int hE_bd
  have hMinor := minor_arc_isBigO hA hΔ R c hF_minor
  have hSaddle_sum : (fun n : ℕ ↦
        (1 / (2 * Real.pi : ℂ)) *
          (∑ j ∈ Finset.range R, a j * ((Real.sqrt (A / (n : ℝ)) : ℂ) ^ j *
            ∫ u in (-Δ)..Δ, (1 + (u : ℂ) * Complex.I) ^ ((j : ℤ) - 1) *
              Complex.exp ((Real.sqrt (A * (n : ℝ)) : ℂ) *
                ((1 + (u : ℂ) * Complex.I) + (1 + (u : ℂ) * Complex.I)⁻¹)))) -
          Complex.exp (2 * (Real.sqrt (A * (n : ℝ)) : ℂ)) *
            ∑ k ∈ Finset.range R, wrightPolyCoeff A a k *
              (((n : ℝ) ^ (-(1 / 4 : ℝ) - (k : ℝ) / 2) : ℝ) : ℂ))
      =O[Filter.atTop]
        (fun n : ℕ ↦ Real.exp (2 * Real.sqrt (A * (n : ℝ))) *
          (n : ℝ) ^ (-(1 / 4 : ℝ) - (R : ℝ) / 2)) := by
    have hM_tend : Filter.Tendsto (fun n : ℕ ↦ Real.sqrt (A * (n : ℝ))) Filter.atTop Filter.atTop :=
      Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hA)
    have h_each : ∀ j ∈ Finset.range R,
        (fun n : ℕ ↦ (1 / (2 * Real.pi : ℂ)) * (a j * ((Real.sqrt (A / (n : ℝ)) : ℂ) ^ j *
            ((∫ u in (-Δ)..Δ, (1 + (u : ℂ) * Complex.I) ^ ((j : ℤ) - 1) *
              Complex.exp ((Real.sqrt (A * (n : ℝ)) : ℂ) *
                ((1 + (u : ℂ) * Complex.I) + (1 + (u : ℂ) * Complex.I)⁻¹))) -
              Complex.exp (2 * (Real.sqrt (A * (n : ℝ)) : ℂ)) *
                ∑ r ∈ Finset.range (R - j),
                  ((2 * Real.pi * wrightCoeff 1 j r : ℝ) : ℂ) *
                    (((Real.sqrt (A * (n : ℝ))) ^ (-(1 / 2 : ℝ) - (r : ℝ)) : ℝ) : ℂ)))))
          =O[Filter.atTop]
            (fun n : ℕ ↦ Real.exp (2 * Real.sqrt (A * (n : ℝ))) *
              (n : ℝ) ^ (-(1 / 4 : ℝ) - (R : ℝ) / 2)) := fun j hj ↦ by
      have hs := (isBigO_saddle_integral hΔ j (R - j)).comp_tendsto hM_tend
      have hyM : (fun n : ℕ ↦ Real.sqrt (A / (n : ℝ)) ^ j *
            (Real.exp (2 * Real.sqrt (A * (n : ℝ))) *
              Real.sqrt (A * (n : ℝ)) ^ (-(1 / 2 : ℝ) - ((R - j : ℕ) : ℝ))))
          =O[Filter.atTop]
            (fun n : ℕ ↦ Real.exp (2 * Real.sqrt (A * (n : ℝ))) *
              (n : ℝ) ^ (-(1 / 4 : ℝ) - (R : ℝ) / 2)) := by
        rw [Asymptotics.isBigO_iff]
        refine ⟨A ^ ((j : ℝ) / 2) * A ^ (-(1 / 4 : ℝ) - ((R - j : ℕ) : ℝ) / 2), ?_⟩
        filter_upwards [eventually_ge_atTop 1] with n hn
        have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
        have hjR : j ≤ R := (Finset.mem_range.mp hj).le
        have hy : Real.sqrt (A / (n : ℝ)) ^ j =
            A ^ ((j : ℝ) / 2) * (n : ℝ) ^ (-(j : ℝ) / 2) := by
          rw [← Real.rpow_natCast, Real.sqrt_eq_rpow, ← Real.rpow_mul (div_pos hA hn_pos).le,
            div_eq_mul_inv, Real.mul_rpow hA.le (inv_nonneg.mpr hn_pos.le),
            Real.inv_rpow hn_pos.le, ← Real.rpow_neg hn_pos.le]
          congr 2 <;> ring
        have hM : Real.sqrt (A * (n : ℝ)) ^ (-(1 / 2 : ℝ) - ((R - j : ℕ) : ℝ)) =
            A ^ (-(1 / 4 : ℝ) - ((R - j : ℕ) : ℝ) / 2) *
              (n : ℝ) ^ (-(1 / 4 : ℝ) - ((R - j : ℕ) : ℝ) / 2) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (mul_pos hA hn_pos).le,
            Real.mul_rpow hA.le hn_pos.le]
          congr 2 <;> ring
        rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), hy, hM]
        have hpow_eq : (n : ℝ) ^ (-(j : ℝ) / 2) * (n : ℝ) ^ (-(1 / 4 : ℝ) - ((R - j : ℕ) : ℝ) / 2) =
            (n : ℝ) ^ (-(1 / 4 : ℝ) - (R : ℝ) / 2) := by
          rw [← Real.rpow_add hn_pos]
          congr 1; rw [Nat.cast_sub hjR]; ring
        calc A ^ ((j : ℝ) / 2) * (n : ℝ) ^ (-(j : ℝ) / 2) *
              (Real.exp (2 * Real.sqrt (A * (n : ℝ))) *
                (A ^ (-(1 / 4 : ℝ) - ((R - j : ℕ) : ℝ) / 2) *
                  (n : ℝ) ^ (-(1 / 4 : ℝ) - ((R - j : ℕ) : ℝ) / 2)))
            = (A ^ ((j : ℝ) / 2) * A ^ (-(1 / 4 : ℝ) - ((R - j : ℕ) : ℝ) / 2)) *
                (Real.exp (2 * Real.sqrt (A * (n : ℝ))) *
                  ((n : ℝ) ^ (-(j : ℝ) / 2) *
                    (n : ℝ) ^ (-(1 / 4 : ℝ) - ((R - j : ℕ) : ℝ) / 2))) := by ring
          _ ≤ _ := by rw [hpow_eq]
      have hs' : (fun n : ℕ ↦
            (∫ u in (-Δ)..Δ, (1 + (u : ℂ) * Complex.I) ^ ((j : ℤ) - 1) *
              Complex.exp ((Real.sqrt (A * (n : ℝ)) : ℂ) *
                ((1 + (u : ℂ) * Complex.I) + (1 + (u : ℂ) * Complex.I)⁻¹))) -
              Complex.exp (2 * (Real.sqrt (A * (n : ℝ)) : ℂ)) *
                ∑ r ∈ Finset.range (R - j),
                  ((2 * Real.pi * wrightCoeff 1 j r : ℝ) : ℂ) *
                    (((Real.sqrt (A * (n : ℝ))) ^ (-(1 / 2 : ℝ) - (r : ℝ)) : ℝ) : ℂ))
          =O[Filter.atTop]
            (fun n : ℕ ↦ Real.exp (2 * Real.sqrt (A * (n : ℝ))) *
              Real.sqrt (A * (n : ℝ)) ^ (-(1 / 2 : ℝ) - ((R - j : ℕ) : ℝ))) := hs
      have h_mul :
          (fun n : ℕ ↦ (Real.sqrt (A / (n : ℝ)) : ℂ) ^ j *
            ((∫ u in (-Δ)..Δ, (1 + (u : ℂ) * Complex.I) ^ ((j : ℤ) - 1) *
              Complex.exp ((Real.sqrt (A * (n : ℝ)) : ℂ) *
                ((1 + (u : ℂ) * Complex.I) + (1 + (u : ℂ) * Complex.I)⁻¹))) -
              Complex.exp (2 * (Real.sqrt (A * (n : ℝ)) : ℂ)) *
                ∑ r ∈ Finset.range (R - j),
                  ((2 * Real.pi * wrightCoeff 1 j r : ℝ) : ℂ) *
                    (((Real.sqrt (A * (n : ℝ))) ^ (-(1 / 2 : ℝ) - (r : ℝ)) : ℝ) : ℂ)))
            =O[Filter.atTop]
              (fun n : ℕ ↦ Real.exp (2 * Real.sqrt (A * (n : ℝ))) *
                (n : ℝ) ^ (-(1 / 4 : ℝ) - (R : ℝ) / 2)) :=
        ((Asymptotics.isBigO_refl (fun n : ℕ ↦ (Real.sqrt (A / (n : ℝ)) : ℂ) ^ j)
          Filter.atTop).norm_right.mul hs').trans
          (hyM.congr' (Eventually.of_forall fun n ↦ by
            dsimp only
            rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)])
            (Eventually.of_forall fun _ ↦ rfl))
      exact (h_mul.const_mul_left (a j)).const_mul_left (1 / (2 * Real.pi : ℂ))
    have hsum := isBigO_finset_sum' h_each
    refine hsum.congr' ?_ (Eventually.of_forall fun _ ↦ rfl)
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have h_alg :
        (∑ j ∈ Finset.range R, (1 / (2 * Real.pi : ℂ)) * (a j * ((Real.sqrt (A / (n : ℝ)) : ℂ) ^ j *
            ((∫ u in (-Δ)..Δ, (1 + (u : ℂ) * Complex.I) ^ ((j : ℤ) - 1) *
              Complex.exp ((Real.sqrt (A * (n : ℝ)) : ℂ) *
                ((1 + (u : ℂ) * Complex.I) + (1 + (u : ℂ) * Complex.I)⁻¹))) -
              Complex.exp (2 * (Real.sqrt (A * (n : ℝ)) : ℂ)) *
                ∑ r ∈ Finset.range (R - j),
                  ((2 * Real.pi * wrightCoeff 1 j r : ℝ) : ℂ) *
                    (((Real.sqrt (A * (n : ℝ))) ^ (-(1 / 2 : ℝ) - (r : ℝ)) : ℝ) : ℂ))))) =
          (1 / (2 * Real.pi : ℂ)) *
            (∑ j ∈ Finset.range R, a j * ((Real.sqrt (A / (n : ℝ)) : ℂ) ^ j *
              ∫ u in (-Δ)..Δ, (1 + (u : ℂ) * Complex.I) ^ ((j : ℤ) - 1) *
                Complex.exp ((Real.sqrt (A * (n : ℝ)) : ℂ) *
                  ((1 + (u : ℂ) * Complex.I) + (1 + (u : ℂ) * Complex.I)⁻¹)))) -
            ∑ j ∈ Finset.range R, a j * ((Real.sqrt (A / (n : ℝ)) : ℂ) ^ j *
              Complex.exp (2 * (Real.sqrt (A * (n : ℝ)) : ℂ)) *
                ∑ r ∈ Finset.range (R - j),
                  ((wrightCoeff 1 j r : ℝ) : ℂ) *
                    (((Real.sqrt (A * (n : ℝ))) ^ (-(1 / 2 : ℝ) - (r : ℝ)) : ℝ) : ℂ)) := by
      have hpi : (2 * Real.pi : ℂ) ≠ 0 :=
        mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')
      have hsub_term : ∀ j : ℕ,
          (1 / (2 * Real.pi : ℂ)) * (a j * ((Real.sqrt (A / (n : ℝ)) : ℂ) ^ j *
            ((∫ u in (-Δ)..Δ, (1 + (u : ℂ) * Complex.I) ^ ((j : ℤ) - 1) *
              Complex.exp ((Real.sqrt (A * (n : ℝ)) : ℂ) *
                ((1 + (u : ℂ) * Complex.I) + (1 + (u : ℂ) * Complex.I)⁻¹))) -
              Complex.exp (2 * (Real.sqrt (A * (n : ℝ)) : ℂ)) *
                ∑ r ∈ Finset.range (R - j),
                  ((2 * Real.pi * wrightCoeff 1 j r : ℝ) : ℂ) *
                    (((Real.sqrt (A * (n : ℝ))) ^ (-(1 / 2 : ℝ) - (r : ℝ)) : ℝ) : ℂ)))) =
            (1 / (2 * Real.pi : ℂ)) * (a j * ((Real.sqrt (A / (n : ℝ)) : ℂ) ^ j *
              ∫ u in (-Δ)..Δ, (1 + (u : ℂ) * Complex.I) ^ ((j : ℤ) - 1) *
                Complex.exp ((Real.sqrt (A * (n : ℝ)) : ℂ) *
                  ((1 + (u : ℂ) * Complex.I) + (1 + (u : ℂ) * Complex.I)⁻¹)))) -
              a j * ((Real.sqrt (A / (n : ℝ)) : ℂ) ^ j *
                Complex.exp (2 * (Real.sqrt (A * (n : ℝ)) : ℂ)) *
                  ∑ r ∈ Finset.range (R - j),
                    ((wrightCoeff 1 j r : ℝ) : ℂ) *
                      (((Real.sqrt (A * (n : ℝ))) ^ (-(1 / 2 : ℝ) - (r : ℝ)) : ℝ) : ℂ)) :=
        fun j ↦ by
        rw [mul_sub, mul_sub, mul_sub]
        congr 1
        simp_rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        push_cast; field_simp [hpi]
      rw [Finset.sum_congr rfl fun j _ ↦ hsub_term j, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [h_alg, wrightPolyCoeff_triangle_sum hA R a n hn_pos]
  have h_decomp : ∀ᶠ n : ℕ in Filter.atTop,
      c n - Complex.exp (2 * (Real.sqrt (A * (n : ℝ)) : ℂ)) *
          ∑ k ∈ Finset.range R, wrightPolyCoeff A a k *
            (((n : ℝ) ^ (-(1 / 4 : ℝ) - (k : ℝ) / 2) : ℝ) : ℂ) =
        (1 / (2 * Real.pi : ℂ)) * (∫ u in (-Δ)..Δ, E_rem n u) +
          ((1 / (2 * Real.pi : ℂ)) *
            ((∫ t in (-Real.pi)..(-Δ * Real.sqrt (A / (n : ℝ))),
                (∑' m : ℕ, c m *
                  Complex.exp (-(m : ℂ) * ((Real.sqrt (A / (n : ℝ)) : ℂ) - (t : ℂ) * Complex.I))) *
                  Complex.exp ((n : ℂ) * ((Real.sqrt (A / (n : ℝ)) : ℂ) - (t : ℂ) * Complex.I))) +
              (∫ t in (Δ * Real.sqrt (A / (n : ℝ)))..Real.pi,
                (∑' m : ℕ, c m *
                  Complex.exp (-(m : ℂ) * ((Real.sqrt (A / (n : ℝ)) : ℂ) - (t : ℂ) * Complex.I))) *
                  Complex.exp ((n : ℂ) * ((Real.sqrt (A / (n : ℝ)) : ℂ) - (t : ℂ) * Complex.I))))) +
          ((1 / (2 * Real.pi : ℂ)) *
            (∑ j ∈ Finset.range R, a j * ((Real.sqrt (A / (n : ℝ)) : ℂ) ^ j *
              ∫ u in (-Δ)..Δ, (1 + (u : ℂ) * Complex.I) ^ ((j : ℤ) - 1) *
                Complex.exp ((Real.sqrt (A * (n : ℝ)) : ℂ) *
                  ((1 + (u : ℂ) * Complex.I) + (1 + (u : ℂ) * Complex.I)⁻¹)))) -
            Complex.exp (2 * (Real.sqrt (A * (n : ℝ)) : ℂ)) *
              ∑ k ∈ Finset.range R, wrightPolyCoeff A a k *
                (((n : ℝ) ^ (-(1 / 4 : ℝ) - (k : ℝ) / 2) : ℝ) : ℂ)) := by
    filter_upwards [eventually_ge_atTop 1, hy_small, hE_int] with n hn hΔy hInt_E
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    set y : ℝ := Real.sqrt (A / (n : ℝ))
    set M : ℝ := Real.sqrt (A * (n : ℝ))
    have hy_pos : 0 < y := Real.sqrt_pos.mpr (div_pos hA hn_pos)
    have hf_cont : Continuous fun t : ℝ ↦
        (∑' m : ℕ, c m * Complex.exp (-(m : ℂ) * ((y : ℂ) - (t : ℂ) * Complex.I))) *
          Complex.exp ((n : ℂ) * ((y : ℂ) - (t : ℂ) * Complex.I)) :=
      (continuous_tsum_cexp_circle hc_sum hy_pos).mul (by fun_prop)
    have hsplit := circleIntegral_split_major_minor (hf_cont.intervalIntegrable _ _) hy_pos
      (mul_nonneg hΔ.le hy_pos.le) hΔy
    have hc_eq := cauchy_coeff_eq_circleIntegral hc_sum hy_pos n
    rw [hsplit] at hc_eq
    let P_int : ℝ → ℂ := fun u ↦
      (y : ℂ) * (((y : ℂ) * (1 + (u : ℂ) * Complex.I))⁻¹ *
        Complex.exp ((A : ℂ) / ((y : ℂ) * (1 + (u : ℂ) * Complex.I))) *
        ∑ j ∈ Finset.range R, a j * ((y : ℂ) * (1 + (u : ℂ) * Complex.I)) ^ j) *
        Complex.exp ((n : ℂ) * ((y : ℂ) * (1 + (u : ℂ) * Complex.I)))
    have hP_int_able : IntervalIntegrable P_int volume (-Δ) Δ := by
      have hsum_cont : Continuous fun u : ℝ ↦
          ∑ j ∈ Finset.range R, a j * ((y : ℂ) * (1 + (u : ℂ) * Complex.I)) ^ j := by
        clear * -
        induction R with
        | zero => simp [continuous_const]
        | succ R ih => simp_rw [Finset.sum_range_succ]; exact ih.add (by fun_prop)
      have hne : ∀ u : ℝ, (y : ℂ) * (1 + (u : ℂ) * Complex.I) ≠ 0 := fun u h0 ↦ by
        have := congrArg Complex.re h0
        simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
          Complex.one_re, Complex.I_re, Complex.I_im, mul_zero, sub_zero, add_zero, zero_mul,
          mul_one, Complex.zero_re] at this
        linarith
      have h_inv_cont : Continuous fun u : ℝ ↦ ((y : ℂ) * (1 + (u : ℂ) * Complex.I))⁻¹ :=
        Continuous.inv₀ (by fun_prop) hne
      have h_expA_cont : Continuous fun u : ℝ ↦
          Complex.exp ((A : ℂ) / ((y : ℂ) * (1 + (u : ℂ) * Complex.I))) :=
        Complex.continuous_exp.comp
          (Continuous.div (continuous_const : Continuous fun _ : ℝ ↦ (A : ℂ)) (by fun_prop) hne)
      have h_exp_cont : Continuous fun u : ℝ ↦
          Complex.exp ((n : ℂ) * ((y : ℂ) * (1 + (u : ℂ) * Complex.I))) := by fun_prop
      have hP_cont : Continuous P_int := by
        dsimp only [P_int]
        exact ((continuous_const.mul ((h_inv_cont.mul h_expA_cont).mul hsum_cont)).mul h_exp_cont)
      exact hP_cont.intervalIntegrable (-Δ) Δ
    have hP_eval : (∫ u in (-Δ)..Δ, P_int u) =
        ∑ j ∈ Finset.range R, a j * ((y : ℂ) ^ j *
          ∫ u in (-Δ)..Δ, (1 + (u : ℂ) * Complex.I) ^ ((j : ℤ) - 1) *
            Complex.exp ((M : ℂ) *
              ((1 + (u : ℂ) * Complex.I) + (1 + (u : ℂ) * Complex.I)⁻¹))) := by
      have hsum_fn : ∀ u : ℝ, P_int u = ∑ j ∈ Finset.range R,
          (a j * (y : ℂ) ^ j) * ((1 + (u : ℂ) * Complex.I) ^ ((j : ℤ) - 1) *
            Complex.exp ((M : ℂ) *
              ((1 + (u : ℂ) * Complex.I) + (1 + (u : ℂ) * Complex.I)⁻¹))) := fun u ↦ by
        have hy_ne : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy_pos.ne'
        have hw_ne : (1 + (u : ℂ) * Complex.I) ≠ 0 := fun h0 ↦ by
          have := congrArg Complex.re h0; simp at this
        have harg : (A : ℂ) / ((y : ℂ) * (1 + (u : ℂ) * Complex.I)) +
              (n : ℂ) * ((y : ℂ) * (1 + (u : ℂ) * Complex.I)) =
            (M : ℂ) * ((1 + (u : ℂ) * Complex.I) + (1 + (u : ℂ) * Complex.I)⁻¹) := by
          have hAy : A / y = M := by
            dsimp only [y, M]
            rw [Real.sqrt_div hA.le, div_div_eq_mul_div, Real.sqrt_mul hA.le]
            have hsA : Real.sqrt A ≠ 0 := (Real.sqrt_pos.mpr hA).ne'
            have hsn : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
            field_simp [hsA, hsn]; rw [Real.sq_sqrt hA.le]
          have hny : (n : ℝ) * y = M := by
            dsimp only [y, M]
            rw [Real.sqrt_div hA.le, Real.sqrt_mul hA.le]
            have hsn : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
            field_simp [hsn]; rw [Real.sq_sqrt hn_pos.le]
          have hAyC : (A : ℂ) / (y : ℂ) = (M : ℂ) := by
            rw [← Complex.ofReal_div, hAy]
          have hnyC : (n : ℂ) * (y : ℂ) = (M : ℂ) := by
            rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul, hny]
          rw [div_mul_eq_div_div, hAyC, ← mul_assoc ((n : ℂ)), hnyC, div_eq_mul_inv, mul_add]
          ring
        have hpow_j : ∀ j : ℕ,
            (y : ℂ) * (((y : ℂ) * (1 + (u : ℂ) * Complex.I))⁻¹ *
              ((y : ℂ) * (1 + (u : ℂ) * Complex.I)) ^ j) =
              (y : ℂ) ^ j * (1 + (u : ℂ) * Complex.I) ^ ((j : ℤ) - 1) := fun j ↦ by
          rw [mul_inv, mul_pow]
          have h2 : (1 + (u : ℂ) * Complex.I)⁻¹ * (1 + (u : ℂ) * Complex.I) ^ j =
              (1 + (u : ℂ) * Complex.I) ^ ((j : ℤ) - 1) := by
            rw [← zpow_natCast, ← zpow_neg_one, ← zpow_add₀ hw_ne, sub_eq_add_neg,
              add_comm (-1 : ℤ) (j : ℤ)]
          calc (y : ℂ) * ((y : ℂ)⁻¹ * (1 + (u : ℂ) * Complex.I)⁻¹ *
                ((y : ℂ) ^ j * (1 + (u : ℂ) * Complex.I) ^ j))
              = ((y : ℂ) * (y : ℂ)⁻¹) * (y : ℂ) ^ j *
                  ((1 + (u : ℂ) * Complex.I)⁻¹ * (1 + (u : ℂ) * Complex.I) ^ j) := by ring
            _ = _ := by rw [mul_inv_cancel₀ hy_ne, one_mul, h2]
        dsimp only [P_int]
        simp only [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have h1 := hpow_j j
        calc (y : ℂ) * (((y : ℂ) * (1 + (u : ℂ) * Complex.I))⁻¹ *
              Complex.exp ((A : ℂ) / ((y : ℂ) * (1 + (u : ℂ) * Complex.I))) *
              (a j * ((y : ℂ) * (1 + (u : ℂ) * Complex.I)) ^ j)) *
            Complex.exp ((n : ℂ) * ((y : ℂ) * (1 + (u : ℂ) * Complex.I)))
            = a j * ((y : ℂ) * (((y : ℂ) * (1 + (u : ℂ) * Complex.I))⁻¹ *
                ((y : ℂ) * (1 + (u : ℂ) * Complex.I)) ^ j)) *
                (Complex.exp ((A : ℂ) / ((y : ℂ) * (1 + (u : ℂ) * Complex.I))) *
                  Complex.exp ((n : ℂ) * ((y : ℂ) * (1 + (u : ℂ) * Complex.I)))) := by ring
          _ = a j * ((y : ℂ) ^ j * (1 + (u : ℂ) * Complex.I) ^ ((j : ℤ) - 1)) *
                Complex.exp ((M : ℂ) *
                  ((1 + (u : ℂ) * Complex.I) + (1 + (u : ℂ) * Complex.I)⁻¹)) := by
              rw [h1, ← Complex.exp_add, harg]
          _ = _ := by ring
      simp_rw [hsum_fn]
      have h_int_j : ∀ j ∈ Finset.range R, IntervalIntegrable
          (fun u : ℝ ↦ (a j * (y : ℂ) ^ j) * ((1 + (u : ℂ) * Complex.I) ^ ((j : ℤ) - 1) *
            Complex.exp ((M : ℂ) *
              ((1 + (u : ℂ) * Complex.I) + (1 + (u : ℂ) * Complex.I)⁻¹)))) volume (-Δ) Δ :=
        fun j _ ↦ by
          have hw_ne : ∀ u : ℝ, (1 + (u : ℂ) * Complex.I) ≠ 0 := fun u h0 ↦ by
            have := congrArg Complex.re h0; simp at this
          have h_cont : Continuous (fun u : ℝ ↦
              (a j * (y : ℂ) ^ j) * ((1 + (u : ℂ) * Complex.I) ^ ((j : ℤ) - 1) *
                Complex.exp ((M : ℂ) *
                  ((1 + (u : ℂ) * Complex.I) + (1 + (u : ℂ) * Complex.I)⁻¹)))) :=
            continuous_const.mul ((Continuous.zpow₀ (by fun_prop) _ fun u ↦ Or.inl (hw_ne u)).mul
              (Complex.continuous_exp.comp (continuous_const.mul
                ((continuous_one.add (Complex.continuous_ofReal.mul continuous_const)).add
                  (Continuous.inv₀ (by fun_prop) hw_ne)))))
          exact h_cont.intervalIntegrable (-Δ) Δ
      rw [intervalIntegral.integral_finsetSum h_int_j]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [intervalIntegral.integral_const_mul, mul_assoc]
    have h_major_add :
        (∫ u in (-Δ)..Δ, (y : ℂ) * ((∑' m : ℕ, c m *
            Complex.exp (-(m : ℂ) * ((y : ℂ) - (-(y * u) : ℝ) * Complex.I))) *
            Complex.exp ((n : ℂ) * ((y : ℂ) - (-(y * u) : ℝ) * Complex.I)))) =
          (∫ u in (-Δ)..Δ, E_rem n u) + ∫ u in (-Δ)..Δ, P_int u := by
      rw [← intervalIntegral.integral_add hInt_E hP_int_able]
      refine intervalIntegral.integral_congr fun u _ ↦ ?_
      dsimp only [E_rem, P_int]
      have hz_eq : (y : ℂ) * (1 + (u : ℂ) * Complex.I) = (y : ℂ) - (-(y * u) : ℝ) * Complex.I := by
        push_cast; ring
      rw [hz_eq]; ring
    rw [hc_eq, h_major_add, hP_eval]
    ring
  exact ((hE_bigO.add hMinor).add hSaddle_sum).congr' (h_decomp.mono fun _ h ↦ h.symm)
    (Eventually.of_forall fun _ ↦ rfl)

/-- Specialization of `Asymptotics.wrightCircleMethod` when $\xi \equiv 1$ and the generating
function satisfies $F(\mathrm{e}^{-z}) = z^{-1} \mathrm{e}^{A/z} L(z)$ near $z = 0$ in the Stolz
sector $|\mathrm{Im}\, z| \le \Delta \mathrm{Re}\, z$. -/
theorem wrightCircleMethod_of_taylor
    {A Δ : ℝ} (hA : 0 < A) (hΔ : 0 < Δ) (R : ℕ)
    (c a : ℕ → ℂ) (L : ℂ → ℂ)
    (hc_sum : ∀ q : ℂ, ‖q‖ < 1 → Summable fun n : ℕ ↦ c n * q ^ n)
    (hF_eq : ∀ᶠ z : ℂ in 𝓝[{z : ℂ | 0 < z.re ∧ |z.im| ≤ Δ * z.re}] 0,
      (∑' n : ℕ, c n * Complex.exp (-(n : ℂ) * z)) =
        z⁻¹ * Complex.exp ((A : ℂ) / z) * L z)
    (hL_taylor : (fun z : ℂ ↦ L z - ∑ j ∈ Finset.range R, a j * z ^ j)
      =O[𝓝[{z : ℂ | 0 < z.re ∧ |z.im| ≤ Δ * z.re}] 0] fun z : ℂ ↦ ‖z‖ ^ R)
    (hF_minor : ∃ C_min ≥ 0, ∃ c_min > 0, ∀ᶠ y : ℝ in 𝓝[>] 0, ∀ t ∈ Icc (-Real.pi) Real.pi,
      Δ * y ≤ |t| →
        ‖∑' n : ℕ, c n * Complex.exp (-(n : ℂ) * ((y : ℂ) + (t : ℂ) * Complex.I))‖ ≤
          C_min * Real.exp ((A - c_min) / y)) :
    (fun n : ℕ ↦
      c n - Complex.exp (2 * (Real.sqrt (A * (n : ℝ)) : ℂ)) *
        ∑ k ∈ Finset.range R, wrightPolyCoeff A a k *
          (((n : ℝ) ^ (-(1 / 4 : ℝ) - (k : ℝ) / 2) : ℝ) : ℂ))
      =O[Filter.atTop]
        (fun n : ℕ ↦ Real.exp (2 * Real.sqrt (A * (n : ℝ))) *
          (n : ℝ) ^ (-(1 / 4 : ℝ) - (R : ℝ) / 2)) :=
  wrightCircleMethod hA hΔ R c a L (fun _ ↦ 1) hc_sum
    (hF_eq.mono fun _ h ↦ by simpa only [mul_one] using h)
    hL_taylor (by simp [Asymptotics.isBigO_zero]) hF_minor

/-- Leading-order specialization (`R = 1`) of `Asymptotics.wrightCircleMethod`:
$c_n = \frac{a_0}{2\sqrt{\pi} A^{1/4}} n^{-1/4} \mathrm{e}^{2\sqrt{A n}} +
O(n^{-3/4} \mathrm{e}^{2\sqrt{A n}})$. -/
theorem wrightCircleMethod_orderZero
    {A Δ : ℝ} (hA : 0 < A) (hΔ : 0 < Δ)
    (c : ℕ → ℂ) (a₀ : ℂ) (L ξ : ℂ → ℂ)
    (hc_sum : ∀ q : ℂ, ‖q‖ < 1 → Summable fun n : ℕ ↦ c n * q ^ n)
    (hF_eq : ∀ᶠ z : ℂ in 𝓝[{z : ℂ | 0 < z.re ∧ |z.im| ≤ Δ * z.re}] 0,
      (∑' n : ℕ, c n * Complex.exp (-(n : ℂ) * z)) =
        z⁻¹ * Complex.exp ((A : ℂ) / z) * L z * ξ z)
    (hL_taylor : (fun z : ℂ ↦ L z - a₀)
      =O[𝓝[{z : ℂ | 0 < z.re ∧ |z.im| ≤ Δ * z.re}] 0] fun z : ℂ ↦ ‖z‖)
    (hξ_taylor : (fun z : ℂ ↦ ξ z - 1)
      =O[𝓝[{z : ℂ | 0 < z.re ∧ |z.im| ≤ Δ * z.re}] 0] fun z : ℂ ↦ ‖z‖)
    (hF_minor : ∃ C_min ≥ 0, ∃ c_min > 0, ∀ᶠ y : ℝ in 𝓝[>] 0, ∀ t ∈ Icc (-Real.pi) Real.pi,
      Δ * y ≤ |t| →
        ‖∑' n : ℕ, c n * Complex.exp (-(n : ℂ) * ((y : ℂ) + (t : ℂ) * Complex.I))‖ ≤
          C_min * Real.exp ((A - c_min) / y)) :
    (fun n : ℕ ↦
      c n - Complex.exp (2 * (Real.sqrt (A * (n : ℝ)) : ℂ)) *
        (a₀ / ((2 * Real.sqrt Real.pi * A ^ (1 / 4 : ℝ) : ℝ) : ℂ) *
          (((n : ℝ) ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ)))
      =O[Filter.atTop]
        (fun n : ℕ ↦ Real.exp (2 * Real.sqrt (A * (n : ℝ))) *
          (n : ℝ) ^ (-(3 / 4 : ℝ))) := by
  have h := wrightCircleMethod hA hΔ 1 c (fun _ ↦ a₀) L ξ hc_sum hF_eq
    (by simpa using hL_taylor) (by simpa using hξ_taylor) hF_minor
  have hw0 : ((wrightCoeff A 0 0 : ℝ) : ℂ) =
      1 / ((2 * Real.sqrt Real.pi * A ^ (1 / 4 : ℝ) : ℝ) : ℂ) := by
    rw [wrightCoeff_zero_right, Real.sqrt_eq_rpow, ← Real.rpow_mul hA.le, Nat.cast_zero,
      show (1 / 2 : ℝ) * ((0 : ℝ) - 1 / 2) = -(1 / 4 : ℝ) by norm_num, Real.rpow_neg hA.le]
    push_cast; rw [div_eq_mul_inv, mul_inv]; ring
  refine h.congr' (Eventually.of_forall fun n ↦ ?_) (Eventually.of_forall fun n ↦ ?_)
  · simp only [Finset.range_one, Finset.sum_singleton, wrightPolyCoeff_zero, Nat.cast_zero,
      zero_div, sub_zero, hw0]
    ring
  · rw [show -(1 / 4 : ℝ) - ((1 : ℕ) : ℝ) / 2 = -(3 / 4 : ℝ) by norm_num]

end MainTheorem

end Asymptotics
