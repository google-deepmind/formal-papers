module

public import PaperLib.Analysis.FractionalCalculus.CaputoAutonomous

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Local and Global Existence for Autonomous Caputo Fractional Differential Systems

Existence and uniqueness of local and global strong Caputo solutions
$({}^C D_{0^+}^q y)(t) = f(y(t))$ of order $q \in (0, 1)$ on real Banach and Hilbert spaces via
Bielecki-weighted Picard iteration and smooth radial cutoff extension:
- Local existence/uniqueness (`ODE.existsUnique_isCaputoLocalSol_of_hasFDerivAt`),
- Global Lipschitz existence/uniqueness (`ODE.exists_isCaputoGlobalSol_of_hasFDerivAt_bounded`,
  `ODE.existsUnique_isCaputoGlobalSol_of_hasFDerivAt_bounded`),
- Global a priori bound existence/uniqueness (`ODE.exists_isCaputoGlobalSol_of_apriori_bound`,
  `ODE.existsUnique_isCaputoGlobalSol_of_apriori_bound`).

## References

* Gheorghe Ivan, *A general method for stability controllability in the theory of
  fractional-order differential systems*, arXiv:2210.12751 (2022) (source licensed under CC BY
  4.0).
-/

public section

namespace ODE

open Filter MeasureTheory Set
open scoped NNReal Real Topology

/-! ### 1. Bielecki Exponential Kernel Estimates and Uniform Geometric Convergence -/

private lemma rpow_mul_exp_neg_le_one {q x : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hx : 0 ≤ x) :
    x ^ q * Real.exp (-x) ≤ 1 := by
  have hxpow : x ^ q ≤ x + 1 := by
    rcases le_or_gt x 1 with hx1 | hx1
    · exact (Real.rpow_le_one hx hx1 hq0.le).trans (by linarith)
    · exact (Real.rpow_le_rpow_of_exponent_le hx1.le hq1.le).trans (by rw [Real.rpow_one]; linarith)
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos x)]
  exact hxpow.trans (Real.add_one_le_exp x)

private lemma rpow_sub_one_le_two {q u : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hu : 1 / 2 ≤ u) :
    u ^ (q - 1) ≤ 2 := by
  have h2 : (1 / 2 : ℝ) ^ (q - 1) = (2 : ℝ) ^ (1 - q) := by
    rw [one_div, ← Real.rpow_neg_one, ← Real.rpow_mul (by norm_num)]; ring_nf
  exact (Real.rpow_le_rpow_of_nonpos (by norm_num) hu (by linarith : q - 1 ≤ 0)).trans
    (h2 ▸ (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      (by linarith : 1 - q ≤ 1)).trans_eq (Real.rpow_one 2))

private lemma integral_exp_neg_mul_le {σ a b : ℝ} (hσ : 0 < σ) (ha : 0 ≤ a) :
    ∫ u in a..b, Real.exp (-σ * u) ≤ σ⁻¹ := by
  have hF : ∀ u ∈ uIcc a b,
      HasDerivAt (fun u : ℝ ↦ -Real.exp (-σ * u) / σ) (Real.exp (-σ * u)) u := fun u _ ↦
    ((((hasDerivAt_id u).const_mul (-σ)).congr_deriv (mul_one (-σ))).exp.neg.div_const
      σ).congr_deriv (by simp [hσ.ne'])
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
    (Continuous.intervalIntegrable (by fun_prop) a b),
    show -Real.exp (-σ * b) / σ - -Real.exp (-σ * a) / σ =
      (Real.exp (-σ * a) - Real.exp (-σ * b)) / σ by ring, ← one_div]
  exact div_le_div_of_nonneg_right
    (by linarith [Real.exp_le_one_iff.mpr (by nlinarith : -σ * a ≤ 0), Real.exp_pos (-σ * b)])
    hσ.le

private lemma integral_rpow_mul_exp_neg_le {q σ t : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hσ : 0 < σ) (ht : 0 ≤ t) :
    ∫ s in Ioo 0 t, (t - s) ^ (q - 1) * Real.exp (-σ * (t - s)) ≤ (1 / q + 1) * σ ^ (-q) := by
  have hint_u : IntervalIntegrable (fun u : ℝ ↦ u ^ (q - 1) * Real.exp (-σ * u)) volume 0 t :=
    (intervalIntegral.intervalIntegrable_rpow' (by linarith)).mul_continuousOn (by fun_prop)
  have hshift : ∫ s in Ioo 0 t, (t - s) ^ (q - 1) * Real.exp (-σ * (t - s)) =
      ∫ u in (0 : ℝ)..t, u ^ (q - 1) * Real.exp (-σ * u) := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht]
    simpa [sub_self] using intervalIntegral.integral_comp_sub_left
      (fun u : ℝ ↦ u ^ (q - 1) * Real.exp (-σ * u)) t (a := 0) (b := t)
  let c : ℝ := min t σ⁻¹; have hc0 : 0 ≤ c := le_min ht (inv_nonneg.mpr hσ.le)
  have hint1 := hint_u.mono_set (by
    rw [uIcc_of_le hc0, uIcc_of_le ht]; exact Icc_subset_Icc_right (min_le_left _ _))
  have hint2 := hint_u.mono_set (by
    rw [uIcc_of_le (min_le_left t σ⁻¹), uIcc_of_le ht]; exact Icc_subset_Icc_left hc0)
  rw [hshift, ← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
  have hpart1 : ∫ u in (0 : ℝ)..c, u ^ (q - 1) * Real.exp (-σ * u) ≤ (1 / q) * σ ^ (-q) := by
    have hle := intervalIntegral.integral_mono_on hc0 hint1
      (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := c) (r := q - 1) (by linarith))
      fun u hu ↦ mul_le_of_le_one_right (Real.rpow_nonneg hu.1 _)
        (Real.exp_le_one_iff.mpr (by nlinarith [hu.1]))
    have hcq : c ^ q ≤ σ ^ (-q) := (Real.rpow_le_rpow hc0 (min_le_right _ _) hq0.le).trans_eq
      (by rw [← Real.rpow_neg_one σ, ← Real.rpow_mul hσ.le]; ring_nf)
    rw [integral_rpow (Or.inl (by linarith)), sub_add_cancel, Real.zero_rpow hq0.ne',
      sub_zero] at hle
    exact hle.trans ((div_le_div_of_nonneg_right hcq hq0.le).trans_eq (by ring))
  have hpart2 : ∫ u in c..t, u ^ (q - 1) * Real.exp (-σ * u) ≤ σ ^ (-q) := by
    rcases le_or_gt t σ⁻¹ with htσ | hσt
    · simp only [show c = t from min_eq_left htσ, intervalIntegral.integral_same]
      exact Real.rpow_nonneg hσ.le _
    · have hc_eq : min t σ⁻¹ = σ⁻¹ := min_eq_right hσt.le
      rw [hc_eq] at hint2; simp only [show c = σ⁻¹ from hc_eq]
      have hcont : Continuous fun u : ℝ ↦ σ ^ (1 - q) * Real.exp (-σ * u) := by fun_prop
      have hle := intervalIntegral.integral_mono_on hσt.le hint2 (hcont.intervalIntegrable σ⁻¹ t)
        fun u hu ↦ mul_le_mul_of_nonneg_right ((Real.rpow_le_rpow_of_nonpos (inv_pos.mpr hσ)
          hu.1 (by linarith)).trans_eq (by
            rw [← Real.rpow_neg_one σ, ← Real.rpow_mul hσ.le]; ring_nf))
          (Real.exp_pos (-σ * u)).le
      rw [intervalIntegral.integral_const_mul] at hle
      exact hle.trans ((mul_le_mul_of_nonneg_left
        (integral_exp_neg_mul_le hσ (inv_nonneg.mpr hσ.le)) (Real.rpow_nonneg hσ.le _)).trans_eq
        (by rw [← Real.rpow_neg_one σ, ← Real.rpow_add hσ]; ring_nf))
  exact (add_le_add hpart1 hpart2).trans_eq (by ring)

private lemma integral_beta_exp_neg_le {q σ t : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hσ : 1 ≤ σ) (ht : 0 ≤ t) :
    ∫ θ in Ioo (0 : ℝ) 1,
      (1 - θ) ^ (q - 1) * θ ^ (q - 1) * t ^ q * Real.exp (-σ * (1 - θ) * t) ≤
        (4 / q + 2) * σ ^ (-q) := by
  have hσ0 : 0 < σ := lt_of_lt_of_le one_pos hσ
  let Fβ : ℝ → ℝ := fun θ ↦
    (1 - θ) ^ (q - 1) * θ ^ (q - 1) * t ^ q * Real.exp (-σ * (1 - θ) * t)
  have hint : IntervalIntegrable Fβ volume 0 1 :=
    ((TauCeti.intervalIntegrable_rpow_mul_one_sub_rpow (a := q) (b := q) hq0 hq0
      (u := 0) (v := 1)).mul_continuousOn (g := fun θ : ℝ ↦ t ^ q * Real.exp (-σ * (1 - θ) * t))
      (by fun_prop)).congr fun θ _ ↦ by dsimp [Fβ]; ring
  have hint1 : IntervalIntegrable Fβ volume 0 (1 / 2) := hint.mono_set (by
    rw [uIcc_of_le (by norm_num), uIcc_of_le zero_le_one]; exact Icc_subset_Icc_right (by norm_num))
  have hint2 : IntervalIntegrable Fβ volume (1 / 2) 1 := hint.mono_set (by
    rw [uIcc_of_le (by norm_num), uIcc_of_le zero_le_one]; exact Icc_subset_Icc_left (by norm_num))
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    ← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
  have hpart1 : ∫ θ in (0 : ℝ)..(1 / 2), Fβ θ ≤ (2 / q) * σ ^ (-q) := by
    have hle := intervalIntegral.integral_mono_on (by norm_num) hint1
      ((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1 / 2) (r := q - 1)
        (by linarith)).const_mul (2 * 2 ^ q * σ ^ (-q))) fun θ hθ ↦ by
        have htq : t ^ q * Real.exp (-(σ * t / 2)) ≤ 2 ^ q * σ ^ (-q) := by
          calc t ^ q * Real.exp (-(σ * t / 2))
              = (2 / σ) ^ q * ((σ * t / 2) ^ q * Real.exp (-(σ * t / 2))) := by
                rw [← mul_assoc, ← Real.mul_rpow (by positivity) (by positivity),
                  show (2 / σ) * (σ * t / 2) = t by field_simp [hσ0.ne']]
            _ ≤ (2 / σ) ^ q * 1 := mul_le_mul_of_nonneg_left
                (rpow_mul_exp_neg_le_one hq0 hq1 (by positivity)) (by positivity)
            _ = 2 ^ q * σ ^ (-q) := by
                rw [mul_one, Real.div_rpow (by norm_num) hσ0.le, Real.rpow_neg hσ0.le,
                  div_eq_mul_inv]
        have hprod := mul_le_mul (rpow_sub_one_le_two hq0 hq1 (by linarith [hθ.2] :
            (1 / 2 : ℝ) ≤ 1 - θ)) ((mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
            (by nlinarith [mul_nonneg hσ0.le ht, hθ.2] : -σ * (1 - θ) * t ≤ -(σ * t / 2)))
            (Real.rpow_nonneg ht _)).trans htq)
          (mul_nonneg (Real.rpow_nonneg ht _) (Real.exp_pos _).le) (by norm_num)
        exact ((mul_le_mul_of_nonneg_right hprod (Real.rpow_nonneg hθ.1 _)).trans_eq
          (by ring)).trans_eq' (by dsimp [Fβ]; ring)
    refine hle.trans_eq ?_
    rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith)), sub_add_cancel,
      Real.zero_rpow hq0.ne', sub_zero, one_div, Real.inv_rpow (by norm_num)]
    have hpos : (2 : ℝ) ^ q ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
    field_simp [hq0.ne', hpos]
  have hpart2 : ∫ θ in (1 / 2 : ℝ)..1, Fβ θ ≤ (2 / q + 2) * σ ^ (-q) := by
    have h0 := ((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1 / 2)
      (r := q - 1) (by linarith)).comp_sub_left 1).symm
    rw [sub_zero, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at h0
    have hle1 := intervalIntegral.integral_mono_on (by norm_num) hint2
      ((h0.mul_continuousOn (g := fun θ : ℝ ↦ t ^ q * Real.exp (-σ * (1 - θ) * t))
        (by fun_prop)).const_mul 2) fun θ hθ ↦ (mul_le_mul_of_nonneg_right
          (rpow_sub_one_le_two hq0 hq1 hθ.1) (mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hθ.2)
          (q - 1)) (mul_nonneg (Real.rpow_nonneg ht q) (Real.exp_pos _).le))).trans_eq'
          (by dsimp [Fβ]; ring)
    rw [intervalIntegral.integral_const_mul] at hle1
    rcases eq_or_lt_of_le ht with rfl | ht_pos
    · simp only [Real.zero_rpow hq0.ne', zero_mul, intervalIntegral.integral_zero, mul_zero] at hle1
      exact hle1.trans (mul_nonneg (by positivity) (Real.rpow_nonneg hσ0.le _))
    · have hsub : ∫ θ in (1 / 2 : ℝ)..1, (1 - θ) ^ (q - 1) * (t ^ q * Real.exp (-σ * (1 - θ) * t)) =
          ∫ s in (0 : ℝ)..(1 / 2), s ^ (q - 1) * t ^ q * Real.exp (-σ * (t * s)) := by
        have hc := intervalIntegral.integral_comp_sub_left
          (fun s : ℝ ↦ s ^ (q - 1) * t ^ q * Real.exp (-σ * (t * s))) 1 (a := (1 / 2 : ℝ)) (b := 1)
        rw [sub_self, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at hc
        rw [← hc]; exact intervalIntegral.integral_congr fun θ _ ↦ by ring_nf
      have hmul : ∫ s in (0 : ℝ)..(1 / 2), s ^ (q - 1) * t ^ q * Real.exp (-σ * (t * s)) =
          ∫ u in (0 : ℝ)..(t / 2), u ^ (q - 1) * Real.exp (-σ * u) := by
        have hc := intervalIntegral.smul_integral_comp_mul_left
          (fun u : ℝ ↦ u ^ (q - 1) * Real.exp (-σ * u)) t (a := (0 : ℝ)) (b := 1 / 2)
        rw [mul_zero, show t * (1 / 2) = t / 2 by ring, smul_eq_mul,
          ← intervalIntegral.integral_const_mul] at hc
        rw [← hc]; refine intervalIntegral.integral_congr_ae
          (Filter.Eventually.of_forall fun s hs ↦ ?_)
        rw [uIoc_of_le (by norm_num)] at hs
        have htp : t * t ^ (q - 1) = t ^ q := by
          nth_rw 1 [← Real.rpow_one t]; rw [← Real.rpow_add ht_pos]; ring_nf
        rw [← htp, ← mul_assoc, Real.mul_rpow ht_pos.le hs.1.le]; ring
      have hcomp := intervalIntegral.integral_comp_sub_left
        (fun u : ℝ ↦ u ^ (q - 1) * Real.exp (-σ * (t / 2 - (t / 2 - u)))) (t / 2)
        (a := (0 : ℝ)) (b := t / 2)
      simp only [sub_self, sub_zero, sub_sub_cancel] at hcomp
      have hshift2 : ∫ u in (0 : ℝ)..(t / 2), u ^ (q - 1) * Real.exp (-σ * u) =
          ∫ s in Ioo 0 (t / 2), (t / 2 - s) ^ (q - 1) * Real.exp (-σ * (t / 2 - s)) := by
        rw [← hcomp, intervalIntegral.integral_of_le (by linarith), integral_Ioc_eq_integral_Ioo]
      rw [hsub, hmul, hshift2] at hle1
      exact hle1.trans ((mul_le_mul_of_nonneg_left
        (integral_rpow_mul_exp_neg_le hq0 hq1 hσ0 (by linarith)) (by norm_num)).trans_eq (by ring))
  exact (add_le_add hpart1 hpart2).trans_eq (by ring)

private lemma exists_sigma_bielecki {q A : ℝ} (hq0 : 0 < q) (hA : 0 ≤ A) :
    ∃ σ : ℝ, 1 ≤ σ ∧ A * σ ^ (-q) ≤ 1 / 2 := by
  let C : ℝ := 2 * A + 1; have hC0 : 0 < C := by positivity
  refine ⟨C ^ q⁻¹, Real.one_le_rpow (by linarith) (inv_nonneg.mpr hq0.le), ?_⟩
  rw [← Real.rpow_mul hC0.le, mul_neg, inv_mul_cancel₀ hq0.ne', Real.rpow_neg_one, ← div_eq_mul_inv,
    div_le_div_iff₀ hC0 (by norm_num : (0 : ℝ) < 2)]
  linarith

private noncomputable def bieleckiSup {E : Type*} [NormedAddCommGroup E] (σ T : ℝ) (g : ℝ → E) :
    ℝ := sSup ((fun t ↦ Real.exp (-σ * t) * ‖g t‖) '' Icc 0 T)

private lemma bieleckiSup_nonneg {E : Type*} [NormedAddCommGroup E] (σ T : ℝ) (g : ℝ → E) :
    0 ≤ bieleckiSup σ T g := Real.sSup_nonneg <| by
  rintro _ ⟨t, _, rfl⟩; exact mul_nonneg (Real.exp_pos (-σ * t)).le (norm_nonneg _)

private lemma exp_neg_mul_norm_le_bieleckiSup {E : Type*} [NormedAddCommGroup E]
    {σ T : ℝ} {g : ℝ → E} (hg : ContinuousOn g (Icc 0 T)) {t : ℝ} (ht : t ∈ Icc 0 T) :
    Real.exp (-σ * t) * ‖g t‖ ≤ bieleckiSup σ T g :=
  le_csSup (isCompact_Icc.image_of_continuousOn
    ((Continuous.continuousOn (by fun_prop)).mul hg.norm)).bddAbove ⟨t, ht, rfl⟩

private lemma bieleckiSup_le {E : Type*} [NormedAddCommGroup E] {σ T c : ℝ} (hT : 0 ≤ T)
    {g : ℝ → E} (hg : ∀ t ∈ Icc 0 T, Real.exp (-σ * t) * ‖g t‖ ≤ c) :
    bieleckiSup σ T g ≤ c := csSup_le ⟨Real.exp (-σ * 0) * ‖g 0‖, 0, ⟨le_rfl, hT⟩, rfl⟩
  (by rintro _ ⟨t, ht, rfl⟩; exact hg t ht)

private lemma norm_le_exp_mul_of_bielecki {E : Type*} [NormedAddCommGroup E] {σ T c : ℝ}
    (hσ : 0 ≤ σ) {g : ℝ → E} {t : ℝ} (ht : t ∈ Icc 0 T)
    (hg : Real.exp (-σ * t) * ‖g t‖ ≤ c) : ‖g t‖ ≤ Real.exp (σ * T) * c :=
  ((mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hσ)) hg (by positivity)
    (Real.exp_pos (σ * T)).le).trans_eq' (by
      rw [← mul_assoc, ← Real.exp_add, show σ * t + -σ * t = 0 by ring, Real.exp_zero, one_mul]))

private lemma exists_continuous_tendsto_of_le_geometric {E : Type*} [NormedAddCommGroup E]
    [CompleteSpace E] {g : ℕ → ℝ → E} (hg_cont : ∀ n, Continuous (g n))
    {C r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (hbound : ∀ n t, ‖g (n + 1) t - g n t‖ ≤ C * r ^ n) :
    ∃ y : ℝ → E, Continuous y ∧ (∀ t, Tendsto (fun n ↦ g n t) atTop (𝓝 (y t))) ∧
      ∀ n t, ‖g n t - y t‖ ≤ C * r ^ n / (1 - r) := by
  choose y hy using fun t ↦ cauchySeq_tendsto_of_complete
    (SeminormedAddCommGroup.cauchySeq_of_le_geometric hr1 fun n ↦ by
      simpa [norm_sub_rev] using hbound n t)
  have hdist : ∀ n t, ‖g n t - y t‖ ≤ C * r ^ n / (1 - r) := fun n t ↦ by
    simpa [dist_eq_norm] using dist_le_of_le_geometric_of_tendsto r C hr1
      (fun k ↦ by simpa [dist_eq_norm, norm_sub_rev] using hbound k t) (hy t) n
  have hunif : TendstoUniformly g y atTop := by
    rw [Metric.tendstoUniformly_iff]; intro ε hε
    have htend : Tendsto (fun n ↦ C * r ^ n / (1 - r)) atTop (𝓝 0) := by
      simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).const_mul C).div_const (1 - r)
    filter_upwards [(tendsto_order.1 htend).2 ε hε] with n hn t
    rw [dist_comm, dist_eq_norm]; exact (hdist n t).trans_lt hn
  exact ⟨y, hunif.continuous (Filter.Eventually.of_forall hg_cont).frequently, hy, hdist⟩

/-! ### 2. Coupled Picard Iteration Engine on a Closed Ball -/

private def clampIcc (T t : ℝ) : ℝ := max 0 (min T t)

private lemma clampIcc_mem {T : ℝ} (hT : 0 ≤ T) (t : ℝ) : clampIcc T t ∈ Icc 0 T :=
  ⟨le_max_left _ _, max_le hT (min_le_left _ _)⟩

private lemma clampIcc_eq_self {T t : ℝ} (ht : t ∈ Icc 0 T) : clampIcc T t = t := by
  simp [clampIcc, min_eq_right ht.2, max_eq_right ht.1]

private lemma clampIcc_zero {T : ℝ} (hT : 0 ≤ T) : clampIcc T 0 = 0 :=
  clampIcc_eq_self ⟨le_rfl, hT⟩

private lemma continuous_clampIcc (T : ℝ) : Continuous (clampIcc T) :=
  continuous_const.max (continuous_const.min continuous_id)

private noncomputable def picardY {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (q : ℝ) (f : E → E) (T : ℝ) (x₀ : E) : ℕ → ℝ → E
  | 0, _ => x₀
  | n + 1, t =>
      x₀ + riemannLiouvilleIntegral q 0 (fun s ↦ f (picardY q f T x₀ n s)) (clampIcc T t)

private noncomputable def picardW {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (q : ℝ) (f : E → E) (f' : E → E →L[ℝ] E) (T : ℝ) (x₀ : E) : ℕ → ℝ → E
  | 0, _ => 0
  | n + 1, t =>
      (Real.Gamma q)⁻¹ • f x₀ + (clampIcc T t ^ q / Real.Gamma q) •
        ∫ θ in Ioo (0 : ℝ) 1, ((1 - θ) ^ (q - 1) * θ ^ (q - 1)) •
          f' (picardY q f T x₀ n (θ * clampIcc T t)) (picardW q f f' T x₀ n (θ * clampIcc T t))

private lemma picardY_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (q : ℝ) (f : E → E) {T : ℝ} (hT : 0 ≤ T) (x₀ : E) (n : ℕ) : picardY q f T x₀ n 0 = x₀ := by
  cases n with | zero => rfl | succ n => simp [picardY, clampIcc_zero hT]

private lemma picardY_clamp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (q : ℝ) (f : E → E) {T : ℝ} (hT : 0 ≤ T) (x₀ : E) (n : ℕ) (t : ℝ) :
    picardY q f T x₀ n (clampIcc T t) = picardY q f T x₀ n t := by
  cases n with | zero => rfl | succ n => simp [picardY, clampIcc_eq_self (clampIcc_mem hT t)]

private lemma picardW_clamp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (q : ℝ) (f : E → E) (f' : E → E →L[ℝ] E) {T : ℝ} (hT : 0 ≤ T) (x₀ : E) (n : ℕ) (t : ℝ) :
    picardW q f f' T x₀ n (clampIcc T t) = picardW q f f' T x₀ n t := by
  cases n with | zero => rfl | succ n => simp [picardW, clampIcc_eq_self (clampIcc_mem hT t)]

private lemma picardY_succ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (q : ℝ) (f : E → E) {T : ℝ} (x₀ : E) (n : ℕ) {t : ℝ} (ht : t ∈ Icc 0 T) :
    picardY q f T x₀ (n + 1) t =
      x₀ + riemannLiouvilleIntegral q 0 (fun s ↦ f (picardY q f T x₀ n s)) t := by
  simp [picardY, clampIcc_eq_self ht]

private lemma picardW_succ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (q : ℝ) (f : E → E) (f' : E → E →L[ℝ] E) {T : ℝ} (x₀ : E) (n : ℕ) {t : ℝ} (ht : t ∈ Icc 0 T) :
    picardW q f f' T x₀ (n + 1) t = (Real.Gamma q)⁻¹ • f x₀ + (t ^ q / Real.Gamma q) •
      ∫ θ in Ioo (0 : ℝ) 1, ((1 - θ) ^ (q - 1) * θ ^ (q - 1)) •
        f' (picardY q f T x₀ n (θ * t)) (picardW q f f' T x₀ n (θ * t)) := by
  simp [picardW, clampIcc_eq_self ht]

private lemma continuousOn_one_sub_rpow_Ioo (a : ℝ) :
    ContinuousOn (fun θ : ℝ ↦ (1 - θ) ^ a) (Ioo 0 1) :=
  ((continuousOn_const (s := Ioo 0 1)).sub continuousOn_id).rpow_const fun _ h ↦
    Or.inl (sub_ne_zero.mpr h.2.ne')

private lemma continuousOn_one_sub_rpow_mul_rpow_Ioo (a b : ℝ) :
    ContinuousOn (fun θ : ℝ ↦ (1 - θ) ^ a * θ ^ b) (Ioo 0 1) :=
  (continuousOn_one_sub_rpow_Ioo a).mul
    ((continuousOn_id (s := Ioo 0 1)).rpow_const fun _ h ↦ Or.inl h.1.ne')

private lemma integrableOn_beta_Ioo {a b : ℝ} (ha : -1 < a) (hb : -1 < b) :
    IntegrableOn (fun θ : ℝ ↦ (1 - θ) ^ a * θ ^ b) (Ioo 0 1) := by
  have h := (TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff (a := b + 1) (b := a + 1)).mpr
    ⟨by linarith, by linarith⟩
  simpa only [add_sub_cancel_right] using h.congr_fun (fun θ _ ↦ mul_comm _ _) measurableSet_Ioo

private lemma integrableOn_beta_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b M : ℝ} (ha : -1 < a) (hb : -1 < b) {g : ℝ → E}
    (hg_cont : ContinuousOn g (Ioo 0 1)) (hg_bd : ∀ θ ∈ Ioo 0 1, ‖g θ‖ ≤ M) :
    IntegrableOn (fun θ : ℝ ↦ ((1 - θ) ^ a * θ ^ b) • g θ) (Ioo 0 1) := by
  refine ((integrableOn_beta_Ioo ha hb).const_mul (max M 0)).mono'
    (((continuousOn_one_sub_rpow_mul_rpow_Ioo a b).smul hg_cont).aestronglyMeasurable
      measurableSet_Ioo) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ hθ
  have hkn := mul_nonneg (Real.rpow_nonneg (sub_pos.mpr hθ.2).le a) (Real.rpow_nonneg hθ.1.le b)
  rw [norm_smul, Real.norm_of_nonneg hkn]
  exact (mul_le_mul_of_nonneg_left ((hg_bd θ hθ).trans (le_max_left _ _)) hkn).trans_eq (by ring)

private lemma continuous_beta_integral_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b M : ℝ} (ha : -1 < a) (hb : -1 < b) {g : ℝ → E} (hg_cont : Continuous g)
    {u : ℝ → ℝ} (hu : Continuous u) (hg_bd : ∀ θ ∈ Ioo (0 : ℝ) 1, ∀ t, ‖g (θ * u t)‖ ≤ M) :
    Continuous fun t ↦ ∫ θ in Ioo (0 : ℝ) 1, ((1 - θ) ^ a * θ ^ b) • g (θ * u t) := by
  rw [continuous_iff_continuousAt]; intro t₀
  refine continuousAt_of_dominated
    (Filter.Eventually.of_forall fun t ↦ ((continuousOn_one_sub_rpow_mul_rpow_Ioo a b).smul
      (hg_cont.comp (continuous_id.mul continuous_const)).continuousOn
      |>.aestronglyMeasurable measurableSet_Ioo))
    (Filter.Eventually.of_forall fun t ↦ ?_) ((integrableOn_beta_Ioo ha hb).const_mul (max M 0))
    (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ _
        exact continuousAt_const.smul
          (hg_cont.continuousAt.comp (continuousAt_const.mul hu.continuousAt)))
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ hθ
  have hkn := mul_nonneg (Real.rpow_nonneg (sub_pos.mpr hθ.2).le a) (Real.rpow_nonneg hθ.1.le b)
  rw [norm_smul, Real.norm_of_nonneg hkn]
  exact (mul_le_mul_of_nonneg_left ((hg_bd θ hθ t).trans (le_max_left _ _)) hkn).trans_eq (by ring)

private lemma integrableOn_rpow_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {q t M : ℝ} (hq : 0 < q) (ht : 0 ≤ t) {g : ℝ → E}
    (hg_cont : ContinuousOn g (Ioo 0 t)) (hg_bd : ∀ s ∈ Ioo 0 t, ‖g s‖ ≤ M) :
    IntegrableOn (fun s : ℝ ↦ s ^ (q - 1) • g s) (Ioo 0 t) := by
  refine (((intervalIntegrable_iff_integrableOn_Ioo_of_le ht).mp
    (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := t) (r := q - 1)
      (by linarith))).const_mul (max M 0)).mono'
    ((((continuousOn_id (s := Ioo 0 t)).rpow_const fun _ h ↦ Or.inl h.1.ne').smul
      hg_cont).aestronglyMeasurable measurableSet_Ioo) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hs.1.le _)]
  exact (mul_le_mul_of_nonneg_left ((hg_bd s hs).trans (le_max_left _ _))
    (Real.rpow_nonneg hs.1.le _)).trans_eq (by ring)

private lemma mul_rpow_sub_one {q x : ℝ} (hx : 0 < x) : x * x ^ (q - 1) = x ^ q := by
  nth_rw 1 [← Real.rpow_one x]; rw [← Real.rpow_add hx]; ring_nf

private lemma riemannLiouvilleIntegral_eq_rpow_smul_integral_Ioo {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {q t : ℝ} {g : ℝ → E}
    (hq1 : q < 1) (ht : 0 < t) :
    riemannLiouvilleIntegral q 0 g t =
      (t ^ q / Real.Gamma q) • ∫ θ in Ioo (0 : ℝ) 1, (1 - θ) ^ (q - 1) • g (θ * t) := by
  rw [riemannLiouvilleIntegral_def, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le ht.le]
  have hc := intervalIntegral.smul_integral_comp_mul_left
    (fun s : ℝ ↦ ((t - s) ^ (q - 1) / Real.Gamma q) • g s) t (a := (0 : ℝ)) (b := 1)
  rw [mul_zero, mul_one] at hc; rw [← hc, ← intervalIntegral.integral_smul]
  have heq : ∫ θ in (0 : ℝ)..1, t • (((t - t * θ) ^ (q - 1) / Real.Gamma q) • g (t * θ)) =
      (t ^ q / Real.Gamma q) • ∫ θ in (0 : ℝ)..1, (1 - θ) ^ (q - 1) • g (θ * t) := by
    rw [← intervalIntegral.integral_smul]
    refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun θ hθ ↦ ?_)
    rw [uIoc_of_le zero_le_one] at hθ
    rcases eq_or_lt_of_le hθ.2 with rfl | hθ1
    · simp [Real.zero_rpow (by linarith : q - 1 ≠ 0)]
    · rw [smul_smul, smul_smul, mul_comm θ t]; congr 1
      rw [show t - t * θ = t * (1 - θ) by ring, Real.mul_rpow ht.le (sub_pos.mpr hθ1).le]
      calc t * (t ^ (q - 1) * (1 - θ) ^ (q - 1) / Real.Gamma q)
          = (t * t ^ (q - 1)) / Real.Gamma q * (1 - θ) ^ (q - 1) := by ring
        _ = t ^ q / Real.Gamma q * (1 - θ) ^ (q - 1) := by rw [mul_rpow_sub_one ht]
  rw [heq, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]

private lemma tendsto_integral_Icc_Ioo {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : ℝ} {α β : ℕ → ℝ} {g : ℝ → E} (hg : IntegrableOn g (Ioo a b))
    (hα_ge : ∀ k, a < α k) (hβ_le : ∀ k, β k ≤ b) (hαβ : ∀ k, α k ≤ β k)
    (hα : Tendsto α atTop (𝓝 a)) (hβ : Tendsto β atTop (𝓝 b)) :
    Tendsto (fun k ↦ ∫ s in (α k)..(β k), g s) atTop (𝓝 (∫ s in Ioo a b, g s)) := by
  have heq : ∀ k, ∫ s in (α k)..(β k), g s =
      ∫ s in Ioo a b, (Ioo (α k) (β k)).indicator g s := fun k ↦ by
    rw [intervalIntegral.integral_of_le (hαβ k), integral_Ioc_eq_integral_Ioo,
      ← Measure.restrict_restrict_of_subset (Ioo_subset_Ioo (hα_ge k).le (hβ_le k)),
      ← integral_indicator measurableSet_Ioo]
  simp_rw [heq]
  refine tendsto_integral_of_dominated_convergence (fun s ↦ ‖g s‖)
    (fun k ↦ hg.1.indicator measurableSet_Ioo) hg.norm
    (fun _ ↦ Filter.Eventually.of_forall fun _ ↦ norm_indicator_le_norm_self _ _) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [(tendsto_order.1 hα).2 s hs.1, (tendsto_order.1 hβ).1 s hs.2] with k h1 h2
  rw [indicator_of_mem (⟨h1, h2⟩ : s ∈ Ioo _ _)]

private lemma picard_regularity {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {q r T : ℝ} {f : E → E} {f' : E → E →L[ℝ] E} {x₀ : E}
    (hq0 : 0 < q) (hq1 : q < 1) (hT : 0 < T)
    (hf_deriv : ∀ x ∈ Metric.closedBall x₀ r, HasFDerivAt f (f' x) x)
    (hf_cont : ContinuousOn f (Metric.closedBall x₀ r))
    (hf'_cont : ContinuousOn f' (Metric.closedBall x₀ r))
    (hmem : ∀ n, ∀ t ∈ Icc 0 T, picardY q f T x₀ n t ∈ Metric.closedBall x₀ r) :
    ∀ n, Continuous (picardY q f T x₀ n) ∧ Continuous (picardW q f f' T x₀ n) ∧
      ∀ t ∈ Ioo 0 T, HasDerivAt (picardY q f T x₀ n) (t ^ (q - 1) • picardW q f f' T x₀ n t) t := by
  have hmem_all : ∀ n t, picardY q f T x₀ n t ∈ Metric.closedBall x₀ r := fun n t ↦ by
    rw [← picardY_clamp q f hT.le x₀ n t]; exact hmem n _ (clampIcc_mem hT.le t)
  intro n; induction n with
  | zero => exact ⟨continuous_const, continuous_const, fun t _ ↦ by
      simpa [picardY, picardW] using hasDerivAt_const t x₀⟩
  | succ n ih =>
      rcases ih with ⟨hy_cont, hw_cont, hy_deriv⟩
      have hfy_cont : Continuous fun s ↦ f (picardY q f T x₀ n s) :=
        hf_cont.comp_continuous hy_cont (hmem_all n)
      have hf'w_cont : Continuous fun s ↦ f' (picardY q f T x₀ n s) (picardW q f f' T x₀ n s) :=
        (hf'_cont.comp_continuous hy_cont (hmem_all n)).clm_apply hw_cont
      obtain ⟨M', hM'⟩ :=
        isCompact_Icc.exists_bound_of_continuousOn (s := Icc 0 T) hf'w_cont.continuousOn
      have hM'_all : ∀ s, ‖f' (picardY q f T x₀ n s) (picardW q f f' T x₀ n s)‖ ≤ M' := fun s ↦ by
        rw [← picardY_clamp q f hT.le x₀ n s, ← picardW_clamp q f f' hT.le x₀ n s]
        exact hM' (clampIcc T s) (clampIcc_mem hT.le s)
      refine ⟨continuous_const.add ((continuousOn_riemannLiouvilleIntegral hq0 hT.le
        hfy_cont.continuousOn).comp_continuous (continuous_clampIcc T) (clampIcc_mem hT.le)),
        continuous_const.add ((((continuous_clampIcc T).rpow_const fun _ ↦
          Or.inr hq0.le).div_const _).smul ((continuous_beta_integral_comp (a := q - 1)
          (b := q - 1) (M := M') (by linarith) (by linarith) hf'w_cont continuous_id
          fun _ _ _ ↦ hM'_all _).comp (continuous_clampIcc T))), fun t₀ ht₀ ↦ ?_⟩
      obtain ⟨M, hM⟩ :=
        isCompact_Icc.exists_bound_of_continuousOn (s := Icc 0 T) hfy_cont.continuousOn
      have hM_all : ∀ s, ‖f (picardY q f T x₀ n s)‖ ≤ M := fun s ↦ by
        rw [← picardY_clamp q f hT.le x₀ n s]; exact hM (clampIcc T s) (clampIcc_mem hT.le s)
      let fy0 : ℝ → E := fun θ ↦ f (picardY q f T x₀ n (θ * t₀))
      let gw : ℝ → E := fun θ ↦ f' (picardY q f T x₀ n (θ * t₀)) (picardW q f f' T x₀ n (θ * t₀))
      have hfy0_cont : Continuous fy0 := hfy_cont.comp (continuous_id.mul continuous_const)
      have hgw_cont : Continuous gw := hf'w_cont.comp (continuous_id.mul continuous_const)
      let H : ℝ → E := fun t ↦
        ∫ θ in Ioo (0 : ℝ) 1, (1 - θ) ^ (q - 1) • f (picardY q f T x₀ n (θ * t))
      let H' : ℝ → E := fun t ↦ t ^ (q - 1) • ∫ θ in Ioo (0 : ℝ) 1, ((1 - θ) ^ (q - 1) * θ ^ q) •
        f' (picardY q f T x₀ n (θ * t)) (picardW q f f' T x₀ n (θ * t))
      have hH_deriv : HasDerivAt H (H' t₀) t₀ := by
        have h_par := hasDerivAt_integral_of_dominated_loc_of_deriv_le
          (μ := volume.restrict (Ioo 0 1))
          (F := fun t θ ↦ (1 - θ) ^ (q - 1) • f (picardY q f T x₀ n (θ * t)))
          (F' := fun t θ ↦ ((1 - θ) ^ (q - 1) * θ ^ q * t ^ (q - 1)) •
            f' (picardY q f T x₀ n (θ * t)) (picardW q f f' T x₀ n (θ * t)))
          (bound := fun θ ↦ (max M' 0 * (t₀ / 2) ^ (q - 1)) * (1 - θ) ^ (q - 1))
          (Ioo_mem_nhds (a := t₀ / 2) (b := T) (by linarith [ht₀.1]) ht₀.2) ?_ ?_ ?_ ?_ ?_ ?_
        · refine h_par.2.congr_deriv ?_; dsimp only [H']; rw [← integral_smul]
          exact setIntegral_congr_fun measurableSet_Ioo fun θ _ ↦ by rw [smul_smul]; ring_nf
        · exact Filter.Eventually.of_forall fun t ↦ ((continuousOn_one_sub_rpow_Ioo (q - 1)).smul
            (hfy_cont.comp (continuous_id.mul continuous_const)).continuousOn
            |>.aestronglyMeasurable measurableSet_Ioo)
        · exact (integrableOn_beta_smul (a := q - 1) (b := 0) (M := M) (by linarith)
            (by norm_num) hfy0_cont.continuousOn fun θ _ ↦ hM_all _).congr_fun
            (fun θ _ ↦ by dsimp only [fy0]; simp) measurableSet_Ioo
        · exact ((continuousOn_one_sub_rpow_mul_rpow_Ioo (q - 1) q).mul continuousOn_const).smul
            hgw_cont.continuousOn |>.aestronglyMeasurable measurableSet_Ioo
        · filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ hθ t ht
          have ht_pos : 0 < t := lt_trans (by linarith [ht₀.1]) ht.1
          have h1θ_nn := Real.rpow_nonneg (sub_pos.mpr hθ.2).le (q - 1)
          rw [norm_smul, Real.norm_of_nonneg (mul_nonneg (mul_nonneg h1θ_nn
            (Real.rpow_nonneg hθ.1.le q)) (Real.rpow_nonneg ht_pos.le (q - 1)))]
          have hfac : (1 - θ) ^ (q - 1) * θ ^ q * t ^ (q - 1) ≤
              (1 - θ) ^ (q - 1) * (t₀ / 2) ^ (q - 1) :=
            mul_le_mul (mul_le_of_le_one_right h1θ_nn
              (Real.rpow_le_one hθ.1.le hθ.2.le hq0.le))
              (Real.rpow_le_rpow_of_nonpos (by linarith [ht₀.1]) ht.1.le (by linarith))
              (Real.rpow_nonneg ht_pos.le _) h1θ_nn
          exact (mul_le_mul hfac ((hM'_all _).trans (le_max_left _ _)) (norm_nonneg _)
            (mul_nonneg h1θ_nn (Real.rpow_nonneg (by linarith [ht₀.1]) (q - 1)))).trans_eq (by ring)
        · simpa using (integrableOn_beta_Ioo (a := q - 1) (b := 0) (by linarith)
            (by norm_num)).const_mul (max M' 0 * (t₀ / 2) ^ (q - 1))
        · filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ hθ t ht
          have ht_in : t ∈ Ioo 0 T := ⟨by linarith [ht.1, ht₀.1], by linarith [ht.2, ht₀.2]⟩
          have hy_comp : HasDerivAt (fun x ↦ picardY q f T x₀ n (θ * x))
              ((θ ^ q * t ^ (q - 1)) • picardW q f f' T x₀ n (θ * t)) t := by
            refine ((hy_deriv (θ * t) ⟨mul_pos hθ.1 ht_in.1,
              by nlinarith [hθ.2, ht_in.2, ht_in.1]⟩).scomp t
              (by simpa using (hasDerivAt_id t).const_mul θ)).congr_deriv ?_
            rw [smul_smul, Real.mul_rpow hθ.1.le ht_in.1.le, ← mul_assoc,
              mul_rpow_sub_one (q := q) hθ.1]
          simpa only [Function.comp_def, ContinuousLinearMap.map_smul, Pi.smul_def, smul_smul,
            mul_assoc] using ((hf_deriv (picardY q f T x₀ n (θ * t))
              (hmem_all n _)).comp_hasDerivAt t hy_comp).const_smul ((1 - θ) ^ (q - 1))
      have hIBP : H t₀ = (1 / q) • f x₀ + (t₀ ^ q / q) •
          ∫ θ in Ioo (0 : ℝ) 1, ((1 - θ) ^ q * θ ^ (q - 1)) • gw θ := by
        let φ : ℝ → E := fun θ ↦ (-(1 - θ) ^ q / q) • fy0 θ
        let ψ₁ : ℝ → E := fun θ ↦ (1 - θ) ^ (q - 1) • fy0 θ
        let ψ₂ : ℝ → E := fun θ ↦ (t₀ ^ q / q) • (((1 - θ) ^ q * θ ^ (q - 1)) • gw θ)
        have hψ₁_int : IntegrableOn ψ₁ (Ioo 0 1) := by
          simpa [ψ₁] using integrableOn_beta_smul (a := q - 1) (b := 0) (M := M)
            (by linarith) (by norm_num) hfy0_cont.continuousOn fun θ _ ↦ hM_all _
        have hψ₂_int : IntegrableOn ψ₂ (Ioo 0 1) :=
          (integrableOn_beta_smul (a := q) (b := q - 1) (M := (t₀ ^ q / q) * M')
            (by linarith) (by linarith) (g := fun θ ↦ (t₀ ^ q / q) • gw θ)
            (continuous_const.smul hgw_cont).continuousOn fun θ _ ↦ by
              have hnn : 0 ≤ t₀ ^ q / q := div_nonneg (Real.rpow_nonneg ht₀.1.le _) hq0.le
              rw [norm_smul, Real.norm_of_nonneg hnn]
              exact mul_le_mul_of_nonneg_left (hM'_all _) hnn
            ).congr_fun (fun θ _ ↦ by dsimp only [ψ₂]; rw [smul_comm]) measurableSet_Ioo
        let ε : ℕ → ℝ := fun k ↦ (k + 3 : ℝ)⁻¹
        have hε0 : ∀ k, 0 < ε k := fun k ↦ by dsimp [ε]; positivity
        have hε_le : ∀ k, ε k ≤ 1 - ε k := fun k ↦ by
          have : ε k < 1 / 2 := by
            dsimp [ε]; rw [← one_div, div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
          linarith
        have hftc : ∀ k, ∫ θ in (ε k)..(1 - ε k), (ψ₁ θ - ψ₂ θ) = φ (1 - ε k) - φ (ε k) :=
          fun k ↦ by
            have hsub : Icc (ε k) (1 - ε k) ⊆ Ioo 0 1 := fun x hx ↦
              ⟨lt_of_lt_of_le (hε0 k) hx.1, by linarith [hx.2, hε0 k]⟩
            refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (hε_le k)
              ((((continuousOn_one_sub_rpow_Ioo q).mono hsub).neg.div_const _).smul
                hfy0_cont.continuousOn) (fun θ hθ ↦ ?_)
              (((((continuousOn_one_sub_rpow_Ioo (q - 1)).mono hsub).smul hfy0_cont.continuousOn
                ).sub (continuousOn_const.smul (((continuousOn_one_sub_rpow_mul_rpow_Ioo q
                  (q - 1)).mono hsub).smul hgw_cont.continuousOn))).intervalIntegrable_of_Icc
                  (hε_le k))
            have hθ0 : 0 < θ := lt_trans (hε0 k) hθ.1
            have hθ1 : θ < 1 := by linarith [hθ.2, hε0 k]
            have hc_d : HasDerivAt (fun x : ℝ ↦ -(1 - x) ^ q / q) ((1 - θ) ^ (q - 1)) θ := by
              have h1 : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) θ :=
                ((hasDerivAt_const θ (1 : ℝ)).sub (hasDerivAt_id θ)).congr_deriv (by ring)
              refine (((Real.hasDerivAt_rpow_const (p := q) (Or.inl (sub_pos.mpr hθ1).ne')).comp
                θ h1).neg.div_const q).congr_deriv ?_; field_simp [hq0.ne']
            have hy_θ : HasDerivAt (fun x ↦ picardY q f T x₀ n (x * t₀))
                ((t₀ ^ q * θ ^ (q - 1)) • picardW q f f' T x₀ n (θ * t₀)) θ := by
              refine ((hy_deriv (θ * t₀) ⟨mul_pos hθ0 ht₀.1,
                by nlinarith [hθ1, ht₀.2, ht₀.1]⟩).scomp θ
                (by simpa using (hasDerivAt_id θ).mul_const t₀)).congr_deriv ?_
              rw [smul_smul, Real.mul_rpow hθ0.le ht₀.1.le, mul_left_comm,
                mul_rpow_sub_one ht₀.1, mul_comm]
            have hf_θ : HasDerivAt fy0 ((t₀ ^ q * θ ^ (q - 1)) • gw θ) θ := by
              simpa only [Function.comp_def, ContinuousLinearMap.map_smul] using
                (hf_deriv (picardY q f T x₀ n (θ * t₀)) (hmem_all n _)).comp_hasDerivAt θ hy_θ
            refine (hc_d.smul hf_θ).congr_deriv ?_
            dsimp only [ψ₁, ψ₂]; rw [smul_smul, smul_smul, add_comm,
              show -(1 - θ) ^ q / q * (t₀ ^ q * θ ^ (q - 1)) =
                -(t₀ ^ q / q * ((1 - θ) ^ q * θ ^ (q - 1))) by ring, neg_smul, ← sub_eq_add_neg]
        have ht0_seq : Tendsto ε atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        have hlim_lhs := tendsto_integral_Icc_Ioo (hψ₁_int.sub hψ₂_int) hε0
          (fun k ↦ sub_le_self 1 (hε0 k).le) hε_le ht0_seq
          (by simpa using tendsto_const_nhds.sub ht0_seq)
        have hphi1 : Tendsto (fun k ↦ φ (1 - ε k)) atTop (𝓝 0) := by
          rw [tendsto_zero_iff_norm_tendsto_zero]
          refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) (by
            simpa [Real.zero_rpow hq0.ne'] using ((((Real.continuous_rpow_const hq0.le
              ).continuousAt.tendsto.comp ht0_seq).div_const q).mul_const (max M 0)))
          dsimp only [φ]; rw [sub_sub_cancel, norm_smul, norm_div, norm_neg, Real.norm_of_nonneg
            (Real.rpow_nonneg (hε0 k).le q), Real.norm_of_nonneg hq0.le]
          exact mul_le_mul_of_nonneg_left ((hM_all _).trans (le_max_left _ _)) (by positivity)
        have hphi2 : Tendsto (fun k ↦ -φ (ε k)) atTop (𝓝 ((1 / q) • f x₀)) := by
          have hc1 : ContinuousAt (fun x : ℝ ↦ (1 - x) ^ q / q) 0 :=
            ((continuousAt_const.sub continuousAt_id).rpow_const
              (Or.inl (by norm_num : (1 : ℝ) - 0 ≠ 0))).div_const q
          have h1 : Tendsto (fun k ↦ (1 - ε k) ^ q / q) atTop (𝓝 (1 / q)) := by
            rw [show (1 / q : ℝ) = (1 - (0 : ℝ)) ^ q / q by simp]; exact hc1.tendsto.comp ht0_seq
          have hc_y : ContinuousAt (fun x : ℝ ↦ picardY q f T x₀ n (x * t₀)) 0 :=
            hy_cont.continuousAt.comp (continuousAt_id.mul (continuousAt_const (y := t₀)))
          have hyt := hc_y.tendsto.comp ht0_seq
          simp only [Function.comp_def, zero_mul, picardY_zero q f hT.le x₀ n] at hyt
          have h2 := (hf_cont x₀ (Metric.mem_closedBall_self (le_trans dist_nonneg
            (Metric.mem_closedBall.mp (hmem_all n 0))))).tendsto.comp
            (tendsto_nhdsWithin_iff.mpr ⟨hyt, Filter.Eventually.of_forall fun k ↦ hmem_all n _⟩)
          exact (h1.smul h2).congr fun k ↦ by
            dsimp only [φ, fy0, Function.comp_def]; rw [← neg_smul, neg_div, neg_neg]
        have htot : ∫ θ in Ioo (0 : ℝ) 1, (ψ₁ θ - ψ₂ θ) = (1 / q) • f x₀ := by
          simpa only [Pi.sub_apply, zero_add] using tendsto_nhds_unique
            (hlim_lhs.congr' (Filter.Eventually.of_forall hftc))
            ((hphi1.add hphi2).congr fun k ↦ (sub_eq_add_neg _ _).symm)
        rw [integral_sub hψ₁_int hψ₂_int, show ∫ θ in Ioo (0 : ℝ) 1, ψ₂ θ =
          (t₀ ^ q / q) • ∫ θ in Ioo (0 : ℝ) 1, ((1 - θ) ^ q * θ ^ (q - 1)) • gw θ from
          integral_smul _ _] at htot
        exact eq_add_of_sub_eq htot
      have hev_y : picardY q f T x₀ (n + 1) =ᶠ[𝓝 t₀] fun t ↦ x₀ + (t ^ q / Real.Gamma q) • H t := by
        filter_upwards [Ioo_mem_nhds ht₀.1 ht₀.2] with t ht
        rw [picardY_succ q f x₀ n (Ioo_subset_Icc_self ht)]
        exact congrArg (x₀ + ·) (riemannLiouvilleIntegral_eq_rpow_smul_integral_Ioo hq1 ht.1)
      have hG_pos : 0 < Real.Gamma q := Real.Gamma_pos_of_pos hq0
      have hcoeff : HasDerivAt (fun t : ℝ ↦ t ^ q / Real.Gamma q) (q * t₀ ^ (q - 1) / Real.Gamma q)
          t₀ := by simpa [mul_comm] using (Real.hasDerivAt_rpow_const (p := q)
            (Or.inl ht₀.1.ne')).div_const _
      refine ((hcoeff.smul hH_deriv).const_add x₀ |>.congr_of_eventuallyEq hev_y).congr_deriv ?_
      have hsum_int : (∫ θ in Ioo (0 : ℝ) 1, ((1 - θ) ^ q * θ ^ (q - 1)) • gw θ) +
          (∫ θ in Ioo (0 : ℝ) 1, ((1 - θ) ^ (q - 1) * θ ^ q) • gw θ) =
          ∫ θ in Ioo (0 : ℝ) 1, ((1 - θ) ^ (q - 1) * θ ^ (q - 1)) • gw θ := by
        rw [← integral_add (integrableOn_beta_smul (a := q) (b := q - 1) (M := M') (by linarith)
          (by linarith) hgw_cont.continuousOn fun θ _ ↦ hM'_all _) (integrableOn_beta_smul
          (a := q - 1) (b := q) (M := M') (by linarith) (by linarith) hgw_cont.continuousOn
          fun θ _ ↦ hM'_all _)]
        refine setIntegral_congr_fun measurableSet_Ioo fun θ hθ ↦ ?_
        rw [← add_smul, ← mul_rpow_sub_one (q := q) (sub_pos.mpr hθ.2),
          ← mul_rpow_sub_one (q := q) hθ.1]; congr 1; ring
      rw [picardW_succ q f f' x₀ n (Ioo_subset_Icc_self ht₀)]; dsimp only [H']
      rw [hIBP, smul_add, smul_add, smul_smul, smul_smul, smul_smul,
        show q * t₀ ^ (q - 1) / Real.Gamma q * (1 / q) = t₀ ^ (q - 1) * (Real.Gamma q)⁻¹ by
          field_simp [hq0.ne', hG_pos.ne'],
        show q * t₀ ^ (q - 1) / Real.Gamma q * (t₀ ^ q / q) = t₀ ^ (q - 1) * (t₀ ^ q / Real.Gamma q)
          by field_simp [hq0.ne', hG_pos.ne'],
        smul_smul, show (t₀ ^ q / Real.Gamma q) * t₀ ^ (q - 1) =
          t₀ ^ (q - 1) * (t₀ ^ q / Real.Gamma q) by ring, add_left_comm, ← smul_add]
      dsimp only [gw] at hsum_int
      rw [add_comm (∫ θ in Ioo (0 : ℝ) 1, ((1 - θ) ^ (q - 1) * θ ^ q) • _), hsum_int]
      simp only [smul_smul]

private lemma bieleckiSup_rl_sub_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {q σ T : ℝ} {K : ℝ≥0} {f : E → E} {y z : ℝ → E}
    (hq0 : 0 < q) (hq1 : q < 1) (hσ : 0 < σ)
    (hy_cont : ContinuousOn y (Icc 0 T)) (hz_cont : ContinuousOn z (Icc 0 T))
    (hfy_cont : ContinuousOn (fun s ↦ f (y s)) (Icc 0 T))
    (hfz_cont : ContinuousOn (fun s ↦ f (z s)) (Icc 0 T))
    (hf_lip : ∀ s ∈ Icc 0 T, ‖f (y s) - f (z s)‖ ≤ (K : ℝ) * ‖y s - z s‖)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    Real.exp (-σ * t) * ‖riemannLiouvilleIntegral q 0 (fun s ↦ f (y s)) t -
        riemannLiouvilleIntegral q 0 (fun s ↦ f (z s)) t‖ ≤
      ((K : ℝ) / Real.Gamma q * (1 / q + 1) * σ ^ (-q)) *
        bieleckiSup σ T (fun s ↦ y s - z s) := by
  have hG0 : 0 < Real.Gamma q := Real.Gamma_pos_of_pos hq0
  have hiy := (hfy_cont.mono (Icc_subset_Icc_right ht.2)).riemannLiouvilleIntegrable hq0
  have hiz := (hfz_cont.mono (Icc_subset_Icc_right ht.2)).riemannLiouvilleIntegrable hq0
  rw [← riemannLiouvilleIntegral_sub hiy hiz, riemannLiouvilleIntegral_def]
  have hker : IntegrableOn (fun s : ℝ ↦ (t - s) ^ (q - 1) * Real.exp (-σ * (t - s))) (Ioo 0 t) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le ht.1).mp (by
      simpa [sub_self] using (((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := t)
        (r := q - 1) (by linarith)).comp_sub_left t).symm).mul_continuousOn
        (Continuous.continuousOn (by fun_prop)))
  let B : ℝ := bieleckiSup σ T (fun s ↦ y s - z s)
  have hnorm_le : Real.exp (-σ * t) * ‖∫ s in Ioo 0 t,
      ((t - s) ^ (q - 1) / Real.Gamma q) • (f (y s) - f (z s))‖ ≤
      ∫ s in Ioo 0 t, Real.exp (-σ * t) *
        ‖((t - s) ^ (q - 1) / Real.Gamma q) • (f (y s) - f (z s))‖ := by
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (Real.exp_pos (-σ * t)).le
  have hmono := setIntegral_mono_on ((hiy.sub hiz).norm.const_mul (Real.exp (-σ * t)))
    (hker.const_mul ((K : ℝ) / Real.Gamma q * B)) measurableSet_Ioo fun s hs ↦ by
      have hs_icc : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.le.trans ht.2⟩
      have hfz : Real.exp (-σ * s) * ‖f (y s) - f (z s)‖ ≤ (K : ℝ) * B :=
        (mul_le_mul_of_nonneg_left (hf_lip s hs_icc) (Real.exp_pos (-σ * s)).le).trans
          ((mul_le_mul_of_nonneg_left (exp_neg_mul_norm_le_bieleckiSup
            (show ContinuousOn (fun s ↦ y s - z s) (Icc 0 T) from hy_cont.sub hz_cont)
            hs_icc) K.coe_nonneg).trans' (le_of_eq (by ring)))
      dsimp only [Pi.sub_apply]
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg (Real.rpow_nonneg (sub_pos.mpr hs.2).le _)
        hG0.le)]
      have hnn := div_nonneg (mul_nonneg (Real.rpow_nonneg (sub_pos.mpr hs.2).le (q - 1))
        (Real.exp_pos (-σ * (t - s))).le) hG0.le
      exact ((mul_le_mul_of_nonneg_left hfz hnn).trans_eq (by ring)).trans_eq' (by
        rw [show -σ * t = -σ * (t - s) + -σ * s by ring, Real.exp_add]; ring)
  exact ((hnorm_le.trans hmono).trans_eq (integral_const_mul _ _)).trans
    ((mul_le_mul_of_nonneg_left (integral_rpow_mul_exp_neg_le hq0 hq1 hσ ht.1)
      (mul_nonneg (div_nonneg K.coe_nonneg hG0.le) (bieleckiSup_nonneg _ _ _))).trans_eq (by ring))

private lemma bielecki_beta_integral_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {q σ t M₀ C : ℝ} {g : ℝ → E} (hq0 : 0 < q) (hq1 : q < 1) (hσ : 1 ≤ σ) (ht : 0 ≤ t)
    (hC : 0 ≤ C) (hg_cont : ContinuousOn g (Ioo 0 1)) (hg_unif : ∀ θ ∈ Ioo 0 1, ‖g θ‖ ≤ M₀)
    (hg_bd : ∀ θ ∈ Ioo 0 1, Real.exp (-σ * (θ * t)) * ‖g θ‖ ≤ C) :
    Real.exp (-σ * t) * ((t ^ q / Real.Gamma q) *
        ‖∫ θ in Ioo (0 : ℝ) 1, ((1 - θ) ^ (q - 1) * θ ^ (q - 1)) • g θ‖) ≤
      (C / Real.Gamma q) * ((4 / q + 2) * σ ^ (-q)) := by
  have hG0 : 0 < Real.Gamma q := Real.Gamma_pos_of_pos hq0
  have hint_g := integrableOn_beta_smul (a := q - 1) (b := q - 1) (M := M₀) (by linarith)
    (by linarith) hg_cont hg_unif
  have hker_exp : IntegrableOn (fun θ : ℝ ↦
      (1 - θ) ^ (q - 1) * θ ^ (q - 1) * t ^ q * Real.exp (-σ * (1 - θ) * t)) (Ioo 0 1) := by
    refine ((integrableOn_beta_Ioo (a := q - 1) (b := q - 1) (by linarith) (by linarith)).const_mul
      (t ^ q)).mono' (((continuousOn_one_sub_rpow_mul_rpow_Ioo (q - 1) (q - 1)).mul
        continuousOn_const).mul (Continuous.continuousOn (by fun_prop))
        |>.aestronglyMeasurable measurableSet_Ioo) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ hθ
    have hkn := mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hθ.2.le) (q - 1))
      (Real.rpow_nonneg hθ.1.le (q - 1))
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg hkn (Real.rpow_nonneg ht q))
      (Real.exp_pos (-σ * (1 - θ) * t)).le)]
    exact (mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr (by
      nlinarith [mul_nonneg (sub_nonneg.mpr hθ.2.le) ht]))
      (mul_nonneg hkn (Real.rpow_nonneg ht q))).trans_eq (by ring)
  have hnorm_pt : Real.exp (-σ * t) * ((t ^ q / Real.Gamma q) *
        ‖∫ θ in Ioo (0 : ℝ) 1, ((1 - θ) ^ (q - 1) * θ ^ (q - 1)) • g θ‖) ≤
      (1 / Real.Gamma q) * ∫ θ in Ioo (0 : ℝ) 1,
        (Real.exp (-σ * t) * t ^ q) * ‖((1 - θ) ^ (q - 1) * θ ^ (q - 1)) • g θ‖ :=
    ((mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (mul_nonneg
      (Real.exp_pos (-σ * t)).le (div_nonneg (Real.rpow_nonneg ht q) hG0.le))).trans_eq'
      (by ring)).trans_eq (by rw [integral_const_mul]; ring)
  have hmono := setIntegral_mono_on (hint_g.norm.const_mul (Real.exp (-σ * t) * t ^ q))
    (hker_exp.const_mul C) measurableSet_Ioo fun θ hθ ↦ by
      have hkn := mul_nonneg (Real.rpow_nonneg (sub_pos.mpr hθ.2).le (q - 1))
        (Real.rpow_nonneg hθ.1.le (q - 1))
      rw [norm_smul, Real.norm_of_nonneg hkn]
      have hnn := mul_nonneg (mul_nonneg hkn (Real.rpow_nonneg ht q))
        (Real.exp_pos (-σ * (1 - θ) * t)).le
      exact ((mul_le_mul_of_nonneg_left (hg_bd θ hθ) hnn).trans_eq (by ring)).trans_eq' (by
        rw [show -σ * t = -σ * (1 - θ) * t + -(σ * (θ * t)) by ring, Real.exp_add]
        simp only [neg_mul]; ring)
  rw [integral_const_mul C] at hmono
  exact (hnorm_pt.trans (mul_le_mul_of_nonneg_left hmono (by positivity))).trans
    ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (integral_beta_exp_neg_le hq0 hq1 hσ ht) hC) (by positivity)).trans_eq (by ring))

private lemma eq_add_integral_rpow_of_hasDerivAt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {q T : ℝ} {y w : ℝ → E}
    (hq0 : 0 < q) (hT : 0 < T) (hy_cont : ContinuousOn y (Icc 0 T))
    (hw_cont : ContinuousOn w (Icc 0 T))
    (hy_deriv : ∀ t ∈ Ioo 0 T, HasDerivAt y (t ^ (q - 1) • w t) t)
    {t : ℝ} (ht : t ∈ Icc 0 T) : y t - y 0 = ∫ s in Ioo 0 t, s ^ (q - 1) • w s := by
  rcases eq_or_lt_of_le ht.1 with rfl | ht0; · simp
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hw_cont
  have hint_full := integrableOn_rpow_smul hq0 ht0.le
    (hw_cont.mono (Ioo_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)))
    fun s hs ↦ hM s ⟨hs.1.le, hs.2.le.trans ht.2⟩
  let a : ℕ → ℝ := fun k ↦ t / (k + 2 : ℝ)
  have ha0 : ∀ k, 0 < a k := fun k ↦ by dsimp [a]; positivity
  have hat : ∀ k, a k ≤ t := fun k ↦ div_le_self ht0.le (by linarith)
  have ha_tend : Tendsto a atTop (𝓝 0) := by
    simpa [a] using tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds :
        Tendsto (fun k : ℕ ↦ (k + 2 : ℝ)) atTop atTop)
  have hlhs := tendsto_integral_Icc_Ioo hint_full ha0 (fun _ ↦ le_rfl) hat ha_tend
    tendsto_const_nhds
  refine (tendsto_nhds_unique (hlhs.congr' (Filter.Eventually.of_forall fun k ↦ ?_))
    (tendsto_const_nhds.sub ((hy_cont 0 ⟨le_rfl, hT.le⟩).tendsto.comp (tendsto_nhdsWithin_iff.mpr
      ⟨ha_tend, Filter.Eventually.of_forall fun k ↦ ⟨(ha0 k).le, (hat k).trans ht.2⟩⟩)))).symm
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (hat k)
    (hy_cont.mono (Icc_subset_Icc (ha0 k).le ht.2))
    (fun s hs ↦ hy_deriv s ⟨lt_trans (ha0 k) hs.1, hs.2.trans_le ht.2⟩)
    ((((continuousOn_id (s := Icc (a k) t)).rpow_const fun _ h ↦
      Or.inl (lt_of_lt_of_le (ha0 k) h.1).ne').smul
      (hw_cont.mono (Icc_subset_Icc (ha0 k).le ht.2))).intervalIntegrable_of_Icc (hat k))

private lemma isCaputoLocalSol_of_volterra_and_w {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {q r T : ℝ} {f : E → E} {x₀ : E}
    {y w : ℝ → E} (hq0 : 0 < q) (hq1 : q < 1) (hT : 0 < T)
    (hf_cont : ContinuousOn f (Metric.closedBall x₀ r))
    (hy_cont : Continuous y) (hw_cont : Continuous w) (hy0 : y 0 = x₀)
    (hy_mem : ∀ t ∈ Icc 0 T, y t ∈ Metric.closedBall x₀ r)
    (hvol : ∀ t ∈ Icc 0 T, y t = x₀ + riemannLiouvilleIntegral q 0 (fun s ↦ f (y s)) t)
    (hy_w_int : ∀ t ∈ Icc 0 T, y t - x₀ = ∫ s in Ioo 0 t, s ^ (q - 1) • w s) :
    IsCaputoLocalSol q f T y := by
  obtain ⟨Mw, hMw⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc 0 T) hw_cont.continuousOn
  have hy_deriv : ∀ t ∈ Ioo 0 T, HasDerivAt y (t ^ (q - 1) • w t) t := fun t ht ↦ by
    let a : ℝ := t / 2; have ha0 : 0 < a := by dsimp [a]; linarith [ht.1]
    let g_ext : ℝ → E := fun s ↦ (max a s) ^ (q - 1) • w s
    have hg_ext : Continuous g_ext := ((continuous_const.max continuous_id).rpow_const
      fun s ↦ Or.inl (lt_of_lt_of_le ha0 (le_max_left a s)).ne').smul hw_cont
    refine ((intervalIntegral.integral_hasDerivAt_right (hg_ext.intervalIntegrable a t)
      hg_ext.aestronglyMeasurable.stronglyMeasurableAtFilter hg_ext.continuousAt).const_add
      (x₀ + ∫ s in Ioo 0 a, s ^ (q - 1) • w s)).congr_of_eventuallyEq ?_ |>.congr_deriv
      (by dsimp [g_ext]; rw [max_eq_right (by dsimp [a]; linarith [ht.1])])
    filter_upwards [Ioo_mem_nhds (by dsimp [a]; linarith [ht.1] : a < t) ht.2] with u hu
    have hu_icc : u ∈ Icc 0 T := ⟨(ha0.trans hu.1).le, hu.2.le⟩
    have hint_0u : IntervalIntegrable (fun s ↦ s ^ (q - 1) • w s) volume 0 u :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hu_icc.1).mpr
        (integrableOn_rpow_smul hq0 hu_icc.1 hw_cont.continuousOn fun s hs ↦
          hMw s ⟨hs.1.le, hs.2.le.trans hu_icc.2⟩)
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (hint_0u.mono_set (by
        rw [uIcc_of_le ha0.le, uIcc_of_le hu_icc.1]; exact Icc_subset_Icc_right hu.1.le))
      (hint_0u.mono_set (by
        rw [uIcc_of_le hu.1.le, uIcc_of_le hu_icc.1]; exact Icc_subset_Icc_left ha0.le))
    have heq_au : ∫ s in a..u, s ^ (q - 1) • w s = ∫ s in a..u, g_ext s :=
      intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun s hs ↦ by
        rw [uIoc_of_le hu.1.le] at hs; dsimp [g_ext]; rw [max_eq_right hs.1.le])
    rw [intervalIntegral.integral_of_le ha0.le, intervalIntegral.integral_of_le hu_icc.1,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo, heq_au] at hsplit
    rw [← add_sub_cancel x₀ (y u), hy_w_int u hu_icc, ← hsplit, add_assoc]
  have hdy_cont : ContinuousOn (deriv y) (Ioo 0 T) :=
    (((continuousOn_id (s := Ioo 0 T)).rpow_const (p := q - 1) fun _ h ↦ Or.inl h.1.ne').smul
      hw_cont.continuousOn).congr fun s hs ↦ (hy_deriv s hs).deriv
  have hdy_bd : ∀ s ∈ Ioo 0 T, ‖deriv y s‖ ≤ max Mw 0 * (s - 0) ^ (q - 1) := fun s hs ↦ by
    rw [(hy_deriv s hs).deriv, sub_zero, norm_smul,
      Real.norm_of_nonneg (Real.rpow_nonneg hs.1.le _)]
    exact (mul_le_mul_of_nonneg_left ((hMw s (Ioo_subset_Icc_self hs)).trans (le_max_left _ _))
      (Real.rpow_nonneg hs.1.le _)).trans_eq (by ring)
  have hdy_int := integrableOn_Ioo_of_norm_le_sub_rpow hq0 hT hdy_cont ⟨max Mw 0, hdy_bd⟩
  let h : ℝ → E := fun t ↦ (Real.Gamma (1 - q))⁻¹ • ∫ θ in Ioo (0 : ℝ) 1,
    ((1 - θ) ^ (-q) * θ ^ (q - 1)) • w (θ * clampIcc T t)
  have hh_cont : Continuous h := continuous_const.smul
    (continuous_beta_integral_comp (a := -q) (b := q - 1) (M := Mw) (by linarith) (by linarith)
      hw_cont (continuous_clampIcc T) fun _ hθ t ↦ hMw _ ⟨mul_nonneg hθ.1.le
        (clampIcc_mem hT.le t).1, by nlinarith [hθ.2, (clampIcc_mem hT.le t).1,
        (clampIcc_mem hT.le t).2]⟩)
  have hh_eq : ∀ t ∈ Ioo 0 T, h t = caputoDeriv q 0 y t := fun t ht ↦ by
    rw [caputoDeriv_def, riemannLiouvilleIntegral_def, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le ht.1.le]
    have hc := intervalIntegral.smul_integral_comp_mul_left
      (fun s : ℝ ↦ ((t - s) ^ (1 - q - 1) / Real.Gamma (1 - q)) • deriv y s) t (a := 0) (b := 1)
    rw [mul_zero, mul_one] at hc; rw [← hc, ← intervalIntegral.integral_smul,
      intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
    dsimp only [h]; rw [clampIcc_eq_self (Ioo_subset_Icc_self ht), ← integral_smul]
    refine setIntegral_congr_fun measurableSet_Ioo fun θ hθ ↦ ?_
    rw [mul_comm t θ, (hy_deriv (θ * t) ⟨mul_pos hθ.1 ht.1, by nlinarith [hθ.2, ht.1, ht.2]⟩).deriv,
      smul_smul, smul_smul, smul_smul]; congr 1
    have ht_pow : t * (t ^ (-q) * t ^ (q - 1)) = 1 := by
      rw [mul_left_comm, mul_rpow_sub_one ht.1, ← Real.rpow_add ht.1 (-q) q, neg_add_cancel,
        Real.rpow_zero]
    rw [show 1 - q - 1 = -q by ring, show t - θ * t = t * (1 - θ) by ring,
      Real.mul_rpow ht.1.le (sub_pos.mpr hθ.2).le, Real.mul_rpow hθ.1.le ht.1.le]
    calc (Real.Gamma (1 - q))⁻¹ * ((1 - θ) ^ (-q) * θ ^ (q - 1))
        = (t * (t ^ (-q) * t ^ (q - 1))) *
            ((Real.Gamma (1 - q))⁻¹ * ((1 - θ) ^ (-q) * θ ^ (q - 1))) := by rw [ht_pow, one_mul]
      _ = t * (t ^ (-q) * (1 - θ) ^ (-q) / Real.Gamma (1 - q)) * (θ ^ (q - 1) * t ^ (q - 1)) := by
            ring
  have hrl_eq : ∀ r' ∈ Icc 0 T,
      riemannLiouvilleIntegral q 0 h r' = riemannLiouvilleIntegral q 0 (fun s ↦ f (y s)) r' :=
    fun r' hr' ↦ by
      rw [riemannLiouvilleIntegral_congr (fun s hs ↦ hh_eq s ⟨hs.1, hs.2.trans_le hr'.2⟩),
        riemannLiouvilleIntegral_caputoDeriv_of_integrableOn_deriv hq0 hq1 hr'.1
          (hy_cont.continuousOn.mono (Icc_subset_Icc_right hr'.2))
          (fun s hs ↦ (hy_deriv s ⟨hs.1, hs.2.trans_le hr'.2⟩).differentiableAt)
          (hdy_int.mono_set (Ioo_subset_Ioo_right hr'.2)), hy0, hvol r' hr', add_sub_cancel_left]
  rw [isCaputoLocalSol_iff]
  refine ⟨hT.le, hy_cont.continuousOn, fun t ht ↦ (hy_deriv t ht).differentiableAt, hdy_int,
    fun t ht ↦ riemannLiouvilleIntegrable_one_sub_of_norm_le_sub_rpow hq0 hq1 ht.1
      (hdy_cont.mono (Ioo_subset_Ioo_right ht.2.le))
      ⟨max Mw 0, fun s hs ↦ hdy_bd s ⟨hs.1, hs.2.trans ht.2⟩⟩, fun t ht ↦ ?_⟩
  have hev : riemannLiouvilleIntegral (1 - q) 0 (riemannLiouvilleIntegral q 0 h) =ᶠ[𝓝 t]
      riemannLiouvilleIntegral (1 - q) 0 (riemannLiouvilleIntegral q 0 (fun s ↦ f (y s))) :=
    Filter.eventuallyEq_iff_exists_mem.mpr ⟨Ioo 0 T, Ioo_mem_nhds ht.1 ht.2, fun u hu ↦
      riemannLiouvilleIntegral_congr fun s hs ↦ hrl_eq s ⟨hs.1.le, hs.2.le.trans hu.2.le⟩⟩
  rw [← hh_eq t ht,
    ← riemannLiouvilleDeriv_riemannLiouvilleIntegral hq0 hq1 hh_cont.continuousOn ht,
    riemannLiouvilleDeriv_def, hev.deriv_eq, ← riemannLiouvilleDeriv_def]
  exact riemannLiouvilleDeriv_riemannLiouvilleIntegral hq0 hq1
    (hf_cont.comp hy_cont.continuousOn hy_mem) ht

private lemma mul_mem_Icc_of_Ioo {θ t T : ℝ} (hθ : θ ∈ Ioo 0 1) (ht : t ∈ Icc 0 T) :
    θ * t ∈ Icc 0 T := ⟨mul_nonneg hθ.1.le ht.1, by nlinarith [hθ.2, ht.1, ht.2]⟩

private lemma bielecki_picardY_geom {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {q σ T : ℝ} {K : ℝ≥0} {f : E → E} {x₀ : E}
    (hq0 : 0 < q) (hq1 : q < 1) (hT : 0 < T) (hσ : 0 < σ)
    (hσ_y : (K : ℝ) / Real.Gamma q * (1 / q + 1) * σ ^ (-q) ≤ 1 / 2)
    (hy_cont : ∀ k, Continuous (picardY q f T x₀ k))
    (hf_cont : ∀ k, ContinuousOn (fun s ↦ f (picardY q f T x₀ k s)) (Icc 0 T))
    (hf_lip : ∀ k, ∀ s ∈ Icc 0 T,
      ‖f (picardY q f T x₀ (k + 1) s) - f (picardY q f T x₀ k s)‖ ≤
        (K : ℝ) * ‖picardY q f T x₀ (k + 1) s - picardY q f T x₀ k s‖) :
    ∀ k, bieleckiSup σ T (fun t ↦ picardY q f T x₀ (k + 1) t - picardY q f T x₀ k t) ≤
      bieleckiSup σ T (fun t ↦ picardY q f T x₀ 1 t - picardY q f T x₀ 0 t) * (1 / 2) ^ k :=
  fun k ↦ by induction k with
  | zero => simp
  | succ k ih =>
      have hb_step : bieleckiSup σ T (fun t ↦ picardY q f T x₀ (k + 2) t -
          picardY q f T x₀ (k + 1) t) ≤ (1 / 2) * bieleckiSup σ T (fun t ↦
          picardY q f T x₀ (k + 1) t - picardY q f T x₀ k t) := bieleckiSup_le hT.le fun t ht ↦ by
        rw [picardY_succ q f x₀ (k + 1) ht, picardY_succ q f x₀ k ht, add_sub_add_left_eq_sub]
        exact (bieleckiSup_rl_sub_le hq0 hq1 hσ (hy_cont (k + 1)).continuousOn
          (hy_cont k).continuousOn (hf_cont (k + 1)) (hf_cont k) (hf_lip k) ht).trans
          (mul_le_mul_of_nonneg_right hσ_y (bieleckiSup_nonneg _ _ _))
      exact hb_step.trans ((mul_le_mul_of_nonneg_left ih (by norm_num)).trans_eq (by ring))

private lemma existsUnique_isCaputoLocalSol_of_picardMem {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {q : ℝ} {f : E → E} {f' : E → E →L[ℝ] E}
    {x₀ : E} {r T : ℝ} {K L : ℝ≥0} (hq0 : 0 < q) (hq1 : q < 1) (hT : 0 < T)
    (hf_deriv : ∀ x ∈ Metric.closedBall x₀ r, HasFDerivAt f (f' x) x)
    (hf_lip : LipschitzOnWith K f (Metric.closedBall x₀ r))
    (hf'_lip : LipschitzOnWith L f' (Metric.closedBall x₀ r))
    (hmem : ∀ n, ∀ t ∈ Icc 0 T, picardY q f T x₀ n t ∈ Metric.closedBall x₀ r) :
    ∃ y : ℝ → E, IsCaputoLocalSol q f T y ∧ y 0 = x₀ ∧
      (∀ t ∈ Icc 0 T, y t ∈ Metric.closedBall x₀ r) ∧
      ∀ z : ℝ → E, IsCaputoLocalSol q f T z → z 0 = x₀ →
        (∀ t ∈ Icc 0 T, z t ∈ Metric.closedBall x₀ r) → EqOn z y (Icc 0 T) := by
  have hx₀_mem : x₀ ∈ Metric.closedBall x₀ r := by
    simpa [picardY_zero q f hT.le x₀ 0] using hmem 0 0 ⟨le_rfl, hT.le⟩
  have hr0 : 0 ≤ r := by simpa [Metric.mem_closedBall, dist_self] using hx₀_mem
  have hf_cont : ContinuousOn f (Metric.closedBall x₀ r) := hf_lip.continuousOn
  have hf'_cont : ContinuousOn f' (Metric.closedBall x₀ r) := hf'_lip.continuousOn
  let Mf' : ℝ := ‖f' x₀‖ + (L : ℝ) * r
  have hMf'_nn : 0 ≤ Mf' := add_nonneg (norm_nonneg _) (mul_nonneg L.coe_nonneg hr0)
  have hMf' : ∀ x ∈ Metric.closedBall x₀ r, ‖f' x‖ ≤ Mf' := fun x hx ↦ by
    have h1 := (congrArg norm (add_sub_cancel (f' x₀) (f' x)).symm).le.trans (norm_add_le _ _)
    have h2 := hf'_lip.norm_sub_le hx hx₀_mem
    have h3 : ‖x - x₀‖ ≤ r := by simpa [dist_eq_norm] using Metric.mem_closedBall.mp hx
    nlinarith [L.coe_nonneg]
  let yₙ := picardY q f T x₀
  let wₙ := picardW q f f' T x₀
  have hreg := picard_regularity hq0 hq1 hT hf_deriv hf_cont hf'_cont hmem
  have hmem_all : ∀ k s, yₙ k s ∈ Metric.closedBall x₀ r := fun k s ↦ by
    dsimp only [yₙ]; rw [← picardY_clamp q f hT.le x₀ k s]; exact hmem k _ (clampIcc_mem hT.le s)
  have hfw_cont : ∀ k, Continuous fun s ↦ f' (yₙ k s) (wₙ k s) := fun k ↦
    (hf'_cont.comp_continuous (hreg k).1 (hmem_all k)).clm_apply (hreg k).2.1
  have hfw_bd : ∀ k, ∀ s ∈ Icc 0 T, ‖f' (yₙ k s) (wₙ k s)‖ ≤ Mf' * ‖wₙ k s‖ := fun k s hs ↦
    ((f' _).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hMf' _ (hmem k s hs)) (norm_nonneg _))
  have hG0 : 0 < Real.Gamma q := Real.Gamma_pos_of_pos hq0
  obtain ⟨σ, hσ1, hσ_bd⟩ := exists_sigma_bielecki hq0 (le_trans (by positivity)
    (le_max_left ((K : ℝ) / Real.Gamma q * (1 / q + 1)) (Mf' / Real.Gamma q * (4 / q + 2))))
  have hσ0 : 0 < σ := lt_of_lt_of_le one_pos hσ1
  have hσ_y : (K : ℝ) / Real.Gamma q * (1 / q + 1) * σ ^ (-q) ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hσ0.le _)).trans hσ_bd
  have hσ_w : Mf' / Real.Gamma q * (4 / q + 2) * σ ^ (-q) ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hσ0.le _)).trans hσ_bd
  let W0 : ℝ := 2 * (‖f x₀‖ / Real.Gamma q)
  have hW0_nn : 0 ≤ W0 := by positivity
  have hW_bd : ∀ n, bieleckiSup σ T (wₙ n) ≤ W0 := fun n ↦ by
    induction n with
    | zero => exact bieleckiSup_le hT.le fun _ _ ↦ by simpa [wₙ, picardW] using hW0_nn
    | succ n ih =>
        refine bieleckiSup_le hT.le fun t ht ↦ ?_
        obtain ⟨Mw, hMw⟩ := isCompact_Icc.exists_bound_of_continuousOn
          (s := Icc 0 T) (hreg n).2.1.continuousOn
        have h1 : Real.exp (-σ * t) * ‖(Real.Gamma q)⁻¹ • f x₀‖ ≤ ‖f x₀‖ / Real.Gamma q := by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hG0.le), inv_mul_eq_div]
          exact mul_le_of_le_one_left (by positivity)
            (Real.exp_le_one_iff.mpr (by nlinarith [ht.1]))
        have h2 := bielecki_beta_integral_le hq0 hq1 hσ1 ht.1
          (mul_nonneg hMf'_nn (bieleckiSup_nonneg σ T (wₙ n)))
          ((hfw_cont n).comp (continuous_id.mul continuous_const)).continuousOn
          (fun θ hθ ↦ (hfw_bd n _ (mul_mem_Icc_of_Ioo hθ ht)).trans
            (mul_le_mul_of_nonneg_left (hMw _ (mul_mem_Icc_of_Ioo hθ ht)) hMf'_nn))
          fun θ hθ ↦ (mul_le_mul_of_nonneg_left (hfw_bd n _ (mul_mem_Icc_of_Ioo hθ ht))
            (Real.exp_pos (-σ * (θ * t))).le).trans ((mul_le_mul_of_nonneg_left
              (exp_neg_mul_norm_le_bieleckiSup (hreg n).2.1.continuousOn
                (mul_mem_Icc_of_Ioo hθ ht)) hMf'_nn).trans' (le_of_eq (by ring)))
        have htri : ‖wₙ (n + 1) t‖ ≤ ‖(Real.Gamma q)⁻¹ • f x₀‖ + (t ^ q / Real.Gamma q) *
            ‖∫ θ in Ioo (0 : ℝ) 1, ((1 - θ) ^ (q - 1) * θ ^ (q - 1)) •
              f' (yₙ n (θ * t)) (wₙ n (θ * t))‖ := by
          change ‖picardW q f f' T x₀ (n + 1) t‖ ≤ _; rw [picardW_succ q f f' x₀ n ht]
          refine (norm_add_le _ _).trans_eq ?_
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hG0.le),
            Real.norm_of_nonneg (div_nonneg (Real.rpow_nonneg ht.1 _) hG0.le)]
        have hstep : Mf' * bieleckiSup σ T (wₙ n) / Real.Gamma q * ((4 / q + 2) * σ ^ (-q)) ≤
            1 / 2 * W0 := ((mul_le_mul_of_nonneg_right hσ_w (bieleckiSup_nonneg _ _ _)).trans
              (mul_le_mul_of_nonneg_left ih (by norm_num))).trans_eq' (by ring)
        exact (((mul_le_mul_of_nonneg_left htri (Real.exp_pos (-σ * t)).le).trans_eq
          (mul_add _ _ _)).trans (add_le_add h1 (h2.trans hstep))).trans_eq (by dsimp [W0]; ring)
  let Wstar : ℝ := Real.exp (σ * T) * W0; have hWstar_nn : 0 ≤ Wstar := by positivity
  have hw_unif : ∀ n, ∀ t ∈ Icc 0 T, ‖wₙ n t‖ ≤ Wstar := fun n t ht ↦
    norm_le_exp_mul_of_bielecki hσ0.le ht
      ((exp_neg_mul_norm_le_bieleckiSup (hreg n).2.1.continuousOn ht).trans (hW_bd n))
  let bY : ℕ → ℝ := fun n ↦ bieleckiSup σ T (fun t ↦ yₙ (n + 1) t - yₙ n t)
  let bW : ℕ → ℝ := fun n ↦ bieleckiSup σ T (fun t ↦ wₙ (n + 1) t - wₙ n t)
  have hbY_geom : ∀ n, bY n ≤ bY 0 * (1 / 2) ^ n := bielecki_picardY_geom hq0 hq1 hT hσ0 hσ_y
    (fun k ↦ (hreg k).1) (fun k ↦ hf_cont.comp (hreg k).1.continuousOn fun s hs ↦ hmem k s hs)
    (fun k s hs ↦ hf_lip.norm_sub_le (hmem (k + 1) s hs) (hmem k s hs))
  let Cw : ℝ := (L : ℝ) * Wstar / Real.Gamma q * (4 / q + 2) * σ ^ (-q)
  have hbW_step : ∀ n, bW (n + 1) ≤ (1 / 2) * bW n + Cw * bY n := fun n ↦
    bieleckiSup_le hT.le fun t ht ↦ by
      let g : ℝ → E := fun θ ↦
        f' (yₙ (n + 1) (θ * t)) (wₙ (n + 1) (θ * t)) - f' (yₙ n (θ * t)) (wₙ n (θ * t))
      have hint_d : ∀ k, IntegrableOn (fun θ : ℝ ↦ ((1 - θ) ^ (q - 1) * θ ^ (q - 1)) •
          f' (yₙ k (θ * t)) (wₙ k (θ * t))) (Ioo 0 1) := fun k ↦
        integrableOn_beta_smul (a := q - 1) (b := q - 1) (M := Mf' * Wstar) (by linarith)
          (by linarith) ((hfw_cont k).comp (continuous_id.mul continuous_const)).continuousOn
          fun θ hθ ↦ (hfw_bd k _ (mul_mem_Icc_of_Ioo hθ ht)).trans
            (mul_le_mul_of_nonneg_left (hw_unif k _ (mul_mem_Icc_of_Ioo hθ ht)) hMf'_nn)
      have hw_sub : wₙ (n + 2) t - wₙ (n + 1) t = (t ^ q / Real.Gamma q) •
          ∫ θ in Ioo (0 : ℝ) 1, ((1 - θ) ^ (q - 1) * θ ^ (q - 1)) • g θ := by
        change picardW q f f' T x₀ (n + 2) t - picardW q f f' T x₀ (n + 1) t = _
        rw [picardW_succ q f f' x₀ (n + 1) ht, picardW_succ q f f' x₀ n ht,
          add_sub_add_left_eq_sub, ← smul_sub, ← integral_sub (hint_d (n + 1)) (hint_d n)]
        exact congrArg ((t ^ q / Real.Gamma q) • ·)
          (setIntegral_congr_fun measurableSet_Ioo fun θ _ ↦ (smul_sub _ _ _).symm)
      rw [hw_sub, norm_smul, Real.norm_of_nonneg (div_nonneg (Real.rpow_nonneg ht.1 _) hG0.le)]
      refine (bielecki_beta_integral_le hq0 hq1 hσ1 ht.1 (M₀ := 2 * (Mf' * Wstar)) (add_nonneg
        (mul_nonneg hMf'_nn (bieleckiSup_nonneg _ _ _))
        (mul_nonneg (mul_nonneg L.coe_nonneg hWstar_nn) (bieleckiSup_nonneg _ _ _)))
        (((hfw_cont (n + 1)).sub (hfw_cont n)).comp
          (continuous_id.mul continuous_const)).continuousOn
        (fun θ hθ ↦ ((norm_sub_le _ _).trans (add_le_add
          ((hfw_bd (n + 1) _ (mul_mem_Icc_of_Ioo hθ ht)).trans (mul_le_mul_of_nonneg_left
            (hw_unif (n + 1) _ (mul_mem_Icc_of_Ioo hθ ht)) hMf'_nn))
          ((hfw_bd n _ (mul_mem_Icc_of_Ioo hθ ht)).trans (mul_le_mul_of_nonneg_left
            (hw_unif n _ (mul_mem_Icc_of_Ioo hθ ht)) hMf'_nn)))).trans_eq (by ring)) fun θ hθ ↦ by
          have hθt := mul_mem_Icc_of_Ioo hθ ht
          have hsum : ‖g θ‖ ≤ Mf' * ‖wₙ (n + 1) (θ * t) - wₙ n (θ * t)‖ +
              (L : ℝ) * Wstar * ‖yₙ (n + 1) (θ * t) - yₙ n (θ * t)‖ := by
            rw [show g θ = f' (yₙ (n + 1) (θ * t)) (wₙ (n + 1) (θ * t) - wₙ n (θ * t)) +
              (f' (yₙ (n + 1) (θ * t)) - f' (yₙ n (θ * t))) (wₙ n (θ * t)) from by
              dsimp [g]; simp only [map_sub, sub_apply]; abel]
            exact (norm_add_le _ _).trans (add_le_add (((f' _).le_opNorm _).trans
              (mul_le_mul_of_nonneg_right (hMf' _ (hmem (n + 1) _ hθt)) (norm_nonneg _)))
              ((((f' _ - f' _).le_opNorm _).trans (mul_le_mul (hf'_lip.norm_sub_le
                (hmem (n + 1) _ hθt) (hmem n _ hθt)) (hw_unif n _ hθt) (norm_nonneg _)
                (mul_nonneg L.coe_nonneg (norm_nonneg _)))).trans_eq (by ring)))
          refine (mul_le_mul_of_nonneg_left hsum (Real.exp_pos (-σ * (θ * t))).le).trans ?_
          rw [mul_add, mul_left_comm _ Mf', mul_left_comm _ ((L : ℝ) * Wstar)]
          exact add_le_add
            (mul_le_mul_of_nonneg_left (exp_neg_mul_norm_le_bieleckiSup (σ := σ)
              ((hreg (n + 1)).2.1.sub (hreg n).2.1).continuousOn hθt) hMf'_nn)
            (mul_le_mul_of_nonneg_left (exp_neg_mul_norm_le_bieleckiSup (σ := σ)
              ((hreg (n + 1)).1.sub (hreg n).1).continuousOn hθt)
              (mul_nonneg L.coe_nonneg hWstar_nn))).trans ?_
      change ((Mf' * bW n + (L : ℝ) * Wstar * bY n) / Real.Gamma q) * ((4 / q + 2) * σ ^ (-q)) ≤ _
      rw [show ((Mf' * bW n + (L : ℝ) * Wstar * bY n) / Real.Gamma q) * ((4 / q + 2) * σ ^ (-q)) =
        (Mf' / Real.Gamma q * (4 / q + 2) * σ ^ (-q)) * bW n + Cw * bY n from by dsimp [Cw]; ring]
      exact add_le_add (mul_le_mul_of_nonneg_right hσ_w (bieleckiSup_nonneg _ _ _)) le_rfl
  let D0 : ℝ := max (bW 0) (4 * (Cw * bY 0))
  have hbW_geom : ∀ n, bW n ≤ D0 * (3 / 4) ^ n := fun n ↦ by
    induction n with
    | zero => simp [D0]
    | succ n ih =>
        have h5 : Cw * (bY 0 * (1 / 2) ^ n) ≤ D0 / 4 * (3 / 4) ^ n := by
          rw [← mul_assoc]
          exact mul_le_mul (by linarith [le_max_right (bW 0) (4 * (Cw * bY 0))])
            (pow_le_pow_left₀ (by norm_num) (by norm_num) n : (1 / 2 : ℝ) ^ n ≤ (3 / 4 : ℝ) ^ n)
            (by positivity) (div_nonneg (le_trans (bieleckiSup_nonneg _ _ _) (le_max_left _ _))
              (by norm_num))
        rw [pow_succ']
        linarith [hbW_step n, mul_le_mul_of_nonneg_left ih (by norm_num : (0 : ℝ) ≤ 1 / 2),
          mul_le_mul_of_nonneg_left (hbY_geom n) (by positivity : 0 ≤ Cw), h5]
  let Cy : ℝ := Real.exp (σ * T) * bY 0; let Cw' : ℝ := Real.exp (σ * T) * D0
  obtain ⟨y, hy_cont, hy_lim, hy_err0⟩ := exists_continuous_tendsto_of_le_geometric (C := Cy)
    (r := 1 / 2) (fun n ↦ (hreg n).1) (by norm_num) (by norm_num) fun n t ↦ by
      rw [← picardY_clamp q f hT.le x₀ (n + 1) t, ← picardY_clamp q f hT.le x₀ n t]
      exact (norm_le_exp_mul_of_bielecki hσ0.le (clampIcc_mem hT.le t)
        ((exp_neg_mul_norm_le_bieleckiSup ((hreg (n + 1)).1.sub (hreg n).1).continuousOn
          (clampIcc_mem hT.le t)).trans (hbY_geom n))).trans_eq (by ring)
  obtain ⟨w, hw_cont, hw_lim, hw_err0⟩ := exists_continuous_tendsto_of_le_geometric (C := Cw')
    (r := 3 / 4) (fun n ↦ (hreg n).2.1) (by norm_num) (by norm_num) fun n t ↦ by
      rw [← picardW_clamp q f f' hT.le x₀ (n + 1) t, ← picardW_clamp q f f' hT.le x₀ n t]
      exact (norm_le_exp_mul_of_bielecki hσ0.le (clampIcc_mem hT.le t)
        ((exp_neg_mul_norm_le_bieleckiSup ((hreg (n + 1)).2.1.sub (hreg n).2.1).continuousOn
          (clampIcc_mem hT.le t)).trans (hbW_geom n))).trans_eq (by ring)
  have hy0 : y 0 = x₀ := tendsto_nhds_unique (hy_lim 0)
    (by simp_rw [picardY_zero q f hT.le x₀]; exact tendsto_const_nhds)
  have hy_mem : ∀ t ∈ Icc 0 T, y t ∈ Metric.closedBall x₀ r := fun t ht ↦
    Metric.isClosed_closedBall.mem_of_tendsto (hy_lim t)
      (Filter.Eventually.of_forall fun n ↦ hmem n t ht)
  have hvol : ∀ t ∈ Icc 0 T, y t = x₀ + riemannLiouvilleIntegral q 0 (fun s ↦ f (y s)) t :=
    fun t ht ↦ by
      have htend_y : Tendsto (fun n ↦ K * (2 * Cy * (1 / 2 : ℝ) ^ n) * t ^ q / Real.Gamma (q + 1))
          atTop (𝓝 0) := by
        simpa using ((((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
          (show (1 / 2 : ℝ) < 1 by norm_num)).const_mul (2 * Cy)).const_mul (K : ℝ)).mul_const
          (t ^ q)).div_const (Real.Gamma (q + 1))
      refine tendsto_nhds_unique
        (((hy_lim t).comp (tendsto_add_atTop_nat 1)).congr fun n ↦ picardY_succ q f x₀ n ht)
        (tendsto_const_nhds.add (tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero
          (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) htend_y)))
      have hsub : ContinuousOn (fun s ↦ f (y s)) (Icc 0 t) := hf_cont.comp
        (hy_cont.continuousOn.mono (Icc_subset_Icc_right ht.2)) fun s hs ↦
          hy_mem s ⟨hs.1, hs.2.trans ht.2⟩
      have hsubn : ContinuousOn (fun s ↦ f (yₙ n s)) (Icc 0 t) := hf_cont.comp
        ((hreg n).1.continuousOn.mono (Icc_subset_Icc_right ht.2)) fun s hs ↦
          hmem n s ⟨hs.1, hs.2.trans ht.2⟩
      rw [← riemannLiouvilleIntegral_sub (hsubn.riemannLiouvilleIntegrable hq0)
        (hsub.riemannLiouvilleIntegrable hq0)]
      have hbd := norm_riemannLiouvilleIntegral_le hq0 ht.1 fun s hs ↦
        (hf_lip.norm_sub_le (hmem n s ⟨hs.1.le, hs.2.le.trans ht.2⟩)
          (hy_mem s ⟨hs.1.le, hs.2.le.trans ht.2⟩)).trans (mul_le_mul_of_nonneg_left
          ((hy_err0 n s).trans_eq (show Cy * (1 / 2) ^ n / (1 - 1 / 2) = 2 * Cy * (1 / 2) ^ n
            by ring)) K.coe_nonneg)
      rw [sub_zero] at hbd; exact hbd.trans_eq (by ring)
  obtain ⟨Mw, hMw⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc 0 T) hw_cont.continuousOn
  have hy_w_int : ∀ t ∈ Icc 0 T, y t - x₀ = ∫ s in Ioo 0 t, s ^ (q - 1) • w s := fun t ht ↦ by
    rcases eq_or_lt_of_le ht.1 with rfl | ht0; · simp [hy0]
    have hw_int := integrableOn_rpow_smul hq0 ht0.le hw_cont.continuousOn fun s hs ↦
      hMw s ⟨hs.1.le, hs.2.le.trans ht.2⟩
    have hwn_int : ∀ n, IntegrableOn (fun s ↦ s ^ (q - 1) • wₙ n s) (Ioo 0 t) := fun n ↦
      integrableOn_rpow_smul hq0 ht0.le (hreg n).2.1.continuousOn fun s hs ↦
        hw_unif n s ⟨hs.1.le, hs.2.le.trans ht.2⟩
    have htend_w : Tendsto (fun n ↦ 4 * Cw' * (3 / 4 : ℝ) ^ n * ∫ s in Ioo 0 t, s ^ (q - 1))
        atTop (𝓝 0) := by
      simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
        (show (3 / 4 : ℝ) < 1 by norm_num)).const_mul (4 * Cw')).mul_const
        (∫ s in Ioo 0 t, s ^ (q - 1))
    refine tendsto_nhds_unique (((hy_lim t).sub tendsto_const_nhds).congr fun n ↦ by
      simpa [picardY_zero q f hT.le x₀ n] using eq_add_integral_rpow_of_hasDerivAt hq0 hT
        (hreg n).1.continuousOn (hreg n).2.1.continuousOn (hreg n).2.2 ht)
      (tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ by
        rw [← integral_sub (hwn_int n) hw_int]; refine (norm_integral_le_integral_norm _).trans ?_
        simpa [integral_const_mul] using setIntegral_mono_on ((hwn_int n).sub hw_int).norm
          (((intervalIntegrable_iff_integrableOn_Ioo_of_le ht0.le).mp
            (intervalIntegral.intervalIntegrable_rpow' (by linarith))).const_mul
            (4 * Cw' * (3 / 4) ^ n)) measurableSet_Ioo fun s hs ↦ by
              dsimp only [Pi.sub_apply]
              rw [← smul_sub, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hs.1.le _)]
              exact (mul_le_mul_of_nonneg_left ((hw_err0 n s).trans_eq
                (show Cw' * (3 / 4) ^ n / (1 - 3 / 4) = 4 * Cw' * (3 / 4) ^ n by ring))
                (Real.rpow_nonneg hs.1.le _)).trans_eq (by ring)) htend_w))
  exact ⟨y, isCaputoLocalSol_of_volterra_and_w hq0 hq1 hT hf_cont hy_cont hw_cont hy0 hy_mem hvol
    hy_w_int, hy0, hy_mem, fun z hz_sol hz0 hz_mem ↦
    eqOn_Icc_of_isCaputoLocalSol_of_lipschitzOn hq0 hq1 hf_lip hz_sol
      (isCaputoLocalSol_of_volterra_and_w hq0 hq1 hT hf_cont hy_cont hw_cont hy0 hy_mem hvol
        hy_w_int) hz_mem hy_mem (hz0.trans hy0.symm)⟩

/-! ### 3. Local Existence and Uniqueness on Banach Spaces -/

/-- **Local existence and uniqueness** for autonomous Caputo systems of order $q \in (0, 1)$
on a real Banach space $E$: if $f$ has Lipschitz derivative $f'$ and $\lVert f \rVert \le M$ on
$\overline{B}(x_0, r)$ with $M T^q / \Gamma(q + 1) \le r$, there is a unique local strong
Caputo solution on $[0, T]$ from $x_0$ remaining in $\overline{B}(x_0, r)$. -/
theorem existsUnique_isCaputoLocalSol_of_hasFDerivAt
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {q : ℝ} {f : E → E} {f' : E → E →L[ℝ] E} {x₀ : E} {r M T : ℝ} {K L : ℝ≥0}
    (hq0 : 0 < q) (hq1 : q < 1) (hr : 0 < r) (hM : 0 < M) (hT : 0 < T)
    (hf_deriv : ∀ x ∈ Metric.closedBall x₀ r, HasFDerivAt f (f' x) x)
    (hf_bd : ∀ x ∈ Metric.closedBall x₀ r, ‖f x‖ ≤ M)
    (hf_lip : LipschitzOnWith K f (Metric.closedBall x₀ r))
    (hf'_lip : LipschitzOnWith L f' (Metric.closedBall x₀ r))
    (hMT : M * T ^ q / Real.Gamma (q + 1) ≤ r) :
    ∃ y : ℝ → E, IsCaputoLocalSol q f T y ∧ y 0 = x₀ ∧
      (∀ t ∈ Icc 0 T, y t ∈ Metric.closedBall x₀ r) ∧
      ∀ z : ℝ → E, IsCaputoLocalSol q f T z → z 0 = x₀ →
        (∀ t ∈ Icc 0 T, z t ∈ Metric.closedBall x₀ r) → EqOn z y (Icc 0 T) := by
  refine existsUnique_isCaputoLocalSol_of_picardMem hq0 hq1 hT hf_deriv hf_lip hf'_lip fun n ↦ ?_
  induction n with
  | zero => intro _ _; exact Metric.mem_closedBall_self hr.le
  | succ n ih =>
      intro t ht; rw [Metric.mem_closedBall, dist_eq_norm]; dsimp only [picardY]
      rw [clampIcc_eq_self ht, add_sub_cancel_left]
      have hbd := norm_riemannLiouvilleIntegral_le hq0 ht.1 fun s hs ↦
        hf_bd _ (ih s ⟨hs.1.le, hs.2.le.trans ht.2⟩)
      rw [sub_zero] at hbd
      exact hbd.trans ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow ht.1 ht.2 hq0.le) hM.le)
        (Real.Gamma_pos_of_pos (by linarith)).le).trans hMT)

/-! ### 4. Global Existence and Uniqueness for Globally Lipschitz Vector Fields -/

private lemma locallyLipschitz_of_closedBall {E : Type*} [NormedAddCommGroup E]
    {f : E → E} (hf : ∀ R : ℝ, ∃ K : ℝ≥0, LipschitzOnWith K f (Metric.closedBall 0 R)) :
    LocallyLipschitz f := fun x ↦ by
  obtain ⟨K, hK⟩ := hf (‖x‖ + 1)
  refine ⟨K, Metric.closedBall x 1, Metric.closedBall_mem_nhds x zero_lt_one, hK.mono fun y hy ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right]; rw [Metric.mem_closedBall, dist_eq_norm] at hy
  exact ((congrArg norm (sub_add_cancel y x).symm).le.trans (norm_add_le _ _)).trans
    (by rw [add_comm ‖x‖ 1]; exact add_le_add hy le_rfl)

private lemma exists_isCaputoGlobalSol_of_forall_nat {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {q : ℝ} {f : E → E} {x₀ : E} (hq0 : 0 < q) (hq1 : q < 1)
    (hf_loc : ∀ R : ℝ, ∃ K : ℝ≥0, LipschitzOnWith K f (Metric.closedBall 0 R))
    (hloc : ∀ n : ℕ, ∃ y : ℝ → E, IsCaputoLocalSol q f ((n : ℝ) + 1) y ∧ y 0 = x₀) :
    ∃ y : ℝ → E, IsCaputoGlobalSol q f y ∧ y 0 = x₀ := by
  choose yₙ hyₙ hy₀ using hloc
  have hcompat : ∀ n m, n ≤ m → EqOn (yₙ n) (yₙ m) (Icc 0 ((n : ℝ) + 1)) := fun n m hnm ↦ by
    have hn1 : (n : ℝ) + 1 ≤ (m : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hnm
    obtain ⟨M₁, hM₁⟩ := isCompact_Icc.exists_bound_of_continuousOn (hyₙ n).continuousOn
    obtain ⟨M₂, hM₂⟩ := isCompact_Icc.exists_bound_of_continuousOn
      ((hyₙ m).continuousOn.mono (Icc_subset_Icc_right hn1))
    obtain ⟨K, hK⟩ := hf_loc (max M₁ M₂)
    exact eqOn_Icc_of_isCaputoLocalSol_of_lipschitzOn hq0 hq1 hK (hyₙ n)
      ((hyₙ m).restrict_Icc (by positivity) hn1)
      (fun t ht ↦ by simpa [dist_zero_right] using (hM₁ t ht).trans (le_max_left _ _))
      (fun t ht ↦ by simpa [dist_zero_right] using (hM₂ t ht).trans (le_max_right _ _))
      ((hy₀ n).trans (hy₀ m).symm)
  let y : ℝ → E := fun t ↦ if t ≤ 0 then x₀ else yₙ ⌊t⌋₊ t
  have hsol : ∀ N : ℕ, IsCaputoLocalSol q f ((N : ℝ) + 1) y := fun N ↦ (hyₙ N).congr fun t ht ↦ by
    dsimp only [y]; rcases eq_or_lt_of_le ht.1 with rfl | ht0
    · simp [(hy₀ N).symm]
    · simp only [ht0.not_ge, ↓reduceIte]
      have hfl : ⌊t⌋₊ ≤ N + 1 := by
        rw [← Nat.lt_succ_iff, ← @Nat.cast_lt ℝ]
        exact (Nat.floor_le ht0.le).trans_lt (by push_cast; linarith [ht.2])
      exact (hcompat ⌊t⌋₊ (N + 1) hfl ⟨ht0.le, (Nat.lt_floor_add_one t).le⟩).trans
        (hcompat N (N + 1) (Nat.le_succ N) ht).symm
  refine ⟨y, ?_, by simp [y]⟩; rw [isCaputoGlobalSol_iff]
  exact ⟨fun t ht ↦ ((hsol ⌊t⌋₊).continuousOn t ⟨ht, (Nat.lt_floor_add_one t).le⟩
      ).mono_of_mem_nhdsWithin (mem_nhdsWithin.mpr ⟨Iio ((⌊t⌋₊ : ℝ) + 1), isOpen_Iio,
        Nat.lt_floor_add_one t, fun _ hs ↦ ⟨hs.2, hs.1.le⟩⟩),
    fun t ht ↦ (hsol ⌊t⌋₊).differentiableAt ⟨ht, Nat.lt_floor_add_one t⟩,
    fun T _ ↦ (hsol ⌊T⌋₊).integrableOn_deriv.mono_set
      (Ioo_subset_Ioo_right (Nat.lt_floor_add_one T).le),
    fun t ht ↦ (hsol ⌊t⌋₊).riemannLiouvilleIntegrable ⟨ht, Nat.lt_floor_add_one t⟩,
    fun t ht ↦ (hsol ⌊t⌋₊).caputoDeriv_eq ⟨ht, Nat.lt_floor_add_one t⟩⟩

/-- **Global existence** for autonomous Caputo fractional systems of order $q \in (0, 1)$ on any
real Banach space $E$: if $f$ is everywhere Fréchet differentiable and globally Lipschitz with
locally Lipschitz derivative $f'$, then for every initial datum $x_0 \in E$ there exists a global
strong Caputo solution on $[0, \infty)$ with $y(0) = x_0$. -/
theorem exists_isCaputoGlobalSol_of_hasFDerivAt_bounded
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {q : ℝ} {f : E → E} {f' : E → E →L[ℝ] E} {K : ℝ≥0}
    (hq0 : 0 < q) (hq1 : q < 1) (hf_deriv : ∀ x, HasFDerivAt f (f' x) x)
    (hf_lip : LipschitzWith K f)
    (hf'_loc : ∀ R : ℝ, ∃ L : ℝ≥0, LipschitzOnWith L f' (Metric.closedBall 0 R)) (x₀ : E) :
    ∃ y : ℝ → E, IsCaputoGlobalSol q f y ∧ y 0 = x₀ := by
  refine exists_isCaputoGlobalSol_of_forall_nat hq0 hq1
    (fun _ ↦ ⟨K, hf_lip.lipschitzOnWith⟩) fun n ↦ ?_
  let T : ℝ := (n : ℝ) + 1; have hT : 0 < T := by positivity
  let yₙ := picardY q f T x₀
  have hy_cont : ∀ k, Continuous (yₙ k) := fun k ↦ by
    induction k with
    | zero => exact continuous_const
    | succ k ih => exact continuous_const.add ((continuousOn_riemannLiouvilleIntegral hq0 hT.le
        (hf_lip.continuous.comp ih).continuousOn).comp_continuous (continuous_clampIcc T)
        (clampIcc_mem hT.le))
  obtain ⟨σ, hσ1, hσ_bd⟩ := exists_sigma_bielecki hq0 (by positivity :
    0 ≤ (K : ℝ) / Real.Gamma q * (1 / q + 1))
  have hσ0 : 0 < σ := lt_of_lt_of_le one_pos hσ1
  let b : ℕ → ℝ := fun k ↦ bieleckiSup σ T (fun t ↦ yₙ (k + 1) t - yₙ k t)
  have hb_geom : ∀ k, b k ≤ b 0 * (1 / 2) ^ k := bielecki_picardY_geom hq0 hq1 hT hσ0 hσ_bd hy_cont
    (fun k ↦ (hf_lip.continuous.comp (hy_cont k)).continuousOn) fun _ _ _ ↦ hf_lip.norm_sub_le _ _
  have hb0_nn : 0 ≤ b 0 := bieleckiSup_nonneg _ _ _
  have hb_ind : ∀ k, ∀ t ∈ Icc 0 T,
      ‖yₙ k t - x₀‖ ≤ 2 * Real.exp (σ * T) * b 0 * (1 - (1 / 2) ^ k) := fun k ↦ by
    induction k with
    | zero => intro _ _; simp [yₙ, picardY]
    | succ k ih =>
        intro t ht
        have hstep := norm_le_exp_mul_of_bielecki hσ0.le ht
          ((exp_neg_mul_norm_le_bieleckiSup ((hy_cont (k + 1)).sub (hy_cont k)).continuousOn
            ht).trans (hb_geom k))
        exact (((congrArg norm (sub_add_sub_cancel (yₙ (k + 1) t) (yₙ k t) x₀).symm).le.trans
          (norm_add_le _ _)).trans (add_le_add hstep (ih t ht))).trans_eq (by rw [pow_succ']; ring)
  let r : ℝ := 2 * Real.exp (σ * T) * b 0 + 1
  obtain ⟨L, hL⟩ := hf'_loc (‖x₀‖ + r)
  obtain ⟨y, hsol, hy0, _⟩ := existsUnique_isCaputoLocalSol_of_picardMem hq0 hq1 hT
    (fun x _ ↦ hf_deriv x) hf_lip.lipschitzOnWith (hL.mono fun x hx ↦ by
      rw [Metric.mem_closedBall, dist_zero_right]; rw [Metric.mem_closedBall, dist_eq_norm] at hx
      exact ((congrArg norm (sub_add_cancel x x₀).symm).le.trans (norm_add_le _ _)).trans
        (by rw [add_comm ‖x₀‖ r]; exact add_le_add hx le_rfl)) fun k t ht ↦ by
      rw [Metric.mem_closedBall, dist_eq_norm]
      exact (hb_ind k t ht).trans ((mul_le_mul_of_nonneg_left
        (sub_le_self (1 : ℝ) (pow_nonneg (by norm_num) k)) (by positivity)).trans
        (by dsimp [r]; linarith))
  exact ⟨y, hsol, hy0⟩

/-- **Global existence and uniqueness** for autonomous Caputo fractional systems under global
Lipschitz growth on $f$ and local Lipschitz continuity of $f'$. -/
theorem existsUnique_isCaputoGlobalSol_of_hasFDerivAt_bounded
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {q : ℝ} {f : E → E} {f' : E → E →L[ℝ] E} {K : ℝ≥0}
    (hq0 : 0 < q) (hq1 : q < 1) (hf_deriv : ∀ x, HasFDerivAt f (f' x) x)
    (hf_lip : LipschitzWith K f)
    (hf'_loc : ∀ R : ℝ, ∃ L : ℝ≥0, LipschitzOnWith L f' (Metric.closedBall 0 R)) (x₀ : E) :
    ∃ y : ℝ → E, IsCaputoGlobalSol q f y ∧ y 0 = x₀ ∧
      ∀ z : ℝ → E, IsCaputoGlobalSol q f z → z 0 = x₀ → EqOn z y (Ici 0) := by
  obtain ⟨y, hy, hy0⟩ := exists_isCaputoGlobalSol_of_hasFDerivAt_bounded hq0 hq1 hf_deriv hf_lip
    hf'_loc x₀
  exact ⟨y, hy, hy0, fun z hz hz0 ↦ eqOn_Ici_of_isCaputoGlobalSol_of_locallyLipschitz hq0 hq1
    hf_lip.locallyLipschitz hz hy (hz0.trans hy0.symm)⟩

/-! ### 5. Global Existence and Uniqueness under A Priori Bounds on Hilbert Spaces -/

private lemma norm_le_of_lipschitzOn_zero {E F : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup F] {g : E → F} {K : ℝ≥0} {S : ℝ} (hS : 0 ≤ S)
    (hg : LipschitzOnWith K g (Metric.closedBall 0 S)) {x : E}
    (hx : x ∈ Metric.closedBall (0 : E) S) : ‖g x‖ ≤ ‖g 0‖ + (K : ℝ) * S := by
  have h2 := hg.norm_sub_le hx (Metric.mem_closedBall_self hS); rw [sub_zero] at h2
  have hx' : ‖x‖ ≤ S := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
  exact ((congrArg norm (sub_add_cancel (g x) (g 0)).symm).le.trans (norm_add_le _ _)).trans
    ((add_le_add h2 le_rfl).trans
      ((add_le_add (mul_le_mul_of_nonneg_left hx' K.coe_nonneg) le_rfl).trans_eq (add_comm _ _)))

private lemma norm_smul_sub_smul_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a b : ℝ) (u v : E) : ‖a • u - b • v‖ ≤ |a - b| * ‖u‖ + |b| * ‖u - v‖ := by
  rw [show a • u - b • v = (a - b) • u + b • (u - v) by rw [sub_smul, smul_sub]; abel]
  exact (norm_add_le _ _).trans (by simp only [norm_smul, Real.norm_eq_abs]; rfl)

private lemma norm_smulRight_sub_smulRight_le {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (c d : H →L[ℝ] ℝ) (u v : H) :
    ‖c.smulRight u - d.smulRight v‖ ≤ ‖c - d‖ * ‖u‖ + ‖d‖ * ‖u - v‖ := by
  rw [show c.smulRight u - d.smulRight v = (c - d).smulRight u + d.smulRight (u - v) from by
    ext w; simp [sub_smul, smul_sub]]
  exact (norm_add_le _ _).trans (by simp only [ContinuousLinearMap.norm_smulRight_apply]; rfl)

private lemma smoothTransition_deriv_properties :
    ∃ L₁ L₂ : ℝ≥0, (∀ u : ℝ, ‖deriv Real.smoothTransition u‖ ≤ L₁) ∧
      LipschitzWith L₁ Real.smoothTransition ∧
      LipschitzWith L₂ (deriv Real.smoothTransition) := by
  obtain ⟨M₁, hM₁⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc 0 1)
    ((@Real.smoothTransition.contDiff 2).continuous_deriv (by decide)).continuousOn
  obtain ⟨M₂, hM₂⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc 0 1)
    (((@Real.smoothTransition.contDiff 2).deriv').continuous_deriv (le_refl 1)).continuousOn
  have hd1 : ∀ u ∉ Icc (0 : ℝ) 1, deriv Real.smoothTransition u = 0 := fun u hu ↦ by
    rcases not_and_or.mp hu with h | h
    · exact (Filter.eventuallyEq_iff_exists_mem.mpr ⟨Iio 0, Iio_mem_nhds (not_le.mp h),
        fun _ x ↦ Real.smoothTransition.zero_of_nonpos x.le⟩).deriv_eq.trans (deriv_const u 0)
    · exact (Filter.eventuallyEq_iff_exists_mem.mpr ⟨Ioi 1, Ioi_mem_nhds (not_le.mp h),
        fun _ x ↦ Real.smoothTransition.one_of_one_le x.le⟩).deriv_eq.trans (deriv_const u 1)
  have hd2 : ∀ u ∉ Icc (0 : ℝ) 1, deriv (deriv Real.smoothTransition) u = 0 := fun u hu ↦ by
    rcases not_and_or.mp hu with h | h
    · exact (Filter.eventuallyEq_iff_exists_mem.mpr ⟨Iio 0, Iio_mem_nhds (not_le.mp h),
        fun x hx ↦ hd1 x fun h' ↦ not_le.mpr hx h'.1⟩).deriv_eq.trans (deriv_const u 0)
    · exact (Filter.eventuallyEq_iff_exists_mem.mpr ⟨Ioi 1, Ioi_mem_nhds (not_le.mp h),
        fun x hx ↦ hd1 x fun h' ↦ not_le.mpr hx h'.2⟩).deriv_eq.trans (deriv_const u 0)
  let L₁ : ℝ≥0 := ⟨max M₁ 0, le_max_right _ _⟩
  let L₂ : ℝ≥0 := ⟨max M₂ 0, le_max_right _ _⟩
  have hb1 : ∀ u, ‖deriv Real.smoothTransition u‖ ≤ L₁ := fun u ↦
    if hu : u ∈ Icc 0 1 then (hM₁ u hu).trans (le_max_left _ _) else by simp [hd1 u hu]
  have hb2 : ∀ u, ‖deriv (deriv Real.smoothTransition) u‖ ≤ L₂ := fun u ↦
    if hu : u ∈ Icc 0 1 then (hM₂ u hu).trans (le_max_left _ _) else by simp [hd2 u hu]
  exact ⟨L₁, L₂, hb1,
    lipschitzWith_of_nnNorm_deriv_le
      ((@Real.smoothTransition.contDiff 1).differentiable one_ne_zero)
      (fun u ↦ by rw [← NNReal.coe_le_coe, coe_nnNorm]; exact hb1 u),
    lipschitzWith_of_nnNorm_deriv_le (@Real.smoothTransition.contDiff 2).differentiable_deriv_two
      (fun u ↦ by rw [← NNReal.coe_le_coe, coe_nnNorm]; exact hb2 u)⟩

/-- **Global existence under a priori bounds** on a real Hilbert space $H$: if $f$ is Fréchet
differentiable with locally Lipschitz $f$ and $f'$, and every local Caputo solution from $x_0$
satisfies $\lVert y(t) \rVert \le B(T)$ with monotone $B$, radial cutoff extension yields a
global strong Caputo solution on $[0, \infty)$ with $y(0) = x_0$. -/
theorem exists_isCaputoGlobalSol_of_apriori_bound
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {q : ℝ} {f : H → H} {f' : H → H →L[ℝ] H}
    (hq0 : 0 < q) (hq1 : q < 1) (hf_deriv : ∀ x, HasFDerivAt f (f' x) x)
    (hf_loc : ∀ R : ℝ, ∃ K : ℝ≥0, LipschitzOnWith K f (Metric.closedBall 0 R))
    (hf'_loc : ∀ R : ℝ, ∃ L : ℝ≥0, LipschitzOnWith L f' (Metric.closedBall 0 R))
    (x₀ : H) (B : ℝ → ℝ) (hB_mono : Monotone B)
    (hbound : ∀ T ≥ 0, ∀ y : ℝ → H, IsCaputoLocalSol q f T y → y 0 = x₀ →
      ∀ t ∈ Icc 0 T, ‖y t‖ ≤ B T) :
    ∃ y : ℝ → H, IsCaputoGlobalSol q f y ∧ y 0 = x₀ := by
  obtain ⟨C₁, L₂, hψ₁_bd, hψ₁_lip, hψ₂_lip⟩ := smoothTransition_deriv_properties
  have hinner_bd : ∀ z : H, ‖innerSL ℝ z‖ ≤ ‖z‖ := fun z ↦ ContinuousLinearMap.opNorm_le_bound _
    (norm_nonneg z) fun w ↦ by simpa [innerSL_apply_apply] using abs_real_inner_le_norm z w
  refine exists_isCaputoGlobalSol_of_forall_nat hq0 hq1 hf_loc fun n ↦ ?_
  let T : ℝ := (n : ℝ) + 1; have hT : 0 < T := by positivity
  let R : ℝ := max 1 (max ‖x₀‖ (B T)) + 1
  have hRBT : B T < R := by
    dsimp [R]; linarith [le_max_right ‖x₀‖ (B T), le_max_right 1 (max ‖x₀‖ (B T))]
  have hR1 : 1 < R := by dsimp [R]; linarith [le_max_left 1 (max ‖x₀‖ (B T))]
  let d : ℝ := (R + 1) ^ 2 - R ^ 2; have hd_pos : 0 < d := by dsimp [d]; nlinarith
  let u : H → ℝ := fun x ↦ ((R + 1) ^ 2 - ‖x‖ ^ 2) / d
  let ψ : H → ℝ := fun x ↦ Real.smoothTransition (u x)
  let fR : H → H := fun x ↦ ψ x • f x
  let gψ : H → ℝ := fun x ↦ deriv Real.smoothTransition (u x) * (-2 / d)
  let fR' : H → H →L[ℝ] H := fun x ↦ ψ x • f' x + (gψ x • innerSL ℝ x).smulRight (f x)
  have hfR_deriv : ∀ x, HasFDerivAt fR (fR' x) x := fun x ↦ by
    have hu_sub : HasFDerivAt (fun z : H ↦ (R + 1) ^ 2 - ‖z‖ ^ 2) (0 - 2 • innerSL ℝ x) x :=
      (hasFDerivAt_const ((R + 1) ^ 2) x).sub (hasStrictFDerivAt_norm_sq x).hasFDerivAt
    have hu : HasFDerivAt u ((-2 / d) • innerSL ℝ x) x := by
      refine ((hu_sub.const_smul d⁻¹).congr_of_eventuallyEq (Filter.Eventually.of_forall fun z ↦ by
        simp only [u, div_eq_inv_mul, Pi.smul_apply, smul_eq_mul])).congr_fderiv ?_
      ext w; simp [div_eq_mul_inv]; ring
    have hψd := ((@Real.smoothTransition.contDiff 1).differentiable one_ne_zero (u x)).hasDerivAt
    refine ((hψd.comp_hasFDerivAt x hu).smul (hf_deriv x)).congr_fderiv ?_
    ext w; simp [fR', gψ, ψ, mul_smul]
  have hfR_eq : ∀ x, ‖x‖ ≤ R → fR x = f x := fun x hx ↦ by
    have hu1 : 1 ≤ u x := by
      dsimp [u]; rw [le_div_iff₀ hd_pos]; dsimp [d]; nlinarith [norm_nonneg x]
    simp [fR, ψ, Real.smoothTransition.one_of_one_le hu1]
  obtain ⟨K₁, hK₁⟩ := hf_loc (R + 1); obtain ⟨L₁, hL₁⟩ := hf'_loc (R + 1)
  let CR : ℝ := (‖f' 0‖ + (L₁ : ℝ) * (R + 1)) +
    (C₁ : ℝ) * (2 / d) * (R + 1) * (‖f 0‖ + (K₁ : ℝ) * (R + 1))
  have hCR_nn : 0 ≤ CR := by positivity
  have hg_abs : ∀ z : H, |gψ z| ≤ (C₁ : ℝ) * (2 / d) := fun z ↦ by
    dsimp [gψ]; rw [abs_mul, abs_div, abs_neg, abs_two, abs_of_pos hd_pos]
    exact mul_le_mul_of_nonneg_right (by simpa [Real.norm_eq_abs] using hψ₁_bd (u z))
      (by positivity)
  have hfR'_bd : ∀ x, ‖fR' x‖ ≤ CR := fun x ↦ by
    by_cases hx : ‖x‖ ≤ R + 1
    · have hxcb : x ∈ Metric.closedBall (0 : H) (R + 1) := by simpa [dist_zero_right] using hx
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_smul, Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]
        exact (mul_le_mul_of_nonneg_left (norm_le_of_lipschitzOn_zero (by positivity) hL₁ hxcb)
          (Real.smoothTransition.nonneg _)).trans
          (mul_le_of_le_one_left (by positivity) (Real.smoothTransition.le_one _))
      · rw [ContinuousLinearMap.norm_smulRight_apply, norm_smul, Real.norm_eq_abs]
        exact mul_le_mul (mul_le_mul (hg_abs x) ((hinner_bd x).trans hx) (norm_nonneg _)
          (by positivity)) (norm_le_of_lipschitzOn_zero (by positivity) hK₁ hxcb)
          (norm_nonneg _) (by positivity)
    · have hu0 : u x < 0 := div_neg_of_neg_of_pos (by nlinarith [not_le.mp hx]) hd_pos
      have hev : Real.smoothTransition =ᶠ[𝓝 (u x)] 0 := Filter.eventuallyEq_iff_exists_mem.mpr
        ⟨Iio 0, Iio_mem_nhds hu0, fun _ h ↦ Real.smoothTransition.zero_of_nonpos h.le⟩
      simpa [fR', ψ, gψ, Real.smoothTransition.zero_of_nonpos hu0.le, hev.deriv_eq] using hCR_nn
  have hfR_lip : LipschitzWith ⟨CR, hCR_nn⟩ fR := LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [dist_eq_norm, dist_eq_norm]
    exact convex_univ.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun z _ ↦ (hfR_deriv z).hasFDerivWithinAt) (fun z _ ↦ hfR'_bd z) trivial trivial
  have hfR'_loc : ∀ R' : ℝ, ∃ L' : ℝ≥0, LipschitzOnWith L' fR' (Metric.closedBall 0 R') :=
    fun R' ↦ by
      let S : ℝ := max R' 0; have hS_nn : 0 ≤ S := le_max_right _ _
      obtain ⟨KS, hKS⟩ := hf_loc S; obtain ⟨LS, hLS⟩ := hf'_loc S
      let MfS : ℝ := ‖f 0‖ + (KS : ℝ) * S; let Mf'S : ℝ := ‖f' 0‖ + (LS : ℝ) * S
      have hu_lip : ∀ x ∈ Metric.closedBall (0 : H) S, ∀ y ∈ Metric.closedBall (0 : H) S,
          |u x - u y| ≤ (2 * S / d) * ‖x - y‖ := fun x hx y hy ↦ by
        rw [Metric.mem_closedBall, dist_zero_right] at hx hy
        have hsq : |‖y‖ ^ 2 - ‖x‖ ^ 2| ≤ 2 * S * ‖x - y‖ := by
          rw [show ‖y‖ ^ 2 - ‖x‖ ^ 2 = (‖y‖ + ‖x‖) * (‖y‖ - ‖x‖) by ring, abs_mul,
            abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
          exact mul_le_mul (by linarith) ((abs_norm_sub_norm_le y x).trans_eq (norm_sub_rev y x))
            (abs_nonneg _) (by positivity)
        dsimp [u]; rw [← sub_div, abs_div, abs_of_pos hd_pos,
          show (R + 1) ^ 2 - ‖x‖ ^ 2 - ((R + 1) ^ 2 - ‖y‖ ^ 2) = ‖y‖ ^ 2 - ‖x‖ ^ 2 by ring]
        exact (div_le_div_of_nonneg_right hsq hd_pos.le).trans_eq (by ring)
      let C' : ℝ := (C₁ : ℝ) * (2 * S / d) * Mf'S + (LS : ℝ) +
        ((L₂ : ℝ) * (2 / d) * (2 * S / d) * S + (C₁ : ℝ) * (2 / d)) * MfS +
        (C₁ : ℝ) * (2 / d) * S * (KS : ℝ)
      have hC'_nn : 0 ≤ C' := by positivity
      refine ⟨⟨C', hC'_nn⟩, LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_⟩
      have hxS := Metric.closedBall_subset_closedBall (le_max_left R' 0) hx
      have hyS := Metric.closedBall_subset_closedBall (le_max_left R' 0) hy
      have hx_n : ‖x‖ ≤ S := by simpa [S, Metric.mem_closedBall, dist_zero_right] using hxS
      have hy_n : ‖y‖ ≤ S := by simpa [S, Metric.mem_closedBall, dist_zero_right] using hyS
      have hψ_lip : |ψ x - ψ y| ≤ (C₁ : ℝ) * (2 * S / d) * ‖x - y‖ := by
        have hd := hψ₁_lip.dist_le_mul (u x) (u y); rw [Real.dist_eq] at hd
        exact (hd.trans (mul_le_mul_of_nonneg_left (hu_lip x hxS y hyS) C₁.coe_nonneg)).trans_eq
          (by ring)
      have h1 : ‖ψ x • f' x - ψ y • f' y‖ ≤
          ((C₁ : ℝ) * (2 * S / d) * Mf'S + (LS : ℝ)) * ‖x - y‖ :=
        (norm_smul_sub_smul_le _ _ _ _).trans ((add_le_add (mul_le_mul hψ_lip
          (norm_le_of_lipschitzOn_zero hS_nn hLS hxS) (norm_nonneg _) (by positivity))
          (mul_le_mul ((abs_of_nonneg (Real.smoothTransition.nonneg _)).symm ▸
            Real.smoothTransition.le_one _)
            (by simpa [dist_eq_norm] using hLS.dist_le_mul x hxS y hyS)
            (norm_nonneg _) zero_le_one)).trans_eq (by ring))
      have hg_lip : |gψ x - gψ y| ≤ (L₂ : ℝ) * (2 / d) * (2 * S / d) * ‖x - y‖ := by
        dsimp [gψ]; rw [← sub_mul, abs_mul, abs_div, abs_neg, abs_two, abs_of_pos hd_pos]
        have hd := hψ₂_lip.dist_le_mul (u x) (u y); rw [Real.dist_eq] at hd
        exact (mul_le_mul_of_nonneg_right (hd.trans (mul_le_mul_of_nonneg_left
          (hu_lip x hxS y hyS) L₂.coe_nonneg)) (by positivity)).trans_eq (by ring)
      have hinner_diff : ‖innerSL ℝ x - innerSL ℝ y‖ ≤ ‖x - y‖ := by
        rw [← map_sub]; exact hinner_bd (x - y)
      have hc_lip : ‖gψ x • innerSL ℝ x - gψ y • innerSL ℝ y‖ ≤
          ((L₂ : ℝ) * (2 / d) * (2 * S / d) * S + (C₁ : ℝ) * (2 / d)) * ‖x - y‖ :=
        (norm_smul_sub_smul_le _ _ _ _).trans ((add_le_add
          (mul_le_mul hg_lip ((hinner_bd x).trans hx_n) (norm_nonneg _) (by positivity))
          (mul_le_mul (hg_abs y) hinner_diff (norm_nonneg _) (by positivity))).trans_eq (by ring))
      have hc_bd : ‖gψ y • innerSL ℝ y‖ ≤ (C₁ : ℝ) * (2 / d) * S := by
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul (hg_abs y) ((hinner_bd y).trans hy_n) (norm_nonneg _) (by positivity)
      have h2 : ‖(gψ x • innerSL ℝ x).smulRight (f x) -
          (gψ y • innerSL ℝ y).smulRight (f y)‖ ≤
          (((L₂ : ℝ) * (2 / d) * (2 * S / d) * S + (C₁ : ℝ) * (2 / d)) * MfS +
            (C₁ : ℝ) * (2 / d) * S * (KS : ℝ)) * ‖x - y‖ :=
        (norm_smulRight_sub_smulRight_le _ _ _ _).trans ((add_le_add
          (mul_le_mul hc_lip (norm_le_of_lipschitzOn_zero hS_nn hKS hxS) (norm_nonneg _)
            (by positivity))
          (mul_le_mul hc_bd (by simpa [dist_eq_norm] using hKS.dist_le_mul x hxS y hyS)
            (norm_nonneg _) (by positivity))).trans_eq (by ring))
      rw [dist_eq_norm, dist_eq_norm, show fR' x - fR' y = (ψ x • f' x - ψ y • f' y) +
        ((gψ x • innerSL ℝ x).smulRight (f x) - (gψ y • innerSL ℝ y).smulRight (f y)) by
          dsimp [fR']; abel]
      refine ((norm_add_le _ _).trans (add_le_add h1 h2)).trans_eq ?_
      change _ = C' * ‖x - y‖; dsimp only [C']; ring
  obtain ⟨yR, hyR, hyR0⟩ := exists_isCaputoGlobalSol_of_hasFDerivAt_bounded hq0 hq1 hfR_deriv
    hfR_lip hfR'_loc x₀
  have hloc_of_bd : ∀ t ∈ Icc 0 T, (∀ s ∈ Ioo 0 t, ‖yR s‖ ≤ R) → IsCaputoLocalSol q f t yR :=
    fun t ht hbd ↦ by
      have hR_t := hyR.restrict_Icc ht.1; rw [isCaputoLocalSol_iff] at hR_t ⊢
      exact ⟨hR_t.1, hR_t.2.1, hR_t.2.2.1, hR_t.2.2.2.1, hR_t.2.2.2.2.1,
        fun s hs ↦ by rw [hR_t.2.2.2.2.2 s hs, hfR_eq _ (hbd s hs)]⟩
  let S : Set ℝ := {t ∈ Icc 0 T | R ≤ ‖yR t‖}
  have hS_empty : S = ∅ := by
    by_contra hne
    have hS_closed : IsClosed S :=
      (hyR.continuousOn.mono Icc_subset_Ici_self).preimage_isClosed_of_isClosed isClosed_Icc
        (isClosed_le continuous_const continuous_norm)
    have hS_bdd : BddBelow S := ⟨0, fun _ h ↦ h.1.1⟩
    have ht₁ := hS_closed.csInf_mem (Set.ne_empty_iff_nonempty.mp hne) hS_bdd
    have hsol_t₁ : IsCaputoLocalSol q f (sInf S) yR := hloc_of_bd (sInf S) ht₁.1 fun s hs ↦ by
      by_contra hlt
      exact (not_lt_of_ge (csInf_le hS_bdd ⟨⟨hs.1.le, hs.2.le.trans ht₁.1.2⟩,
        (not_le.mp hlt).le⟩)) hs.2
    linarith [ht₁.2, (hbound (sInf S) ht₁.1.1 yR hsol_t₁ hyR0 (sInf S) ⟨ht₁.1.1, le_rfl⟩).trans
      (hB_mono ht₁.1.2), hRBT]
  refine ⟨yR, hloc_of_bd T ⟨hT.le, le_rfl⟩ fun s hs ↦ ?_, hyR0⟩
  by_contra hlt; have hs_S : s ∈ S := ⟨Ioo_subset_Icc_self hs, (not_le.mp hlt).le⟩
  rw [hS_empty] at hs_S; exact hs_S

/-- **Global existence and uniqueness under a priori bounds** on any real Hilbert space $H$. -/
theorem existsUnique_isCaputoGlobalSol_of_apriori_bound
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {q : ℝ} {f : H → H} {f' : H → H →L[ℝ] H}
    (hq0 : 0 < q) (hq1 : q < 1) (hf_deriv : ∀ x, HasFDerivAt f (f' x) x)
    (hf_loc : ∀ R : ℝ, ∃ K : ℝ≥0, LipschitzOnWith K f (Metric.closedBall 0 R))
    (hf'_loc : ∀ R : ℝ, ∃ L : ℝ≥0, LipschitzOnWith L f' (Metric.closedBall 0 R))
    (x₀ : H) (B : ℝ → ℝ) (hB_mono : Monotone B)
    (hbound : ∀ T ≥ 0, ∀ y : ℝ → H, IsCaputoLocalSol q f T y → y 0 = x₀ →
      ∀ t ∈ Icc 0 T, ‖y t‖ ≤ B T) :
    ∃ y : ℝ → H, IsCaputoGlobalSol q f y ∧ y 0 = x₀ ∧
      ∀ z : ℝ → H, IsCaputoGlobalSol q f z → z 0 = x₀ → EqOn z y (Ici 0) := by
  obtain ⟨y, hy, hy0⟩ := exists_isCaputoGlobalSol_of_apriori_bound hq0 hq1 hf_deriv hf_loc hf'_loc
    x₀ B hB_mono hbound
  exact ⟨y, hy, hy0, fun z hz hz0 ↦ eqOn_Ici_of_isCaputoGlobalSol_of_locallyLipschitz hq0 hq1
    (locallyLipschitz_of_closedBall hf_loc) hz hy (hz0.trans hy0.symm)⟩

end ODE
