module

public import PaperLib.Probability.Moments.KhintchineUnimodal
public import Mathlib.MeasureTheory.Function.L2Space

import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.MeanValue
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-!
# The Vysochanskij–Petunin Inequality

Proves the Vysochanskij–Petunin concentration inequality for Khintchine unimodal real `L²`
random variables (`ProbabilityTheory.vysochanskij_petunin`), building on
`PaperLib.Probability.Moments.KhintchineUnimodal`:
- `ProbabilityTheory.vysochanskij_petunin` and its open-interval and variance-upper-bound forms
  (`measureReal_abs_sub_integral_ge_le_vysochanskij_petunin`,
  `measureReal_sub_integral_lt_ge_vysochanskij_petunin`,
  `measureReal_abs_sub_integral_ge_le_vysochanskij_petunin_of_le`,
  `measureReal_sub_integral_lt_ge_vysochanskij_petunin_of_le`): for any real `L²` random variable
  `X` on `(Ω, μ)` with Khintchine unimodal law `μ.map X` and `t > Real.sqrt (8 / 3 * variance X μ)`,
  `μ.real {ω | t ≤ |X ω - μ[X]|} ≤ 4 * variance X μ / (9 * t ^ 2)`.
- `ProbabilityTheory.vysochanskij_petunin_lt_chebyshev`,
  `ProbabilityTheory.exists_vysochanskij_petunin_threshold_counterexample`: strict Chebyshev
  domination and `√(8 / 3)` threshold-sharpness witnesses (`(1 / 2) δ_0 + (1 / 2) Unif[0, 1]`).

## References

* Lotte Weedage, Nelly Litvak, Clara Stegehuis, *Locating highly connected clusters in large
  networks with HyperLogLog counters*, arXiv:2101.04610 (2021) (source licensed under CC BY
  4.0).
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace ProbabilityTheory

/-! ### Part 1: Vysochanskij–Petunin Concentration Inequality -/

section VysochanskijPetuninInequality

private lemma antitone_mul_integral_nonneg_of_cum {f diff : ℝ → ℝ} {a₀ : ℝ}
    (hf_nn : ∀ x, 0 ≤ f x) (hf_anti : AntitoneOn f (Set.Ioi a₀))
    (hf_int1 : IntegrableOn f (Set.Ioc a₀ (a₀ + 1)) volume)
    (hprod_int : IntegrableOn (fun x ↦ diff x * f x) (Set.Ioi a₀) volume)
    (hdiff_bd : ∀ b : ℝ, a₀ ≤ b → ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ Set.Ioc a₀ b, |diff x| ≤ M)
    (hdiff_int : ∀ b : ℝ, a₀ ≤ b → IntervalIntegrable diff volume a₀ b)
    (hcum : ∀ b : ℝ, a₀ ≤ b → 0 ≤ ∫ x in a₀..b, diff x) :
    0 ≤ ∫ x in Set.Ioi a₀, diff x * f x := by
  have htrunc : ∀ n : ℕ, 0 ≤ ∫ x in Set.Ioc a₀ (a₀ + (n : ℝ) + 1), diff x * f x := by
    intro n
    set b : ℝ := a₀ + (n : ℝ) + 1
    have hab : a₀ ≤ b := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hIoc_eq : ∫ x in Set.Ioc a₀ b, diff x * f x = ∫ x in a₀..b, f x * diff x := by
      rw [← intervalIntegral.integral_of_le hab]
      exact intervalIntegral.integral_congr fun x _ ↦ mul_comm _ _
    rw [hIoc_eq]
    obtain ⟨M, hM_nn, hM_bd⟩ := hdiff_bd b hab
    let ε : ℕ → ℝ := fun m ↦ a₀ + 1 / ((m : ℝ) + 1)
    have hε_gt : ∀ m : ℕ, a₀ < ε m := fun m ↦ by
      have h1 : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
      dsimp only [ε]; linarith
    have hε_le_1 : ∀ m : ℕ, ε m ≤ a₀ + 1 := fun m ↦ by
      have h1 : (1 : ℝ) / ((m : ℝ) + 1) ≤ 1 :=
        div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) m]) (by positivity)
      dsimp only [ε]; linarith
    have hε_le : ∀ m : ℕ, ε m ≤ b := fun m ↦
      (hε_le_1 m).trans (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have hint_prod : IntervalIntegrable (fun x ↦ f x * diff x) volume a₀ b := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
      refine (hprod_int.mono_set Set.Ioc_subset_Ioi_self).congr_fun ?_ measurableSet_Ioc
      intro x _; exact mul_comm _ _
    have h_trunc_nonneg : ∀ m : ℕ, 0 ≤
        ∫ x in a₀..b, (if x ≤ ε m then f (ε m) else f x) * diff x := by
      intro m
      let f_m : ℝ → ℝ := fun x ↦ if x ≤ ε m then f (ε m) else f x
      have hf_m_anti : AntitoneOn f_m (Set.Icc a₀ b) := by
        intro x _ y _ hxy
        dsimp only [f_m]
        by_cases hx : x ≤ ε m <;> by_cases hy : y ≤ ε m
        · simp [hx, hy]
        · simp only [hx, hy, ↓reduceIte]
          exact hf_anti (hε_gt m) ((hε_gt m).trans (not_le.mp hy)) (not_le.mp hy).le
        · exact absurd (hxy.trans hy) hx
        · simp only [hx, hy, ↓reduceIte]
          exact hf_anti ((hε_gt m).trans (not_le.mp hx)) ((hε_gt m).trans (not_le.mp hy)) hxy
      have hf_m_b : 0 ≤ f_m b := by
        dsimp only [f_m]; split_ifs <;> exact hf_nn _
      obtain ⟨ξ, hξ, hmv⟩ :=
        exists_eq_const_mul_intervalIntegral_of_nonneg_of_antitoneOn
          hab hf_m_b hf_m_anti (hdiff_int b hab)
      rw [hmv]
      have hf_m_a0 : f_m a₀ = f (ε m) := by
        dsimp only [f_m]; simp only [(hε_gt m).le, ↓reduceIte]
      rw [hf_m_a0]
      exact mul_nonneg (hf_nn _) (hcum ξ hξ.1)
    have hbound : ∀ m : ℕ,
        |((∫ x in a₀..b, (if x ≤ ε m then f (ε m) else f x) * diff x) -
          (∫ x in a₀..b, f x * diff x))| ≤
          2 * M * ∫ x in Set.Ioc a₀ (ε m), f x := by
      intro m
      let f_m : ℝ → ℝ := fun x ↦ if x ≤ ε m then f (ε m) else f x
      have hf_int_ε : IntegrableOn f (Set.Ioc a₀ (ε m)) volume :=
        hf_int1.mono_set (Set.Ioc_subset_Ioc_right (hε_le_1 m))
      have hprod_ε : IntervalIntegrable (fun x ↦ f x * diff x) volume a₀ (ε m) :=
        hint_prod.mono_set (by
          rw [Set.uIcc_of_le (hε_gt m).le, Set.uIcc_of_le hab]
          exact Set.Icc_subset_Icc_right (hε_le m))
      have hdiff_ε : IntervalIntegrable diff volume a₀ (ε m) :=
        (hdiff_int b hab).mono_set (by
          rw [Set.uIcc_of_le (hε_gt m).le, Set.uIcc_of_le hab]
          exact Set.Icc_subset_Icc_right (hε_le m))
      have hm_int_1 : IntervalIntegrable (fun x ↦ f_m x * diff x) volume a₀ (ε m) := by
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (hε_gt m).le]
        refine ((intervalIntegrable_iff_integrableOn_Ioc_of_le (hε_gt m).le).mp
          (hdiff_ε.const_mul (f (ε m)))).congr_fun ?_ measurableSet_Ioc
        intro x hx
        simp only [f_m, hx.2, ↓reduceIte, mul_comm]
      have hm_int_2 : IntervalIntegrable (fun x ↦ f_m x * diff x) volume (ε m) b := by
        have hprod_rest : IntervalIntegrable (fun x ↦ f x * diff x) volume (ε m) b :=
          hint_prod.mono_set (by
            rw [Set.uIcc_of_le (hε_le m), Set.uIcc_of_le hab]
            exact Set.Icc_subset_Icc_left (hε_gt m).le)
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (hε_le m)] at hprod_rest ⊢
        exact hprod_rest.congr_fun
          (fun x hx ↦ by simp only [f_m, not_le.mpr hx.1, ↓reduceIte]) measurableSet_Ioc
      have hsplit_m : ∫ x in a₀..b, f_m x * diff x =
          (∫ x in a₀..(ε m), f_m x * diff x) + ∫ x in (ε m)..b, f_m x * diff x :=
        (intervalIntegral.integral_add_adjacent_intervals hm_int_1 hm_int_2).symm
      have hsplit_f : ∫ x in a₀..b, f x * diff x =
          (∫ x in a₀..(ε m), f x * diff x) + ∫ x in (ε m)..b, f x * diff x :=
        (intervalIntegral.integral_add_adjacent_intervals hprod_ε
          (hint_prod.mono_set (by
            rw [Set.uIcc_of_le (hε_le m), Set.uIcc_of_le hab]
            exact Set.Icc_subset_Icc_left (hε_gt m).le))).symm
      have hrest_eq : ∫ x in (ε m)..b, f_m x * diff x = ∫ x in (ε m)..b, f x * diff x := by
        rw [intervalIntegral.integral_of_le (hε_le m), intervalIntegral.integral_of_le (hε_le m)]
        exact setIntegral_congr_fun measurableSet_Ioc
          (fun x hx ↦ by simp only [f_m, not_le.mpr hx.1, ↓reduceIte])
      have hdiff_sub : (∫ x in a₀..b, f_m x * diff x) - (∫ x in a₀..b, f x * diff x) =
          (∫ x in a₀..(ε m), f (ε m) * diff x) - ∫ x in a₀..(ε m), f x * diff x := by
        have h1 : ∫ x in a₀..(ε m), f_m x * diff x = ∫ x in a₀..(ε m), f (ε m) * diff x := by
          rw [intervalIntegral.integral_of_le (hε_gt m).le,
            intervalIntegral.integral_of_le (hε_gt m).le]
          exact setIntegral_congr_fun measurableSet_Ioc
            (fun x hx ↦ by simp only [f_m, hx.2, ↓reduceIte])
        linarith [hsplit_m, hsplit_f, hrest_eq, h1]
      rw [hdiff_sub, ← intervalIntegral.integral_sub (hdiff_ε.const_mul (f (ε m))) hprod_ε,
        intervalIntegral.integral_of_le (hε_gt m).le]
      have hpt_bd : ∀ x ∈ Set.Ioc a₀ (ε m), |(f (ε m) * diff x - f x * diff x)| ≤ M * f x := by
        intro x hx
        have hfx_ge : f (ε m) ≤ f x := hf_anti hx.1 (hε_gt m) hx.2
        have habs_diff : |diff x| ≤ M := hM_bd x ⟨hx.1, hx.2.trans (hε_le m)⟩
        have heq : f (ε m) * diff x - f x * diff x = -((f x - f (ε m)) * diff x) := by ring
        rw [heq, abs_neg, abs_mul, abs_of_nonneg (sub_nonneg.mpr hfx_ge)]
        calc (f x - f (ε m)) * |diff x|
            ≤ f x * M := mul_le_mul (by linarith [hf_nn (ε m)]) habs_diff (abs_nonneg _)
              (hf_nn x)
          _ = M * f x := mul_comm _ _
      have hint_sub : IntegrableOn (fun x ↦ f (ε m) * diff x - f x * diff x)
          (Set.Ioc a₀ (ε m)) volume := by
        have h1 : IntegrableOn (fun x ↦ f (ε m) * diff x) (Set.Ioc a₀ (ε m)) volume :=
          (intervalIntegrable_iff_integrableOn_Ioc_of_le (hε_gt m).le).mp
            (hdiff_ε.const_mul (f (ε m)))
        have h2 : IntegrableOn (fun x ↦ f x * diff x) (Set.Ioc a₀ (ε m)) volume :=
          (intervalIntegrable_iff_integrableOn_Ioc_of_le (hε_gt m).le).mp hprod_ε
        exact h1.sub h2
      have habs_int : |∫ x in Set.Ioc a₀ (ε m), (f (ε m) * diff x - f x * diff x)| ≤
          ∫ x in Set.Ioc a₀ (ε m), M * f x := by
        calc |∫ x in Set.Ioc a₀ (ε m), (f (ε m) * diff x - f x * diff x)|
            ≤ ∫ x in Set.Ioc a₀ (ε m), |f (ε m) * diff x - f x * diff x| :=
              abs_integral_le_integral_abs
          _ ≤ ∫ x in Set.Ioc a₀ (ε m), M * f x :=
              setIntegral_mono_on hint_sub.abs (hf_int_ε.const_mul M) measurableSet_Ioc hpt_bd
      rw [integral_const_mul] at habs_int
      have hf_int_nn : 0 ≤ ∫ x in Set.Ioc a₀ (ε m), f x := integral_nonneg hf_nn
      linarith [mul_nonneg hM_nn hf_int_nn]
    have h_tail_zero : Tendsto (fun m : ℕ ↦ -(2 * M * ∫ x in Set.Ioc a₀ (ε m), f x)) atTop
        (𝓝 0) := by
      have hs_anti : Antitone (fun m : ℕ ↦ Set.Ioc a₀ (ε m)) := by
        intro i j hij
        apply Set.Ioc_subset_Ioc_right
        have hij' : (i : ℝ) + 1 ≤ (j : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hij
        have hdiv : (1 : ℝ) / ((j : ℝ) + 1) ≤ 1 / ((i : ℝ) + 1) :=
          one_div_le_one_div_of_le (by positivity) hij'
        dsimp only [ε]; linarith
      have hinter : (⋂ m : ℕ, Set.Ioc a₀ (ε m)) = ∅ := by
        rw [Set.eq_empty_iff_forall_notMem]
        intro x hx
        rw [Set.mem_iInter] at hx
        obtain ⟨m, hm⟩ := exists_nat_one_div_lt (sub_pos.mpr (hx 0).1)
        have hle := (hx m).2
        dsimp only [ε] at hle
        linarith
      have hlim := tendsto_setIntegral_of_antitone (f := f) (μ := volume)
        (fun _ ↦ measurableSet_Ioc) hs_anti
        ⟨0, hf_int1.mono_set (Set.Ioc_subset_Ioc_right (hε_le_1 0))⟩
      rw [hinter, setIntegral_empty] at hlim
      simpa using (hlim.const_mul (2 * M)).neg
    have hle_neg : ∀ m : ℕ,
        -(2 * M * ∫ x in Set.Ioc a₀ (ε m), f x) ≤ ∫ x in a₀..b, f x * diff x := fun m ↦ by
      have h1 := (abs_le.mp (hbound m)).2
      have h2 := h_trunc_nonneg m
      linarith
    exact le_of_tendsto_of_tendsto' h_tail_zero tendsto_const_nhds hle_neg
  have hunion : (⋃ n : ℕ, Set.Ioc a₀ (a₀ + (n : ℝ) + 1)) = Set.Ioi a₀ := by
    ext x; simp only [Set.mem_iUnion, Set.mem_Ioc, Set.mem_Ioi]
    constructor
    · rintro ⟨n, hx, _⟩; exact hx
    · intro hx
      obtain ⟨n, hn⟩ := exists_nat_ge (x - a₀)
      exact ⟨n, hx, by linarith⟩
  have hs_mono : Monotone (fun n : ℕ ↦ Set.Ioc a₀ (a₀ + (n : ℝ) + 1)) := by
    intro i j hij
    apply Set.Ioc_subset_Ioc_right
    have : (i : ℝ) ≤ j := Nat.cast_le.mpr hij
    linarith
  have hlim_n := tendsto_setIntegral_of_monotone (f := fun x ↦ diff x * f x) (μ := volume)
    (fun _ ↦ measurableSet_Ioc) hs_mono (hunion ▸ hprod_int)
  rw [hunion] at hlim_n
  exact ge_of_tendsto hlim_n (Eventually.of_forall htrunc)

private lemma vp_psi_cum_right_nonneg {c t y : ℝ} (hc : 0 ≤ c) (hct : c < t) (hy : c ≤ y) :
    0 ≤ (4 * (y ^ 3 - c ^ 3) - 3 * c ^ 2 * (y - c)) -
      max 0 (y - t) * (9 * (3 * t ^ 2 - 2 * c ^ 2)) := by
  rcases le_or_gt y t with hyt | hty
  · rw [max_eq_left (sub_nonpos.mpr hyt), zero_mul, sub_zero,
      show 4 * (y ^ 3 - c ^ 3) - 3 * c ^ 2 * (y - c) = (y - c) * (2 * y + c) ^ 2 by ring]
    exact mul_nonneg (sub_nonneg.mpr hy) (sq_nonneg _)
  · set r : ℝ := y - t
    have hr_pos : 0 < r := sub_pos.mpr hty
    have ht_pos : 0 < t := hc.trans_lt hct
    rw [max_eq_right hr_pos.le, show y = t + r by ring]
    rcases le_or_gt (4 * t) (15 * r) with hbig | hsmall
    · rw [show (4 * ((t + r) ^ 3 - c ^ 3) - 3 * c ^ 2 * (t + r - c)) -
          r * (9 * (3 * t ^ 2 - 2 * c ^ 2)) =
          (r + 4 * t) * (2 * r - t) ^ 2 + c ^ 2 * (15 * r - 4 * t) + c ^ 2 * (t - c) by ring]
      have : 0 ≤ 15 * r - 4 * t := sub_nonneg.mpr hbig
      have : 0 ≤ t - c := sub_nonneg.mpr hct.le
      positivity
    · rw [show (4 * ((t + r) ^ 3 - c ^ 3) - 3 * c ^ 2 * (t + r - c)) -
          r * (9 * (3 * t ^ 2 - 2 * c ^ 2)) =
          4 * r ^ 3 + 12 * t * r ^ 2 + (t ^ 2 - c ^ 2) * (4 * t - 15 * r) + c ^ 2 * (t - c) by ring]
      have : 0 ≤ t ^ 2 - c ^ 2 := by nlinarith
      have : 0 ≤ 4 * t - 15 * r := sub_nonneg.mpr hsmall.le
      have : 0 ≤ t - c := sub_nonneg.mpr hct.le
      positivity

private lemma vp_psi_cum_left_nonneg {c t y : ℝ} (hc : 0 ≤ c) (hct : c < t) (hy : y ≤ c) :
    0 ≤ (4 * (c ^ 3 - y ^ 3) - 3 * c ^ 2 * (c - y)) -
      max 0 (-t - y) * (9 * (3 * t ^ 2 - 2 * c ^ 2)) := by
  rcases le_or_gt (-t) y with hty | hyt
  · rw [max_eq_left (by linarith), zero_mul, sub_zero,
      show 4 * (c ^ 3 - y ^ 3) - 3 * c ^ 2 * (c - y) = (c - y) * (2 * y + c) ^ 2 by ring]
    exact mul_nonneg (sub_nonneg.mpr hy) (sq_nonneg _)
  · set r : ℝ := -t - y
    have hr_pos : 0 < r := sub_pos.mpr hyt
    have ht_pos : 0 < t := hc.trans_lt hct
    rw [max_eq_right hr_pos.le, show y = -t - r by ring]
    rcases le_or_gt (4 * t) (15 * r) with hbig | hsmall
    · rw [show (4 * (c ^ 3 - (-t - r) ^ 3) - 3 * c ^ 2 * (c - (-t - r))) -
          r * (9 * (3 * t ^ 2 - 2 * c ^ 2)) =
          (r + 4 * t) * (2 * r - t) ^ 2 + c ^ 2 * (15 * r - 4 * t) + c ^ 2 * (t + c) by ring]
      have : 0 ≤ 15 * r - 4 * t := sub_nonneg.mpr hbig
      positivity
    · rw [show (4 * (c ^ 3 - (-t - r) ^ 3) - 3 * c ^ 2 * (c - (-t - r))) -
          r * (9 * (3 * t ^ 2 - 2 * c ^ 2)) =
          4 * r ^ 3 + 12 * t * r ^ 2 + (t ^ 2 - c ^ 2) * (4 * t - 15 * r) + c ^ 2 * (t + c) by ring]
      have : 0 ≤ t ^ 2 - c ^ 2 := by nlinarith
      have : 0 ≤ 4 * t - 15 * r := sub_nonneg.mpr hsmall.le
      positivity

private lemma integral_Iio_split {g : ℝ → ℝ} {c t : ℝ} (hc : 0 ≤ c) (ht_pos : 0 < t) (htc : t ≤ c)
    (hg_supp : ∀ x, c ≤ x → g x = 0) (hg_int : Integrable g volume) :
    ∫ x, g x = (∫ x in Set.Iic (-t), g x) +
      ((∫ x in Set.Ioo (-t) t, g x) + ∫ x in Set.Ico t c, g x) := by
  have huniv_L : ∫ x, g x = ∫ x in Set.Iio c, g x := by
    rw [← integral_indicator measurableSet_Iio]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    by_cases hxc : x < c
    · simp [Set.indicator, hxc]
    · simp [Set.indicator, hxc, hg_supp x (not_lt.mp hxc)]
  have hpart1 : Set.Iio c = Set.Iic (-t) ∪ Set.Ioo (-t) c :=
    (Set.Iic_union_Ioo_eq_Iio ((neg_lt_zero.mpr ht_pos).trans_le hc)).symm
  have hdisj1 : Disjoint (Set.Iic (-t)) (Set.Ioo (-t) c) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt.mpr h1 h2.1
  have hpart2 : Set.Ioo (-t) c = Set.Ioo (-t) t ∪ Set.Ico t c :=
    (Set.Ioo_union_Ico_eq_Ioo (neg_lt_self ht_pos) htc).symm
  have hdisj2 : Disjoint (Set.Ioo (-t) t) (Set.Ico t c) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt.mpr h2.1 h1.2
  rw [huniv_L, hpart1,
    setIntegral_union hdisj1 measurableSet_Ioo hg_int.integrableOn hg_int.integrableOn,
    hpart2,
    setIntegral_union hdisj2 measurableSet_Ico hg_int.integrableOn hg_int.integrableOn]

private lemma vysochanskij_petunin_case2_alg {t h u p1 p_plus M1 M2 σ2 : ℝ}
    (ht_pos : 0 < t) (hh_pos : 0 < h) (hu_pos : 0 < u)
    (hp1_eq : p1 = h * u) (hsq : 8 / 3 * σ2 < t ^ 2)
    (hneg_mean_lb : t * p_plus ≤ M1)
    (hneg_m2_m1 : 2 * (t + u) * M1 - (t + u) ^ 2 * p1 ≤ M2)
    (hm2_neg : h / 3 * ((t + u) ^ 3 - t ^ 3) ≤ M2)
    (hσ2_rest :
      1 / 3 * h * t ^ 3 + (1 / 6 * t ^ 2 * (1 - p1 - p_plus) + t ^ 2 * p_plus) ≤ σ2 - M2) :
    p1 + p_plus ≤ 4 * σ2 / (9 * t ^ 2) := by
  let a : ℝ := t + u
  let w : ℝ := 3 * t / (2 * a)
  have ha_pos : 0 < a := by dsimp only [a]; positivity
  have h2a_ne : 2 * a ≠ 0 := mul_ne_zero two_ne_zero ha_pos.ne'
  have hw_pos : 0 < w := by dsimp only [w]; positivity
  have hw_lt : w < 36 / 5 := by
    dsimp only [w, a]; rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hM2_comb : (36 / 5 - w) * (h / 3 * (a ^ 3 - t ^ 3)) + 3 * t * M1 - w * a ^ 2 * p1 ≤
      36 / 5 * M2 := by
    have hA := mul_le_mul_of_nonneg_left hm2_neg (sub_nonneg.mpr hw_lt.le)
    have hB := mul_le_mul_of_nonneg_left hneg_m2_m1 hw_pos.le
    have hw_id : w * (2 * a * M1 - a ^ 2 * p1) = 3 * t * M1 - w * a ^ 2 * p1 := by
      have h1 : w * (2 * a * M1) = 3 * t * M1 := by
        dsimp only [w]; rw [← mul_assoc, div_mul_cancel₀ _ h2a_ne]
      calc w * (2 * a * M1 - a ^ 2 * p1) = w * (2 * a * M1) - w * (a ^ 2 * p1) := mul_sub _ _ _
        _ = 3 * t * M1 - w * a ^ 2 * p1 := by rw [h1]; ring
    linarith [hA, hB, hw_id]
  rw [le_div_iff₀ (by positivity)]
  let poly_u : ℝ := 3 * (t + u) * ((5 * u - 2 * t) ^ 2 * t + (u - t) ^ 2 * t + 3 * t ^ 3) +
    24 * u ^ 2 * (u - t / 2) ^ 2 + t * u * (22 * (u - 21 / 44 * t) ^ 2 + 87 / 88 * t ^ 2)
  let excess_M2 : ℝ := 36 / 5 * M2 -
    ((36 / 5 - w) * (h / 3 * (a ^ 3 - t ^ 3)) + 3 * t * M1 - w * a ^ 2 * p1)
  have hpoly_nn : 0 ≤ poly_u := by dsimp only [poly_u]; positivity
  have hid : 4 * σ2 - 9 * t ^ 2 * (p1 + p_plus) =
      h / (10 * a) * poly_u + excess_M2 +
      36 / 5 * (σ2 - M2 -
        (1 / 3 * h * t ^ 3 + (1 / 6 * t ^ 2 * (1 - p1 - p_plus) + t ^ 2 * p_plus))) +
      2 / 5 * (3 * t ^ 2 - 8 * σ2) + 3 * t * (M1 - t * p_plus) := by
    have h10a_ne : 10 * a ≠ 0 := mul_ne_zero (by norm_num) ha_pos.ne'
    have hw10 : w * (10 * a) = 15 * t := by
      have : 10 * a = 2 * a * 5 := by ring
      dsimp only [w]; rw [this, ← mul_assoc, div_mul_cancel₀ _ h2a_ne]; ring
    apply mul_right_cancel₀ h10a_ne
    have hmul1 : h / (10 * a) * poly_u * (10 * a) = h * poly_u := by
      rw [mul_right_comm, div_mul_cancel₀ _ h10a_ne]
    have hmul2 : excess_M2 * (10 * a) =
        72 * M2 * a - (72 * a - 15 * t) * (h / 3 * (a ^ 3 - t ^ 3)) -
          30 * t * M1 * a + 15 * t * a ^ 2 * p1 := by
      dsimp only [excess_M2]
      calc (36 / 5 * M2 - ((36 / 5 - w) * (h / 3 * (a ^ 3 - t ^ 3)) +
              3 * t * M1 - w * a ^ 2 * p1)) * (10 * a)
          = 72 * M2 * a - (72 * a - w * (10 * a)) * (h / 3 * (a ^ 3 - t ^ 3)) -
              30 * t * M1 * a + w * (10 * a) * a ^ 2 * p1 := by ring
        _ = 72 * M2 * a - (72 * a - 15 * t) * (h / 3 * (a ^ 3 - t ^ 3)) -
              30 * t * M1 * a + 15 * t * a ^ 2 * p1 := by rw [hw10]
    rw [add_mul, add_mul, add_mul, add_mul, hmul1, hmul2]
    dsimp only [poly_u, a]; rw [hp1_eq]; ring
  have h1 : 0 ≤ h / (10 * a) * poly_u := by positivity
  have h2 : 0 ≤ excess_M2 := by dsimp only [excess_M2]; linarith [hM2_comb]
  have h3 : 0 ≤ 36 / 5 * (σ2 - M2 -
      (1 / 3 * h * t ^ 3 + (1 / 6 * t ^ 2 * (1 - p1 - p_plus) + t ^ 2 * p_plus))) := by
    linarith [hσ2_rest]
  have h4 : 0 ≤ 2 / 5 * (3 * t ^ 2 - 8 * σ2) := by linarith [hsq]
  have h5 : 0 ≤ 3 * t * (M1 - t * p_plus) :=
    mul_nonneg (by positivity) (sub_nonneg.mpr hneg_mean_lb)
  linarith

private lemma vysochanskij_petunin_nonneg_mode_lt {Q : Measure ℝ} [IsProbabilityMeasure Q]
    {f_L f_R : ℝ → ℝ} {c t σ2 : ℝ} (hc : 0 ≤ c) (ht_pos : 0 < t) (hct : c < t)
    (hint1 : Integrable id Q) (hmean : ∫ x, x ∂Q = 0)
    (hint2 : Integrable (fun x : ℝ ↦ x ^ 2) Q) (hσ2 : σ2 = ∫ x, x ^ 2 ∂Q)
    (hsq : 8 / 3 * σ2 < t ^ 2) (hQ_tail_meas : MeasurableSet {x : ℝ | t ≤ |x|})
    (hQ_eval : ∀ g : ℝ → ℝ, Integrable g Q →
      ∫ x, g x ∂Q = Q.real {c} * g c + (∫ x, g x * f_L x) + ∫ x, g x * f_R x)
    (htail_eq : Q.real {x | t ≤ |x|} =
      Q.real {c} * Set.indicator {x | t ≤ |x|} (fun _ ↦ (1 : ℝ)) c +
        (∫ x, Set.indicator {x | t ≤ |x|} (fun _ ↦ (1 : ℝ)) x * f_L x) +
        ∫ x, Set.indicator {x | t ≤ |x|} (fun _ ↦ (1 : ℝ)) x * f_R x)
    (hfL_nn : ∀ x, 0 ≤ f_L x) (hfR_nn : ∀ x, 0 ≤ f_R x)
    (hfL_supp : ∀ x, c ≤ x → f_L x = 0) (hfR_supp : ∀ x, x ≤ c → f_R x = 0)
    (hfL_mono : MonotoneOn f_L (Set.Iio c)) (hfR_anti : AntitoneOn f_R (Set.Ioi c))
    (hfL_int : Integrable f_L volume) (hfR_int : Integrable f_R volume)
    (hxfL_int : Integrable (fun x ↦ x * f_L x) volume)
    (hxfR_int : Integrable (fun x ↦ x * f_R x) volume)
    (hx2fL_int : Integrable (fun x ↦ x ^ 2 * f_L x) volume)
    (hx2fR_int : Integrable (fun x ↦ x ^ 2 * f_R x) volume) :
    Q.real {x | t ≤ |x|} ≤ 4 * σ2 / (9 * t ^ 2) := by
  set den : ℝ := 9 * (3 * t ^ 2 - 2 * c ^ 2)
  have hden_pos : 0 < den := by dsimp only [den]; nlinarith [ht_pos]
  set A : ℝ := 4 / den
  have hA_pos : 0 < A := by positivity
  set k : ℝ := 3 / 2 * c
  let Psi : ℝ → ℝ := fun x ↦ A * (3 * (x - c) ^ 2 + 4 * k * (x - c) + k ^ 2)
  let tailInd : ℝ → ℝ := Set.indicator {x : ℝ | t ≤ |x|} (fun _ ↦ (1 : ℝ))
  have hPsi_c : 0 ≤ Psi c := by
    dsimp only [Psi]
    refine mul_nonneg hA_pos.le ?_
    have : 3 * (c - c) ^ 2 + 4 * k * (c - c) + k ^ 2 = k ^ 2 := by ring
    rw [this]; exact sq_nonneg k
  have hc_not_tail : c ∉ {x : ℝ | t ≤ |x|} := by
    simp [abs_of_nonneg hc, not_le.mpr hct]
  have hPsi_int_Q : Integrable Psi Q := by
    have h1 : Integrable (fun x ↦ 3 * A * x ^ 2 + (4 * A * k - 6 * A * c) * id x +
        A * (3 * c ^ 2 - 4 * k * c + k ^ 2)) Q :=
      ((hint2.const_mul (3 * A)).add (hint1.const_mul (4 * A * k - 6 * A * c))).add
        (integrable_const _)
    exact h1.congr (ae_of_all _ fun x ↦ by dsimp only [Psi, id_eq]; ring)
  have hPsi_Q_val : ∫ x, Psi x ∂Q = 4 * (σ2 - c ^ 2 / 4) / (3 * (3 * t ^ 2 - 2 * c ^ 2)) := by
    have hcongr : ∫ x, Psi x ∂Q = ∫ x, (3 * A * x ^ 2 + (4 * A * k - 6 * A * c) * id x +
        A * (3 * c ^ 2 - 4 * k * c + k ^ 2)) ∂Q :=
      integral_congr_ae (ae_of_all _ fun x ↦ by dsimp only [Psi, id_eq]; ring)
    have hadd1 := integral_add ((hint2.const_mul (3 * A)).add
      (hint1.const_mul (4 * A * k - 6 * A * c)))
      (integrable_const (A * (3 * c ^ 2 - 4 * k * c + k ^ 2)))
    have hadd2 := integral_add (hint2.const_mul (3 * A)) (hint1.const_mul (4 * A * k - 6 * A * c))
    dsimp only [Pi.add_apply] at hadd1
    rw [hcongr, hadd1, hadd2, integral_const_mul, integral_const_mul, integral_const,
      probReal_univ, one_smul]
    simp only [id_eq, hmean]
    rw [← hσ2]
    dsimp only [A, k, den]; field_simp; ring
  have hPsi_le_bound : ∫ x, Psi x ∂Q ≤ 4 * σ2 / (9 * t ^ 2) := by
    have hsub_pos : 0 < 3 * (3 * t ^ 2 - 2 * c ^ 2) := by nlinarith [ht_pos]
    rw [hPsi_Q_val, div_le_div_iff₀ hsub_pos (by positivity)]
    have h1 : 8 * c ^ 2 * σ2 ≤ 3 * c ^ 2 * t ^ 2 := by nlinarith [sq_nonneg c]
    linarith
  have hPsi_fR_int : Integrable (fun x ↦ Psi x * f_R x) volume := by
    have heq : (fun x ↦ Psi x * f_R x) = fun x ↦
        3 * A * (x ^ 2 * f_R x) + (4 * A * k - 6 * A * c) * (x * f_R x) +
          A * (3 * c ^ 2 - 4 * k * c + k ^ 2) * f_R x := by ext x; dsimp only [Psi]; ring
    rw [heq]
    exact ((hx2fR_int.const_mul _).add (hxfR_int.const_mul _)).add (hfR_int.const_mul _)
  have hPsi_fL_int : Integrable (fun x ↦ Psi x * f_L x) volume := by
    have heq : (fun x ↦ Psi x * f_L x) = fun x ↦
        3 * A * (x ^ 2 * f_L x) + (4 * A * k - 6 * A * c) * (x * f_L x) +
          A * (3 * c ^ 2 - 4 * k * c + k ^ 2) * f_L x := by ext x; dsimp only [Psi]; ring
    rw [heq]
    exact ((hx2fL_int.const_mul _).add (hxfL_int.const_mul _)).add (hfL_int.const_mul _)
  have htail_fR_int : Integrable (fun x ↦ tailInd x * f_R x) volume := by
    have h_ind_R : (fun x ↦ tailInd x * f_R x) = Set.indicator (Set.Ici t) f_R := by
      ext x
      by_cases hcx : c < x
      · have habs : t ≤ |x| ↔ t ≤ x := by rw [abs_of_pos (hc.trans_lt hcx)]
        simp [tailInd, Set.indicator, habs]
      · simp [tailInd, Set.indicator, hfR_supp x (not_lt.mp hcx)]
    rw [h_ind_R]; exact hfR_int.indicator measurableSet_Ici
  have htail_fL_int : Integrable (fun x ↦ tailInd x * f_L x) volume := by
    have h_ind_L : (fun x ↦ tailInd x * f_L x) = Set.indicator (Set.Iic (-t)) f_L := by
      ext x
      by_cases hxc : x < c
      · by_cases hx0 : x < 0
        · have habs : t ≤ |x| ↔ x ≤ -t := by
            rw [abs_of_neg hx0]; exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
          simp [tailInd, Set.indicator, habs]
        · have hx0' : 0 ≤ x := le_of_not_gt hx0
          have hnot_tail : ¬ t ≤ |x| := by rw [abs_of_nonneg hx0']; linarith
          have hnot_le : ¬ x ≤ -t := by linarith
          simp [tailInd, Set.indicator, hnot_tail, hnot_le]
      · simp [tailInd, Set.indicator, hfL_supp x (not_lt.mp hxc)]
    rw [h_ind_L]; exact hfL_int.indicator measurableSet_Iic
  have hPsi_cont : Continuous Psi := by dsimp only [Psi]; fun_prop
  have hPsi_simp : ∀ z : ℝ, Psi z = (4 * z ^ 2 - c ^ 2) / (3 * (3 * t ^ 2 - 2 * c ^ 2)) := by
    intro z; dsimp only [Psi, A, k, den]; field_simp; ring
  have hPsi_int_fn : ∀ a b : ℝ,
      ∫ x in a..b, Psi x = (4 * (b ^ 3 - a ^ 3) - 3 * c ^ 2 * (b - a)) / den := by
    intro a b
    have hderiv : ∀ x ∈ Set.uIcc a b,
        HasDerivAt (fun z : ℝ ↦ (4 * z ^ 3 - 3 * c ^ 2 * z) / den) (Psi x) x := by
      intro x _
      have hd : HasDerivAt (fun z : ℝ ↦ 4 * z ^ 3 - 3 * c ^ 2 * z)
          (4 * (3 * x ^ 2) - 3 * c ^ 2 * 1) x :=
        ((hasDerivAt_pow 3 x).const_mul 4).sub ((hasDerivAt_id x).const_mul (3 * c ^ 2))
      convert hd.div_const den using 1
      rw [hPsi_simp x]; dsimp only [den]; field_simp; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (hPsi_cont.intervalIntegrable a b)]
    dsimp only [den]; field_simp; ring
  have hPsi_R_cum : ∀ y : ℝ, c ≤ y → 0 ≤ ∫ x in c..y, (Psi x - tailInd x) := by
    intro y hy
    have hPsi_int : IntervalIntegrable Psi volume c y := hPsi_cont.intervalIntegrable c y
    have htail_int : IntervalIntegrable tailInd volume c y :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hy).mpr
        ((integrableOn_const (hs := measure_Ioc_lt_top.ne)).indicator hQ_tail_meas)
    rw [intervalIntegral.integral_sub hPsi_int htail_int, hPsi_int_fn c y]
    have htail_val : ∫ x in c..y, tailInd x = max 0 (y - t) := by
      rcases le_or_gt y t with hyt | hty
      · have hzero : Set.EqOn tailInd 0 (Set.Ioo c y) := fun x hx ↦ by
          have hnot : ¬ t ≤ |x| := by rw [abs_of_pos (hc.trans_lt hx.1)]; linarith [hx.2]
          simp [tailInd, hnot]
        rw [intervalIntegral.integral_of_le hy, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc,
          setIntegral_eq_zero_of_forall_eq_zero hzero, max_eq_left (by linarith)]
      · have hsplit := intervalIntegral.integral_add_adjacent_intervals
          (htail_int.mono_set (by
            rw [Set.uIcc_of_le hct.le, Set.uIcc_of_le hy]
            exact Set.Icc_subset_Icc_right hty.le))
          (htail_int.mono_set (by
            rw [Set.uIcc_of_le hty.le, Set.uIcc_of_le hy]
            exact Set.Icc_subset_Icc_left hct.le))
        have h1 : ∫ x in c..t, tailInd x = 0 := by
          have hzero : Set.EqOn tailInd 0 (Set.Ioo c t) := fun x hx ↦ by
            have hnot : ¬ t ≤ |x| := by
              rw [abs_of_pos (hc.trans_lt hx.1)]; exact not_le.mpr hx.2
            simp [tailInd, hnot]
          rw [intervalIntegral.integral_of_le hct.le,
            ← Measure.restrict_congr_set Ioo_ae_eq_Ioc,
            setIntegral_eq_zero_of_forall_eq_zero hzero]
        have h2 : ∫ x in t..y, tailInd x = y - t := by
          have hone : Set.EqOn tailInd (fun _ ↦ 1) (Set.Ioc t y) := fun x hx ↦ by
            have hmem : t ≤ |x| := by rw [abs_of_pos (ht_pos.trans hx.1)]; exact hx.1.le
            simp [tailInd, hmem]
          rw [intervalIntegral.integral_of_le hty.le,
            setIntegral_congr_fun measurableSet_Ioc hone, setIntegral_const, smul_eq_mul,
            Real.volume_real_Ioc_of_le hty.le, mul_one]
        rw [← hsplit, h1, zero_add, h2, max_eq_right (by linarith)]
    rw [htail_val, sub_nonneg, le_div_iff₀ hden_pos]
    exact sub_nonneg.mp (vp_psi_cum_right_nonneg hc hct hy)
  have hPsi_L_cum : ∀ u : ℝ, 0 ≤ u →
      0 ≤ ∫ x in (0 : ℝ)..u, (Psi (c - x) - tailInd (c - x)) := by
    intro u _
    have hcomp1 : ∫ x in (0 : ℝ)..u, (Psi (c - x) - tailInd (c - x)) =
        ∫ z in (c - u)..c, (Psi z - tailInd z) := by
      have h := intervalIntegral.integral_comp_sub_left (fun z ↦ Psi z - tailInd z) c
        (a := 0) (b := u)
      simpa only [sub_zero] using h
    rw [hcomp1]
    set y := c - u
    have hy : y ≤ c := by linarith
    have hPsi_int : IntervalIntegrable Psi volume y c := hPsi_cont.intervalIntegrable y c
    have htail_int : IntervalIntegrable tailInd volume y c :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hy).mpr
        ((integrableOn_const (hs := measure_Ioc_lt_top.ne)).indicator hQ_tail_meas)
    rw [intervalIntegral.integral_sub hPsi_int htail_int, hPsi_int_fn y c]
    have htail_val : ∫ z in y..c, tailInd z = max 0 (-t - y) := by
      rcases le_or_gt (-t) y with hty | hyt
      · have hzero : Set.EqOn tailInd 0 (Set.Ioo y c) := fun z hz ↦ by
          rcases lt_or_ge z 0 with hz0 | hz0
          · have hnot : ¬ t ≤ |z| := by rw [abs_of_neg hz0]; linarith [hz.1]
            simp [tailInd, hnot]
          · have hnot : ¬ t ≤ |z| := by rw [abs_of_nonneg hz0]; linarith [hz.2]
            simp [tailInd, hnot]
        rw [intervalIntegral.integral_of_le hy, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc,
          setIntegral_eq_zero_of_forall_eq_zero hzero, max_eq_left (by linarith)]
      · have h_nt_lt_c : -t < c := by linarith
        have hsplit := intervalIntegral.integral_add_adjacent_intervals
          (htail_int.mono_set (by
            rw [Set.uIcc_of_le hyt.le, Set.uIcc_of_le hy]
            exact Set.Icc_subset_Icc_right h_nt_lt_c.le))
          (htail_int.mono_set (by
            rw [Set.uIcc_of_le h_nt_lt_c.le, Set.uIcc_of_le hy]
            exact Set.Icc_subset_Icc_left hyt.le))
        have h1 : ∫ z in y..(-t), tailInd z = -t - y := by
          have hone : Set.EqOn tailInd (fun _ ↦ 1) (Set.Ioo y (-t)) := fun z hz ↦ by
            have hmem : t ≤ |z| := by
              rw [abs_of_neg (hz.2.trans (by linarith))]; linarith [hz.2]
            simp [tailInd, hmem]
          rw [intervalIntegral.integral_of_le hyt.le,
            ← Measure.restrict_congr_set Ioo_ae_eq_Ioc,
            setIntegral_congr_fun measurableSet_Ioo hone, setIntegral_const, smul_eq_mul,
            Real.volume_real_Ioo_of_le hyt.le, mul_one]
        have h2 : ∫ z in (-t)..c, tailInd z = 0 := by
          have hzero : Set.EqOn tailInd 0 (Set.Ioo (-t) c) := fun z hz ↦ by
            rcases lt_or_ge z 0 with hz0 | hz0
            · have hnot : ¬ t ≤ |z| := by rw [abs_of_neg hz0]; linarith [hz.1]
              simp [tailInd, hnot]
            · have hnot : ¬ t ≤ |z| := by rw [abs_of_nonneg hz0]; linarith [hz.2]
              simp [tailInd, hnot]
          rw [intervalIntegral.integral_of_le h_nt_lt_c.le,
            ← Measure.restrict_congr_set Ioo_ae_eq_Ioc,
            setIntegral_eq_zero_of_forall_eq_zero hzero]
        rw [← hsplit, h1, h2, add_zero, max_eq_right (by linarith)]
    rw [htail_val, sub_nonneg, le_div_iff₀ hden_pos]
    exact sub_nonneg.mp (vp_psi_cum_left_nonneg hc hct hy)
  have hR_le : ∫ x, tailInd x * f_R x ≤ ∫ x, Psi x * f_R x := by
    rw [← sub_nonneg, ← integral_sub hPsi_fR_int htail_fR_int]
    have huniv : ∫ x, (Psi x * f_R x - tailInd x * f_R x) =
        ∫ x in Set.Ioi c, (Psi x - tailInd x) * f_R x := by
      rw [← integral_indicator measurableSet_Ioi]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      by_cases hx : c < x
      · simp [Set.indicator, hx, sub_mul]
      · simp [Set.indicator, hx, hfR_supp x (not_lt.mp hx)]
    rw [huniv]
    refine antitone_mul_integral_nonneg_of_cum hfR_nn hfR_anti hfR_int.integrableOn
      ((hPsi_fR_int.sub htail_fR_int).integrableOn.congr_fun
        (fun x _ ↦ (sub_mul _ _ _).symm) measurableSet_Ioi) ?_ ?_ hPsi_R_cum
    · intro b _
      obtain ⟨M0, hM0⟩ := (isCompact_Icc (a := c) (b := b)).exists_bound_of_continuousOn
        hPsi_cont.continuousOn
      refine ⟨|M0| + 1, by positivity, fun x hx ↦ ?_⟩
      have hPsi_bd : |Psi x| ≤ |M0| :=
        (hM0 x (Set.Ioc_subset_Icc_self hx)).trans (le_abs_self M0)
      have htail_bd : |tailInd x| ≤ 1 := by
        dsimp only [tailInd, Set.indicator]; split_ifs <;> norm_num
      exact (abs_sub (Psi x) (tailInd x)).trans (add_le_add hPsi_bd htail_bd)
    · intro b hb
      have h1 : IntervalIntegrable Psi volume c b := hPsi_cont.intervalIntegrable c b
      have h2 : IntervalIntegrable tailInd volume c b :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le hb).mpr
          ((integrableOn_const (hs := measure_Ioc_lt_top.ne)).indicator hQ_tail_meas)
      exact h1.sub h2
  have hL_le : ∫ x, tailInd x * f_L x ≤ ∫ x, Psi x * f_L x := by
    rw [← sub_nonneg, ← integral_sub hPsi_fL_int htail_fL_int]
    have hIio : ∫ x, (Psi x * f_L x - tailInd x * f_L x) =
        ∫ x in Set.Iio c, (Psi x - tailInd x) * f_L x := by
      rw [← integral_indicator measurableSet_Iio]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      by_cases hx : x < c
      · simp [Set.indicator, hx, sub_mul]
      · simp [Set.indicator, hx, hfL_supp x (not_lt.mp hx)]
    let diffL : ℝ → ℝ := fun u ↦ Psi (c - u) - tailInd (c - u)
    let fL_ref : ℝ → ℝ := fun u ↦ f_L (c - u)
    have hrefl : ∫ x in Set.Iio c, (Psi x - tailInd x) * f_L x =
        ∫ u in Set.Ioi (0 : ℝ), diffL u * fL_ref u := by
      rw [← integral_indicator measurableSet_Iio, ← integral_indicator measurableSet_Ioi]
      have hsub := integral_sub_left_eq_self
        (fun x ↦ Set.indicator (Set.Ioi (0 : ℝ)) (fun u ↦ diffL u * fL_ref u) x)
        volume c
      rw [← hsub]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      by_cases hxc : x < c
      · have hcx : 0 < c - x := sub_pos.mpr hxc
        simp [Set.indicator, hxc, hcx, diffL, fL_ref]
      · have hcx : ¬ 0 < c - x := not_lt.mpr (sub_nonpos.mpr (not_lt.mp hxc))
        simp [Set.indicator, hxc, hcx]
    rw [hIio, hrefl]
    refine antitone_mul_integral_nonneg_of_cum (fun u ↦ hfL_nn (c - u))
      ?_ ?_ ?_ ?_ ?_ hPsi_L_cum
    · intro u₁ hu₁ u₂ hu₂ hu
      exact hfL_mono (Set.mem_Iio.mpr (by linarith [Set.mem_Ioi.mp hu₂]))
        (Set.mem_Iio.mpr (by linarith [Set.mem_Ioi.mp hu₁])) (by linarith)
    · exact (hfL_int.comp_sub_left c).integrableOn
    · have hdiffL_int : Integrable (fun u ↦ diffL u * fL_ref u) volume := by
        simpa [diffL, fL_ref, sub_mul] using
          (hPsi_fL_int.sub htail_fL_int).comp_sub_left c
      exact hdiffL_int.integrableOn
    · intro b _
      obtain ⟨M0, hM0⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := b)).exists_bound_of_continuousOn
        (hPsi_cont.comp (continuous_const.sub continuous_id)).continuousOn
      refine ⟨|M0| + 1, by positivity, fun u hu ↦ ?_⟩
      have hPsi_bd : |Psi (c - u)| ≤ |M0| :=
        (hM0 u (Set.Ioc_subset_Icc_self hu)).trans (le_abs_self M0)
      have htail_bd : |tailInd (c - u)| ≤ 1 := by
        dsimp only [tailInd, Set.indicator]; split_ifs <;> norm_num
      exact (abs_sub (Psi (c - u)) (tailInd (c - u))).trans (add_le_add hPsi_bd htail_bd)
    · intro b hb
      have h1 : IntervalIntegrable (fun u ↦ Psi (c - u)) volume 0 b :=
        (hPsi_cont.comp (continuous_const.sub continuous_id)).intervalIntegrable 0 b
      have h2 : IntervalIntegrable (fun u ↦ tailInd (c - u)) volume 0 b :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le hb).mpr
          ((integrableOn_const (hs := measure_Ioc_lt_top.ne)).indicator
            ((measurable_const.sub measurable_id) hQ_tail_meas))
      exact h1.sub h2
  have hQ_tail_le_Psi : Q.real {x | t ≤ |x|} ≤ ∫ x, Psi x ∂Q := by
    have hPsi_eval := hQ_eval Psi hPsi_int_Q
    have htail_simp : Q.real {x | t ≤ |x|} =
        (∫ x, tailInd x * f_L x) + ∫ x, tailInd x * f_R x := by
      dsimp only [tailInd]
      rw [htail_eq, Set.indicator_of_notMem hc_not_tail, mul_zero, zero_add]
    have hPsi_c_nn : 0 ≤ Q.real {c} * Psi c := mul_nonneg measureReal_nonneg hPsi_c
    linarith [hPsi_eval, htail_simp, hPsi_c_nn, hL_le, hR_le]
  exact hQ_tail_le_Psi.trans hPsi_le_bound

private lemma vysochanskij_petunin_nonneg_mode {Q : Measure ℝ} [IsProbabilityMeasure Q]
    {c t : ℝ} (hc : 0 ≤ c) (ht_pos : 0 < t) (hQ : MeasureTheory.IsUnimodalAbout Q c)
    (hint1 : Integrable id Q) (hmean : ∫ x, x ∂Q = 0)
    (hint2 : Integrable (fun x : ℝ ↦ x ^ 2) Q) (hsq : 8 / 3 * (∫ x, x ^ 2 ∂Q) < t ^ 2) :
    Q.real {x | t ≤ |x|} ≤ 4 * (∫ x, x ^ 2 ∂Q) / (9 * t ^ 2) := by
  obtain ⟨f_L, f_R, hfL_m, hfR_m, hfL_nn, hfR_nn, hfL_supp, hfR_supp, hfL_mono, hfR_anti,
    hdecomp⟩ := IsUnimodalAbout.exists_density hQ
  set σ2 : ℝ := ∫ x, x ^ 2 ∂Q
  have hσ2_nn : 0 ≤ σ2 := integral_nonneg fun x ↦ sq_nonneg x
  have hQ_tail_meas : MeasurableSet {x : ℝ | t ≤ |x|} :=
    (isClosed_le continuous_const continuous_abs).measurableSet
  -- Express `Q.real {x | t ≤ |x|}`, `0 = ∫ x ∂Q`, and `σ2 = ∫ x^2 ∂Q` via `f_L` and `f_R`
  have hQ_eval : ∀ g : ℝ → ℝ, Integrable g Q →
      ∫ x, g x ∂Q = Q.real {c} * g c + (∫ x, g x * f_L x) + ∫ x, g x * f_R x := by
    intro g hg
    have hg_d : Integrable g ((Q {c} • Measure.dirac c +
        volume.withDensity (fun x ↦ ENNReal.ofReal (f_L x))) +
        volume.withDensity (fun x ↦ ENNReal.ofReal (f_R x))) :=
      hdecomp ▸ hg
    have hg12 := (integrable_add_measure.mp hg_d).1
    have hg3 := (integrable_add_measure.mp hg_d).2
    have hg1 := (integrable_add_measure.mp hg12).1
    have hg2 := (integrable_add_measure.mp hg12).2
    calc ∫ x, g x ∂Q
        = ∫ x, g x ∂((Q {c} • Measure.dirac c +
            volume.withDensity (fun x ↦ ENNReal.ofReal (f_L x))) +
            volume.withDensity (fun x ↦ ENNReal.ofReal (f_R x))) := by rw [← hdecomp]
      _ = (Q.real {c} * g c + ∫ x, (ENNReal.ofReal (f_L x)).toReal • g x) +
            ∫ x, (ENNReal.ofReal (f_R x)).toReal • g x := by
          rw [integral_add_measure hg12 hg3, integral_add_measure hg1 hg2,
            integral_smul_measure, integral_dirac, smul_eq_mul, measureReal_def,
            integral_withDensity_eq_integral_toReal_smul hfL_m.ennreal_ofReal
              (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top),
            integral_withDensity_eq_integral_toReal_smul hfR_m.ennreal_ofReal
              (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
      _ = Q.real {c} * g c + (∫ x, g x * f_L x) + ∫ x, g x * f_R x := by
          rw [show (∫ x, (ENNReal.ofReal (f_L x)).toReal • g x) = ∫ x, g x * f_L x from
            integral_congr_ae (ae_of_all _ fun x ↦ by
              dsimp only; rw [ENNReal.toReal_ofReal (hfL_nn x), smul_eq_mul, mul_comm]),
            show (∫ x, (ENNReal.ofReal (f_R x)).toReal • g x) = ∫ x, g x * f_R x from
            integral_congr_ae (ae_of_all _ fun x ↦ by
              dsimp only; rw [ENNReal.toReal_ofReal (hfR_nn x), smul_eq_mul, mul_comm])]
  have hmass_eq : 1 = Q.real {c} + (∫ x, f_L x) + ∫ x, f_R x := by
    have h1 := hQ_eval (fun _ ↦ 1) (integrable_const 1)
    simp only [integral_const, probReal_univ, one_smul, mul_one, one_mul] at h1; exact h1
  have hmean_eq : 0 = Q.real {c} * c + (∫ x, x * f_L x) + ∫ x, x * f_R x := by
    simpa [hmean] using hQ_eval id hint1
  have hvar_eq : σ2 = Q.real {c} * c ^ 2 + (∫ x, x ^ 2 * f_L x) + ∫ x, x ^ 2 * f_R x :=
    hQ_eval (fun x ↦ x ^ 2) hint2
  have htail_eq : Q.real {x | t ≤ |x|} =
      Q.real {c} * Set.indicator {x | t ≤ |x|} (fun _ ↦ (1 : ℝ)) c +
        (∫ x, Set.indicator {x | t ≤ |x|} (fun _ ↦ (1 : ℝ)) x * f_L x) +
        ∫ x, Set.indicator {x | t ≤ |x|} (fun _ ↦ (1 : ℝ)) x * f_R x := by
    have h1 := hQ_eval (Set.indicator {x | t ≤ |x|} (fun _ ↦ (1 : ℝ)))
      ((integrable_const (1 : ℝ)).indicator hQ_tail_meas)
    rw [integral_indicator_const (1 : ℝ) hQ_tail_meas, smul_eq_mul, mul_one] at h1; exact h1
  have hf_one_decomp : Integrable (fun _ : ℝ ↦ (1 : ℝ))
      ((Q {c} • Measure.dirac c +
        volume.withDensity (fun x ↦ ENNReal.ofReal (f_L x))) +
        volume.withDensity (fun x ↦ ENNReal.ofReal (f_R x))) := hdecomp ▸ integrable_const (1 : ℝ)
  have hfL_int : Integrable f_L volume := by
    have h1 := (integrable_add_measure.mp (integrable_add_measure.mp hf_one_decomp).1).2
    rw [integrable_withDensity_iff hfL_m.ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)] at h1
    exact h1.congr (ae_of_all _ fun x ↦ by simp [ENNReal.toReal_ofReal (hfL_nn x)])
  have hfR_int : Integrable f_R volume := by
    have h1 := (integrable_add_measure.mp hf_one_decomp).2
    rw [integrable_withDensity_iff hfR_m.ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)] at h1
    exact h1.congr (ae_of_all _ fun x ↦ by simp [ENNReal.toReal_ofReal (hfR_nn x)])
  have hint1_decomp : Integrable (fun x : ℝ ↦ x)
      ((Q {c} • Measure.dirac c +
        volume.withDensity (fun x ↦ ENNReal.ofReal (f_L x))) +
        volume.withDensity (fun x ↦ ENNReal.ofReal (f_R x))) := hdecomp ▸ hint1
  have hxfL_int : Integrable (fun x ↦ x * f_L x) volume := by
    have h1 := (integrable_add_measure.mp (integrable_add_measure.mp hint1_decomp).1).2
    rw [integrable_withDensity_iff hfL_m.ennreal_ofReal (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
      at h1
    exact h1.congr (ae_of_all _ fun x ↦ by simp [ENNReal.toReal_ofReal (hfL_nn x)])
  have hxfR_int : Integrable (fun x ↦ x * f_R x) volume := by
    have h1 := (integrable_add_measure.mp hint1_decomp).2
    rw [integrable_withDensity_iff hfR_m.ennreal_ofReal (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
      at h1
    exact h1.congr (ae_of_all _ fun x ↦ by simp [ENNReal.toReal_ofReal (hfR_nn x)])
  have hint2_decomp : Integrable (fun x : ℝ ↦ x ^ 2)
      ((Q {c} • Measure.dirac c +
        volume.withDensity (fun x ↦ ENNReal.ofReal (f_L x))) +
        volume.withDensity (fun x ↦ ENNReal.ofReal (f_R x))) := hdecomp ▸ hint2
  have hx2fL_int : Integrable (fun x ↦ x ^ 2 * f_L x) volume := by
    have h1 := (integrable_add_measure.mp (integrable_add_measure.mp hint2_decomp).1).2
    rw [integrable_withDensity_iff hfL_m.ennreal_ofReal (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
      at h1
    exact h1.congr (ae_of_all _ fun x ↦ by simp [ENNReal.toReal_ofReal (hfL_nn x)])
  have hx2fR_int : Integrable (fun x ↦ x ^ 2 * f_R x) volume := by
    have h1 := (integrable_add_measure.mp hint2_decomp).2
    rw [integrable_withDensity_iff hfR_m.ennreal_ofReal (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
      at h1
    exact h1.congr (ae_of_all _ fun x ↦ by simp [ENNReal.toReal_ofReal (hfR_nn x)])
  rcases lt_or_ge c t with hct | htc
  · exact vysochanskij_petunin_nonneg_mode_lt hc ht_pos hct hint1 hmean hint2 rfl hsq
      hQ_tail_meas hQ_eval htail_eq hfL_nn hfR_nn hfL_supp hfR_supp hfL_mono hfR_anti
      hfL_int hfR_int hxfL_int hxfR_int hx2fL_int hx2fR_int
  · -- Case 2: `0 < t ≤ c`
    have hc_tail : c ∈ {x : ℝ | t ≤ |x|} := by simp [abs_of_nonneg hc, htc]
    have h_ind_L : (fun x ↦ Set.indicator {x | t ≤ |x|} (fun _ ↦ (1 : ℝ)) x * f_L x) =
        Set.indicator (Set.Iic (-t) ∪ Set.Ico t c) f_L := by
      ext x
      by_cases hxc : x < c
      · by_cases hx0 : x < 0
        · have habs : t ≤ |x| ↔ x ≤ -t := by
            rw [abs_of_neg hx0]; exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
          simp [Set.indicator, habs, not_le.mpr (hx0.trans ht_pos)]
        · have hx0' : 0 ≤ x := le_of_not_gt hx0
          have habs : t ≤ |x| ↔ t ≤ x := by rw [abs_of_nonneg hx0']
          simp [Set.indicator, habs, hxc, (by linarith : ¬ x ≤ -t)]
      · simp [Set.indicator, hfL_supp x (not_lt.mp hxc)]
    have h_ind_R : (fun x ↦ Set.indicator {x | t ≤ |x|} (fun _ ↦ (1 : ℝ)) x * f_R x) = f_R := by
      ext x
      by_cases hcx : c < x
      · have hx_pos : 0 < x := hc.trans_lt hcx
        have habs : t ≤ |x| := by rw [abs_of_pos hx_pos]; linarith
        simp [Set.indicator, habs]
      · simp [hfR_supp x (not_lt.mp hcx)]
    have hIntL : (∫ x, Set.indicator {x | t ≤ |x|} (fun _ ↦ (1 : ℝ)) x * f_L x) =
        ∫ x in Set.Iic (-t) ∪ Set.Ico t c, f_L x := by
      rw [integral_congr_ae (ae_of_all _ (congrFun h_ind_L)),
        integral_indicator (measurableSet_Iic.union measurableSet_Ico)]
    have hIntR : (∫ x, Set.indicator {x | t ≤ |x|} (fun _ ↦ (1 : ℝ)) x * f_R x) =
        ∫ x, f_R x :=
      integral_congr_ae (ae_of_all _ (congrFun h_ind_R))
    set p1 : ℝ := ∫ x in Set.Iic (-t), f_L x
    set p_plus : ℝ := Q.real {c} + (∫ x in Set.Ico t c, f_L x) + ∫ x, f_R x
    have hdisj_L : Disjoint (Set.Iic (-t)) (Set.Ico t c) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt.mpr h1 (by linarith [h2.1])
    have htail_sum : Q.real {x | t ≤ |x|} = p1 + p_plus := by
      have hIicIco : ∫ x in Set.Iic (-t) ∪ Set.Ico t c, f_L x =
          p1 + ∫ x in Set.Ico t c, f_L x :=
        setIntegral_union hdisj_L measurableSet_Ico hfL_int.integrableOn hfL_int.integrableOn
      rw [htail_eq, Set.indicator_of_mem hc_tail, mul_one, hIntL, hIntR, hIicIco]
      dsimp only [p1, p_plus]; ring
    have hp1_nn : 0 ≤ p1 := integral_nonneg fun x ↦ hfL_nn x
    have hp_plus_nn : 0 ≤ p_plus := by
      have h1 : 0 ≤ Q.real {c} := measureReal_nonneg
      have h2 : 0 ≤ ∫ x in Set.Ico t c, f_L x := integral_nonneg fun x ↦ hfL_nn x
      have h3 : 0 ≤ ∫ x, f_R x := integral_nonneg hfR_nn
      linarith
    have hmid_mean : 0 ≤ ∫ x in Set.Ioo (-t) t, x * f_L x := by
      rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc,
        ← intervalIntegral.integral_of_le (by linarith)]
      have hsplit0 : ∫ x in (-t)..t, x * f_L x =
          (∫ x in (-t)..0, x * f_L x) + ∫ x in (0 : ℝ)..t, x * f_L x :=
        (intervalIntegral.integral_add_adjacent_intervals
          (hxfL_int.intervalIntegrable) (hxfL_int.intervalIntegrable)).symm
      have hneg_comp : ∫ x in (-t)..0, x * f_L x = ∫ x in (0 : ℝ)..t, (-x) * f_L (-x) := by
        have h1 := intervalIntegral.integral_comp_neg (fun x ↦ (-x) * f_L (-x))
          (a := -t) (b := 0)
        simp only [neg_neg, neg_zero] at h1; exact h1
      have hadd : (∫ x in (0 : ℝ)..t, (-x) * f_L (-x)) + ∫ x in (0 : ℝ)..t, x * f_L x =
          ∫ x in (0 : ℝ)..t, ((-x) * f_L (-x) + x * f_L x) :=
        (intervalIntegral.integral_add (hxfL_int.comp_neg).intervalIntegrable
          hxfL_int.intervalIntegrable).symm
      rw [hsplit0, hneg_comp, hadd, intervalIntegral.integral_of_le ht_pos.le,
        ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
      refine setIntegral_nonneg measurableSet_Ioo fun x hx ↦ ?_
      have h1 : (-x) * f_L (-x) + x * f_L x = x * (f_L x - f_L (-x)) := by ring
      rw [h1]
      have hf_le : f_L (-x) ≤ f_L x :=
        hfL_mono (Set.mem_Iio.mpr (by linarith [hx.1, hx.2]))
          (Set.mem_Iio.mpr (hx.2.trans_le htc)) (by linarith [hx.1])
      exact mul_nonneg hx.1.le (sub_nonneg.mpr hf_le)
    have hpos_mean : t * p_plus ≤
        Q.real {c} * c + (∫ x in Set.Ico t c, x * f_L x) + ∫ x, x * f_R x := by
      have h1 : t * Q.real {c} ≤ Q.real {c} * c := by
        nlinarith [measureReal_nonneg (μ := Q) (s := {c})]
      have h2 : t * ∫ x in Set.Ico t c, f_L x ≤ ∫ x in Set.Ico t c, x * f_L x := by
        rw [← integral_const_mul]
        exact setIntegral_mono_on (hfL_int.integrableOn.const_mul t) hxfL_int.integrableOn
          measurableSet_Ico fun x hx ↦ mul_le_mul_of_nonneg_right hx.1 (hfL_nn x)
      have h3 : t * ∫ x, f_R x ≤ ∫ x, x * f_R x := by
        rw [← integral_const_mul]
        refine integral_mono (hfR_int.const_mul t) hxfR_int fun x ↦ ?_
        by_cases hcx : c < x
        · exact mul_le_mul_of_nonneg_right (htc.trans hcx.le) (hfR_nn x)
        · simp [hfR_supp x (not_lt.mp hcx)]
      dsimp only [p_plus]; linarith
    have hneg_mean_lb : t * p_plus ≤ ∫ x in Set.Iic (-t), (-x) * f_L x := by
      have hL_split := integral_Iio_split hc ht_pos htc
        (fun x hx ↦ by simp [hfL_supp x hx]) hxfL_int
      have hneg_eq : ∫ x in Set.Iic (-t), (-x) * f_L x = -∫ x in Set.Iic (-t), x * f_L x := by
        have : (fun x ↦ (-x) * f_L x) = fun x ↦ -(x * f_L x) := by ext x; ring
        rw [this, integral_neg]
      have hc_nonneg : 0 ≤ Q.real {c} * c := mul_nonneg measureReal_nonneg hc
      have hR_mean_nn : 0 ≤ ∫ x, x * f_R x := integral_nonneg fun x ↦ by
        by_cases hcx : c < x
        · exact mul_nonneg (hc.trans hcx.le) (hfR_nn x)
        · simp [hfR_supp x (not_lt.mp hcx)]
      linarith [hmean_eq, hc_nonneg, hR_mean_nn, hL_split, hmid_mean, hpos_mean, hneg_eq]
    rcases eq_or_lt_of_le hp1_nn with hp1_zero | hp1_pos
    · have hfL_ae : ∀ᵐ x ∂volume.restrict (Set.Iic (-t)), f_L x = 0 :=
        (setIntegral_eq_zero_iff_of_nonneg_ae (ae_of_all _ hfL_nn)
          hfL_int.integrableOn).mp hp1_zero.symm
      have hneg_zero : ∫ x in Set.Iic (-t), (-x) * f_L x = 0 :=
        integral_eq_zero_of_ae (hfL_ae.mono fun x (hx : f_L x = 0) ↦ by simp [hx])
      have hp_plus_zero : p_plus = 0 := le_antisymm
        (nonpos_of_mul_nonpos_right (hneg_mean_lb.trans_eq hneg_zero) ht_pos) hp_plus_nn
      rw [htail_sum, ← hp1_zero, hp_plus_zero, add_zero]; positivity
    · have hh_pos : 0 < f_L (-t) := by
        by_contra hle; push Not at hle
        have hp1_le : p1 ≤ 0 := setIntegral_nonpos measurableSet_Iic fun x hx ↦ by
          have hx' : x ≤ -t := hx
          exact (hfL_mono (Set.mem_Iio.mpr (by linarith))
            (Set.mem_Iio.mpr (by linarith)) hx').trans hle
        linarith
      set h := f_L (-t)
      set u := p1 / h
      have hu_pos : 0 < u := div_pos hp1_pos hh_pos
      set a := t + u
      let g := Set.indicator (Set.Icc (-a) (-t)) (fun _ : ℝ ↦ h)
      have hsub_cc : Set.Icc (-a) (-t) ⊆ Set.Iic (-t) := fun _ hz ↦ Set.mem_Iic.mpr hz.2
      have hg_int : IntegrableOn g (Set.Iic (-t)) volume :=
        (((continuous_const : Continuous fun _ : ℝ ↦ h).integrableOn_Icc (a := -a)
          (b := -t)).integrable_indicator measurableSet_Icc).integrableOn
      have hg_mass : ∫ x in Set.Iic (-t), g x = p1 := by
        rw [setIntegral_indicator measurableSet_Icc, Set.inter_eq_right.mpr hsub_cc,
          setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (by linarith)]
        simp only [u, a]; have : -t - -(t + p1 / h) = p1 / h := by ring
        rw [this]; field_simp
      have hneg_m2_m1 : 2 * a * (∫ x in Set.Iic (-t), (-x) * f_L x) - a ^ 2 * p1 ≤
          ∫ x in Set.Iic (-t), x ^ 2 * f_L x := by
        have hnonneg : 0 ≤ ∫ x in Set.Iic (-t), (x + a) ^ 2 * f_L x :=
          setIntegral_nonneg measurableSet_Iic fun x _ ↦ mul_nonneg (sq_nonneg _) (hfL_nn x)
        have hneg_xfL : IntegrableOn (fun x ↦ (-x) * f_L x) (Set.Iic (-t)) volume :=
          (hxfL_int.neg).integrableOn.congr_fun
            (fun x _ ↦ (neg_mul x (f_L x)).symm) measurableSet_Iic
        have hdiff_int : IntegrableOn (fun x ↦ x ^ 2 * f_L x - 2 * a * ((-x) * f_L x))
            (Set.Iic (-t)) volume :=
          hx2fL_int.integrableOn.sub (hneg_xfL.const_mul (2 * a))
        have h1 := integral_add hdiff_int (hfL_int.integrableOn.const_mul (a ^ 2))
        have h2 := integral_sub (f := fun x ↦ x ^ 2 * f_L x)
          (g := fun x ↦ 2 * a * ((-x) * f_L x))
          hx2fL_int.integrableOn (hneg_xfL.const_mul (2 * a))
        simp only [integral_const_mul] at h1 h2
        have heq : ∫ x in Set.Iic (-t), (x + a) ^ 2 * f_L x =
            ∫ x in Set.Iic (-t), ((x ^ 2 * f_L x - 2 * a * ((-x) * f_L x)) + a ^ 2 * f_L x) :=
          setIntegral_congr_fun measurableSet_Iic fun x _ ↦ by ring
        have hp1_eq : ∫ x in Set.Iic (-t), f_L x = p1 := rfl
        rw [heq, h1, h2, hp1_eq] at hnonneg
        linarith
      have hm2_neg : h / 3 * (a ^ 3 - t ^ 3) ≤ ∫ x in Set.Iic (-t), x ^ 2 * f_L x := by
        have hcongr_x2 : Set.EqOn (fun x ↦ x ^ 2 * g x)
            (Set.indicator (Set.Icc (-a) (-t)) (fun x ↦ x ^ 2 * h)) (Set.Iic (-t)) := fun x _ ↦ by
          simp [g, Set.indicator]
        have hx2g_int : IntegrableOn (fun x ↦ x ^ 2 * g x) (Set.Iic (-t)) volume :=
          (((continuous_pow 2 |>.mul continuous_const).integrableOn_Icc (a := -a)
            (b := -t)).integrable_indicator measurableSet_Icc).integrableOn.congr_fun
            hcongr_x2.symm measurableSet_Iic
        have hx2g_val : ∫ x in Set.Iic (-t), x ^ 2 * g x = h / 3 * (a ^ 3 - t ^ 3) := by
          have hftc : ∫ x in (-a)..(-t), x ^ 2 = ((-t) ^ 3 - (-a) ^ 3) / 3 := by
            have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt
              (f := fun y : ℝ ↦ y ^ 3 / 3) (f' := fun y : ℝ ↦ y ^ 2)
              (fun y _ ↦ by convert (hasDerivAt_pow 3 y).div_const (3 : ℝ) using 1; ring)
              ((continuous_pow 2).intervalIntegrable (-a) (-t))
            rw [h1]; ring
          rw [setIntegral_congr_fun measurableSet_Iic hcongr_x2,
            setIntegral_indicator measurableSet_Icc, Set.inter_eq_right.mpr hsub_cc,
            ← Measure.restrict_congr_set Ioc_ae_eq_Icc,
            ← intervalIntegral.integral_of_le (by linarith),
            intervalIntegral.integral_mul_const, hftc]; ring
        have hpt : ∀ x ∈ Set.Iic (-t), 0 ≤ (x ^ 2 - a ^ 2) * (f_L x - g x) := by
          intro x hx
          have hx' : x ≤ -t := hx
          rcases lt_or_ge x (-a) with hlt_a | hge_a
          · have h2 : g x = 0 := Set.indicator_of_notMem
              (s := Set.Icc (-a) (-t)) (fun hmem ↦ not_lt.mpr hmem.1 hlt_a) _
            have hxa : 0 ≤ x ^ 2 - a ^ 2 := by
              have hfac : x ^ 2 - a ^ 2 = (x + a) * (x - a) := by ring
              rw [hfac]; exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
            rw [h2, sub_zero]; exact mul_nonneg hxa (hfL_nn x)
          · have h2 : g x = h := Set.indicator_of_mem (s := Set.Icc (-a) (-t)) ⟨hge_a, hx'⟩ _
            have h3 : f_L x ≤ h :=
              hfL_mono (b := -t) (Set.mem_Iio.mpr (by linarith)) (Set.mem_Iio.mpr (by linarith)) hx'
            have hxa : x ^ 2 - a ^ 2 ≤ 0 := by
              have hfac : x ^ 2 - a ^ 2 = (x + a) * (x - a) := by ring
              rw [hfac]; exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
            rw [h2]; exact mul_nonneg_of_nonpos_of_nonpos hxa (sub_nonpos.mpr h3)
        have hnonneg : 0 ≤ ∫ x in Set.Iic (-t), (x ^ 2 - a ^ 2) * (f_L x - g x) :=
          setIntegral_nonneg measurableSet_Iic hpt
        have hx2_sub_int : IntegrableOn (fun x ↦ x ^ 2 * f_L x - x ^ 2 * g x)
            (Set.Iic (-t)) volume :=
          hx2fL_int.integrableOn.sub hx2g_int
        have hfg_sub_int : IntegrableOn (fun x ↦ f_L x - g x) (Set.Iic (-t)) volume :=
          hfL_int.integrableOn.sub hg_int
        have h1 := integral_sub (f := fun x ↦ x ^ 2 * f_L x - x ^ 2 * g x)
          (g := fun x ↦ a ^ 2 * (f_L x - g x)) hx2_sub_int (hfg_sub_int.const_mul (a ^ 2))
        have h2 := integral_sub (f := fun x ↦ x ^ 2 * f_L x) (g := fun x ↦ x ^ 2 * g x)
          hx2fL_int.integrableOn hx2g_int
        have h3 := integral_sub (f := f_L) (g := g) hfL_int.integrableOn hg_int
        simp only [integral_const_mul] at h1 h2 h3
        have hp1_eq : ∫ x in Set.Iic (-t), f_L x = p1 := rfl
        rw [h3, hp1_eq, hg_mass, sub_self, mul_zero, sub_zero] at h1
        have heq : ∫ x in Set.Iic (-t), (x ^ 2 - a ^ 2) * (f_L x - g x) =
            ∫ x in Set.Iic (-t), (x ^ 2 * f_L x - x ^ 2 * g x) - a ^ 2 * (f_L x - g x) :=
          setIntegral_congr_fun measurableSet_Iic fun x _ ↦ by ring
        linarith [hnonneg, heq, h1, h2, hx2g_val]
      have hm2_mid_h : 2 / 3 * h * t ^ 3 ≤ ∫ x in Set.Ioo (-t) t, x ^ 2 * f_L x := by
        have hdom : ∀ x ∈ Set.Ioo (-t) t, x ^ 2 * h ≤ x ^ 2 * f_L x := fun x hx ↦
          mul_le_mul_of_nonneg_left
            (hfL_mono (by linarith [hx.1] : -t < c) (hx.2.trans_le htc) hx.1.le)
            (sq_nonneg x)
        have hmono_int : ∫ x in Set.Ioo (-t) t, x ^ 2 * h ≤
            ∫ x in Set.Ioo (-t) t, x ^ 2 * f_L x :=
          setIntegral_mono_on
            ((continuous_pow 2 |>.mul continuous_const).integrableOn_Icc.mono_set
              Ioo_subset_Icc_self)
            hx2fL_int.integrableOn measurableSet_Ioo hdom
        have hftc : ∫ x in (-t)..t, x ^ 2 = (t ^ 3 - (-t) ^ 3) / 3 := by
          have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt
            (f := fun y : ℝ ↦ y ^ 3 / 3) (f' := fun y : ℝ ↦ y ^ 2)
            (fun y _ ↦ by convert (hasDerivAt_pow 3 y).div_const (3 : ℝ) using 1; ring)
            ((continuous_pow 2).intervalIntegrable (-t) t)
          rw [h1]; ring
        have hval : ∫ x in Set.Ioo (-t) t, x ^ 2 * h = 2 / 3 * h * t ^ 3 := by
          rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc,
            ← intervalIntegral.integral_of_le (by linarith),
            intervalIntegral.integral_mul_const, hftc]
          ring
        linarith
      have hmid_mass : ∫ x in Set.Ioo (-t) t, f_L x = 1 - p1 - p_plus := by
        have hL_mass_split := integral_Iio_split hc ht_pos htc hfL_supp hfL_int
        dsimp only [p1, p_plus]; linarith [hmass_eq, hL_mass_split]
      have hm2_mid : 1 / 3 * h * t ^ 3 + 1 / 6 * t ^ 2 * (1 - p1 - p_plus) ≤
          ∫ x in Set.Ioo (-t) t, x ^ 2 * f_L x := by
        have hpart : Set.Ioo (-t) t = Set.Ioc (-t) 0 ∪ Set.Ioo 0 t :=
          (Set.Ioc_union_Ioo_eq_Ioo (by linarith) ht_pos).symm
        have hdisj : Disjoint (Set.Ioc (-t) 0) (Set.Ioo 0 t) :=
          Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt.mpr h1.2 h2.1
        have hfL_le_of_lt : ∀ {u v : ℝ}, u ≤ v → v < c → f_L u ≤ f_L v := fun {u v} huv hvc ↦
          hfL_mono (Set.mem_Iio.mpr (huv.trans_lt hvc)) (Set.mem_Iio.mpr hvc) huv
        have hdom_h : ∀ x ∈ Set.Ioo (-t) t, h ≤ f_L x := fun x hx ↦
          hfL_le_of_lt hx.1.le (hx.2.trans_le htc)
        have h_g_int : IntegrableOn (fun x ↦ f_L x - h) (Set.Ioo (-t) t) volume :=
          hfL_int.integrableOn.sub (integrableOn_const (hs := measure_Ioo_lt_top.ne))
        have h_g_1_le_2 : ∫ x in Set.Ioc (-t) 0, (f_L x - h) ≤
            ∫ x in Set.Ioo 0 t, (f_L x - h) := by
          rw [← intervalIntegral.integral_of_le (by linarith)]
          have hneg_c : ∫ x in (-t)..0, (f_L x - h) = ∫ x in (0 : ℝ)..t, (f_L (-x) - h) := by
            have h1 := intervalIntegral.integral_comp_neg (fun x ↦ f_L (-x) - h)
              (a := -t) (b := 0)
            simp only [neg_neg, neg_zero] at h1
            exact h1
          rw [hneg_c, intervalIntegral.integral_of_le ht_pos.le,
            ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
          exact setIntegral_mono_on
            (hfL_int.comp_neg.integrableOn.sub (integrableOn_const (hs := measure_Ioo_lt_top.ne)))
            (hfL_int.integrableOn.sub (integrableOn_const (hs := measure_Ioo_lt_top.ne)))
            measurableSet_Ioo fun x hx ↦ sub_le_sub_right
              (hfL_le_of_lt (by linarith [hx.1]) (hx.2.trans_le htc)) h
        have h_g_mass : ∫ x in Set.Ioo (-t) t, (f_L x - h) = 1 - p1 - p_plus - 2 * h * t := by
          rw [integral_sub hfL_int.integrableOn
            (integrableOn_const (hs := measure_Ioo_lt_top.ne)),
            setIntegral_const, smul_eq_mul, Real.volume_real_Ioo_of_le (by linarith),
            hmid_mass]
          ring
        have h_g_half : (1 - p1 - p_plus - 2 * h * t) / 2 ≤ ∫ x in Set.Ioo 0 t, (f_L x - h) := by
          have hg_int_Ioc : IntegrableOn (fun x ↦ f_L x - h) (Set.Ioc (-t) 0) volume :=
            hfL_int.integrableOn.sub (integrableOn_const (hs := measure_Ioc_lt_top.ne))
          have hg_int_Ioo : IntegrableOn (fun x ↦ f_L x - h) (Set.Ioo 0 t) volume :=
            hfL_int.integrableOn.sub (integrableOn_const (hs := measure_Ioo_lt_top.ne))
          have h_g_split : ∫ x in Set.Ioo (-t) t, (f_L x - h) =
              (∫ x in Set.Ioc (-t) 0, (f_L x - h)) + ∫ x in Set.Ioo 0 t, (f_L x - h) := by
            rw [hpart]
            exact setIntegral_union hdisj measurableSet_Ioo hg_int_Ioc hg_int_Ioo
          linarith [h_g_mass, h_g_split, h_g_1_le_2]
        have hpos_m2_g : 1 / 3 * t ^ 2 * ∫ x in Set.Ioo 0 t, (f_L x - h) ≤
            ∫ x in Set.Ioo 0 t, x ^ 2 * (f_L x - h) := by
          rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc,
            ← intervalIntegral.integral_of_le ht_pos.le,
            ← intervalIntegral.integral_of_le ht_pos.le]
          set m := f_L (t / Real.sqrt 3) - h
          have h1_lt_sqrt3 : (1 : ℝ) < Real.sqrt 3 := by
            rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
          have hrt_lt : t / Real.sqrt 3 < t := div_lt_self ht_pos h1_lt_sqrt3
          have hpt : ∀ x ∈ Set.Ioo (0 : ℝ) t,
              0 ≤ (x ^ 2 - t ^ 2 / 3) * ((f_L x - h) - m) := by
            intro x hx
            rcases le_or_gt x (t / Real.sqrt 3) with hle | hgt
            · have hsq_le : x ^ 2 ≤ (t / Real.sqrt 3) ^ 2 := pow_le_pow_left₀ hx.1.le hle 2
              rw [div_pow, Real.sq_sqrt (by norm_num)] at hsq_le
              exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (sub_nonpos.mpr
                (sub_le_sub_right (hfL_le_of_lt hle (hrt_lt.trans_le htc)) h))
            · have hsq_lt : (t / Real.sqrt 3) ^ 2 < x ^ 2 :=
                pow_lt_pow_left₀ hgt (by positivity) two_ne_zero
              rw [div_pow, Real.sq_sqrt (by norm_num)] at hsq_lt
              exact mul_nonneg (by linarith) (sub_nonneg.mpr
                (sub_le_sub_right (hfL_le_of_lt hgt.le (hx.2.trans_le htc)) h))
          have hx2h_ii : IntervalIntegrable (fun x ↦ x ^ 2 * h) volume 0 t :=
            ((continuous_pow 2).mul
              (continuous_const : Continuous fun _ : ℝ ↦ h)).intervalIntegrable
              0 t
          have hint1' : IntervalIntegrable (fun x ↦ x ^ 2 * (f_L x - h)) volume 0 t :=
            (hx2fL_int.intervalIntegrable.sub hx2h_ii).congr fun x _ ↦ by ring
          have hint2' : IntervalIntegrable (fun x ↦ t ^ 2 / 3 * (f_L x - h)) volume 0 t :=
            (hfL_int.intervalIntegrable.sub intervalIntegrable_const).const_mul _
          have hint3' : IntervalIntegrable (fun x ↦ m * (x ^ 2 - t ^ 2 / 3)) volume 0 t :=
            ((continuous_pow 2).sub continuous_const |>.const_mul m).intervalIntegrable 0 t
          have hcongr : ∫ x in (0 : ℝ)..t, (x ^ 2 - t ^ 2 / 3) * ((f_L x - h) - m) =
              (∫ x in (0 : ℝ)..t, x ^ 2 * (f_L x - h)) -
                t ^ 2 / 3 * (∫ x in (0 : ℝ)..t, (f_L x - h)) -
                m * (∫ x in (0 : ℝ)..t, (x ^ 2 - t ^ 2 / 3)) := by
            have heq : (fun x ↦ (x ^ 2 - t ^ 2 / 3) * ((f_L x - h) - m)) =
                fun x ↦ x ^ 2 * (f_L x - h) - t ^ 2 / 3 * (f_L x - h) -
                  m * (x ^ 2 - t ^ 2 / 3) := by ext x; ring
            rw [heq, intervalIntegral.integral_sub (hint1'.sub hint2') hint3',
              intervalIntegral.integral_sub hint1' hint2',
              intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
          have hftc : ∫ x in (0 : ℝ)..t, x ^ 2 = (t ^ 3 - 0 ^ 3) / 3 := by
            have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt
              (f := fun y : ℝ ↦ y ^ 3 / 3) (f' := fun y : ℝ ↦ y ^ 2)
              (fun y _ ↦ by convert (hasDerivAt_pow 3 y).div_const (3 : ℝ) using 1; ring)
              ((continuous_pow 2).intervalIntegrable 0 t)
            rw [h1]; ring
          have hzero_int : ∫ x in (0 : ℝ)..t, (x ^ 2 - t ^ 2 / 3) = 0 := by
            rw [intervalIntegral.integral_sub ((continuous_pow 2).intervalIntegrable 0 t)
              intervalIntegrable_const, hftc, intervalIntegral.integral_const]
            simp only [smul_eq_mul, sub_zero]; ring
          have hnonneg_int : 0 ≤ ∫ x in (0 : ℝ)..t, (x ^ 2 - t ^ 2 / 3) * ((f_L x - h) - m) := by
            rw [intervalIntegral.integral_of_le ht_pos.le,
              ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
            exact setIntegral_nonneg measurableSet_Ioo hpt
          rw [hcongr, hzero_int, mul_zero, sub_zero] at hnonneg_int
          linarith
        have hnonneg_neg_g : 0 ≤ ∫ x in Set.Ioc (-t) 0, x ^ 2 * (f_L x - h) :=
          setIntegral_nonneg measurableSet_Ioc fun x hx ↦
            mul_nonneg (sq_nonneg x) (sub_nonneg.mpr
              (hfL_le_of_lt hx.1.le (hx.2.trans_lt (ht_pos.trans_le htc))))
        have hx2h_cont : Continuous fun x : ℝ ↦ x ^ 2 * h :=
          (continuous_pow 2).mul (continuous_const : Continuous fun _ : ℝ ↦ h)
        have hsplit_g : 1 / 6 * t ^ 2 * (1 - p1 - p_plus - 2 * h * t) ≤
            ∫ x in Set.Ioo (-t) t, x ^ 2 * (f_L x - h) := by
          have hg_sq_int1 : IntegrableOn (fun x ↦ x ^ 2 * (f_L x - h)) (Set.Ioc (-t) 0) volume :=
            (hx2fL_int.integrableOn.sub (hx2h_cont.integrableOn_Icc.mono_set
              Ioc_subset_Icc_self)).congr_fun
              (fun x _ ↦ by dsimp only [Pi.sub_apply]; ring) measurableSet_Ioc
          have hg_sq_int2 : IntegrableOn (fun x ↦ x ^ 2 * (f_L x - h)) (Set.Ioo 0 t) volume :=
            (hx2fL_int.integrableOn.sub (hx2h_cont.integrableOn_Icc.mono_set
              Ioo_subset_Icc_self)).congr_fun
              (fun x _ ↦ by dsimp only [Pi.sub_apply]; ring) measurableSet_Ioo
          rw [hpart, setIntegral_union hdisj measurableSet_Ioo hg_sq_int1 hg_sq_int2]
          have hstep2 : 1 / 3 * t ^ 2 * ((1 - p1 - p_plus - 2 * h * t) / 2) ≤
              1 / 3 * t ^ 2 * ∫ x in Set.Ioo 0 t, (f_L x - h) :=
            mul_le_mul_of_nonneg_left h_g_half (by positivity)
          linarith
        have hx2h_val : ∫ x in Set.Ioo (-t) t, x ^ 2 * h = 2 / 3 * h * t ^ 3 := by
          have hftc : ∫ x in (-t)..t, x ^ 2 = (t ^ 3 - (-t) ^ 3) / 3 := by
            have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt
              (f := fun y : ℝ ↦ y ^ 3 / 3) (f' := fun y : ℝ ↦ y ^ 2)
              (fun y _ ↦ by convert (hasDerivAt_pow 3 y).div_const (3 : ℝ) using 1; ring)
              ((continuous_pow 2).intervalIntegrable (-t) t)
            rw [h1]; ring
          rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc,
            ← intervalIntegral.integral_of_le (by linarith),
            intervalIntegral.integral_mul_const, hftc]
          ring
        have hx2_split : ∫ x in Set.Ioo (-t) t, x ^ 2 * f_L x =
            (∫ x in Set.Ioo (-t) t, x ^ 2 * (f_L x - h)) + ∫ x in Set.Ioo (-t) t, x ^ 2 * h := by
          have h1 : IntegrableOn (fun x ↦ x ^ 2 * (f_L x - h)) (Set.Ioo (-t) t) volume :=
            (hx2fL_int.integrableOn.sub (hx2h_cont.integrableOn_Icc.mono_set
              Ioo_subset_Icc_self)).congr_fun
              (fun x _ ↦ by dsimp only [Pi.sub_apply]; ring) measurableSet_Ioo
          have h2 : IntegrableOn (fun x ↦ x ^ 2 * h) (Set.Ioo (-t) t) volume :=
            hx2h_cont.integrableOn_Icc.mono_set Ioo_subset_Icc_self
          calc ∫ x in Set.Ioo (-t) t, x ^ 2 * f_L x
              = ∫ x in Set.Ioo (-t) t, (x ^ 2 * (f_L x - h) + x ^ 2 * h) :=
                setIntegral_congr_fun measurableSet_Ioo fun x _ ↦ by ring
            _ = (∫ x in Set.Ioo (-t) t, x ^ 2 * (f_L x - h)) + ∫ x in Set.Ioo (-t) t, x ^ 2 * h :=
                integral_add h1 h2
        linarith [hpos_m2_g, hnonneg_neg_g, hsplit_g, hx2h_val, hx2_split]
      have hm2_pos : t ^ 2 * p_plus ≤
          Q.real {c} * c ^ 2 + (∫ x in Set.Ico t c, x ^ 2 * f_L x) + ∫ x, x ^ 2 * f_R x := by
        have h1 : t ^ 2 * Q.real {c} ≤ Q.real {c} * c ^ 2 :=
          (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht_pos.le htc 2)
            measureReal_nonneg).trans_eq
            (mul_comm _ _)
        have h2 : t ^ 2 * ∫ x in Set.Ico t c, f_L x ≤
            ∫ x in Set.Ico t c, x ^ 2 * f_L x := by
          rw [← integral_const_mul]
          exact setIntegral_mono_on (hfL_int.const_mul (t ^ 2)).integrableOn
            hx2fL_int.integrableOn measurableSet_Ico fun x hx ↦
              mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht_pos.le (Set.mem_Ico.mp hx).1 2)
                (hfL_nn x)
        have h3 : t ^ 2 * ∫ x, f_R x ≤ ∫ x, x ^ 2 * f_R x := by
          rw [← integral_const_mul]
          refine integral_mono (hfR_int.const_mul (t ^ 2)) hx2fR_int fun x ↦ ?_
          by_cases hcx : c < x
          · exact mul_le_mul_of_nonneg_right
              (pow_le_pow_left₀ ht_pos.le (htc.trans hcx.le) 2) (hfR_nn x)
          · simp [hfR_supp x (not_lt.mp hcx)]
        dsimp only [p_plus]; linarith
      let M1 : ℝ := ∫ x in Set.Iic (-t), (-x) * f_L x
      let M2 : ℝ := ∫ x in Set.Iic (-t), x ^ 2 * f_L x
      have hσ2_rest : 1 / 3 * h * t ^ 3 +
          (1 / 6 * t ^ 2 * (1 - p1 - p_plus) + t ^ 2 * p_plus) ≤ σ2 - M2 := by
        have hL_sq_split : ∫ x, x ^ 2 * f_L x = M2 +
            ((∫ x in Set.Ioo (-t) t, x ^ 2 * f_L x) + ∫ x in Set.Ico t c, x ^ 2 * f_L x) :=
          integral_Iio_split hc ht_pos htc (fun x hx ↦ by simp [hfL_supp x hx]) hx2fL_int
        have h1 := add_le_add hm2_mid hm2_pos
        have h2 : (∫ x in Set.Ioo (-t) t, x ^ 2 * f_L x) +
            (Q.real {c} * c ^ 2 + (∫ x in Set.Ico t c, x ^ 2 * f_L x) + ∫ x, x ^ 2 * f_R x) =
            σ2 - M2 := by
          rw [hvar_eq, hL_sq_split]; ring
        calc 1 / 3 * h * t ^ 3 + (1 / 6 * t ^ 2 * (1 - p1 - p_plus) + t ^ 2 * p_plus)
            = 1 / 3 * h * t ^ 3 + 1 / 6 * t ^ 2 * (1 - p1 - p_plus) + t ^ 2 * p_plus := by ring
          _ ≤ (∫ x in Set.Ioo (-t) t, x ^ 2 * f_L x) +
              (Q.real {c} * c ^ 2 + (∫ x in Set.Ico t c, x ^ 2 * f_L x) + ∫ x, x ^ 2 * f_R x) := h1
          _ = σ2 - M2 := h2
      rw [htail_sum]
      exact vysochanskij_petunin_case2_alg ht_pos hh_pos hu_pos
        ((mul_div_cancel₀ p1 hh_pos.ne').symm) hsq hneg_mean_lb hneg_m2_m1 hm2_neg hσ2_rest

/-- **Vysochanskij–Petunin inequality**: if `X` is a real `L²` random variable on a probability
space `(Ω, μ)` whose law `μ.map X` is Khintchine unimodal, then for every
`t > Real.sqrt (8 / 3 * variance X μ)`,
`μ.real {ω | t ≤ |X ω - μ[X]|} ≤ 4 * variance X μ / (9 * t ^ 2)`. -/
theorem vysochanskij_petunin {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : MemLp X 2 μ)
    (hX_uni : IsKhintchineUnimodal (μ.map X)) {t : ℝ}
    (ht : Real.sqrt (8 / 3 * variance X μ) < t) :
    μ.real {ω | t ≤ |X ω - μ[X]|} ≤ 4 * variance X μ / (9 * t ^ 2) := by
  have ht_pos : 0 < t := (Real.sqrt_nonneg _).trans_lt ht
  have hsq_lt : 8 / 3 * variance X μ < t ^ 2 := by
    have h1 := Real.sq_sqrt (mul_nonneg (by norm_num : (0 : ℝ) ≤ 8 / 3) (variance_nonneg X μ))
    have h2 : (Real.sqrt (8 / 3 * variance X μ)) ^ 2 < t ^ 2 :=
      pow_lt_pow_left₀ ht (Real.sqrt_nonneg _) two_ne_zero
    linarith
  let X0 : Ω → ℝ := hX.aestronglyMeasurable.mk X
  have hX0_meas : Measurable X0 := hX.aestronglyMeasurable.measurable_mk
  have hX0_ae : X =ᵐ[μ] X0 := hX.aestronglyMeasurable.ae_eq_mk
  let Y : Ω → ℝ := fun ω ↦ X0 ω - μ[X]
  have hY_meas : Measurable Y := hX0_meas.sub measurable_const
  have hY_ae : (fun ω ↦ X ω - μ[X]) =ᵐ[μ] Y := hX0_ae.mono fun ω hω ↦ by dsimp only [Y]; rw [hω]
  have hY_memLp : MemLp Y 2 μ := (hX.ae_eq hX0_ae).sub (memLp_const _)
  have hP0_eq : μ.map Y = (μ.map X).map (fun x : ℝ ↦ x - μ[X]) := by
    rw [← Measure.map_congr hX0_ae.symm, Measure.map_map (by fun_prop) hX0_meas]; rfl
  let P0 : Measure ℝ := μ.map Y
  have : IsProbabilityMeasure P0 :=
    ⟨by rw [Measure.map_apply hY_meas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  obtain ⟨c0, hc0⟩ := hX_uni
  have hP0_uni : MeasureTheory.IsUnimodalAbout P0 (c0 - μ[X]) := by
    dsimp only [P0]; rw [hP0_eq]
    simpa [sub_eq_add_neg] using
      IsUnimodalAbout.map_affine_pos hc0 (a := 1) (b := -μ[X]) zero_lt_one
  have htail_P0 : μ.real {ω | t ≤ |X ω - μ[X]|} = P0.real {x | t ≤ |x|} := by
    have hae_set : {ω | t ≤ |X ω - μ[X]|} =ᵐ[μ] {ω | t ≤ |Y ω|} :=
      hY_ae.mono fun ω hω ↦ by simp [hω]
    have hset : MeasurableSet {x : ℝ | t ≤ |x|} :=
      (isClosed_le continuous_const continuous_abs).measurableSet
    dsimp only [P0]; rw [measureReal_congr hae_set, map_measureReal_apply hY_meas hset]; rfl
  have hP0_memLp : MemLp id 2 P0 :=
    (memLp_map_measure_iff aestronglyMeasurable_id hY_meas.aemeasurable).2 hY_memLp
  have hP0_int1 : Integrable id P0 := hP0_memLp.integrable one_le_two
  have hP0_mean : ∫ x, x ∂P0 = 0 := by
    change ∫ x, id x ∂(μ.map Y) = 0
    rw [integral_map hY_meas.aemeasurable aestronglyMeasurable_id]; simp only [id_eq]
    rw [integral_congr_ae hY_ae.symm, integral_sub (hX.integrable one_le_two) (integrable_const _)]
    simp [integral_const, probReal_univ]
  have hP0_int2 : Integrable (fun x : ℝ ↦ x ^ 2) P0 := by
    simpa [Real.norm_eq_abs] using hP0_memLp.integrable_norm_rpow (by norm_num) (by norm_num)
  have hP0_var : ∫ x, x ^ 2 ∂P0 = variance X μ := by
    have hcongr2 : ∫ ω, (Y ω) ^ 2 ∂μ = ∫ ω, (X ω - μ[X]) ^ 2 ∂μ :=
      integral_congr_ae (hY_ae.symm.mono fun ω hω ↦ by dsimp only; rw [hω])
    dsimp only [P0]
    rw [integral_map hY_meas.aemeasurable
      (by fun_prop : AEStronglyMeasurable (fun x : ℝ ↦ x ^ 2) _),
      hcongr2, ← variance_eq_integral hX.aemeasurable]
  set c0' := c0 - μ[X]
  rcases le_or_gt 0 c0' with hc0_nn | hc0_neg
  · rw [htail_P0, ← hP0_var]
    exact vysochanskij_petunin_nonneg_mode hc0_nn ht_pos hP0_uni hP0_int1 hP0_mean
      hP0_int2 (hP0_var ▸ hsq_lt)
  · let Q_ref : Measure ℝ := P0.map Neg.neg
    have : IsProbabilityMeasure Q_ref :=
      ⟨by rw [Measure.map_apply measurable_neg MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
    have hQ_ref_uni : MeasureTheory.IsUnimodalAbout Q_ref (-c0') := IsUnimodalAbout.map_neg hP0_uni
    have hQ_ref_int1 : Integrable id Q_ref :=
      (integrable_map_measure aestronglyMeasurable_id measurable_neg.aemeasurable).2 hP0_int1.neg
    have hQ_ref_mean : ∫ x, x ∂Q_ref = 0 := by
      change ∫ x, id x ∂(P0.map (fun x : ℝ ↦ -x)) = 0
      rw [integral_map measurable_neg.aemeasurable aestronglyMeasurable_id]; simp only [id_eq]
      rw [integral_neg, hP0_mean, neg_zero]
    have hQ_ref_int2 : Integrable (fun x : ℝ ↦ x ^ 2) Q_ref := by
      have hcomp : Integrable ((fun x : ℝ ↦ x ^ 2) ∘ Neg.neg) P0 := by
        simpa [Function.comp_def] using hP0_int2
      exact (integrable_map_measure (by fun_prop : AEStronglyMeasurable (fun x : ℝ ↦ x ^ 2) _)
        measurable_neg.aemeasurable).2 hcomp
    have hQ_ref_var : ∫ x, x ^ 2 ∂Q_ref = variance X μ := by
      dsimp only [Q_ref]
      rw [integral_map measurable_neg.aemeasurable
        (by fun_prop : AEStronglyMeasurable (fun x : ℝ ↦ x ^ 2) _)]
      simpa using hP0_var
    have hQ_ref_tail : Q_ref.real {x | t ≤ |x|} = P0.real {x | t ≤ |x|} := by
      have hset : MeasurableSet {x : ℝ | t ≤ |x|} :=
        (isClosed_le continuous_const continuous_abs).measurableSet
      dsimp only [Q_ref]
      rw [measureReal_def, Measure.map_apply measurable_neg hset, ← measureReal_def]
      congr 1; ext x; simp
    rw [htail_P0, ← hQ_ref_tail, ← hQ_ref_var]
    exact vysochanskij_petunin_nonneg_mode (by linarith) ht_pos hQ_ref_uni hQ_ref_int1
      hQ_ref_mean hQ_ref_int2 (hQ_ref_var ▸ hsq_lt)

/-- Alias for `ProbabilityTheory.vysochanskij_petunin` matching `measureReal_abs_sub_integral`
naming. -/
theorem measureReal_abs_sub_integral_ge_le_vysochanskij_petunin {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : MemLp X 2 μ)
    (hX_uni : IsKhintchineUnimodal (μ.map X)) {t : ℝ}
    (ht : Real.sqrt (8 / 3 * variance X μ) < t) :
    μ.real {ω | t ≤ |X ω - μ[X]|} ≤ 4 * variance X μ / (9 * t ^ 2) :=
  vysochanskij_petunin hX hX_uni ht

/-- Open-interval concentration form of the Vysochanskij–Petunin inequality:
`1 - 4 * Var[X] / (9 * t ^ 2) ≤ μ.real {ω | X ω ∈ Set.Ioo (μ[X] - t) (μ[X] + t)}`. -/
theorem measureReal_sub_integral_lt_ge_vysochanskij_petunin {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : MemLp X 2 μ)
    (hX_uni : IsKhintchineUnimodal (μ.map X)) {t : ℝ}
    (ht : Real.sqrt (8 / 3 * variance X μ) < t) :
    1 - 4 * variance X μ / (9 * t ^ 2) ≤ μ.real {ω | X ω ∈ Set.Ioo (μ[X] - t) (μ[X] + t)} := by
  have htail := vysochanskij_petunin hX hX_uni ht
  have hcompl : {ω : Ω | X ω ∈ Set.Ioo (μ[X] - t) (μ[X] + t)} = {ω : Ω | t ≤ |X ω - μ[X]|}ᶜ := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_Ioo, Set.mem_compl_iff, not_le, abs_lt]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
  have hnull : NullMeasurableSet {ω : Ω | t ≤ |X ω - μ[X]|} μ :=
    nullMeasurableSet_le aemeasurable_const (hX.aemeasurable.sub_const _).norm
  have hprob : μ.real {ω | t ≤ |X ω - μ[X]|} + μ.real {ω | t ≤ |X ω - μ[X]|}ᶜ = 1 := by
    simp only [measureReal_def]
    have hsum := congrArg ENNReal.toReal (measure_add_measure_compl₀ hnull)
    rw [measure_univ, ENNReal.toReal_add (measure_ne_top μ _) (measure_ne_top μ _),
      ENNReal.toReal_one] at hsum
    exact hsum
  rw [hcompl]; linarith

/-- Variance-upper-bound form of `ProbabilityTheory.vysochanskij_petunin`: if
`variance X μ ≤ v` and `Real.sqrt (8 / 3 * v) < t`, then
`μ.real {ω | t ≤ |X ω - μ[X]|} ≤ 4 * v / (9 * t ^ 2)`. -/
theorem measureReal_abs_sub_integral_ge_le_vysochanskij_petunin_of_le {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : MemLp X 2 μ)
    (hX_uni : IsKhintchineUnimodal (μ.map X)) {v t : ℝ} (hv : variance X μ ≤ v)
    (ht : Real.sqrt (8 / 3 * v) < t) :
    μ.real {ω | t ≤ |X ω - μ[X]|} ≤ 4 * v / (9 * t ^ 2) :=
  (vysochanskij_petunin hX hX_uni ((Real.sqrt_le_sqrt (by linarith)).trans_lt ht)).trans
    (div_le_div_of_nonneg_right (by linarith) (by positivity))

/-- Variance-upper-bound open-interval form of `ProbabilityTheory.vysochanskij_petunin`: if
`variance X μ ≤ v` and `Real.sqrt (8 / 3 * v) < t`, then
`1 - 4 * v / (9 * t ^ 2) ≤ μ.real {ω | X ω ∈ Set.Ioo (μ[X] - t) (μ[X] + t)}`. -/
theorem measureReal_sub_integral_lt_ge_vysochanskij_petunin_of_le {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : MemLp X 2 μ)
    (hX_uni : IsKhintchineUnimodal (μ.map X)) {v t : ℝ} (hv : variance X μ ≤ v)
    (ht : Real.sqrt (8 / 3 * v) < t) :
    1 - 4 * v / (9 * t ^ 2) ≤ μ.real {ω | X ω ∈ Set.Ioo (μ[X] - t) (μ[X] + t)} := by
  have h1 := measureReal_sub_integral_lt_ge_vysochanskij_petunin hX hX_uni
    ((Real.sqrt_le_sqrt (by linarith)).trans_lt ht)
  have h2 := div_le_div_of_nonneg_right (by linarith : 4 * variance X μ ≤ 4 * v)
    (by positivity : (0 : ℝ) ≤ 9 * t ^ 2)
  linarith

end VysochanskijPetuninInequality

/-! ### Part 2: Strict Chebyshev Domination and Threshold Sharpness Witnesses -/

section Witnesses

/-- **Strict Chebyshev domination**: whenever `0 < variance X μ` and `0 < t`, the
Vysochanskij–Petunin bound `4 * variance X μ / (9 * t ^ 2)` is strictly smaller than Chebyshev's
bound `variance X μ / t ^ 2`. -/
theorem vysochanskij_petunin_lt_chebyshev {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (X : Ω → ℝ) (hvar : 0 < variance X μ) {t : ℝ} (ht : 0 < t) :
    4 * variance X μ / (9 * t ^ 2) < variance X μ / t ^ 2 := by
  have hpos : 0 < variance X μ / t ^ 2 := div_pos hvar (sq_pos_of_pos ht)
  linarith [show 4 * variance X μ / (9 * t ^ 2) = 4 / 9 * (variance X μ / t ^ 2) by ring]

/-- **Threshold sharpness witness**: the `√(8 / 3)` threshold in
`ProbabilityTheory.vysochanskij_petunin` cannot be lowered. For the unimodal mixture
`P = (1 / 2) δ_0 + (1 / 2) Unif[0, 1]` (`Var(P) = 5 / 48`) and `t = 1 / 4`, we have
`t < Real.sqrt (8 / 3 * variance id P)`, while `P.real {x | t ≤ |x - P[id]|} = 3 / 4 > 20 / 27 =
4 * variance id P / (9 * t ^ 2)`. -/
theorem exists_vysochanskij_petunin_threshold_counterexample :
    ∃ (P : Measure ℝ) (_ : IsProbabilityMeasure P) (t : ℝ), IsKhintchineUnimodal P ∧ 0 < t ∧
      t < Real.sqrt (8 / 3 * variance id P) ∧
      4 * variance id P / (9 * t ^ 2) < P.real {x | t ≤ |x - P[id]|} := by
  let U : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  have : IsProbabilityMeasure U := ⟨by simp [U, Real.volume_Icc]⟩
  let P : Measure ℝ := (1 / 2 : ℝ≥0∞) • Measure.dirac 0 + (1 / 2 : ℝ≥0∞) • U
  have : IsProbabilityMeasure P := ⟨by
    simp only [P, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one, one_div]
    exact ENNReal.inv_two_add_inv_two⟩
  have hU_Iic : ∀ x : ℝ, U.real (Set.Iic x) = max 0 (min x 1) := by
    intro x
    simp only [U, measureReal_def, Measure.restrict_apply measurableSet_Iic]
    rcases le_or_gt x 0 with hx0 | hx0
    · have hzero : volume (Set.Iic x ∩ Set.Icc (0 : ℝ) 1) = 0 :=
        measure_mono_null (fun z hz ↦ le_antisymm (hz.1.trans hx0) hz.2.1) (measure_singleton 0)
      rw [hzero, ENNReal.toReal_zero, max_eq_left ((min_le_left x 1).trans hx0)]
    · rcases le_or_gt x 1 with hx1 | hx1
      · have hinter : Set.Iic x ∩ Set.Icc (0 : ℝ) 1 = Set.Icc 0 x := by
          ext z; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc]
          exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1, h2.trans hx1⟩⟩
        rw [hinter, Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr hx0.le), sub_zero,
          min_eq_left hx1, max_eq_right hx0.le]
      · have hinter : Set.Iic x ∩ Set.Icc (0 : ℝ) 1 = Set.Icc 0 1 := by
          ext z; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc]
          exact ⟨fun ⟨_, h2⟩ ↦ h2, fun ⟨h1, h2⟩ ↦ ⟨h2.trans hx1.le, h1, h2⟩⟩
        rw [hinter, Real.volume_Icc, ENNReal.toReal_ofReal (by norm_num),
          min_eq_right hx1.le, max_eq_right zero_le_one]; norm_num
  have hP_Iic : ∀ x : ℝ, P.real (Set.Iic x) =
      (if 0 ≤ x then 1 / 2 else 0) + 1 / 2 * max 0 (min x 1) := by
    intro x
    simp only [P, measureReal_def, add_apply, smul_apply, smul_eq_mul]
    rw [ENNReal.toReal_add (ENNReal.mul_ne_top (by norm_num) (measure_ne_top (Measure.dirac 0) _))
        (ENNReal.mul_ne_top (by norm_num) (measure_ne_top U _)),
      ENNReal.toReal_mul, ENNReal.toReal_mul]
    have hhalf : (1 / 2 : ℝ≥0∞).toReal = 1 / 2 := by norm_num
    rw [hhalf, ← measureReal_def (μ := U), hU_Iic x, Measure.dirac_apply' 0 measurableSet_Iic]
    by_cases hx : 0 ≤ x
    · rw [Set.indicator_of_mem (Set.mem_Iic.mpr hx)]; simp [hx]
    · rw [Set.indicator_of_notMem (Set.mem_Iic.not.mpr hx)]; simp [hx]
  have hP_uni0 : MeasureTheory.IsUnimodalAbout P 0 := by
    refine ⟨⟨convex_Iio 0, ?_⟩, ⟨convex_Ioi 0, ?_⟩⟩
    · intro x hx y hy a b ha hb hab
      have hx' : ¬ 0 ≤ a * x + b * y := by
        simpa [smul_eq_mul] using not_le.mpr ((convex_Iio 0) hx hy ha hb hab).out
      have hmz : max 0 (min (a * x + b * y) 1) = 0 := max_eq_left
        ((min_le_left _ 1).trans
          (by simpa [smul_eq_mul] using ((convex_Iio 0) hx hy ha hb hab).out.le))
      dsimp only; rw [hP_Iic x, hP_Iic y, hP_Iic (a • x + b • y)]
      simp only [smul_eq_mul, not_le.mpr hx.out, not_le.mpr hy.out, hx', ↓reduceIte,
        max_eq_left ((min_le_left x 1).trans hx.out.le),
        max_eq_left ((min_le_left y 1).trans hy.out.le), hmz]
      norm_num
    · intro x hx y hy a b ha hb hab
      have hz' : 0 ≤ a * x + b * y := by
        simpa [smul_eq_mul] using ((convex_Ioi 0) hx hy ha hb hab).out.le
      dsimp only; rw [hP_Iic x, hP_Iic y, hP_Iic (a • x + b • y)]
      simp only [smul_eq_mul, hx.out.le, hy.out.le, hz', ↓reduceIte,
        max_eq_right (le_min hx.out.le zero_le_one),
        max_eq_right (le_min hy.out.le zero_le_one),
        max_eq_right (le_min hz' zero_le_one)]
      have hmin : a * min x 1 + b * min y 1 ≤ min (a * x + b * y) 1 := by
        refine le_min (add_le_add (mul_le_mul_of_nonneg_left (min_le_left x 1) ha)
            (mul_le_mul_of_nonneg_left (min_le_left y 1) hb)) ?_
        calc a * min x 1 + b * min y 1
              ≤ a * 1 + b * 1 := add_le_add (mul_le_mul_of_nonneg_left (min_le_right x 1) ha)
                (mul_le_mul_of_nonneg_left (min_le_right y 1) hb)
            _ = 1 := by linarith
      linarith
  have hP_eval : ∀ g : ℝ → ℝ, Continuous g →
      ∫ x, g x ∂P = 1 / 2 * g 0 + 1 / 2 * ∫ x in (0 : ℝ)..1, g x := by
    intro g hg
    have hg1 : Integrable g ((1 / 2 : ℝ≥0∞) • Measure.dirac 0) :=
      (integrable_dirac (by simp)).smul_measure (by norm_num)
    have hg2 : Integrable g ((1 / 2 : ℝ≥0∞) • U) := (hg.integrableOn_Icc).smul_measure (by norm_num)
    rw [integral_add_measure hg1 hg2, integral_smul_measure, integral_smul_measure,
      integral_dirac, smul_eq_mul, smul_eq_mul]
    have hhalf : (1 / 2 : ℝ≥0∞).toReal = 1 / 2 := by norm_num
    rw [hhalf]; congr 2; dsimp only [U]
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  have hid_int : ∫ x in (0 : ℝ)..1, x = 1 / 2 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x : ℝ ↦ 1 / 2 * x ^ 2) (f' := fun x : ℝ ↦ x)
      (fun x _ ↦ by convert (hasDerivAt_pow 2 x).const_mul (1 / 2 : ℝ) using 1; ring)
      (continuous_id.intervalIntegrable 0 1)]; norm_num
  have hP_mean : P[id] = 1 / 4 := by
    change ∫ x, x ∂P = 1 / 4
    have h1 := hP_eval id continuous_id; simp only [id_eq] at h1; linarith
  have hP_var : variance id P = 5 / 48 := by
    rw [variance_eq_integral aemeasurable_id, hP_mean]
    change ∫ x, (x - 1 / 4) ^ 2 ∂P = 5 / 48
    rw [hP_eval (fun x ↦ (x - 1 / 4) ^ 2) (by fun_prop)]
    have hint : ∫ x in (0 : ℝ)..1, (x - 1 / 4) ^ 2 = 7 / 48 := by
      have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
          HasDerivAt (fun y : ℝ ↦ 1 / 3 * (y - 1 / 4) ^ 3) ((x - 1 / 4) ^ 2) x := fun x _ ↦ by
        have h1 : HasDerivAt (fun y : ℝ ↦ y - 1 / 4) 1 x := (hasDerivAt_id x).sub_const (1 / 4 : ℝ)
        convert ((by simpa using h1.fun_pow 3 :
          HasDerivAt (fun y : ℝ ↦ (y - 1 / 4) ^ 3) (3 * (x - 1 / 4) ^ 2 * 1) x).const_mul
            (1 / 3 : ℝ)) using 1; ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        ((by fun_prop : Continuous fun x : ℝ ↦ (x - 1 / 4) ^ 2).intervalIntegrable 0 1)]; norm_num
    rw [hint]; norm_num
  refine ⟨P, inferInstance, 1 / 4, ⟨0, hP_uni0⟩, by norm_num, ?_, ?_⟩
  · rw [hP_var]
    calc (1 / 4 : ℝ) = Real.sqrt ((1 / 4) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ < Real.sqrt (8 / 3 * (5 / 48)) := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  · rw [hP_mean, hP_var]
    have hset : {x : ℝ | 1 / 4 ≤ |x - 1 / 4|} = Set.Iic 0 ∪ Set.Ici (1 / 2) := by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_Iic, Set.mem_Ici, le_abs]
      exact ⟨fun h ↦ by rcases h with h | h <;> [right; left] <;> linarith,
        fun h ↦ by rcases h with h | h <;> [right; left] <;> linarith⟩
    have hdisj : Disjoint (Set.Iic (0 : ℝ)) (Set.Ici (1 / 2)) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ by
        rw [Set.mem_Iic] at h1; rw [Set.mem_Ici] at h2; linarith
    rw [hset, measureReal_union hdisj measurableSet_Ici, hP_Iic 0]
    have hIci : P.real (Set.Ici (1 / 2)) = 1 / 4 := by
      rw [← Set.compl_Iio, measureReal_compl measurableSet_Iio, probReal_univ]
      have hatom_real : P.real {1 / 2} = 0 := by
        rw [measureReal_def, IsUnimodalAbout.measure_singleton_eq_zero hP_uni0 (by norm_num),
          ENNReal.toReal_zero]
      have hIic_half : P.real (Set.Iic (1 / 2)) = P.real (Set.Iio (1 / 2)) := by
        rw [← Set.Iio_union_right, measureReal_union
          (Set.disjoint_left.mpr fun _ h1 h2 ↦ (ne_of_lt h1) h2) (measurableSet_singleton _),
          hatom_real, add_zero]
      rw [← hIic_half, hP_Iic (1 / 2)]; norm_num
    rw [hIci]; norm_num

end Witnesses

end ProbabilityTheory
