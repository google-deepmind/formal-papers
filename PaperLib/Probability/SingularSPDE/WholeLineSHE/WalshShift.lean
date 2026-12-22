module

public import PaperLib.Probability.SingularSPDE.WholeLineSHE.WalshMartingale

import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic

/-!
# Walsh Stochastic Calculus: Continuous Predictability and Time Shifts

Two foundational tools for whole-line SHE mild solutions and the Markov / semiflow property:

* **Predictability of continuous adapted processes**
  (`isLinePredictableWalshIntegrand_of_continuous_Ioc_adapted`,
  `isLinePredictableWalshIntegrand_of_continuous_Icc_adapted`,
  `isLinePredictableWalshIntegrand_lineSheMildIntegrand`,
  `isLinePredictableWalshIntegrand_lineNarrowWedgeMildIntegrand`):
  any $L^2(\nu \otimes \mu)$ product of a measurable space-time kernel supported in $(0, T]$ with
  a pathwise-continuous, pointwise a.e.-adapted process $Z \in C((0, T], C(\mathbb{R}))$ is
  predictable in `ProbabilityTheory.IsLinePredictableWalshIntegrand`.
* **Time-shift invariance** (`shiftFiltration`, `shiftSpaceTimeFn`, `shiftWalshIntegrand`,
  `shiftWhiteNoise`, `shiftWalshIntegral`, `IsLineSpaceTimeWhiteNoise.shift`,
  `IsLineWalshIntegralFor.shift`, `IsLineWalshIntegralFor.shift_sub`):
  shifting a causal Walsh integral forward by $t_0 \ge 0$ produces a causal Walsh integral for the
  shifted filtration $\mathcal{F}_{t + t_0}$ on $(0, T - t_0]$.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology ENNReal NNReal

namespace ProbabilityTheory

/-! ### 1. Predictability of Continuous Adapted Processes -/

section ContinuousAdaptedPredictability

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} {ℱ : Filtration ℝ mΩ} {T : ℝ}

/-- Clamping a real number to $[-R, R]$ for $R \ge 0$ satisfies $|x|_R \le R$ and
$|x|_R \le |x|$. -/
private lemma abs_clamp_le {R : ℝ} (hR : 0 ≤ R) (x : ℝ) :
    |max (-R) (min R x)| ≤ R ∧ |max (-R) (min R x)| ≤ |x| := by
  refine ⟨abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩, ?_⟩
  by_cases h1 : x ≤ -R
  · have hmin : min R x = x := min_eq_right (by linarith)
    rw [hmin, max_eq_left h1, abs_neg, abs_of_nonneg hR]
    exact le_trans (by linarith) (neg_le_abs x)
  · push Not at h1
    by_cases h2 : R ≤ x
    · have hmin : min R x = R := min_eq_left h2
      rw [hmin, max_eq_right (by linarith), abs_of_nonneg hR]
      exact le_trans h2 (le_abs_self x)
    · push Not at h2
      rw [min_eq_right h2.le, max_eq_right h1.le]

/-- Every point $y \in (u, v]$ lies in a unique uniform-grid subinterval
$(u + i(v-u)/m, u + (i+1)(v-u)/m]$ for $i \in \mathrm{Fin}\, m$. -/
private lemma existsUnique_grid_index {u v : ℝ} (huv : u < v) {m : ℕ} (hm : 0 < m)
    {y : ℝ} (hy : y ∈ Ioc u v) :
    ∃! i : Fin m,
      u + (i.val : ℝ) * (v - u) / m < y ∧ y ≤ u + ((i.val : ℝ) + 1) * (v - u) / m := by
  have hlen : 0 < v - u := sub_pos.mpr huv
  have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hstep : 0 < (v - u) / m := div_pos hlen hmR
  let q : ℝ := (y - u) * m / (v - u)
  have hq_pos : 0 < q := div_pos (mul_pos (sub_pos.mpr hy.1) hmR) hlen
  have hq_le : q ≤ m := by
    rw [div_le_iff₀ hlen]; nlinarith [hy.2, hmR]
  have hceil_pos : 0 < Nat.ceil q := Nat.ceil_pos.mpr hq_pos
  have hceil_le : Nat.ceil q ≤ m := Nat.ceil_le.mpr hq_le
  let k : ℕ := Nat.ceil q - 1
  have hk_lt : k < m := by omega
  have hk1 : k + 1 = Nat.ceil q := by omega
  have hlt_q : (k : ℝ) < q := Nat.lt_ceil.mp (by omega)
  have hq_le_k1 : q ≤ (k : ℝ) + 1 := by
    have hcast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
    rw [← hcast, hk1]; exact Nat.le_ceil q
  refine ⟨⟨k, hk_lt⟩, ⟨?_, ?_⟩, ?_⟩
  · have hmul : (k : ℝ) * ((v - u) / m) < y - u := by
      have h1 := mul_lt_mul_of_pos_right hlt_q hstep
      have hq_eq : q * ((v - u) / m) = y - u := by
        dsimp only [q]; field_simp [hlen.ne', hmR.ne']
      rwa [hq_eq] at h1
    have hring : (k : ℝ) * (v - u) / m = (k : ℝ) * ((v - u) / m) := by ring
    linarith
  · have hmul : y - u ≤ ((k : ℝ) + 1) * ((v - u) / m) := by
      have h1 := mul_le_mul_of_nonneg_right hq_le_k1 hstep.le
      have hq_eq : q * ((v - u) / m) = y - u := by
        dsimp only [q]; field_simp [hlen.ne', hmR.ne']
      rwa [hq_eq] at h1
    have hring : ((k : ℝ) + 1) * (v - u) / m = ((k : ℝ) + 1) * ((v - u) / m) := by ring
    linarith
  · rintro ⟨j, hj⟩ ⟨hj1, hj2⟩
    ext; dsimp only
    have h1 : (j : ℝ) * ((v - u) / m) < ((k : ℝ) + 1) * ((v - u) / m) := by
      have hr1 : (j : ℝ) * (v - u) / m = (j : ℝ) * ((v - u) / m) := by ring
      have hr2 : ((k : ℝ) + 1) * (v - u) / m = ((k : ℝ) + 1) * ((v - u) / m) := by ring
      have hmul : y - u ≤ ((k : ℝ) + 1) * ((v - u) / m) := by
        have := mul_le_mul_of_nonneg_right hq_le_k1 hstep.le
        have hq_eq : q * ((v - u) / m) = y - u := by
          dsimp only [q]; field_simp [hlen.ne', hmR.ne']
        rwa [hq_eq] at this
      linarith
    have h2 : (k : ℝ) * ((v - u) / m) < ((j : ℝ) + 1) * ((v - u) / m) := by
      have hr1 : (k : ℝ) * (v - u) / m = (k : ℝ) * ((v - u) / m) := by ring
      have hr2 : ((j : ℝ) + 1) * (v - u) / m = ((j : ℝ) + 1) * ((v - u) / m) := by ring
      have hmul : (k : ℝ) * ((v - u) / m) < y - u := by
        have := mul_lt_mul_of_pos_right hlt_q hstep
        have hq_eq : q * ((v - u) / m) = y - u := by
          dsimp only [q]; field_simp [hlen.ne', hmR.ne']
        rwa [hq_eq] at this
      linarith
    have hlt1 : (j : ℝ) < (k : ℝ) + 1 := lt_of_mul_lt_mul_right h1 hstep.le
    have hlt2 : (k : ℝ) < (j : ℝ) + 1 := lt_of_mul_lt_mul_right h2 hstep.le
    have hn1 : j < k + 1 := by exact_mod_cast hlt1
    have hn2 : k < j + 1 := by exact_mod_cast hlt2
    omega

/-- Clamped rectangle truncation of a continuous, pointwise a.e.-adapted process on
$(0, T] \times \mathbb{R}$ is a predictable Walsh integrand. -/
private lemma isLinePredictableWalshIntegrand_clamp_Ioc [IsProbabilityMeasure μ]
    {a R : ℝ} (ha : 0 < a) (haT : a < T) (hR : 0 < R)
    (Z : Ω → C(Ioc (0 : ℝ) T, C(ℝ, ℝ)))
    (hZ_ad : ∀ (s : Ioc (0 : ℝ) T) (x : ℝ),
      ∃ Y : Ω → ℝ, Measurable[ℱ s.val] Y ∧ (fun om ↦ Z om s x) =ᵐ[μ] Y) :
    IsLinePredictableWalshIntegrand μ ℱ T
      (fun z om ↦ if hz : z.1 ∈ Ioc a T ∧ z.2 ∈ Ioc (-R) R then
        max (-R) (min R (Z om ⟨z.1, ⟨ha.trans hz.1.1, hz.1.2⟩⟩ z.2)) else 0) := by
  let ν := posHalfLineSpaceTimeMeasure
  let clamp : ℝ → ℝ := fun y ↦ max (-R) (min R y)
  let Zc : ℝ × ℝ → Ω → ℝ := fun z om ↦
    if hz : z.1 ∈ Ioc a T ∧ z.2 ∈ Ioc (-R) R then
      clamp (Z om ⟨z.1, ⟨ha.trans hz.1.1, hz.1.2⟩⟩ z.2)
    else 0
  have hT_len : 0 < T - a := sub_pos.mpr haT
  have hR_len : -R < R := by linarith
  -- Uniform m × m grid points on (a, T] × (-R, R]
  let tPt : (M : ℕ) → ℕ → ℝ := fun M k ↦ a + (k : ℝ) * (T - a) / ((M + 1 : ℕ) : ℝ)
  let xPt : (M : ℕ) → ℕ → ℝ := fun M k ↦ -R + (k : ℝ) * (R - (-R)) / ((M + 1 : ℕ) : ℝ)
  have htPt_mem : ∀ (M : ℕ) (i : Fin (M + 1)), tPt M i.val ∈ Ioc (0 : ℝ) T := fun M i ↦ by
    have hm : (0 : ℝ) < ((M + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos M)
    have hi_le : (i.val : ℝ) ≤ ((M + 1 : ℕ) : ℝ) := Nat.cast_le.mpr i.isLt.le
    refine ⟨?_, ?_⟩
    · dsimp only [tPt]
      have : 0 ≤ (i.val : ℝ) * (T - a) / ((M + 1 : ℕ) : ℝ) := by positivity
      linarith
    · dsimp only [tPt]
      have : (i.val : ℝ) * (T - a) / ((M + 1 : ℕ) : ℝ) ≤ T - a := by
        rw [div_le_iff₀ hm]; nlinarith
      linarith
  have htPt_le : ∀ (M : ℕ) (i : Fin (M + 1)),
      0 ≤ tPt M i.val ∧ tPt M i.val ≤ tPt M (i.val + 1) ∧ tPt M (i.val + 1) ≤ T := fun M i ↦ by
    have hm : (0 : ℝ) < ((M + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos M)
    have hi1 : ((i.val + 1 : ℕ) : ℝ) ≤ ((M + 1 : ℕ) : ℝ) := Nat.cast_le.mpr i.isLt
    refine ⟨(htPt_mem M i).1.le, ?_, ?_⟩
    · dsimp only [tPt]
      have h1 : (i.val : ℝ) ≤ ((i.val + 1 : ℕ) : ℝ) := by push_cast; linarith
      have h2 := mul_le_mul_of_nonneg_right h1 hT_len.le
      linarith [div_le_div_of_nonneg_right h2 hm.le]
    · dsimp only [tPt]
      have : ((i.val + 1 : ℕ) : ℝ) * (T - a) / ((M + 1 : ℕ) : ℝ) ≤ T - a := by
        rw [div_le_iff₀ hm]; nlinarith
      linarith
  -- Choose F_{tPt M i}-measurable representatives at every grid node and clamp to [-R, R]
  choose Yraw hYraw_m hYraw_eq using fun (M : ℕ) (p : Fin (M + 1) × Fin (M + 1)) ↦
    hZ_ad ⟨tPt M p.1.val, htPt_mem M p.1⟩ (xPt M p.2.val)
  let Yc : (M : ℕ) → Fin (M + 1) × Fin (M + 1) → Ω → ℝ := fun M p om ↦ clamp (Yraw M p om)
  have hYc_m : ∀ (M : ℕ) (p : Fin (M + 1) × Fin (M + 1)), Measurable[ℱ (tPt M p.1.val)] (Yc M p) :=
    fun M p ↦ measurable_const.max (measurable_const.min (hYraw_m M p))
  have hYc_bound : ∀ (M : ℕ) (p : Fin (M + 1) × Fin (M + 1)) (om : Ω), |Yc M p om| ≤ R :=
    fun M p om ↦ (abs_clamp_le hR.le _).1
  have hYc_inf : ∀ (M : ℕ) (p : Fin (M + 1) × Fin (M + 1)), MemLp (Yc M p) ⊤ μ := fun M p ↦
    memLp_top_of_bound ((hYc_m M p).mono (ℱ.le _) le_rfl).aestronglyMeasurable R
      (.of_forall fun om ↦ by rw [Real.norm_eq_abs]; exact hYc_bound M p om)
  have hYc_ae : ∀ (M : ℕ) (p : Fin (M + 1) × Fin (M + 1)),
      Yc M p =ᵐ[μ] fun om ↦ clamp (Z om ⟨tPt M p.1.val, htPt_mem M p.1⟩ (xPt M p.2.val)) :=
    fun M p ↦ (hYraw_eq M p).symm.mono fun om hom ↦ by simp [Yc, hom]
  -- Left-endpoint step-rectangle approximations G M
  let Gterm : (M : ℕ) → Fin (M + 1) × Fin (M + 1) → ℝ × ℝ → Ω → ℝ := fun M p z om ↦
    if tPt M p.1.val < z.1 ∧ z.1 ≤ tPt M (p.1.val + 1) then
      (Ioc (xPt M p.2.val) (xPt M (p.2.val + 1))).indicator (fun _ ↦ (1 : ℝ)) z.2 * Yc M p om
    else 0
  let G : ℕ → ℝ × ℝ → Ω → ℝ := fun M z om ↦ ∑ p : Fin (M + 1) × Fin (M + 1), Gterm M p z om
  have hG_pred : ∀ M : ℕ, IsLinePredictableWalshIntegrand μ ℱ T (G M) := fun M ↦ by
    have hGeq : G M = ∑ p : Fin (M + 1) × Fin (M + 1), Gterm M p := by
      ext z om; simp [G, Finset.sum_apply]
    rw [hGeq]
    refine IsLinePredictableWalshIntegrand.finset_sum Finset.univ fun p _ ↦ ?_
    have hφ : MemLp ((Ioc (xPt M p.2.val) (xPt M (p.2.val + 1))).indicator fun _ ↦ (1 : ℝ)) 2
        (volume : Measure ℝ) :=
      memLp_indicator_const 2 measurableSet_Ioc.nullMeasurableSet 1
        (Or.inr (by simp [Real.volume_Ioc]))
    have hle := htPt_le M p.1
    exact isLinePredictableWalshIntegrand_of_rect hle.1 hle.2.1 hle.2.2 hφ (hYc_m M p) (hYc_inf M p)
  -- Pointwise evaluation of G M z om using uniqueness of the grid cell
  have hG_eval_mem : ∀ (M : ℕ) (z : ℝ × ℝ) (hz : z.1 ∈ Ioc a T ∧ z.2 ∈ Ioc (-R) R) (om : Ω),
      ∃ p : Fin (M + 1) × Fin (M + 1),
        (tPt M p.1.val < z.1 ∧ z.1 ≤ tPt M (p.1.val + 1)) ∧
        (xPt M p.2.val < z.2 ∧ z.2 ≤ xPt M (p.2.val + 1)) ∧
        G M z om = Yc M p om := by
    intro M z hz om
    obtain ⟨i, hi, hi_uniq⟩ := existsUnique_grid_index haT (Nat.succ_pos M) hz.1
    obtain ⟨j, hj, hj_uniq⟩ := existsUnique_grid_index hR_len (Nat.succ_pos M) hz.2
    have hi' : tPt M i.val < z.1 ∧ z.1 ≤ tPt M (i.val + 1) := by
      simpa [tPt, Nat.cast_add, Nat.cast_one] using hi
    have hj' : xPt M j.val < z.2 ∧ z.2 ≤ xPt M (j.val + 1) := by
      simpa [xPt, Nat.cast_add, Nat.cast_one] using hj
    refine ⟨(i, j), hi', hj', ?_⟩
    dsimp only [G]
    rw [Finset.sum_eq_single (i, j)]
    · dsimp only [Gterm]
      rw [ite_eq_left hi', indicator_of_mem hj', one_mul]
    · intro q _ hqne
      dsimp only [Gterm]
      by_cases hq1 : tPt M q.1.val < z.1 ∧ z.1 ≤ tPt M (q.1.val + 1)
      · have hq1_eq : q.1 = i := hi_uniq q.1 (by simpa [tPt, Nat.cast_add, Nat.cast_one] using hq1)
        have hq2_ne : q.2 ≠ j := fun h ↦ hqne (Prod.ext hq1_eq h)
        have hq2_not : ¬ (xPt M q.2.val < z.2 ∧ z.2 ≤ xPt M (q.2.val + 1)) := fun hq2 ↦
          hq2_ne (hj_uniq q.2 (by simpa [xPt, Nat.cast_add, Nat.cast_one] using hq2))
        rw [ite_eq_left hq1, indicator_of_notMem hq2_not, zero_mul]
      · exact ite_eq_right hq1
    · intro h; exact absurd (Finset.mem_univ (i, j)) h
  have hG_eval_notMem : ∀ (M : ℕ) (z : ℝ × ℝ), ¬ (z.1 ∈ Ioc a T ∧ z.2 ∈ Ioc (-R) R) →
      ∀ om : Ω, G M z om = 0 := by
    intro M z hz om
    dsimp only [G]
    refine Finset.sum_eq_zero fun q _ ↦ ?_
    dsimp only [Gterm]
    by_cases h1 : tPt M q.1.val < z.1 ∧ z.1 ≤ tPt M (q.1.val + 1)
    · have hz1 : z.1 ∈ Ioc a T := by
        have hm : (0 : ℝ) < ((M + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos M)
        have hge : a ≤ tPt M q.1.val := by
          dsimp only [tPt]; have : 0 ≤ (q.1.val : ℝ) * (T - a) / ((M + 1 : ℕ) : ℝ) := by positivity
          linarith
        exact ⟨lt_of_le_of_lt hge h1.1, h1.2.trans (htPt_le M q.1).2.2⟩
      have hz2 : z.2 ∉ Ioc (-R) R := fun h2 ↦ hz ⟨hz1, h2⟩
      have hq2_not : z.2 ∉ Ioc (xPt M q.2.val) (xPt M (q.2.val + 1)) := fun h2 ↦ by
        have hm : (0 : ℝ) < ((M + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos M)
        have hge : -R ≤ xPt M q.2.val := by
          dsimp only [xPt]
          have : 0 ≤ (q.2.val : ℝ) * (R - (-R)) / ((M + 1 : ℕ) : ℝ) := by positivity
          linarith
        have hle : xPt M (q.2.val + 1) ≤ R := by
          dsimp only [xPt]
          have hq1 : ((q.2.val + 1 : ℕ) : ℝ) ≤ ((M + 1 : ℕ) : ℝ) := Nat.cast_le.mpr q.2.isLt
          have : ((q.2.val + 1 : ℕ) : ℝ) * (R - (-R)) / ((M + 1 : ℕ) : ℝ) ≤ R - (-R) := by
            rw [div_le_iff₀ hm]; nlinarith
          linarith
        exact hz2 ⟨lt_of_le_of_lt hge h2.1, h2.2.trans hle⟩
      rw [ite_eq_left h1, indicator_of_notMem hq2_not, zero_mul]
    · exact ite_eq_right h1
  -- Uniform L² dominating envelope on (a, T] × (-R, R]
  let box : Set (ℝ × ℝ) := Ioc a T ×ˢ Ioc (-R) R
  let dom : (ℝ × ℝ) × Ω → ℝ := fun p ↦ box.indicator (fun _ ↦ R) p.1
  have hbox_meas : MeasurableSet box := measurableSet_Ioc.prod measurableSet_Ioc
  have hbox_vol : ν box ≠ ∞ := by
    dsimp only [ν, box]; rw [posHalfLineSpaceTimeMeasure_def, Measure.prod_prod]
    have h1 : (volume : Measure ℝ).restrict (Ioi 0) (Ioc a T) < ∞ := by
      rw [Measure.restrict_apply measurableSet_Ioc]
      exact lt_of_le_of_lt (measure_mono inter_subset_left) (by simp [Real.volume_Ioc])
    have h2 : (volume : Measure ℝ) (Ioc (-R) R) < ∞ := by simp [Real.volume_Ioc]
    exact (ENNReal.mul_lt_top h1 h2).ne
  have hdom_lp : MemLp dom 2 (ν.prod μ) :=
    (memLp_indicator_const 2 hbox_meas.nullMeasurableSet R (Or.inr hbox_vol)).comp_fst μ
  have hG_dom : ∀ (M : ℕ) (p : (ℝ × ℝ) × Ω), ‖G M p.1 p.2‖ ≤ dom p := fun M p ↦ by
    rw [Real.norm_eq_abs]
    by_cases hp : p.1 ∈ box
    · obtain ⟨q, _, _, hGq⟩ := hG_eval_mem M p.1 hp p.2
      rw [hGq]; dsimp only [dom]; rw [indicator_of_mem hp]; exact hYc_bound M q p.2
    · rw [hG_eval_notMem M p.1 hp p.2, abs_zero]
      dsimp only [dom]; rw [indicator_of_notMem hp]
  -- Almost-everywhere convergence G M → Zc on ν × μ
  have hfull_om : ∀ᵐ om ∂μ, ∀ (M : ℕ) (q : Fin (M + 1) × Fin (M + 1)),
      Yc M q om = clamp (Z om ⟨tPt M q.1.val, htPt_mem M q.1⟩ (xPt M q.2.val)) :=
    ae_all_iff.mpr fun M ↦ ae_all_iff.mpr fun q ↦ hYc_ae M q
  have hG_tendsto_ae : ∀ᵐ p ∂(ν.prod μ),
      Tendsto (fun M ↦ Function.uncurry (G M) p) atTop (𝓝 (Function.uncurry Zc p)) := by
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae hfull_om] with p hp
    dsimp only [Function.uncurry]
    by_cases hbox : p.1 ∈ box
    · have hbox' : p.1.1 ∈ Ioc a T ∧ p.1.2 ∈ Ioc (-R) R := hbox
      have hZc_eq : Zc p.1 p.2 = clamp (Z p.2 ⟨p.1.1, ⟨ha.trans hbox'.1.1, hbox'.1.2⟩⟩ p.1.2) :=
        dite_eq_left hbox'
      rw [hZc_eq]
      choose qseq hq1 hq2 hqG using fun M ↦ hG_eval_mem M p.1 hbox p.2
      have hconv_t : Tendsto (fun M ↦ tPt M (qseq M).1.val) atTop (𝓝 p.1.1) := by
        rw [Metric.tendsto_atTop]
        intro ε hε
        obtain ⟨N, hN⟩ := exists_nat_gt ((T - a) / ε)
        refine ⟨N, fun M hM ↦ ?_⟩
        rw [Real.dist_eq, abs_lt]
        have hstep_le : tPt M ((qseq M).1.val + 1) - tPt M (qseq M).1.val =
            (T - a) / ((M + 1 : ℕ) : ℝ) := by
          dsimp only [tPt]; push_cast; ring
        have hmR : (0 : ℝ) < ((M + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos M)
        have hM_gt : (T - a) / ε < ((M + 1 : ℕ) : ℝ) := by
          have : (N : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr hM
          push_cast; linarith
        have hdiv_lt : (T - a) / ((M + 1 : ℕ) : ℝ) < ε := by
          rw [div_lt_iff₀ hmR]
          have h1 := (div_lt_iff₀ hε).mp hM_gt
          linarith
        have h1 := (hq1 M).1
        have h2 := (hq1 M).2
        constructor <;> linarith
      have hconv_x : Tendsto (fun M ↦ xPt M (qseq M).2.val) atTop (𝓝 p.1.2) := by
        rw [Metric.tendsto_atTop]
        intro ε hε
        obtain ⟨N, hN⟩ := exists_nat_gt ((R - (-R)) / ε)
        refine ⟨N, fun M hM ↦ ?_⟩
        rw [Real.dist_eq, abs_lt]
        have hstep_le : xPt M ((qseq M).2.val + 1) - xPt M (qseq M).2.val =
            (R - (-R)) / ((M + 1 : ℕ) : ℝ) := by
          dsimp only [xPt]; push_cast; ring
        have hmR : (0 : ℝ) < ((M + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos M)
        have hM_gt : (R - (-R)) / ε < ((M + 1 : ℕ) : ℝ) := by
          have : (N : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr hM
          push_cast; linarith
        have hdiv_lt : (R - (-R)) / ((M + 1 : ℕ) : ℝ) < ε := by
          rw [div_lt_iff₀ hmR]
          have h1 := (div_lt_iff₀ hε).mp hM_gt
          linarith
        have h1 := (hq2 M).1
        have h2 := (hq2 M).2
        constructor <;> linarith
      have hconv_pair : Tendsto (fun M ↦ ((⟨tPt M (qseq M).1.val, htPt_mem M (qseq M).1⟩ :
          Ioc (0 : ℝ) T), xPt M (qseq M).2.val)) atTop
          (𝓝 ((⟨p.1.1, ⟨ha.trans hbox'.1.1, hbox'.1.2⟩⟩ : Ioc (0 : ℝ) T), p.1.2)) :=
        (tendsto_subtype_rng.mpr hconv_t).prodMk_nhds hconv_x
      have hcont : Continuous (fun w : Ioc (0 : ℝ) T × ℝ ↦ clamp ((Z p.2).uncurry w)) :=
        continuous_const.max (continuous_const.min (Z p.2).uncurry.continuous)
      refine (hcont.continuousAt.tendsto.comp hconv_pair).congr fun M ↦ ?_
      dsimp only [Function.comp_apply]
      rw [ContinuousMap.uncurry_apply, hqG M, hp M (qseq M)]; rfl
    · have hbox' : ¬ (p.1.1 ∈ Ioc a T ∧ p.1.2 ∈ Ioc (-R) R) := hbox
      have hZc0 : Zc p.1 p.2 = 0 := dite_eq_right hbox'
      rw [hZc0]
      exact tendsto_const_nhds.congr fun M ↦ (hG_eval_notMem M p.1 hbox p.2).symm
  -- Deduce MemLp for Zc and L² convergence via DCT
  have hZc_asm : AEStronglyMeasurable (Function.uncurry Zc) (ν.prod μ) :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun M ↦ (hG_pred M).memLp.aestronglyMeasurable)
      hG_tendsto_ae
  have hZc_lp : MemLp (Function.uncurry Zc) 2 (ν.prod μ) := by
    refine hdom_lp.mono' hZc_asm (.of_forall fun p ↦ ?_)
    dsimp only [Function.uncurry, Zc, dom]
    rw [Real.norm_eq_abs]
    by_cases hp : p.1.1 ∈ Ioc a T ∧ p.1.2 ∈ Ioc (-R) R
    · have hmem : p.1 ∈ box := hp
      rw [dite_eq_left hp, indicator_of_mem hmem]; exact (abs_clamp_le hR.le _).1
    · have hnot : p.1 ∉ box := hp
      rw [dite_eq_right hp, indicator_of_notMem hnot, abs_zero]
  have hL2_conv : Tendsto (fun M ↦ ∫ p, (G M p.1 p.2 - Zc p.1 p.2) ^ 2 ∂(ν.prod μ))
      atTop (𝓝 0) := by
    have hbound_int : Integrable (fun p : (ℝ × ℝ) × Ω ↦ (2 * dom p) ^ 2) (ν.prod μ) :=
      (hdom_lp.const_mul 2).integrable_sq
    have h0 : ∫ _ : (ℝ × ℝ) × Ω, (0 : ℝ) ∂(ν.prod μ) = 0 := integral_zero _ _
    rw [← h0]
    refine tendsto_integral_of_dominated_convergence (fun p ↦ (2 * dom p) ^ 2)
      (fun M ↦ (((hG_pred M).memLp.sub hZc_lp).integrable_sq).aestronglyMeasurable) hbound_int
      (fun M ↦ .of_forall fun p ↦ ?_) ?_
    · rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have h1 : |G M p.1 p.2| ≤ dom p := by simpa [Real.norm_eq_abs] using hG_dom M p
      have h2 : |Zc p.1 p.2| ≤ dom p := by
        dsimp only [Zc, dom]
        by_cases hp : p.1.1 ∈ Ioc a T ∧ p.1.2 ∈ Ioc (-R) R
        · have hmem : p.1 ∈ box := hp
          rw [dite_eq_left hp, indicator_of_mem hmem]; exact (abs_clamp_le hR.le _).1
        · have hnot : p.1 ∉ box := hp
          rw [dite_eq_right hp, indicator_of_notMem hnot, abs_zero]
      have hdiff : |G M p.1 p.2 - Zc p.1 p.2| ≤ 2 * dom p :=
        (abs_sub _ _).trans (by linarith)
      have hdom_nn : 0 ≤ dom p := le_trans (abs_nonneg _) h1
      nlinarith [sq_abs (G M p.1 p.2 - Zc p.1 p.2), abs_nonneg (G M p.1 p.2 - Zc p.1 p.2)]
    · filter_upwards [hG_tendsto_ae] with p hp
      have hsub : Tendsto (fun M ↦ G M p.1 p.2 - Zc p.1 p.2) atTop (𝓝 (Zc p.1 p.2 - Zc p.1 p.2)) :=
        hp.sub tendsto_const_nhds
      rw [sub_self] at hsub
      simpa using hsub.pow 2
  exact isLinePredictableWalshIntegrand_of_tendsto_L2 hG_pred hZc_lp hL2_conv

/-- **Predictability of continuous adapted processes on $(0, T]$**: any $L^2(\nu \otimes \mu)$
integrand of the form $\mathbf{1}_{(0, T]}(s) f(s, y) Z(\omega, s, y)$, where $f$ is Borel
measurable and $Z : \Omega \to C((0, T], C(\mathbb{R}))$ is pointwise a.e.-adapted, belongs to
`ProbabilityTheory.IsLinePredictableWalshIntegrand`. -/
theorem isLinePredictableWalshIntegrand_of_continuous_Ioc_adapted [IsProbabilityMeasure μ]
    {Z : Ω → C(Ioc (0 : ℝ) T, C(ℝ, ℝ))}
    (hZ_ad : ∀ (s : Ioc (0 : ℝ) T) (x : ℝ),
      ∃ Y : Ω → ℝ, Measurable[ℱ s.val] Y ∧ (fun om ↦ Z om s x) =ᵐ[μ] Y)
    {f : ℝ × ℝ → ℝ} (hf_meas : Measurable f)
    (hH_lp : MemLp (Function.uncurry fun (z : ℝ × ℝ) (om : Ω) ↦
      if hz : z.1 ∈ Ioc (0 : ℝ) T then f z * Z om ⟨z.1, hz⟩ z.2 else 0)
      2 (posHalfLineSpaceTimeMeasure.prod μ)) :
    IsLinePredictableWalshIntegrand μ ℱ T
      (fun z om ↦ if hz : z.1 ∈ Ioc (0 : ℝ) T then f z * Z om ⟨z.1, hz⟩ z.2 else 0) := by
  let ν := posHalfLineSpaceTimeMeasure
  let H : ℝ × ℝ → Ω → ℝ := fun z om ↦
    if hz : z.1 ∈ Ioc (0 : ℝ) T then f z * Z om ⟨z.1, hz⟩ z.2 else 0
  by_cases hT : 0 < T
  · let aSeq : ℕ → ℝ := fun n ↦ T / ((n + 2 : ℕ) : ℝ)
    let rSeq : ℕ → ℝ := fun n ↦ ((n + 1 : ℕ) : ℝ)
    have ha_pos : ∀ n : ℕ, 0 < aSeq n := fun n ↦ div_pos hT (by positivity)
    have ha_lt : ∀ n : ℕ, aSeq n < T := fun n ↦ by
      dsimp only [aSeq]
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < ((n + 2 : ℕ) : ℝ))]
      have : (1 : ℝ) < ((n + 2 : ℕ) : ℝ) := by push_cast; linarith
      nlinarith
    have hr_pos : ∀ n : ℕ, 0 < rSeq n := fun n ↦ by dsimp only [rSeq]; positivity
    let fn : ℕ → ℝ × ℝ → ℝ := fun n z ↦ max (-rSeq n) (min (rSeq n) (f z))
    let Zn : ℕ → ℝ × ℝ → Ω → ℝ := fun n z om ↦
      if hz : z.1 ∈ Ioc (aSeq n) T ∧ z.2 ∈ Ioc (-rSeq n) (rSeq n) then
        max (-rSeq n) (min (rSeq n) (Z om ⟨z.1, ⟨(ha_pos n).trans hz.1.1, hz.1.2⟩⟩ z.2))
      else 0
    let Hn : ℕ → ℝ × ℝ → Ω → ℝ := fun n z om ↦ fn n z * Zn n z om
    have hHn_pred : ∀ n : ℕ, IsLinePredictableWalshIntegrand μ ℱ T (Hn n) := fun n ↦ by
      have hZn := isLinePredictableWalshIntegrand_clamp_Ioc (ha_pos n) (ha_lt n) (hr_pos n) Z hZ_ad
      have hfn_m : Measurable (fn n) := measurable_const.max (measurable_const.min hf_meas)
      have hfn_bdd : ∀ z : ℝ × ℝ, |fn n z| ≤ rSeq n := fun z ↦ (abs_clamp_le (hr_pos n).le _).1
      exact isLinePredictableWalshIntegrand_mul_det_bdd hfn_m hfn_bdd hZn
    have hHn_le : ∀ (n : ℕ) (p : (ℝ × ℝ) × Ω), |Hn n p.1 p.2| ≤ |H p.1 p.2| := fun n p ↦ by
      dsimp only [Hn, H, Zn]
      by_cases hp : p.1.1 ∈ Ioc (aSeq n) T ∧ p.1.2 ∈ Ioc (-rSeq n) (rSeq n)
      · have hz : p.1.1 ∈ Ioc (0 : ℝ) T := ⟨(ha_pos n).trans hp.1.1, hp.1.2⟩
        rw [dite_eq_left hp, dite_eq_left hz, abs_mul, abs_mul]
        exact mul_le_mul (abs_clamp_le (hr_pos n).le _).2 (abs_clamp_le (hr_pos n).le _).2
          (abs_nonneg _) (abs_nonneg _)
      · rw [dite_eq_right hp, mul_zero, abs_zero]; exact abs_nonneg _
    have hHn_conv : ∀ p : (ℝ × ℝ) × Ω, Tendsto (fun n ↦ Hn n p.1 p.2) atTop (𝓝 (H p.1 p.2)) := by
      intro p
      by_cases hz : p.1.1 ∈ Ioc (0 : ℝ) T
      · obtain ⟨N₁, hN₁⟩ := exists_nat_gt (T / p.1.1)
        obtain ⟨N₂, hN₂⟩ := exists_nat_gt (max |p.1.2| (max |f p.1| |Z p.2 ⟨p.1.1, hz⟩ p.1.2|))
        refine tendsto_atTop_of_eventually_const (i₀ := max N₁ N₂) fun n hn ↦ ?_
        have hn1 : N₁ ≤ n := le_trans (le_max_left _ _) hn
        have hn2 : N₂ ≤ n := le_trans (le_max_right _ _) hn
        have ha_lt_z : aSeq n < p.1.1 := by
          dsimp only [aSeq]
          have hpos2 : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) := by positivity
          rw [div_lt_iff₀ hpos2]
          have h1 : T / p.1.1 < ((n + 2 : ℕ) : ℝ) := by
            have : (N₁ : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn1
            push_cast; linarith
          have h2 := (div_lt_iff₀ hz.1).mp h1
          linarith
        have hR_gt : max |p.1.2| (max |f p.1| |Z p.2 ⟨p.1.1, hz⟩ p.1.2|) < rSeq n := by
          dsimp only [rSeq]
          have : (N₂ : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn2
          push_cast; linarith
        have hx_abs : |p.1.2| < rSeq n := lt_of_le_of_lt (le_max_left _ _) hR_gt
        have hf_abs : |f p.1| ≤ rSeq n :=
          (le_trans (le_max_left _ _) (le_max_right _ _)).trans hR_gt.le
        have hZ_abs : |Z p.2 ⟨p.1.1, hz⟩ p.1.2| ≤ rSeq n :=
          (le_trans (le_max_right _ _) (le_max_right _ _)).trans hR_gt.le
        have hbox : p.1.1 ∈ Ioc (aSeq n) T ∧ p.1.2 ∈ Ioc (-rSeq n) (rSeq n) :=
          ⟨⟨ha_lt_z, hz.2⟩, ⟨(abs_lt.mp hx_abs).1, (abs_lt.mp hx_abs).2.le⟩⟩
        dsimp only [Hn, H, fn, Zn]
        rw [dite_eq_left hbox, dite_eq_left hz]
        rw [min_eq_right (abs_le.mp hf_abs).2, max_eq_right (abs_le.mp hf_abs).1,
          min_eq_right (abs_le.mp hZ_abs).2, max_eq_right (abs_le.mp hZ_abs).1]
      · refine tendsto_const_nhds.congr fun n ↦ ?_
        have hnot : ¬ (p.1.1 ∈ Ioc (aSeq n) T ∧ p.1.2 ∈ Ioc (-rSeq n) (rSeq n)) := fun h ↦
          hz ⟨(ha_pos n).trans h.1.1, h.1.2⟩
        dsimp only [Hn, H, Zn]
        rw [dite_eq_right hnot, dite_eq_right hz, mul_zero]
    have hL2_conv : Tendsto (fun n ↦ ∫ p, (Hn n p.1 p.2 - H p.1 p.2) ^ 2 ∂(ν.prod μ))
        atTop (𝓝 0) := by
      have hbound_int : Integrable (fun p : (ℝ × ℝ) × Ω ↦ (2 * |H p.1 p.2|) ^ 2) (ν.prod μ) :=
        (hH_lp.norm.const_mul 2).integrable_sq.congr (.of_forall fun p ↦ by
          dsimp only [Function.uncurry, H]; rw [Real.norm_eq_abs])
      have h0 : ∫ _ : (ℝ × ℝ) × Ω, (0 : ℝ) ∂(ν.prod μ) = 0 := integral_zero _ _
      rw [← h0]
      refine tendsto_integral_of_dominated_convergence (fun p ↦ (2 * |H p.1 p.2|) ^ 2)
        (fun n ↦ (((hHn_pred n).memLp.sub hH_lp).integrable_sq).aestronglyMeasurable) hbound_int
        (fun n ↦ .of_forall fun p ↦ ?_) (.of_forall fun p ↦ ?_)
      · rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        have hdiff : |Hn n p.1 p.2 - H p.1 p.2| ≤ 2 * |H p.1 p.2| :=
          (abs_sub _ _).trans (by linarith [hHn_le n p])
        nlinarith [sq_abs (Hn n p.1 p.2 - H p.1 p.2), abs_nonneg (Hn n p.1 p.2 - H p.1 p.2),
          abs_nonneg (H p.1 p.2)]
      · have hsub := (hHn_conv p).sub (tendsto_const_nhds (x := H p.1 p.2))
        rw [sub_self] at hsub
        simpa using hsub.pow 2
    exact isLinePredictableWalshIntegrand_of_tendsto_L2 hHn_pred hH_lp hL2_conv
  · refine (isLinePredictableWalshIntegrand_zero μ ℱ T).congr_ae (.of_forall fun p ↦ ?_)
    have hnot : p.1.1 ∉ Ioc (0 : ℝ) T := fun h ↦ hT (h.1.trans_le h.2)
    simp [Function.uncurry, hnot]

/-- **Predictability of continuous adapted processes on $[0, T]$**: corollary of
`isLinePredictableWalshIntegrand_of_continuous_Ioc_adapted` via `restrictContinuousToPos`. -/
theorem isLinePredictableWalshIntegrand_of_continuous_Icc_adapted [IsProbabilityMeasure μ]
    {Z : Ω → C(Icc (0 : ℝ) T, C(ℝ, ℝ))}
    (hZ_ad : ∀ (s : Icc (0 : ℝ) T) (x : ℝ),
      ∃ Y : Ω → ℝ, Measurable[ℱ s.val] Y ∧ (fun om ↦ Z om s x) =ᵐ[μ] Y)
    {f : ℝ × ℝ → ℝ} (hf_meas : Measurable f)
    (hH_lp : MemLp (Function.uncurry fun (z : ℝ × ℝ) (om : Ω) ↦
      if hz : z.1 ∈ Ioc (0 : ℝ) T then f z * Z om ⟨z.1, ⟨hz.1.le, hz.2⟩⟩ z.2 else 0)
      2 (posHalfLineSpaceTimeMeasure.prod μ)) :
    IsLinePredictableWalshIntegrand μ ℱ T
      (fun z om ↦ if hz : z.1 ∈ Ioc (0 : ℝ) T then f z * Z om ⟨z.1, ⟨hz.1.le, hz.2⟩⟩ z.2 else 0) :=
  isLinePredictableWalshIntegrand_of_continuous_Ioc_adapted
    (Z := fun om ↦ restrictContinuousToPos T (Z om))
    (fun s x ↦ hZ_ad ⟨s.val, ⟨s.property.1.le, s.property.2⟩⟩ x) hf_meas hH_lp

/-- Joint Borel measurability of the whole-line heat kernel $(t, x) \mapsto G_\alpha(t, x)$. -/
lemma measurable_lineHeatKernel (α : ℝ) :
    Measurable (fun p : ℝ × ℝ ↦ lineHeatKernel α p.1 p.2) := by
  have heq : (fun p : ℝ × ℝ ↦ lineHeatKernel α p.1 p.2) =
      fun p ↦ if 0 < α ∧ 0 < p.1 then
        (2 * Real.pi * α * p.1) ^ (-(1 / 2 : ℝ)) * Real.exp (-(p.2 ^ 2) / (2 * α * p.1))
      else 0 := funext fun p ↦ lineHeatKernel_def α p.1 p.2
  rw [heq]
  have hm : MeasurableSet {p : ℝ × ℝ | 0 < α ∧ 0 < p.1} := by
    by_cases hα : 0 < α
    · simpa [hα] using measurableSet_lt measurable_const
        (measurable_fst : Measurable (Prod.fst : ℝ × ℝ → ℝ))
    · simp [hα]
  refine Measurable.ite hm ?_ measurable_const
  refine (((measurable_const.mul measurable_fst).pow_const _)).mul ?_
  exact Real.continuous_exp.measurable.comp
    ((measurable_snd.pow_const 2).neg.div (measurable_const.mul measurable_fst))

/-- Predictability of the mild SHE Duhamel integrand `lineSheMildIntegrand` whenever it lies in
$L^2(\nu \otimes \mu)$ and $Z$ is pointwise a.e.-adapted. -/
theorem isLinePredictableWalshIntegrand_lineSheMildIntegrand [IsProbabilityMeasure μ]
    {α lam : ℝ} {Z : Ω → C(Icc (0 : ℝ) T, C(ℝ, ℝ))}
    (hZ_ad : ∀ (s : Icc (0 : ℝ) T) (x : ℝ),
      ∃ Y : Ω → ℝ, Measurable[ℱ s.val] Y ∧ (fun om ↦ Z om s x) =ᵐ[μ] Y)
    {t : Icc (0 : ℝ) T} {x : ℝ}
    (h_lp : MemLp (Function.uncurry (lineSheMildIntegrand α lam Z t x)) 2
      (posHalfLineSpaceTimeMeasure.prod μ)) :
    IsLinePredictableWalshIntegrand μ ℱ T (lineSheMildIntegrand α lam Z t x) := by
  let f : ℝ × ℝ → ℝ := fun z ↦
    if z.1 ≤ t.val then lam * lineHeatKernel α (t.val - z.1) (x - z.2) else 0
  have hf_meas : Measurable f :=
    (measurable_const.mul ((measurable_lineHeatKernel α).comp
      ((measurable_const.sub measurable_fst).prodMk (measurable_const.sub measurable_snd)))).ite
      (measurableSet_le measurable_fst measurable_const) measurable_const
  have heq : (fun z om ↦ if hz : z.1 ∈ Ioc (0 : ℝ) T then
        f z * Z om ⟨z.1, ⟨hz.1.le, hz.2⟩⟩ z.2 else 0) =
      lineSheMildIntegrand α lam Z t x := by
    ext z om
    rw [lineSheMildIntegrand_def]
    by_cases h1 : 0 < z.1 ∧ z.1 ≤ t.val
    · have hz : z.1 ∈ Ioc (0 : ℝ) T := ⟨h1.1, h1.2.trans t.property.2⟩
      rw [dite_eq_left hz, dite_eq_left h1]
      dsimp only [f]; rw [ite_eq_left h1.2]
    · rw [dite_eq_right h1]
      by_cases hz : z.1 ∈ Ioc (0 : ℝ) T
      · have hnot : ¬ z.1 ≤ t.val := fun hle ↦ h1 ⟨hz.1, hle⟩
        rw [dite_eq_left hz]; dsimp only [f]; rw [ite_eq_right hnot, zero_mul]
      · exact dite_eq_right hz
  rw [← heq] at h_lp ⊢
  exact isLinePredictableWalshIntegrand_of_continuous_Icc_adapted hZ_ad hf_meas h_lp

/-- Predictability of the narrow-wedge SHE Duhamel integrand `lineNarrowWedgeMildIntegrand`
whenever it lies in $L^2(\nu \otimes \mu)$ and $Z$ is pointwise a.e.-adapted. -/
theorem isLinePredictableWalshIntegrand_lineNarrowWedgeMildIntegrand [IsProbabilityMeasure μ]
    {α lam : ℝ} {Z : Ω → C(Ioc (0 : ℝ) T, C(ℝ, ℝ))}
    (hZ_ad : ∀ (s : Ioc (0 : ℝ) T) (x : ℝ),
      ∃ Y : Ω → ℝ, Measurable[ℱ s.val] Y ∧ (fun om ↦ Z om s x) =ᵐ[μ] Y)
    {t : Ioc (0 : ℝ) T} {x : ℝ}
    (h_lp : MemLp (Function.uncurry (lineNarrowWedgeMildIntegrand α lam Z t x)) 2
      (posHalfLineSpaceTimeMeasure.prod μ)) :
    IsLinePredictableWalshIntegrand μ ℱ T (lineNarrowWedgeMildIntegrand α lam Z t x) := by
  let f : ℝ × ℝ → ℝ := fun z ↦
    if z.1 < t.val then lam * lineHeatKernel α (t.val - z.1) (x - z.2) else 0
  have hf_meas : Measurable f :=
    (measurable_const.mul ((measurable_lineHeatKernel α).comp
      ((measurable_const.sub measurable_fst).prodMk (measurable_const.sub measurable_snd)))).ite
      (measurableSet_lt measurable_fst measurable_const) measurable_const
  have heq : (fun z om ↦ if hz : z.1 ∈ Ioc (0 : ℝ) T then f z * Z om ⟨z.1, hz⟩ z.2 else 0) =
      lineNarrowWedgeMildIntegrand α lam Z t x := by
    ext z om
    rw [lineNarrowWedgeMildIntegrand_def]
    by_cases h1 : 0 < z.1 ∧ z.1 < t.val
    · have hz : z.1 ∈ Ioc (0 : ℝ) T := ⟨h1.1, h1.2.le.trans t.property.2⟩
      rw [dite_eq_left hz, dite_eq_left h1]
      dsimp only [f]; rw [ite_eq_left h1.2]
    · rw [dite_eq_right h1]
      by_cases hz : z.1 ∈ Ioc (0 : ℝ) T
      · have hnot : ¬ z.1 < t.val := fun hlt ↦ h1 ⟨hz.1, hlt⟩
        rw [dite_eq_left hz]; dsimp only [f]; rw [ite_eq_right hnot, zero_mul]
      · exact dite_eq_right hz
  rw [← heq] at h_lp ⊢
  exact isLinePredictableWalshIntegrand_of_continuous_Ioc_adapted hZ_ad hf_meas h_lp

end ContinuousAdaptedPredictability

/-! ### 2. Time Shifts of White Noise and Walsh Stochastic Integrals -/

section TimeShift

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

/-- Time-shifted filtration $\mathcal{F}^{(t_0)}_t := \mathcal{F}_{t + t_0}$. -/
def shiftFiltration (ℱ : Filtration ℝ mΩ) (t₀ : ℝ) : Filtration ℝ mΩ where
  seq t := ℱ (t + t₀)
  mono' _ _ h := ℱ.mono (by linarith)
  le' t := ℱ.le (t + t₀)

@[simp, grind =] lemma shiftFiltration_apply (ℱ : Filtration ℝ mΩ) (t₀ t : ℝ) :
    shiftFiltration ℱ t₀ t = ℱ (t + t₀) := rfl

/-- Time-shifted space-time test function $(\tau_{t_0} \psi)(s, y) :=
\mathbf{1}_{\{s > t_0\}} \psi(s - t_0, y)$. -/
noncomputable def shiftSpaceTimeFn (t₀ : ℝ) (ψ : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : ℝ :=
  if t₀ < z.1 then ψ (z.1 - t₀, z.2) else 0

@[simp, grind =] lemma shiftSpaceTimeFn_apply (t₀ : ℝ) (ψ : ℝ × ℝ → ℝ) (z : ℝ × ℝ) :
    shiftSpaceTimeFn t₀ ψ z = if t₀ < z.1 then ψ (z.1 - t₀, z.2) else 0 := rfl

@[simp, grind =] lemma shiftSpaceTimeFn_zero (t₀ : ℝ) :
    shiftSpaceTimeFn t₀ 0 = 0 := by ext z; simp [shiftSpaceTimeFn]

@[simp, grind =] lemma shiftSpaceTimeFn_add (t₀ : ℝ) (ψ₁ ψ₂ : ℝ × ℝ → ℝ) :
    shiftSpaceTimeFn t₀ (ψ₁ + ψ₂) = shiftSpaceTimeFn t₀ ψ₁ + shiftSpaceTimeFn t₀ ψ₂ := by
  ext z; by_cases h : t₀ < z.1 <;> simp [shiftSpaceTimeFn, h]

@[simp, grind =] lemma shiftSpaceTimeFn_smul (t₀ c : ℝ) (ψ : ℝ × ℝ → ℝ) :
    shiftSpaceTimeFn t₀ (c • ψ) = c • shiftSpaceTimeFn t₀ ψ := by
  ext z; by_cases h : t₀ < z.1 <;> simp [shiftSpaceTimeFn, h]

/-- Time-shifted space-time Walsh integrand $(\tau_{t_0} H)(s, y, \omega) :=
\mathbf{1}_{\{s > t_0\}} H(s - t_0, y, \omega)$. -/
noncomputable def shiftWalshIntegrand (t₀ : ℝ) (H : ℝ × ℝ → Ω → ℝ) (z : ℝ × ℝ) (om : Ω) : ℝ :=
  if t₀ < z.1 then H (z.1 - t₀, z.2) om else 0

omit mΩ in
@[simp, grind =] lemma shiftWalshIntegrand_apply (t₀ : ℝ) (H : ℝ × ℝ → Ω → ℝ)
    (z : ℝ × ℝ) (om : Ω) :
    shiftWalshIntegrand t₀ H z om = if t₀ < z.1 then H (z.1 - t₀, z.2) om else 0 := rfl

omit mΩ in
@[simp, grind =] lemma shiftWalshIntegrand_zero (t₀ : ℝ) :
    shiftWalshIntegrand (Ω := Ω) t₀ 0 = 0 := by ext z om; simp [shiftWalshIntegrand]

omit mΩ in
@[simp, grind =] lemma shiftWalshIntegrand_add (t₀ : ℝ) (H₁ H₂ : ℝ × ℝ → Ω → ℝ) :
    shiftWalshIntegrand t₀ (H₁ + H₂) = shiftWalshIntegrand t₀ H₁ + shiftWalshIntegrand t₀ H₂ := by
  ext z om; by_cases h : t₀ < z.1 <;> simp [shiftWalshIntegrand, h]

omit mΩ in
@[simp, grind =] lemma shiftWalshIntegrand_smul (t₀ c : ℝ) (H : ℝ × ℝ → Ω → ℝ) :
    shiftWalshIntegrand t₀ (c • H) = c • shiftWalshIntegrand t₀ H := by
  ext z om; by_cases h : t₀ < z.1 <;> simp [shiftWalshIntegrand, h]

/-- Time-shifted space-time white noise $W^{(t_0)}(\psi) := W(\tau_{t_0} \psi)$. -/
noncomputable def shiftWhiteNoise (t₀ : ℝ) (W : (ℝ × ℝ → ℝ) → Ω → ℝ) : (ℝ × ℝ → ℝ) → Ω → ℝ :=
  fun ψ ↦ W (shiftSpaceTimeFn t₀ ψ)

omit mΩ in
@[simp, grind =] lemma shiftWhiteNoise_apply (t₀ : ℝ) (W : (ℝ × ℝ → ℝ) → Ω → ℝ)
    (ψ : ℝ × ℝ → ℝ) : shiftWhiteNoise t₀ W ψ = W (shiftSpaceTimeFn t₀ ψ) := rfl

/-- Time-shifted Walsh stochastic integral $J^{(t_0)}(H) := J(\tau_{t_0} H)$. -/
noncomputable def shiftWalshIntegral (t₀ : ℝ) (J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ) :
    (ℝ × ℝ → Ω → ℝ) → Ω → ℝ :=
  fun H ↦ J (shiftWalshIntegrand t₀ H)

omit mΩ in
@[simp, grind =] lemma shiftWalshIntegral_apply (t₀ : ℝ) (J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ)
    (H : ℝ × ℝ → Ω → ℝ) : shiftWalshIntegral t₀ J H = J (shiftWalshIntegrand t₀ H) := rfl

/-- Pushing `posHalfLineSpaceTimeMeasure` forward by $(s, y) \mapsto (s + t_0, y)$ yields its
restriction to $\{s > t_0\}$ whenever $t_0 \ge 0$. -/
theorem measure_map_add_fst_posHalfLine {t₀ : ℝ} (ht₀ : 0 ≤ t₀) :
    Measure.map (fun z : ℝ × ℝ ↦ (z.1 + t₀, z.2)) posHalfLineSpaceTimeMeasure =
      posHalfLineSpaceTimeMeasure.restrict {z : ℝ × ℝ | t₀ < z.1} := by
  have hm_add : Measurable (fun s : ℝ ↦ s + t₀) := measurable_add_const t₀
  have h1d : Measure.map (fun s : ℝ ↦ s + t₀) ((volume : Measure ℝ).restrict (Ioi 0)) =
      (volume : Measure ℝ).restrict (Ioi t₀) := by
    have hpre : (fun s : ℝ ↦ s + t₀) ⁻¹' Ioi t₀ = Ioi (0 : ℝ) := by
      ext s; simp [mem_Ioi]
    calc Measure.map (fun s : ℝ ↦ s + t₀) ((volume : Measure ℝ).restrict (Ioi 0))
        = Measure.map (fun s : ℝ ↦ s + t₀) ((volume : Measure ℝ).restrict
            ((fun s : ℝ ↦ s + t₀) ⁻¹' Ioi t₀)) := by rw [hpre]
      _ = (Measure.map (fun s : ℝ ↦ s + t₀) (volume : Measure ℝ)).restrict (Ioi t₀) :=
          (Measure.restrict_map hm_add measurableSet_Ioi).symm
      _ = (volume : Measure ℝ).restrict (Ioi t₀) := by
          rw [(measurePreserving_add_right (volume : Measure ℝ) t₀).map_eq]
  have h1d_res : (volume : Measure ℝ).restrict (Ioi t₀) =
      ((volume : Measure ℝ).restrict (Ioi 0)).restrict (Ioi t₀) :=
    (Measure.restrict_restrict_of_subset (Ioi_subset_Ioi ht₀)).symm
  have hmap : (fun z : ℝ × ℝ ↦ (z.1 + t₀, z.2)) = Prod.map (fun s : ℝ ↦ s + t₀) id := rfl
  rw [hmap, posHalfLineSpaceTimeMeasure_def,
    ← Measure.map_prod_map _ _ hm_add measurable_id, Measure.map_id, h1d, h1d_res]
  have hvol : (volume : Measure ℝ) = (volume : Measure ℝ).restrict univ :=
    Measure.restrict_univ.symm
  conv_lhs => rw [hvol]
  rw [Measure.prod_restrict]
  have hset : Ioi t₀ ×ˢ (univ : Set ℝ) = {z : ℝ × ℝ | t₀ < z.1} := by ext z; simp
  rw [hset, Measure.restrict_univ]

/-- Inverse pushforward: $(s, y) \mapsto (s - t_0, y)$ pushes the restriction of
`posHalfLineSpaceTimeMeasure` to $\{s > t_0\}$ back to `posHalfLineSpaceTimeMeasure`. -/
lemma measure_map_sub_fst_posHalfLine {t₀ : ℝ} (ht₀ : 0 ≤ t₀) :
    Measure.map (fun z : ℝ × ℝ ↦ (z.1 - t₀, z.2))
        (posHalfLineSpaceTimeMeasure.restrict {z : ℝ × ℝ | t₀ < z.1}) =
      posHalfLineSpaceTimeMeasure := by
  have hm_sub : Measurable (fun z : ℝ × ℝ ↦ (z.1 - t₀, z.2)) := by fun_prop
  have hm_add : Measurable (fun z : ℝ × ℝ ↦ (z.1 + t₀, z.2)) := by fun_prop
  rw [← measure_map_add_fst_posHalfLine ht₀, Measure.map_map hm_sub hm_add]
  have hid : (fun z : ℝ × ℝ ↦ (z.1 - t₀, z.2)) ∘ (fun z : ℝ × ℝ ↦ (z.1 + t₀, z.2)) = id := by
    ext ⟨s, y⟩ <;> simp
  rw [hid, Measure.map_id]

/-- Pushing `posHalfLineSpaceTimeMeasure.prod μ` forward by $((s, y), \omega) \mapsto
((s + t_0, y), \omega)$ yields its restriction to $\{s > t_0\}$. -/
lemma measure_map_add_fst_posHalfLine_prod {μ : Measure Ω} [SFinite μ] {t₀ : ℝ} (ht₀ : 0 ≤ t₀) :
    Measure.map (Prod.map (fun z : ℝ × ℝ ↦ (z.1 + t₀, z.2)) (id : Ω → Ω))
        (posHalfLineSpaceTimeMeasure.prod μ) =
      (posHalfLineSpaceTimeMeasure.prod μ).restrict {p : (ℝ × ℝ) × Ω | t₀ < p.1.1} := by
  have hm_add : Measurable (fun z : ℝ × ℝ ↦ (z.1 + t₀, z.2)) := by fun_prop
  rw [← Measure.map_prod_map _ _ hm_add measurable_id,
    Measure.map_id, measure_map_add_fst_posHalfLine ht₀]
  conv_lhs => rw [← Measure.restrict_univ (μ := μ)]
  rw [Measure.prod_restrict]
  congr 1; ext p; simp

/-- Inverse pushforward on the product space $(0, \infty) \times \mathbb{R} \times \Omega$. -/
lemma measure_map_sub_fst_posHalfLine_prod {μ : Measure Ω} [SFinite μ] {t₀ : ℝ} (ht₀ : 0 ≤ t₀) :
    Measure.map (Prod.map (fun z : ℝ × ℝ ↦ (z.1 - t₀, z.2)) (id : Ω → Ω))
        ((posHalfLineSpaceTimeMeasure.prod μ).restrict {p : (ℝ × ℝ) × Ω | t₀ < p.1.1}) =
      posHalfLineSpaceTimeMeasure.prod μ := by
  have hm_sub : Measurable (Prod.map (fun z : ℝ × ℝ ↦ (z.1 - t₀, z.2)) (id : Ω → Ω)) := by
    fun_prop
  have hm_add : Measurable (Prod.map (fun z : ℝ × ℝ ↦ (z.1 + t₀, z.2)) (id : Ω → Ω)) := by
    fun_prop
  rw [← measure_map_add_fst_posHalfLine_prod ht₀, Measure.map_map hm_sub hm_add]
  have hid : Prod.map (fun z : ℝ × ℝ ↦ (z.1 - t₀, z.2)) (id : Ω → Ω) ∘
      Prod.map (fun z : ℝ × ℝ ↦ (z.1 + t₀, z.2)) (id : Ω → Ω) = id := by
    ext ⟨⟨s, y⟩, om⟩ <;> simp
  rw [hid, Measure.map_id]

/-- Almost every point of `posHalfLineSpaceTimeMeasure` has strictly positive time coordinate. -/
lemma ae_pos_fst_posHalfLine : ∀ᵐ z : ℝ × ℝ ∂posHalfLineSpaceTimeMeasure, 0 < z.1 := by
  rw [posHalfLineSpaceTimeMeasure_def]
  exact Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi)

/-- Time-shifting preserves `AEStronglyMeasurable` on `posHalfLineSpaceTimeMeasure`. -/
lemma aestronglyMeasurable_shiftSpaceTimeFn_iff {t₀ : ℝ} (ht₀ : 0 ≤ t₀) {ψ : ℝ × ℝ → ℝ} :
    AEStronglyMeasurable (shiftSpaceTimeFn t₀ ψ) posHalfLineSpaceTimeMeasure ↔
      AEStronglyMeasurable ψ posHalfLineSpaceTimeMeasure := by
  let ν := posHalfLineSpaceTimeMeasure
  let fAdd : ℝ × ℝ → ℝ × ℝ := fun z ↦ (z.1 + t₀, z.2)
  let fSub : ℝ × ℝ → ℝ × ℝ := fun z ↦ (z.1 - t₀, z.2)
  have hfAdd_m : Measurable fAdd := by fun_prop
  have hfSub_m : Measurable fSub := by fun_prop
  have hm : MeasurableSet {z : ℝ × ℝ | t₀ < z.1} :=
    measurableSet_lt measurable_const measurable_fst
  constructor
  · intro h
    have hres : AEStronglyMeasurable (shiftSpaceTimeFn t₀ ψ) (Measure.map fAdd ν) := by
      rw [measure_map_add_fst_posHalfLine ht₀]; exact h.restrict
    refine (hres.comp_aemeasurable hfAdd_m.aemeasurable).congr ?_
    filter_upwards [ae_pos_fst_posHalfLine] with z hz
    have hgt : t₀ < z.1 + t₀ := by linarith
    simp [Function.comp_apply, fAdd, shiftSpaceTimeFn, hgt]
  · intro h
    have hres_qmp : QuasiMeasurePreserving fSub (ν.restrict {z : ℝ × ℝ | t₀ < z.1}) ν :=
      ⟨hfSub_m.aemeasurable, by rw [measure_map_sub_fst_posHalfLine ht₀]⟩
    have hind : AEStronglyMeasurable ({z : ℝ × ℝ | t₀ < z.1}.indicator (ψ ∘ fSub)) ν :=
      (aestronglyMeasurable_indicator_iff hm).mpr (h.comp_quasiMeasurePreserving hres_qmp)
    refine hind.congr (.of_forall fun z ↦ ?_)
    by_cases hz : t₀ < z.1
    · have hmem : z ∈ {z : ℝ × ℝ | t₀ < z.1} := hz
      simp [shiftSpaceTimeFn, fSub, hmem, hz]
    · have hmem : z ∉ {z : ℝ × ℝ | t₀ < z.1} := hz
      simp [shiftSpaceTimeFn, fSub, hmem, hz]

/-- Time-shifting preserves $L^p$ seminorms on `posHalfLineSpaceTimeMeasure`. -/
lemma eLpNorm_shiftSpaceTimeFn {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (p : ℝ≥0∞) {ψ : ℝ × ℝ → ℝ}
    (hψ : AEStronglyMeasurable ψ posHalfLineSpaceTimeMeasure) :
    eLpNorm (shiftSpaceTimeFn t₀ ψ) p posHalfLineSpaceTimeMeasure =
      eLpNorm ψ p posHalfLineSpaceTimeMeasure := by
  let ν := posHalfLineSpaceTimeMeasure
  let s : Set (ℝ × ℝ) := {z : ℝ × ℝ | t₀ < z.1}
  let fAdd : ℝ × ℝ → ℝ × ℝ := fun z ↦ (z.1 + t₀, z.2)
  have hm : MeasurableSet s := measurableSet_lt measurable_const measurable_fst
  have hfAdd_m : Measurable fAdd := by fun_prop
  have hind : shiftSpaceTimeFn t₀ ψ = s.indicator (shiftSpaceTimeFn t₀ ψ) := by
    ext z; by_cases hz : t₀ < z.1
    · have hmem : z ∈ s := hz; simp [shiftSpaceTimeFn, hmem, hz]
    · have hmem : z ∉ s := hz; simp [shiftSpaceTimeFn, hmem, hz]
  have hshift_asm : AEStronglyMeasurable (shiftSpaceTimeFn t₀ ψ) (Measure.map fAdd ν) := by
    rw [measure_map_add_fst_posHalfLine ht₀]
    exact ((aestronglyMeasurable_shiftSpaceTimeFn_iff ht₀).mpr hψ).restrict
  calc eLpNorm (shiftSpaceTimeFn t₀ ψ) p ν
      = eLpNorm (s.indicator (shiftSpaceTimeFn t₀ ψ)) p ν := by rw [← hind]
    _ = eLpNorm (shiftSpaceTimeFn t₀ ψ) p (ν.restrict s) :=
        eLpNorm_indicator_eq_eLpNorm_restrict hm.nullMeasurableSet
    _ = eLpNorm (shiftSpaceTimeFn t₀ ψ) p (Measure.map fAdd ν) := by
        rw [measure_map_add_fst_posHalfLine ht₀]
    _ = eLpNorm (shiftSpaceTimeFn t₀ ψ ∘ fAdd) p ν :=
        eLpNorm_map_measure hshift_asm hfAdd_m.aemeasurable
    _ = eLpNorm ψ p ν := by
        refine eLpNorm_congr_ae ?_
        filter_upwards [ae_pos_fst_posHalfLine] with z hz
        have hgt : t₀ < z.1 + t₀ := by linarith
        simp [Function.comp_apply, fAdd, shiftSpaceTimeFn, hgt]

/-- Time-shifting preserves `MemLp` on `posHalfLineSpaceTimeMeasure`. -/
lemma memLp_shiftSpaceTimeFn_iff {t₀ : ℝ} (ht₀ : 0 ≤ t₀) {p : ℝ≥0∞} {ψ : ℝ × ℝ → ℝ} :
    MemLp (shiftSpaceTimeFn t₀ ψ) p posHalfLineSpaceTimeMeasure ↔
      MemLp ψ p posHalfLineSpaceTimeMeasure := by
  let ν := posHalfLineSpaceTimeMeasure
  let s : Set (ℝ × ℝ) := {z : ℝ × ℝ | t₀ < z.1}
  let fAdd : ℝ × ℝ ≃ᵐ ℝ × ℝ := (MeasurableEquiv.addRight t₀).prodCongr (MeasurableEquiv.refl ℝ)
  have hm : MeasurableSet s := measurableSet_lt measurable_const measurable_fst
  have hind : shiftSpaceTimeFn t₀ ψ = s.indicator (shiftSpaceTimeFn t₀ ψ) := by
    ext z; by_cases hz : t₀ < z.1
    · have hmem : z ∈ s := hz; simp [shiftSpaceTimeFn, hmem, hz]
    · have hmem : z ∉ s := hz; simp [shiftSpaceTimeFn, hmem, hz]
  calc MemLp (shiftSpaceTimeFn t₀ ψ) p ν
      ↔ MemLp (s.indicator (shiftSpaceTimeFn t₀ ψ)) p ν := by rw [← hind]
    _ ↔ MemLp (shiftSpaceTimeFn t₀ ψ) p (ν.restrict s) :=
        memLp_indicator_iff_restrict hm.nullMeasurableSet
    _ ↔ MemLp (shiftSpaceTimeFn t₀ ψ) p (Measure.map fAdd ν) := by
        rw [show (fAdd : ℝ × ℝ → ℝ × ℝ) = fun z ↦ (z.1 + t₀, z.2) from rfl,
          measure_map_add_fst_posHalfLine ht₀]
    _ ↔ MemLp (shiftSpaceTimeFn t₀ ψ ∘ fAdd) p ν := fAdd.memLp_map_measure_iff
    _ ↔ MemLp ψ p ν := by
        refine memLp_congr_ae ?_
        filter_upwards [ae_pos_fst_posHalfLine] with z hz
        have hgt : t₀ < z.1 + t₀ := by linarith
        change shiftSpaceTimeFn t₀ ψ (z.1 + t₀, z.2) = ψ z
        simp [shiftSpaceTimeFn, hgt]

/-- Time-shifting preserves the Bochner integral on `posHalfLineSpaceTimeMeasure`. -/
lemma integral_shiftSpaceTimeFn {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (ψ : ℝ × ℝ → ℝ) :
    ∫ z, shiftSpaceTimeFn t₀ ψ z ∂posHalfLineSpaceTimeMeasure =
      ∫ z, ψ z ∂posHalfLineSpaceTimeMeasure := by
  let ν := posHalfLineSpaceTimeMeasure
  let s : Set (ℝ × ℝ) := {z : ℝ × ℝ | t₀ < z.1}
  let fAdd : ℝ × ℝ → ℝ × ℝ := fun z ↦ (z.1 + t₀, z.2)
  have hm : MeasurableSet s := measurableSet_lt measurable_const measurable_fst
  have hfAdd_m : Measurable fAdd := by fun_prop
  by_cases hψ : AEStronglyMeasurable ψ ν
  · have hshift_asm : AEStronglyMeasurable (shiftSpaceTimeFn t₀ ψ) (Measure.map fAdd ν) := by
      rw [measure_map_add_fst_posHalfLine ht₀]
      exact ((aestronglyMeasurable_shiftSpaceTimeFn_iff ht₀).mpr hψ).restrict
    have hind : shiftSpaceTimeFn t₀ ψ = s.indicator (shiftSpaceTimeFn t₀ ψ) := by
      ext z; by_cases hz : t₀ < z.1
      · have hmem : z ∈ s := hz; simp [shiftSpaceTimeFn, hmem, hz]
      · have hmem : z ∉ s := hz; simp [shiftSpaceTimeFn, hmem, hz]
    calc ∫ z, shiftSpaceTimeFn t₀ ψ z ∂ν
        = ∫ z, s.indicator (shiftSpaceTimeFn t₀ ψ) z ∂ν := by rw [← hind]
      _ = ∫ z in s, shiftSpaceTimeFn t₀ ψ z ∂ν := integral_indicator hm
      _ = ∫ z, shiftSpaceTimeFn t₀ ψ z ∂(Measure.map fAdd ν) := by
          rw [measure_map_add_fst_posHalfLine ht₀]
      _ = ∫ z, shiftSpaceTimeFn t₀ ψ (fAdd z) ∂ν := integral_map hfAdd_m.aemeasurable hshift_asm
      _ = ∫ z, ψ z ∂ν := by
          refine integral_congr_ae ?_
          filter_upwards [ae_pos_fst_posHalfLine] with z hz
          have hgt : t₀ < z.1 + t₀ := by linarith
          simp [fAdd, shiftSpaceTimeFn, hgt]
  · have hnot : ¬ AEStronglyMeasurable (shiftSpaceTimeFn t₀ ψ) ν := fun h ↦
      hψ ((aestronglyMeasurable_shiftSpaceTimeFn_iff ht₀).mp h)
    rw [integral_undef (fun hi ↦ hnot hi.aestronglyMeasurable),
      integral_undef (fun hi ↦ hψ hi.aestronglyMeasurable)]

/-- Time-shifting preserves $L^2$ inner products on `posHalfLineSpaceTimeMeasure`. -/
lemma integral_mul_shiftSpaceTimeFn {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (ψ₁ ψ₂ : ℝ × ℝ → ℝ) :
    ∫ z, shiftSpaceTimeFn t₀ ψ₁ z * shiftSpaceTimeFn t₀ ψ₂ z ∂posHalfLineSpaceTimeMeasure =
      ∫ z, ψ₁ z * ψ₂ z ∂posHalfLineSpaceTimeMeasure := by
  have heq : (fun z : ℝ × ℝ ↦ shiftSpaceTimeFn t₀ ψ₁ z * shiftSpaceTimeFn t₀ ψ₂ z) =
      shiftSpaceTimeFn t₀ (fun z ↦ ψ₁ z * ψ₂ z) := by
    ext z; by_cases hz : t₀ < z.1 <;> simp [shiftSpaceTimeFn, hz]
  rw [heq]; exact integral_shiftSpaceTimeFn ht₀ _

/-- Time-shifting preserves `AEStronglyMeasurable` on `posHalfLineSpaceTimeMeasure.prod μ`. -/
lemma aestronglyMeasurable_shiftWalshIntegrand_iff {μ : Measure Ω} [SFinite μ]
    {t₀ : ℝ} (ht₀ : 0 ≤ t₀) {H : ℝ × ℝ → Ω → ℝ} :
    AEStronglyMeasurable (Function.uncurry (shiftWalshIntegrand t₀ H))
        (posHalfLineSpaceTimeMeasure.prod μ) ↔
      AEStronglyMeasurable (Function.uncurry H) (posHalfLineSpaceTimeMeasure.prod μ) := by
  let ν := posHalfLineSpaceTimeMeasure
  let fAdd : (ℝ × ℝ) × Ω → (ℝ × ℝ) × Ω := Prod.map (fun z : ℝ × ℝ ↦ (z.1 + t₀, z.2)) id
  let fSub : (ℝ × ℝ) × Ω → (ℝ × ℝ) × Ω := Prod.map (fun z : ℝ × ℝ ↦ (z.1 - t₀, z.2)) id
  have hfAdd_m : Measurable fAdd := by fun_prop
  have hfSub_m : Measurable fSub := by fun_prop
  have hm : MeasurableSet {p : (ℝ × ℝ) × Ω | t₀ < p.1.1} :=
    measurableSet_lt measurable_const (measurable_fst.comp measurable_fst)
  constructor
  · intro h
    have hres : AEStronglyMeasurable (Function.uncurry (shiftWalshIntegrand t₀ H))
        (Measure.map fAdd (ν.prod μ)) := by
      rw [measure_map_add_fst_posHalfLine_prod ht₀]; exact h.restrict
    refine (hres.comp_aemeasurable hfAdd_m.aemeasurable).congr ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae ae_pos_fst_posHalfLine] with p hp
    have hgt : t₀ < p.1.1 + t₀ := by linarith
    simp [Function.comp_apply, Function.uncurry, fAdd, shiftWalshIntegrand, hgt]
  · intro h
    have hres_qmp : QuasiMeasurePreserving fSub
        ((ν.prod μ).restrict {p : (ℝ × ℝ) × Ω | t₀ < p.1.1}) (ν.prod μ) :=
      ⟨hfSub_m.aemeasurable, by rw [measure_map_sub_fst_posHalfLine_prod ht₀]⟩
    have hind : AEStronglyMeasurable
        ({p : (ℝ × ℝ) × Ω | t₀ < p.1.1}.indicator (Function.uncurry H ∘ fSub)) (ν.prod μ) :=
      (aestronglyMeasurable_indicator_iff hm).mpr (h.comp_quasiMeasurePreserving hres_qmp)
    refine hind.congr (.of_forall fun p ↦ ?_)
    by_cases hp : t₀ < p.1.1
    · have hmem : p ∈ {p : (ℝ × ℝ) × Ω | t₀ < p.1.1} := hp
      simp [Function.uncurry, shiftWalshIntegrand, fSub, hmem, hp]
    · have hmem : p ∉ {p : (ℝ × ℝ) × Ω | t₀ < p.1.1} := hp
      simp [Function.uncurry, shiftWalshIntegrand, fSub, hmem, hp]

/-- Time-shifting preserves $L^p$ seminorms on `posHalfLineSpaceTimeMeasure.prod μ`. -/
lemma eLpNorm_shiftWalshIntegrand {μ : Measure Ω} [SFinite μ] {t₀ : ℝ} (ht₀ : 0 ≤ t₀)
    (p : ℝ≥0∞) {H : ℝ × ℝ → Ω → ℝ}
    (hH : AEStronglyMeasurable (Function.uncurry H) (posHalfLineSpaceTimeMeasure.prod μ)) :
    eLpNorm (Function.uncurry (shiftWalshIntegrand t₀ H)) p (posHalfLineSpaceTimeMeasure.prod μ) =
      eLpNorm (Function.uncurry H) p (posHalfLineSpaceTimeMeasure.prod μ) := by
  let ν := posHalfLineSpaceTimeMeasure
  let s : Set ((ℝ × ℝ) × Ω) := {q : (ℝ × ℝ) × Ω | t₀ < q.1.1}
  let fAdd : (ℝ × ℝ) × Ω → (ℝ × ℝ) × Ω := Prod.map (fun z : ℝ × ℝ ↦ (z.1 + t₀, z.2)) id
  have hm : MeasurableSet s :=
    measurableSet_lt measurable_const (measurable_fst.comp measurable_fst)
  have hfAdd_m : Measurable fAdd := by fun_prop
  have hind : Function.uncurry (shiftWalshIntegrand t₀ H) =
      s.indicator (Function.uncurry (shiftWalshIntegrand t₀ H)) := by
    ext q; by_cases hq : t₀ < q.1.1
    · have hmem : q ∈ s := hq; simp [Function.uncurry, shiftWalshIntegrand, hmem, hq]
    · have hmem : q ∉ s := hq; simp [Function.uncurry, shiftWalshIntegrand, hmem, hq]
  have hshift_asm : AEStronglyMeasurable (Function.uncurry (shiftWalshIntegrand t₀ H))
      (Measure.map fAdd (ν.prod μ)) := by
    rw [measure_map_add_fst_posHalfLine_prod ht₀]
    exact ((aestronglyMeasurable_shiftWalshIntegrand_iff ht₀).mpr hH).restrict
  calc eLpNorm (Function.uncurry (shiftWalshIntegrand t₀ H)) p (ν.prod μ)
      = eLpNorm (s.indicator (Function.uncurry (shiftWalshIntegrand t₀ H))) p (ν.prod μ) := by
        rw [← hind]
    _ = eLpNorm (Function.uncurry (shiftWalshIntegrand t₀ H)) p ((ν.prod μ).restrict s) :=
        eLpNorm_indicator_eq_eLpNorm_restrict hm.nullMeasurableSet
    _ = eLpNorm (Function.uncurry (shiftWalshIntegrand t₀ H)) p (Measure.map fAdd (ν.prod μ)) := by
        rw [measure_map_add_fst_posHalfLine_prod ht₀]
    _ = eLpNorm (Function.uncurry (shiftWalshIntegrand t₀ H) ∘ fAdd) p (ν.prod μ) :=
        eLpNorm_map_measure hshift_asm hfAdd_m.aemeasurable
    _ = eLpNorm (Function.uncurry H) p (ν.prod μ) := by
        refine eLpNorm_congr_ae ?_
        filter_upwards [Measure.quasiMeasurePreserving_fst.ae ae_pos_fst_posHalfLine] with q hq
        have hgt : t₀ < q.1.1 + t₀ := by linarith
        simp [Function.comp_apply, Function.uncurry, fAdd, shiftWalshIntegrand, hgt]

/-- Time-shifting preserves `MemLp` on `posHalfLineSpaceTimeMeasure.prod μ`. -/
lemma memLp_shiftWalshIntegrand_iff {μ : Measure Ω} [SFinite μ] {t₀ : ℝ} (ht₀ : 0 ≤ t₀)
    {p : ℝ≥0∞} {H : ℝ × ℝ → Ω → ℝ} :
    MemLp (Function.uncurry (shiftWalshIntegrand t₀ H)) p (posHalfLineSpaceTimeMeasure.prod μ) ↔
      MemLp (Function.uncurry H) p (posHalfLineSpaceTimeMeasure.prod μ) := by
  let ν := posHalfLineSpaceTimeMeasure
  let s : Set ((ℝ × ℝ) × Ω) := {q : (ℝ × ℝ) × Ω | t₀ < q.1.1}
  let fAdd : (ℝ × ℝ) × Ω ≃ᵐ (ℝ × ℝ) × Ω :=
    ((MeasurableEquiv.addRight t₀).prodCongr (MeasurableEquiv.refl ℝ)).prodCongr
      (MeasurableEquiv.refl Ω)
  have hm : MeasurableSet s :=
    measurableSet_lt measurable_const (measurable_fst.comp measurable_fst)
  have hind : Function.uncurry (shiftWalshIntegrand t₀ H) =
      s.indicator (Function.uncurry (shiftWalshIntegrand t₀ H)) := by
    ext q; by_cases hq : t₀ < q.1.1
    · have hmem : q ∈ s := hq; simp [Function.uncurry, shiftWalshIntegrand, hmem, hq]
    · have hmem : q ∉ s := hq; simp [Function.uncurry, shiftWalshIntegrand, hmem, hq]
  calc MemLp (Function.uncurry (shiftWalshIntegrand t₀ H)) p (ν.prod μ)
      ↔ MemLp (s.indicator (Function.uncurry (shiftWalshIntegrand t₀ H))) p (ν.prod μ) := by
        rw [← hind]
    _ ↔ MemLp (Function.uncurry (shiftWalshIntegrand t₀ H)) p ((ν.prod μ).restrict s) :=
        memLp_indicator_iff_restrict hm.nullMeasurableSet
    _ ↔ MemLp (Function.uncurry (shiftWalshIntegrand t₀ H)) p (Measure.map fAdd (ν.prod μ)) := by
        rw [show (fAdd : (ℝ × ℝ) × Ω → (ℝ × ℝ) × Ω) =
            Prod.map (fun z : ℝ × ℝ ↦ (z.1 + t₀, z.2)) id from rfl,
          measure_map_add_fst_posHalfLine_prod ht₀]
    _ ↔ MemLp (Function.uncurry (shiftWalshIntegrand t₀ H) ∘ fAdd) p (ν.prod μ) :=
        fAdd.memLp_map_measure_iff
    _ ↔ MemLp (Function.uncurry H) p (ν.prod μ) := by
        refine memLp_congr_ae ?_
        filter_upwards [Measure.quasiMeasurePreserving_fst.ae ae_pos_fst_posHalfLine] with q hq
        have hgt : t₀ < q.1.1 + t₀ := by linarith
        change shiftWalshIntegrand t₀ H (q.1.1 + t₀, q.1.2) q.2 = H q.1 q.2
        simp [shiftWalshIntegrand, hgt]

/-- Time-shifting preserves the $L^2(\nu \otimes \mu)$ energy integral of Walsh integrands. -/
lemma integral_sq_shiftWalshIntegrand {μ : Measure Ω} [SFinite μ] {t₀ : ℝ} (ht₀ : 0 ≤ t₀)
    {H : ℝ × ℝ → Ω → ℝ}
    (hH : MemLp (Function.uncurry H) 2 (posHalfLineSpaceTimeMeasure.prod μ)) :
    ∫ p, (shiftWalshIntegrand t₀ H p.1 p.2) ^ 2 ∂(posHalfLineSpaceTimeMeasure.prod μ) =
      ∫ p, (H p.1 p.2) ^ 2 ∂(posHalfLineSpaceTimeMeasure.prod μ) := by
  have hshift := (memLp_shiftWalshIntegrand_iff ht₀).mpr hH
  have heq : ‖hshift.toLp (Function.uncurry (shiftWalshIntegrand t₀ H))‖ ^ 2 =
      ‖hH.toLp (Function.uncurry H)‖ ^ 2 := by
    rw [Lp.norm_toLp, Lp.norm_toLp, eLpNorm_shiftWalshIntegrand ht₀ 2 hH.aestronglyMeasurable]
  rw [lp_norm_sq_eq_integral_sq, lp_norm_sq_eq_integral_sq] at heq
  have hl : ∫ p, (hshift.toLp (Function.uncurry (shiftWalshIntegrand t₀ H)) p) ^ 2
        ∂(posHalfLineSpaceTimeMeasure.prod μ) =
      ∫ p, (shiftWalshIntegrand t₀ H p.1 p.2) ^ 2 ∂(posHalfLineSpaceTimeMeasure.prod μ) :=
    integral_congr_ae (hshift.coeFn_toLp.mono fun p hp ↦ by dsimp only; rw [hp]; rfl)
  have hr : ∫ p, (hH.toLp (Function.uncurry H) p) ^ 2 ∂(posHalfLineSpaceTimeMeasure.prod μ) =
      ∫ p, (H p.1 p.2) ^ 2 ∂(posHalfLineSpaceTimeMeasure.prod μ) :=
    integral_congr_ae (hH.coeFn_toLp.mono fun p hp ↦ by dsimp only; rw [hp]; rfl)
  linarith

/-- Time-shifting a centered whole-line space-time white noise by $t_0 \ge 0$ produces a centered
whole-line space-time white noise. -/
theorem IsLineSpaceTimeWhiteNoise.shift {μ : Measure Ω} {W : (ℝ × ℝ → ℝ) → Ω → ℝ}
    (hW : IsLineSpaceTimeWhiteNoise μ W) {t₀ : ℝ} (ht₀ : 0 ≤ t₀) :
    IsLineSpaceTimeWhiteNoise μ (shiftWhiteNoise t₀ W) where
  isGaussianProcess := hW.isGaussianProcess.comp_right (shiftSpaceTimeFn t₀)
  map_zero := by simpa [shiftWhiteNoise] using hW.map_zero
  map_add φ₁ φ₂ h₁ h₂ := by
    dsimp only [shiftWhiteNoise]
    rw [shiftSpaceTimeFn_add]
    exact hW.map_add _ _ ((memLp_shiftSpaceTimeFn_iff ht₀).mpr h₁)
      ((memLp_shiftSpaceTimeFn_iff ht₀).mpr h₂)
  map_smul c φ hφ := by
    dsimp only [shiftWhiteNoise]
    rw [shiftSpaceTimeFn_smul]
    exact hW.map_smul c _ ((memLp_shiftSpaceTimeFn_iff ht₀).mpr hφ)
  integral_eq_zero φ hφ :=
    hW.integral_eq_zero _ ((memLp_shiftSpaceTimeFn_iff ht₀).mpr hφ)
  integral_mul_eq φ₁ φ₂ h₁ h₂ := by
    dsimp only [shiftWhiteNoise]
    rw [hW.integral_mul_eq _ _ ((memLp_shiftSpaceTimeFn_iff ht₀).mpr h₁)
      ((memLp_shiftSpaceTimeFn_iff ht₀).mpr h₂)]
    exact integral_mul_shiftSpaceTimeFn ht₀ φ₁ φ₂

/-- Monotonicity of `lineWalshPredictableSubspace` in the time horizon $T$. -/
theorem lineWalshPredictableSubspace_mono (μ : Measure Ω) (ℱ : Filtration ℝ mΩ) {S T : ℝ}
    (hST : S ≤ T) : lineWalshPredictableSubspace μ ℱ S ≤ lineWalshPredictableSubspace μ ℱ T := by
  rw [lineWalshPredictableSubspace_def, lineWalshPredictableSubspace_def]
  refine Submodule.topologicalClosure_mono (Submodule.span_mono ?_)
  rintro u (⟨ψ, hψ, h_lp, hsupp, rfl⟩ | ⟨a, b, φ, Y, h_lp, ha, hab, hbS, hφ, hYm, hYinf, rfl⟩)
  · exact Or.inl ⟨ψ, hψ, h_lp, fun z hz ↦ hsupp z fun h ↦ hz ⟨h.1, h.2.trans hST⟩, rfl⟩
  · exact Or.inr ⟨a, b, φ, Y, h_lp, ha, hab, hbS.trans hST, hφ, hYm, hYinf, rfl⟩

/-- Monotonicity of `IsLinePredictableWalshIntegrand` in the time horizon $T$. -/
theorem IsLinePredictableWalshIntegrand.mono {μ : Measure Ω} {ℱ : Filtration ℝ mΩ} {S T : ℝ}
    (hST : S ≤ T) {H : ℝ × ℝ → Ω → ℝ} (hH : IsLinePredictableWalshIntegrand μ ℱ S H) :
    IsLinePredictableWalshIntegrand μ ℱ T H :=
  ⟨hH.memLp, lineWalshPredictableSubspace_mono μ ℱ hST hH.choose_spec⟩

/-- Shifting a predictable Walsh integrand on $(0, S]$ for $\mathcal{F}^{(t_0)}$ forward by
$t_0 \ge 0$ yields a predictable Walsh integrand on $(0, T]$ for $\mathcal{F}$ whenever
$t_0 + S \le T$. -/
theorem isLinePredictableWalshIntegrand_shift {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℝ mΩ} {t₀ S T : ℝ} (ht₀ : 0 ≤ t₀) (hST : t₀ + S ≤ T)
    {H : ℝ × ℝ → Ω → ℝ}
    (hH : IsLinePredictableWalshIntegrand μ (shiftFiltration ℱ t₀) S H) :
    IsLinePredictableWalshIntegrand μ ℱ T (shiftWalshIntegrand t₀ H) := by
  let ν := posHalfLineSpaceTimeMeasure
  have hqmp : QuasiMeasurePreserving
      (Prod.map (fun z : ℝ × ℝ ↦ (z.1 - t₀, z.2)) (id : Ω → Ω))
      ((ν.prod μ).restrict {p : (ℝ × ℝ) × Ω | t₀ < p.1.1}) (ν.prod μ) :=
    ⟨by fun_prop, by rw [measure_map_sub_fst_posHalfLine_prod ht₀]⟩
  have hpull_ae : ∀ {P : (ℝ × ℝ) × Ω → Prop}, (∀ᵐ p ∂(ν.prod μ), P p) →
      ∀ᵐ p ∂(ν.prod μ), t₀ < p.1.1 → P ((p.1.1 - t₀, p.1.2), p.2) := fun hP ↦ by
    have hres := hqmp.ae hP
    have hm : MeasurableSet {p : (ℝ × ℝ) × Ω | t₀ < p.1.1} :=
      measurableSet_lt measurable_const (measurable_fst.comp measurable_fst)
    rw [ae_restrict_iff' hm] at hres
    exact hres
  -- Build the continuous linear shift isometry U : L²(ν × μ) → L²(ν × μ)
  have hU_lp : ∀ v : Lp ℝ 2 (ν.prod μ),
      MemLp (Function.uncurry (shiftWalshIntegrand t₀ (Function.curry (v : (ℝ × ℝ) × Ω → ℝ))))
        2 (ν.prod μ) := fun v ↦
    (memLp_shiftWalshIntegrand_iff ht₀).mpr (Lp.memLp v)
  let Ufun : Lp ℝ 2 (ν.prod μ) → Lp ℝ 2 (ν.prod μ) := fun v ↦ (hU_lp v).toLp _
  have hU_coe : ∀ v : Lp ℝ 2 (ν.prod μ), ∀ᵐ p ∂(ν.prod μ),
      (Ufun v : (ℝ × ℝ) × Ω → ℝ) p = if t₀ < p.1.1 then v ((p.1.1 - t₀, p.1.2), p.2) else 0 :=
    fun v ↦ (hU_lp v).coeFn_toLp
  have hU_add : ∀ u v : Lp ℝ 2 (ν.prod μ), Ufun (u + v) = Ufun u + Ufun v := fun u v ↦ by
    refine Lp.ext ?_
    filter_upwards [hU_coe (u + v), hU_coe u, hU_coe v, Lp.coeFn_add (Ufun u) (Ufun v),
      hpull_ae (Lp.coeFn_add u v)] with p h1 h2 h3 h4 ha
    rw [h1, h4, Pi.add_apply, h2, h3]
    by_cases hp : t₀ < p.1.1
    · rw [ite_eq_left hp, ite_eq_left hp, ite_eq_left hp, ha hp]; rfl
    · simp [hp]
  have hU_smul : ∀ (c : ℝ) (u : Lp ℝ 2 (ν.prod μ)), Ufun (c • u) = c • Ufun u := fun c u ↦ by
    refine Lp.ext ?_
    filter_upwards [hU_coe (c • u), hU_coe u, Lp.coeFn_smul c (Ufun u),
      hpull_ae (Lp.coeFn_smul c u)] with p h1 h2 h3 hs
    rw [h1, h3, Pi.smul_apply, h2, smul_eq_mul]
    by_cases hp : t₀ < p.1.1
    · rw [ite_eq_left hp, ite_eq_left hp, hs hp]; rfl
    · simp [hp]
  have hU_norm : ∀ u : Lp ℝ 2 (ν.prod μ), ‖Ufun u‖ = ‖u‖ := fun u ↦ by
    dsimp only [Ufun]
    rw [Lp.norm_toLp,
      eLpNorm_shiftWalshIntegrand (H := Function.curry (u : (ℝ × ℝ) × Ω → ℝ)) ht₀ 2
        (Lp.memLp u).aestronglyMeasurable,
      Function.uncurry_curry, Lp.norm_def]
  let U : Lp ℝ 2 (ν.prod μ) →ₗᵢ[ℝ] Lp ℝ 2 (ν.prod μ) :=
    { toFun := Ufun
      map_add' := hU_add
      map_smul' := hU_smul
      norm_map' := hU_norm }
  have hU_apply : ∀ v : Lp ℝ 2 (ν.prod μ), U v = Ufun v := fun _ ↦ rfl
  -- Preimage of P_T under U is a closed submodule containing all generators of P^{shift}_S
  let K : Submodule ℝ (Lp ℝ 2 (ν.prod μ)) :=
    (lineWalshPredictableSubspace μ ℱ T).comap U.toLinearMap
  have hK_closed : IsClosed (K : Set (Lp ℝ 2 (ν.prod μ))) :=
    (isClosed_lineWalshPredictableSubspace μ ℱ T).preimage U.continuous
  have hgen :
      {v : Lp ℝ 2 (ν.prod μ) |
        (∃ (ψ : ℝ × ℝ → ℝ) (_ : MemLp ψ 2 ν)
          (h_lp : MemLp (fun p : (ℝ × ℝ) × Ω ↦ ψ p.1) 2 (ν.prod μ)),
          (∀ z : ℝ × ℝ, z.1 ∉ Ioc 0 S → ψ z = 0) ∧ v = h_lp.toLp _) ∨
        ∃ (a b : ℝ) (φ : ℝ → ℝ) (Y : Ω → ℝ)
          (h_lp : MemLp (fun p : (ℝ × ℝ) × Ω ↦
            if a < p.1.1 ∧ p.1.1 ≤ b then φ p.1.2 * Y p.2 else 0) 2 (ν.prod μ)),
          0 ≤ a ∧ a ≤ b ∧ b ≤ S ∧ MemLp φ 2 (volume : Measure ℝ) ∧
            Measurable[(shiftFiltration ℱ t₀) a] Y ∧ MemLp Y ⊤ μ ∧ v = h_lp.toLp _} ⊆
      (K : Set (Lp ℝ 2 (ν.prod μ))) := by
    rintro v (⟨ψ, hψ, h_lp, hsupp, rfl⟩ | ⟨a, b, φ, Y, h_lp, ha, hab, hbS, hφ, hYm, hYinf, rfl⟩)
    · have hψs_lp : MemLp (shiftSpaceTimeFn t₀ ψ) 2 ν := (memLp_shiftSpaceTimeFn_iff ht₀).mpr hψ
      have hψs_supp : ∀ z : ℝ × ℝ, z.1 ∉ Ioc 0 T → shiftSpaceTimeFn t₀ ψ z = 0 := fun z hz ↦ by
        dsimp only [shiftSpaceTimeFn]
        by_cases hgt : t₀ < z.1
        · rw [ite_eq_left hgt]
          exact hsupp (z.1 - t₀, z.2) fun h ↦ hz ⟨lt_of_le_of_lt ht₀ hgt, by linarith [h.2]⟩
        · exact ite_eq_right hgt
      have hpred := isLinePredictableWalshIntegrand_of_det (μ := μ) (ℱ := ℱ) hψs_lp hψs_supp
      change U (h_lp.toLp _) ∈ lineWalshPredictableSubspace μ ℱ T
      have hUeq : U (h_lp.toLp _) = hpred.memLp.toLp _ := by
        rw [hU_apply]; refine Lp.ext ?_
        filter_upwards [hU_coe (h_lp.toLp _), hpred.memLp.coeFn_toLp,
          hpull_ae h_lp.coeFn_toLp] with p h1 h2 h3
        rw [h1, h2]
        by_cases hp : t₀ < p.1.1
        · rw [ite_eq_left hp, h3 hp]; simp [Function.uncurry, shiftSpaceTimeFn, hp]
        · simp [Function.uncurry, shiftSpaceTimeFn, hp]
      rw [hUeq]; exact hpred.choose_spec
    · have hYm' : Measurable[ℱ (a + t₀)] Y := hYm
      have hpred := isLinePredictableWalshIntegrand_of_rect (μ := μ) (ℱ := ℱ) (T := T)
        (a := a + t₀) (b := b + t₀) (by linarith) (by linarith) (by linarith) hφ hYm' hYinf
      change U (h_lp.toLp _) ∈ lineWalshPredictableSubspace μ ℱ T
      have hUeq : U (h_lp.toLp _) = hpred.memLp.toLp _ := by
        rw [hU_apply]; refine Lp.ext ?_
        filter_upwards [hU_coe (h_lp.toLp _), hpred.memLp.coeFn_toLp,
          hpull_ae h_lp.coeFn_toLp] with p h1 h2 h3
        rw [h1, h2]
        dsimp only [Function.uncurry]
        by_cases hp : t₀ < p.1.1
        · rw [ite_eq_left hp, h3 hp]
          have hiff : (a < p.1.1 - t₀ ∧ p.1.1 - t₀ ≤ b) ↔ (a + t₀ < p.1.1 ∧ p.1.1 ≤ b + t₀) :=
            ⟨fun h ↦ ⟨by linarith, by linarith⟩, fun h ↦ ⟨by linarith, by linarith⟩⟩
          by_cases hcond : a < p.1.1 - t₀ ∧ p.1.1 - t₀ ≤ b
          · rw [ite_eq_left hcond, ite_eq_left (hiff.mp hcond)]
          · rw [ite_eq_right hcond, ite_eq_right (fun h ↦ hcond (hiff.mpr h))]
        · have hnot : ¬ (a + t₀ < p.1.1 ∧ p.1.1 ≤ b + t₀) := fun h ↦ hp (by linarith)
          rw [ite_eq_right hp, ite_eq_right hnot]
      rw [hUeq]; exact hpred.choose_spec
  have hsub : lineWalshPredictableSubspace μ (shiftFiltration ℱ t₀) S ≤ K := by
    rw [lineWalshPredictableSubspace_def]
    exact Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr hgen) hK_closed
  rcases hH with ⟨hH_lp, hH_mem⟩
  have hshift_lp := (memLp_shiftWalshIntegrand_iff ht₀).mpr hH_lp
  have hU_mem : U (hH_lp.toLp (Function.uncurry H)) ∈ lineWalshPredictableSubspace μ ℱ T :=
    hsub hH_mem
  have hU_eq : U (hH_lp.toLp (Function.uncurry H)) =
      hshift_lp.toLp (Function.uncurry (shiftWalshIntegrand t₀ H)) := by
    rw [hU_apply]; refine Lp.ext ?_
    filter_upwards [hU_coe (hH_lp.toLp _), hshift_lp.coeFn_toLp,
      hpull_ae hH_lp.coeFn_toLp] with p h1 h2 h3
    rw [h1, h2]
    by_cases hp : t₀ < p.1.1
    · rw [ite_eq_left hp, h3 hp]; simp [Function.uncurry, shiftWalshIntegrand, hp]
    · simp [Function.uncurry, shiftWalshIntegrand, hp]
  rw [hU_eq] at hU_mem
  exact ⟨hshift_lp, hU_mem⟩

/-- **Time-shift theorem for adapted Walsh integrals**: shifting a Walsh integral `J` on $(0, T]$
forward by $t_0 \ge 0$ yields a Walsh integral `shiftWalshIntegral t₀ J` on $(0, S]$ for the
shifted filtration `shiftFiltration ℱ t₀` whenever $t_0 + S \le T$. -/
theorem IsLineWalshIntegralFor.shift {μ : Measure Ω} {ℱ : Filtration ℝ mΩ} {T : ℝ}
    {W : (ℝ × ℝ → ℝ) → Ω → ℝ} {J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ}
    (hJ : IsLineWalshIntegralFor μ ℱ T W J) {t₀ S : ℝ} (ht₀ : 0 ≤ t₀) (hST : t₀ + S ≤ T) :
    IsLineWalshIntegralFor μ (shiftFiltration ℱ t₀) S
      (shiftWhiteNoise t₀ W) (shiftWalshIntegral t₀ J) := by
  have : IsProbabilityMeasure μ := hJ.whiteNoise.isProbabilityMeasure
  refine
    { whiteNoise := hJ.whiteNoise.shift ht₀
      causal_past := fun t ht ψ hψ hsupp ↦ ?_
      indep_future := fun t ht ψ hψ hsupp A hA ↦ ?_
      det_eq := fun ψ hψ hsupp ↦ ?_
      rect_eq := fun a b ha hab hbS φ hφ Y hYm hYinf ↦ ?_
      map_add := fun H₁ H₂ h₁ h₂ ↦ ?_
      map_smul := fun c H hH ↦ ?_
      isometry := fun H hH ↦ ?_ }
  · refine hJ.causal_past (t + t₀) (by linarith) (shiftSpaceTimeFn t₀ ψ)
      ((memLp_shiftSpaceTimeFn_iff ht₀).mpr hψ) fun z hz ↦ ?_
    dsimp only [shiftSpaceTimeFn]
    by_cases hgt : t₀ < z.1
    · rw [ite_eq_left hgt]; exact hsupp (z.1 - t₀, z.2) (by linarith)
    · exact ite_eq_right hgt
  · refine hJ.indep_future (t + t₀) (by linarith) (shiftSpaceTimeFn t₀ ψ)
      ((memLp_shiftSpaceTimeFn_iff ht₀).mpr hψ) (fun z hz ↦ ?_) A hA
    dsimp only [shiftSpaceTimeFn]
    by_cases hgt : t₀ < z.1
    · rw [ite_eq_left hgt]; exact hsupp (z.1 - t₀, z.2) (by linarith)
    · exact ite_eq_right hgt
  · dsimp only [shiftWalshIntegral, shiftWhiteNoise]
    have heq : shiftWalshIntegrand t₀ (fun z (_ : Ω) ↦ ψ z) =
        fun z _ ↦ shiftSpaceTimeFn t₀ ψ z := by
      ext z om; by_cases h : t₀ < z.1 <;> simp [shiftWalshIntegrand, shiftSpaceTimeFn, h]
    rw [heq]
    exact hJ.det_eq (shiftSpaceTimeFn t₀ ψ) ((memLp_shiftSpaceTimeFn_iff ht₀).mpr hψ)
      fun z hz ↦ by
        dsimp only [shiftSpaceTimeFn]
        by_cases hgt : t₀ < z.1
        · rw [ite_eq_left hgt]
          exact hsupp (z.1 - t₀, z.2) fun h ↦ hz ⟨lt_of_le_of_lt ht₀ hgt, by linarith [h.2]⟩
        · exact ite_eq_right hgt
  · dsimp only [shiftWalshIntegral, shiftWhiteNoise]
    have hrect_eq : shiftWalshIntegrand t₀
          (fun z om ↦ if a < z.1 ∧ z.1 ≤ b then φ z.2 * Y om else 0) =
        fun z om ↦ if a + t₀ < z.1 ∧ z.1 ≤ b + t₀ then φ z.2 * Y om else 0 := by
      ext z om; dsimp only [shiftWalshIntegrand]
      by_cases hp : t₀ < z.1
      · rw [ite_eq_left hp]
        have hiff : (a < z.1 - t₀ ∧ z.1 - t₀ ≤ b) ↔ (a + t₀ < z.1 ∧ z.1 ≤ b + t₀) :=
          ⟨fun h ↦ ⟨by linarith, by linarith⟩, fun h ↦ ⟨by linarith, by linarith⟩⟩
        by_cases h : a < z.1 - t₀ ∧ z.1 - t₀ ≤ b
        · rw [ite_eq_left h, ite_eq_left (hiff.mp h)]
        · rw [ite_eq_right h, ite_eq_right (fun h' ↦ h (hiff.mpr h'))]
      · have hnot : ¬ (a + t₀ < z.1 ∧ z.1 ≤ b + t₀) := fun h ↦ hp (by linarith)
        rw [ite_eq_right hp, ite_eq_right hnot]
    have hfn_eq : shiftSpaceTimeFn t₀ (fun z ↦ if a < z.1 ∧ z.1 ≤ b then φ z.2 else 0) =
        fun z ↦ if a + t₀ < z.1 ∧ z.1 ≤ b + t₀ then φ z.2 else 0 := by
      ext z; dsimp only [shiftSpaceTimeFn]
      by_cases hp : t₀ < z.1
      · rw [ite_eq_left hp]
        have hiff : (a < z.1 - t₀ ∧ z.1 - t₀ ≤ b) ↔ (a + t₀ < z.1 ∧ z.1 ≤ b + t₀) :=
          ⟨fun h ↦ ⟨by linarith, by linarith⟩, fun h ↦ ⟨by linarith, by linarith⟩⟩
        by_cases h : a < z.1 - t₀ ∧ z.1 - t₀ ≤ b
        · rw [ite_eq_left h, ite_eq_left (hiff.mp h)]
        · rw [ite_eq_right h, ite_eq_right (fun h' ↦ h (hiff.mpr h'))]
      · have hnot : ¬ (a + t₀ < z.1 ∧ z.1 ≤ b + t₀) := fun h ↦ hp (by linarith)
        rw [ite_eq_right hp, ite_eq_right hnot]
    rw [hrect_eq, hfn_eq]
    exact hJ.rect_eq (a + t₀) (b + t₀) (by linarith) (by linarith) (by linarith) φ hφ Y hYm hYinf
  · dsimp only [shiftWalshIntegral]
    rw [shiftWalshIntegrand_add]
    exact hJ.map_add _ _ (isLinePredictableWalshIntegrand_shift ht₀ hST h₁)
      (isLinePredictableWalshIntegrand_shift ht₀ hST h₂)
  · dsimp only [shiftWalshIntegral]
    rw [shiftWalshIntegrand_smul]
    exact hJ.map_smul c _ (isLinePredictableWalshIntegrand_shift ht₀ hST hH)
  · dsimp only [shiftWalshIntegral]
    have hisom := hJ.isometry _ (isLinePredictableWalshIntegrand_shift ht₀ hST hH)
    refine ⟨hisom.1, hisom.2.1, hisom.2.2.trans (integral_sq_shiftWalshIntegrand ht₀ hH.memLp)⟩

/-- Convenience specialization of `IsLineWalshIntegralFor.shift` to horizon $T - t_0$. -/
theorem IsLineWalshIntegralFor.shift_sub {μ : Measure Ω} {ℱ : Filtration ℝ mΩ} {T : ℝ}
    {W : (ℝ × ℝ → ℝ) → Ω → ℝ} {J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ}
    (hJ : IsLineWalshIntegralFor μ ℱ T W J) {t₀ : ℝ} (ht₀ : 0 ≤ t₀) :
    IsLineWalshIntegralFor μ (shiftFiltration ℱ t₀) (T - t₀)
      (shiftWhiteNoise t₀ W) (shiftWalshIntegral t₀ J) :=
  hJ.shift ht₀ (by linarith)

end TimeShift

end ProbabilityTheory
