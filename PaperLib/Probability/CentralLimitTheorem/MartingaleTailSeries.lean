module

public import Mathlib.Probability.Process.Adapted

import PaperLib.Probability.CentralLimitTheorem.MartingaleDifference
import PaperLib.Probability.Martingale.ConvexComposition
import PaperLib.Probability.Martingale.VanRyzin
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-!
# Crimaldi's Adapted Tail-Series Convergence Lemma

Given an $(\mathcal{F}_n)$-adapted $L^2$ process $(X_n)_{n \ge 0}$ on a probability space
$(\Omega, P)$ satisfying the weighted second-moment condition
$\sum_{n=0}^\infty (n + 1)^{-2} \mathbb{E}[X_n^2] < \infty$ and almost sure convergence of the
one-step conditional expectations $P[X_{n+1} \mid \mathcal{F}_n] \to X_\infty$, the scaled
tail series $n \sum_{k=0}^\infty X_{n+k} / (n + k + 1)^2$ converges almost surely to $X_\infty$
(Crimaldi 2009, Lemma A.2). This provides the key bridge from conditional variance limits to
pathwise tail quadratic variation limits in martingale central limit theorems.

## Main declarations

* `ProbabilityTheory.summable_one_div_add_sq`,
  `ProbabilityTheory.tendsto_mul_tsum_one_div_add_sq`: deterministic summability and exact scaling
  limit $n \sum_{k=0}^\infty ((n + k + 1)^2)^{-1} \to 1$.
* `ProbabilityTheory.ae_tendsto_mul_tsum_tail_sq_div_one_based`: Crimaldi's tail-series lemma with
  factor $n$ and denominator $(n + k + 1)^2$.
* `ProbabilityTheory.ae_tendsto_mul_tsum_tail_sq_div`: Crimaldi's tail-series lemma with factor
  $n + 1$ and denominator $(n + k + 1)^2$.
* `ProbabilityTheory.ae_tendsto_mul_tsum_tail_sq_div_nat`: 1-based index corollary
  $n \sum_{k=0}^\infty X_{n+k} / (n + k)^2 \to X_\infty$ almost surely.

## References

* Nina Gantert, Fabian Michel, Guilherme Reis, *Interacting Edge-Reinforced Random Walks*,
  arXiv:2311.08796 (2023) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

private lemma tendsto_succ_div_nat :
    Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) / (n : ℝ)) atTop (𝓝 1) := by
  have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) + (n : ℝ)⁻¹) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
  refine h1.congr' ((eventually_ge_atTop 1).mono fun n hn ↦ ?_)
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hn0]

private lemma tendsto_nat_div_succ :
    Tendsto (fun n : ℕ ↦ (n : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 1) := by
  have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) - ((n : ℝ) + 1)⁻¹) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
  refine h1.congr fun n ↦ ?_
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hn1]; ring

section TailSeriesLemma

/-- For every $a > 0$, the shifted inverse-square series $\sum_{k=0}^\infty (a + k)^{-2}$ is
summable. -/
theorem summable_one_div_add_sq (a : ℝ) (ha : 0 < a) :
    Summable (fun k : ℕ ↦ 1 / (a + (k : ℝ)) ^ 2) := by
  rw [← summable_nat_add_iff 1]
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_)
    ((summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two))
  have hk1 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  simpa using one_div_le_one_div_of_le (sq_pos_of_pos hk1)
    (pow_le_pow_left₀ hk1.le (by push_cast; linarith) 2)

private lemma tsum_one_div_add_sq_bounds {N : ℕ} (hN : 1 ≤ N) :
    ((N : ℝ) + 1)⁻¹ ≤ ∑' k : ℕ, 1 / ((N : ℝ) + (k : ℝ) + 1) ^ 2 ∧
      ∑' k : ℕ, 1 / ((N : ℝ) + (k : ℝ) + 1) ^ 2 ≤ (N : ℝ)⁻¹ := by
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hsum : Summable (fun k : ℕ ↦ 1 / ((N : ℝ) + (k : ℝ) + 1) ^ 2) :=
    (summable_one_div_add_sq ((N : ℝ) + 1) (by positivity)).congr fun _ ↦ by ring
  have htel_sum (c : ℝ) (hc : 0 < (N : ℝ) + c) :
      HasSum (fun k : ℕ ↦ ((N : ℝ) + (k : ℝ) + c)⁻¹ - ((N : ℝ) + (k : ℝ) + c + 1)⁻¹)
        ((N : ℝ) + c)⁻¹ := by
    refine (hasSum_iff_tendsto_nat_of_nonneg (fun k ↦ sub_nonneg.mpr
      (inv_anti₀ (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by linarith))) _).mpr ?_
    have htel (m : ℕ) : ∑ k ∈ Finset.range m,
        (((N : ℝ) + (k : ℝ) + c)⁻¹ - ((N : ℝ) + (k : ℝ) + c + 1)⁻¹) =
        ((N : ℝ) + c)⁻¹ - ((N : ℝ) + (m : ℝ) + c)⁻¹ := by
      convert Finset.sum_range_sub' (fun k : ℕ ↦ ((N : ℝ) + (k : ℝ) + c)⁻¹) m using 2 <;>
        (push_cast; ring)
    simp_rw [htel]
    simpa using (tendsto_const_nhds (x := ((N : ℝ) + c)⁻¹)).sub <| tendsto_inv_atTop_zero.comp <|
      ((tendsto_const_nhds (x := (N : ℝ))).add_atTop tendsto_natCast_atTop_atTop).atTop_add
        tendsto_const_nhds
  have hlow := htel_sum 1 (by positivity)
  have hhigh := htel_sum 0 (by simpa using hN0)
  refine ⟨?_, ?_⟩
  · rw [← hlow.tsum_eq]; refine hlow.summable.tsum_le_tsum (fun k ↦ ?_) hsum
    have hk1 : (0 : ℝ) < (N : ℝ) + (k : ℝ) + 1 := by positivity
    have hk2 : (0 : ℝ) < (N : ℝ) + (k : ℝ) + 1 + 1 := by positivity
    rw [inv_sub_inv hk1.ne' hk2.ne', show (N : ℝ) + k + 1 + 1 - ((N : ℝ) + k + 1) = 1 by ring]
    exact one_div_le_one_div_of_le (sq_pos_of_pos hk1) (by nlinarith)
  · rw [show (N : ℝ)⁻¹ = ((N : ℝ) + 0)⁻¹ by simp, ← hhigh.tsum_eq]
    refine hsum.tsum_le_tsum (fun k ↦ ?_) hhigh.summable
    have hk0 : (0 : ℝ) < (N : ℝ) + (k : ℝ) + 0 := by positivity
    have hk1 : (0 : ℝ) < (N : ℝ) + (k : ℝ) + 0 + 1 := by positivity
    rw [inv_sub_inv hk0.ne' hk1.ne', show (N : ℝ) + k + 0 + 1 - ((N : ℝ) + k + 0) = 1 by ring]
    exact one_div_le_one_div_of_le (mul_pos hk0 hk1) (by nlinarith)

/-- The scaled inverse-square tail sum $n \sum_{k=0}^\infty (n + k + 1)^{-2}$ converges to $1$ as
$n \to \infty$. -/
theorem tendsto_mul_tsum_one_div_add_sq :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * ∑' k : ℕ, 1 / ((n : ℝ) + (k : ℝ) + 1) ^ 2) atTop (𝓝 1) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (tendsto_nat_div_succ.congr fun _ ↦ div_eq_mul_inv _ _)
    (tendsto_const_nhds.congr' ((eventually_ge_atTop 1).mono fun n hn ↦ by
      simp [Nat.cast_ne_zero.mpr (by omega : n ≠ 0)]))
    ((eventually_ge_atTop 1).mono fun n hn ↦
      mul_le_mul_of_nonneg_left (tsum_one_div_add_sq_bounds hn).1 (Nat.cast_nonneg n))
    ((eventually_ge_atTop 1).mono fun n hn ↦
      mul_le_mul_of_nonneg_left (tsum_one_div_add_sq_bounds hn).2 (Nat.cast_nonneg n))

private lemma abel_tail_sum_bound {a b R : ℕ → ℝ} (ha_nn : ∀ k, 0 ≤ a k)
    (ha_anti : Antitone a) (hR : ∀ k, R k - R (k + 1) = b k)
    (hsum : Summable (fun k ↦ a k * b k)) {ε : ℝ} (hR_bd : ∀ k, |R k| ≤ ε) :
    |∑' k : ℕ, a k * b k| ≤ 2 * a 0 * ε := by
  have hpart (m : ℕ) : ∑ k ∈ Finset.range m, a k * b k =
      a 0 * R 0 - a m * R m + ∑ k ∈ Finset.range m, (a (k + 1) - a k) * R (k + 1) := by
    induction m with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, Finset.sum_range_succ, ih, ← hR m]; ring
  refine le_of_tendsto hsum.hasSum.tendsto_sum_nat.abs (.of_forall fun m ↦ ?_)
  rw [hpart m]
  have h1 : |a 0 * R 0| ≤ a 0 * ε := by
    rw [abs_mul, abs_of_nonneg (ha_nn 0)]; exact mul_le_mul_of_nonneg_left (hR_bd 0) (ha_nn 0)
  have h2 : |a m * R m| ≤ a m * ε := by
    rw [abs_mul, abs_of_nonneg (ha_nn m)]; exact mul_le_mul_of_nonneg_left (hR_bd m) (ha_nn m)
  have h3 : |∑ k ∈ Finset.range m, (a (k + 1) - a k) * R (k + 1)| ≤ (a 0 - a m) * ε :=
    (Finset.abs_sum_le_sum_abs _ _).trans <|
      (Finset.sum_le_sum (g := fun k ↦ (a k - a (k + 1)) * ε) fun k _ ↦ by
        have hanti := ha_anti (Nat.le_succ k)
        rw [abs_mul, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hanti)]
        exact mul_le_mul_of_nonneg_left (hR_bd (k + 1)) (sub_nonneg.mpr hanti)).trans_eq <| by
          rw [← Finset.sum_mul, Finset.sum_range_sub' a m]
  linarith [abs_add_le (a 0 * R 0 - a m * R m)
    (∑ k ∈ Finset.range m, (a (k + 1) - a k) * R (k + 1)), abs_sub (a 0 * R 0) (a m * R m)]

private lemma deterministic_tail_series_tendsto {x y R_seq : ℕ → ℝ} {L : ℝ}
    (hx_sum : Summable (fun k : ℕ ↦ |x k| / ((k : ℝ) + 1) ^ 2))
    (hd_abs_sum : Summable (fun k : ℕ ↦ |x (k + 1) - y k| / ((k : ℝ) + 2) ^ 2))
    (hR_diff : ∀ k, R_seq k - R_seq (k + 1) = (x (k + 1) - y k) / ((k : ℝ) + 2))
    (hR_lim : Tendsto R_seq atTop (𝓝 0)) (hy_lim : Tendsto y atTop (𝓝 L)) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * ∑' k : ℕ, x (n + k) / ((n : ℝ) + (k : ℝ) + 1) ^ 2)
      atTop (𝓝 L) := by
  have hx_shift (n : ℕ) : Summable (fun k : ℕ ↦ x (n + k) / ((n : ℝ) + (k : ℝ) + 1) ^ 2) :=
    Summable.of_norm <| ((summable_nat_add_iff n).mpr hx_sum).congr fun k ↦ by
      rw [Real.norm_eq_abs, abs_div, Nat.add_comm k n, Nat.cast_add,
        abs_of_nonneg (sq_nonneg ((n : ℝ) + (k : ℝ) + 1))]
  have hd_shift (n : ℕ) :
      Summable (fun k : ℕ ↦ (x (n + k + 1) - y (n + k)) / ((n : ℝ) + (k : ℝ) + 2) ^ 2) :=
    Summable.of_norm <| ((summable_nat_add_iff n).mpr hd_abs_sum).congr fun k ↦ by
      rw [Real.norm_eq_abs, abs_div, Nat.add_comm k n, Nat.cast_add,
        abs_of_nonneg (sq_nonneg ((n : ℝ) + (k : ℝ) + 2))]
  have hy_shift (n : ℕ) : Summable (fun k : ℕ ↦ y (n + k) / ((n : ℝ) + (k : ℝ) + 2) ^ 2) :=
    ((show Summable (fun k : ℕ ↦ x (n + k + 1) / ((n : ℝ) + (k : ℝ) + 2) ^ 2) from
      (hx_shift (n + 1)).congr fun k ↦ by
        rw [show n + 1 + k = n + k + 1 by omega]; push_cast; ring).sub (hd_shift n)).congr
      fun _ ↦ by ring
  have hsplit (n : ℕ) : (n : ℝ) * ∑' k : ℕ, x (n + k) / ((n : ℝ) + (k : ℝ) + 1) ^ 2 =
      (n : ℝ) * (x n / ((n : ℝ) + 1) ^ 2) +
        (n : ℝ) * ∑' k : ℕ, (x (n + k + 1) - y (n + k)) / ((n : ℝ) + (k : ℝ) + 2) ^ 2 +
        (n : ℝ) * ∑' k : ℕ, y (n + k) / ((n : ℝ) + (k : ℝ) + 2) ^ 2 := by
    rw [← Summable.sum_add_tsum_nat_add 1 (hx_shift n), Finset.sum_range_one]
    have hshift : (∑' k : ℕ, x (n + (k + 1)) / ((n : ℝ) + ((k + 1 : ℕ) : ℝ) + 1) ^ 2) =
        (∑' k : ℕ, (x (n + k + 1) - y (n + k)) / ((n : ℝ) + (k : ℝ) + 2) ^ 2) +
          ∑' k : ℕ, y (n + k) / ((n : ℝ) + (k : ℝ) + 2) ^ 2 := by
      rw [← (hd_shift n).tsum_add (hy_shift n)]
      exact tsum_congr fun k ↦ by rw [show n + (k + 1) = n + k + 1 by omega, Nat.cast_add_one]; ring
    rw [Nat.cast_zero, add_zero, hshift]; ring
  have hterm1 : Tendsto (fun n : ℕ ↦ (n : ℝ) * (x n / ((n : ℝ) + 1) ^ 2)) atTop (𝓝 0) := by
    have hdiff := hR_lim.sub (hR_lim.comp (tendsto_add_atTop_nat 1)); rw [sub_self] at hdiff
    have hy_div : Tendsto (fun m : ℕ ↦ y m / ((m : ℝ) + 2)) atTop (𝓝 0) := by
      simpa using hy_lim.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hsum0 : Tendsto (fun m : ℕ ↦ (R_seq m - R_seq (m + 1)) + y m / ((m : ℝ) + 2))
        atTop (𝓝 0) := by simpa using hdiff.add hy_div
    have hstep_lim : Tendsto (fun m : ℕ ↦ x (m + 1) / ((m : ℝ) + 2)) atTop (𝓝 0) :=
      hsum0.congr fun m ↦ by rw [hR_diff m]; ring
    have hratio : Tendsto (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ) / ((m : ℝ) + 2)) atTop (𝓝 1) :=
      (tendsto_nat_div_succ.comp (tendsto_add_atTop_nat 1)).congr fun _ ↦ by
        dsimp only [Function.comp_apply]; push_cast; ring
    have hprod := hratio.mul hstep_lim; rw [one_mul] at hprod
    refine (tendsto_add_atTop_iff_nat 1).mp (hprod.congr fun m ↦ ?_)
    have hm2 : (m : ℝ) + 2 ≠ 0 := by positivity
    push_cast; field_simp [hm2]; ring
  have hterm2 : Tendsto (fun n : ℕ ↦
      (n : ℝ) * ∑' k : ℕ, (x (n + k + 1) - y (n + k)) / ((n : ℝ) + (k : ℝ) + 2) ^ 2)
      atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hR_lim (ε / 4) (by positivity)
    refine ⟨N, fun n hn ↦ ?_⟩
    let a : ℕ → ℝ := fun k ↦ ((n : ℝ) + (k : ℝ) + 2)⁻¹
    let b : ℕ → ℝ := fun k ↦ (x (n + k + 1) - y (n + k)) / ((n : ℝ) + (k : ℝ) + 2)
    have hab (k : ℕ) : (x (n + k + 1) - y (n + k)) / ((n : ℝ) + (k : ℝ) + 2) ^ 2 = a k * b k := by
      dsimp only [a, b]; have hpos : (n : ℝ) + k + 2 ≠ 0 := by positivity
      field_simp [hpos]
    have habel := abel_tail_sum_bound (R := fun k ↦ R_seq (n + k))
      (fun _ ↦ inv_nonneg.mpr (by positivity))
      (fun _ _ _ ↦ inv_anti₀ (by positivity) (by gcongr))
      (fun k ↦ by dsimp only [b]; rw [show n + (k + 1) = n + k + 1 by omega, hR_diff, Nat.cast_add])
      ((hd_shift n).congr hab)
      (fun k ↦ by simpa [Real.dist_eq] using (hN (n + k) (hn.trans (Nat.le_add_right n k))).le)
    rw [Real.dist_eq, sub_zero, abs_mul, abs_of_nonneg (Nat.cast_nonneg n), tsum_congr hab]
    have hpos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have hfrac : (n : ℝ) * (2 * ((n : ℝ) + 2)⁻¹ * (ε / 4)) ≤ ε / 2 :=
      calc (n : ℝ) * (2 * ((n : ℝ) + 2)⁻¹ * (ε / 4))
          = (ε / 2) * ((n : ℝ) / ((n : ℝ) + 2)) := by ring
        _ ≤ (ε / 2) * 1 := mul_le_mul_of_nonneg_left ((div_le_one hpos).mpr (by linarith))
            (by positivity)
        _ = ε / 2 := mul_one _
    exact (mul_le_mul_of_nonneg_left (by simpa [a] using habel) (Nat.cast_nonneg n)).trans_lt
      (hfrac.trans_lt (half_lt_self hε))
  have hterm3 : Tendsto (fun n : ℕ ↦
      (n : ℝ) * ∑' k : ℕ, y (n + k) / ((n : ℝ) + (k : ℝ) + 2) ^ 2) atTop (𝓝 L) := by
    have hconst_sum (n : ℕ) (c : ℝ) : Summable (fun k : ℕ ↦ c / ((n : ℝ) + (k : ℝ) + 2) ^ 2) :=
      ((summable_one_div_add_sq ((n : ℝ) + 2) (by positivity)).mul_left c).congr fun _ ↦ by ring
    have hcoef : Tendsto
        (fun n : ℕ ↦ (n : ℝ) * ∑' k : ℕ, 1 / ((n : ℝ) + (k : ℝ) + 2) ^ 2) atTop (𝓝 1) := by
      have hprod := tendsto_nat_div_succ.mul
        (tendsto_mul_tsum_one_div_add_sq.comp (tendsto_add_atTop_nat 1))
      rw [one_mul] at hprod
      refine hprod.congr' ((eventually_ge_atTop 1).mono fun n _ ↦ ?_)
      have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
      dsimp only [Function.comp_apply]; push_cast
      rw [show (∑' k : ℕ, 1 / ((n : ℝ) + 1 + k + 1) ^ 2) =
        ∑' k : ℕ, 1 / ((n : ℝ) + k + 2) ^ 2 from tsum_congr fun _ ↦ by ring]
      field_simp [hn1]
    have hdiff : Tendsto (fun n : ℕ ↦
        (n : ℝ) * ∑' k : ℕ, (y (n + k) - L) / ((n : ℝ) + (k : ℝ) + 2) ^ 2) atTop (𝓝 0) := by
      rw [Metric.tendsto_atTop]; intro ε hε
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hy_lim (ε / 2) (half_pos hε)
      refine ⟨max N 1, fun n hn ↦ ?_⟩
      have hnN : N ≤ n := (le_max_left N 1).trans hn
      have hn1 : 1 ≤ n := (le_max_right N 1).trans hn
      rw [Real.dist_eq, sub_zero, abs_mul, abs_of_nonneg (Nat.cast_nonneg n)]
      have hsum_yL : Summable (fun k : ℕ ↦ (y (n + k) - L) / ((n : ℝ) + (k : ℝ) + 2) ^ 2) :=
        ((hy_shift n).sub (hconst_sum n L)).congr fun _ ↦ by ring
      have habs_le : |∑' k : ℕ, (y (n + k) - L) / ((n : ℝ) + (k : ℝ) + 2) ^ 2| ≤
          (ε / 2) * ∑' k : ℕ, 1 / ((n : ℝ) + (k : ℝ) + 2) ^ 2 := by
        rw [← Real.norm_eq_abs]
        refine ((norm_tsum_le_tsum_norm hsum_yL.norm).trans
          (hsum_yL.norm.tsum_le_tsum (fun k ↦ ?_) (hconst_sum n (ε / 2)))).trans_eq ?_
        · rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (sq_nonneg ((n : ℝ) + (k : ℝ) + 2))]
          have hk := hN (n + k) (hnN.trans (Nat.le_add_right n k)); rw [Real.dist_eq] at hk
          exact div_le_div_of_nonneg_right hk.le (sq_nonneg _)
        · simpa [div_eq_mul_inv] using
            (tsum_mul_left (f := fun k : ℕ ↦ (((n : ℝ) + (k : ℝ) + 2) ^ 2)⁻¹) (a := ε / 2))
      have hbound1 : (∑' k : ℕ, 1 / ((n : ℝ) + (k : ℝ) + 2) ^ 2) ≤ (n : ℝ)⁻¹ := by
        have hb := (tsum_one_div_add_sq_bounds (by omega : 1 ≤ n + 1)).2
        rw [show (∑' k : ℕ, 1 / (((n + 1 : ℕ) : ℝ) + k + 1) ^ 2) =
          ∑' k : ℕ, 1 / ((n : ℝ) + k + 2) ^ 2 from tsum_congr fun _ ↦ by push_cast; ring] at hb
        exact hb.trans (inv_anti₀ (Nat.cast_pos.mpr (by omega)) (by push_cast; linarith))
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      calc (n : ℝ) * |∑' k : ℕ, (y (n + k) - L) / ((n : ℝ) + (k : ℝ) + 2) ^ 2|
          ≤ (n : ℝ) * ((ε / 2) * (n : ℝ)⁻¹) := mul_le_mul_of_nonneg_left
            (habs_le.trans (mul_le_mul_of_nonneg_left hbound1 (by positivity))) (Nat.cast_nonneg n)
        _ = ε / 2 := by field_simp [hn0]
        _ < ε := half_lt_self hε
    simpa only [zero_add] using ((hdiff.add (by simpa only [one_mul] using hcoef.mul_const L)).congr
      fun n ↦ by
        rw [show (∑' k : ℕ, (y (n + k) - L) / ((n : ℝ) + k + 2) ^ 2) =
            (∑' k : ℕ, y (n + k) / ((n : ℝ) + k + 2) ^ 2) - ∑' k : ℕ, L / ((n : ℝ) + k + 2) ^ 2 by
          rw [← (hy_shift n).tsum_sub (hconst_sum n L)]; exact tsum_congr fun _ ↦ by ring,
          show (∑' k : ℕ, L / ((n : ℝ) + k + 2) ^ 2) =
            (∑' k : ℕ, 1 / ((n : ℝ) + k + 2) ^ 2) * L by
          simpa [div_eq_mul_inv, mul_comm L] using
            (tsum_mul_right (f := fun k : ℕ ↦ (((n : ℝ) + (k : ℝ) + 2) ^ 2)⁻¹) (a := L))]
        ring)
  have htot := (hterm1.add hterm2).add hterm3; rw [zero_add, zero_add] at htot
  exact htot.congr fun n ↦ (hsplit n).symm

/-- **Crimaldi's tail-series lemma** (1-indexed scaling form, Crimaldi 2009): let
$(\mathcal{F}_n)_{n \ge 0}$ be a filtration on a probability space $(\Omega, P)$, let $(X_n)$ be an
$(\mathcal{F}_n)$-adapted sequence in $L^2(P)$ with
$\sum_{n=0}^\infty (n + 1)^{-2} \mathbb{E}[X_n^2] < \infty$, and suppose
$P[X_{n+1} \mid \mathcal{F}_n] \to X_\infty$ almost surely. Then for $P$-almost every $\omega$, the
series $\sum_{k=0}^\infty X_{n+k}(\omega) / (n + k + 1)^2$ converges and
$$n \sum_{k=0}^\infty \frac{X_{n+k}(\omega)}{(n + k + 1)^2} \longrightarrow X_\infty(\omega)
  \qquad (n \to \infty).$$ -/
theorem ae_tendsto_mul_tsum_tail_sq_div_one_based {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {X : ℕ → Ω → ℝ} {Xlim : Ω → ℝ}
    (hX_adp : StronglyAdapted ℱ X) (hX_mem : ∀ n, MemLp (X n) 2 P)
    (hX_sum : Summable (fun n : ℕ ↦ (∫ ω, X n ω ^ 2 ∂P) / ((n : ℝ) + 1) ^ 2))
    (hX_cond : ∀ᵐ ω ∂P, Tendsto (fun n ↦ P[X (n + 1) | ℱ n] ω) atTop (𝓝 (Xlim ω))) :
    ∀ᵐ ω ∂P, (∀ n, Summable (fun k : ℕ ↦ X (n + k) ω / ((n : ℝ) + (k : ℝ) + 1) ^ 2)) ∧
      Tendsto (fun n : ℕ ↦ (n : ℝ) * ∑' k : ℕ, X (n + k) ω / ((n : ℝ) + (k : ℝ) + 1) ^ 2)
        atTop (𝓝 (Xlim ω)) := by
  have hinv_sq_sum : Summable (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1) ^ 2) :=
    ((summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)).congr
      fun _ ↦ by push_cast; ring
  have habs_helper {Z : ℕ → Ω → ℝ} {c : ℝ} (hZm : ∀ k, MemLp (Z k) 2 P)
      (hZs : Summable (fun k : ℕ ↦ (∫ ω, Z k ω ^ 2 ∂P) / ((k : ℝ) + c) ^ 2))
      (his : Summable (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + c) ^ 2)) :
      ∀ᵐ ω ∂P, Summable (fun k : ℕ ↦ |Z k ω| / ((k : ℝ) + c) ^ 2) := by
    refine ae_summable_of_summable_integral
      (fun k ↦ ((hZm k).integrable one_le_two).abs.div_const _)
      (fun _ ↦ .of_forall fun _ ↦ div_nonneg (abs_nonneg _) (sq_nonneg _)) <|
      Summable.of_nonneg_of_le
        (fun _ ↦ integral_nonneg fun _ ↦ div_nonneg (abs_nonneg _) (sq_nonneg _))
        (fun k ↦ ?_) (hZs.add his)
    refine (integral_mono (((hZm k).integrable one_le_two).abs.div_const _)
      (show Integrable (fun ω ↦ (Z k ω ^ 2 + 1) / ((k : ℝ) + c) ^ 2) P from
        ((hZm k).integrable_sq.add (integrable_const (1 : ℝ))).div_const _) fun ω ↦
      div_le_div_of_nonneg_right (by nlinarith [sq_abs (Z k ω), sq_nonneg (|Z k ω| - 1)])
        (sq_nonneg _)).trans_eq ?_
    rw [integral_div, integral_add (hZm k).integrable_sq (integrable_const (1 : ℝ)),
      integral_const, probReal_univ, one_smul, add_div]
  have hx_abs_sum := habs_helper hX_mem hX_sum hinv_sq_sum
  let y : ℕ → Ω → ℝ := fun k ω ↦ P[X (k + 1) | ℱ k] ω
  let d : ℕ → Ω → ℝ := fun k ω ↦ X (k + 1) ω - y k ω
  have hd_sm (k : ℕ) : StronglyMeasurable[ℱ (k + 1)] (d k) :=
    (hX_adp (k + 1)).sub (stronglyMeasurable_condExp.mono (ℱ.mono (Nat.le_succ k)))
  have hd_mem (k : ℕ) : MemLp (d k) 2 P :=
    (hX_mem (k + 1)).sub ((hX_mem (k + 1)).condExp one_le_two)
  have hd_cond (k : ℕ) : P[d k | ℱ k] =ᵐ[P] 0 :=
    (condExp_sub ((hX_mem (k + 1)).integrable one_le_two) integrable_condExp (ℱ k)).trans <|
      (condExp_condExp_of_le (le_refl (ℱ k)) (ℱ.le k) (f := X (k + 1))).mono fun _ hω ↦ by
        simp [hω]
  have hd_sq_le (k : ℕ) : ∫ ω, d k ω ^ 2 ∂P ≤ ∫ ω, X (k + 1) ω ^ 2 ∂P := by
    have hprod : Integrable (fun ω ↦ y k ω * X (k + 1) ω) P :=
      ((hX_mem (k + 1)).condExp one_le_two).integrable_mul (hX_mem (k + 1))
    have hpull : ∫ ω, y k ω * X (k + 1) ω ∂P = ∫ ω, y k ω ^ 2 ∂P := by
      rw [← integral_condExp (ℱ.le k)]
      exact (integral_congr_ae (condExp_mul_of_stronglyMeasurable_left (m := ℱ k)
        stronglyMeasurable_condExp hprod ((hX_mem (k + 1)).integrable one_le_two))).trans
        (integral_congr_ae (.of_forall fun _ ↦ by simp only [Pi.mul_apply, y]; ring))
    have h1 := (hX_mem (k + 1)).integrable_sq
    have h2 : Integrable (fun ω ↦ y k ω ^ 2) P :=
      ((hX_mem (k + 1)).condExp (m := ℱ k) one_le_two).integrable_sq
    have h12 : Integrable (fun ω ↦ X (k + 1) ω ^ 2 - 2 * (y k ω * X (k + 1) ω)) P :=
      h1.sub (hprod.const_mul 2)
    have hint_eq : ∫ ω, d k ω ^ 2 ∂P =
        (∫ ω, X (k + 1) ω ^ 2 ∂P - 2 * ∫ ω, y k ω * X (k + 1) ω ∂P) + ∫ ω, y k ω ^ 2 ∂P := by
      rw [integral_congr_ae (.of_forall fun ω ↦ show d k ω ^ 2 =
        (X (k + 1) ω ^ 2 - 2 * (y k ω * X (k + 1) ω)) + y k ω ^ 2 by dsimp only [d]; ring),
        integral_add h12 h2, integral_sub h1 (hprod.const_mul 2), integral_const_mul]
    linarith [hint_eq, hpull, integral_nonneg (μ := P) fun ω ↦ sq_nonneg (y k ω)]
  let ξ : ℕ → ℕ → Ω → ℝ := fun _ k ω ↦ d k ω / ((k : ℝ) + 2)
  have hdiv_eq (k : ℕ) : (fun ω ↦ d k ω / ((k : ℝ) + 2)) = fun ω ↦ ((k : ℝ) + 2)⁻¹ * d k ω := by
    ext ω; ring
  have hξ_mda : IsMartingaleDiffArray ξ (fun _ ↦ ℱ) id (fun _ ↦ P) :=
    isMartingaleDiffArray_iff.mpr fun _ k _ ↦ by
      dsimp only [ξ]
      refine ⟨by rw [hdiv_eq k]; exact (hd_sm k).const_mul _,
        by rw [hdiv_eq k]; exact (hd_mem k).const_mul _,
        ((hd_mem k).integrable one_le_two).div_const _, ?_⟩
      rw [show (fun ω ↦ d k ω / ((k : ℝ) + 2)) = ((k : ℝ) + 2)⁻¹ • d k by
        ext ω; simp [smul_eq_mul]; ring]
      filter_upwards [condExp_smul (μ := P) ((k : ℝ) + 2)⁻¹ (d k) (ℱ k), hd_cond k] with ω h1 h2
      simp [h1, h2]
  have hd_series_sum : Summable (fun k : ℕ ↦ (∫ ω, d k ω ^ 2 ∂P) / ((k : ℝ) + 2) ^ 2) :=
    Summable.of_nonneg_of_le
      (fun _ ↦ div_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) (sq_nonneg _))
      (fun k ↦ div_le_div_of_nonneg_right (hd_sq_le k) (sq_nonneg _))
      (((summable_nat_add_iff 1).mpr hX_sum).congr fun _ ↦ by push_cast; ring)
  have hd_abs_sum := habs_helper hd_mem hd_series_sum
    (((summable_nat_add_iff 1).mpr hinv_sq_sum).congr fun _ ↦ by push_cast; ring)
  let T : ℕ → Ω → ℝ := fun N ω ↦ ∑ k ∈ Finset.range N, d k ω / ((k : ℝ) + 2)
  have hT_mem2 (N : ℕ) : MemLp (T N) 2 P := by
    dsimp only [T]; induction Finset.range N using Finset.induction_on with
    | empty => simp
    | insert k s hk ih =>
      simp_rw [Finset.sum_insert hk]
      exact (by rw [hdiv_eq k]; exact (hd_mem k).const_mul _ : MemLp _ 2 P).add ih
  have hT_mart : Martingale T ℱ P :=
    martingale_of_condExp_sub_eq_zero_nat
      (fun N ↦ Finset.stronglyMeasurable_fun_sum _ fun k hk ↦ by
        rw [hdiv_eq k]
        exact ((hd_sm k).const_mul _).mono (ℱ.mono (Nat.succ_le_of_lt (Finset.mem_range.mp hk))))
      (fun N ↦ (hT_mem2 N).integrable one_le_two) (fun N ↦ by
        rw [show T (N + 1) - T N = ((N : ℝ) + 2)⁻¹ • d N by
          ext ω; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, T, Finset.sum_range_succ]
          ring]
        filter_upwards [condExp_smul (μ := P) ((N : ℝ) + 2)⁻¹ (d N) (ℱ N), hd_cond N] with ω h1 h2
        simp [h1, h2])
  have hT_bdd : ∀ N, eLpNorm (T N) 2 P ≤
      Real.toNNReal (Real.sqrt (∑' k : ℕ, (∫ ω, d k ω ^ 2 ∂P) / ((k : ℝ) + 2) ^ 2)) := fun N ↦ by
    have hsq_eq : ∫ ω, T N ω ^ 2 ∂P =
        ∑ k ∈ Finset.range N, (∫ ω, d k ω ^ 2 ∂P) / ((k : ℝ) + 2) ^ 2 := by
      have hid := hξ_mda.integral_sum_sq_eq N; dsimp only [ξ, id_eq] at hid; rw [hid]
      simp only [rowPredictableQuadVar_def]; rw [integral_finsetSum _ fun _ _ ↦ integrable_condExp]
      exact Finset.sum_congr rfl fun k _ ↦ by
        rw [integral_condExp (ℱ.le k)]; simp_rw [div_pow]; exact integral_div _ _
    have hsq_le := hsq_eq ▸ hd_series_sum.sum_le_tsum (Finset.range N)
      (fun _ _ ↦ div_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) (sq_nonneg _))
    rw [(hT_mem2 N).eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)]
    simp only [ENNReal.toReal_ofNat, Real.norm_eq_abs, Real.rpow_two, sq_abs]
    rw [← one_div, ← Real.sqrt_eq_rpow, ← Real.coe_toNNReal _ (Real.sqrt_nonneg _),
      ENNReal.ofReal_coe_nnreal, ENNReal.coe_le_coe]
    exact Real.toNNReal_le_toNNReal (Real.sqrt_le_sqrt hsq_le)
  filter_upwards [hx_abs_sum, hd_abs_sum,
    hT_mart.ae_tendsto_limitProcess_of_eLpNorm_bdd one_le_two hT_bdd, hX_cond] with
    ω hxω hdω hTω hyω
  refine ⟨fun n ↦ Summable.of_norm (((summable_nat_add_iff n).mpr hxω).congr fun k ↦ by
      rw [Real.norm_eq_abs, abs_div, Nat.add_comm k n, Nat.cast_add,
        abs_of_nonneg (sq_nonneg ((n : ℝ) + (k : ℝ) + 1))]),
    deterministic_tail_series_tendsto hxω hdω (R_seq := fun k ↦ ℱ.limitProcess T P ω - T k ω)
      (fun k ↦ by simp only [T, Finset.sum_range_succ]; ring)
      (by simpa using (tendsto_const_nhds (x := ℱ.limitProcess T P ω)).sub hTω) hyω⟩

/-- **Crimaldi's tail-series lemma** (0-indexed scaling form, Crimaldi 2009): under the hypotheses
of `ae_tendsto_mul_tsum_tail_sq_div_one_based`,
$$(n + 1) \sum_{k=0}^\infty \frac{X_{n+k}(\omega)}{(n + k + 1)^2} \longrightarrow X_\infty(\omega)
  \qquad (n \to \infty)$$
for $P$-almost every $\omega$. -/
theorem ae_tendsto_mul_tsum_tail_sq_div {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {X : ℕ → Ω → ℝ} {Xlim : Ω → ℝ}
    (hX_adp : StronglyAdapted ℱ X) (hX_mem : ∀ n, MemLp (X n) 2 P)
    (hX_sum : Summable (fun n : ℕ ↦ (∫ ω, X n ω ^ 2 ∂P) / ((n : ℝ) + 1) ^ 2))
    (hX_cond : ∀ᵐ ω ∂P, Tendsto (fun n ↦ P[X (n + 1) | ℱ n] ω) atTop (𝓝 (Xlim ω))) :
    ∀ᵐ ω ∂P, (∀ n, Summable (fun k : ℕ ↦ X (n + k) ω / ((n : ℝ) + (k : ℝ) + 1) ^ 2)) ∧
      Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) * ∑' k : ℕ, X (n + k) ω / ((n : ℝ) + (k : ℝ) + 1) ^ 2)
        atTop (𝓝 (Xlim ω)) := by
  filter_upwards [ae_tendsto_mul_tsum_tail_sq_div_one_based hX_adp hX_mem hX_sum hX_cond] with
    ω ⟨hsum, hlim⟩
  have hprod := tendsto_succ_div_nat.mul hlim; rw [one_mul] at hprod
  refine ⟨hsum, hprod.congr' ((eventually_ge_atTop 1).mono fun n hn ↦ ?_)⟩
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hn0]

/-- **Crimaldi's tail-series lemma** (1-based index form): if $(X_{n+1})_{n \ge 0}$ is adapted to
$(\mathcal{F}_{n+1})$ in $L^2(P)$ with
$\sum_{n=0}^\infty (n + 1)^{-2} \mathbb{E}[X_{n+1}^2] < \infty$ and
$P[X_{n+1} \mid \mathcal{F}_n] \to X_\infty$ $P$-almost surely, then for $P$-almost every $\omega$,
$\sum_{k=0}^\infty X_{n+k}(\omega) / (n + k)^2$ is summable for all $n \ge 1$ and
$$n \sum_{k=0}^\infty \frac{X_{n+k}(\omega)}{(n + k)^2} \longrightarrow X_\infty(\omega)
  \qquad (n \to \infty).$$ -/
theorem ae_tendsto_mul_tsum_tail_sq_div_nat {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {X : ℕ → Ω → ℝ} {Xlim : Ω → ℝ}
    (hX_sm : ∀ n, StronglyMeasurable[ℱ (n + 1)] (X (n + 1)))
    (hX_mem : ∀ n, MemLp (X (n + 1)) 2 P)
    (hX_sum : Summable (fun n : ℕ ↦ (∫ ω, X (n + 1) ω ^ 2 ∂P) / ((n : ℝ) + 1) ^ 2))
    (hX_cond : ∀ᵐ ω ∂P, Tendsto (fun n ↦ P[X (n + 1) | ℱ n] ω) atTop (𝓝 (Xlim ω))) :
    ∀ᵐ ω ∂P, (∀ n ≥ 1, Summable (fun k : ℕ ↦ X (n + k) ω / ((n + k : ℕ) : ℝ) ^ 2)) ∧
      Tendsto (fun n : ℕ ↦ (n : ℝ) * ∑' k : ℕ, X (n + k) ω / ((n + k : ℕ) : ℝ) ^ 2)
        atTop (𝓝 (Xlim ω)) := by
  let ℱ' : Filtration ℕ mΩ :=
    ⟨fun n ↦ ℱ (n + 1), fun _ _ hij ↦ ℱ.mono (Nat.add_le_add_right hij 1), fun n ↦ ℱ.le (n + 1)⟩
  filter_upwards [ae_tendsto_mul_tsum_tail_sq_div (ℱ := ℱ') (X := fun n ↦ X (n + 1)) hX_sm hX_mem
    hX_sum (hX_cond.mono fun _ hω ↦ (tendsto_add_atTop_iff_nat 1).mpr hω)] with ω ⟨hsum, hlim⟩
  refine ⟨fun n hn ↦ ?_, (tendsto_add_atTop_iff_nat 1).mp (hlim.congr fun m ↦ ?_)⟩
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
    exact (hsum m).congr fun k ↦ by
      rw [show 1 + m + k = m + k + 1 by omega]; congr 2; push_cast; ring
  · rw [show ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 by push_cast; ring]
    congr 1; exact tsum_congr fun k ↦ by
      rw [show m + 1 + k = m + k + 1 by omega]; congr 2; push_cast; ring

end TailSeriesLemma

end ProbabilityTheory
