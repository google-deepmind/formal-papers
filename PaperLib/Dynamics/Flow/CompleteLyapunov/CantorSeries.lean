module

public import PaperLib.Dynamics.Flow.CompleteLyapunov.SmoothApprox

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff

/-!
# Cantor-Weighted Smooth Series and Nowhere-Dense Critical Images

This module provides the Cantor-weight series machinery needed to upgrade countable families of
smooth pair Lyapunov functions on an open subset $U \subseteq E$ of a finite-dimensional real normed
space into a single $C^\infty$ function $\tau(x) = \sum_{k=0}^\infty w_k \beta_k(x)$ whose
Fréchet derivative, gradient, and orbital derivative sum termwise, whose $\{0, 1\}$-coded values
separate sequences uniquely, and whose $\{0, 1\}$-coded image is nowhere dense in $\mathbb{R}$:

1. **Cantor geometric-ratio weights (`w_{k+1} ≤ w_k / 3`)**:
   `ODE.summable_of_le_div_three`, `ODE.tsum_nat_add_le_half_of_le_div_three`, and
   `ODE.eq_of_tsum_binary_eq_of_le_div_three` establish geometric decay $w_{k+m} \le 3^{-m} w_k$,
   the tail bound $\sum_{m=0}^\infty w_{m+k+1} \le w_k / 2$, and injectivity of weighted
   $\{0, 1\}$-series $\sum_{k=0}^\infty w_k a_k$.
2. **Cantor nowhere-density (`ODE.isNowhereDense_of_subset_binary_tsum`)**:
   any subset $S \subseteq \mathbb{R}$ contained in $\{\sum_{k=0}^\infty w_k c_k \mid c_k \in
   \{0, 1\}\}$ is covered at level $N$ by $2^N$ closed intervals of length $(3/2) \cdot 3^{-N} w_0$
   with total Lebesgue measure $(3/2) \cdot (2/3)^N w_0 \to 0$, forcing $\mathrm{int}(\overline{S})
   = \emptyset$.
3. **Fréchet-smooth series on open domains (`ODE.exists_cantorWeighted_smooth_tsum`)**:
   using a smooth proper compact exhaustion $(K_j)$ of $U$ and smooth cutoffs $\theta_j$ equal to
   $1$ on $K_j$ with compact support in $K_{j+1}$, constructs positive weights $w_k$ satisfying
   $w_{k+1} \le w_k / 3$ such that $\tau = \sum_k w_k \beta_k$ is $C^\infty$ on $U$ with termwise
   summable Fréchet derivative, gradient (`ODE.gradient_tsum_of_fderiv_tsum`), and orbital
   derivative (`ODE.orbitalDeriv_tsum_of_fderiv_tsum`).

## Main declarations

* `ODE.summable_of_le_div_three`, `ODE.tsum_nat_add_le_half_of_le_div_three`,
  `ODE.eq_of_tsum_binary_eq_of_le_div_three`
* `ODE.isNowhereDense_of_subset_binary_tsum`
* `ODE.exists_cantorWeighted_smooth_tsum`
* `ODE.gradient_tsum_of_fderiv_tsum`, `ODE.orbitalDeriv_tsum_of_fderiv_tsum`

## References

* Peter Giesl, Sigurdur Hafstein, Stefan Suhr, *Existence of complete Lyapunov functions with
  prescribed orbital derivative*, arXiv:2107.00634 (2021) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Function InnerProductSpace MeasureTheory Metric Real Set TopologicalSpace
open scoped ContDiff Gradient Topology

namespace ODE

/-! ### Part 1: Cantor geometric-ratio weights, binary separation, and nowhere-density -/

section CantorWeights

private lemma le_one_third_pow_mul {w : ℕ → ℝ} (hw_step : ∀ k, w (k + 1) ≤ w k / 3) :
    ∀ k m : ℕ, w (k + m) ≤ (1 / 3 : ℝ) ^ m * w k := by
  intro k m
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 : w (k + (m + 1)) ≤ w (k + m) / 3 := by
      rw [← add_assoc]
      exact hw_step (k + m)
    have h2 : w (k + m) / 3 ≤ ((1 / 3 : ℝ) ^ m * w k) / 3 := by
      exact div_le_div_of_nonneg_right ih (by norm_num)
    calc w (k + (m + 1)) ≤ ((1 / 3 : ℝ) ^ m * w k) / 3 := h1.trans h2
      _ = (1 / 3 : ℝ) ^ (m + 1) * w k := by rw [pow_succ]; ring

/-- Any nonnegative real sequence satisfying $w_{k+1} \le w_k / 3$ is summable. -/
theorem summable_of_le_div_three {w : ℕ → ℝ} (hw_nonneg : ∀ k, 0 ≤ w k)
    (hw_step : ∀ k, w (k + 1) ≤ w k / 3) :
    Summable w := by
  have hgeom : Summable (fun m : ℕ ↦ (1 / 3 : ℝ) ^ m * w 0) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_right (w 0)
  refine Summable.of_nonneg_of_le hw_nonneg (fun m ↦ ?_) hgeom
  simpa only [zero_add] using le_one_third_pow_mul hw_step 0 m

/-- Tail-sum bound for Cantor geometric-ratio weights: if $w_k \ge 0$ and
$w_{k+1} \le w_k / 3$, then $\sum_{m=0}^\infty w_{m + k + 1} \le w_k / 2$. -/
theorem tsum_nat_add_le_half_of_le_div_three {w : ℕ → ℝ} (hw_nonneg : ∀ k, 0 ≤ w k)
    (hw_step : ∀ k, w (k + 1) ≤ w k / 3) (k : ℕ) :
    ∑' m : ℕ, w (m + (k + 1)) ≤ w k / 2 := by
  have hsumm_w : Summable w := summable_of_le_div_three hw_nonneg hw_step
  have hsumm_tail : Summable (fun m : ℕ ↦ w (m + (k + 1))) :=
    (summable_nat_add_iff (k + 1)).mpr hsumm_w
  have hgeom : Summable (fun m : ℕ ↦ (1 / 3 : ℝ) ^ m * (w k / 3)) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_right (w k / 3)
  have hle : ∀ m : ℕ, w (m + (k + 1)) ≤ (1 / 3 : ℝ) ^ m * (w k / 3) := fun m ↦ by
    have h1 : w ((k + 1) + m) ≤ (1 / 3 : ℝ) ^ m * w (k + 1) :=
      le_one_third_pow_mul hw_step (k + 1) m
    have h2 : (1 / 3 : ℝ) ^ m * w (k + 1) ≤ (1 / 3 : ℝ) ^ m * (w k / 3) :=
      mul_le_mul_of_nonneg_left (hw_step k) (pow_nonneg (by norm_num) m)
    rw [add_comm m (k + 1)]
    exact h1.trans h2
  calc ∑' m : ℕ, w (m + (k + 1))
      ≤ ∑' m : ℕ, (1 / 3 : ℝ) ^ m * (w k / 3) := hsumm_tail.tsum_le_tsum hle hgeom
    _ = (∑' m : ℕ, (1 / 3 : ℝ) ^ m) * (w k / 3) := tsum_mul_right
    _ = (1 - (1 / 3 : ℝ))⁻¹ * (w k / 3) := by
        rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    _ = w k / 2 := by ring

private lemma summable_mul_of_bdd_one {w c : ℕ → ℝ} (hw_nonneg : ∀ k, 0 ≤ w k)
    (hw_sum : Summable w) (hc : ∀ k, |c k| ≤ 1) :
    Summable (fun k ↦ w k * c k) := by
  refine Summable.of_norm_bounded hw_sum fun k ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw_nonneg k)]
  exact mul_le_of_le_one_right (hw_nonneg k) (hc k)

/-- Injectivity of $\{0, 1\}$-coded series under Cantor weights $w_{k+1} \le w_k / 3$: if
$a_k, b_k \in \{0, 1\}$ for all $k$ and $\sum_k w_k a_k = \sum_k w_k b_k$, then $a_k = b_k$
for every $k \in \mathbb{N}$. -/
theorem eq_of_tsum_binary_eq_of_le_div_three {w a b : ℕ → ℝ} (hw_pos : ∀ k, 0 < w k)
    (hw_step : ∀ k, w (k + 1) ≤ w k / 3)
    (ha : ∀ k, a k = 0 ∨ a k = 1) (hb : ∀ k, b k = 0 ∨ b k = 1)
    (heq : ∑' k, w k * a k = ∑' k, w k * b k) :
    ∀ k, a k = b k := by
  by_contra hnot
  push Not at hnot
  classical
  let k₀ : ℕ := Nat.find hnot
  have hne : a k₀ ≠ b k₀ := Nat.find_spec hnot
  have hlt_eq : ∀ i < k₀, a i = b i := fun i hi ↦ not_not.mp (Nat.find_min hnot hi)
  have hw_nonneg : ∀ k, 0 ≤ w k := fun k ↦ (hw_pos k).le
  have hsumm_w : Summable w := summable_of_le_div_three hw_nonneg hw_step
  have ha_abs : ∀ k, |a k| ≤ 1 := fun k ↦ by rcases ha k with h | h <;> simp [h]
  have hb_abs : ∀ k, |b k| ≤ 1 := fun k ↦ by rcases hb k with h | h <;> simp [h]
  have hsumm_a : Summable (fun k ↦ w k * a k) := summable_mul_of_bdd_one hw_nonneg hsumm_w ha_abs
  have hsumm_b : Summable (fun k ↦ w k * b k) := summable_mul_of_bdd_one hw_nonneg hsumm_w hb_abs
  have ha_split : ∑ i ∈ Finset.range (k₀ + 1), w i * a i +
      ∑' m, w (m + (k₀ + 1)) * a (m + (k₀ + 1)) = ∑' k, w k * a k :=
    hsumm_a.sum_add_tsum_nat_add (k₀ + 1)
  have hb_split : ∑ i ∈ Finset.range (k₀ + 1), w i * b i +
      ∑' m, w (m + (k₀ + 1)) * b (m + (k₀ + 1)) = ∑' k, w k * b k :=
    hsumm_b.sum_add_tsum_nat_add (k₀ + 1)
  have hprefix : ∑ i ∈ Finset.range k₀, w i * a i = ∑ i ∈ Finset.range k₀, w i * b i :=
    Finset.sum_congr rfl fun i hi ↦ by rw [hlt_eq i (Finset.mem_range.mp hi)]
  rw [Finset.sum_range_succ, hprefix] at ha_split
  rw [Finset.sum_range_succ] at hb_split
  let ta : ℝ := ∑' m, w (m + (k₀ + 1)) * a (m + (k₀ + 1))
  let tb : ℝ := ∑' m, w (m + (k₀ + 1)) * b (m + (k₀ + 1))
  have hdiff_eq : w k₀ * (a k₀ - b k₀) = tb - ta := by linarith
  have hsumm_ta : Summable (fun m ↦ w (m + (k₀ + 1)) * a (m + (k₀ + 1))) :=
    (summable_nat_add_iff (k₀ + 1)).mpr hsumm_a
  have hsumm_tb : Summable (fun m ↦ w (m + (k₀ + 1)) * b (m + (k₀ + 1))) :=
    (summable_nat_add_iff (k₀ + 1)).mpr hsumm_b
  have hsumm_diff : Summable (fun m ↦
      w (m + (k₀ + 1)) * b (m + (k₀ + 1)) - w (m + (k₀ + 1)) * a (m + (k₀ + 1))) :=
    hsumm_tb.sub hsumm_ta
  have hsumm_tail : Summable (fun m ↦ w (m + (k₀ + 1))) :=
    (summable_nat_add_iff (k₀ + 1)).mpr hsumm_w
  have htb_ta : tb - ta = ∑' m,
      (w (m + (k₀ + 1)) * b (m + (k₀ + 1)) - w (m + (k₀ + 1)) * a (m + (k₀ + 1))) :=
    (hsumm_tb.tsum_sub hsumm_ta).symm
  have hterm_abs : ∀ m, ‖w (m + (k₀ + 1)) * b (m + (k₀ + 1)) -
      w (m + (k₀ + 1)) * a (m + (k₀ + 1))‖ ≤ w (m + (k₀ + 1)) := by
    intro m
    rw [← mul_sub, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw_nonneg (m + (k₀ + 1)))]
    have hdiff_le : |b (m + (k₀ + 1)) - a (m + (k₀ + 1))| ≤ 1 := by
      rcases hb (m + (k₀ + 1)) with h1 | h1 <;> rcases ha (m + (k₀ + 1)) with h2 | h2 <;>
        norm_num [h1, h2]
    exact mul_le_of_le_one_right (hw_nonneg (m + (k₀ + 1))) hdiff_le
  have hnorm_tail : |tb - ta| ≤ ∑' m, w (m + (k₀ + 1)) := by
    calc |tb - ta|
        = ‖∑' m, (w (m + (k₀ + 1)) * b (m + (k₀ + 1)) -
            w (m + (k₀ + 1)) * a (m + (k₀ + 1)))‖ := by rw [htb_ta, Real.norm_eq_abs]
      _ ≤ ∑' m, ‖w (m + (k₀ + 1)) * b (m + (k₀ + 1)) -
            w (m + (k₀ + 1)) * a (m + (k₀ + 1))‖ := norm_tsum_le_tsum_norm hsumm_diff.norm
      _ ≤ ∑' m, w (m + (k₀ + 1)) := hsumm_diff.norm.tsum_le_tsum hterm_abs hsumm_tail
  have htail_le : ∑' m, w (m + (k₀ + 1)) ≤ w k₀ / 2 :=
    tsum_nat_add_le_half_of_le_div_three hw_nonneg hw_step k₀
  have hdiff_one : |a k₀ - b k₀| = 1 := by
    rcases ha k₀ with h1 | h1 <;> rcases hb k₀ with h2 | h2
    · exact absurd (h1.trans h2.symm) hne
    · simp [h1, h2]
    · simp [h1, h2]
    · exact absurd (h1.trans h2.symm) hne
  have hlhs : |tb - ta| = w k₀ := by
    rw [← hdiff_eq, abs_mul, abs_of_pos (hw_pos k₀), hdiff_one, mul_one]
  linarith [hw_pos k₀]

/-- Cantor nowhere-density criterion: if $w_k > 0$ satisfies $w_{k+1} \le w_k / 3$ and every
point of $S \subseteq \mathbb{R}$ is a weighted binary sum $\sum_k w_k c_k$ with $c_k \in \{0, 1\}$,
then $S$ is nowhere dense in $\mathbb{R}$. -/
theorem isNowhereDense_of_subset_binary_tsum {w : ℕ → ℝ} (hw_pos : ∀ k, 0 < w k)
    (hw_step : ∀ k, w (k + 1) ≤ w k / 3) {S : Set ℝ}
    (hS : ∀ y ∈ S, ∃ c : ℕ → ℝ, (∀ k, c k = 0 ∨ c k = 1) ∧ y = ∑' k, w k * c k) :
    IsNowhereDense S := by
  rw [IsNowhereDense, eq_empty_iff_forall_notMem]
  intro x₀ hx₀
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hx₀
  obtain ⟨r, hr_pos, hball_sub⟩ := hx₀
  let a : ℝ := x₀ - r
  let b : ℝ := x₀ + r
  have hab : a < b := by dsimp only [a, b]; linarith
  have hIoo_sub : Ioo a b ⊆ closure S := fun y hy ↦ hball_sub (by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith [hy.1], by linarith [hy.2]⟩)
  have htend : Tendsto (fun N : ℕ ↦ (3 / 2 : ℝ) * (2 / 3 : ℝ) ^ N * w 0) atTop (𝓝 0) := by
    have hpow : Tendsto (fun N : ℕ ↦ (2 / 3 : ℝ) ^ N) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simpa using ((tendsto_const_nhds.mul hpow).mul tendsto_const_nhds)
  obtain ⟨N, hN⟩ := (htend.eventually (gt_mem_nhds (sub_pos.mpr hab))).exists
  let R_N : ℝ := (3 / 2 : ℝ) * (1 / 3 : ℝ) ^ N * w 0
  have hw_nonneg : ∀ k, 0 ≤ w k := fun k ↦ (hw_pos k).le
  have hRN_nonneg : 0 ≤ R_N := mul_nonneg (by positivity) (hw_nonneg 0)
  let leftEnd : (Fin N → Bool) → ℝ := fun σ ↦ ∑ i : Fin N, w i.val * if σ i then (1 : ℝ) else 0
  let J : (Fin N → Bool) → Set ℝ := fun σ ↦ Icc (leftEnd σ) (leftEnd σ + R_N)
  let C : Set ℝ := ⋃ σ ∈ (Finset.univ : Finset (Fin N → Bool)), J σ
  have hC_closed : IsClosed C := isClosed_biUnion_finset fun _ _ ↦ isClosed_Icc
  have hsumm_w : Summable w := summable_of_le_div_three hw_nonneg hw_step
  have hS_sub : S ⊆ C := by
    intro y hyS
    obtain ⟨c, hc, rfl⟩ := hS y hyS
    classical
    let σ : Fin N → Bool := fun i ↦ decide (c i.val = 1)
    have hσ_eq : ∀ i : Fin N, (if σ i then (1 : ℝ) else 0) = c i.val := fun i ↦ by
      rcases hc i.val with h0 | h1
      · simp [σ, h0]
      · simp [σ, h1]
    have hc_abs : ∀ k, |c k| ≤ 1 := fun k ↦ by rcases hc k with h | h <;> simp [h]
    have hsumm_wc : Summable (fun k ↦ w k * c k) := summable_mul_of_bdd_one hw_nonneg hsumm_w hc_abs
    have hsplit : ∑ k ∈ Finset.range N, w k * c k +
        ∑' m, w (m + N) * c (m + N) = ∑' k, w k * c k :=
      hsumm_wc.sum_add_tsum_nat_add N
    have hpref : ∑ k ∈ Finset.range N, w k * c k = leftEnd σ := by
      dsimp only [leftEnd]
      rw [← Fin.sum_univ_eq_sum_range (fun k ↦ w k * c k) N]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hσ_eq i]
    have hsumm_tail_c : Summable (fun m ↦ w (m + N) * c (m + N)) :=
      (summable_nat_add_iff N).mpr hsumm_wc
    have hsumm_geom_N : Summable (fun m : ℕ ↦ (1 / 3 : ℝ) ^ m * ((1 / 3 : ℝ) ^ N * w 0)) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_right ((1 / 3 : ℝ) ^ N * w 0)
    have htail_nonneg : 0 ≤ ∑' m, w (m + N) * c (m + N) := by
      refine tsum_nonneg fun m ↦ mul_nonneg (hw_nonneg (m + N)) ?_
      rcases hc (m + N) with h | h <;> simp [h]
    have htail_le : ∑' m, w (m + N) * c (m + N) ≤ R_N := by
      have hterm : ∀ m, w (m + N) * c (m + N) ≤ (1 / 3 : ℝ) ^ m * ((1 / 3 : ℝ) ^ N * w 0) := by
        intro m
        have hcle : c (m + N) ≤ 1 := by rcases hc (m + N) with h | h <;> norm_num [h]
        have h1 : w (m + N) * c (m + N) ≤ w (m + N) := mul_le_of_le_one_right (hw_nonneg _) hcle
        have h2 : w (0 + (N + m)) ≤ (1 / 3 : ℝ) ^ (N + m) * w 0 :=
          le_one_third_pow_mul hw_step 0 (N + m)
        rw [zero_add, add_comm N m] at h2
        calc w (m + N) * c (m + N) ≤ w (m + N) := h1
          _ ≤ (1 / 3 : ℝ) ^ (m + N) * w 0 := h2
          _ = (1 / 3 : ℝ) ^ m * ((1 / 3 : ℝ) ^ N * w 0) := by rw [pow_add]; ring
      calc ∑' m, w (m + N) * c (m + N)
          ≤ ∑' m, (1 / 3 : ℝ) ^ m * ((1 / 3 : ℝ) ^ N * w 0) :=
            hsumm_tail_c.tsum_le_tsum hterm hsumm_geom_N
        _ = (∑' m, (1 / 3 : ℝ) ^ m) * ((1 / 3 : ℝ) ^ N * w 0) := tsum_mul_right
        _ = (1 - (1 / 3 : ℝ))⁻¹ * ((1 / 3 : ℝ) ^ N * w 0) := by
            rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
        _ = R_N := by dsimp only [R_N]; ring
    refine mem_biUnion (Finset.mem_univ σ) ?_
    rw [← hsplit, hpref]
    exact ⟨by linarith, by linarith⟩
  have hIoo_sub_C : Ioo a b ⊆ C := hIoo_sub.trans (closure_minimal hS_sub hC_closed)
  have hvol_C : volume C ≤ ENNReal.ofReal ((3 / 2 : ℝ) * (2 / 3 : ℝ) ^ N * w 0) := by
    have h1 : volume C ≤ ∑ σ ∈ (Finset.univ : Finset (Fin N → Bool)), volume (J σ) :=
      measure_biUnion_finset_le Finset.univ J
    have h2 : ∀ σ : Fin N → Bool, volume (J σ) = ENNReal.ofReal R_N := fun σ ↦ by
      simp [J, Real.volume_Icc]
    have hcard : (Finset.univ : Finset (Fin N → Bool)).card = 2 ^ N := by
      simp [Finset.card_univ, Fintype.card_bool]
    have hpow_eq : ((2 : ℝ) ^ N) * R_N = (3 / 2 : ℝ) * (2 / 3 : ℝ) ^ N * w 0 := by
      dsimp only [R_N]
      calc (2 : ℝ) ^ N * ((3 / 2 : ℝ) * (1 / 3 : ℝ) ^ N * w 0)
          = (3 / 2 : ℝ) * ((2 : ℝ) ^ N * (1 / 3 : ℝ) ^ N) * w 0 := by ring
        _ = (3 / 2 : ℝ) * ((2 : ℝ) * (1 / 3 : ℝ)) ^ N * w 0 := by rw [← mul_pow]
        _ = (3 / 2 : ℝ) * (2 / 3 : ℝ) ^ N * w 0 := by norm_num
    calc volume C ≤ ∑ σ ∈ (Finset.univ : Finset (Fin N → Bool)), volume (J σ) := h1
      _ = ∑ _ ∈ (Finset.univ : Finset (Fin N → Bool)), ENNReal.ofReal R_N :=
          Finset.sum_congr rfl fun σ _ ↦ h2 σ
      _ = (2 ^ N : ℕ) • ENNReal.ofReal R_N := by rw [Finset.sum_const, hcard]
      _ = ENNReal.ofReal ((2 : ℝ) ^ N) * ENNReal.ofReal R_N := by simp [nsmul_eq_mul]
      _ = ENNReal.ofReal (((2 : ℝ) ^ N) * R_N) := (ENNReal.ofReal_mul (by positivity)).symm
      _ = ENNReal.ofReal ((3 / 2 : ℝ) * (2 / 3 : ℝ) ^ N * w 0) := by rw [hpow_eq]
  have hvol_Ioo : volume (Ioo a b) = ENNReal.ofReal (b - a) := Real.volume_Ioo
  have hlt_vol : ENNReal.ofReal ((3 / 2 : ℝ) * (2 / 3 : ℝ) ^ N * w 0) < ENNReal.ofReal (b - a) :=
    (ENNReal.ofReal_lt_ofReal_iff (sub_pos.mpr hab)).mpr hN
  have hmono : volume (Ioo a b) ≤ volume C := measure_mono hIoo_sub_C
  rw [hvol_Ioo] at hmono
  exact (hmono.trans hvol_C).not_gt hlt_vol

end CantorWeights

/-! ### Part 2: Cantor-weighted Fréchet-smooth series on open domains -/

section SmoothWeightedSeries

private def cantorWeight (M : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | k + 1 => min (cantorWeight M k / 3) ((1 / 2 : ℝ) ^ (k + 1) / (1 + M (k + 1)))

private lemma cantorWeight_pos {M : ℕ → ℝ} (hM : ∀ k, 0 ≤ M k) (k : ℕ) :
    0 < cantorWeight M k := by
  induction k with
  | zero => simp [cantorWeight]
  | succ k ih =>
    dsimp only [cantorWeight]
    refine lt_min (by positivity) (div_pos (by positivity) (by linarith [hM (k + 1)]))

private lemma cantorWeight_step {M : ℕ → ℝ} (k : ℕ) :
    cantorWeight M (k + 1) ≤ cantorWeight M k / 3 :=
  min_le_left _ _

private lemma cantorWeight_le_bound {M : ℕ → ℝ} (k : ℕ) (hk : 1 ≤ k) :
    cantorWeight M k ≤ (1 / 2 : ℝ) ^ k / (1 + M k) := by
  rcases Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hk) with ⟨m, rfl⟩
  exact min_le_right _ _

/-- Given any countable sequence of $C^\infty$ functions $\beta_k : E \to \mathbb{R}$ on an open
subset $U \subseteq E$ of a finite-dimensional real normed space, there exist positive weights
$w_k > 0$ with $w_{k+1} \le w_k / 3$ and $\sum_k w_k < \infty$ such that
$\tau(x) := \sum_k w_k \beta_k(x)$ is $C^\infty$ on $U$, converges pointwise on $U$, and has
summable Fréchet derivative series $\mathrm{D}\tau(x) = \sum_k w_k \mathrm{D}\beta_k(x)$ at every
$x \in U$. -/
theorem exists_cantorWeighted_smooth_tsum
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {U : Set E} (hU : IsOpen U) (β : ℕ → E → ℝ)
    (hβ_cd : ∀ k, ContDiffOn ℝ (⊤ : ℕ∞) (β k) U) :
    ∃ w : ℕ → ℝ,
      (∀ k, 0 < w k) ∧
      (∀ k, w (k + 1) ≤ w k / 3) ∧
      Summable w ∧
      ContDiffOn ℝ (⊤ : ℕ∞) (fun x ↦ ∑' k, w k * β k x) U ∧
      (∀ x ∈ U, Summable (fun k ↦ w k * β k x)) ∧
      (∀ x ∈ U, Summable (fun k ↦ w k • fderiv ℝ (β k) x)) ∧
      (∀ x ∈ U, fderiv ℝ (fun y ↦ ∑' k, w k * β k y) x =
        ∑' k, w k • fderiv ℝ (β k) x) := by
  obtain ⟨K, _, _, hK_props, hK_union, -, -, -, -, -, -⟩ := exists_contDiffOn_proper_exhaustion hU
  have hex_θ : ∀ j : ℕ, ∃ θ : E → ℝ, ContDiff ℝ (⊤ : ℕ∞) θ ∧
      range θ ⊆ Icc 0 1 ∧ support θ = interior (K (j + 1)) ∧ (∀ x, x ∈ K j ↔ θ x = 1) :=
    fun j ↦ exists_contDiff_support_eq_eq_one_iff (n := (⊤ : ℕ∞)) isOpen_interior
      (hK_props j).1.isClosed (hK_props j).2.2
  choose θ hθ_cd hθ_range hθ_supp hθ_one using hex_θ
  have hθ_tsupp : ∀ j, tsupport (θ j) ⊆ K (j + 1) := fun j ↦ by
    have hsub : support (θ j) ⊆ K (j + 1) := by
      rw [hθ_supp j]
      exact interior_subset
    exact closure_minimal hsub (hK_props (j + 1)).1.isClosed
  let g : ℕ → ℕ → E → ℝ := fun j k x ↦ θ j x * β k x
  have hg_cd : ∀ j k, ContDiff ℝ (⊤ : ℕ∞) (g j k) := fun j k ↦ by
    have hsmul : (fun x ↦ θ j x • β k x) = g j k := funext fun x ↦ smul_eq_mul _ _
    rw [← hsmul]
    exact (hβ_cd k).contDiff_smul_of_tsupport_subset hU (hθ_cd j).contDiffOn
      ((hθ_tsupp j).trans (hK_props (j + 1)).2.1)
  have hg_zero_outside : ∀ j k m, ∀ x ∉ K (j + 1), iteratedFDeriv ℝ m (g j k) x = 0 := by
    intro j k m x hx
    have h_ev : g j k =ᶠ[𝓝 x] (0 : E → ℝ) := by
      refine eventually_of_mem ((hK_props (j + 1)).1.isClosed.isOpen_compl.mem_nhds hx) ?_
      intro y hy
      have hy_not_supp : y ∉ support (θ j) := fun h ↦ by
        rw [hθ_supp j] at h
        exact hy (interior_subset h)
      rw [notMem_support] at hy_not_supp
      simp [g, hy_not_supp]
    have heq := (h_ev.iteratedFDeriv ℝ m).eq_of_nhds
    simpa only [iteratedFDeriv_zero, Pi.zero_apply] using heq
  have hex_bd : ∀ j k m : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ x : E, ‖iteratedFDeriv ℝ m (g j k) x‖ ≤ B := by
    intro j k m
    have hcont : Continuous (fun x ↦ ‖iteratedFDeriv ℝ m (g j k) x‖) :=
      ((hg_cd j k).continuous_iteratedFDeriv (by simp)).norm
    obtain ⟨b, hb⟩ := ((hK_props (j + 1)).1.image hcont).bddAbove
    refine ⟨max 0 b, le_max_left 0 b, fun x ↦ ?_⟩
    by_cases hx : x ∈ K (j + 1)
    · exact (hb ⟨x, hx, rfl⟩).trans (le_max_right 0 b)
    · rw [hg_zero_outside j k m x hx, norm_zero]
      exact le_max_left 0 b
  choose B hB_nonneg hB_le using hex_bd
  let M : ℕ → ℝ := fun k ↦
    ∑ j ∈ Finset.range (k + 1), ∑ m ∈ Finset.range (k + 1), B j k m
  have hM_nonneg : ∀ k, 0 ≤ M k := fun k ↦
    Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun m _ ↦ hB_nonneg j k m
  have hB_le_M : ∀ {j k m}, j ≤ k → m ≤ k → B j k m ≤ M k := by
    intro j k m hj hm
    have hm_le : B j k m ≤ ∑ m' ∈ Finset.range (k + 1), B j k m' :=
      Finset.single_le_sum (fun m' _ ↦ hB_nonneg j k m') (Finset.mem_range.mpr (by omega))
    have hj_le : (∑ m' ∈ Finset.range (k + 1), B j k m') ≤ M k :=
      Finset.single_le_sum (fun j' _ ↦ Finset.sum_nonneg fun m' _ ↦ hB_nonneg j' k m')
        (Finset.mem_range.mpr (by omega))
    exact hm_le.trans hj_le
  let w : ℕ → ℝ := cantorWeight M
  have hw_pos : ∀ k, 0 < w k := cantorWeight_pos hM_nonneg
  have hw_step : ∀ k, w (k + 1) ≤ w k / 3 := cantorWeight_step
  have hw_summ : Summable w := summable_of_le_div_three (fun k ↦ (hw_pos k).le) hw_step
  have hwg_cd : ∀ j k, ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ w k * g j k x) := fun j k ↦
    contDiff_const.mul (hg_cd j k)
  have hwg_bound : ∀ j k m : ℕ, j ≤ k → m ≤ k → 1 ≤ k →
      ∀ x : E, ‖iteratedFDeriv ℝ m (fun y ↦ w k * g j k y) x‖ ≤ (1 / 2 : ℝ) ^ k := by
    intro j k m hj hm hk1 x
    have hsmul : (fun y ↦ w k * g j k y) = w k • g j k := funext fun y ↦ smul_eq_mul _ _
    have hg_at : ContDiffAt ℝ (m : ℕ∞ω) (g j k) x :=
      ((hg_cd j k).of_le (by simp)).contDiffAt
    rw [hsmul, iteratedFDeriv_const_smul_apply hg_at, norm_smul,
      Real.norm_of_nonneg (hw_pos k).le]
    have hw_bd : w k ≤ (1 / 2 : ℝ) ^ k / (1 + M k) := cantorWeight_le_bound k hk1
    have hnorm_le : ‖iteratedFDeriv ℝ m (g j k) x‖ ≤ 1 + M k :=
      (hB_le j k m x).trans ((hB_le_M hj hm).trans (by linarith))
    have h1M_pos : 0 < 1 + M k := by linarith [hM_nonneg k]
    calc w k * ‖iteratedFDeriv ℝ m (g j k) x‖
        ≤ ((1 / 2 : ℝ) ^ k / (1 + M k)) * (1 + M k) :=
          mul_le_mul hw_bd hnorm_le (norm_nonneg _) (by positivity)
      _ = (1 / 2 : ℝ) ^ k := div_mul_cancel₀ _ h1M_pos.ne'
  let τ : E → ℝ := fun x ↦ ∑' k, w k * β k x
  let τ_loc : ℕ → E → ℝ := fun j x ↦ ∑' k, w k * g j k x
  have hτ_loc_cd : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (τ_loc j) := by
    intro j
    refine contDiff_tsum_of_eventually (v := fun _ k ↦ (1 / 2 : ℝ) ^ k)
      (fun k ↦ hwg_cd j k) (fun _ _ ↦ summable_geometric_two) fun m _ ↦ ?_
    rw [Nat.cofinite_eq_atTop, eventually_atTop]
    refine ⟨max j m + 1, fun k hk x ↦ hwg_bound j k m (by omega) (by omega) (by omega) x⟩
  have hτ_loc_eq : ∀ j, EqOn τ (τ_loc j) (K j) := fun j x hx ↦ by
    refine tsum_congr fun k ↦ ?_
    dsimp only [g]
    rw [(hθ_one j x).mp hx, one_mul]
  have hτ_cd : ContDiffOn ℝ (⊤ : ℕ∞) τ U := by
    intro x hxU
    have hx_uni : x ∈ ⋃ j, interior (K j) := hK_union.symm ▸ hxU
    obtain ⟨j, hj⟩ := mem_iUnion.mp hx_uni
    have h_ev : τ =ᶠ[𝓝 x] τ_loc j :=
      eventually_of_mem (isOpen_interior.mem_nhds hj) fun y hy ↦ hτ_loc_eq j (interior_subset hy)
    exact ((hτ_loc_cd j).contDiffAt.congr_of_eventuallyEq h_ev).contDiffWithinAt
  have hτ_summ : ∀ x ∈ U, Summable (fun k ↦ w k * β k x) := by
    intro x hxU
    have hx_uni : x ∈ ⋃ j, interior (K j) := hK_union.symm ▸ hxU
    obtain ⟨j, hj⟩ := mem_iUnion.mp hx_uni
    refine Summable.of_norm_bounded_eventually summable_geometric_two ?_
    rw [Nat.cofinite_eq_atTop, eventually_atTop]
    refine ⟨j + 1, fun k hk ↦ ?_⟩
    have h0 := hwg_bound j k 0 (by omega) (by omega) (by omega) x
    rw [norm_iteratedFDeriv_zero] at h0
    dsimp only [g] at h0
    rwa [(hθ_one j x).mp (interior_subset hj), one_mul] at h0
  have hτ_fd : ∀ x ∈ U, Summable (fun k ↦ w k • fderiv ℝ (β k) x) ∧
      fderiv ℝ τ x = ∑' k, w k • fderiv ℝ (β k) x := by
    intro x hxU
    have hx_uni : x ∈ ⋃ j, interior (K j) := hK_union.symm ▸ hxU
    obtain ⟨j, hj⟩ := mem_iUnion.mp hx_uni
    let u : ℕ → ℝ := fun k ↦ if k ≤ j then w k * B j k 1 else (1 / 2 : ℝ) ^ k
    have hu_summ : Summable u :=
      summable_geometric_two.congr_atTop
        (eventually_atTop.mpr ⟨j + 1, fun k hk ↦ by simp [u, show ¬ k ≤ j by omega]⟩)
    have hfd_bd : ∀ k y, ‖fderiv ℝ (fun z ↦ w k * g j k z) y‖ ≤ u k := by
      intro k y
      rw [← norm_iteratedFDeriv_one]
      by_cases hkj : k ≤ j
      · simp only [u, hkj, ↓reduceIte]
        have hsmul : (fun z ↦ w k * g j k z) = w k • g j k := funext fun z ↦ smul_eq_mul _ _
        have hg_at1 : ContDiffAt ℝ (1 : ℕ∞ω) (g j k) y :=
          ((hg_cd j k).of_le (by simp)).contDiffAt
        rw [hsmul, iteratedFDeriv_const_smul_apply hg_at1, norm_smul,
          Real.norm_of_nonneg (hw_pos k).le]
        exact mul_le_mul_of_nonneg_left (hB_le j k 1 y) (hw_pos k).le
      · simp only [u, hkj, ↓reduceIte]
        exact hwg_bound j k 1 (by omega) (by omega) (by omega) y
    have hsumm_g_x : Summable (fun k ↦ w k * g j k x) := by
      have hfun : (fun k ↦ w k * g j k x) = fun k ↦ w k * β k x := funext fun k ↦ by
        dsimp only [g]; rw [(hθ_one j x).mp (interior_subset hj), one_mul]
      rw [hfun]
      exact hτ_summ x hxU
    have hloc_fd : fderiv ℝ (τ_loc j) x = ∑' k, fderiv ℝ (fun y ↦ w k * g j k y) x :=
      fderiv_tsum_apply hu_summ (fun k ↦ (hwg_cd j k).differentiable (by simp)) hfd_bd
        hsumm_g_x x
    have h_ev_τ : τ =ᶠ[𝓝 x] τ_loc j :=
      eventually_of_mem (isOpen_interior.mem_nhds hj) fun y hy ↦ hτ_loc_eq j (interior_subset hy)
    have h_ev_term : ∀ k, (fun y ↦ w k * g j k y) =ᶠ[𝓝 x] fun y ↦ w k * β k y := fun k ↦
      eventually_of_mem (isOpen_interior.mem_nhds hj) fun y hy ↦ by
        dsimp only [g]
        rw [(hθ_one j y).mp (interior_subset hy), one_mul]
    have hterm_eq : ∀ k, fderiv ℝ (fun y ↦ w k * g j k y) x = w k • fderiv ℝ (β k) x := by
      intro k
      have hβ_diff : DifferentiableAt ℝ (β k) x :=
        ((hβ_cd k).differentiableOn (by simp)).differentiableAt (hU.mem_nhds hxU)
      rw [(h_ev_term k).fderiv_eq, fderiv_const_mul hβ_diff]
    have hsumm_fd_x : Summable (fun k ↦ w k • fderiv ℝ (β k) x) := by
      refine Summable.of_norm_bounded hu_summ fun k ↦ ?_
      rw [← hterm_eq k]
      exact hfd_bd k x
    refine ⟨hsumm_fd_x, ?_⟩
    rw [h_ev_τ.fderiv_eq, hloc_fd]
    exact tsum_congr hterm_eq
  exact ⟨w, hw_pos, hw_step, hw_summ, hτ_cd, hτ_summ,
    fun x hx ↦ (hτ_fd x hx).1, fun x hx ↦ (hτ_fd x hx).2⟩

/-- Termwise gradient summation from a summable Fréchet derivative series in a finite-dimensional
real inner product space (or any complete real inner product space). -/
theorem gradient_tsum_of_fderiv_tsum
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {w : ℕ → ℝ} {β : ℕ → E → ℝ} {τ : E → ℝ} {x : E}
    (hs : Summable (fun k ↦ w k • fderiv ℝ (β k) x))
    (hfd : fderiv ℝ τ x = ∑' k, w k • fderiv ℝ (β k) x) :
    Summable (fun k ↦ w k • gradient (β k) x) ∧
      gradient τ x = ∑' k, w k • gradient (β k) x := by
  let L : StrongDual ℝ E →SL[starRingEnd ℝ] E :=
    (InnerProductSpace.toDual ℝ E).symm.toLinearIsometry.toContinuousLinearMap
  have hL_summ : Summable (fun k ↦ L (w k • fderiv ℝ (β k) x)) := L.summable hs
  have hL_term : ∀ k, L (w k • fderiv ℝ (β k) x) = w k • gradient (β k) x := fun k ↦ by
    rw [L.map_smul]
    simp [L, gradient]
  refine ⟨by simpa only [hL_term] using hL_summ, ?_⟩
  rw [gradient, hfd]
  change L (∑' k, w k • fderiv ℝ (β k) x) = ∑' k, w k • gradient (β k) x
  rw [L.map_tsum hs]
  exact tsum_congr hL_term

/-- Termwise orbital-derivative summation from a summable Fréchet derivative series in a
real normed space. -/
theorem orbitalDeriv_tsum_of_fderiv_tsum
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {w : ℕ → ℝ} {β : ℕ → E → ℝ} {τ : E → ℝ} {X : E → E} {x : E}
    (hs : Summable (fun k ↦ w k • fderiv ℝ (β k) x))
    (hfd : fderiv ℝ τ x = ∑' k, w k • fderiv ℝ (β k) x) :
    Summable (fun k ↦ w k * Dynamics.orbitalDeriv X (β k) x) ∧
      Dynamics.orbitalDeriv X τ x = ∑' k, w k * Dynamics.orbitalDeriv X (β k) x := by
  let L : (E →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (X x)
  have hL_summ : Summable (fun k ↦ L (w k • fderiv ℝ (β k) x)) := L.summable hs
  have hL_term : ∀ k, L (w k • fderiv ℝ (β k) x) = w k * Dynamics.orbitalDeriv X (β k) x :=
    fun k ↦ by
      dsimp only [L]
      rw [ContinuousLinearMap.apply_apply, smul_apply, smul_eq_mul, Dynamics.orbitalDeriv_def]
  refine ⟨by simpa only [hL_term] using hL_summ, ?_⟩
  rw [Dynamics.orbitalDeriv_def]
  change L (fderiv ℝ τ x) = ∑' k, w k * Dynamics.orbitalDeriv X (β k) x
  rw [hfd, L.map_tsum hs]
  exact tsum_congr hL_term

end SmoothWeightedSeries

end ODE
