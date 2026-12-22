/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import PaperLib.Probability.StochasticApproximation.StepSize

/-!
# Telescopic Perturbed Descent and Robbins–Monro Liminf Stationarity

Deterministic and Bochner-integral telescopic descent inequalities, divergent-weight partial-sum
stationarity lemmas, and Robbins–Monro quadratic-penalty lower-limit convergence for iterative
first-order and stochastic optimization methods, proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main results

* `Optimization.liminf_nonneg_of_nonneg_of_bddAbove`, `Optimization.liminf_le_of_nonneg_of_le`,
  `Optimization.frequently_lt_of_sum_Ico_mul_le`, `Optimization.liminf_eq_zero_of_sum_Ico_mul_le`,
  `Optimization.isCoboundedUnder_ge_of_sum_Ico_mul_le`,
  `Optimization.liminf_eq_zero_of_sum_range_mul_le`: divergent-weight `liminf` lemmas.
* `Optimization.frequently_lt_of_robbinsMonro_one_sub_mul`,
  `Optimization.liminf_eq_zero_of_robbinsMonro_one_sub_mul`: Robbins–Monro quadratic-penalty
  stationarity lemmas.
* `Optimization.sum_weighted_le_of_telescopic_descent_of_bddBelow`,
  `Optimization.sum_weighted_le_of_telescopic_descent`,
  `Optimization.sum_weighted_le_of_perturbed_descent`,
  `Optimization.frequently_lt_of_perturbed_descent`,
  `Optimization.liminf_eq_zero_of_perturbed_descent`,
  `Optimization.liminf_eq_zero_of_perturbed_descent_of_summable`: deterministic perturbed descent.
* `Optimization.sum_weighted_integral_le_of_perturbed_descent`,
  `Optimization.liminf_integral_eq_zero_of_perturbed_descent`,
  `Optimization.liminf_integral_eq_zero_of_ae_perturbed_descent`: Bochner-integral counterparts.
* `Optimization.polyStepSize_perturbed_descent_liminf_eq_zero`,
  `Optimization.not_liminf_eq_zero_geometric_step`,
  `Optimization.not_liminf_eq_zero_unbounded_perturbation`: harmonic witness and sharpness.

## References

* H. Robbins and S. Monro, "A stochastic approximation method", *Ann. Math. Statist.* **22**
  (1951), no. 3, 400–407, `doi:10.1214/aoms/1177729586`.
* D. P. Bertsekas and J. N. Tsitsiklis, "Gradient convergence in gradient methods with errors",
  *SIAM J. Optim.* **10** (2000), no. 3, 627–642, `doi:10.1137/s1052623497331063`,
  Proposition 1.
* S. Ghadimi and G. Lan, "Stochastic first- and zeroth-order methods for nonconvex stochastic
  programming", *SIAM J. Optim.* **23** (2013), no. 4, 2341–2368, `doi:10.1137/120880811`.
* G. Lan, *First-Order and Stochastic Optimization Methods for Machine Learning*, Springer Series in
  the Data Sciences, Springer, Cham, 2020, `doi:10.1007/978-3-030-39568-1`.
* J. Nocedal and S. J. Wright, *Numerical Optimization*, 2nd ed., Springer Series in Operations
  Research and Financial Engineering, Springer, New York, 2006, `doi:10.1007/978-0-387-40065-5`.
* V. I. Bogachev, *Measure Theory*, Springer-Verlag, Berlin, 2007,
  `doi:10.1007/978-3-540-34514-5`.
* Jonas Kusch, Steffen Schotthöfer, Alexandra Walter, *An Augmented Backward-Corrected Projector
  Splitting Integrator for Dynamical Low-Rank Training*, arXiv:2502.03006 (2025) (source
  licensed under CC BY 4.0).

## Tags

telescopic descent, Robbins-Monro, perturbed gradient descent, liminf stationarity, Bochner integral
-/

public section

open Filter Finset MeasureTheory
open scoped Topology

namespace Optimization

/-! ### Bounded-range `liminf` foundations and divergent-weight vanishing -/

private lemma isCoboundedUnder_ge_of_bddAbove {u : ℕ → ℝ} (hbdd : BddAbove (Set.range u)) :
    IsCoboundedUnder (· ≥ ·) atTop u := by
  rcases hbdd with ⟨B, hB⟩
  exact (isBoundedUnder_of (r := (· ≤ ·)) ⟨B, fun t ↦ hB ⟨t, rfl⟩⟩).isCoboundedUnder_ge

private lemma isBoundedUnder_ge_of_nonneg {u : ℕ → ℝ} (hu : ∀ t, 0 ≤ u t) :
    IsBoundedUnder (· ≥ ·) atTop u :=
  isBoundedUnder_of (r := (· ≥ ·)) ⟨0, hu⟩

/-- On conditionally complete `ℝ`, any nonnegative sequence `u : ℕ → ℝ` whose range is bounded
above has nonnegative lower limit `0 ≤ Filter.liminf u Filter.atTop`. -/
theorem liminf_nonneg_of_nonneg_of_bddAbove {u : ℕ → ℝ} (hu : ∀ t, 0 ≤ u t)
    (hbdd : BddAbove (Set.range u)) :
    0 ≤ liminf u atTop :=
  le_liminf_of_le (isCoboundedUnder_ge_of_bddAbove hbdd) (Filter.Eventually.of_forall hu)

/-- On conditionally complete `ℝ`, any sequence `u : ℕ → ℝ` satisfying `0 ≤ u t` and `u t ≤ B`
for all `t` obeys `Filter.liminf u Filter.atTop ≤ B`. -/
theorem liminf_le_of_nonneg_of_le {u : ℕ → ℝ} {B : ℝ} (hu : ∀ t, 0 ≤ u t)
    (hB : ∀ t, u t ≤ B) :
    liminf u atTop ≤ B :=
  liminf_le_of_frequently_le (Filter.Eventually.of_forall hB).frequently
    (isBoundedUnder_ge_of_nonneg hu)

/-- If `h : ℕ → ℝ` is nonnegative and non-summable, `u : ℕ → ℝ` is nonnegative, and the tail
weighted partial sums `∑ t ∈ Finset.Ico N₀ T, h t * u t` are uniformly bounded above, then `u t`
falls strictly below every `ε > 0` infinitely often. -/
theorem frequently_lt_of_sum_Ico_mul_le {h u : ℕ → ℝ}
    (hh_nonneg : ∀ t, 0 ≤ h t) (hh_div : ¬ Summable h) (hu_nonneg : ∀ t, 0 ≤ u t)
    (hsum : ∃ N₀ M, ∀ T ≥ N₀, ∑ t ∈ Ico N₀ T, h t * u t ≤ M) {ε : ℝ} (hε : 0 < ε) :
    ∃ᶠ t in atTop, u t < ε := by
  by_contra h_not_freq
  rw [Filter.not_frequently] at h_not_freq
  have h_ev : ∀ᶠ t in atTop, ε ≤ u t := h_not_freq.mono fun _ ht ↦ not_lt.mp ht
  rcases Filter.eventually_atTop.mp h_ev with ⟨N₁, hN₁⟩
  rcases hsum with ⟨N₀, M, hM⟩
  let N := max N₀ N₁
  have hN₀ : N₀ ≤ N := le_max_left N₀ N₁
  have hN₁_le : N₁ ≤ N := le_max_right N₀ N₁
  have h_shift_sum : Summable (fun k ↦ h (k + N)) := by
    refine summable_of_sum_range_le (fun k ↦ hh_nonneg (k + N)) (c := M / ε) fun T ↦ ?_
    rw [le_div_iff₀ hε]
    calc (∑ k ∈ range T, h (k + N)) * ε
        = ∑ k ∈ range T, h (N + k) * ε := by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ ↦ by rw [Nat.add_comm]
      _ ≤ ∑ k ∈ range T, h (N + k) * u (N + k) := Finset.sum_le_sum fun k _ ↦
          mul_le_mul_of_nonneg_left (hN₁ (N + k) (by omega)) (hh_nonneg (N + k))
      _ = ∑ t ∈ Ico N (N + T), h t * u t := by
          rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
      _ ≤ ∑ t ∈ Ico N₀ (N + T), h t * u t := Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.Ico_subset_Ico_left hN₀) fun t _ _ ↦ mul_nonneg (hh_nonneg t) (hu_nonneg t)
      _ ≤ M := hM (N + T) (by omega)
  exact hh_div ((summable_nat_add_iff N).mp h_shift_sum)

/-- Under a divergent nonnegative weight sequence `h` and nonnegative `u`, uniform boundedness of
tail weighted sums `∑ t ∈ Finset.Ico N₀ T, h t * u t` forces `u` to be cobounded above for
`Filter.liminf` at infinity (`Filter.IsCoboundedUnder (· ≥ ·) Filter.atTop u`). -/
theorem isCoboundedUnder_ge_of_sum_Ico_mul_le {h u : ℕ → ℝ}
    (hh_nonneg : ∀ t, 0 ≤ h t) (hh_div : ¬ Summable h) (hu_nonneg : ∀ t, 0 ≤ u t)
    (hsum : ∃ N₀ M, ∀ T ≥ N₀, ∑ t ∈ Ico N₀ T, h t * u t ≤ M) :
    IsCoboundedUnder (· ≥ ·) atTop u := by
  refine ⟨0, fun a ha ↦ ?_⟩
  simp only [Filter.eventually_map] at ha
  by_contra ha_pos; push Not at ha_pos
  exact (frequently_lt_of_sum_Ico_mul_le hh_nonneg hh_div hu_nonneg hsum ha_pos)
    (ha.mono fun _ ht ↦ not_lt.mpr ht)

/-- If `h : ℕ → ℝ` is nonnegative and non-summable, `u : ℕ → ℝ` is nonnegative and bounded above,
and the tail weighted partial sums `∑ t ∈ Finset.Ico N₀ T, h t * u t` are uniformly bounded above,
then `Filter.liminf u Filter.atTop = 0`. -/
theorem liminf_eq_zero_of_sum_Ico_mul_le {h u : ℕ → ℝ}
    (hh_nonneg : ∀ t, 0 ≤ h t) (hh_div : ¬ Summable h)
    (hu_nonneg : ∀ t, 0 ≤ u t) (hu_bdd : BddAbove (Set.range u))
    (hsum : ∃ N₀ M, ∀ T ≥ N₀, ∑ t ∈ Ico N₀ T, h t * u t ≤ M) :
    liminf u atTop = 0 := by
  have h_nonneg : 0 ≤ liminf u atTop := liminf_nonneg_of_nonneg_of_bddAbove hu_nonneg hu_bdd
  by_contra hne
  have hpos : 0 < liminf u atTop := lt_of_le_of_ne h_nonneg (Ne.symm hne)
  have hev : ∀ᶠ t in atTop, liminf u atTop / 2 < u t :=
    eventually_lt_of_lt_liminf (half_lt_self hpos) (isBoundedUnder_ge_of_nonneg hu_nonneg)
  exact (frequently_lt_of_sum_Ico_mul_le hh_nonneg hh_div hu_nonneg hsum (half_pos hpos))
    (hev.mono fun _ ht ↦ not_lt.mpr ht.le)

/-- Prefix-sum specialization of `Optimization.liminf_eq_zero_of_sum_Ico_mul_le`: if `h` is
nonnegative and non-summable, `u` is nonnegative and bounded above, and
`∑ t ∈ Finset.range T, h t * u t ≤ M` for all `T`, then `Filter.liminf u Filter.atTop = 0`. -/
theorem liminf_eq_zero_of_sum_range_mul_le {h u : ℕ → ℝ}
    (hh_nonneg : ∀ t, 0 ≤ h t) (hh_div : ¬ Summable h)
    (hu_nonneg : ∀ t, 0 ≤ u t) (hu_bdd : BddAbove (Set.range u))
    (hsum : ∃ M, ∀ T, ∑ t ∈ range T, h t * u t ≤ M) :
    liminf u atTop = 0 := by
  rcases hsum with ⟨M, hM⟩
  exact liminf_eq_zero_of_sum_Ico_mul_le hh_nonneg hh_div hu_nonneg hu_bdd
    ⟨0, M, fun T _ ↦ by simpa [Nat.Ico_zero_eq_range] using hM T⟩

/-! ### Robbins–Monro quadratic-penalty weights -/

private lemma exists_tail_sum_half_le_of_robbinsMonro_one_sub_mul {h u : ℕ → ℝ} {c_l : ℝ}
    (ha : ProbabilityTheory.IsRobbinsMonroStepSize h) (hu_nonneg : ∀ t, 0 ≤ u t)
    (hsum : ∃ M, ∀ T, ∑ t ∈ range T, h t * (1 - c_l * h t / 2) * u t ≤ M) :
    ∃ N₀ M', ∀ T ≥ N₀, ∑ t ∈ Ico N₀ T, (h t / 2) * u t ≤ M' := by
  rcases hsum with ⟨M, hM⟩
  have h_tendsto : Tendsto (fun t ↦ c_l * h t / 2) atTop (𝓝 0) := by
    simpa using (ha.tendsto_zero.const_mul c_l).div_const 2
  rcases Filter.eventually_atTop.mp
      (h_tendsto.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))) with ⟨N₀, hN₀⟩
  refine ⟨N₀, M - ∑ t ∈ range N₀, h t * (1 - c_l * h t / 2) * u t, fun T hT ↦ ?_⟩
  have h_split := Finset.sum_range_add_sum_Ico (fun t ↦ h t * (1 - c_l * h t / 2) * u t) hT
  have h_tail : ∑ t ∈ Ico N₀ T, h t * (1 - c_l * h t / 2) * u t ≤
      M - ∑ t ∈ range N₀, h t * (1 - c_l * h t / 2) * u t := by linarith [hM T]
  refine le_trans (Finset.sum_le_sum fun t ht ↦ ?_) h_tail
  have h_coef : 1 / 2 ≤ 1 - c_l * h t / 2 := by linarith [hN₀ t (Finset.mem_Ico.mp ht).1]
  calc (h t / 2) * u t = (h t * (1 / 2)) * u t := by ring
    _ ≤ (h t * (1 - c_l * h t / 2)) * u t :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h_coef (ha.nonneg t)) (hu_nonneg t)

private lemma not_summable_half_of_robbinsMonro {h : ℕ → ℝ}
    (ha : ProbabilityTheory.IsRobbinsMonroStepSize h) :
    ¬ Summable (fun t ↦ h t / 2) := by
  intro h_sum
  have h_eq : h = fun t ↦ 2 * (h t / 2) := by ext t; ring
  exact ha.not_summable (h_eq ▸ h_sum.mul_left 2)

/-- For any Robbins–Monro step-size sequence `h`, scalar `c_l : ℝ`, and nonnegative sequence `u`,
uniform upper boundedness of `∑ t ∈ Finset.range T, h t * (1 - c_l * h t / 2) * u t` implies that
`u t < ε` infinitely often for every `ε > 0`. -/
theorem frequently_lt_of_robbinsMonro_one_sub_mul {h u : ℕ → ℝ} {c_l : ℝ}
    (ha : ProbabilityTheory.IsRobbinsMonroStepSize h) (hu_nonneg : ∀ t, 0 ≤ u t)
    (hsum : ∃ M, ∀ T, ∑ t ∈ range T, h t * (1 - c_l * h t / 2) * u t ≤ M)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ᶠ t in atTop, u t < ε :=
  frequently_lt_of_sum_Ico_mul_le (fun t ↦ div_nonneg (ha.nonneg t) zero_le_two)
    (not_summable_half_of_robbinsMonro ha) hu_nonneg
    (exists_tail_sum_half_le_of_robbinsMonro_one_sub_mul ha hu_nonneg hsum) hε

/-- Robbins–Monro quadratic-penalty stationarity lemma: if `h` satisfies
`ProbabilityTheory.IsRobbinsMonroStepSize h`, `u` is nonnegative and bounded above, and the
quadratic-penalized sums `∑ t ∈ Finset.range T, h t * (1 - c_l * h t / 2) * u t` are uniformly
bounded above, then `Filter.liminf u Filter.atTop = 0`. -/
theorem liminf_eq_zero_of_robbinsMonro_one_sub_mul {h u : ℕ → ℝ} {c_l : ℝ}
    (ha : ProbabilityTheory.IsRobbinsMonroStepSize h)
    (hu_nonneg : ∀ t, 0 ≤ u t) (hu_bdd : BddAbove (Set.range u))
    (hsum : ∃ M, ∀ T, ∑ t ∈ range T, h t * (1 - c_l * h t / 2) * u t ≤ M) :
    liminf u atTop = 0 :=
  liminf_eq_zero_of_sum_Ico_mul_le (fun t ↦ div_nonneg (ha.nonneg t) zero_le_two)
    (not_summable_half_of_robbinsMonro ha) hu_nonneg hu_bdd
    (exists_tail_sum_half_le_of_robbinsMonro_one_sub_mul ha hu_nonneg hsum)

/-! ### Telescopic perturbed descent (deterministic and Bochner-integral forms) -/

/-- Finite-horizon telescopic descent bound for lower-bounded objectives: if `f_inf ≤ f t`,
`f (t + 1) - f t ≤ -w t * u t + δ t`, and `∑ t ∈ Finset.range T, δ t ≤ D` for all `T`, then
`∑ t ∈ Finset.range T, w t * u t ≤ f 0 - f_inf + D`. -/
theorem sum_weighted_le_of_telescopic_descent_of_bddBelow {f w u δ : ℕ → ℝ} {f_inf D : ℝ}
    (hf : ∀ t, f_inf ≤ f t) (hdesc : ∀ t, f (t + 1) - f t ≤ -w t * u t + δ t)
    (hδ : ∀ T, ∑ t ∈ range T, δ t ≤ D) (T : ℕ) :
    ∑ t ∈ range T, w t * u t ≤ f 0 - f_inf + D := by
  have h_sum := Finset.sum_le_sum fun t (_ : t ∈ range T) ↦
    (show w t * u t ≤ (f t - f (t + 1)) + δ t by linarith [hdesc t])
  rw [Finset.sum_add_distrib, Finset.sum_range_sub' f T] at h_sum
  linarith [hf T, hδ T]

/-- Finite-horizon telescopic descent bound for nonnegative objectives: if `0 ≤ f t`,
`f (t + 1) - f t ≤ -w t * u t + δ t`, and `∑ t ∈ Finset.range T, δ t ≤ D` for all `T`, then
`∑ t ∈ Finset.range T, w t * u t ≤ f 0 + D`. -/
theorem sum_weighted_le_of_telescopic_descent {f w u δ : ℕ → ℝ} {D : ℝ}
    (hf : ∀ t, 0 ≤ f t) (hdesc : ∀ t, f (t + 1) - f t ≤ -w t * u t + δ t)
    (hδ : ∀ T, ∑ t ∈ range T, δ t ≤ D) (T : ℕ) :
    ∑ t ∈ range T, w t * u t ≤ f 0 + D := by
  simpa using sum_weighted_le_of_telescopic_descent_of_bddBelow hf hdesc hδ T

/-- Uniform partial-sum bound for Robbins–Monro perturbed descent with quadratic step-size noise
`c₂ * h t ^ 2` and cumulative additive perturbation bounded by `D`. -/
theorem sum_weighted_le_of_perturbed_descent {h f u δ₁ : ℕ → ℝ} {c_l c₂ D : ℝ}
    (ha : ProbabilityTheory.IsRobbinsMonroStepSize h) (hc₂ : 0 ≤ c₂) (hf : ∀ t, 0 ≤ f t)
    (hdesc : ∀ t, f (t + 1) - f t ≤ -h t * (1 - c_l * h t / 2) * u t + δ₁ t + c₂ * h t ^ 2)
    (hδ₁ : ∀ T, ∑ t ∈ range T, δ₁ t ≤ D) (T : ℕ) :
    ∑ t ∈ range T, h t * (1 - c_l * h t / 2) * u t ≤ f 0 + D + c₂ * ∑' t, h t ^ 2 := by
  have h_tot : ∀ K, ∑ t ∈ range K, (δ₁ t + c₂ * h t ^ 2) ≤ D + c₂ * ∑' t, h t ^ 2 := fun K ↦ by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    exact add_le_add (hδ₁ K) (mul_le_mul_of_nonneg_left
      (ha.summable_sq.sum_le_tsum (range K) fun t _ ↦ sq_nonneg (h t)) hc₂)
  have h_tel := sum_weighted_le_of_telescopic_descent (w := fun t ↦ h t * (1 - c_l * h t / 2))
    (u := u) hf (fun t ↦ by linarith [hdesc t]) h_tot T
  linarith

/-- Unbounded-residual Bertsekas–Tsitsiklis perturbed descent lemma: under a Robbins–Monro
step-size schedule `h`, nonnegative objective `f`, nonnegative residual `u`, and perturbed descent
`f (t + 1) - f t ≤ -h t * (1 - c_l * h t / 2) * u t + δ₁ t + c₂ * h t ^ 2` with bounded partial
sums of `δ₁`, `u t < ε` holds infinitely often for every `ε > 0`. -/
theorem frequently_lt_of_perturbed_descent {h f u δ₁ : ℕ → ℝ} {c_l c₂ D : ℝ}
    (ha : ProbabilityTheory.IsRobbinsMonroStepSize h) (hc₂ : 0 ≤ c₂)
    (hf : ∀ t, 0 ≤ f t) (hu_nonneg : ∀ t, 0 ≤ u t)
    (hdesc : ∀ t, f (t + 1) - f t ≤ -h t * (1 - c_l * h t / 2) * u t + δ₁ t + c₂ * h t ^ 2)
    (hδ₁ : ∀ T, ∑ t ∈ range T, δ₁ t ≤ D) {ε : ℝ} (hε : 0 < ε) :
    ∃ᶠ t in atTop, u t < ε :=
  frequently_lt_of_robbinsMonro_one_sub_mul ha hu_nonneg
    ⟨f 0 + D + c₂ * ∑' t, h t ^ 2, sum_weighted_le_of_perturbed_descent ha hc₂ hf hdesc hδ₁⟩ hε

/-- Deterministic Robbins–Monro perturbed descent stationarity theorem (Bertsekas & Tsitsiklis
2000, Proposition 1): if `h` is a Robbins–Monro step-size sequence, `f` and `u` are nonnegative
with `u` bounded above, `f (t + 1) - f t ≤ -h t * (1 - c_l * h t / 2) * u t + δ₁ t + c₂ * h t ^ 2`
with `0 ≤ c₂`, and `∑ t ∈ Finset.range T, δ₁ t ≤ D` for all `T`, then
`Filter.liminf u Filter.atTop = 0`. -/
theorem liminf_eq_zero_of_perturbed_descent {h f u δ₁ : ℕ → ℝ} {c_l c₂ D : ℝ}
    (ha : ProbabilityTheory.IsRobbinsMonroStepSize h) (hc₂ : 0 ≤ c₂)
    (hf : ∀ t, 0 ≤ f t) (hu_nonneg : ∀ t, 0 ≤ u t) (hu_bdd : BddAbove (Set.range u))
    (hdesc : ∀ t, f (t + 1) - f t ≤ -h t * (1 - c_l * h t / 2) * u t + δ₁ t + c₂ * h t ^ 2)
    (hδ₁ : ∀ T, ∑ t ∈ range T, δ₁ t ≤ D) :
    liminf u atTop = 0 :=
  liminf_eq_zero_of_robbinsMonro_one_sub_mul ha hu_nonneg hu_bdd
    ⟨f 0 + D + c₂ * ∑' t, h t ^ 2, sum_weighted_le_of_perturbed_descent ha hc₂ hf hdesc hδ₁⟩

/-- Summable-perturbation specialization of `Optimization.liminf_eq_zero_of_perturbed_descent`
when `δ₁` is nonnegative and summable. -/
theorem liminf_eq_zero_of_perturbed_descent_of_summable {h f u δ₁ : ℕ → ℝ} {c_l c₂ : ℝ}
    (ha : ProbabilityTheory.IsRobbinsMonroStepSize h) (hc₂ : 0 ≤ c₂)
    (hf : ∀ t, 0 ≤ f t) (hu_nonneg : ∀ t, 0 ≤ u t) (hu_bdd : BddAbove (Set.range u))
    (hδ_nonneg : ∀ t, 0 ≤ δ₁ t) (hδ_sum : Summable δ₁)
    (hdesc : ∀ t, f (t + 1) - f t ≤ -h t * (1 - c_l * h t / 2) * u t + δ₁ t + c₂ * h t ^ 2) :
    liminf u atTop = 0 :=
  liminf_eq_zero_of_perturbed_descent ha hc₂ hf hu_nonneg hu_bdd hdesc fun T ↦
    hδ_sum.sum_le_tsum (range T) fun t _ ↦ hδ_nonneg t

/-- Finite-horizon Bochner-integral weighted stationarity bound under expected perturbed descent
on an arbitrary measure space `(Ω, μ)`. -/
theorem sum_weighted_integral_le_of_perturbed_descent
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {h : ℕ → ℝ} {F U Δ : ℕ → Ω → ℝ} {c_l c₂ D : ℝ}
    (ha : ProbabilityTheory.IsRobbinsMonroStepSize h) (hc₂ : 0 ≤ c₂) (hF : ∀ t ω, 0 ≤ F t ω)
    (hdesc : ∀ t, ∫ ω, F (t + 1) ω ∂μ - ∫ ω, F t ω ∂μ ≤
      -h t * (1 - c_l * h t / 2) * ∫ ω, U t ω ∂μ + ∫ ω, Δ t ω ∂μ + c₂ * h t ^ 2)
    (hΔ : ∀ T, ∑ t ∈ range T, ∫ ω, Δ t ω ∂μ ≤ D) (T : ℕ) :
    ∑ t ∈ range T, h t * (1 - c_l * h t / 2) * ∫ ω, U t ω ∂μ ≤
      ∫ ω, F 0 ω ∂μ + D + c₂ * ∑' t, h t ^ 2 :=
  sum_weighted_le_of_perturbed_descent ha hc₂ (fun t ↦ integral_nonneg (hF t)) hdesc hΔ T

/-- Expected-value Robbins–Monro telescopic stationarity theorem: if `F, U, Δ : ℕ → Ω → ℝ` satisfy
`0 ≤ F t ω`, `0 ≤ U t ω`, `∫ ω, U t ω ∂μ ≤ B`, the one-step expected perturbed descent inequality,
and uniform upper boundedness of cumulative expected perturbations
`∑ t ∈ Finset.range T, ∫ ω, Δ t ω ∂μ ≤ D`, then
`Filter.liminf (fun t ↦ ∫ ω, U t ω ∂μ) Filter.atTop = 0`. -/
theorem liminf_integral_eq_zero_of_perturbed_descent
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {h : ℕ → ℝ} {F U Δ : ℕ → Ω → ℝ} {c_l c₂ B D : ℝ}
    (ha : ProbabilityTheory.IsRobbinsMonroStepSize h) (hc₂ : 0 ≤ c₂)
    (hF : ∀ t ω, 0 ≤ F t ω) (hU : ∀ t ω, 0 ≤ U t ω) (hB : ∀ t, ∫ ω, U t ω ∂μ ≤ B)
    (hdesc : ∀ t, ∫ ω, F (t + 1) ω ∂μ - ∫ ω, F t ω ∂μ ≤
      -h t * (1 - c_l * h t / 2) * ∫ ω, U t ω ∂μ + ∫ ω, Δ t ω ∂μ + c₂ * h t ^ 2)
    (hΔ : ∀ T, ∑ t ∈ range T, ∫ ω, Δ t ω ∂μ ≤ D) :
    liminf (fun t ↦ ∫ ω, U t ω ∂μ) atTop = 0 :=
  liminf_eq_zero_of_perturbed_descent ha hc₂ (fun t ↦ integral_nonneg (hF t))
    (fun t ↦ integral_nonneg (hU t)) ⟨B, by rintro _ ⟨t, rfl⟩; exact hB t⟩ hdesc hΔ

/-- Almost-everywhere random-variable Robbins–Monro telescopic stationarity theorem on a
probability space `(Ω, μ)`: integrating an almost-everywhere one-step perturbed descent inequality
for integrable processes `F, U, Δ : ℕ → Ω → ℝ` yields
`Filter.liminf (fun t ↦ ∫ ω, U t ω ∂μ) Filter.atTop = 0`. -/
theorem liminf_integral_eq_zero_of_ae_perturbed_descent
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {h : ℕ → ℝ} {F U Δ : ℕ → Ω → ℝ} {c_l c₂ B D : ℝ}
    (ha : ProbabilityTheory.IsRobbinsMonroStepSize h) (hc₂ : 0 ≤ c₂)
    (hF_int : ∀ t, Integrable (F t) μ) (hU_int : ∀ t, Integrable (U t) μ)
    (hΔ_int : ∀ t, Integrable (Δ t) μ) (hF : ∀ t ω, 0 ≤ F t ω) (hU : ∀ t ω, 0 ≤ U t ω)
    (hB : ∀ t, ∫ ω, U t ω ∂μ ≤ B)
    (hdesc : ∀ t, ∀ᵐ ω ∂μ,
      F (t + 1) ω - F t ω ≤ -h t * (1 - c_l * h t / 2) * U t ω + Δ t ω + c₂ * h t ^ 2)
    (hΔ : ∀ T, ∑ t ∈ range T, ∫ ω, Δ t ω ∂μ ≤ D) :
    liminf (fun t ↦ ∫ ω, U t ω ∂μ) atTop = 0 := by
  refine liminf_integral_eq_zero_of_perturbed_descent (c_l := c_l) ha hc₂ hF hU hB (fun t ↦ ?_) hΔ
  have h_lhs : Integrable (fun ω ↦ F (t + 1) ω - F t ω) μ := (hF_int (t + 1)).sub (hF_int t)
  have h_u_scaled : Integrable (fun ω ↦ -h t * (1 - c_l * h t / 2) * U t ω) μ :=
    (hU_int t).const_mul (-h t * (1 - c_l * h t / 2))
  have h_sum1 : Integrable (fun ω ↦ -h t * (1 - c_l * h t / 2) * U t ω + Δ t ω) μ :=
    h_u_scaled.add (hΔ_int t)
  have h_const : Integrable (fun _ : Ω ↦ c₂ * h t ^ 2) μ := integrable_const (c₂ * h t ^ 2)
  have h_rhs : Integrable (fun ω ↦ -h t * (1 - c_l * h t / 2) * U t ω + Δ t ω + c₂ * h t ^ 2) μ :=
    h_sum1.add h_const
  have h_mono := integral_mono_ae h_lhs h_rhs (hdesc t)
  rw [integral_sub (hF_int (t + 1)) (hF_int t), integral_add h_sum1 h_const,
    integral_add h_u_scaled (hΔ_int t), integral_const_mul, integral_const] at h_mono
  simpa using h_mono

/-! ### Harmonic positive witness and sharpness counterexamples -/

/-- Non-degenerate harmonic witness for `Optimization.liminf_eq_zero_of_perturbed_descent` on
`ProbabilityTheory.polyStepSize 1 1 1` ($h_t = 1 / (t + 1)$) with strictly positive objective
$f_t = 2 / (t + 1)$, strictly positive stationarity residual $u_t = 1 / (t + 1) \in (0, 1]$,
curvature penalty $c_l = 1$, and quadratic variance coefficient $c_2 = 1 / 2$. -/
theorem polyStepSize_perturbed_descent_liminf_eq_zero :
    let h := ProbabilityTheory.polyStepSize 1 1 1
    let f : ℕ → ℝ := fun t ↦ 2 / ((t : ℝ) + 1)
    let u : ℕ → ℝ := ProbabilityTheory.polyStepSize 1 1 1
    ProbabilityTheory.IsRobbinsMonroStepSize h ∧ (∀ t, 0 < f t) ∧ (∀ t, 0 < u t) ∧
      BddAbove (Set.range u) ∧
      (∀ t, f (t + 1) - f t ≤ -h t * (1 - 1 * h t / 2) * u t + 0 + (1 / 2 : ℝ) * h t ^ 2) ∧
      liminf u atTop = 0 := by
  dsimp only
  have ha : ProbabilityTheory.IsRobbinsMonroStepSize (ProbabilityTheory.polyStepSize 1 1 1) :=
    ProbabilityTheory.isRobbinsMonroStepSize_polyStepSize_one zero_lt_one zero_lt_one
  have hf_pos : ∀ t : ℕ, 0 < 2 / ((t : ℝ) + 1) :=
    fun t ↦ div_pos zero_lt_two (Nat.cast_add_one_pos t)
  have hu_pos : ∀ t : ℕ, 0 < ProbabilityTheory.polyStepSize 1 1 1 t :=
    ProbabilityTheory.polyStepSize_pos zero_lt_one zero_lt_one
  have hu_bdd : BddAbove (Set.range (ProbabilityTheory.polyStepSize 1 1 1)) := by
    refine ⟨1, ?_⟩; rintro _ ⟨t, rfl⟩
    rw [ProbabilityTheory.polyStepSize_apply, Real.rpow_one, div_le_one (Nat.cast_add_one_pos t)]
    linarith [(Nat.cast_nonneg t : (0 : ℝ) ≤ t)]
  have hdesc : ∀ t : ℕ, 2 / (((t + 1 : ℕ) : ℝ) + 1) - 2 / ((t : ℝ) + 1) ≤
      -ProbabilityTheory.polyStepSize 1 1 1 t *
        (1 - 1 * ProbabilityTheory.polyStepSize 1 1 1 t / 2) *
        ProbabilityTheory.polyStepSize 1 1 1 t +
        0 + (1 / 2 : ℝ) * ProbabilityTheory.polyStepSize 1 1 1 t ^ 2 := by
    intro t
    rw [ProbabilityTheory.polyStepSize_apply, Real.rpow_one, Nat.cast_add, Nat.cast_one]
    set s : ℝ := (t : ℝ) + 1
    have hs : 0 < s := Nat.cast_add_one_pos t
    have hs1 : 0 < s + 1 := add_pos hs zero_lt_one
    have hs_ne : s ≠ 0 := hs.ne'
    have hs1_ne : s + 1 ≠ 0 := hs1.ne'
    have h_eq : (-(1 / s) * (1 - 1 * (1 / s) / 2) * (1 / s) + 0 + (1 / 2 : ℝ) * (1 / s) ^ 2) -
        (2 / (s + 1) - 2 / s) = (3 * s ^ 2 + 1) / (2 * s ^ 3 * (s + 1)) := by
      field_simp [hs_ne, hs1_ne]; ring
    have h_pos : 0 ≤ (3 * s ^ 2 + 1) / (2 * s ^ 3 * (s + 1)) :=
      div_nonneg (by nlinarith) (mul_nonneg (mul_nonneg zero_le_two (pow_nonneg hs.le 3)) hs1.le)
    linarith
  refine ⟨ha, hf_pos, hu_pos, hu_bdd, hdesc, ?_⟩
  exact liminf_eq_zero_of_perturbed_descent (f := fun t ↦ 2 / ((t : ℝ) + 1))
    (δ₁ := fun _ ↦ 0) (c_l := 1) (D := 0) ha (by norm_num) (fun t ↦ (hf_pos t).le)
    (fun t ↦ (hu_pos t).le) hu_bdd hdesc fun _ ↦ by simp

/-- Sharpness of step-size non-summability (`¬ Summable h`): for summable geometric step sizes
`h t = (1 / 2) ^ t`, constant residual `u t = 1`, and nonnegative objective
`f t = 2 * (1 / 2) ^ t`, exact unperturbed descent `f (t + 1) - f t = -h t * u t` holds for all
`t`, yet `Filter.liminf u Filter.atTop = 1 ≠ 0`. -/
theorem not_liminf_eq_zero_geometric_step :
    let h : ℕ → ℝ := fun t ↦ (1 / 2 : ℝ) ^ t
    let f : ℕ → ℝ := fun t ↦ 2 * (1 / 2 : ℝ) ^ t
    let u : ℕ → ℝ := fun _ ↦ 1
    (∀ t, 0 < h t) ∧ Summable h ∧ Summable (fun t ↦ h t ^ 2) ∧ (∀ t, 0 ≤ f t) ∧
      (∀ t, 0 ≤ u t) ∧ BddAbove (Set.range u) ∧ (∀ t, f (t + 1) - f t = -h t * u t) ∧
      liminf u atTop = 1 ∧ liminf u atTop ≠ 0 := by
  dsimp only
  have hh_pos : ∀ t : ℕ, 0 < (1 / 2 : ℝ) ^ t := fun t ↦ pow_pos (by norm_num) t
  have hh_sum : Summable (fun t : ℕ ↦ (1 / 2 : ℝ) ^ t) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hh_sq : Summable (fun t : ℕ ↦ ((1 / 2 : ℝ) ^ t) ^ 2) := by
    have h_eq : (fun t : ℕ ↦ ((1 / 2 : ℝ) ^ t) ^ 2) = fun t : ℕ ↦ (1 / 4 : ℝ) ^ t := by
      ext t; rw [sq, ← mul_pow]; norm_num
    exact h_eq ▸ summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hlim : liminf (fun _ : ℕ ↦ (1 : ℝ)) atTop = 1 := liminf_const (1 : ℝ)
  exact ⟨hh_pos, hh_sum, hh_sq, fun t ↦ mul_nonneg zero_le_two (hh_pos t).le,
    fun _ ↦ zero_le_one, ⟨1, by rintro _ ⟨_, rfl⟩; exact le_rfl⟩, fun _ ↦ by ring, hlim,
    hlim.symm ▸ one_ne_zero⟩

/-- Sharpness of cumulative perturbation boundedness (`∃ D, ∀ T, ∑ t ∈ Finset.range T, δ₁ t ≤ D`):
under the Robbins–Monro schedule `h = ProbabilityTheory.polyStepSize 1 1 1`, constant objective
`f t = 0`, constant residual `u t = 1`, and non-summable additive perturbation `δ₁ = h`, one-step
perturbed descent holds at every iterate, yet `Filter.liminf u Filter.atTop = 1 ≠ 0`. -/
theorem not_liminf_eq_zero_unbounded_perturbation :
    let h := ProbabilityTheory.polyStepSize 1 1 1
    let f : ℕ → ℝ := fun _ ↦ 0
    let u : ℕ → ℝ := fun _ ↦ 1
    let δ₁ : ℕ → ℝ := h
    ProbabilityTheory.IsRobbinsMonroStepSize h ∧ (∀ t, 0 ≤ f t) ∧ (∀ t, 0 ≤ u t) ∧
      BddAbove (Set.range u) ∧
      (∀ t, f (t + 1) - f t ≤ -h t * (1 - 0 * h t / 2) * u t + δ₁ t + 0 * h t ^ 2) ∧
      (¬ ∃ D, ∀ T, ∑ t ∈ range T, δ₁ t ≤ D) ∧ liminf u atTop = 1 ∧ liminf u atTop ≠ 0 := by
  dsimp only
  have ha : ProbabilityTheory.IsRobbinsMonroStepSize (ProbabilityTheory.polyStepSize 1 1 1) :=
    ProbabilityTheory.isRobbinsMonroStepSize_polyStepSize_one zero_lt_one zero_lt_one
  have h_unbdd : ¬ ∃ D, ∀ T, ∑ t ∈ range T, ProbabilityTheory.polyStepSize 1 1 1 t ≤ D := by
    rintro ⟨D, hD⟩
    exact ha.not_summable (summable_of_sum_range_le ha.nonneg hD)
  have hlim : liminf (fun _ : ℕ ↦ (1 : ℝ)) atTop = 1 := liminf_const (1 : ℝ)
  exact ⟨ha, fun _ ↦ le_rfl, fun _ ↦ zero_le_one, ⟨1, by rintro _ ⟨_, rfl⟩; exact le_rfl⟩,
    fun _ ↦ by ring_nf; exact le_rfl, h_unbdd, hlim, hlim.symm ▸ one_ne_zero⟩

end Optimization
