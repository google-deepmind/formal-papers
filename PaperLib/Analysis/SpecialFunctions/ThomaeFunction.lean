module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Topology.Defs.Filter

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.NumberTheory.DiophantineApproximation.Basic
import Mathlib.Topology.MetricSpace.Basic

/-!
# Thomae's Function: Continuity at Irrationals and Nowhere Differentiability

This module defines Thomae's function $f \colon \mathbb{R} \to \mathbb{R}$ (also known as the
popcorn function or Riemann's function), given by $f(p/q) = 1/q$ for reduced rationals $p/q$ with
$q > 0$ and $f(x) = 0$ for irrational $x$, and establishes its basic bounds, continuity
characterization, and nowhere differentiability.

## Main declarations

* `Real.thomaeFunction`: Thomae's function on $\mathbb{R}$, sending rational $q = p/q_0$ in lowest
  terms to $1/q_0$ and irrational $x$ to $0$.
* `Real.thomaeFunction_def`: definitional unfolding of `Real.thomaeFunction`.
* `Real.thomaeFunction_rat`, `Real.thomaeFunction_int`, `Real.thomaeFunction_irrational`:
  evaluation of `Real.thomaeFunction` at rationals, integers, and irrationals.
* `Real.thomaeFunction_nonneg`, `Real.thomaeFunction_le_one`: range bounds
  $0 \le f(x) \le 1$ for all $x \in \mathbb{R}$.
* `Real.continuousAt_thomaeFunction_iff`: Thomae's function is continuous at $x \in \mathbb{R}$ if
  and only if $x$ is irrational.
* `Real.not_differentiableAt_thomaeFunction`: Thomae's function is nowhere differentiable on
  $\mathbb{R}$.

## References

* Mohsen Soltanifar, *A Classification of Elements of Function Space
  $F(\mathbb{R},\mathbb{R})$*, arXiv:2308.06297 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace Real

/-- Thomae's function on `ℝ`: sends a rational number `q` in lowest terms to `1 / q.den` and
an irrational number to `0`. -/
@[expose] def thomaeFunction (x : ℝ) : ℝ :=
  @dite ℝ (∃ q : ℚ, (q : ℝ) = x) (Classical.propDecidable _)
    (fun h ↦ (1 : ℝ) / (Classical.choose h).den) (fun _ ↦ 0)

/-- Definitional unfolding of `Real.thomaeFunction`. -/
theorem thomaeFunction_def (x : ℝ) :
    thomaeFunction x =
      @dite ℝ (∃ q : ℚ, (q : ℝ) = x) (Classical.propDecidable _)
        (fun h ↦ (1 : ℝ) / (Classical.choose h).den) (fun _ ↦ 0) :=
  rfl

/-- At a rational number `(q : ℝ)`, Thomae's function evaluates to `1 / q.den`. -/
@[simp]
theorem thomaeFunction_rat (q : ℚ) : thomaeFunction (q : ℝ) = (1 : ℝ) / q.den := by
  classical
  rw [thomaeFunction_def]
  split_ifs with h
  · have hq : Classical.choose h = q := Rat.cast_injective (Classical.choose_spec h)
    rw [hq]
  · exact absurd ⟨q, rfl⟩ h

/-- At an integer `(k : ℝ)`, Thomae's function evaluates to `1`. -/
@[simp]
theorem thomaeFunction_int (k : ℤ) : thomaeFunction (k : ℝ) = 1 := by
  have hk : (k : ℝ) = ((k : ℚ) : ℝ) := by exact_mod_cast rfl
  rw [hk, thomaeFunction_rat, Rat.den_intCast]
  norm_num

/-- At an irrational number `x`, Thomae's function evaluates to `0`. -/
theorem thomaeFunction_irrational {x : ℝ} (hx : Irrational x) : thomaeFunction x = 0 := by
  classical
  have h : ¬ ∃ q : ℚ, (q : ℝ) = x := hx
  rw [thomaeFunction_def]
  split_ifs
  rfl

/-- Thomae's function takes nonnegative values everywhere on `ℝ`. -/
theorem thomaeFunction_nonneg (x : ℝ) : 0 ≤ thomaeFunction x := by
  by_cases h : ∃ q : ℚ, (q : ℝ) = x
  · rcases h with ⟨q, rfl⟩
    rw [thomaeFunction_rat]
    positivity
  · have hx : Irrational x := h
    exact le_of_eq (thomaeFunction_irrational hx).symm

/-- Thomae's function is bounded above by `1` everywhere on `ℝ`. -/
theorem thomaeFunction_le_one (x : ℝ) : thomaeFunction x ≤ 1 := by
  by_cases h : ∃ q : ℚ, (q : ℝ) = x
  · rcases h with ⟨q, rfl⟩
    rw [thomaeFunction_rat]
    have hd : (1 : ℝ) ≤ (q.den : ℝ) := Nat.one_le_cast.mpr q.den_pos
    exact div_le_one_of_le₀ hd (by positivity)
  · have hx : Irrational x := h
    rw [thomaeFunction_irrational hx]
    exact zero_le_one

private lemma exists_pos_dist_int_div_of_irrational {x : ℝ} (hx : Irrational x) {d : ℕ}
    (hd : 0 < d) : ∃ δ > 0, ∀ k : ℤ, δ ≤ |x - (k : ℝ) / d| := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  let m : ℤ := ⌊x * d⌋
  have hm_le : (m : ℝ) / d ≤ x := (div_le_iff₀ hd_pos).mpr (Int.floor_le (x * d))
  have hlt_m1 : x < ((m + 1 : ℤ) : ℝ) / d := by
    rw [lt_div_iff₀ hd_pos, Int.cast_add, Int.cast_one]
    exact Int.lt_floor_add_one (x * d)
  have hne1 : x ≠ (m : ℝ) / d := by
    intro h
    apply hx
    refine ⟨(m : ℚ) / (d : ℚ), ?_⟩
    exact_mod_cast h.symm
  have hne2 : x ≠ ((m + 1 : ℤ) : ℝ) / d := by
    intro h
    apply hx
    refine ⟨((m + 1 : ℤ) : ℚ) / (d : ℚ), ?_⟩
    exact_mod_cast h.symm
  have h1 : 0 < x - (m : ℝ) / d := sub_pos.mpr (lt_of_le_of_ne hm_le hne1.symm)
  have h2 : 0 < ((m + 1 : ℤ) : ℝ) / d - x := sub_pos.mpr (lt_of_le_of_ne hlt_m1.le hne2)
  refine ⟨min (x - (m : ℝ) / d) (((m + 1 : ℤ) : ℝ) / d - x), lt_min h1 h2, fun k ↦ ?_⟩
  rcases le_or_gt k m with hk | hk
  · have hkd : (k : ℝ) / d ≤ (m : ℝ) / d := by gcongr
    have hsub : x - (m : ℝ) / d ≤ x - (k : ℝ) / d := sub_le_sub_left hkd x
    exact (min_le_left _ _).trans (hsub.trans (le_abs_self _))
  · have hm1 : m + 1 ≤ k := hk
    have hkd : ((m + 1 : ℤ) : ℝ) / d ≤ (k : ℝ) / d := by gcongr
    have hsub : ((m + 1 : ℤ) : ℝ) / d - x ≤ (k : ℝ) / d - x := sub_le_sub_right hkd x
    rw [abs_sub_comm]
    exact (min_le_right _ _).trans (hsub.trans (le_abs_self _))

private lemma continuousAt_thomaeFunction_of_irrational {x : ℝ} (hx : Irrational x) :
    ContinuousAt thomaeFunction x := by
  classical
  rw [Metric.continuousAt_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
  have hN_pos : 0 < N := Nat.cast_pos.mp ((div_pos zero_lt_one hε).trans hN)
  choose δ hδ_pos hδ_bound using
    fun d (hd : d ∈ Finset.Icc 1 N) ↦
      exists_pos_dist_int_div_of_irrational hx (Finset.mem_Icc.mp hd).1
  have hne : (Finset.Icc 1 N).Nonempty := ⟨1, Finset.left_mem_Icc.mpr hN_pos⟩
  let δ₀ : ℝ := (Finset.Icc 1 N).inf' hne fun d ↦
    if hd : d ∈ Finset.Icc 1 N then δ d hd else 1
  have hδ₀_pos : 0 < δ₀ := by
    rw [Finset.lt_inf'_iff]
    intro d hd
    split_ifs
    exact hδ_pos d hd
  refine ⟨δ₀, hδ₀_pos, fun y hy ↦ ?_⟩
  rw [Real.dist_eq, thomaeFunction_irrational hx, sub_zero,
    abs_of_nonneg (thomaeFunction_nonneg y)]
  by_cases hy_rat : ∃ q : ℚ, (q : ℝ) = y
  · rcases hy_rat with ⟨q, rfl⟩
    rw [thomaeFunction_rat]
    have hq_gt : N < q.den := by
      by_contra hle
      push Not at hle
      have hmem : q.den ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨q.den_pos, hle⟩
      have hδ_le : δ₀ ≤ δ q.den hmem := by
        have := Finset.inf'_le (f := fun d ↦ if hd : d ∈ Finset.Icc 1 N then δ d hd else 1) hmem
        split_ifs at this
        exact this
      have hdist_q : δ q.den hmem ≤ |x - (q : ℝ)| := by
        simpa only [Rat.cast_def] using hδ_bound q.den hmem q.num
      rw [Real.dist_eq, abs_sub_comm] at hy
      linarith
    have hq_cast : (1 / ε) < (q.den : ℝ) := hN.trans (Nat.cast_lt.mpr hq_gt)
    have hq_pos : (0 : ℝ) < q.den := Nat.cast_pos.mpr q.den_pos
    rw [div_lt_iff₀ hq_pos]
    calc
      (1 : ℝ) = ε * (1 / ε) := by field_simp
      _ < ε * (q.den : ℝ) := mul_lt_mul_of_pos_left hq_cast hε
  · have hy_irr : Irrational y := hy_rat
    rw [thomaeFunction_irrational hy_irr]
    exact hε

private lemma irrational_of_continuousAt_thomaeFunction {x : ℝ}
    (hc : ContinuousAt thomaeFunction x) : Irrational x := by
  by_contra hx
  have hrat : ∃ q : ℚ, (q : ℝ) = x := not_not.mp hx
  rcases hrat with ⟨q, rfl⟩
  rw [Metric.continuousAt_iff] at hc
  have hq_pos : (0 : ℝ) < q.den := Nat.cast_pos.mpr q.den_pos
  have hε : 0 < (1 : ℝ) / (2 * q.den) := by positivity
  obtain ⟨δ, hδ, hball⟩ := hc ((1 : ℝ) / (2 * q.den)) hε
  obtain ⟨y, hy_irr, hxy, hyx⟩ := exists_irrational_btwn (sub_lt_self (q : ℝ) hδ)
  have hdist : dist y (q : ℝ) < δ := by
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hyx), neg_sub]
    linarith
  have hlt := hball hdist
  rw [Real.dist_eq, thomaeFunction_irrational hy_irr, thomaeFunction_rat, zero_sub, abs_neg,
    abs_of_pos (by positivity)] at hlt
  have h2 : (1 : ℝ) / q.den < (1 : ℝ) / (2 * q.den) := hlt
  rw [div_lt_div_iff₀ hq_pos (by positivity)] at h2
  linarith

/-- Thomae's function is continuous at `x : ℝ` if and only if `x` is irrational. -/
theorem continuousAt_thomaeFunction_iff (x : ℝ) : ContinuousAt thomaeFunction x ↔ Irrational x :=
  ⟨irrational_of_continuousAt_thomaeFunction, continuousAt_thomaeFunction_of_irrational⟩

private lemma deriv_thomaeFunction_eq_zero_of_irrational {x : ℝ} (hx : Irrational x)
    (hd : DifferentiableAt ℝ thomaeFunction x) : deriv thomaeFunction x = 0 := by
  set L : ℝ := deriv thomaeFunction x
  have hslope := Metric.tendsto_nhdsWithin_nhds.mp (hasDerivAt_iff_tendsto_slope.mp hd.hasDerivAt)
  rw [← abs_eq_zero]
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (abs_nonneg L)
  rw [zero_add]
  obtain ⟨δ, hδ, hball⟩ := hslope ε hε
  obtain ⟨y, hy_irr, hxy, hyx⟩ := exists_irrational_btwn (lt_add_of_pos_right x hδ)
  have hy_ne : y ∈ ({x}ᶜ : Set ℝ) := Set.mem_compl_singleton_iff.mpr hxy.ne'
  have hdist : dist y x < δ := by
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hxy)]
    linarith
  have hclose := hball hy_ne hdist
  rw [Real.dist_eq, slope_def_field, thomaeFunction_irrational hy_irr,
    thomaeFunction_irrational hx, sub_self, zero_div, zero_sub, abs_neg] at hclose
  exact hclose.le

/-- Thomae's function is nowhere differentiable on `ℝ`. -/
theorem not_differentiableAt_thomaeFunction (x : ℝ) : ¬ DifferentiableAt ℝ thomaeFunction x := by
  intro hd
  have hx : Irrational x := (continuousAt_thomaeFunction_iff x).mp hd.continuousAt
  have hderiv : deriv thomaeFunction x = 0 := deriv_thomaeFunction_eq_zero_of_irrational hx hd
  have hslope := Metric.tendsto_nhdsWithin_nhds.mp (hasDerivAt_iff_tendsto_slope.mp hd.hasDerivAt)
  rw [hderiv] at hslope
  obtain ⟨δ, hδ, hball⟩ := hslope (1 / 2) (by norm_num)
  obtain ⟨N, hN⟩ := exists_nat_gt (max 2 (1 / δ))
  have hN_gt2 : (2 : ℝ) < N := (le_max_left _ _).trans_lt hN
  have hN_gt_inv : 1 / δ < N := (le_max_right _ _).trans_lt hN
  have hN_pos : 0 < N := Nat.cast_pos.mp ((by norm_num : (0 : ℝ) < 2).trans hN_gt2)
  obtain ⟨q, hq_approx, _⟩ := Real.exists_rat_abs_sub_le_and_den_le x hN_pos
  have hqx_ne : (q : ℝ) ≠ x := by
    intro h
    exact hx ⟨q, h⟩
  have hq_den_pos : (0 : ℝ) < q.den := Nat.cast_pos.mpr q.den_pos
  have hN_real_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
  have hqx_le : |(q : ℝ) - x| ≤ 1 / (((N : ℝ) + 1) * q.den) := by
    rw [abs_sub_comm]
    exact hq_approx
  have hqx_lt_δ : |(q : ℝ) - x| < δ := by
    have h1 : 1 / (((N : ℝ) + 1) * q.den) ≤ 1 / N := by
      apply div_le_div_of_nonneg_left zero_le_one hN_real_pos
      have : (1 : ℝ) ≤ q.den := Nat.one_le_cast.mpr q.den_pos
      nlinarith
    have h2 : 1 / (N : ℝ) < δ := by
      rw [div_lt_iff₀ hN_real_pos]
      have := (div_lt_iff₀ hδ).mp hN_gt_inv
      linarith
    exact hqx_le.trans_lt (h1.trans_lt h2)
  have hclose := hball (Set.mem_compl_singleton_iff.mpr hqx_ne)
    (by simpa only [Real.dist_eq] using hqx_lt_δ)
  rw [Real.dist_eq, slope_def_field, thomaeFunction_rat, thomaeFunction_irrational hx, sub_zero,
    sub_zero, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 1 / (q.den : ℝ))] at hclose
  rw [div_lt_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hqx_ne))] at hclose
  have hcontra : (1 : ℝ) / q.den < 1 / (2 * (((N : ℝ) + 1) * q.den)) := by
    calc
      (1 : ℝ) / q.den < (1 / 2) * |(q : ℝ) - x| := hclose
      _ ≤ (1 / 2) * (1 / (((N : ℝ) + 1) * q.den)) := by gcongr
      _ = 1 / (2 * (((N : ℝ) + 1) * q.den)) := one_div_mul_one_div 2 (((N : ℝ) + 1) * q.den)
  rw [div_lt_div_iff₀ hq_den_pos (by positivity)] at hcontra
  nlinarith

end Real
