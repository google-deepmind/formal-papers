/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/

module

public import Mathlib.Analysis.Complex.Basic
public import PaperLib.NumberTheory.Analytic.CircleMethod.DiagonalQuadTheta
public import PaperLib.NumberTheory.Analytic.CircleMethod.QuaternaryKloosterman
public import PaperLib.NumberTheory.Analytic.CircleMethod.QuaternaryKloostermanInv
public import PaperLib.NumberTheory.Analytic.RomanoffSumset.FareyDissection

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Farey Arc Estimates for Diagonal Quaternary Theta Series

Supporting analytic bounds for the Kloosterman circle method on general diagonal quaternary
quadratic forms $\sum_{j=0}^{3} a_j x_j^2$ ($a_j \in \mathbb{Z} \setminus \{0\}$):
1. Divisor-weighted $\gcd(q, M)^{1/4} q^{-\alpha}$ tail and partial sum bounds.
2. Dominated-convergence Poisson expansion of `diagIntegrand` on sub-intervals of Farey arcs.
3. Uniform core discrepancy bound `norm_core_sub_main_le` and outer Farey sliver bound
   `norm_sliverSum_le`.

## Main definitions

- `PaperLib.NumberTheory.Analytic.CircleMethod.diagIntegrand`: circle-method integrand
  $\prod_{j=0}^{3} \vartheta_{a_j}(Y; \alpha) e(-m\alpha)$.
- `PaperLib.NumberTheory.Analytic.CircleMethod.sliverSum`: outer Farey sliver integral sum at
  denominator $q$ on the left or right side.

## Main results

- `PaperLib.NumberTheory.Analytic.CircleMethod.summable_gcd_rpow_div_rpow`: summability of
  $\gcd(q, M)^{1/4} q^{-\alpha}$ for $\alpha > 1$.
- `PaperLib.NumberTheory.Analytic.CircleMethod.tsum_tail_gcd_rpow_le`: tail bound for $q > Q$.
- `PaperLib.NumberTheory.Analytic.CircleMethod.sum_Icc_gcd_rpow_le`: partial-sum bound for
  $1 \le q \le Q$ and $0 < \alpha < 1$.
- `PaperLib.NumberTheory.Analytic.CircleMethod.diagIntegrand_continuous`,
  `PaperLib.NumberTheory.Analytic.CircleMethod.diagIntegrand_periodic`: continuity and
  $1$-periodicity of `diagIntegrand`.
- `PaperLib.NumberTheory.Analytic.CircleMethod.integral_diagIntegrand_fareyArc_eq`:
  decomposition of the Farey-arc integral sum into symmetric core and left/right slivers.
- `PaperLib.NumberTheory.Analytic.CircleMethod.norm_core_sub_main_le`: uniform $q$-by-$q$
  core discrepancy bound.
- `PaperLib.NumberTheory.Analytic.CircleMethod.norm_sliverSum_le`: uniform outer Farey sliver
  bound.

## References

- H. D. Kloosterman, *On the representation of numbers in the form $ax^2 + by^2 + cz^2 + dt^2$*,
  Acta Mathematica 49 (1926), 407–464.
- R. C. Vaughan, *The Hardy-Littlewood Method*, 2nd ed., Cambridge Tracts in Mathematics 125,
  Cambridge University Press, 1997 (DOI: `10.1017/cbo9780511470929`).

All declarations are proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).
* Xiao-Hui Yan, Ya-Ting Xu, *A necessary condition for a Romanoff type theorem*,
  arXiv:2610.28237 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.NumberTheory.Analytic.CircleMethod

open Filter Finset MeasureTheory
open PaperLib.NumberTheory.RomanoffSumset

/-! ### 1. Elementary Series, Integral, and Divisor-Sum Estimates -/

private lemma prod4_le_prod4 {f g : Fin 4 → ℝ} (hf : ∀ j, 0 ≤ f j) (hfg : ∀ j, f j ≤ g j) :
    ∏ j : Fin 4, f j ≤ ∏ j : Fin 4, g j := by
  have hg : ∀ j, 0 ≤ g j := fun j ↦ (hf j).trans (hfg j)
  rw [Fin.prod_univ_four, Fin.prod_univ_four]
  exact mul_le_mul (mul_le_mul (mul_le_mul (hfg 0) (hfg 1) (hf 1) (hg 0)) (hfg 2) (hf 2)
    (mul_nonneg (hg 0) (hg 1))) (hfg 3) (hf 3) (mul_nonneg (mul_nonneg (hg 0) (hg 1)) (hg 2))

private lemma one_le_prod4 {f : Fin 4 → ℝ} (hf : ∀ j, 1 ≤ f j) : 1 ≤ ∏ j : Fin 4, f j := by
  simpa using prod4_le_prod4 (f := fun _ ↦ (1 : ℝ)) (fun _ ↦ zero_le_one) hf

private def equivFin4Int : (Fin 4 → ℤ) ≃ (ℤ × ℤ) × (ℤ × ℤ) :=
  { toFun := fun x ↦ ((x 0, x 1), (x 2, x 3))
    invFun := fun p j ↦ match j with
      | ⟨0, _⟩ => p.1.1 | ⟨1, _⟩ => p.1.2 | ⟨2, _⟩ => p.2.1 | ⟨3, _⟩ => p.2.2
    left_inv := fun x ↦ by ext j; fin_cases j <;> rfl
    right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl }

private lemma hasSum_fin4_prod {R : Type*} [NormedCommRing R] [NormMulClass R] [CompleteSpace R]
    {f : Fin 4 → ℤ → R} {s : Fin 4 → R}
    (hnorm : ∀ j, Summable (fun n ↦ ‖f j n‖)) (hs : ∀ j, HasSum (f j) (s j)) :
    HasSum (fun x : Fin 4 → ℤ ↦ ∏ j : Fin 4, f j (x j)) (∏ j : Fin 4, s j) := by
  have hnn : ∀ j, Summable (fun n ↦ ‖‖f j n‖‖) := fun j ↦
    (hnorm j).congr fun n ↦ (Real.norm_of_nonneg (norm_nonneg _)).symm
  have h01_hs : HasSum (fun p : ℤ × ℤ ↦ f 0 p.1 * f 1 p.2) (s 0 * s 1) :=
    (hs 0).mul (hs 1) (summable_mul_of_summable_norm (hnorm 0) (hnorm 1))
  have h23_hs : HasSum (fun p : ℤ × ℤ ↦ f 2 p.1 * f 3 p.2) (s 2 * s 3) :=
    (hs 2).mul (hs 3) (summable_mul_of_summable_norm (hnorm 2) (hnorm 3))
  have h01_norm : Summable (fun p : ℤ × ℤ ↦ ‖f 0 p.1 * f 1 p.2‖) :=
    (summable_mul_of_summable_norm (hnn 0) (hnn 1)).congr fun p ↦ (norm_mul _ _).symm
  have h23_norm : Summable (fun p : ℤ × ℤ ↦ ‖f 2 p.1 * f 3 p.2‖) :=
    (summable_mul_of_summable_norm (hnn 2) (hnn 3)).congr fun p ↦ (norm_mul _ _).symm
  have h0123_hs : HasSum
      (fun p : (ℤ × ℤ) × (ℤ × ℤ) ↦ (f 0 p.1.1 * f 1 p.1.2) * (f 2 p.2.1 * f 3 p.2.2))
      ((s 0 * s 1) * (s 2 * s 3)) :=
    h01_hs.mul h23_hs (summable_mul_of_summable_norm h01_norm h23_norm)
  rw [show (s 0 * s 1) * (s 2 * s 3) = ∏ j : Fin 4, s j by rw [Fin.prod_univ_four]; ring]
    at h0123_hs
  refine ((equivFin4Int.hasSum_iff).mpr h0123_hs).congr_fun fun x ↦ ?_
  rw [Fin.prod_univ_four]; simp only [Function.comp_apply, equivFin4Int, Equiv.coe_fn_mk]; ring

private lemma summable_exp_neg_sq_div {c : ℝ} (hc : 0 < c) :
    Summable (fun n : ℤ ↦ Real.exp (-(n : ℝ) ^ 2 / c)) := by
  have hnat : Summable (fun n : ℕ ↦ Real.exp (-((n : ℝ) ^ 2) / c)) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ (Real.exp_pos _).le) (fun n ↦ ?_)
      (summable_geometric_of_lt_one (Real.exp_pos _).le
        (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (inv_pos.mpr hc))))
    rw [← Real.exp_natCast_mul]; refine Real.exp_le_exp.mpr ?_
    have hn : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
      rcases n with _ | k
      · simp
      · have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
        nlinarith
    have hle : (n : ℝ) * c⁻¹ ≤ (n : ℝ) ^ 2 * c⁻¹ :=
      mul_le_mul_of_nonneg_right hn (inv_nonneg.mpr hc.le)
    linarith [show -(n : ℝ) ^ 2 / c = -((n : ℝ) ^ 2 * c⁻¹) by ring,
      show (n : ℝ) * -c⁻¹ = -((n : ℝ) * c⁻¹) by ring]
  exact summable_int_iff_summable_nat_and_neg.mpr
    ⟨hnat, by simpa [Int.cast_neg, Int.cast_natCast, neg_sq] using hnat⟩

private lemma rpow_neg_step_le {α : ℝ} (hα0 : 0 < α) (hα1 : α ≠ 1) {m : ℕ} (hm : 1 ≤ m) :
    ((m + 1 : ℕ) : ℝ) ^ (-α) ≤
      (1 / (1 - α)) * (((m + 1 : ℕ) : ℝ) ^ (1 - α) - (m : ℝ) ^ (1 - α)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  let g : ℝ → ℝ := fun t ↦ (1 / (1 - α)) * t ^ (1 - α)
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g (fun x ↦ x ^ (-α))
    (by push_cast; linarith : (m : ℝ) < ((m + 1 : ℕ) : ℝ))
    (ContinuousOn.mul continuousOn_const (ContinuousOn.rpow_const continuousOn_id
      fun x hx ↦ Or.inl (lt_of_lt_of_le hm_pos hx.1).ne'))
    (fun x hx ↦ by
      have hx_pos : 0 < x := lt_trans hm_pos hx.1
      convert (Real.hasDerivAt_rpow_const (Or.inl hx_pos.ne') (p := 1 - α)).const_mul
        (1 / (1 - α)) using 1
      have hne : 1 - α ≠ 0 := sub_ne_zero.mpr hα1.symm; field_simp [hne]; congr 1; ring)
  rw [show ((m + 1 : ℕ) : ℝ) - (m : ℝ) = 1 by push_cast; ring, div_one] at hslope
  have hc_pos : 0 < c := lt_trans hm_pos hc.1
  have hmono : ((m + 1 : ℕ) : ℝ) ^ (-α) ≤ c ^ (-α) := by
    rw [Real.rpow_neg (by positivity), Real.rpow_neg hc_pos.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos hc_pos _) (Real.rpow_le_rpow hc_pos.le hc.2.le hα0.le)
  dsimp [g] at hslope; linarith

private lemma sum_Icc_rpow_neg_le {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (N : ℕ) :
    (∑ r ∈ Finset.Icc 1 N, (r : ℝ) ^ (-α)) ≤ (1 / (1 - α)) * (N : ℝ) ^ (1 - α) := by
  induction N with
  | zero => simp [Real.zero_rpow (by linarith : (1 - α) ≠ 0)]
  | succ n ih =>
    rw [show Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega, Finset.sum_insert (by simp)]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp only [zero_add, Nat.cast_one, Real.one_rpow, mul_one,
        Finset.Icc_eq_empty (by omega : ¬ 1 ≤ 0), Finset.sum_empty, add_zero]
      exact (le_div_iff₀ (by linarith)).mpr (by linarith)
    · linarith [rpow_neg_step_le hα0 hα1.ne hn]

private lemma tsum_nat_add_rpow_neg_le {α : ℝ} (hα : 1 < α) {K : ℕ} (hK : 1 ≤ K) :
    Summable (fun k : ℕ ↦ ((k + K : ℕ) : ℝ) ^ (-α)) ∧
    (∑' k : ℕ, ((k + K : ℕ) : ℝ) ^ (-α)) ≤ (1 + 1 / (α - 1)) * (K : ℝ) ^ (1 - α) := by
  have hsum : Summable (fun k : ℕ ↦ ((k + K : ℕ) : ℝ) ^ (-α)) :=
    ((summable_nat_add_iff K).mpr (Real.summable_nat_rpow_inv.mpr hα)).congr fun k ↦ by
      simp only [Real.rpow_neg (Nat.cast_nonneg _)]
  refine ⟨hsum, hsum.tsum_le_of_sum_range_le fun N ↦ ?_⟩
  cases N with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty]
    exact mul_nonneg (by positivity) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  | succ M =>
    rw [Finset.sum_range_succ']
    have h0 : ((0 + K : ℕ) : ℝ) ^ (-α) ≤ (K : ℝ) ^ (1 - α) := by
      simpa only [zero_add] using
        Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hK) (by linarith)
    have htel : (∑ k ∈ Finset.range M, ((k + 1 + K : ℕ) : ℝ) ^ (-α)) ≤
        (1 / (α - 1)) * ((K : ℝ) ^ (1 - α) - ((M + K : ℕ) : ℝ) ^ (1 - α)) := by
      induction M with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ]
        have hs := rpow_neg_step_le (by linarith : 0 < α) (by linarith : α ≠ 1)
          (by omega : 1 ≤ m + K)
        rw [show m + K + 1 = m + 1 + K by omega,
          show (1 : ℝ) / (1 - α) *
              (((m + 1 + K : ℕ) : ℝ) ^ (1 - α) - ((m + K : ℕ) : ℝ) ^ (1 - α)) =
            (1 / (α - 1)) *
              (((m + K : ℕ) : ℝ) ^ (1 - α) - ((m + 1 + K : ℕ) : ℝ) ^ (1 - α)) by
            have h1 : α - 1 ≠ 0 := by linarith
            have h2 : 1 - α ≠ 0 := by linarith
            field_simp [h1, h2]; ring] at hs
        linarith
    have hnn : 0 ≤ (1 / (α - 1)) * ((M + K : ℕ) : ℝ) ^ (1 - α) :=
      mul_nonneg (by positivity) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    linarith

private lemma two_add_log_le_rpow {q : ℕ} (hq : 1 ≤ q) {ε : ℝ} (hε : 0 < ε) :
    2 + Real.log (q : ℝ) ≤ (2 + 1 / ε) * (q : ℝ) ^ ε := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hp1 : (1 : ℝ) ≤ (q : ℝ) ^ ε := Real.one_le_rpow (by exact_mod_cast hq) hε.le
  have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hq_pos ε)
  rw [Real.log_rpow hq_pos] at h1
  have hlog : Real.log (q : ℝ) ≤ (1 / ε) * (q : ℝ) ^ ε := by
    rw [one_div_mul_eq_div, le_div_iff₀ hε]; linarith
  nlinarith

/-- Summability of `gcd(q, M)^(1/4) * q^(-α)` over `q ≥ 1` for `α > 1` and `M ≥ 1`. -/
theorem summable_gcd_rpow_div_rpow {α : ℝ} (hα : 1 < α) {M : ℕ} (hM : 1 ≤ M) :
    Summable (fun q : ℕ ↦ if q = 0 then (0 : ℝ) else
      ((Nat.gcd q M : ℕ) : ℝ) ^ ((1 : ℝ) / 4) * (q : ℝ) ^ (-α)) := by
  have hd_sum : ∀ d ∈ M.divisors, Summable (fun q : ℕ ↦
      if q ≠ 0 ∧ d ∣ q then (d : ℝ) ^ ((1 : ℝ) / 4) * (q : ℝ) ^ (-α) else 0) := fun d hd ↦ by
    have hd_pos : 1 ≤ d := Nat.pos_of_mem_divisors hd
    have hd_rpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
    have hinj : Function.Injective (fun k : ℕ ↦ d * (k + 1)) := fun a b h ↦ by
      have := Nat.eq_of_mul_eq_mul_left hd_pos h; omega
    have hsupp : ∀ q : ℕ, q ∉ Set.range (fun k : ℕ ↦ d * (k + 1)) →
        (if q ≠ 0 ∧ d ∣ q then (d : ℝ) ^ ((1 : ℝ) / 4) * (q : ℝ) ^ (-α) else 0) = 0 :=
      fun q hq ↦ by
        split_ifs with h
        · rcases h with ⟨hq0, ⟨r, rfl⟩⟩
          have hr : 1 ≤ r := Nat.pos_of_ne_zero fun hr0 ↦ hq0 (by simp [hr0])
          exact False.elim (hq ⟨r - 1, by dsimp only; rw [Nat.sub_add_cancel hr]⟩)
        · rfl
    have hg : Summable (fun k : ℕ ↦
        (d : ℝ) ^ ((1 : ℝ) / 4 - α) * ((k + 1 : ℕ) : ℝ) ^ (-α)) :=
      (tsum_nat_add_rpow_neg_le hα (K := 1) le_rfl).1.mul_left _
    refine (Function.Injective.summable_iff hinj hsupp).mp (hg.congr fun k ↦ ?_)
    have hne0 : d * (k + 1) ≠ 0 := by positivity
    simp only [Function.comp_apply, hne0, ne_eq, not_false_eq_true, dvd_mul_right, and_self,
      ↓reduceIte, Nat.cast_mul, Real.mul_rpow hd_rpos.le (Nat.cast_nonneg _),
      sub_eq_add_neg, Real.rpow_add hd_rpos, mul_assoc]
  refine Summable.of_nonneg_of_le (fun q ↦ by split_ifs <;> positivity) (fun q ↦ ?_)
    (summable_sum hd_sum)
  by_cases hq0 : q = 0
  · subst hq0; simp
  · simp only [hq0, ↓reduceIte]
    have hmem : Nat.gcd q M ∈ M.divisors := Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right q M, by omega⟩
    simpa [hq0, Nat.gcd_dvd_left] using Finset.single_le_sum (f := fun d ↦
        if q ≠ 0 ∧ d ∣ q then (d : ℝ) ^ ((1 : ℝ) / 4) * (q : ℝ) ^ (-α) else 0)
      (fun _ _ ↦ by split_ifs <;> positivity) hmem

/-- Tail bound for `∑_{q > Q} gcd(q, M)^(1/4) * q^(-α)` when `α > 1` and `Q, M ≥ 1`. -/
theorem tsum_tail_gcd_rpow_le {α : ℝ} (hα : 1 < α) {Q M : ℕ} (hQ : 1 ≤ Q) (hM : 1 ≤ M) :
    (∑' k : ℕ, ((Nat.gcd (k + Q + 1) M : ℕ) : ℝ) ^ ((1 : ℝ) / 4) *
      ((k + Q + 1 : ℕ) : ℝ) ^ (-α)) ≤
      (1 + 1 / (α - 1)) * (Q : ℝ) ^ (1 - α) * ∑ d ∈ M.divisors, (d : ℝ) ^ (-(3 : ℝ) / 4) := by
  have hQ_rpos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ
  have hM0 : M ≠ 0 := by omega
  let f : ℕ → ℕ → ℝ := fun d k ↦
    if d ∣ (k + Q + 1) then (d : ℝ) ^ ((1 : ℝ) / 4) * ((k + Q + 1 : ℕ) : ℝ) ^ (-α) else 0
  have hd_bound : ∀ d ∈ M.divisors, Summable (f d) ∧
      (∑' k : ℕ, f d k) ≤ (1 + 1 / (α - 1)) * (Q : ℝ) ^ (1 - α) * (d : ℝ) ^ (-(3 : ℝ) / 4) := by
    intro d hd
    have hd_pos : 1 ≤ d := Nat.pos_of_mem_divisors hd
    have hd_rpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
    let K : ℕ := Q / d + 1
    have hK_gt : Q < d * K := by
      dsimp [K]; rw [mul_add, mul_one, mul_comm d (Q / d)]
      exact Nat.lt_div_mul_add (a := Q) hd_pos
    have hts := tsum_nat_add_rpow_neg_le hα (K := K) (Nat.succ_le_succ (Nat.zero_le _))
    let g : ℕ → ℝ := fun j ↦ (d : ℝ) ^ ((1 : ℝ) / 4 - α) * ((j + K : ℕ) : ℝ) ^ (-α)
    let φ : ℕ → ℕ := fun j ↦ d * (j + K) - (Q + 1)
    have hφ_add : ∀ j : ℕ, φ j + Q + 1 = d * (j + K) := fun j ↦ by
      have : d * K ≤ d * (j + K) := Nat.mul_le_mul_left d (by omega); dsimp [φ]; omega
    have hφ_inj : Function.Injective φ := fun a b h ↦ by
      have h1 : d * (a + K) = d * (b + K) := by rw [← hφ_add a, h, hφ_add b]
      exact Nat.add_right_cancel (Nat.eq_of_mul_eq_mul_left hd_pos h1)
    have hsupp : ∀ k : ℕ, k ∉ Set.range φ → f d k = 0 := fun k hk ↦ by
      dsimp [f]; split_ifs with hdvd
      · rcases hdvd with ⟨r, hr⟩
        have hrK : K ≤ r := by
          have : Q / d < r := (Nat.div_lt_iff_lt_mul hd_pos).mpr (by nlinarith)
          dsimp [K]; omega
        exact False.elim (hk ⟨r - K, by dsimp [φ]; rw [Nat.sub_add_cancel hrK]; omega⟩)
      · rfl
    have hfg : ∀ j : ℕ, f d (φ j) = g j := fun j ↦ by
      dsimp [f, g]; simp only [hφ_add j, dvd_mul_right, ↓reduceIte]
      rw [Nat.cast_mul, Real.mul_rpow hd_rpos.le (Nat.cast_nonneg _), sub_eq_add_neg,
        Real.rpow_add hd_rpos, mul_assoc]
    refine ⟨(Function.Injective.summable_iff hφ_inj hsupp).mp
      ((hts.1.mul_left _).congr fun j ↦ (hfg j).symm), ?_⟩
    rw [← hφ_inj.tsum_eq (fun k hk ↦ by_contra fun hne ↦ hk (hsupp k hne)),
      tsum_congr hfg, tsum_mul_left]
    have hqd : (Q : ℝ) / (d : ℝ) ≤ (K : ℝ) := (div_le_iff₀ hd_rpos).mpr (by
      rw [mul_comm]; exact_mod_cast hK_gt.le)
    have hK_le : (K : ℝ) ^ (1 - α) ≤ ((Q : ℝ) / (d : ℝ)) ^ (1 - α) := by
      rw [show 1 - α = -(α - 1) by ring, Real.rpow_neg (Nat.cast_nonneg _),
        Real.rpow_neg (by positivity)]
      exact inv_anti₀ (Real.rpow_pos_of_pos (by positivity) _)
        (Real.rpow_le_rpow (by positivity) hqd (by linarith))
    have hdiv_rpow : (Q : ℝ) ^ (1 - α) / (d : ℝ) ^ (1 - α) =
        (Q : ℝ) ^ (1 - α) * (d : ℝ) ^ (-(1 - α)) := by
      rw [div_eq_mul_inv, Real.rpow_neg hd_rpos.le]
    have hprod_le : (d : ℝ) ^ ((1 : ℝ) / 4 - α) * (K : ℝ) ^ (1 - α) ≤
        (Q : ℝ) ^ (1 - α) * (d : ℝ) ^ (-(3 : ℝ) / 4) := calc
      _ ≤ (d : ℝ) ^ ((1 : ℝ) / 4 - α) * ((Q : ℝ) / (d : ℝ)) ^ (1 - α) :=
            mul_le_mul_of_nonneg_left hK_le (Real.rpow_nonneg hd_rpos.le _)
      _ = (Q : ℝ) ^ (1 - α) * ((d : ℝ) ^ ((1 : ℝ) / 4 - α) * (d : ℝ) ^ (-(1 - α))) := by
            rw [Real.div_rpow hQ_rpos.le hd_rpos.le, hdiv_rpow]; ring
      _ = (Q : ℝ) ^ (1 - α) * (d : ℝ) ^ (-(3 : ℝ) / 4) := by
            rw [← Real.rpow_add hd_rpos, show (1 : ℝ) / 4 - α + -(1 - α) = -(3 : ℝ) / 4 by ring]
    calc _ ≤ (d : ℝ) ^ ((1 : ℝ) / 4 - α) * ((1 + 1 / (α - 1)) * (K : ℝ) ^ (1 - α)) :=
          mul_le_mul_of_nonneg_left hts.2 (Real.rpow_nonneg hd_rpos.le _)
      _ ≤ (1 + 1 / (α - 1)) * ((Q : ℝ) ^ (1 - α) * (d : ℝ) ^ (-(3 : ℝ) / 4)) := by
          rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left hprod_le (by positivity)
      _ = _ := by ring
  have hsum_lhs : Summable (fun k : ℕ ↦ ((Nat.gcd (k + Q + 1) M : ℕ) : ℝ) ^ ((1 : ℝ) / 4) *
      ((k + Q + 1 : ℕ) : ℝ) ^ (-α)) :=
    ((summable_nat_add_iff (Q + 1)).mpr (summable_gcd_rpow_div_rpow hα hM)).congr fun k ↦ by
      simp [show k + (Q + 1) = k + Q + 1 by omega]
  calc _ ≤ ∑' k : ℕ, ∑ d ∈ M.divisors, f d k :=
        hsum_lhs.tsum_le_tsum (fun k ↦ by
          have hmem : Nat.gcd (k + Q + 1) M ∈ M.divisors :=
            Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right _ _, hM0⟩
          simpa [f, Nat.gcd_dvd_left] using Finset.single_le_sum (f := fun d ↦ f d k)
            (fun _ _ ↦ by dsimp [f]; split_ifs <;> positivity) hmem)
          (summable_sum fun d hd ↦ (hd_bound d hd).1)
    _ = ∑ d ∈ M.divisors, ∑' k : ℕ, f d k := Summable.tsum_finsetSum fun d hd ↦ (hd_bound d hd).1
    _ ≤ ∑ d ∈ M.divisors, (1 + 1 / (α - 1)) * (Q : ℝ) ^ (1 - α) * (d : ℝ) ^ (-(3 : ℝ) / 4) :=
        Finset.sum_le_sum fun d hd ↦ (hd_bound d hd).2
    _ = _ := by rw [← Finset.mul_sum]

/-- Partial-sum bound for `∑_{1 ≤ q ≤ Q} gcd(q, M)^(1/4) * q^(-α)` when `0 < α < 1`. -/
theorem sum_Icc_gcd_rpow_le {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {Q M : ℕ}
    (hM : 1 ≤ M) :
    (∑ q ∈ Finset.Icc 1 Q, ((Nat.gcd q M : ℕ) : ℝ) ^ ((1 : ℝ) / 4) * (q : ℝ) ^ (-α)) ≤
      (1 / (1 - α)) * (Q : ℝ) ^ (1 - α) * ∑ d ∈ M.divisors, (d : ℝ) ^ (-(3 : ℝ) / 4) := by
  have h1α : 0 < 1 - α := by linarith
  have hM0 : M ≠ 0 := by omega
  let f : ℕ → ℕ → ℝ := fun d q ↦ if d ∣ q then (d : ℝ) ^ ((1 : ℝ) / 4) * (q : ℝ) ^ (-α) else 0
  have hd_le : ∀ d ∈ M.divisors, (∑ q ∈ Finset.Icc 1 Q, f d q) ≤
      (1 / (1 - α)) * (Q : ℝ) ^ (1 - α) * (d : ℝ) ^ (-(3 : ℝ) / 4) := fun d hd ↦ by
    have hd_pos : 1 ≤ d := Nat.pos_of_mem_divisors hd
    have hd_rpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
    dsimp [f]; rw [← Finset.sum_filter]
    have hbij : (∑ q ∈ (Finset.Icc 1 Q).filter (d ∣ ·),
          (d : ℝ) ^ ((1 : ℝ) / 4) * (q : ℝ) ^ (-α)) =
        (d : ℝ) ^ ((1 : ℝ) / 4 - α) * ∑ r ∈ Finset.Icc 1 (Q / d), (r : ℝ) ^ (-α) := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun q _ ↦ q / d) (fun q hq ↦ ?_) (fun q₁ h₁ q₂ h₂ heq ↦ ?_)
        (fun r hr ↦ ?_) fun q hq ↦ ?_
      · rcases Finset.mem_filter.mp hq with ⟨hI, hdq⟩; rcases Finset.mem_Icc.mp hI with ⟨h1, hQ⟩
        exact Finset.mem_Icc.mpr
          ⟨Nat.div_pos (Nat.le_of_dvd h1 hdq) hd_pos, Nat.div_le_div_right hQ⟩
      · rw [← Nat.mul_div_cancel' (Finset.mem_filter.mp h₁).2,
          ← Nat.mul_div_cancel' (Finset.mem_filter.mp h₂).2, heq]
      · rcases Finset.mem_Icc.mp hr with ⟨hr1, hrQ⟩
        exact ⟨d * r, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
          ⟨by nlinarith, (Nat.mul_le_mul_left d hrQ).trans (Nat.mul_div_le Q d)⟩,
          dvd_mul_right d r⟩, Nat.mul_div_cancel_left r hd_pos⟩
      · conv_lhs => rw [← Nat.mul_div_cancel' (Finset.mem_filter.mp hq).2]
        rw [Nat.cast_mul, Real.mul_rpow hd_rpos.le (Nat.cast_nonneg _), sub_eq_add_neg,
          Real.rpow_add hd_rpos, mul_assoc]
    rw [hbij]
    have hQd_le : ((Q / d : ℕ) : ℝ) ≤ (Q : ℝ) / (d : ℝ) :=
      (le_div_iff₀ hd_rpos).mpr (by exact_mod_cast Nat.div_mul_le_self Q d)
    have hdiv_rpow : (Q : ℝ) ^ (1 - α) / (d : ℝ) ^ (1 - α) =
        (Q : ℝ) ^ (1 - α) * (d : ℝ) ^ (-(1 - α)) := by
      rw [div_eq_mul_inv, Real.rpow_neg hd_rpos.le]
    calc _ ≤ (d : ℝ) ^ ((1 : ℝ) / 4 - α) * ((1 / (1 - α)) * ((Q / d : ℕ) : ℝ) ^ (1 - α)) :=
            mul_le_mul_of_nonneg_left (sum_Icc_rpow_neg_le hα0 hα1 (Q / d))
              (Real.rpow_nonneg hd_rpos.le _)
      _ ≤ (d : ℝ) ^ ((1 : ℝ) / 4 - α) * ((1 / (1 - α)) * ((Q : ℝ) / (d : ℝ)) ^ (1 - α)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow (Nat.cast_nonneg _) hQd_le h1α.le) (by positivity))
              (Real.rpow_nonneg hd_rpos.le _)
      _ = (1 / (1 - α)) * (Q : ℝ) ^ (1 - α) * (d : ℝ) ^ (-(3 : ℝ) / 4) := by
            rw [Real.div_rpow (Nat.cast_nonneg _) hd_rpos.le, hdiv_rpow,
              show (d : ℝ) ^ ((1 : ℝ) / 4 - α) *
                  ((1 / (1 - α)) * ((Q : ℝ) ^ (1 - α) * (d : ℝ) ^ (-(1 - α)))) =
                (1 / (1 - α)) * (Q : ℝ) ^ (1 - α) *
                  ((d : ℝ) ^ ((1 : ℝ) / 4 - α) * (d : ℝ) ^ (-(1 - α))) by ring,
              ← Real.rpow_add hd_rpos, show (1 : ℝ) / 4 - α + -(1 - α) = -(3 : ℝ) / 4 by ring]
  calc _ ≤ ∑ q ∈ Finset.Icc 1 Q, ∑ d ∈ M.divisors, f d q := Finset.sum_le_sum fun q _ ↦ by
          have hmem : Nat.gcd q M ∈ M.divisors :=
            Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right _ _, hM0⟩
          simpa [f, Nat.gcd_dvd_left] using Finset.single_le_sum (f := fun d ↦ f d q)
            (fun _ _ ↦ by dsimp [f]; split_ifs <;> positivity) hmem
    _ = ∑ d ∈ M.divisors, ∑ q ∈ Finset.Icc 1 Q, f d q := Finset.sum_comm
    _ ≤ ∑ d ∈ M.divisors, (1 / (1 - α)) * (Q : ℝ) ^ (1 - α) * (d : ℝ) ^ (-(3 : ℝ) / 4) :=
          Finset.sum_le_sum hd_le
    _ = _ := by rw [← Finset.mul_sum]

private lemma sum_Ioc_telescope_sub {f : ℕ → ℝ} {a b : ℕ} (hab : a ≤ b) :
    (∑ s ∈ Finset.Ioc a b, (f s - f (s + 1))) = f (a + 1) - f (b + 1) := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [show Finset.Ioc a (k + 1) = insert (k + 1) (Finset.Ioc a k) by
        ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega,
      Finset.sum_insert (by simp), ih]; ring

/-! ### 3. Poisson Product Identity and Termwise Integration -/

/-- Circle-method integrand $\prod_{j=0}^{3} \vartheta_{a_j}(Y;\alpha) e(-m\alpha)$. -/
@[expose] noncomputable def diagIntegrand (a : Fin 4 → ℤ) (m : ℤ) (Y α : ℝ) : ℂ :=
  (∏ j : Fin 4, diagQuadTheta (a j) Y α) *
    Complex.exp (-2 * Real.pi * Complex.I * (m : ℂ) * (α : ℂ))

private noncomputable def diagGaussProd (q : ℕ) (a : Fin 4 → ℤ) (c : ℕ) (h : Fin 4 → ℤ) : ℂ :=
  ∏ j : Fin 4, quadGaussSum q ((c : ℤ) * a j) (h j)

private noncomputable def diagLorentzianExp (q : ℕ) (a h : Fin 4 → ℤ) (m : ℤ) (Y β : ℝ) : ℂ :=
  signedLorentzian (fun j ↦ intSign (a j)) Y β *
    Complex.exp (-2 * Real.pi * Complex.I * (m : ℂ) * (β : ℂ)) *
    ∏ j : Fin 4, Complex.exp (-((Real.pi * (h j : ℂ)) ^ 2) /
      ((q : ℂ) ^ 2 * (↑((a j).natAbs : ℝ) / (Y : ℂ) ^ 2 -
        2 * Real.pi * Complex.I * (a j : ℂ) * (β : ℂ))))

/-- Continuity of `diagIntegrand` on `ℝ` for nonzero coefficients `a_j` and `Y > 0`. -/
theorem diagIntegrand_continuous {a : Fin 4 → ℤ} (ha : ∀ j, a j ≠ 0)
    {Y : ℝ} (hY : 0 < Y) (m : ℤ) : Continuous (diagIntegrand a m Y) := by
  unfold diagIntegrand; refine Continuous.mul ?_ (by fun_prop)
  have hc : ∀ j, Continuous (diagQuadTheta (a j) Y) := fun j ↦ diagQuadTheta_continuous (ha j) hY
  rw [show (fun α ↦ ∏ j : Fin 4, diagQuadTheta (a j) Y α) =
      fun α ↦ diagQuadTheta (a 0) Y α * diagQuadTheta (a 1) Y α *
        diagQuadTheta (a 2) Y α * diagQuadTheta (a 3) Y α from funext fun α ↦ Fin.prod_univ_four _]
  exact (((hc 0).mul (hc 1)).mul (hc 2)).mul (hc 3)

/-- Periodicity of `diagIntegrand` on `ℝ` for nonzero coefficients `a_j` and `Y > 0`. -/
theorem diagIntegrand_periodic {a : Fin 4 → ℤ} (ha : ∀ j, a j ≠ 0) {Y : ℝ} (hY : 0 < Y)
    (m : ℤ) : Function.Periodic (diagIntegrand a m Y) 1 := by
  let _ := ha; let _ := hY
  intro α; unfold diagIntegrand
  rw [Finset.prod_congr rfl fun j _ ↦ diagQuadTheta_periodic (a j) Y α,
    show -2 * Real.pi * Complex.I * (m : ℂ) * ((α + 1 : ℝ) : ℂ) =
      -2 * Real.pi * Complex.I * (m : ℂ) * (α : ℂ) +
        ((-m : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring,
    Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private lemma norm_exp_diagPoisson_factor_eq {q : ℕ} (hq : 1 ≤ q) {b : ℤ} (hb : b ≠ 0)
    {Y : ℝ} (hY : 0 < Y) (h : ℤ) (β : ℝ) :
    ‖Complex.exp (-((Real.pi * (h : ℂ)) ^ 2) /
      ((q : ℂ) ^ 2 * (↑(b.natAbs : ℝ) / (Y : ℂ) ^ 2 -
        2 * Real.pi * Complex.I * (b : ℂ) * (β : ℂ))))‖ =
      Real.exp (-Real.pi ^ 2 * (h : ℝ) ^ 2 * Y ^ (-2 : ℤ) /
        ((q : ℝ) ^ 2 * (b.natAbs : ℝ) * (Y ^ (-4 : ℤ) + 4 * Real.pi ^ 2 * β ^ 2))) := by
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hb0 : (b.natAbs : ℝ) ≠ 0 := by exact_mod_cast Int.natAbs_ne_zero.mpr hb
  rw [Complex.norm_exp]; congr 1
  let z : ℂ := ↑(b.natAbs : ℝ) / (Y : ℂ) ^ 2 - 2 * Real.pi * Complex.I * (b : ℂ) * (β : ℂ)
  have hcoeff : -((Real.pi * (h : ℂ)) ^ 2) / ((q : ℂ) ^ 2 * z) =
      ((-(Real.pi ^ 2 * (h : ℝ) ^ 2 / (q : ℝ) ^ 2) : ℝ) : ℂ) * z⁻¹ := by
    push_cast; simp only [div_eq_mul_inv, mul_inv]; ring
  have hY2C : (Y : ℂ) ^ 2 = (((Y ^ 2 : ℝ) : ℂ)) := by push_cast; rfl
  have hzre : z.re = (b.natAbs : ℝ) * Y ^ (-2 : ℤ) := by
    have h1 : z.re = (b.natAbs : ℝ) / Y ^ 2 := by
      dsimp [z]; rw [hY2C, Complex.div_ofReal_re]; simp [Complex.mul_re, Complex.mul_im]
    rw [h1, zpow_neg, zpow_ofNat, div_eq_mul_inv]
  have hzim : z.im = -(2 * Real.pi * (b : ℝ) * β) := by
    dsimp [z]; rw [hY2C, Complex.div_ofReal_im]; simp [Complex.mul_re, Complex.mul_im]
  have hY4 : Y ^ (-2 : ℤ) * Y ^ (-2 : ℤ) = Y ^ (-4 : ℤ) := by rw [← zpow_add₀ hY.ne']; norm_num
  have hns : Complex.normSq z =
      (b.natAbs : ℝ) ^ 2 * (Y ^ (-4 : ℤ) + 4 * Real.pi ^ 2 * β ^ 2) := by
    rw [Complex.normSq_apply, hzre, hzim]
    calc ((b.natAbs : ℝ) * Y ^ (-2 : ℤ)) * ((b.natAbs : ℝ) * Y ^ (-2 : ℤ)) +
          -(2 * Real.pi * (b : ℝ) * β) * -(2 * Real.pi * (b : ℝ) * β)
        = (b.natAbs : ℝ) ^ 2 * (Y ^ (-2 : ℤ) * Y ^ (-2 : ℤ)) +
            4 * Real.pi ^ 2 * (b : ℝ) ^ 2 * β ^ 2 := by ring
      _ = _ := by rw [hY4, show (b : ℝ) ^ 2 = (b.natAbs : ℝ) ^ 2 by simp]; ring
  rw [hcoeff, Complex.re_ofReal_mul, Complex.inv_re, hzre, hns]
  have hden : Y ^ (-4 : ℤ) + 4 * Real.pi ^ 2 * β ^ 2 ≠ 0 := by positivity
  field_simp [hq0, hb0, hden]

private lemma norm_diagLorentzianExp_eq (q : ℕ) (a h : Fin 4 → ℤ) (m : ℤ) (Y β : ℝ) :
    ‖diagLorentzianExp q a h m Y β‖ =
      ‖signedLorentzian (fun j ↦ intSign (a j)) Y β‖ *
        ∏ j : Fin 4, ‖Complex.exp (-((Real.pi * (h j : ℂ)) ^ 2) /
          ((q : ℂ) ^ 2 * (↑((a j).natAbs : ℝ) / (Y : ℂ) ^ 2 -
            2 * Real.pi * Complex.I * (a j : ℂ) * (β : ℂ))))‖ := by
  unfold diagLorentzianExp; rw [norm_mul, norm_mul, Complex.norm_exp, norm_prod]
  rw [show (-2 * Real.pi * Complex.I * (m : ℂ) * (β : ℂ)).re = 0 by
    simp [Complex.mul_re, Complex.mul_im], Real.exp_zero, mul_one]

private lemma norm_quadGaussSum_le_q (q : ℕ) (b h : ℤ) : ‖quadGaussSum q b h‖ ≤ (q : ℝ) := by
  rw [quadGaussSum_def]; exact (norm_sum_le _ _).trans (by simp)

private lemma hasSum_diagIntegrand_poisson {a : Fin 4 → ℤ} (ha : ∀ j, a j ≠ 0)
    {Y : ℝ} (hY : 0 < Y) {q : ℕ} (hq : 1 ≤ q) (c : ℕ) (m : ℤ) (β : ℝ) :
    HasSum
      (fun h : Fin 4 → ℤ ↦
        (1 / ((q : ℂ) ^ 4 * (((∏ j : Fin 4, Real.sqrt ((a j).natAbs : ℝ)) : ℝ) : ℂ))) *
          (diagGaussProd q a c h * addCharZMod q (-(c : ℤ) * m) *
            diagLorentzianExp q a h m Y β))
      (diagIntegrand a m Y ((c : ℝ) / (q : ℝ) + β)) := by
  let P_half : ℝ := ∏ j : Fin 4, Real.sqrt ((a j).natAbs : ℝ)
  let f : Fin 4 → ℤ → ℂ := fun j k ↦
    quadGaussSum q ((c : ℤ) * a j) k *
      Complex.exp (-((Real.pi * (k : ℂ)) ^ 2) /
        ((q : ℂ) ^ 2 * (↑((a j).natAbs : ℝ) / (Y : ℂ) ^ 2 -
          2 * Real.pi * Complex.I * (a j : ℂ) * (β : ℂ))))
  have hf_norm : ∀ j : Fin 4, Summable (fun k : ℤ ↦ ‖f j k‖) := fun j ↦ by
    have haj : (0 : ℝ) < ((a j).natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.mpr (ha j)
    let cj : ℝ := (q : ℝ) ^ 2 * ((a j).natAbs : ℝ) *
      (Y ^ (-4 : ℤ) + 4 * Real.pi ^ 2 * β ^ 2) / (Real.pi ^ 2 * Y ^ (-2 : ℤ))
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      ((summable_exp_neg_sq_div (c := cj) (by positivity)).mul_left (q : ℝ))
    rw [norm_mul, norm_exp_diagPoisson_factor_eq hq (ha j) hY k β]
    exact (mul_le_mul_of_nonneg_right (norm_quadGaussSum_le_q q _ k) (Real.exp_pos _).le).trans
      (le_of_eq (congrArg (fun x ↦ (q : ℝ) * Real.exp x)
        (by dsimp [cj]; field_simp [Real.pi_ne_zero])))
  have hscale := (hasSum_fin4_prod hf_norm fun j ↦
    (Summable.of_norm (hf_norm j)).hasSum).mul_left
    ((1 / ((q : ℂ) ^ 4 * (P_half : ℂ))) * (addCharZMod q (-(c : ℤ) * m) *
      (signedLorentzian (fun j ↦ intSign (a j)) Y β *
        Complex.exp (-2 * Real.pi * Complex.I * (m : ℂ) * (β : ℂ)))))
  have hval :
      (1 / ((q : ℂ) ^ 4 * (P_half : ℂ))) * (addCharZMod q (-(c : ℤ) * m) *
          (signedLorentzian (fun j ↦ intSign (a j)) Y β *
            Complex.exp (-2 * Real.pi * Complex.I * (m : ℂ) * (β : ℂ)))) *
        (∏ j : Fin 4, ∑' k : ℤ, f j k) =
      diagIntegrand a m Y ((c : ℝ) / (q : ℝ) + β) := by
    unfold diagIntegrand
    have hpois : ∀ j : Fin 4, diagQuadTheta (a j) Y ((c : ℝ) / (q : ℝ) + β) =
        (((Real.pi : ℂ) / (↑((a j).natAbs : ℝ) / (Y : ℂ) ^ 2 -
            2 * Real.pi * Complex.I * (a j : ℂ) * (β : ℂ))) ^ ((1 : ℂ) / 2) / (q : ℂ)) *
          ∑' k : ℤ, f j k := fun j ↦ by
      simpa only [f, Int.cast_natCast] using
        diagQuadTheta_poisson_at_rational (ha j) hq (c : ℤ) hY β
    simp_rw [hpois, Finset.prod_mul_distrib, Finset.prod_div_distrib, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, prod_cpow_half_diagQuad_eq ha hY β]
    have hP_ne : (P_half : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr
      fun j _ ↦ Real.sqrt_ne_zero'.mpr (by exact_mod_cast Int.natAbs_pos.mpr (ha j)))
    have hq_ne : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hexp_split : Complex.exp (-2 * Real.pi * Complex.I * (m : ℂ) *
          (((c : ℝ) / (q : ℝ) + β : ℝ) : ℂ)) =
        addCharZMod q (-(c : ℤ) * m) *
          Complex.exp (-2 * Real.pi * Complex.I * (m : ℂ) * (β : ℂ)) := by
      rw [addCharZMod_def, ← Complex.exp_add]; congr 1; push_cast; ring
    rw [hexp_split]
    have hP_eq : (((∏ j : Fin 4, Real.sqrt ((a j).natAbs : ℝ))⁻¹ : ℝ) : ℂ) =
        (P_half : ℂ)⁻¹ := by simp [P_half]
    rw [hP_eq]; field_simp [hq_ne, hP_ne]
  rw [hval] at hscale
  exact hscale.congr_fun fun h ↦ by
    simp only [f, Finset.prod_mul_distrib, diagGaussProd, diagLorentzianExp]; ring

private lemma continuous_cpow_half_inv_sub {r Y : ℝ} (hr : 0 < r) (hY : 0 < Y) (b : ℤ) :
    Continuous (fun β : ℝ ↦
      ((Real.pi : ℂ) / ((r : ℂ) / (Y : ℂ) ^ 2 - 2 * Real.pi * Complex.I * (b : ℂ) * (β : ℂ))) ^
        ((1 : ℂ) / 2)) := by
  have hY2C : (Y : ℂ) ^ 2 = (((Y ^ 2 : ℝ) : ℂ)) := by push_cast; rfl
  let g : ℝ → ℂ := fun β ↦ (r : ℂ) / (Y : ℂ) ^ 2 - 2 * Real.pi * Complex.I * (b : ℂ) * (β : ℂ)
  have hre : ∀ β : ℝ, (g β).re = r / Y ^ 2 := fun β ↦ by
    dsimp [g]; rw [hY2C, Complex.div_ofReal_re]; simp [Complex.mul_re, Complex.mul_im]
  have hne : ∀ β : ℝ, g β ≠ 0 := fun β h0 ↦ by
    have := hre β; rw [h0, Complex.zero_re] at this; exact (by positivity : 0 < r / Y ^ 2).ne this
  rw [continuous_iff_continuousAt]
  refine fun β ↦ (Continuous.div continuous_const (by fun_prop) hne).continuousAt.cpow
    continuousAt_const (Or.inl ?_)
  change 0 < ((Real.pi : ℂ) / g β).re
  rw [div_eq_mul_inv, Complex.re_ofReal_mul, Complex.inv_re, hre β]
  have := Complex.normSq_pos.mpr (hne β); positivity

private lemma signedLorentzian_eq_prod_cpow {s : Fin 4 → ℤ} (hs : ∀ j, s j ^ 2 = 1)
    {Y : ℝ} (hY : 0 < Y) (β : ℝ) :
    signedLorentzian s Y β =
      ∏ j : Fin 4,
        ((Real.pi : ℂ) / ((1 : ℂ) / (Y : ℂ) ^ 2 -
          2 * Real.pi * Complex.I * (s j : ℂ) * (β : ℂ))) ^ ((1 : ℂ) / 2) := by
  have hs_ne : ∀ j, s j ≠ 0 := fun j h0 ↦ by have := hs j; rw [h0] at this; norm_num at this
  have hpi := prod_cpow_half_diagQuad_eq hs_ne hY β
  have hnat : ∀ j, ((s j).natAbs : ℝ) = 1 := fun j ↦ by
    rcases sq_eq_one_iff.mp (hs j) with h1 | h1 <;> simp [h1]
  have hsign : (fun j ↦ intSign (s j)) = s := funext fun j ↦ by
    rcases sq_eq_one_iff.mp (hs j) with h1 | h1
    · rw [h1, intSign_eq_one_of_pos (by norm_num)]
    · rw [h1, intSign_eq_neg_one_of_neg (by norm_num)]
  simp_rw [hnat, Real.sqrt_one, Finset.prod_const_one, inv_one, Complex.ofReal_one, one_mul,
    hsign] at hpi
  exact hpi.symm

private lemma hasSum_intervalIntegral_diagIntegrand {a : Fin 4 → ℤ} (ha : ∀ j, a j ≠ 0)
    {Y : ℝ} (hY : 0 < Y) {q : ℕ} (hq : 1 ≤ q) (c : ℕ) (m : ℤ) {c₀ d₀ : ℝ} (hcd : c₀ ≤ d₀) :
    HasSum
      (fun h : Fin 4 → ℤ ↦
        (1 / ((q : ℂ) ^ 4 * (((∏ j : Fin 4, Real.sqrt ((a j).natAbs : ℝ)) : ℝ) : ℂ))) *
          (diagGaussProd q a c h * addCharZMod q (-(c : ℤ) * m) *
            ∫ β in c₀..d₀, diagLorentzianExp q a h m Y β))
      (∫ β in c₀..d₀, diagIntegrand a m Y ((c : ℝ) / (q : ℝ) + β)) := by
  let P_half : ℝ := ∏ j : Fin 4, Real.sqrt ((a j).natAbs : ℝ)
  have hP_pos : 0 < P_half := Finset.prod_pos fun j _ ↦
    Real.sqrt_pos.mpr (by exact_mod_cast Int.natAbs_pos.mpr (ha j))
  let M₀ : ℝ := max |c₀| |d₀|
  let Kconst : ℝ := (1 / ((q : ℝ) ^ 4 * P_half)) * (q : ℝ) ^ 4 * (Real.pi ^ 2 * Y ^ 4)
  let B : (Fin 4 → ℤ) → ℝ := fun h ↦ Kconst * ∏ j : Fin 4,
    Real.exp (-Real.pi ^ 2 * (h j : ℝ) ^ 2 * Y ^ (-2 : ℤ) /
      ((q : ℝ) ^ 2 * ((a j).natAbs : ℝ) * (Y ^ (-4 : ℤ) + 4 * Real.pi ^ 2 * M₀ ^ 2)))
  have hB_sum : Summable B := by
    have h1d : ∀ j : Fin 4, Summable (fun k : ℤ ↦
        Real.exp (-Real.pi ^ 2 * (k : ℝ) ^ 2 * Y ^ (-2 : ℤ) /
          ((q : ℝ) ^ 2 * ((a j).natAbs : ℝ) * (Y ^ (-4 : ℤ) + 4 * Real.pi ^ 2 * M₀ ^ 2)))) :=
      fun j ↦ by
        have haj : (0 : ℝ) < ((a j).natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.mpr (ha j)
        let cj : ℝ := (q : ℝ) ^ 2 * ((a j).natAbs : ℝ) * (Y ^ (-4 : ℤ) + 4 * Real.pi ^ 2 * M₀ ^ 2) /
          (Real.pi ^ 2 * Y ^ (-2 : ℤ))
        exact (summable_exp_neg_sq_div (c := cj) (by positivity)).congr fun k ↦
          congrArg Real.exp (by dsimp [cj]; field_simp [Real.pi_ne_zero])
    exact (hasSum_fin4_prod
      (fun j ↦ (h1d j).congr fun n ↦ (Real.norm_of_nonneg (Real.exp_pos _).le).symm)
      fun j ↦ (h1d j).hasSum).summable.mul_left Kconst
  let F : (Fin 4 → ℤ) → ℝ → ℂ := fun h β ↦
    (1 / ((q : ℂ) ^ 4 * (P_half : ℂ))) *
      (diagGaussProd q a c h * addCharZMod q (-(c : ℤ) * m) * diagLorentzianExp q a h m Y β)
  have hcont : ∀ h : Fin 4 → ℤ, Continuous (F h) := fun h ↦ by
    unfold F diagLorentzianExp
    refine Continuous.mul continuous_const (Continuous.mul continuous_const
      (Continuous.mul (Continuous.mul ?_ (by fun_prop)) ?_))
    · have hc : ∀ j : Fin 4, Continuous (fun β : ℝ ↦
          ((Real.pi : ℂ) / ((1 : ℂ) / (Y : ℂ) ^ 2 -
            2 * Real.pi * Complex.I * (intSign (a j) : ℂ) * (β : ℂ))) ^ ((1 : ℂ) / 2)) :=
        fun j ↦ by simpa using continuous_cpow_half_inv_sub one_pos hY (intSign (a j))
      have heq : signedLorentzian (fun j ↦ intSign (a j)) Y = fun β : ℝ ↦
          (((fun β : ℝ ↦ ((Real.pi : ℂ) / ((1 : ℂ) / (Y : ℂ) ^ 2 -
            2 * Real.pi * Complex.I * (intSign (a 0) : ℂ) * (β : ℂ))) ^ ((1 : ℂ) / 2)) β *
          (fun β : ℝ ↦ ((Real.pi : ℂ) / ((1 : ℂ) / (Y : ℂ) ^ 2 -
            2 * Real.pi * Complex.I * (intSign (a 1) : ℂ) * (β : ℂ))) ^ ((1 : ℂ) / 2)) β) *
          ((fun β : ℝ ↦ ((Real.pi : ℂ) / ((1 : ℂ) / (Y : ℂ) ^ 2 -
            2 * Real.pi * Complex.I * (intSign (a 2) : ℂ) * (β : ℂ))) ^ ((1 : ℂ) / 2)) β *
          (fun β : ℝ ↦ ((Real.pi : ℂ) / ((1 : ℂ) / (Y : ℂ) ^ 2 -
            2 * Real.pi * Complex.I * (intSign (a 3) : ℂ) * (β : ℂ))) ^ ((1 : ℂ) / 2)) β)) := by
        ext β; rw [signedLorentzian_eq_prod_cpow (fun j ↦ intSign_sq (a j)) hY β,
          Fin.prod_univ_four]; ring
      rw [heq]; exact (((hc 0).mul (hc 1)).mul ((hc 2).mul (hc 3)))
    · let gfac : Fin 4 → ℝ → ℂ := fun j β ↦ Complex.exp (-((Real.pi * (h j : ℂ)) ^ 2) /
        ((q : ℂ) ^ 2 * (↑((a j).natAbs : ℝ) / (Y : ℂ) ^ 2 -
          2 * Real.pi * Complex.I * (a j : ℂ) * (β : ℂ))))
      have hfac : ∀ j : Fin 4, Continuous (gfac j) := fun j ↦
        Continuous.cexp (Continuous.div continuous_const
          (Continuous.mul continuous_const (by fun_prop)) fun β ↦ by
          have hY2C : (Y : ℂ) ^ 2 = (((Y ^ 2 : ℝ) : ℂ)) := by push_cast; rfl
          have hz : ((↑((a j).natAbs : ℝ) : ℂ) / (Y : ℂ) ^ 2 -
              2 * Real.pi * Complex.I * (a j : ℂ) * (β : ℂ)) ≠ 0 := fun h0 ↦ by
            have hre : ((↑((a j).natAbs : ℝ) : ℂ) / (Y : ℂ) ^ 2 -
                2 * Real.pi * Complex.I * (a j : ℂ) * (β : ℂ)).re =
                ((a j).natAbs : ℝ) / Y ^ 2 := by
              rw [hY2C, Complex.sub_re, Complex.div_ofReal_re]
              simp [Complex.mul_re, Complex.mul_im]
            rw [h0, Complex.zero_re] at hre
            have haj : (0 : ℝ) < ((a j).natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.mpr (ha j)
            exact (by positivity : (0 : ℝ) < ((a j).natAbs : ℝ) / Y ^ 2).ne hre
          exact mul_ne_zero (pow_ne_zero 2 (Nat.cast_ne_zero.mpr (by omega))) hz)
      change Continuous (fun β : ℝ ↦ ∏ j : Fin 4, gfac j β)
      rw [show (fun β : ℝ ↦ ∏ j : Fin 4, gfac j β) = fun β ↦
          gfac 0 β * gfac 1 β * gfac 2 β * gfac 3 β from funext fun β ↦ Fin.prod_univ_four _]
      exact (((hfac 0).mul (hfac 1)).mul (hfac 2)).mul (hfac 3)
  have hbound : ∀ h : Fin 4 → ℤ, ∀ β ∈ Set.uIoc c₀ d₀, ‖F h β‖ ≤ B h := fun h β hβ ↦ by
    rw [Set.uIoc_of_le hcd] at hβ
    have hβ_le : |β| ≤ M₀ := abs_le.mpr ⟨by
      have := le_max_left |c₀| |d₀|; have := neg_abs_le c₀; linarith [hβ.1], by
      have := le_max_right |c₀| |d₀|; have := le_abs_self d₀; linarith [hβ.2]⟩
    have hβsq : β ^ 2 ≤ M₀ ^ 2 := by nlinarith [sq_abs β, abs_nonneg β]
    simp only [F, norm_mul, norm_div, norm_one, norm_pow, Complex.norm_natCast, Complex.norm_real,
      Real.norm_of_nonneg hP_pos.le, norm_addCharZMod, mul_one]
    rw [norm_diagLorentzianExp_eq q a h m Y β]
    have hgp : ‖diagGaussProd q a c h‖ ≤ (q : ℝ) ^ 4 := by
      rw [diagGaussProd, norm_prod]
      exact (prod4_le_prod4 (fun _ ↦ norm_nonneg _) fun j ↦ norm_quadGaussSum_le_q q _ (h j)).trans
        (by simp)
    have hlor : ‖signedLorentzian (fun j ↦ intSign (a j)) Y β‖ ≤ Real.pi ^ 2 * Y ^ 4 :=
      (norm_signedLorentzian_le (fun j ↦ intSign_sq (a j)) hY β).trans (calc
        _ ≤ Real.pi ^ 2 / Y ^ (-4 : ℤ) := div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
              (le_add_of_nonneg_right (by positivity))
        _ = Real.pi ^ 2 * Y ^ 4 := by rw [zpow_neg, zpow_ofNat, div_inv_eq_mul])
    have hprod_exp : (∏ j : Fin 4, ‖Complex.exp (-((Real.pi * (h j : ℂ)) ^ 2) /
          ((q : ℂ) ^ 2 * (↑((a j).natAbs : ℝ) / (Y : ℂ) ^ 2 -
            2 * Real.pi * Complex.I * (a j : ℂ) * (β : ℂ))))‖) ≤
        ∏ j : Fin 4, Real.exp (-Real.pi ^ 2 * (h j : ℝ) ^ 2 * Y ^ (-2 : ℤ) /
          ((q : ℝ) ^ 2 * ((a j).natAbs : ℝ) * (Y ^ (-4 : ℤ) + 4 * Real.pi ^ 2 * M₀ ^ 2))) := by
      refine prod4_le_prod4 (fun _ ↦ norm_nonneg _) fun j ↦ ?_
      rw [norm_exp_diagPoisson_factor_eq hq (ha j) hY (h j) β, Real.exp_le_exp]
      have haj : (0 : ℝ) < ((a j).natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.mpr (ha j)
      have hdiv := div_le_div_of_nonneg_left (a := Real.pi ^ 2 * (h j : ℝ) ^ 2 * Y ^ (-2 : ℤ))
        (by positivity) (by positivity)
        (show (q : ℝ) ^ 2 * ((a j).natAbs : ℝ) * (Y ^ (-4 : ℤ) + 4 * Real.pi ^ 2 * β ^ 2) ≤
          (q : ℝ) ^ 2 * ((a j).natAbs : ℝ) * (Y ^ (-4 : ℤ) + 4 * Real.pi ^ 2 * M₀ ^ 2) by gcongr)
      rw [show -Real.pi ^ 2 * (h j : ℝ) ^ 2 * Y ^ (-2 : ℤ) /
            ((q : ℝ) ^ 2 * ((a j).natAbs : ℝ) * (Y ^ (-4 : ℤ) + 4 * Real.pi ^ 2 * β ^ 2)) =
          -(Real.pi ^ 2 * (h j : ℝ) ^ 2 * Y ^ (-2 : ℤ) /
            ((q : ℝ) ^ 2 * ((a j).natAbs : ℝ) * (Y ^ (-4 : ℤ) + 4 * Real.pi ^ 2 * β ^ 2))) by ring,
        show -Real.pi ^ 2 * (h j : ℝ) ^ 2 * Y ^ (-2 : ℤ) /
            ((q : ℝ) ^ 2 * ((a j).natAbs : ℝ) * (Y ^ (-4 : ℤ) + 4 * Real.pi ^ 2 * M₀ ^ 2)) =
          -(Real.pi ^ 2 * (h j : ℝ) ^ 2 * Y ^ (-2 : ℤ) /
            ((q : ℝ) ^ 2 * ((a j).natAbs : ℝ) * (Y ^ (-4 : ℤ) + 4 * Real.pi ^ 2 * M₀ ^ 2))) by ring]
      linarith
    have h2 := mul_le_mul (mul_le_mul hgp hlor (norm_nonneg _) (by positivity)) hprod_exp
      (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) (by positivity)
    dsimp [B, Kconst]; rw [← mul_assoc ‖diagGaussProd q a c h‖]
    exact (mul_le_mul_of_nonneg_left h2 (by positivity)).trans_eq (by ring)
  have hdom := intervalIntegral.hasSum_integral_of_dominated_convergence (μ := volume)
    (fun h _ ↦ B h) (fun h ↦ (hcont h).aestronglyMeasurable)
    (fun h ↦ Filter.Eventually.of_forall fun β hβ ↦ hbound h β hβ)
    (Filter.Eventually.of_forall fun _ _ ↦ hB_sum) intervalIntegrable_const
    (Filter.Eventually.of_forall fun β _ ↦ hasSum_diagIntegrand_poisson ha hY hq c m β)
  exact hdom.congr_fun fun h ↦ by
    dsimp [F]; rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]

private lemma sum_coprime_diagGaussProd_eq_invKloosterman (q : ℕ) (a h : Fin 4 → ℤ)
    (m : ℤ) (u : ℕ) :
    (∑ c ∈ (Finset.range q).filter (fun c ↦ Nat.Coprime c q),
        diagGaussProd q a c h * addCharZMod q (-(c : ℤ) * m) *
          Complex.exp (2 * Real.pi * Complex.I *
            ((u * ZMod.val (c : ZMod q)⁻¹ : ℕ) : ℂ) / (q : ℂ))) =
      diagQuadKloostermanInvSum q a h m (u : ℤ) := by
  rw [diagQuadKloostermanInvSum_def]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [diagGaussProd, mul_assoc]; congr 1
  rw [addCharZMod_def, addCharZMod_def, ← Complex.exp_add]; congr 1; push_cast; ring

/-! ### 4. Core and Sliver Error Bounds at Fixed Modulus `q` -/

private lemma rpow_q_sub_four_mul {q : ℕ} (hq1 : 1 ≤ q) (e : ℝ) :
    (q : ℝ) ^ (e + 11 / 4) / (q : ℝ) ^ 4 * (q : ℝ) = (q : ℝ) ^ (-(1 / 4 - e)) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
  rw [div_eq_mul_inv, show ((q : ℝ) ^ 4)⁻¹ = (q : ℝ) ^ (-(4 : ℝ)) by
      rw [Real.rpow_neg hq_pos.le, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast],
    show (q : ℝ) ^ (e + 11 / 4) * (q : ℝ) ^ (-(4 : ℝ)) * (q : ℝ) =
      ((q : ℝ) ^ (e + 11 / 4) * (q : ℝ) ^ (-(4 : ℝ))) * (q : ℝ) ^ (1 : ℝ) by rw [Real.rpow_one],
    ← Real.rpow_add hq_pos, ← Real.rpow_add hq_pos]
  congr 1; ring

private lemma norm_nonzero_h_tsum_le {ε₁ CK_inv : ℝ} (hCK : 0 < CK_inv)
    (hK_inv : ∀ (q : ℕ), 1 ≤ q → ∀ (a h : Fin 4 → ℤ), (∀ j, a j ≠ 0) →
      ∀ (m u : ℤ), ‖diagQuadKloostermanInvSum q a h m u‖ ≤
        CK_inv * (q : ℝ) ^ ((11 : ℝ) / 4 + ε₁) *
          ((Nat.gcd q m.natAbs : ℝ) ^ ((1 : ℝ) / 4)) *
          (∏ j : Fin 4, ((a j).natAbs : ℝ) ^ ((1 : ℝ) / 2)))
    {a : Fin 4 → ℤ} (ha : ∀ j, a j ≠ 0) {Y : ℝ} (hY : 1 ≤ Y)
    {q : ℕ} (hq1 : 1 ≤ q) (hqQ : q ≤ Nat.floor Y) (m u : ℤ)
    {c₀ d₀ : ℝ} (hcd : c₀ ≤ d₀)
    (hc₀ : -(1 / ((q : ℝ) * ((Nat.floor Y : ℝ) + 1))) ≤ c₀)
    (hd₀ : d₀ ≤ 1 / ((q : ℝ) * ((Nat.floor Y : ℝ) + 1))) :
    ‖∑' h : Fin 4 → ℤ, if h = 0 then (0 : ℂ) else
        (1 / ((q : ℂ) ^ 4 * (((∏ j : Fin 4, Real.sqrt ((a j).natAbs : ℝ)) : ℝ) : ℂ))) *
          (diagQuadKloostermanInvSum q a h m u *
            ∫ β in c₀..d₀, diagLorentzianExp q a h m Y β)‖ ≤
      CK_inv * (2 * 22 ^ 4) * (∏ j : Fin 4, ((a j).natAbs : ℝ)) *
        (∏ j : Fin 4, Real.sqrt ((a j).natAbs : ℝ)) *
        ((Nat.gcd q m.natAbs : ℕ) : ℝ) ^ ((1 : ℝ) / 4) * (q : ℝ) ^ (-(1 / 4 - ε₁)) *
        ((q : ℝ) * Y ^ 2 * (d₀ - c₀)) := by
  let P_half : ℝ := ∏ j : Fin 4, Real.sqrt ((a j).natAbs : ℝ)
  have hP_pos : 0 < P_half := Finset.prod_pos fun j _ ↦
    Real.sqrt_pos.mpr (by exact_mod_cast Int.natAbs_pos.mpr (ha j))
  have hP_eq : (∏ j : Fin 4, ((a j).natAbs : ℝ) ^ ((1 : ℝ) / 2)) = P_half :=
    Finset.prod_congr rfl fun j _ ↦ (Real.sqrt_eq_rpow _).symm
  have hgauss := tsum_prod_four_exp_neg_sq_div_le ha
  let Cnz : ℝ := CK_inv * 2 * (∏ j : Fin 4, ((a j).natAbs : ℝ)) *
    ((Nat.gcd q m.natAbs : ℕ) : ℝ) ^ ((1 : ℝ) / 4) * (q : ℝ) ^ (-(1 / 4 - ε₁)) *
    ((q : ℝ) * Y ^ 2 * (d₀ - c₀))
  have hCnz_nn : 0 ≤ Cnz := by dsimp [Cnz]; have := sub_nonneg.mpr hcd; positivity
  have hpt : ∀ h : Fin 4 → ℤ,
      ‖if h = 0 then (0 : ℂ) else (1 / ((q : ℂ) ^ 4 * (P_half : ℂ))) *
        (diagQuadKloostermanInvSum q a h m u * ∫ β in c₀..d₀, diagLorentzianExp q a h m Y β)‖ ≤
      Cnz * ∏ j : Fin 4, Real.exp (-(h j : ℝ) ^ 2 / (9 * ((a j).natAbs : ℝ))) := fun h ↦ by
    by_cases hh : h = 0
    · simp only [hh, ↓reduceIte, norm_zero]
      exact mul_nonneg hCnz_nn (Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le)
    · simp only [hh, ↓reduceIte, norm_mul, norm_div, norm_one, norm_pow, Complex.norm_natCast,
        Complex.norm_real, Real.norm_of_nonneg hP_pos.le]
      have hint_nz : ‖∫ β in c₀..d₀, diagLorentzianExp q a h m Y β‖ ≤
          2 * (d₀ - c₀) * (q : ℝ) ^ 2 * (∏ j : Fin 4, ((a j).natAbs : ℝ)) * Y ^ 2 *
            ∏ j : Fin 4, Real.exp (-(h j : ℝ) ^ 2 / (9 * ((a j).natAbs : ℝ))) :=
        (intervalIntegral.norm_integral_le_integral_norm hcd).trans
          ((le_of_eq (intervalIntegral.integral_congr fun β _ ↦
            norm_diagLorentzianExp_eq q a h m Y β)).trans
            (lorentzian_nonzero_h_int_le_gen hY hq1 hqQ ha hh hcd hc₀ hd₀))
      have hK_bound := hK_inv q hq1 a h ha m u; rw [hP_eq] at hK_bound
      calc _ ≤ 1 / ((q : ℝ) ^ 4 * P_half) *
            ((CK_inv * (q : ℝ) ^ ((11 : ℝ) / 4 + ε₁) *
                ((Nat.gcd q m.natAbs : ℝ) ^ ((1 : ℝ) / 4)) * P_half) *
              (2 * (d₀ - c₀) * (q : ℝ) ^ 2 * (∏ j : Fin 4, ((a j).natAbs : ℝ)) * Y ^ 2 *
                ∏ j : Fin 4, Real.exp (-(h j : ℝ) ^ 2 / (9 * ((a j).natAbs : ℝ))))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul hK_bound hint_nz (norm_nonneg _)
                (by positivity)) (by positivity)
        _ = (CK_inv * 2 * (∏ j : Fin 4, ((a j).natAbs : ℝ)) *
              ((Nat.gcd q m.natAbs : ℕ) : ℝ) ^ ((1 : ℝ) / 4) *
              ((q : ℝ) ^ (ε₁ + 11 / 4) / (q : ℝ) ^ 4 * (q : ℝ)) * ((q : ℝ) * Y ^ 2 * (d₀ - c₀))) *
            ∏ j : Fin 4, Real.exp (-(h j : ℝ) ^ 2 / (9 * ((a j).natAbs : ℝ))) := by
              rw [show (11 : ℝ) / 4 + ε₁ = ε₁ + 11 / 4 by ring]; field_simp [hP_pos.ne']
        _ = Cnz * ∏ j : Fin 4, Real.exp (-(h j : ℝ) ^ 2 / (9 * ((a j).natAbs : ℝ))) := by
              rw [rpow_q_sub_four_mul hq1 ε₁]
  have hsum := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hpt (hgauss.1.mul_left Cnz)
  have h1 := (norm_tsum_le_tsum_norm hsum).trans (hsum.tsum_le_tsum hpt (hgauss.1.mul_left Cnz))
  rw [tsum_mul_left] at h1
  exact h1.trans ((mul_le_mul_of_nonneg_left hgauss.2 hCnz_nn).trans (by
    dsimp [Cnz, P_half]; ring_nf; rfl))

/-- Uniform $q$-by-$q$ discrepancy bound on the symmetric Farey core $[-A_q, A_q]$. -/
theorem norm_core_sub_main_le {ε₁ CK CK_inv : ℝ} (hCK : 0 < CK) (hCK_inv : 0 < CK_inv)
    (hK : ∀ (q : ℕ), 1 ≤ q → ∀ (a h : Fin 4 → ℤ), (∀ j, a j ≠ 0) →
      ∀ (m : ℤ), m ≠ 0 → ‖diagQuadKloostermanSum q a h m 0‖ ≤ CK * (q : ℝ) ^ ((5 : ℝ) / 2 + ε₁) *
        ((Nat.gcd q m.natAbs : ℝ) ^ ((1 : ℝ) / 2)) *
        (∏ j : Fin 4, ((a j).natAbs : ℝ) ^ ((1 : ℝ) / 2)))
    (hK_inv : ∀ (q : ℕ), 1 ≤ q → ∀ (a h : Fin 4 → ℤ), (∀ j, a j ≠ 0) →
      ∀ (m u : ℤ), ‖diagQuadKloostermanInvSum q a h m u‖ ≤
        CK_inv * (q : ℝ) ^ ((11 : ℝ) / 4 + ε₁) *
          ((Nat.gcd q m.natAbs : ℝ) ^ ((1 : ℝ) / 4)) *
          (∏ j : Fin 4, ((a j).natAbs : ℝ) ^ ((1 : ℝ) / 2)))
    {a : Fin 4 → ℤ} (ha : ∀ j, a j ≠ 0) {Y : ℝ} (hY : 1 ≤ Y)
    {q : ℕ} (hq1 : 1 ≤ q) (hqQ : q ≤ Nat.floor Y) {m : ℤ} (hm : m ≠ 0) :
    let Q := Nat.floor Y
    let Aq : ℝ := 1 / ((q : ℝ) * ((q : ℝ) + (Q : ℝ)))
    ‖(∑ c ∈ (Finset.range q).filter (fun c ↦ Nat.Coprime c q),
        ∫ β in (-Aq)..Aq, diagIntegrand a m Y ((c : ℝ) / (q : ℝ) + β)) -
      ((((∏ j : Fin 4, Real.sqrt ((a j).natAbs : ℝ))⁻¹ : ℝ) : ℂ) *
        signedSingularIntegral (fun j ↦ intSign (a j)) Y m) *
          (diagQuadKloostermanSum q a 0 m 0 / (q : ℂ) ^ 4)‖ ≤
      (CK + CK_inv * (4 * 22 ^ 4)) * (∏ j : Fin 4, ((a j).natAbs : ℝ)) *
        (∏ j : Fin 4, Real.sqrt ((a j).natAbs : ℝ)) * Y *
        ((Nat.gcd q m.natAbs : ℕ) : ℝ) ^ ((1 : ℝ) / 4) * (q : ℝ) ^ (-(1 / 4 - ε₁)) := by
  intro Q Aq
  have hY_pos : 0 < Y := by linarith
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
  have hAq_pos : 0 < Aq := by positivity
  let P_half : ℝ := ∏ j : Fin 4, Real.sqrt ((a j).natAbs : ℝ)
  have hP_pos : 0 < P_half := Finset.prod_pos fun j _ ↦
    Real.sqrt_pos.mpr (by exact_mod_cast Int.natAbs_pos.mpr (ha j))
  have hP_eq : (∏ j : Fin 4, ((a j).natAbs : ℝ) ^ ((1 : ℝ) / 2)) = P_half :=
    Finset.prod_congr rfl fun j _ ↦ (Real.sqrt_eq_rpow _).symm
  have hAP_ge1 : 1 ≤ (∏ j : Fin 4, ((a j).natAbs : ℝ)) * P_half := by
    dsimp [P_half]
    simpa using mul_le_mul (one_le_prod4 fun j ↦ Nat.one_le_cast.mpr (Int.natAbs_pos.mpr (ha j)))
      (one_le_prod4 fun j ↦ Real.one_le_sqrt.mpr (Nat.one_le_cast.mpr (Int.natAbs_pos.mpr (ha j))))
      zero_le_one (by positivity)
  let pre : ℂ := 1 / ((q : ℂ) ^ 4 * (P_half : ℂ))
  have hsum_c := hasSum_sum (s := (Finset.range q).filter (fun c ↦ Nat.Coprime c q)) fun c _ ↦
    hasSum_intervalIntegral_diagIntegrand ha hY_pos hq1 c m (by linarith : -Aq ≤ Aq)
  have hrew : ∀ h : Fin 4 → ℤ,
      (∑ c ∈ (Finset.range q).filter (fun c ↦ Nat.Coprime c q),
        pre * (diagGaussProd q a c h * addCharZMod q (-(c : ℤ) * m) *
          ∫ β in (-Aq)..Aq, diagLorentzianExp q a h m Y β)) =
      pre * (diagQuadKloostermanInvSum q a h m 0 *
        ∫ β in (-Aq)..Aq, diagLorentzianExp q a h m Y β) := fun h ↦ by
    have h0 := sum_coprime_diagGaussProd_eq_invKloosterman q a h m 0
    simp only [Nat.cast_zero, zero_mul, mul_zero, zero_div, Complex.exp_zero, mul_one] at h0
    rw [← Finset.mul_sum, ← Finset.sum_mul, h0]
  have hsummable_h := hsum_c.summable.congr hrew
  rw [← hsum_c.tsum_eq, tsum_congr hrew, hsummable_h.tsum_eq_add_tsum_ite (0 : Fin 4 → ℤ)]
  let s : Fin 4 → ℤ := fun j ↦ intSign (a j)
  have hs : ∀ j, s j ^ 2 = 1 := fun j ↦ intSign_sq (a j)
  have hmain_eq : ((((∏ j : Fin 4, Real.sqrt ((a j).natAbs : ℝ))⁻¹ : ℝ) : ℂ) *
        signedSingularIntegral s Y m) * (diagQuadKloostermanSum q a 0 m 0 / (q : ℂ) ^ 4) =
      signedSingularIntegral s Y m * (pre * diagQuadKloostermanInvSum q a 0 m 0) := by
    rw [diagQuadKloostermanInvSum_zero_u,
      show pre = (((P_half : ℝ)⁻¹ : ℝ) : ℂ) / (q : ℂ) ^ 4 by dsimp [pre]; push_cast; ring]
    dsimp [P_half]; ring
  rw [hmain_eq, show pre * (diagQuadKloostermanInvSum q a 0 m 0 *
          ∫ β in (-Aq)..Aq, diagLorentzianExp q a 0 m Y β) +
        (∑' h : Fin 4 → ℤ, if h = 0 then 0 else
          pre * (diagQuadKloostermanInvSum q a h m 0 *
            ∫ β in (-Aq)..Aq, diagLorentzianExp q a h m Y β)) -
        signedSingularIntegral s Y m * (pre * diagQuadKloostermanInvSum q a 0 m 0) =
      pre * diagQuadKloostermanInvSum q a 0 m 0 *
        ((∫ β in (-Aq)..Aq, diagLorentzianExp q a 0 m Y β) - signedSingularIntegral s Y m) +
      ∑' h : Fin 4 → ℤ, if h = 0 then 0 else
        pre * (diagQuadKloostermanInvSum q a h m 0 *
          ∫ β in (-Aq)..Aq, diagLorentzianExp q a h m Y β) by ring]
  have hterm0 : ‖pre * diagQuadKloostermanInvSum q a 0 m 0 *
      ((∫ β in (-Aq)..Aq, diagLorentzianExp q a 0 m Y β) - signedSingularIntegral s Y m)‖ ≤
      CK * (∏ j : Fin 4, ((a j).natAbs : ℝ)) * P_half * Y *
        ((Nat.gcd q m.natAbs : ℕ) : ℝ) ^ ((1 : ℝ) / 4) * (q : ℝ) ^ (-(1 / 4 - ε₁)) := by
    have hlor_err : ‖(∫ β in (-Aq)..Aq, diagLorentzianExp q a 0 m Y β) -
        signedSingularIntegral s Y m‖ ≤ (q : ℝ) * Y := by
      rw [show (fun β : ℝ ↦ diagLorentzianExp q a 0 m Y β) = fun β : ℝ ↦
          signedLorentzian s Y β * Complex.exp (-2 * Real.pi * Complex.I * ((m : ℝ) : ℂ) * (β : ℂ))
        from funext fun β ↦ by simp [diagLorentzianExp, s]]
      refine (signedLorentzian_main_err_le hs hY_pos hAq_pos hAq_pos (m : ℝ)).trans ?_
      rw [show 1 / (4 * Aq) + 1 / (4 * Aq) = (q : ℝ) * ((q : ℝ) + (Q : ℝ)) / 2 by
        dsimp [Aq]; field_simp; ring]
      have : (q : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hqQ
      have : (Q : ℝ) ≤ Y := Nat.floor_le hY_pos.le
      nlinarith
    have hK0 := hK q hq1 a 0 ha m hm; rw [hP_eq] at hK0
    have hgcd_pos : (0 : ℝ) < (Nat.gcd q m.natAbs : ℝ) := by
      exact_mod_cast Nat.gcd_pos_of_pos_left m.natAbs hq1
    have hgcd_le : ((Nat.gcd q m.natAbs : ℕ) : ℝ) ^ ((1 : ℝ) / 2) ≤
        ((Nat.gcd q m.natAbs : ℕ) : ℝ) ^ ((1 : ℝ) / 4) * (q : ℝ) ^ ((1 : ℝ) / 4) := by
      rw [show (1 : ℝ) / 2 = (1 : ℝ) / 4 + (1 : ℝ) / 4 by norm_num, Real.rpow_add hgcd_pos]
      gcongr; exact_mod_cast Nat.gcd_le_left m.natAbs hq1
    have hq_exp : (q : ℝ) ^ ((5 : ℝ) / 2 + ε₁) * (q : ℝ) ^ ((1 : ℝ) / 4) =
        (q : ℝ) ^ (ε₁ + 11 / 4) := by
      rw [← Real.rpow_add hq_pos]; congr 1; ring
    rw [diagQuadKloostermanInvSum_zero_u]
    simp only [pre, norm_mul, norm_div, norm_one, norm_pow, Complex.norm_natCast,
      Complex.norm_real, Real.norm_of_nonneg hP_pos.le]
    calc _ ≤ 1 / ((q : ℝ) ^ 4 * P_half) *
            (CK * (q : ℝ) ^ ((5 : ℝ) / 2 + ε₁) * ((Nat.gcd q m.natAbs : ℝ) ^ ((1 : ℝ) / 2)) *
              P_half) * ((q : ℝ) * Y) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hK0 (by positivity)) hlor_err (norm_nonneg _)
              (by positivity)
      _ ≤ 1 / ((q : ℝ) ^ 4 * P_half) *
            (CK * (q : ℝ) ^ ((5 : ℝ) / 2 + ε₁) *
              (((Nat.gcd q m.natAbs : ℕ) : ℝ) ^ ((1 : ℝ) / 4) * (q : ℝ) ^ ((1 : ℝ) / 4)) * P_half) *
            ((q : ℝ) * Y) := by gcongr
      _ = CK * Y * ((Nat.gcd q m.natAbs : ℕ) : ℝ) ^ ((1 : ℝ) / 4) *
            ((q : ℝ) ^ (ε₁ + 11 / 4) / (q : ℝ) ^ 4 * (q : ℝ)) := by
            rw [← hq_exp]; field_simp [hP_pos.ne']
      _ = CK * Y * ((Nat.gcd q m.natAbs : ℕ) : ℝ) ^ ((1 : ℝ) / 4) * (q : ℝ) ^ (-(1 / 4 - ε₁)) := by
            rw [rpow_q_sub_four_mul hq1 ε₁]
      _ ≤ _ := by
            nlinarith [show 0 ≤ CK * Y * ((Nat.gcd q m.natAbs : ℕ) : ℝ) ^ ((1 : ℝ) / 4) *
              (q : ℝ) ^ (-(1 / 4 - ε₁)) by positivity]
  have hAq_bound : Aq ≤ 1 / ((q : ℝ) * ((Q : ℝ) + 1)) := by
    dsimp [Aq]; refine one_div_le_one_div_of_le (by positivity) ?_
    have : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
    nlinarith
  have hnz_le : ‖∑' h : Fin 4 → ℤ, if h = 0 then (0 : ℂ) else
        pre * (diagQuadKloostermanInvSum q a h m 0 *
          ∫ β in (-Aq)..Aq, diagLorentzianExp q a h m Y β)‖ ≤
      CK_inv * (4 * 22 ^ 4) * (∏ j : Fin 4, ((a j).natAbs : ℝ)) * P_half * Y *
        ((Nat.gcd q m.natAbs : ℕ) : ℝ) ^ ((1 : ℝ) / 4) * (q : ℝ) ^ (-(1 / 4 - ε₁)) := by
    refine (norm_nonzero_h_tsum_le hCK_inv hK_inv ha hY hq1 hqQ m 0 (by linarith)
      (neg_le_neg hAq_bound) hAq_bound).trans ?_
    have h2Aq : (q : ℝ) * Y ^ 2 * (Aq - (-Aq)) ≤ 2 * Y := by
      have hlt : Y < (Q : ℝ) + 1 := Nat.lt_floor_add_one Y
      have hle : 2 * Aq ≤ 2 / ((q : ℝ) * Y) := by
        dsimp [Aq]; rw [show 2 * (1 / ((q : ℝ) * ((q : ℝ) + (Q : ℝ)))) =
          2 / ((q : ℝ) * ((q : ℝ) + (Q : ℝ))) by ring]
        refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
        have hq1r : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
        nlinarith
      calc _ = (q : ℝ) * Y ^ 2 * (2 * Aq) := by ring
        _ ≤ (q : ℝ) * Y ^ 2 * (2 / ((q : ℝ) * Y)) := mul_le_mul_of_nonneg_left hle (by positivity)
        _ = 2 * Y := by field_simp
    exact (mul_le_mul_of_nonneg_left h2Aq (by positivity)).trans_eq (by ring)
  exact (norm_add_le _ _).trans (by linarith)

/-- Farey sliver contribution at denominator `q` (left or right side according to `leftSide`). -/
@[expose] noncomputable def sliverSum (a : Fin 4 → ℤ) (m : ℤ) (Y : ℝ) (Q q : ℕ)
    (leftSide : Bool) : ℂ :=
  ∑ c ∈ (Finset.range q).filter (fun c ↦ Nat.Coprime c q),
    ∑ u ∈ Finset.range q,
      Complex.exp (2 * Real.pi * Complex.I *
        ((u * ZMod.val (c : ZMod q)⁻¹ : ℕ) : ℂ) / (q : ℂ)) *
      ∑ s ∈ Finset.Ioc (Q - q) (Q - 1),
        (if leftSide then starRingEnd ℂ (fareySliverCoeff Q q u s) else fareySliverCoeff Q q u s) *
          ∫ β in (if leftSide then -(1 / ((q : ℝ) * ((q : ℝ) + (s : ℝ))))
                  else 1 / ((q : ℝ) * ((q : ℝ) + (s : ℝ) + 1)))..
                 (if leftSide then -(1 / ((q : ℝ) * ((q : ℝ) + (s : ℝ) + 1)))
                  else 1 / ((q : ℝ) * ((q : ℝ) + (s : ℝ)))),
            diagIntegrand a m Y ((c : ℝ) / (q : ℝ) + β)

/-- Farey-arc decomposition into symmetric core `[-Aq, Aq]` and left/right outer slivers. -/
theorem integral_diagIntegrand_fareyArc_eq {a : Fin 4 → ℤ} (ha : ∀ j, a j ≠ 0)
    {Y : ℝ} (hY : 0 < Y) (m : ℤ) {Q q : ℕ} (hq1 : 1 ≤ q) (hqQ : q ≤ Q) :
    let Aq : ℝ := 1 / ((q : ℝ) * ((q : ℝ) + (Q : ℝ)))
    (∑ c ∈ (Finset.range q).filter (fun c ↦ Nat.Coprime c q),
        ∫ β in (-fareyLeftArc Q q c)..(fareyRightArc Q q c),
          diagIntegrand a m Y ((c : ℝ) / (q : ℝ) + β)) =
      (∑ c ∈ (Finset.range q).filter (fun c ↦ Nat.Coprime c q),
          ∫ β in (-Aq)..Aq, diagIntegrand a m Y ((c : ℝ) / (q : ℝ) + β)) +
        sliverSum a m Y Q q false + sliverSum a m Y Q q true := by
  intro Aq
  dsimp [sliverSum]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c hc ↦ ?_
  have hcop := (Finset.mem_filter.mp hc).2
  let g : ℝ → ℂ := fun β ↦ diagIntegrand a m Y ((c : ℝ) / (q : ℝ) + β)
  have hg : Continuous g :=
    (diagIntegrand_continuous ha hY m).comp (continuous_const.add continuous_id)
  have h1 := (intervalIntegral.integral_add_adjacent_intervals
    (hg.intervalIntegrable (μ := volume) (-fareyLeftArc Q q c) (-Aq))
    (hg.intervalIntegrable (μ := volume) (-Aq) (fareyRightArc Q q c))).symm
  have h2 := (intervalIntegral.integral_add_adjacent_intervals
    (hg.intervalIntegrable (μ := volume) (-Aq) Aq)
    (hg.intervalIntegrable (μ := volume) Aq (fareyRightArc Q q c))).symm
  rw [h1, h2, integral_fareyRightSliver_eq_sum hg hq1 hqQ hcop,
    integral_fareyLeftSliver_eq_sum hg hq1 hqQ hcop]; ring

/-- Uniform $q$-by-$q$ bound on the left or right outer Farey sliver sum `sliverSum`. -/
theorem norm_sliverSum_le {ε₁ CK_inv : ℝ} (hε₁ : 0 < ε₁) (hCK_inv : 0 < CK_inv)
    (hK_inv : ∀ (q : ℕ), 1 ≤ q → ∀ (a h : Fin 4 → ℤ), (∀ j, a j ≠ 0) →
      ∀ (m u : ℤ), ‖diagQuadKloostermanInvSum q a h m u‖ ≤
        CK_inv * (q : ℝ) ^ ((11 : ℝ) / 4 + ε₁) *
          ((Nat.gcd q m.natAbs : ℝ) ^ ((1 : ℝ) / 4)) *
          (∏ j : Fin 4, ((a j).natAbs : ℝ) ^ ((1 : ℝ) / 2)))
    {a : Fin 4 → ℤ} (ha : ∀ j, a j ≠ 0) {Y : ℝ} (hY : 1 ≤ Y)
    {q : ℕ} (hq1 : 1 ≤ q) (hqQ : q ≤ Nat.floor Y) (m : ℤ) (leftSide : Bool) :
    ‖sliverSum a m Y (Nat.floor Y) q leftSide‖ ≤
      CK_inv * (2 + 1 / ε₁) * (1 + 2 * 22 ^ 4) * (∏ j : Fin 4, ((a j).natAbs : ℝ)) *
        (∏ j : Fin 4, Real.sqrt ((a j).natAbs : ℝ)) * Y *
        ((Nat.gcd q m.natAbs : ℕ) : ℝ) ^ ((1 : ℝ) / 4) * (q : ℝ) ^ (-(1 / 4 - 2 * ε₁)) := by
  let Q := Nat.floor Y
  let coeff : ℕ → ℕ → ℂ := fun u s ↦
    if leftSide then starRingEnd ℂ (fareySliverCoeff Q q u s) else fareySliverCoeff Q q u s
  let lo : ℕ → ℝ := fun s ↦
    if leftSide then -(1 / ((q : ℝ) * ((q : ℝ) + (s : ℝ))))
    else 1 / ((q : ℝ) * ((q : ℝ) + (s : ℝ) + 1))
  let hi : ℕ → ℝ := fun s ↦
    if leftSide then -(1 / ((q : ℝ) * ((q : ℝ) + (s : ℝ) + 1)))
    else 1 / ((q : ℝ) * ((q : ℝ) + (s : ℝ)))
  let bpt : ℕ → ℝ := fun s ↦ 1 / ((q : ℝ) * ((q : ℝ) + (s : ℝ)))
  let P_half : ℝ := ∏ j : Fin 4, Real.sqrt ((a j).natAbs : ℝ)
  have hY_pos : 0 < Y := by linarith
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
  have hP_pos : 0 < P_half := Finset.prod_pos fun j _ ↦
    Real.sqrt_pos.mpr (by exact_mod_cast Int.natAbs_pos.mpr (ha j))
  have hP_eq : (∏ j : Fin 4, ((a j).natAbs : ℝ) ^ ((1 : ℝ) / 2)) = P_half :=
    Finset.prod_congr rfl fun j _ ↦ (Real.sqrt_eq_rpow _).symm
  have hAP_ge1 : 1 ≤ (∏ j : Fin 4, ((a j).natAbs : ℝ)) * P_half := by
    dsimp [P_half]
    simpa using mul_le_mul (one_le_prod4 fun j ↦ Nat.one_le_cast.mpr (Int.natAbs_pos.mpr (ha j)))
      (one_le_prod4 fun j ↦ Real.one_le_sqrt.mpr (Nat.one_le_cast.mpr (Int.natAbs_pos.mpr (ha j))))
      zero_le_one (by positivity)
  let pre : ℂ := 1 / ((q : ℂ) ^ 4 * (P_half : ℂ))
  let Aqfac : ℝ := CK_inv * (∏ j : Fin 4, ((a j).natAbs : ℝ)) * P_half *
    ((Nat.gcd q m.natAbs : ℕ) : ℝ) ^ ((1 : ℝ) / 4) * (q : ℝ) ^ (-(1 / 4 - ε₁))
  have hAqfac_nn : 0 ≤ Aqfac := by dsimp [Aqfac]; positivity
  have hbpt_le : ∀ s ∈ Finset.Ioc (Q - q) (Q - 1),
      bpt (s + 1) ≤ bpt s ∧ bpt s ≤ 1 / ((q : ℝ) * ((Q : ℝ) + 1)) := fun s hs ↦
    ⟨one_div_le_one_div_of_le (by positivity)
      (by have : (q : ℝ) + (s : ℝ) ≤ (q : ℝ) + ((s + 1 : ℕ) : ℝ) := by push_cast; linarith
          nlinarith),
     one_div_le_one_div_of_le (by positivity)
      (by have : (Q : ℝ) + 1 ≤ (q : ℝ) + (s : ℝ) := by
            exact_mod_cast (by have := (Finset.mem_Ioc.mp hs).1; omega : Q + 1 ≤ q + s)
          nlinarith)⟩
  have hlo_hi : ∀ s ∈ Finset.Ioc (Q - q) (Q - 1),
      lo s ≤ hi s ∧ -(1 / ((q : ℝ) * ((Q : ℝ) + 1))) ≤ lo s ∧
      hi s ≤ 1 / ((q : ℝ) * ((Q : ℝ) + 1)) ∧ hi s - lo s = bpt s - bpt (s + 1) := fun s hs ↦ by
    obtain ⟨h1, h2⟩ := hbpt_le s hs
    have hbpt1 : bpt (s + 1) = 1 / ((q : ℝ) * ((q : ℝ) + (s : ℝ) + 1)) := by
      dsimp [bpt]; push_cast; ring
    have hpos1 : 0 < bpt (s + 1) := by dsimp [bpt]; positivity
    rw [hbpt1] at h1 hpos1; dsimp [bpt] at h1 h2
    dsimp [lo, hi]; cases leftSide <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
      exact ⟨by linarith, by linarith, by linarith, by dsimp [bpt]; push_cast; ring⟩
  let S_h : ℕ → ℕ → ℂ := fun u s ↦ ∑' h : Fin 4 → ℤ,
    pre * (diagQuadKloostermanInvSum q a h m (u : ℤ) *
      ∫ β in (lo s)..(hi s), diagLorentzianExp q a h m Y β)
  have hhs_us : ∀ u ∈ Finset.range q, ∀ s ∈ Finset.Ioc (Q - q) (Q - 1),
      HasSum (fun h : Fin 4 → ℤ ↦ pre * (diagQuadKloostermanInvSum q a h m (u : ℤ) *
          ∫ β in (lo s)..(hi s), diagLorentzianExp q a h m Y β))
        (∑ c ∈ (Finset.range q).filter (fun c ↦ Nat.Coprime c q),
          Complex.exp (2 * Real.pi * Complex.I *
            ((u * ZMod.val (c : ZMod q)⁻¹ : ℕ) : ℂ) / (q : ℂ)) *
          ∫ β in (lo s)..(hi s), diagIntegrand a m Y ((c : ℝ) / (q : ℝ) + β)) := fun u _ s hs ↦ by
    have hhs := hasSum_sum (s := (Finset.range q).filter (fun c ↦ Nat.Coprime c q)) fun c _ ↦
      (hasSum_intervalIntegral_diagIntegrand ha hY_pos hq1 c m (hlo_hi s hs).1).mul_left
        (Complex.exp (2 * Real.pi * Complex.I * ((u * ZMod.val (c : ZMod q)⁻¹ : ℕ) : ℂ) / (q : ℂ)))
    refine hhs.congr_fun fun h ↦ ?_
    rw [← sum_coprime_diagGaussProd_eq_invKloosterman q a h m u, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun c _ ↦ by dsimp [pre]; ring
  have hrew_sum : sliverSum a m Y Q q leftSide =
      ∑ u ∈ Finset.range q, ∑ s ∈ Finset.Ioc (Q - q) (Q - 1), coeff u s * S_h u s := by
    change (∑ c ∈ (Finset.range q).filter (fun c ↦ Nat.Coprime c q), ∑ u ∈ Finset.range q,
        Complex.exp (2 * Real.pi * Complex.I * ((u * ZMod.val (c : ZMod q)⁻¹ : ℕ) : ℂ) / (q : ℂ)) *
        ∑ s ∈ Finset.Ioc (Q - q) (Q - 1),
          coeff u s * ∫ β in (lo s)..(hi s), diagIntegrand a m Y ((c : ℝ) / (q : ℝ) + β)) = _
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun u hu ↦ ?_
    calc _ = ∑ c ∈ (Finset.range q).filter (fun c ↦ Nat.Coprime c q),
              ∑ s ∈ Finset.Ioc (Q - q) (Q - 1), coeff u s *
                (Complex.exp (2 * Real.pi * Complex.I *
                  ((u * ZMod.val (c : ZMod q)⁻¹ : ℕ) : ℂ) / (q : ℂ)) *
                ∫ β in (lo s)..(hi s), diagIntegrand a m Y ((c : ℝ) / (q : ℝ) + β)) :=
            Finset.sum_congr rfl fun c _ ↦ by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun s _ ↦ by ring
      _ = ∑ s ∈ Finset.Ioc (Q - q) (Q - 1), coeff u s *
            ∑ c ∈ (Finset.range q).filter (fun c ↦ Nat.Coprime c q),
              Complex.exp (2 * Real.pi * Complex.I *
                ((u * ZMod.val (c : ZMod q)⁻¹ : ℕ) : ℂ) / (q : ℂ)) *
              ∫ β in (lo s)..(hi s), diagIntegrand a m Y ((c : ℝ) / (q : ℝ) + β) := by
            rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun s _ ↦ (Finset.mul_sum ..).symm
      _ = _ := Finset.sum_congr rfl fun s hs ↦ by dsimp [S_h]; rw [(hhs_us u hu s hs).tsum_eq]
  change ‖sliverSum a m Y Q q leftSide‖ ≤ _; rw [hrew_sum]
  let sv : Fin 4 → ℤ := fun j ↦ intSign (a j)
  have hsv : ∀ j, sv j ^ 2 = 1 := fun j ↦ intSign_sq (a j)
  let lorInt : ℕ → ℝ := fun s ↦ ∫ β in (bpt (s + 1))..(bpt s), ‖signedLorentzian sv Y β‖
  have hus_bound : ∀ u ∈ Finset.range q, ∀ s ∈ Finset.Ioc (Q - q) (Q - 1),
      ‖coeff u s * S_h u s‖ ≤ fareySliverCap q u *
        (Aqfac * (((q : ℝ)⁻¹ * lorInt s) +
          (2 * 22 ^ 4) * (q : ℝ) * Y ^ 2 * (bpt s - bpt (s + 1)))) := fun u hu s hs ↦ by
    have hcoeff_le : ‖coeff u s‖ ≤ fareySliverCap q u := by
      have hnc := norm_fareySliverCoeff_le hq1 hqQ (Finset.mem_range.mp hu)
        (by have := (Finset.mem_Ioc.mp hs).2; omega : s ≤ Q)
      dsimp [coeff]; cases leftSide <;> simpa using hnc
    have htsum_le : ‖S_h u s‖ ≤
        Aqfac * (((q : ℝ)⁻¹ * lorInt s) +
          (2 * 22 ^ 4) * (q : ℝ) * Y ^ 2 * (bpt s - bpt (s + 1))) := by
      dsimp [S_h]; rw [(hhs_us u hu s hs).summable.tsum_eq_add_tsum_ite (0 : Fin 4 → ℤ)]
      have h0_le : ‖pre * (diagQuadKloostermanInvSum q a 0 m (u : ℤ) *
            ∫ β in (lo s)..(hi s), diagLorentzianExp q a 0 m Y β)‖ ≤
          Aqfac * ((q : ℝ)⁻¹ * lorInt s) := by
        have hint0 : ‖∫ β in (lo s)..(hi s), diagLorentzianExp q a 0 m Y β‖ ≤ lorInt s := calc
          _ ≤ ∫ β in (lo s)..(hi s), ‖diagLorentzianExp q a 0 m Y β‖ :=
                intervalIntegral.norm_integral_le_integral_norm (hlo_hi s hs).1
          _ = ∫ β in (lo s)..(hi s), ‖signedLorentzian sv Y β‖ := by
                congr 1; ext β; rw [norm_diagLorentzianExp_eq q a 0 m Y β]
                rw [Finset.prod_eq_one (fun j _ ↦ by simp), mul_one]
          _ = lorInt s := by
                have hbpt1 : 1 / ((q : ℝ) * ((q : ℝ) + (s : ℝ) + 1)) = bpt (s + 1) := by
                  dsimp [bpt]; push_cast; ring
                have hbpt0 : 1 / ((q : ℝ) * ((q : ℝ) + (s : ℝ))) = bpt s := rfl
                dsimp [lorInt]; cases leftSide
                · simp only [lo, hi, Bool.false_eq_true, ↓reduceIte, hbpt1, hbpt0]
                · simp only [lo, hi, ↓reduceIte, hbpt1, hbpt0]
                  have hneg := intervalIntegral.integral_comp_neg
                    (f := fun β : ℝ ↦ ‖signedLorentzian sv Y β‖) (a := bpt (s + 1)) (b := bpt s)
                  have heven : (fun β : ℝ ↦ ‖signedLorentzian sv Y (-β)‖) =
                      fun β : ℝ ↦ ‖signedLorentzian sv Y β‖ := funext fun β ↦ by
                    simp only [signedLorentzian_eq_prod_cpow hsv hY_pos,
                      norm_prod_four_cpow_half_eq_lorentzian hsv hY_pos]; ring_nf
                  rw [heven] at hneg; exact hneg.symm
        have hKu := hK_inv q hq1 a 0 ha m (u : ℤ); rw [hP_eq] at hKu
        simp only [pre, norm_mul, norm_div, norm_one, norm_pow, Complex.norm_natCast,
          Complex.norm_real, Real.norm_of_nonneg hP_pos.le]
        calc _ ≤ 1 / ((q : ℝ) ^ 4 * P_half) * ((CK_inv * (q : ℝ) ^ ((11 : ℝ) / 4 + ε₁) *
                ((Nat.gcd q m.natAbs : ℕ) : ℝ) ^ ((1 : ℝ) / 4) * P_half) * lorInt s) :=
                mul_le_mul_of_nonneg_left (mul_le_mul hKu hint0 (norm_nonneg _) (by positivity))
                  (by positivity)
          _ = CK_inv * ((Nat.gcd q m.natAbs : ℕ) : ℝ) ^ ((1 : ℝ) / 4) *
                ((q : ℝ) ^ (ε₁ + 11 / 4) / (q : ℝ) ^ 4 * (q : ℝ)) * ((q : ℝ)⁻¹ * lorInt s) := by
                rw [show (11 : ℝ) / 4 + ε₁ = ε₁ + 11 / 4 by ring]; field_simp [hP_pos.ne']
          _ = CK_inv * ((Nat.gcd q m.natAbs : ℕ) : ℝ) ^ ((1 : ℝ) / 4) *
                (q : ℝ) ^ (-(1 / 4 - ε₁)) * ((q : ℝ)⁻¹ * lorInt s) := by
                rw [rpow_q_sub_four_mul hq1 ε₁]
          _ ≤ Aqfac * ((q : ℝ)⁻¹ * lorInt s) := by
                have hint_nn : 0 ≤ lorInt s :=
                  intervalIntegral.integral_nonneg (hbpt_le s hs).1 fun _ _ ↦ norm_nonneg _
                dsimp [Aqfac]
                nlinarith [show 0 ≤ CK_inv * ((Nat.gcd q m.natAbs : ℕ) : ℝ) ^ ((1 : ℝ) / 4) *
                    (q : ℝ) ^ (-(1 / 4 - ε₁)) * ((q : ℝ)⁻¹ * lorInt s) by positivity,
                  show CK_inv * (∏ j : Fin 4, ((a j).natAbs : ℝ)) * P_half *
                      ((Nat.gcd q m.natAbs : ℕ) : ℝ) ^ ((1 : ℝ) / 4) *
                      (q : ℝ) ^ (-(1 / 4 - ε₁)) * ((q : ℝ)⁻¹ * lorInt s) =
                    ((∏ j : Fin 4, ((a j).natAbs : ℝ)) * P_half) *
                      (CK_inv * ((Nat.gcd q m.natAbs : ℕ) : ℝ) ^ ((1 : ℝ) / 4) *
                        (q : ℝ) ^ (-(1 / 4 - ε₁)) * ((q : ℝ)⁻¹ * lorInt s)) by ring]
      have hnz_le := norm_nonzero_h_tsum_le hCK_inv hK_inv ha hY hq1 hqQ m (u : ℤ)
        (hlo_hi s hs).1 (hlo_hi s hs).2.1 (hlo_hi s hs).2.2.1
      rw [(hlo_hi s hs).2.2.2] at hnz_le
      exact (norm_add_le _ _).trans (by dsimp [Aqfac] at h0_le ⊢; linarith)
    exact (norm_mul _ _).trans_le
      (mul_le_mul hcoeff_le htsum_le (norm_nonneg _) (le_trans (norm_nonneg _) hcoeff_le))
  have htel_len : (∑ s ∈ Finset.Ioc (Q - q) (Q - 1), (bpt s - bpt (s + 1))) ≤
      1 / ((q : ℝ) * Y) := by
    rw [sum_Ioc_telescope_sub (by omega : Q - q ≤ Q - 1)]
    have hlt : Y < (Q : ℝ) + 1 := Nat.lt_floor_add_one Y
    have hpos2 : 0 ≤ bpt (Q - 1 + 1) := by dsimp [bpt]; positivity
    have hle1 : bpt (Q - q + 1) ≤ 1 / ((q : ℝ) * Y) := by
      dsimp [bpt]; rw [show (q : ℝ) + ((Q - q + 1 : ℕ) : ℝ) = (Q : ℝ) + 1 by
        exact_mod_cast (by omega : q + (Q - q + 1) = Q + 1)]
      exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
    linarith
  have htel_lor : (∑ s ∈ Finset.Ioc (Q - q) (Q - 1), lorInt s) ≤ (q : ℝ) * Y := by
    let F : ℕ → ℝ := fun k ↦ ∫ β in (bpt Q)..(bpt k), ‖signedLorentzian sv Y β‖
    have hcont_lor : Continuous (fun β : ℝ ↦ ‖signedLorentzian sv Y β‖) := by
      rw [show (fun β : ℝ ↦ ‖signedLorentzian sv Y β‖) =
          fun β : ℝ ↦ Real.pi ^ 2 / (Y ^ (-4 : ℤ) + 4 * Real.pi ^ 2 * β ^ 2) from
        funext fun β ↦ by
          rw [signedLorentzian_eq_prod_cpow hsv hY_pos β,
            norm_prod_four_cpow_half_eq_lorentzian hsv hY_pos]]
      exact Continuous.div continuous_const (by fun_prop) fun β ↦ by positivity
    have hdiff : ∀ s ∈ Finset.Ioc (Q - q) (Q - 1), lorInt s = F s - F (s + 1) := fun s _ ↦ by
      linarith [intervalIntegral.integral_add_adjacent_intervals
        (hcont_lor.intervalIntegrable (μ := volume) (bpt Q) (bpt (s + 1)))
        (hcont_lor.intervalIntegrable (μ := volume) (bpt (s + 1)) (bpt s))]
    have hFQ : F (Q - 1 + 1) = 0 := by
      rw [show Q - 1 + 1 = Q by omega]; exact intervalIntegral.integral_same
    rw [Finset.sum_congr rfl hdiff, sum_Ioc_telescope_sub (by omega : Q - q ≤ Q - 1), hFQ,
      sub_zero]
    have hb_le : bpt Q ≤ bpt (Q - q + 1) := by
      dsimp [bpt]; refine one_div_le_one_div_of_le (by positivity) ?_
      have : ((Q - q + 1 : ℕ) : ℝ) ≤ (Q : ℝ) := by exact_mod_cast (by omega : Q - q + 1 ≤ Q)
      nlinarith
    have houter := signedLorentzian_outer_int_le hsv hY_pos (by dsimp [bpt]; positivity) hb_le
    rw [show 1 / (4 * bpt Q) = (q : ℝ) * ((q : ℝ) + (Q : ℝ)) / 4 by
      dsimp [bpt]; field_simp] at houter
    have : (q : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hqQ
    have : (Q : ℝ) ≤ Y := Nat.floor_le hY_pos.le
    nlinarith
  have hq2e : (q : ℝ) ^ (-(1 / 4 - ε₁)) * (2 + Real.log (q : ℝ)) ≤
      (2 + 1 / ε₁) * (q : ℝ) ^ (-(1 / 4 - 2 * ε₁)) := calc
    _ ≤ (q : ℝ) ^ (-(1 / 4 - ε₁)) * ((2 + 1 / ε₁) * (q : ℝ) ^ ε₁) :=
          mul_le_mul_of_nonneg_left (two_add_log_le_rpow hq1 hε₁) (Real.rpow_nonneg hq_pos.le _)
    _ = (2 + 1 / ε₁) * ((q : ℝ) ^ (-(1 / 4 - ε₁)) * (q : ℝ) ^ ε₁) := by ring
    _ = (2 + 1 / ε₁) * (q : ℝ) ^ (-(1 / 4 - 2 * ε₁)) := by
          rw [← Real.rpow_add hq_pos]; congr 2; ring
  let innerSum : ℝ := (q : ℝ)⁻¹ * (∑ s ∈ Finset.Ioc (Q - q) (Q - 1), lorInt s) +
    (2 * 22 ^ 4) * (q : ℝ) * Y ^ 2 * ∑ s ∈ Finset.Ioc (Q - q) (Q - 1), (bpt s - bpt (s + 1))
  have hinner_le : innerSum ≤ (1 + 2 * 22 ^ 4) * Y := by
    have h1 : (q : ℝ)⁻¹ * (∑ s ∈ Finset.Ioc (Q - q) (Q - 1), lorInt s) ≤ Y :=
      (mul_le_mul_of_nonneg_left htel_lor (by positivity)).trans (by field_simp; rfl)
    have h2 : (2 * 22 ^ 4) * (q : ℝ) * Y ^ 2 *
        ∑ s ∈ Finset.Ioc (Q - q) (Q - 1), (bpt s - bpt (s + 1)) ≤ (2 * 22 ^ 4) * Y :=
      (mul_le_mul_of_nonneg_left htel_len (by positivity)).trans (by field_simp; rfl)
    dsimp [innerSum]; linarith
  have hsum_nn : 0 ≤ innerSum := add_nonneg
    (mul_nonneg (by positivity) (Finset.sum_nonneg fun s hs ↦
      intervalIntegral.integral_nonneg (hbpt_le s hs).1 fun _ _ ↦ norm_nonneg _))
    (mul_nonneg (by positivity) (Finset.sum_nonneg fun s hs ↦ sub_nonneg.mpr (hbpt_le s hs).1))
  have hlog_nn : 0 ≤ 2 + Real.log (q : ℝ) :=
    le_trans (Finset.sum_nonneg fun u hu ↦ (norm_nonneg _).trans
      (norm_fareySliverCoeff_le hq1 hqQ (Finset.mem_range.mp hu) (Nat.zero_le Q)))
      (sum_fareySliverCap_le hq1)
  calc _ ≤ ∑ u ∈ Finset.range q, ∑ s ∈ Finset.Ioc (Q - q) (Q - 1), ‖coeff u s * S_h u s‖ :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ ↦ norm_sum_le _ _)
    _ ≤ ∑ u ∈ Finset.range q, ∑ s ∈ Finset.Ioc (Q - q) (Q - 1),
          fareySliverCap q u * (Aqfac * (((q : ℝ)⁻¹ * lorInt s) +
            (2 * 22 ^ 4) * (q : ℝ) * Y ^ 2 * (bpt s - bpt (s + 1)))) :=
          Finset.sum_le_sum fun u hu ↦ Finset.sum_le_sum fun s hs ↦ hus_bound u hu s hs
    _ = (∑ u ∈ Finset.range q, fareySliverCap q u) * (Aqfac * innerSum) := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun u _ ↦ ?_
          dsimp [innerSum]; rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib,
            ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ (2 + Real.log (q : ℝ)) * (Aqfac * ((1 + 2 * 22 ^ 4) * Y)) :=
          mul_le_mul (sum_fareySliverCap_le hq1) (mul_le_mul_of_nonneg_left hinner_le hAqfac_nn)
            (mul_nonneg hAqfac_nn hsum_nn) hlog_nn
    _ = CK_inv * (1 + 2 * 22 ^ 4) * (∏ j : Fin 4, ((a j).natAbs : ℝ)) * P_half * Y *
          ((Nat.gcd q m.natAbs : ℕ) : ℝ) ^ ((1 : ℝ) / 4) *
          ((q : ℝ) ^ (-(1 / 4 - ε₁)) * (2 + Real.log (q : ℝ))) := by dsimp [Aqfac]; ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hq2e (by positivity)).trans (by
          dsimp [P_half]; ring_nf; rfl)

end PaperLib.NumberTheory.Analytic.CircleMethod
