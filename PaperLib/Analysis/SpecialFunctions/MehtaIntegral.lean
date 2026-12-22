/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Constructions.Pi

import PaperLib.Analysis.SpecialFunctions.GammaRatioAsymp
import PaperLib.Analysis.SpecialFunctions.LogCosine
import PaperLib.Analysis.SpecialFunctions.SelbergIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-!
# Mehta's Gaussian Vandermonde Integral and Standard Normal Moments

This module establishes **Mehta's integral** (the Gaussian Hermitian/$\beta$-ensemble Vandermonde
normalization) and the double-factorial / parity moment formula for the standard normal
distribution 100% under standard Lean axioms.

To evaluate Mehta's integral
$$I_{\mathrm{Mehta}}(M, c)
  = \int_{\mathbb{R}^M} \left(\prod_{n=0}^{M-1} e^{-x_n^2 / 2}\right)
    \prod_{0 \le j < k < M} |x_k - x_j|^{2c}\,\mathrm{d}x
  = (2\pi)^{M/2} \prod_{n=0}^{M-1} \frac{\Gamma(1 + (n + 1)c)}{\Gamma(1 + c)},$$
we rescale Selberg's integral (`Real.selberg_integral_Icc`) at $a = b = L + 1$ ($L \ge 1$) via the
affine cube map $x_n = \frac{1}{2} + \frac{t_n}{2\sqrt{2L}}$ on $[-\sqrt{2L}, \sqrt{2L}]^M$,
dominate the truncated integrands uniformly using $(1 - u)^L \le e^{-L u}$ and
polynomial-Gaussian growth bounds, pass to the $L \to \infty$ limit via Lebesgue's dominated
convergence theorem, and evaluate the resulting Gamma-quotient limit via Legendre's duplication
formula (`Real.Gamma_mul_Gamma_add_half`) and uniform complex Gamma ratio asymptotics
(`PaperLib.Complex.norm_gamma_ratio_div_cpow_sub_one_le`).

## Main declarations

* `Real.integrable_mehta`, `Real.mehta_integral`: integrability and exact Gamma-product formula
  for Mehta's integral for all $M \in \mathbb{N}$ and $c \ge 0$.
* `Real.mehta_integral_nat`, `Real.mehta_integral_gaussian_nat`: factorial and superfactorial
  specializations for integer parameters $c = k \in \mathbb{N}$ (unnormalized and normalized with
  respect to the standard Gaussian density).
* `Real.integral_pow_two_mul_exp_neg_sq_div_two`, `Real.integral_pow_mul_exp_neg_sq_div_two`:
  exact double-factorial and parity moment formulas for the standard normal distribution
  (building on `PaperLib.Analysis.SpecialFunctions.LogCosine`).
* `Real.mehta_integral_two_one`, `Real.mehta_integral_three_one`,
  `Real.not_integrable_mehta_two_of_le_neg_half`: concrete GUE evaluations ($M = 2, 3$, $c = 1$)
  and endpoint sharpness for $c \le -1/2$.

## References

* Christopher D. Sinclair, Jonathan M. Wells, *Hyperpfaffian Correlations for Beta-Ensembles:
  Beta an Even Square Integer*, arXiv:2509.05487 (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set Topology
open scoped BigOperators ENNReal Nat Pointwise

namespace Real

/-! ### Polynomial-Gaussian domination and Vandermonde bounds -/

private lemma abs_sub_le_one_add_mul (u v : ℝ) : |u - v| ≤ (1 + |u|) * (1 + |v|) := by
  have h1 := abs_sub u v
  have h2 : 0 ≤ |u| * |v| := mul_nonneg (abs_nonneg u) (abs_nonneg v)
  nlinarith

private lemma vandermonde_le_prod_one_add_abs (M : ℕ) {c : ℝ} (hc : 0 ≤ c) (t : Fin M → ℝ) :
    ∏ j : Fin M, ∏ k ∈ Finset.Ioi j, |t k - t j| ^ (2 * c) ≤
      ∏ n : Fin M, (1 + |t n|) ^ (2 * (M : ℝ) * c) := by
  let g : Fin M → ℝ := fun n ↦ (1 + |t n|) ^ (2 * c)
  have hg_ge : ∀ n : Fin M, 1 ≤ g n := fun n ↦
    one_le_rpow (by linarith [abs_nonneg (t n)]) (by positivity)
  have hg_nn : ∀ n : Fin M, 0 ≤ g n := fun n ↦ zero_le_one.trans (hg_ge n)
  have hstep1 : ∏ j : Fin M, ∏ k ∈ Finset.Ioi j, |t k - t j| ^ (2 * c) ≤
      ∏ j : Fin M, ∏ k ∈ Finset.Ioi j, (g k * g j) := by
    refine Finset.prod_le_prod₀ (fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦
      rpow_nonneg (abs_nonneg _) _) fun j _ ↦ ?_
    refine Finset.prod_le_prod₀ (fun _ _ ↦ rpow_nonneg (abs_nonneg _) _) fun k _ ↦ ?_
    rw [← mul_rpow (by linarith [abs_nonneg (t k)]) (by linarith [abs_nonneg (t j)])]
    exact rpow_le_rpow (abs_nonneg _) (abs_sub_le_one_add_mul (t k) (t j)) (by positivity)
  have hsplit : ∏ j : Fin M, ∏ k ∈ Finset.Ioi j, (g k * g j) =
      (∏ j : Fin M, ∏ k ∈ Finset.Ioi j, g k) * (∏ j : Fin M, ∏ k ∈ Finset.Ioi j, g j) := by
    simp_rw [Finset.prod_mul_distrib]
  have hleft : ∏ j : Fin M, ∏ k ∈ Finset.Ioi j, g k =
      ∏ n : Fin M, g n ^ (Finset.Iio n).card := by
    rw [(Finset.prod_comm' (fun _ _ ↦ by simp) :
      (∏ j : Fin M, ∏ k ∈ Finset.Ioi j, g k) = ∏ k : Fin M, ∏ j ∈ Finset.Iio k, g k)]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    rw [Finset.prod_const]
  have hright : ∏ j : Fin M, ∏ k ∈ Finset.Ioi j, g j =
      ∏ n : Fin M, g n ^ (Finset.Ioi n).card := by
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [Finset.prod_const]
  have hbound : ∏ n : Fin M, g n ^ ((Finset.Iio n).card + (Finset.Ioi n).card) ≤
      ∏ n : Fin M, g n ^ M := by
    refine Finset.prod_le_prod₀ (fun n _ ↦ pow_nonneg (hg_nn n) _) fun n _ ↦ ?_
    have hdisj : Disjoint (Finset.Iio n) (Finset.Ioi n) :=
      Finset.disjoint_left.mpr fun m hm1 hm2 ↦
        not_lt_of_gt (Finset.mem_Iio.mp hm1) (Finset.mem_Ioi.mp hm2)
    have hcard : (Finset.Iio n).card + (Finset.Ioi n).card ≤ M := by
      rw [← Finset.card_union_of_disjoint hdisj]
      exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin M)
    exact pow_le_pow_right₀ (hg_ge n) hcard
  refine hstep1.trans ?_
  rw [hsplit, hleft, hright, ← Finset.prod_mul_distrib]
  simp_rw [← pow_add]
  refine hbound.trans_eq ?_
  refine Finset.prod_congr rfl fun n _ ↦ ?_
  dsimp only [g]
  rw [← rpow_natCast, ← rpow_mul (by linarith [abs_nonneg (t n)])]
  congr 1; ring

private lemma one_add_abs_rpow_mul_exp_le (p : ℝ) (hp : 0 ≤ p) (u : ℝ) :
    (1 + |u|) ^ p * exp (-(u ^ 2 / 2)) ≤ (4 * (p + 1)) ^ p * exp (-(1 / 4) * u ^ 2) := by
  let K : ℝ := p + 1
  have hK : 1 ≤ K := by dsimp [K]; linarith
  have hK_pos : 0 < K := by linarith
  have hbase : 1 + |u| ≤ 4 * K * exp (u ^ 2 / (4 * K)) := by
    rcases le_or_gt |u| (2 * K) with hle | hgt
    · have hexp : 1 ≤ exp (u ^ 2 / (4 * K)) := one_le_exp (by positivity)
      calc
        1 + |u| ≤ 4 * K * 1 := by linarith
        _ ≤ 4 * K * exp (u ^ 2 / (4 * K)) := by gcongr
    · have hsq : 2 * K * |u| ≤ u ^ 2 := by
        calc
          2 * K * |u| ≤ |u| * |u| := mul_le_mul_of_nonneg_right hgt.le (abs_nonneg u)
          _ = |u| ^ 2 := (sq |u|).symm
          _ = u ^ 2 := sq_abs u
      have hdiv : 2 * |u| ≤ 4 * K * (u ^ 2 / (4 * K)) := by
        rw [mul_div_cancel₀ _ (by positivity)]
        nlinarith [abs_nonneg u, hK, hsq]
      calc
        1 + |u| ≤ 2 * |u| := by linarith
        _ ≤ 4 * K * (u ^ 2 / (4 * K)) := hdiv
        _ ≤ 4 * K * (u ^ 2 / (4 * K) + 1) := by gcongr; linarith
        _ ≤ 4 * K * exp (u ^ 2 / (4 * K)) := by gcongr; exact add_one_le_exp _
  have hrpow : (1 + |u|) ^ p ≤ (4 * K) ^ p * exp (u ^ 2 / 4) := by
    calc
      (1 + |u|) ^ p ≤ (4 * K * exp (u ^ 2 / (4 * K))) ^ p :=
        rpow_le_rpow (by linarith [abs_nonneg u]) hbase hp
      _ = (4 * K) ^ p * (exp (u ^ 2 / (4 * K))) ^ p :=
        mul_rpow (by positivity) (exp_pos _).le
      _ = (4 * K) ^ p * exp (p * (u ^ 2 / (4 * K))) := by
        rw [← Real.exp_mul, mul_comm (u ^ 2 / (4 * K)) p]
      _ ≤ (4 * K) ^ p * exp (u ^ 2 / 4) := by
        gcongr
        rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith [sq_nonneg u]
  calc
    (1 + |u|) ^ p * exp (-(u ^ 2 / 2)) ≤ ((4 * K) ^ p * exp (u ^ 2 / 4)) * exp (-(u ^ 2 / 2)) := by
      gcongr
    _ = (4 * (p + 1)) ^ p * exp (-(1 / 4) * u ^ 2) := by
      rw [mul_assoc, ← exp_add]; congr 2; ring

/-! ### Truncated rescaled Selberg integrands and dominated convergence -/

private noncomputable def mehtaBox (M L : ℕ) : Set (Fin M → ℝ) :=
  Set.pi Set.univ fun _ : Fin M ↦ Icc (-Real.sqrt (2 * (L : ℝ))) (Real.sqrt (2 * (L : ℝ)))

private lemma measurableSet_mehtaBox (M L : ℕ) : MeasurableSet (mehtaBox M L) :=
  MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc

private noncomputable def mehtaIntegrand (M : ℕ) (c : ℝ) (t : Fin M → ℝ) : ℝ :=
  (∏ n : Fin M, exp (-(t n ^ 2 / 2))) *
    (∏ j : Fin M, ∏ k ∈ Finset.Ioi j, |t k - t j| ^ (2 * c))

private noncomputable def mehtaApproxIntegrand (M : ℕ) (c : ℝ) (L : ℕ) (t : Fin M → ℝ) : ℝ :=
  (mehtaBox M L).indicator
    (fun t ↦ (∏ n : Fin M, (1 - t n ^ 2 / (2 * (L : ℝ))) ^ L) *
      (∏ j : Fin M, ∏ k ∈ Finset.Ioi j, |t k - t j| ^ (2 * c))) t

private lemma measurable_mehtaIntegrand (M : ℕ) (c : ℝ) : Measurable (mehtaIntegrand M c) := by
  unfold mehtaIntegrand
  refine (Finset.measurable_prod _ fun n _ ↦ ?_).mul
    (Finset.measurable_prod _ fun j _ ↦ Finset.measurable_prod _ fun k _ ↦ ?_)
  · exact Real.measurable_exp.comp (((measurable_pi_apply n).pow_const 2).div_const 2).neg
  · exact (continuous_abs.measurable.comp
      ((measurable_pi_apply k : Measurable fun t : Fin M → ℝ ↦ t k).sub
        (measurable_pi_apply j))).pow_const _

private lemma measurable_mehtaApproxIntegrand (M : ℕ) (c : ℝ) (L : ℕ) :
    Measurable (mehtaApproxIntegrand M c L) := by
  unfold mehtaApproxIntegrand
  refine Measurable.indicator ?_ (measurableSet_mehtaBox M L)
  refine (Finset.measurable_prod _ fun n _ ↦ ?_).mul
    (Finset.measurable_prod _ fun j _ ↦ Finset.measurable_prod _ fun k _ ↦ ?_)
  · exact (measurable_const.sub (((measurable_pi_apply n).pow_const 2).div_const _)).pow_const L
  · exact (continuous_abs.measurable.comp
      ((measurable_pi_apply k : Measurable fun t : Fin M → ℝ ↦ t k).sub
        (measurable_pi_apply j))).pow_const _

private lemma mehtaApproxIntegrand_nonneg (M : ℕ) (c : ℝ) (L : ℕ) (t : Fin M → ℝ) :
    0 ≤ mehtaApproxIntegrand M c L t := by
  unfold mehtaApproxIntegrand
  by_cases ht : t ∈ mehtaBox M L
  · rw [indicator_of_mem ht]
    refine mul_nonneg (Finset.prod_nonneg fun n _ ↦ pow_nonneg ?_ L)
      (Finset.prod_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ rpow_nonneg (abs_nonneg _) _)
    have htn := ht n (mem_univ n)
    rw [mem_Icc] at htn
    have hsq : t n ^ 2 ≤ 2 * (L : ℝ) := by
      have habs : |t n| ≤ Real.sqrt (2 * (L : ℝ)) := abs_le.mpr htn
      calc
        t n ^ 2 = |t n| ^ 2 := (sq_abs (t n)).symm
        _ ≤ Real.sqrt (2 * (L : ℝ)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs 2
        _ = 2 * (L : ℝ) := sq_sqrt (by positivity)
    rcases eq_or_lt_of_le (Nat.cast_nonneg L : (0 : ℝ) ≤ L) with hL0 | hL_pos
    · rw [← hL0]; simp
    · exact sub_nonneg.mpr ((div_le_one (by positivity)).mpr hsq)
  · rw [indicator_of_notMem ht]

private lemma mehtaApproxIntegrand_le_bound (M : ℕ) {c : ℝ} (hc : 0 ≤ c) (L : ℕ)
    (t : Fin M → ℝ) :
    ‖mehtaApproxIntegrand M c L t‖ ≤
      ∏ n : Fin M, ((4 * (2 * (M : ℝ) * c + 1)) ^ (2 * (M : ℝ) * c) *
        exp (-(1 / 4) * t n ^ 2)) := by
  rw [Real.norm_of_nonneg (mehtaApproxIntegrand_nonneg M c L t)]
  have hdom_nn : 0 ≤ ∏ n : Fin M, ((4 * (2 * (M : ℝ) * c + 1)) ^ (2 * (M : ℝ) * c) *
      exp (-(1 / 4) * t n ^ 2)) :=
    Finset.prod_nonneg fun _ _ ↦ mul_nonneg (rpow_nonneg (by positivity) _) (exp_pos _).le
  by_cases ht : t ∈ mehtaBox M L
  · unfold mehtaApproxIntegrand
    rw [indicator_of_mem ht]
    have hprod_exp : ∏ n : Fin M, (1 - t n ^ 2 / (2 * (L : ℝ))) ^ L ≤
        ∏ n : Fin M, exp (-(t n ^ 2 / 2)) := by
      refine Finset.prod_le_prod₀ (fun n _ ↦ pow_nonneg ?_ L) fun n _ ↦ ?_
      · have htn := ht n (mem_univ n); rw [mem_Icc] at htn
        have hsq : t n ^ 2 ≤ 2 * (L : ℝ) := by
          calc
            t n ^ 2 = |t n| ^ 2 := (sq_abs (t n)).symm
            _ ≤ Real.sqrt (2 * (L : ℝ)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr htn) 2
            _ = 2 * (L : ℝ) := sq_sqrt (by positivity)
        rcases eq_or_lt_of_le (Nat.cast_nonneg L : (0 : ℝ) ≤ L) with hL0 | hL_pos
        · rw [← hL0]; simp
        · exact sub_nonneg.mpr ((div_le_one (by positivity)).mpr hsq)
      · rcases eq_or_lt_of_le (Nat.cast_nonneg L : (0 : ℝ) ≤ L) with hL0 | hL_pos
        · have hLnat : L = 0 := Nat.cast_eq_zero.mp hL0.symm
          have htn := ht n (mem_univ n)
          simp only [hLnat, Nat.cast_zero, mul_zero, Real.sqrt_zero, neg_zero, mem_Icc] at htn
          have htn0 : t n = 0 := by linarith
          simp [hLnat, htn0]
        · have htn := ht n (mem_univ n); rw [mem_Icc] at htn
          have hsq : t n ^ 2 ≤ 2 * (L : ℝ) := by
            calc
              t n ^ 2 = |t n| ^ 2 := (sq_abs (t n)).symm
              _ ≤ Real.sqrt (2 * (L : ℝ)) ^ 2 :=
                pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr htn) 2
              _ = 2 * (L : ℝ) := sq_sqrt (by positivity)
          have h1 : 0 ≤ 1 - t n ^ 2 / (2 * (L : ℝ)) :=
            sub_nonneg.mpr ((div_le_one (by positivity)).mpr hsq)
          have h2 : 1 - t n ^ 2 / (2 * (L : ℝ)) ≤ exp (-(t n ^ 2 / (2 * (L : ℝ)))) := by
            simpa only [sub_eq_add_neg, add_comm (1 : ℝ)] using
              add_one_le_exp (-(t n ^ 2 / (2 * (L : ℝ))))
          calc
            (1 - t n ^ 2 / (2 * (L : ℝ))) ^ L ≤ (exp (-(t n ^ 2 / (2 * (L : ℝ))))) ^ L :=
              pow_le_pow_left₀ h1 h2 L
            _ = exp (-(t n ^ 2 / 2)) := by
              rw [← exp_natCast_mul]; congr 1; field_simp [hL_pos.ne']
    have hvand := vandermonde_le_prod_one_add_abs M hc t
    calc
      (∏ n : Fin M, (1 - t n ^ 2 / (2 * (L : ℝ))) ^ L) *
          (∏ j : Fin M, ∏ k ∈ Finset.Ioi j, |t k - t j| ^ (2 * c))
        ≤ (∏ n : Fin M, exp (-(t n ^ 2 / 2))) *
            (∏ n : Fin M, (1 + |t n|) ^ (2 * (M : ℝ) * c)) :=
          mul_le_mul hprod_exp hvand
            (Finset.prod_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ rpow_nonneg (abs_nonneg _) _)
            (Finset.prod_nonneg fun _ _ ↦ (exp_pos _).le)
      _ = ∏ n : Fin M, ((1 + |t n|) ^ (2 * (M : ℝ) * c) * exp (-(t n ^ 2 / 2))) := by
          rw [← Finset.prod_mul_distrib]
          exact Finset.prod_congr rfl fun n _ ↦ mul_comm _ _
      _ ≤ ∏ n : Fin M, ((4 * (2 * (M : ℝ) * c + 1)) ^ (2 * (M : ℝ) * c) *
            exp (-(1 / 4) * t n ^ 2)) := by
          refine Finset.prod_le_prod₀ (fun n _ ↦ mul_nonneg
            (rpow_nonneg (by linarith [abs_nonneg (t n)]) _) (exp_pos _).le) fun n _ ↦ ?_
          exact one_add_abs_rpow_mul_exp_le (2 * (M : ℝ) * c) (by positivity) (t n)
  · unfold mehtaApproxIntegrand; rw [indicator_of_notMem ht]; exact hdom_nn

private lemma integrable_mehtaBound (M : ℕ) {c : ℝ} (_hc : 0 ≤ c) :
    Integrable fun t : Fin M → ℝ ↦
      ∏ n : Fin M, ((4 * (2 * (M : ℝ) * c + 1)) ^ (2 * (M : ℝ) * c) *
        exp (-(1 / 4) * t n ^ 2)) := by
  rw [MeasureTheory.volume_pi]
  exact Integrable.fintype_prod fun _ ↦
    (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 4)).const_mul _

private lemma tendsto_finset_prod' {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ} {g : ι → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (g i))) :
    Tendsto (fun k ↦ ∏ i ∈ s, f i k) atTop (𝓝 (∏ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    simp_rw [Finset.prod_insert has]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma tendsto_mehtaApproxIntegrand (M : ℕ) (c : ℝ) (t : Fin M → ℝ) :
    Tendsto (fun k : ℕ ↦ mehtaApproxIntegrand M c (k + 1) t) atTop
      (𝓝 (mehtaIntegrand M c t)) := by
  have hev_mem : ∀ᶠ k : ℕ in atTop, t ∈ mehtaBox M (k + 1) := by
    refine Filter.eventually_atTop.mpr ⟨⌈∑ n : Fin M, t n ^ 2⌉₊, fun k hk n _ ↦ ?_⟩
    have hsum_le : t n ^ 2 ≤ ∑ m : Fin M, t m ^ 2 :=
      Finset.single_le_sum (fun m _ ↦ sq_nonneg (t m)) (Finset.mem_univ n)
    have hk_ge : ∑ m : Fin M, t m ^ 2 ≤ (k : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hk)
    have hsq_le : t n ^ 2 ≤ 2 * ((k + 1 : ℕ) : ℝ) := by
      have : (k : ℝ) ≤ 2 * ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
      linarith
    have habs_le : |t n| ≤ Real.sqrt (2 * ((k + 1 : ℕ) : ℝ)) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt hsq_le
    exact mem_Icc.mpr (abs_le.mp habs_le)
  have hprod_lim : Tendsto
      (fun k : ℕ ↦ ∏ n : Fin M, (1 - t n ^ 2 / (2 * ((k + 1 : ℕ) : ℝ))) ^ (k + 1))
      atTop (𝓝 (∏ n : Fin M, exp (-(t n ^ 2 / 2)))) := by
    refine tendsto_finset_prod' Finset.univ fun n _ ↦ ?_
    have hbase := (Real.tendsto_one_add_div_pow_exp (-(t n ^ 2 / 2))).comp (tendsto_add_atTop_nat 1)
    refine hbase.congr fun k ↦ ?_
    dsimp only [Function.comp_apply]
    have hk1 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    congr 1; push_cast at hk1 ⊢; field_simp [hk1.ne']; ring
  have hlim_body : Tendsto
      (fun k : ℕ ↦ (∏ n : Fin M, (1 - t n ^ 2 / (2 * ((k + 1 : ℕ) : ℝ))) ^ (k + 1)) *
        (∏ j : Fin M, ∏ i ∈ Finset.Ioi j, |t i - t j| ^ (2 * c)))
      atTop (𝓝 (mehtaIntegrand M c t)) :=
    hprod_lim.mul_const _
  refine hlim_body.congr' ?_
  filter_upwards [hev_mem] with k hk
  unfold mehtaApproxIntegrand
  rw [indicator_of_mem hk]

/-! ### Rescaling Selberg's integral and evaluating the Gamma-ratio limit -/

private lemma two_mul_sum_card_Ioi (M : ℕ) :
    2 * ∑ j : Fin M, (Finset.Ioi j).card = M * (M - 1) := by
  induction M with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_succ, Fin.card_Ioi, Fin.val_zero]
    have hcongr : ∑ i : Fin n, (Finset.Ioi i.succ).card =
        ∑ i : Fin n, (Finset.Ioi i).card := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [Fin.card_Ioi, Fin.val_succ]; omega
    rw [hcongr, mul_add, ih]
    cases n with
    | zero => simp
    | succ k => simp; ring

private lemma sum_fin_val_cast (m : ℕ) :
    ∑ n : Fin (m + 1), (n.val : ℝ) = ((m + 1 : ℕ) : ℝ) * (m : ℝ) / 2 := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc, Fin.val_last]
    simp only [Fin.val_castSucc]
    rw [ih]
    push_cast; ring

private lemma integral_mehtaApproxIntegrand_eq_selberg (m : ℕ) {c : ℝ} (_hc : 0 ≤ c) (L : ℕ)
    (hL : 1 ≤ L) :
    ∫ t : Fin (m + 1) → ℝ, mehtaApproxIntegrand (m + 1) c L t =
      (4 : ℝ) ^ ((m + 1) * L) *
        (2 * Real.sqrt (2 * (L : ℝ))) ^ (((m + 1 : ℕ) : ℝ) + ((m + 1 : ℕ) : ℝ) * (m : ℝ) * c) *
        ∫ x in Set.pi Set.univ (fun _ : Fin (m + 1) ↦ Icc (0 : ℝ) 1),
          (∏ n : Fin (m + 1), x n ^ (((L : ℝ) + 1) - 1) * (1 - x n) ^ (((L : ℝ) + 1) - 1)) *
            (∏ j : Fin (m + 1), ∏ k ∈ Finset.Ioi j, |x k - x j| ^ (2 * c)) := by
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  have hsqrt_pos : 0 < Real.sqrt (2 * (L : ℝ)) := Real.sqrt_pos.mpr (by positivity)
  let r : ℝ := (2 * Real.sqrt (2 * (L : ℝ)))⁻¹
  have hr_pos : 0 < r := inv_pos.mpr (by positivity)
  let c₀ : Fin (m + 1) → ℝ := fun _ ↦ 1 / 2
  let Q₀ : Set (Fin (m + 1) → ℝ) := Set.pi Set.univ fun _ : Fin (m + 1) ↦ Icc (0 : ℝ) 1
  let selb : (Fin (m + 1) → ℝ) → ℝ := fun x ↦
    (∏ n : Fin (m + 1), x n ^ (((L : ℝ) + 1) - 1) * (1 - x n) ^ (((L : ℝ) + 1) - 1)) *
      (∏ j : Fin (m + 1), ∏ k ∈ Finset.Ioi j, |x k - x j| ^ (2 * c))
  have hsmul_pre : r • mehtaBox (m + 1) L = (Homeomorph.addLeft c₀) ⁻¹' Q₀ := by
    ext y; constructor
    · rintro ⟨t, ht, rfl⟩ n _
      have htn := ht n (mem_univ n); rw [mem_Icc] at htn
      simp only [Homeomorph.coe_addLeft, Pi.add_apply, Pi.smul_apply, smul_eq_mul, c₀, mem_Icc]
      have h1 : r * (-Real.sqrt (2 * (L : ℝ))) ≤ r * t n :=
        mul_le_mul_of_nonneg_left htn.1 hr_pos.le
      have h2 : r * t n ≤ r * Real.sqrt (2 * (L : ℝ)) :=
        mul_le_mul_of_nonneg_left htn.2 hr_pos.le
      have hrr : r * Real.sqrt (2 * (L : ℝ)) = 1 / 2 := by
        dsimp [r]; field_simp [hsqrt_pos.ne']
      rw [mul_neg, hrr] at h1; rw [hrr] at h2
      exact ⟨by linarith, by linarith⟩
    · intro hy
      refine ⟨r⁻¹ • y, fun n _ ↦ ?_, smul_inv_smul₀ hr_pos.ne' y⟩
      have hyn := hy n (mem_univ n)
      simp only [Homeomorph.coe_addLeft, Pi.add_apply, c₀, mem_Icc] at hyn
      simp only [Pi.smul_apply, smul_eq_mul, mem_Icc]
      have hrinv : r⁻¹ = 2 * Real.sqrt (2 * (L : ℝ)) := inv_inv _
      rw [hrinv]
      exact ⟨by nlinarith, by nlinarith⟩
  have hcov : ∫ t in mehtaBox (m + 1) L, selb (c₀ + r • t) =
      (r ^ (m + 1))⁻¹ * ∫ x in Q₀, selb x := by
    have h1 := Measure.setIntegral_comp_smul_of_pos volume (fun y ↦ selb (c₀ + y))
      (mehtaBox (m + 1) L) hr_pos
    rw [Module.finrank_fin_fun ℝ, smul_eq_mul, hsmul_pre] at h1
    have h2 := (measurePreserving_add_left volume c₀).setIntegral_preimage_emb
      (Homeomorph.addLeft c₀).measurableEmbedding selb Q₀
    simpa only [Homeomorph.coe_addLeft] using h1.trans (congr_arg (fun z ↦ (r ^ (m + 1))⁻¹ * z) h2)
  let P_card : ℕ := ∑ j : Fin (m + 1), (Finset.Ioi j).card
  have hP_eq : 2 * (P_card : ℝ) = ((m + 1 : ℕ) : ℝ) * (m : ℝ) := by
    have hnat := two_mul_sum_card_Ioi (m + 1)
    simp only [Nat.add_sub_cancel] at hnat
    exact_mod_cast hnat
  have hpoint : EqOn (fun t ↦ selb (c₀ + r • t))
      (fun t ↦ ((1 / 4 : ℝ) ^ L) ^ (m + 1) * r ^ (((m + 1 : ℕ) : ℝ) * (m : ℝ) * c) *
        ((∏ n : Fin (m + 1), (1 - t n ^ 2 / (2 * (L : ℝ))) ^ L) *
          (∏ j : Fin (m + 1), ∏ k ∈ Finset.Ioi j, |t k - t j| ^ (2 * c))))
      (mehtaBox (m + 1) L) := fun t ht ↦ by
    have hbeta : ∏ n : Fin (m + 1),
        (c₀ n + r * t n) ^ (((L : ℝ) + 1) - 1) * (1 - (c₀ n + r * t n)) ^ (((L : ℝ) + 1) - 1) =
        ((1 / 4 : ℝ) ^ L) ^ (m + 1) * ∏ n : Fin (m + 1), (1 - t n ^ 2 / (2 * (L : ℝ))) ^ L := by
      rw [show ((1 / 4 : ℝ) ^ L) ^ (m + 1) = ∏ _ : Fin (m + 1), ((1 / 4 : ℝ) ^ L) by simp,
        ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun n _ ↦ ?_
      have htn := ht n (mem_univ n); rw [mem_Icc] at htn
      have hrr : r * Real.sqrt (2 * (L : ℝ)) = 1 / 2 := by
        dsimp [r]; field_simp [hsqrt_pos.ne']
      have hx_nn : 0 ≤ c₀ n + r * t n := by
        have := mul_le_mul_of_nonneg_left htn.1 hr_pos.le
        rw [mul_neg, hrr] at this; dsimp [c₀]; linarith
      have h1x_nn : 0 ≤ 1 - (c₀ n + r * t n) := by
        have := mul_le_mul_of_nonneg_left htn.2 hr_pos.le
        rw [hrr] at this; dsimp [c₀]; linarith
      rw [add_sub_cancel_right, ← mul_rpow hx_nn h1x_nn, rpow_natCast]
      have hquad : (c₀ n + r * t n) * (1 - (c₀ n + r * t n)) =
          (1 / 4) * (1 - t n ^ 2 / (2 * (L : ℝ))) := by
        have hr_sq : r ^ 2 = (8 * (L : ℝ))⁻¹ := by
          dsimp [r]; rw [inv_pow, mul_pow, sq_sqrt (by positivity)]; ring
        dsimp [c₀]
        calc
          (1 / 2 + r * t n) * (1 - (1 / 2 + r * t n)) = 1 / 4 - r ^ 2 * t n ^ 2 := by ring
          _ = 1 / 4 - (8 * (L : ℝ))⁻¹ * t n ^ 2 := by rw [hr_sq]
          _ = (1 / 4) * (1 - t n ^ 2 / (2 * (L : ℝ))) := by field_simp [hL_pos.ne']; ring
      rw [hquad, mul_pow]
    have hvand : ∏ j : Fin (m + 1), ∏ k ∈ Finset.Ioi j,
        |(c₀ k + r * t k) - (c₀ j + r * t j)| ^ (2 * c) =
        r ^ (((m + 1 : ℕ) : ℝ) * (m : ℝ) * c) *
          ∏ j : Fin (m + 1), ∏ k ∈ Finset.Ioi j, |t k - t j| ^ (2 * c) := by
      have hterm : ∀ j : Fin (m + 1), ∀ k ∈ Finset.Ioi j,
          |(c₀ k + r * t k) - (c₀ j + r * t j)| ^ (2 * c) =
            r ^ (2 * c) * |t k - t j| ^ (2 * c) := fun j k _ ↦ by
        have hsub : (c₀ k + r * t k) - (c₀ j + r * t j) = r * (t k - t j) := by dsimp [c₀]; ring
        rw [hsub, abs_mul, abs_of_pos hr_pos, mul_rpow hr_pos.le (abs_nonneg _)]
      calc
        ∏ j : Fin (m + 1), ∏ k ∈ Finset.Ioi j, |(c₀ k + r * t k) - (c₀ j + r * t j)| ^ (2 * c)
          = ∏ j : Fin (m + 1), ∏ k ∈ Finset.Ioi j, (r ^ (2 * c) * |t k - t j| ^ (2 * c)) :=
            Finset.prod_congr rfl fun j _ ↦ Finset.prod_congr rfl fun k hk ↦ hterm j k hk
        _ = (∏ j : Fin (m + 1), (r ^ (2 * c)) ^ (Finset.Ioi j).card) *
              (∏ j : Fin (m + 1), ∏ k ∈ Finset.Ioi j, |t k - t j| ^ (2 * c)) := by
            simp_rw [Finset.prod_mul_distrib, Finset.prod_const]
        _ = r ^ (((m + 1 : ℕ) : ℝ) * (m : ℝ) * c) *
              (∏ j : Fin (m + 1), ∏ k ∈ Finset.Ioi j, |t k - t j| ^ (2 * c)) := by
            congr 1
            have hpow_j : ∀ j : Fin (m + 1),
                (r ^ (2 * c)) ^ (Finset.Ioi j).card = r ^ (2 * c * ((Finset.Ioi j).card : ℝ)) :=
              fun j ↦ by rw [← rpow_natCast, ← rpow_mul hr_pos.le]
            rw [Finset.prod_congr rfl fun j _ ↦ hpow_j j, ← rpow_sum_of_pos hr_pos]
            congr 1
            rw [← Finset.mul_sum, ← Nat.cast_sum]
            change 2 * c * (P_card : ℝ) = ((m + 1 : ℕ) : ℝ) * (m : ℝ) * c
            rw [show 2 * c * (P_card : ℝ) = c * (2 * (P_card : ℝ)) by ring, hP_eq]; ring
    dsimp only [selb]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [hbeta, hvand]; ring
  rw [setIntegral_congr_fun (measurableSet_mehtaBox (m + 1) L) hpoint, integral_const_mul] at hcov
  have hbox_eq : ∫ t in mehtaBox (m + 1) L,
      (∏ n : Fin (m + 1), (1 - t n ^ 2 / (2 * (L : ℝ))) ^ L) *
        (∏ j : Fin (m + 1), ∏ k ∈ Finset.Ioi j, |t k - t j| ^ (2 * c)) =
      ∫ t : Fin (m + 1) → ℝ, mehtaApproxIntegrand (m + 1) c L t := by
    rw [← integral_indicator (measurableSet_mehtaBox (m + 1) L)]; rfl
  rw [hbox_eq] at hcov
  have h14_ne : ((1 / 4 : ℝ) ^ L) ^ (m + 1) ≠ 0 := by positivity
  have hr_pow_ne : r ^ (((m + 1 : ℕ) : ℝ) * (m : ℝ) * c) ≠ 0 := (rpow_pos_of_pos hr_pos _).ne'
  have hsolve : ∫ t : Fin (m + 1) → ℝ, mehtaApproxIntegrand (m + 1) c L t =
      (((1 / 4 : ℝ) ^ L) ^ (m + 1))⁻¹ * (r ^ (((m + 1 : ℕ) : ℝ) * (m : ℝ) * c))⁻¹ *
        (r ^ (m + 1))⁻¹ * ∫ x in Q₀, selb x := by
    calc
      ∫ t : Fin (m + 1) → ℝ, mehtaApproxIntegrand (m + 1) c L t
        = (((1 / 4 : ℝ) ^ L) ^ (m + 1))⁻¹ * (r ^ (((m + 1 : ℕ) : ℝ) * (m : ℝ) * c))⁻¹ *
            (((1 / 4 : ℝ) ^ L) ^ (m + 1) * r ^ (((m + 1 : ℕ) : ℝ) * (m : ℝ) * c) *
              ∫ t : Fin (m + 1) → ℝ, mehtaApproxIntegrand (m + 1) c L t) := by
          field_simp [h14_ne, hr_pow_ne]
      _ = (((1 / 4 : ℝ) ^ L) ^ (m + 1))⁻¹ * (r ^ (((m + 1 : ℕ) : ℝ) * (m : ℝ) * c))⁻¹ *
            ((r ^ (m + 1))⁻¹ * ∫ x in Q₀, selb x) := by rw [hcov]
      _ = _ := by ring
  rw [hsolve]; congr 1
  have hinv14 : (((1 / 4 : ℝ) ^ L) ^ (m + 1))⁻¹ = (4 : ℝ) ^ ((m + 1) * L) := by
    rw [one_div, inv_pow, inv_pow, inv_inv, ← pow_mul, mul_comm L (m + 1)]
  have hrinv_eq : r⁻¹ = 2 * Real.sqrt (2 * (L : ℝ)) := inv_inv _
  have hr_comb : (r ^ (((m + 1 : ℕ) : ℝ) * (m : ℝ) * c))⁻¹ * (r ^ (m + 1))⁻¹ =
      (2 * Real.sqrt (2 * (L : ℝ))) ^ (((m + 1 : ℕ) : ℝ) + ((m + 1 : ℕ) : ℝ) * (m : ℝ) * c) := by
    rw [← inv_rpow hr_pos.le, ← inv_pow, ← rpow_natCast (r⁻¹) (m + 1),
      ← rpow_add (inv_pos.mpr hr_pos), hrinv_eq, add_comm]
  rw [mul_assoc, hinv14, hr_comb]

private lemma tendsto_real_gamma_ratio_div_rpow (a b : ℝ) :
    Tendsto (fun L : ℕ ↦ Gamma ((L : ℝ) + a) / Gamma ((L : ℝ) + b) / (L : ℝ) ^ (a - b))
      atTop (𝓝 1) := by
  let R : ℝ := max |a| |b|
  have hR : 0 ≤ R := le_max_of_le_left (abs_nonneg a)
  have ha : ‖(a : ℂ)‖ ≤ R := by rw [Complex.norm_real, Real.norm_eq_abs]; exact le_max_left _ _
  have hb : ‖(b : ℂ)‖ ≤ R := by rw [Complex.norm_real, Real.norm_eq_abs]; exact le_max_right _ _
  have hbound : ∀ᶠ L : ℕ in atTop,
      ‖Gamma ((L : ℝ) + a) / Gamma ((L : ℝ) + b) / (L : ℝ) ^ (a - b) - 1‖ ≤
        (16 + 12 * R ^ 2 + 4 * R) / (L : ℝ) := by
    filter_upwards [Filter.eventually_ge_atTop (⌈8 + 6 * R ^ 2 + 2 * R⌉₊ + 1)] with L hL
    have hL_ge : 8 + 6 * R ^ 2 + 2 * R ≤ (L : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr (by omega))
    have hL_pos : (0 : ℝ) < (L : ℝ) := by nlinarith [sq_nonneg R]
    have hc := PaperLib.Complex.norm_gamma_ratio_div_cpow_sub_one_le hR hL_ge ha hb
    have hcast : Complex.Gamma ((L : ℂ) + (a : ℂ)) / Complex.Gamma ((L : ℂ) + (b : ℂ)) /
        ((L : ℂ) ^ ((a : ℂ) - (b : ℂ))) - 1 =
        ((Gamma ((L : ℝ) + a) / Gamma ((L : ℝ) + b) / (L : ℝ) ^ (a - b) - 1 : ℝ) : ℂ) := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_add, ← Complex.ofReal_add,
        ← Complex.ofReal_sub, Complex.Gamma_ofReal, Complex.Gamma_ofReal,
        ← Complex.ofReal_cpow hL_pos.le]
      push_cast; rfl
    rwa [hcast, Complex.norm_real] at hc
  have hzero : Tendsto (fun L : ℕ ↦ (16 + 12 * R ^ 2 + 4 * R) / (L : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  exact tendsto_iff_norm_sub_tendsto_zero.mpr
    (squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) hbound hzero)

private lemma gamma_prod_scaled_eq (m : ℕ) {c : ℝ} (hc : 0 ≤ c) (L : ℕ) (hL : 1 ≤ L) :
    (4 : ℝ) ^ ((m + 1) * L) *
        (2 * Real.sqrt (2 * (L : ℝ))) ^ (((m + 1 : ℕ) : ℝ) + ((m + 1 : ℕ) : ℝ) * (m : ℝ) * c) *
        (∏ n : Fin (m + 1),
          (Gamma (((L : ℝ) + 1) + (n : ℝ) * c) * Gamma (((L : ℝ) + 1) + (n : ℝ) * c) *
            Gamma (((n : ℝ) + 1) * c + 1)) /
            (Gamma (((L : ℝ) + 1) + ((L : ℝ) + 1) + (((m + 1 : ℕ) : ℝ) + (n : ℝ) - 1) * c) *
              Gamma (1 + c))) =
      (2 * Real.pi) ^ (((m + 1 : ℕ) : ℝ) / 2) *
        ∏ n : Fin (m + 1),
          ((Gamma (1 + ((n : ℝ) + 1) * c) / Gamma (1 + c)) *
            (Gamma ((L : ℝ) + (1 + (n : ℝ) * c)) /
              Gamma ((L : ℝ) + (1 + ((m : ℝ) + (n : ℝ)) * c / 2)) /
              (L : ℝ) ^ ((1 + (n : ℝ) * c) - (1 + ((m : ℝ) + (n : ℝ)) * c / 2))) *
            (Gamma ((L : ℝ) + (1 + (n : ℝ) * c)) /
              Gamma ((L : ℝ) + (3 / 2 + ((m : ℝ) + (n : ℝ)) * c / 2)) /
              (L : ℝ) ^ ((1 + (n : ℝ) * c) - (3 / 2 + ((m : ℝ) + (n : ℝ)) * c / 2)))) := by
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  have hsqrt_pi_pos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  let α₁ : Fin (m + 1) → ℝ := fun n ↦ 1 + (n : ℝ) * c
  let β₁ : Fin (m + 1) → ℝ := fun n ↦ 1 + ((m : ℝ) + (n : ℝ)) * c / 2
  let β₂ : Fin (m + 1) → ℝ := fun n ↦ 3 / 2 + ((m : ℝ) + (n : ℝ)) * c / 2
  have hdup : ∀ n : Fin (m + 1),
      Gamma (((L : ℝ) + 1) + ((L : ℝ) + 1) + (((m + 1 : ℕ) : ℝ) + (n : ℝ) - 1) * c) =
        Gamma ((L : ℝ) + β₁ n) * Gamma ((L : ℝ) + β₂ n) *
          (2 : ℝ) ^ (2 * (L : ℝ) + 1 + ((m : ℝ) + (n : ℝ)) * c) / Real.sqrt Real.pi := fun n ↦ by
    have harg : ((L : ℝ) + 1) + ((L : ℝ) + 1) + (((m + 1 : ℕ) : ℝ) + (n : ℝ) - 1) * c =
        2 * ((L : ℝ) + β₁ n) := by dsimp [β₁]; push_cast; ring
    have hhalf : (L : ℝ) + β₁ n + 1 / 2 = (L : ℝ) + β₂ n := by dsimp [β₁, β₂]; ring
    have hgm := Real.Gamma_mul_Gamma_add_half ((L : ℝ) + β₁ n)
    rw [hhalf, ← harg] at hgm
    have hexp_eq :
        1 - (((L : ℝ) + 1) + ((L : ℝ) + 1) + (((m + 1 : ℕ) : ℝ) + (n : ℝ) - 1) * c) =
          -(2 * (L : ℝ) + 1 + ((m : ℝ) + (n : ℝ)) * c) := by
      push_cast; ring
    rw [hexp_eq, rpow_neg two_pos.le] at hgm
    have hp2 : (2 : ℝ) ^ (2 * (L : ℝ) + 1 + ((m : ℝ) + (n : ℝ)) * c) ≠ 0 :=
      (rpow_pos_of_pos two_pos _).ne'
    rw [eq_div_iff hsqrt_pi_pos.ne']
    calc
      Gamma (((L : ℝ) + 1) + ((L : ℝ) + 1) + (((m + 1 : ℕ) : ℝ) + (n : ℝ) - 1) * c) *
          Real.sqrt Real.pi
        = (Gamma (((L : ℝ) + 1) + ((L : ℝ) + 1) + (((m + 1 : ℕ) : ℝ) + (n : ℝ) - 1) * c) *
            ((2 : ℝ) ^ (2 * (L : ℝ) + 1 + ((m : ℝ) + (n : ℝ)) * c))⁻¹) *
            (2 : ℝ) ^ (2 * (L : ℝ) + 1 + ((m : ℝ) + (n : ℝ)) * c) * Real.sqrt Real.pi := by
          rw [inv_mul_cancel_right₀ hp2]
      _ = (Gamma (((L : ℝ) + 1) + ((L : ℝ) + 1) + (((m + 1 : ℕ) : ℝ) + (n : ℝ) - 1) * c) *
            ((2 : ℝ) ^ (2 * (L : ℝ) + 1 + ((m : ℝ) + (n : ℝ)) * c))⁻¹ * Real.sqrt Real.pi) *
            (2 : ℝ) ^ (2 * (L : ℝ) + 1 + ((m : ℝ) + (n : ℝ)) * c) := by ring
      _ = Gamma ((L : ℝ) + β₁ n) * Gamma ((L : ℝ) + β₂ n) *
            (2 : ℝ) ^ (2 * (L : ℝ) + 1 + ((m : ℝ) + (n : ℝ)) * c) := by rw [← hgm]
  have hterm : ∀ n : Fin (m + 1),
      (Gamma (((L : ℝ) + 1) + (n : ℝ) * c) * Gamma (((L : ℝ) + 1) + (n : ℝ) * c) *
          Gamma (((n : ℝ) + 1) * c + 1)) /
          (Gamma (((L : ℝ) + 1) + ((L : ℝ) + 1) + (((m + 1 : ℕ) : ℝ) + (n : ℝ) - 1) * c) *
            Gamma (1 + c)) =
        (Real.sqrt Real.pi * (2 : ℝ) ^ (-(2 * (L : ℝ) + 1 + ((m : ℝ) + (n : ℝ)) * c)) *
          (L : ℝ) ^ (-(1 / 2 + ((m : ℝ) - (n : ℝ)) * c))) *
          ((Gamma (1 + ((n : ℝ) + 1) * c) / Gamma (1 + c)) *
            (Gamma ((L : ℝ) + α₁ n) / Gamma ((L : ℝ) + β₁ n) / (L : ℝ) ^ (α₁ n - β₁ n)) *
            (Gamma ((L : ℝ) + α₁ n) / Gamma ((L : ℝ) + β₂ n) /
              (L : ℝ) ^ (α₁ n - β₂ n))) := fun n ↦ by
    rw [hdup n]
    have ha_eq : ((L : ℝ) + 1) + (n : ℝ) * c = (L : ℝ) + α₁ n := by dsimp [α₁]; ring
    have hc_eq : ((n : ℝ) + 1) * c + 1 = 1 + ((n : ℝ) + 1) * c := by ring
    rw [ha_eq, hc_eq, rpow_neg two_pos.le]
    have hL_pow : (L : ℝ) ^ (-(1 / 2 + ((m : ℝ) - (n : ℝ)) * c)) =
        (L : ℝ) ^ (α₁ n - β₁ n) * (L : ℝ) ^ (α₁ n - β₂ n) := by
      rw [← rpow_add hL_pos]; congr 1; dsimp [α₁, β₁, β₂]; ring
    rw [hL_pow]
    have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n.val
    have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    have hg1 : Gamma ((L : ℝ) + β₁ n) ≠ 0 :=
      (Gamma_pos_of_pos (by dsimp [β₁]; positivity)).ne'
    have hg2 : Gamma ((L : ℝ) + β₂ n) ≠ 0 :=
      (Gamma_pos_of_pos (by dsimp [β₂]; positivity)).ne'
    have hgc : Gamma (1 + c) ≠ 0 := (Gamma_pos_of_pos (by positivity)).ne'
    have hp2 : (2 : ℝ) ^ (2 * (L : ℝ) + 1 + ((m : ℝ) + (n : ℝ)) * c) ≠ 0 :=
      (rpow_pos_of_pos two_pos _).ne'
    have hLp1 : (L : ℝ) ^ (α₁ n - β₁ n) ≠ 0 := (rpow_pos_of_pos hL_pos _).ne'
    have hLp2 : (L : ℝ) ^ (α₁ n - β₂ n) ≠ 0 := (rpow_pos_of_pos hL_pos _).ne'
    field_simp [hg1, hg2, hgc, hp2, hLp1, hLp2, hsqrt_pi_pos.ne']
  have hprod_split :
      (∏ n : Fin (m + 1),
        (Gamma (((L : ℝ) + 1) + (n : ℝ) * c) * Gamma (((L : ℝ) + 1) + (n : ℝ) * c) *
          Gamma (((n : ℝ) + 1) * c + 1)) /
          (Gamma (((L : ℝ) + 1) + ((L : ℝ) + 1) + (((m + 1 : ℕ) : ℝ) + (n : ℝ) - 1) * c) *
            Gamma (1 + c))) =
      (∏ n : Fin (m + 1),
        (Real.sqrt Real.pi * (2 : ℝ) ^ (-(2 * (L : ℝ) + 1 + ((m : ℝ) + (n : ℝ)) * c)) *
          (L : ℝ) ^ (-(1 / 2 + ((m : ℝ) - (n : ℝ)) * c)))) *
      (∏ n : Fin (m + 1),
        ((Gamma (1 + ((n : ℝ) + 1) * c) / Gamma (1 + c)) *
          (Gamma ((L : ℝ) + α₁ n) / Gamma ((L : ℝ) + β₁ n) / (L : ℝ) ^ (α₁ n - β₁ n)) *
          (Gamma ((L : ℝ) + α₁ n) / Gamma ((L : ℝ) + β₂ n) / (L : ℝ) ^ (α₁ n - β₂ n)))) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun n _ ↦ hterm n
  rw [hprod_split, ← mul_assoc]
  congr 1
  simp_rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hsum_val := sum_fin_val_cast m
  have hsum2 : ∑ n : Fin (m + 1), -(2 * (L : ℝ) + 1 + ((m : ℝ) + (n : ℝ)) * c) =
      -(2 * ((m + 1 : ℕ) : ℝ) * (L : ℝ) + ((m + 1 : ℕ) : ℝ) +
        3 * ((m + 1 : ℕ) : ℝ) * (m : ℝ) * c / 2) := by
    simp only [Finset.sum_neg_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, ← Finset.sum_mul, hsum_val]
    push_cast; ring
  have hsumL : ∑ n : Fin (m + 1), -(1 / 2 + ((m : ℝ) - (n : ℝ)) * c) =
      -((((m + 1 : ℕ) : ℝ) + ((m + 1 : ℕ) : ℝ) * (m : ℝ) * c) / 2) := by
    simp only [Finset.sum_neg_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.sum_mul,
      hsum_val]
    push_cast; ring
  have hprod2 : ∏ n : Fin (m + 1), (2 : ℝ) ^ (-(2 * (L : ℝ) + 1 + ((m : ℝ) + (n : ℝ)) * c)) =
      (2 : ℝ) ^ (-(2 * ((m + 1 : ℕ) : ℝ) * (L : ℝ) + ((m + 1 : ℕ) : ℝ) +
        3 * ((m + 1 : ℕ) : ℝ) * (m : ℝ) * c / 2)) := by
    rw [← rpow_sum_of_pos two_pos, hsum2]
  have hprodL : ∏ n : Fin (m + 1), (L : ℝ) ^ (-(1 / 2 + ((m : ℝ) - (n : ℝ)) * c)) =
      (L : ℝ) ^ (-((((m + 1 : ℕ) : ℝ) + ((m + 1 : ℕ) : ℝ) * (m : ℝ) * c) / 2)) := by
    rw [← rpow_sum_of_pos hL_pos, hsumL]
  have h4_eq : (4 : ℝ) ^ ((m + 1) * L) = (2 : ℝ) ^ (2 * ((m + 1 : ℕ) : ℝ) * (L : ℝ)) := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, ← pow_mul, ← rpow_natCast (2 : ℝ)]
    congr 1; push_cast; ring
  let E : ℝ := ((m + 1 : ℕ) : ℝ) + ((m + 1 : ℕ) : ℝ) * (m : ℝ) * c
  have h2sqrt_eq : (2 * Real.sqrt (2 * (L : ℝ))) ^ E =
      (2 : ℝ) ^ (3 * E / 2) * (L : ℝ) ^ (E / 2) := by
    have hbase :
        2 * Real.sqrt (2 * (L : ℝ)) = (2 : ℝ) ^ ((3 : ℝ) / 2) * (L : ℝ) ^ ((1 : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, mul_rpow two_pos.le hL_pos.le, ← mul_assoc,
        ← rpow_one_add' two_pos.le (by norm_num)]
      congr 2; norm_num
    rw [hbase, mul_rpow (rpow_nonneg two_pos.le _) (rpow_nonneg hL_pos.le _),
      ← rpow_mul two_pos.le, ← rpow_mul hL_pos.le]
    congr 2 <;> ring
  have hsqrt_pi_pow : Real.sqrt Real.pi ^ (m + 1) = Real.pi ^ (((m + 1 : ℕ) : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← rpow_natCast (Real.pi ^ (1 / 2 : ℝ)), ← rpow_mul Real.pi_pos.le]
    congr 1; ring
  rw [hprod2, hprodL, h4_eq, h2sqrt_eq, hsqrt_pi_pow]
  have h2_comb : (2 : ℝ) ^ (2 * ((m + 1 : ℕ) : ℝ) * (L : ℝ)) * (2 : ℝ) ^ (3 * E / 2) *
      (2 : ℝ) ^ (-(2 * ((m + 1 : ℕ) : ℝ) * (L : ℝ) + ((m + 1 : ℕ) : ℝ) +
        3 * ((m + 1 : ℕ) : ℝ) * (m : ℝ) * c / 2)) =
      (2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) / 2) := by
    rw [← rpow_add two_pos, ← rpow_add two_pos]; congr 1; dsimp [E]; ring
  have hL_comb : (L : ℝ) ^ (E / 2) *
      (L : ℝ) ^ (-((((m + 1 : ℕ) : ℝ) + ((m + 1 : ℕ) : ℝ) * (m : ℝ) * c) / 2)) = 1 := by
    rw [← rpow_add hL_pos, show E / 2 + -((((m + 1 : ℕ) : ℝ) +
      ((m + 1 : ℕ) : ℝ) * (m : ℝ) * c) / 2) = 0 by dsimp [E]; ring, rpow_zero]
  calc
    (2 : ℝ) ^ (2 * ((m + 1 : ℕ) : ℝ) * (L : ℝ)) * ((2 : ℝ) ^ (3 * E / 2) * (L : ℝ) ^ (E / 2)) *
        (Real.pi ^ (((m + 1 : ℕ) : ℝ) / 2) *
          (2 : ℝ) ^ (-(2 * ((m + 1 : ℕ) : ℝ) * (L : ℝ) + ((m + 1 : ℕ) : ℝ) +
            3 * ((m + 1 : ℕ) : ℝ) * (m : ℝ) * c / 2)) *
          (L : ℝ) ^ (-((((m + 1 : ℕ) : ℝ) + ((m + 1 : ℕ) : ℝ) * (m : ℝ) * c) / 2)))
      = ((2 : ℝ) ^ (2 * ((m + 1 : ℕ) : ℝ) * (L : ℝ)) * (2 : ℝ) ^ (3 * E / 2) *
          (2 : ℝ) ^ (-(2 * ((m + 1 : ℕ) : ℝ) * (L : ℝ) + ((m + 1 : ℕ) : ℝ) +
            3 * ((m + 1 : ℕ) : ℝ) * (m : ℝ) * c / 2))) *
          Real.pi ^ (((m + 1 : ℕ) : ℝ) / 2) *
          ((L : ℝ) ^ (E / 2) *
            (L : ℝ) ^ (-((((m + 1 : ℕ) : ℝ) + ((m + 1 : ℕ) : ℝ) * (m : ℝ) * c) / 2))) := by ring
    _ = (2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) / 2) * Real.pi ^ (((m + 1 : ℕ) : ℝ) / 2) * 1 := by
        rw [h2_comb, hL_comb]
    _ = (2 * Real.pi) ^ (((m + 1 : ℕ) : ℝ) / 2) := by
        rw [mul_one, ← mul_rpow two_pos.le Real.pi_pos.le]

/-! ### Mehta's integral and factorial specializations -/

/-- Mehta's Gaussian Vandermonde integrand is Lebesgue integrable on `Fin M → ℝ` for every
`M : ℕ` and `0 ≤ c`. -/
theorem integrable_mehta (M : ℕ) {c : ℝ} (hc : 0 ≤ c) :
    Integrable fun x : Fin M → ℝ ↦
      (∏ n : Fin M, exp (-(x n ^ 2 / 2))) *
        (∏ j : Fin M, ∏ k ∈ Finset.Ioi j, |x k - x j| ^ (2 * c)) := by
  change Integrable (mehtaIntegrand M c)
  refine (integrable_mehtaBound M hc).mono' (measurable_mehtaIntegrand M c).aestronglyMeasurable ?_
  filter_upwards with t
  have hnn : 0 ≤ mehtaIntegrand M c t :=
    mul_nonneg (Finset.prod_nonneg fun _ _ ↦ (exp_pos _).le)
      (Finset.prod_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ rpow_nonneg (abs_nonneg _) _)
  rw [Real.norm_of_nonneg hnn]
  have hvand := vandermonde_le_prod_one_add_abs M hc t
  calc
    mehtaIntegrand M c t
      ≤ (∏ n : Fin M, exp (-(t n ^ 2 / 2))) *
          (∏ n : Fin M, (1 + |t n|) ^ (2 * (M : ℝ) * c)) :=
        mul_le_mul_of_nonneg_left hvand (Finset.prod_nonneg fun _ _ ↦ (exp_pos _).le)
    _ = ∏ n : Fin M, ((1 + |t n|) ^ (2 * (M : ℝ) * c) * exp (-(t n ^ 2 / 2))) := by
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun n _ ↦ mul_comm _ _
    _ ≤ ∏ n : Fin M, ((4 * (2 * (M : ℝ) * c + 1)) ^ (2 * (M : ℝ) * c) *
          exp (-(1 / 4) * t n ^ 2)) :=
        Finset.prod_le_prod₀ (fun n _ ↦ mul_nonneg (rpow_nonneg (by linarith [abs_nonneg (t n)]) _)
          (exp_pos _).le) fun n _ ↦
          one_add_abs_rpow_mul_exp_le (2 * (M : ℝ) * c) (by positivity) (t n)

/-- **Mehta's integral**: for every $M \in \mathbb{N}$ and every real $c \ge 0$,
$$\int_{\mathbb{R}^M} \left(\prod_{n=0}^{M-1} e^{-x_n^2 / 2}\right)
  \prod_{0 \le j < k < M} |x_k - x_j|^{2c}\,\mathrm{d}x
  = (2\pi)^{M/2} \prod_{n=0}^{M-1} \frac{\Gamma(1 + (n + 1)c)}{\Gamma(1 + c)}.$$ -/
theorem mehta_integral (M : ℕ) {c : ℝ} (hc : 0 ≤ c) :
    ∫ x : Fin M → ℝ,
        (∏ n : Fin M, exp (-(x n ^ 2 / 2))) *
          (∏ j : Fin M, ∏ k ∈ Finset.Ioi j, |x k - x j| ^ (2 * c)) =
      (2 * Real.pi) ^ ((M : ℝ) / 2) *
        ∏ n : Fin M, (Gamma (1 + ((n : ℝ) + 1) * c) / Gamma (1 + c)) := by
  cases M with
  | zero =>
    have hvol : (volume : Measure (Fin 0 → ℝ)).real Set.univ = 1 := by
      simp [Measure.real, MeasureTheory.volume_pi]
    simp [hvol]
  | succ m =>
    change ∫ x : Fin (m + 1) → ℝ, mehtaIntegrand (m + 1) c x = _
    have hdct : Tendsto
        (fun k : ℕ ↦ ∫ t : Fin (m + 1) → ℝ, mehtaApproxIntegrand (m + 1) c (k + 1) t)
        atTop (𝓝 (∫ t : Fin (m + 1) → ℝ, mehtaIntegrand (m + 1) c t)) :=
      tendsto_integral_of_dominated_convergence _
        (fun k ↦ (measurable_mehtaApproxIntegrand (m + 1) c (k + 1)).aestronglyMeasurable)
        (integrable_mehtaBound (m + 1) hc)
        (fun k ↦ Filter.Eventually.of_forall (mehtaApproxIntegrand_le_bound (m + 1) hc (k + 1)))
        (Filter.Eventually.of_forall (tendsto_mehtaApproxIntegrand (m + 1) c))
    have hlim_prod : Tendsto
        (fun L : ℕ ↦ (2 * Real.pi) ^ (((m + 1 : ℕ) : ℝ) / 2) *
          ∏ n : Fin (m + 1),
            ((Gamma (1 + ((n : ℝ) + 1) * c) / Gamma (1 + c)) *
              (Gamma ((L : ℝ) + (1 + (n : ℝ) * c)) /
                Gamma ((L : ℝ) + (1 + ((m : ℝ) + (n : ℝ)) * c / 2)) /
                (L : ℝ) ^ ((1 + (n : ℝ) * c) - (1 + ((m : ℝ) + (n : ℝ)) * c / 2))) *
              (Gamma ((L : ℝ) + (1 + (n : ℝ) * c)) /
                Gamma ((L : ℝ) + (3 / 2 + ((m : ℝ) + (n : ℝ)) * c / 2)) /
                (L : ℝ) ^ ((1 + (n : ℝ) * c) - (3 / 2 + ((m : ℝ) + (n : ℝ)) * c / 2)))))
        atTop
        (𝓝 ((2 * Real.pi) ^ (((m + 1 : ℕ) : ℝ) / 2) *
          ∏ n : Fin (m + 1), (Gamma (1 + ((n : ℝ) + 1) * c) / Gamma (1 + c)))) := by
      refine Tendsto.const_mul _ (tendsto_finset_prod' Finset.univ fun n _ ↦ ?_)
      have h1 := tendsto_real_gamma_ratio_div_rpow
        (1 + (n : ℝ) * c) (1 + ((m : ℝ) + (n : ℝ)) * c / 2)
      have h2 := tendsto_real_gamma_ratio_div_rpow
        (1 + (n : ℝ) * c) (3 / 2 + ((m : ℝ) + (n : ℝ)) * c / 2)
      simpa only [mul_one] using (tendsto_const_nhds.mul h1).mul h2
    have hlim_shift := hlim_prod.comp (tendsto_add_atTop_nat 1)
    have hcongr : (fun k : ℕ ↦ ∫ t : Fin (m + 1) → ℝ, mehtaApproxIntegrand (m + 1) c (k + 1) t) =
        ((fun L : ℕ ↦ (2 * Real.pi) ^ (((m + 1 : ℕ) : ℝ) / 2) *
          ∏ n : Fin (m + 1),
            ((Gamma (1 + ((n : ℝ) + 1) * c) / Gamma (1 + c)) *
              (Gamma ((L : ℝ) + (1 + (n : ℝ) * c)) /
                Gamma ((L : ℝ) + (1 + ((m : ℝ) + (n : ℝ)) * c / 2)) /
                (L : ℝ) ^ ((1 + (n : ℝ) * c) - (1 + ((m : ℝ) + (n : ℝ)) * c / 2))) *
              (Gamma ((L : ℝ) + (1 + (n : ℝ) * c)) /
                Gamma ((L : ℝ) + (3 / 2 + ((m : ℝ) + (n : ℝ)) * c / 2)) /
                (L : ℝ) ^ ((1 + (n : ℝ) * c) - (3 / 2 + ((m : ℝ) + (n : ℝ)) * c / 2))))) ∘
          fun k : ℕ ↦ k + 1) := by
      ext k
      dsimp only [Function.comp_apply]
      rw [integral_mehtaApproxIntegrand_eq_selberg m hc (k + 1) (Nat.succ_pos k),
        selberg_integral_Icc (m + 1) (by positivity) (by positivity) hc]
      have hprod_eq :
          (∏ n : Fin (m + 1),
            (Gamma (((k + 1 : ℕ) : ℝ) + 1 + (n : ℝ) * c) *
              Gamma (((k + 1 : ℕ) : ℝ) + 1 + (n : ℝ) * c) *
              Gamma (((n : ℝ) + 1) * c + 1)) /
              (Gamma (((k + 1 : ℕ) : ℝ) + 1 + (((k + 1 : ℕ) : ℝ) + 1) +
                (((m + 1 : ℕ) : ℝ) + (n : ℝ) - 1) * c) * Gamma (1 + c))) =
          (∏ n : Fin (m + 1),
            (Gamma ((((k + 1 : ℕ) : ℝ) + 1) + (n : ℝ) * c) *
              Gamma ((((k + 1 : ℕ) : ℝ) + 1) + (n : ℝ) * c) *
              Gamma (((n : ℝ) + 1) * c + 1)) /
              (Gamma ((((k + 1 : ℕ) : ℝ) + 1) + (((k + 1 : ℕ) : ℝ) + 1) +
                (((m + 1 : ℕ) : ℝ) + (n : ℝ) - 1) * c) * Gamma (1 + c))) := by
        refine Finset.prod_congr rfl fun n _ ↦ ?_; congr 3
      rw [hprod_eq]
      exact gamma_prod_scaled_eq m hc (k + 1) (Nat.succ_pos k)
    rw [hcongr] at hdct
    exact tendsto_nhds_unique hdct hlim_shift

/-- **Mehta's integral** for nonnegative integer exponent parameter $c = k \in \mathbb{N}$:
$$\int_{\mathbb{R}^M} \left(\prod_{n=0}^{M-1} e^{-x_n^2 / 2}\right)
  \prod_{0 \le j < i < M} |x_i - x_j|^{2k}\,\mathrm{d}x
  = (2\pi)^{M/2} \prod_{n=0}^{M-1} \frac{((n + 1)k)!}{k!}.$$ -/
theorem mehta_integral_nat (M k : ℕ) :
    ∫ x : Fin M → ℝ,
        (∏ n : Fin M, exp (-(x n ^ 2 / 2))) *
          (∏ j : Fin M, ∏ i ∈ Finset.Ioi j, |x i - x j| ^ (2 * (k : ℝ))) =
      (2 * Real.pi) ^ ((M : ℝ) / 2) *
        ∏ n : Fin M, ((((n.val + 1) * k).factorial : ℝ) / (k.factorial : ℝ)) := by
  rw [mehta_integral M (Nat.cast_nonneg k)]
  congr 1
  refine Finset.prod_congr rfl fun n _ ↦ ?_
  have h1 : Gamma (1 + ((n : ℝ) + 1) * (k : ℝ)) = (((n.val + 1) * k).factorial : ℝ) := by
    have : 1 + ((n : ℝ) + 1) * (k : ℝ) = (((n.val + 1) * k : ℕ) : ℝ) + 1 := by push_cast; ring
    rw [this, Real.Gamma_nat_eq_factorial]
  have h2 : Gamma (1 + (k : ℝ)) = (k.factorial : ℝ) := by
    have : 1 + (k : ℝ) = (k : ℝ) + 1 := add_comm _ _
    rw [this, Real.Gamma_nat_eq_factorial]
  rw [h1, h2]

/-- **Standard Gaussian Mehta integral** for $c = k \in \mathbb{N}$:
$$\int_{\mathbb{R}^M} \left(\prod_{n=0}^{M-1} \frac{e^{-x_n^2 / 2}}{\sqrt{2\pi}}\right)
  \prod_{0 \le j < i < M} |x_i - x_j|^{2k}\,\mathrm{d}x
  = \prod_{n=0}^{M-1} \frac{((n + 1)k)!}{k!}.$$ -/
theorem mehta_integral_gaussian_nat (M k : ℕ) :
    ∫ x : Fin M → ℝ,
        (∏ n : Fin M, (Real.sqrt (2 * Real.pi))⁻¹ * exp (-(x n ^ 2 / 2))) *
          (∏ j : Fin M, ∏ i ∈ Finset.Ioi j, |x i - x j| ^ (2 * (k : ℝ))) =
      ∏ n : Fin M, ((((n.val + 1) * k).factorial : ℝ) / (k.factorial : ℝ)) := by
  have hrew : (fun x : Fin M → ℝ ↦
      (∏ n : Fin M, (Real.sqrt (2 * Real.pi))⁻¹ * exp (-(x n ^ 2 / 2))) *
        (∏ j : Fin M, ∏ i ∈ Finset.Ioi j, |x i - x j| ^ (2 * (k : ℝ)))) =
      fun x : Fin M → ℝ ↦
        ((Real.sqrt (2 * Real.pi))⁻¹) ^ M *
          ((∏ n : Fin M, exp (-(x n ^ 2 / 2))) *
            (∏ j : Fin M, ∏ i ∈ Finset.Ioi j, |x i - x j| ^ (2 * (k : ℝ)))) := by
    ext x
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_assoc]
  rw [hrew, integral_const_mul, mehta_integral_nat M k, ← mul_assoc]
  have hnorm : ((Real.sqrt (2 * Real.pi))⁻¹) ^ M * (2 * Real.pi) ^ ((M : ℝ) / 2) = 1 := by
    have h2pi : 0 < 2 * Real.pi := by positivity
    rw [inv_pow, Real.sqrt_eq_rpow, ← rpow_natCast ((2 * Real.pi) ^ (1 / 2 : ℝ)),
      ← rpow_mul h2pi.le, ← rpow_neg h2pi.le, ← rpow_add h2pi]
    have hexp : -(1 / 2 * (M : ℝ)) + (M : ℝ) / 2 = 0 := by ring
    rw [hexp, rpow_zero]
  rw [hnorm, one_mul]

/-! ### Standard normal moments (double-factorial form) -/

/-- Even moments of the standard normal kernel on $\mathbb{R}$ in double-factorial form:
$$\int_{\mathbb{R}} x^{2j} e^{-x^2 / 2}\,\mathrm{d}x = \sqrt{2\pi}\,(2j - 1)!!.$$ -/
theorem integral_pow_two_mul_exp_neg_sq_div_two (j : ℕ) :
    ∫ x : ℝ, x ^ (2 * j) * exp (-(x ^ 2 / 2)) =
      Real.sqrt (2 * Real.pi) * ((2 * j - 1)‼ : ℝ) := by
  rw [integral_even_pow_mul_exp_neg_sq_div_two j, mul_div_assoc]
  congr 1
  cases j with
  | zero => simp
  | succ k =>
    have hnat : (2 * (k + 1)).factorial =
        (2 ^ (k + 1) * (k + 1).factorial) * (2 * (k + 1) - 1)‼ := by
      have h3 : 2 * (k + 1) = 2 * k + 1 + 1 := by omega
      rw [show 2 * (k + 1) - 1 = 2 * k + 1 by omega, h3,
        Nat.factorial_eq_mul_doubleFactorial (2 * k + 1), ← h3,
        Nat.doubleFactorial_two_mul (k + 1)]
    have hreal : ((2 * (k + 1)).factorial : ℝ) =
        ((2 : ℝ) ^ (k + 1) * ((k + 1).factorial : ℝ)) * ((2 * (k + 1) - 1 : ℕ)‼ : ℝ) := by
      exact_mod_cast hnat
    rw [hreal, mul_div_cancel_left₀ _ (by positivity)]

/-- All moments of the standard normal distribution $\mathcal{N}(0, 1)$:
$$\frac{1}{\sqrt{2\pi}} \int_{\mathbb{R}} x^m e^{-x^2 / 2}\,\mathrm{d}x
  = \begin{cases} (m - 1)!! & \text{if } m \text{ is even}, \\
  0 & \text{if } m \text{ is odd}. \end{cases}$$ -/
theorem integral_pow_mul_exp_neg_sq_div_two (m : ℕ) :
    (Real.sqrt (2 * Real.pi))⁻¹ * ∫ x : ℝ, x ^ m * exp (-(x ^ 2 / 2)) =
      if Even m then ((m - 1)‼ : ℝ) else 0 := by
  rcases Nat.even_or_odd m with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · have hev : Even (j + j) := ⟨j, rfl⟩
    rw [ite_eq_left hev, show j + j = 2 * j by ring, integral_pow_two_mul_exp_neg_sq_div_two j,
      inv_mul_cancel_left₀ (Real.sqrt_pos.mpr (by positivity)).ne']
  · have hodd : ¬ Even (2 * j + 1) := by
      rintro ⟨k, hk⟩; omega
    rw [ite_eq_right hodd, integral_odd_pow_mul_exp_neg_sq_div_two j, mul_zero]

/-! ### Concrete witnesses and endpoint sharpness -/

/-- Concrete evaluation of Mehta's integral for $M = 2$ and $c = 1$:
$$\int_{\mathbb{R}^2} e^{-(x_0^2 + x_1^2)/2} |x_1 - x_0|^2\,\mathrm{d}x = 4\pi.$$ -/
theorem mehta_integral_two_one :
    ∫ x : Fin 2 → ℝ,
        (∏ n : Fin 2, exp (-(x n ^ 2 / 2))) *
          (∏ j : Fin 2, ∏ k ∈ Finset.Ioi j, |x k - x j| ^ (2 * (1 : ℝ))) = 4 * Real.pi := by
  have h := mehta_integral_nat 2 1
  simp only [Nat.cast_one] at h
  rw [h, Fin.prod_univ_two]
  norm_num [Nat.factorial]
  ring

/-- Concrete evaluation of Mehta's integral for $M = 3$ and $c = 1$:
$$\int_{\mathbb{R}^3} e^{-(x_0^2 + x_1^2 + x_2^2)/2}
  \prod_{0 \le j < k < 3} |x_k - x_j|^2\,\mathrm{d}x = 12 (2\pi)^{3/2}.$$ -/
theorem mehta_integral_three_one :
    ∫ x : Fin 3 → ℝ,
        (∏ n : Fin 3, exp (-(x n ^ 2 / 2))) *
          (∏ j : Fin 3, ∏ k ∈ Finset.Ioi j, |x k - x j| ^ (2 * (1 : ℝ))) =
      12 * (2 * Real.pi) ^ ((3 : ℝ) / 2) := by
  have h := mehta_integral_nat 3 1
  simp only [Nat.cast_one] at h
  rw [h, Fin.prod_univ_three]
  norm_num [Nat.factorial]
  ring

/-- Sharpness of the hypothesis `0 ≤ c` in `Real.integrable_mehta`: for $M = 2$ and every
$c \le -1/2$, Mehta's integrand fails to be Lebesgue integrable on $\mathbb{R}^2$. -/
theorem not_integrable_mehta_two_of_le_neg_half {c : ℝ} (hc : c ≤ -(1 / 2)) :
    ¬ Integrable fun x : Fin 2 → ℝ ↦
      (∏ n : Fin 2, exp (-(x n ^ 2 / 2))) *
        (∏ j : Fin 2, ∏ k ∈ Finset.Ioi j, |x k - x j| ^ (2 * c)) := by
  intro hint
  let g : ℝ × ℝ → ℝ := fun p ↦
    (exp (-(p.1 ^ 2 / 2)) * exp (-(p.2 ^ 2 / 2))) * |p.2 - p.1| ^ (2 * c)
  have hg_eq : (fun x : Fin 2 → ℝ ↦
      (∏ n : Fin 2, exp (-(x n ^ 2 / 2))) *
        (∏ j : Fin 2, ∏ k ∈ Finset.Ioi j, |x k - x j| ^ (2 * c))) ∘
      MeasurableEquiv.finTwoArrow.symm = g := by
    ext ⟨u, w⟩
    have hIoi0 : (Finset.Ioi (0 : Fin 2)) = {1} := by decide
    have hIoi1 : (Finset.Ioi (1 : Fin 2)) = ∅ := by decide
    simp [g, Fin.prod_univ_two, hIoi0, hIoi1]
  have hg_int : Integrable g (volume.prod volume) := by
    rw [← hg_eq]
    exact ((volume_preserving_finTwoArrow ℝ).symm.integrable_comp_emb
      MeasurableEquiv.finTwoArrow.symm.measurableEmbedding).mpr hint
  have hg_meas : Measurable g :=
    ((Real.measurable_exp.comp ((measurable_fst.pow_const 2).div_const 2).neg).mul
      (Real.measurable_exp.comp ((measurable_snd.pow_const 2).div_const 2).neg)).mul
      ((continuous_abs.measurable.comp (measurable_snd.sub measurable_fst)).pow_const _)
  have hg_nn : ∀ p : ℝ × ℝ, 0 ≤ g p := fun p ↦
    mul_nonneg (mul_nonneg (exp_pos _).le (exp_pos _).le) (rpow_nonneg (abs_nonneg _) _)
  have hfin : ∫⁻ p : ℝ × ℝ, ENNReal.ofReal (g p) < ⊤ :=
    (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall hg_nn)).mp hg_int.2
  rw [MeasureTheory.Measure.volume_eq_prod,
    lintegral_prod _ hg_meas.ennreal_ofReal.aemeasurable] at hfin
  have hinner_top : ∀ u ∈ Ioo (0 : ℝ) 1,
      ∫⁻ w : ℝ, ENNReal.ofReal (g (u, w)) = ⊤ := fun u hu ↦ by
    have h1d_not : ¬ IntegrableOn (fun t : ℝ ↦ t ^ (-1 : ℝ)) (Ioo (0 : ℝ) (1 / 4)) := by
      intro h
      linarith [(intervalIntegral.integrableOn_Ioo_rpow_iff (by norm_num : (0 : ℝ) < 1 / 4)).mp h]
    have h1d_top : ∫⁻ t in Ioo (0 : ℝ) (1 / 4), ENNReal.ofReal (t ^ (-1 : ℝ)) = ⊤ := by
      by_contra hlt
      have hfin1d : ∫⁻ t in Ioo (0 : ℝ) (1 / 4), ENNReal.ofReal (t ^ (-1 : ℝ)) < ⊤ :=
        lt_top_iff_ne_top.mpr hlt
      have hnn1d : 0 ≤ᵐ[volume.restrict (Ioo (0 : ℝ) (1 / 4))] fun t : ℝ ↦ t ^ (-1 : ℝ) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        exact rpow_nonneg ht.1.le _
      exact h1d_not ⟨(measurable_id.pow_const (-1 : ℝ)).aestronglyMeasurable,
        (hasFiniteIntegral_iff_ofReal hnn1d).mpr hfin1d⟩
    have hshift : ∫⁻ w in Ioo u (u + 1 / 4), ENNReal.ofReal ((w - u) ^ (-1 : ℝ)) = ⊤ := by
      have hind : (fun t : ℝ ↦ (Ioo u (u + 1 / 4)).indicator
          (fun w : ℝ ↦ ENNReal.ofReal ((w - u) ^ (-1 : ℝ))) (u + t)) =
          (Ioo (0 : ℝ) (1 / 4)).indicator (fun t : ℝ ↦ ENNReal.ofReal (t ^ (-1 : ℝ))) := by
        ext t
        by_cases ht : t ∈ Ioo (0 : ℝ) (1 / 4)
        · have hmem : u + t ∈ Ioo u (u + 1 / 4) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
          rw [indicator_of_mem hmem, indicator_of_mem ht, add_sub_cancel_left]
        · have hnot : u + t ∉ Ioo u (u + 1 / 4) := fun h ↦ ht ⟨by linarith [h.1], by linarith [h.2]⟩
          rw [indicator_of_notMem hnot, indicator_of_notMem ht]
      calc
        ∫⁻ w in Ioo u (u + 1 / 4), ENNReal.ofReal ((w - u) ^ (-1 : ℝ))
          = ∫⁻ w : ℝ, (Ioo u (u + 1 / 4)).indicator
              (fun w : ℝ ↦ ENNReal.ofReal ((w - u) ^ (-1 : ℝ))) w :=
            (lintegral_indicator measurableSet_Ioo _).symm
        _ = ∫⁻ t : ℝ, (Ioo u (u + 1 / 4)).indicator
              (fun w : ℝ ↦ ENNReal.ofReal ((w - u) ^ (-1 : ℝ))) (u + t) :=
            (lintegral_add_left_eq_self _ u).symm
        _ = ∫⁻ t : ℝ, (Ioo (0 : ℝ) (1 / 4)).indicator
              (fun t : ℝ ↦ ENNReal.ofReal (t ^ (-1 : ℝ))) t := by rw [hind]
        _ = ∫⁻ t in Ioo (0 : ℝ) (1 / 4), ENNReal.ofReal (t ^ (-1 : ℝ)) :=
            lintegral_indicator measurableSet_Ioo _
        _ = ⊤ := h1d_top
    have hlow : ENNReal.ofReal (exp (-2)) *
        ∫⁻ w in Ioo u (u + 1 / 4), ENNReal.ofReal ((w - u) ^ (-1 : ℝ)) ≤
        ∫⁻ w in Ioo u (u + 1 / 4), ENNReal.ofReal (g (u, w)) := by
      have hconst : ENNReal.ofReal (exp (-2)) *
          ∫⁻ w in Ioo u (u + 1 / 4), ENNReal.ofReal ((w - u) ^ (-1 : ℝ)) =
          ∫⁻ w in Ioo u (u + 1 / 4),
            ENNReal.ofReal (exp (-2)) * ENNReal.ofReal ((w - u) ^ (-1 : ℝ)) :=
        (lintegral_const_mul _
          (((measurable_sub_const u).pow_const (-1 : ℝ)).ennreal_ofReal)).symm
      rw [hconst]
      refine setLIntegral_mono' measurableSet_Ioo fun w hw ↦ ?_
      rw [← ENNReal.ofReal_mul (exp_pos _).le]
      refine ENNReal.ofReal_le_ofReal ?_
      have hwu_pos : 0 < w - u := sub_pos.mpr hw.1
      have hwu_lt : w - u < 1 := by linarith [hw.2]
      have hexp_le : exp (-2) ≤ exp (-(u ^ 2 / 2)) * exp (-(w ^ 2 / 2)) := by
        rw [← exp_add]
        exact exp_le_exp.mpr (by nlinarith [hu.1, hu.2, hw.1, hw.2])
      have hrpow_le : (w - u) ^ (-1 : ℝ) ≤ |w - u| ^ (2 * c) := by
        rw [abs_of_pos hwu_pos]
        exact rpow_le_rpow_of_exponent_ge hwu_pos hwu_lt.le (by linarith)
      exact mul_le_mul hexp_le hrpow_le (rpow_nonneg hwu_pos.le _) (by positivity)
    rw [hshift, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (exp_pos _)).ne'] at hlow
    exact top_unique (hlow.trans (setLIntegral_le_lintegral _ _))
  have houter_top : ∫⁻ u : ℝ, ∫⁻ w : ℝ, ENNReal.ofReal (g (u, w)) = ⊤ := by
    have hle : ∫⁻ u in Ioo (0 : ℝ) 1, (⊤ : ℝ≥0∞) ≤
        ∫⁻ u : ℝ, ∫⁻ w : ℝ, ENNReal.ofReal (g (u, w)) :=
      (setLIntegral_congr_fun measurableSet_Ioo fun u hu ↦ (hinner_top u hu).symm).trans_le
        (setLIntegral_le_lintegral _ _)
    rw [setLIntegral_const, Real.volume_Ioo, sub_zero, ENNReal.ofReal_one,
      ENNReal.top_mul one_ne_zero] at hle
    exact top_unique hle
  rw [houter_top] at hfin
  exact lt_irrefl ⊤ hfin

end Real

