/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Iterated Antiderivatives of Vanishing-Moment Functions and Parity Law

Theory of iterated improper antiderivatives on $(-\infty, x]$ for continuous functions on
$\mathbb{R}$ with exponential decay and vanishing polynomial moments, together with the parity
obstruction law governing iterated derivatives of odd order. All results are proved under
standard Lean axioms.

## Main definitions

* `MeasureTheory.antiderivIter`: iterated improper antiderivative operator
  $I^m \Phi(x) = \int_{-\infty}^x I^{m-1} \Phi(t)\,dt$.

## Main results

* `MeasureTheory.iteratedDeriv_neg_eq_of_parity`: parity transformation of iterated derivatives.
* `MeasureTheory.eq_zero_of_iteratedDeriv_eq_of_odd_order_parity`: parity obstruction forcing any
  odd-order iterated derivative between functions of the same odd parity to vanish identically.
* `MeasureTheory.antiderivIter_zero`, `MeasureTheory.antiderivIter_succ`: defining recursion
  equations for `MeasureTheory.antiderivIter`.
* `MeasureTheory.antiderivIter_properties`: continuity, exponential decay, $C^m$ regularity, and
  iterated derivative recovery for $I^m \Phi$ when moments of order $< k$ vanish.
* `MeasureTheory.exists_even_iteratedDeriv_eq_of_vanishing_moments`: existence of an even
  exponentially decaying $C^{2n+2+\sigma}$ antiderivative of order $2n + 2 + \sigma$ for
  $\sigma \in \{0, 1\}$ when moments of order $2\rho + \sigma$ ($\rho \le n$) vanish.
* `MeasureTheory.exists_even_antideriv_odd_hermite_witness`,
  `MeasureTheory.not_exists_odd_antideriv_odd_hermite_witness`: concrete Gaussian–Hermite witness
  and parity obstruction counterexample at order $3$ ($n = 0, \sigma = 1$).

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, Springer, 2003,
  doi:10.1007/978-3-642-61497-2, ISBN 978-3-642-61497-2.
* E. M. Stein and G. Weiss, *Introduction to Fourier Analysis on Euclidean Spaces*, Princeton
  University Press, 1972, doi:10.1515/9781400883899.
* H. Whitney, "Analytic extensions of differentiable functions defined in closed sets",
  *Trans. Amer. Math. Soc.* **36** (1934), 63–89, doi:10.1090/s0002-9947-1934-1501735-3.
* Carlos R. Handy, Daniel Vrinceanu, Rahul Gupta, *A Moments' Analysis of Quasi-Exactly Solvable
  Systems: A New Perspective on the Sextic Anharmonic and Bender-Dunne Potentials*,
  arXiv:1402.5868 (2014) (source licensed under CC BY 3.0).

## Tags

iterated antiderivative, vanishing moments, exponential decay, iterated derivative, parity
-/

public section

open Filter MeasureTheory Real Set
open scoped Topology ContDiff

namespace MeasureTheory

private lemma pow_mul_exp_neg_le (q : ℕ) {b : ℝ} (hb : 0 < b) {t : ℝ} (ht : 0 ≤ t) :
    t ^ q * Real.exp (-b * t) ≤ (q / b : ℝ) ^ q := by
  cases q with
  | zero =>
    simp only [pow_zero, one_mul, CharP.cast_eq_zero, zero_div]
    exact Real.exp_le_one_iff.mpr (by nlinarith)
  | succ m =>
    have hm_pos : (0 : ℝ) < (m + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos m)
    have hu_nonneg : 0 ≤ b * t / (m + 1 : ℕ) := by positivity
    have hu_exp : b * t / (m + 1 : ℕ) ≤ Real.exp (b * t / (m + 1 : ℕ)) :=
      le_trans (le_add_of_nonneg_right zero_le_one) (Real.add_one_le_exp _)
    have hpow : (b * t / (m + 1 : ℕ)) ^ (m + 1) ≤ Real.exp (b * t) := by
      calc
        (b * t / (m + 1 : ℕ)) ^ (m + 1)
            ≤ (Real.exp (b * t / (m + 1 : ℕ))) ^ (m + 1) :=
                pow_le_pow_left₀ hu_nonneg hu_exp (m + 1)
        _ = Real.exp ((m + 1 : ℕ) * (b * t / (m + 1 : ℕ))) :=
            (exp_natCast_mul (m + 1) _).symm
        _ = Real.exp (b * t) := by
            rw [mul_div_cancel₀ _ hm_pos.ne']
    calc
      t ^ (m + 1) * Real.exp (-b * t)
          = ((m + 1 : ℕ) / b : ℝ) ^ (m + 1) *
              ((b * t / (m + 1 : ℕ)) ^ (m + 1) * Real.exp (-b * t)) := by
              rw [div_pow, div_pow, mul_pow]
              field_simp [hb.ne', hm_pos.ne']
      _ ≤ ((m + 1 : ℕ) / b : ℝ) ^ (m + 1) * (Real.exp (b * t) * Real.exp (-b * t)) := by
            gcongr
      _ = ((m + 1 : ℕ) / b : ℝ) ^ (m + 1) := by
            rw [← Real.exp_add, show b * t + -b * t = 0 by ring, Real.exp_zero, mul_one]

private lemma integrable_exp_neg_mul_abs {c : ℝ} (hc : 0 < c) :
    Integrable (fun x : ℝ ↦ Real.exp (-c * |x|)) := by
  have hIic : IntegrableOn (fun x : ℝ ↦ Real.exp (-c * |x|)) (Set.Iic 0) :=
    (integrableOn_exp_mul_Iic hc 0).congr_fun
      (fun x hx ↦ by rw [abs_of_nonpos hx]; ring_nf) measurableSet_Iic
  have hIoi : IntegrableOn (fun x : ℝ ↦ Real.exp (-c * |x|)) (Set.Ioi 0) :=
    (integrableOn_exp_mul_Ioi (a := -c) (by linarith) 0).congr_fun
      (fun x hx ↦ by rw [abs_of_pos hx]) measurableSet_Ioi
  rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ))]
  exact hIic.union hIoi

private lemma integrable_pow_mul_of_exp_decay {f : ℝ → ℝ} {C a : ℝ}
    (hf : Continuous f) (ha : 0 < a)
    (hdecay : ∀ x : ℝ, |f x| ≤ C * Real.exp (-a * |x|)) (q : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ q * f x) := by
  have hb : 0 < a / 2 := by linarith
  let M : ℝ := max C 0 * (q / (a / 2) : ℝ) ^ q
  refine (integrable_exp_neg_mul_abs hb).const_mul M |>.mono'
    ((continuous_pow q).mul hf).aestronglyMeasurable (Filter.Eventually.of_forall fun x ↦ ?_)
  have hC : C ≤ max C 0 := le_max_left C 0
  have h1 : |f x| ≤ max C 0 * Real.exp (-a * |x|) :=
    (hdecay x).trans (mul_le_mul_of_nonneg_right hC (Real.exp_pos _).le)
  have h2 : |x| ^ q * Real.exp (-(a / 2) * |x|) ≤ (q / (a / 2) : ℝ) ^ q :=
    pow_mul_exp_neg_le q hb (abs_nonneg x)
  rw [Real.norm_eq_abs, abs_mul, abs_pow]
  calc
    |x| ^ q * |f x|
        ≤ |x| ^ q * (max C 0 * Real.exp (-a * |x|)) :=
            mul_le_mul_of_nonneg_left h1 (pow_nonneg (abs_nonneg x) q)
    _ = max C 0 * (|x| ^ q * Real.exp (-(a / 2) * |x|)) * Real.exp (-(a / 2) * |x|) := by
          have hexp : Real.exp (-a * |x|) =
              Real.exp (-(a / 2) * |x|) * Real.exp (-(a / 2) * |x|) := by
            rw [← Real.exp_add]
            ring_nf
          rw [hexp]
          ring
    _ ≤ M * Real.exp (-(a / 2) * |x|) := by
          dsimp [M]
          gcongr

private lemma tendsto_range_sum {α : Type*} {l : Filter α} {f : ℕ → α → ℝ} {a : ℕ → ℝ} :
    ∀ m : ℕ, (∀ j < m, Tendsto (f j) l (𝓝 (a j))) →
      Tendsto (fun x ↦ ∑ j ∈ Finset.range m, f j x) l (𝓝 (∑ j ∈ Finset.range m, a j))
  | 0, _ => by simp [tendsto_const_nhds]
  | m + 1, h => by
    simp_rw [Finset.sum_range_succ]
    exact (tendsto_range_sum m fun j hj ↦ h j (Nat.lt_succ_of_lt hj)).add
      (h m (Nat.lt_succ_self m))

private lemma polynomial_eq_zero_of_tendsto_zero :
    ∀ (k : ℕ) (c : ℕ → ℝ),
      Tendsto (fun x : ℝ ↦ ∑ i ∈ Finset.range k, c i * x ^ i) atTop (𝓝 0) →
      ∀ i < k, c i = 0
  | 0, _, _, i, hi => absurd hi (Nat.not_lt_zero i)
  | m + 1, c, htend, i, hi => by
    have hdiv_tend : Tendsto
        (fun x : ℝ ↦ (∑ j ∈ Finset.range (m + 1), c j * x ^ j) / x ^ m) atTop (𝓝 0) := by
      by_cases hm : m = 0
      · subst hm
        simpa using htend
      · have hinv : Tendsto (fun x : ℝ ↦ (x ^ m)⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp (tendsto_pow_atTop hm)
        simpa [div_eq_mul_inv] using htend.mul hinv
    have hsum_tend : Tendsto
        (fun x : ℝ ↦ (∑ j ∈ Finset.range m, c j * (x ^ (m - j))⁻¹) + c m)
        atTop (𝓝 (c m)) := by
      have hterm : ∀ j < m, Tendsto (fun x : ℝ ↦ c j * (x ^ (m - j))⁻¹) atTop (𝓝 0) := by
        intro j hj
        have hmj : m - j ≠ 0 := Nat.sub_ne_zero_of_lt hj
        simpa using (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop hmj)).const_mul (c j)
      simpa using (tendsto_range_sum m hterm).add_const (c m)
    have heq : (fun x : ℝ ↦ (∑ j ∈ Finset.range (m + 1), c j * x ^ j) / x ^ m) =ᶠ[atTop]
        (fun x : ℝ ↦ (∑ j ∈ Finset.range m, c j * (x ^ (m - j))⁻¹) + c m) := by
      filter_upwards [Ioi_mem_atTop (0 : ℝ)] with x hx
      have hx_ne : x ≠ 0 := hx.ne'
      rw [Finset.sum_range_succ, add_div, mul_div_cancel_right₀ _ (pow_ne_zero m hx_ne),
        Finset.sum_div]
      congr 1
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjm : j ≤ m := (Finset.mem_range.mp hj).le
      have hpow : x ^ m = x ^ j * x ^ (m - j) := by
        rw [← pow_add, Nat.add_sub_cancel' hjm]
      rw [hpow]
      field_simp [hx_ne]
    have hcm : c m = 0 := tendsto_nhds_unique hsum_tend (hdiv_tend.congr' heq)
    have htend' : Tendsto (fun x : ℝ ↦ ∑ j ∈ Finset.range m, c j * x ^ j) atTop (𝓝 0) := by
      refine htend.congr fun x ↦ ?_
      rw [Finset.sum_range_succ, hcm, zero_mul, add_zero]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with him | rfl
    · exact polynomial_eq_zero_of_tendsto_zero m c htend' i him
    · exact hcm

private lemma eq_taylor_sum_of_iteratedDeriv_eq_zero :
    ∀ (k : ℕ) {g : ℝ → ℝ}, ContDiff ℝ k g → (∀ x : ℝ, iteratedDeriv k g x = 0) →
      ∀ x : ℝ, g x = ∑ i ∈ Finset.range k, (iteratedDeriv i g 0 / (i.factorial : ℝ)) * x ^ i
  | 0, g, _, hzero, x => by
    simp only [Finset.range_zero, Finset.sum_empty]
    simpa using hzero x
  | m + 1, g, hg, hzero, x => by
    have hg_succ : ContDiff ℝ ((m : ℕ∞ω) + 1) g := by simpa [Nat.cast_add] using hg
    obtain ⟨hg_diff, _, hg'_cd⟩ := contDiff_succ_iff_deriv.mp hg_succ
    have hg'_zero : ∀ y : ℝ, iteratedDeriv m (deriv g) y = 0 := by
      intro y
      rw [← iteratedDeriv_succ']
      exact hzero y
    have hderiv_g : ∀ y : ℝ, deriv g y =
        ∑ j ∈ Finset.range m, (iteratedDeriv j (deriv g) 0 / (j.factorial : ℝ)) * y ^ j :=
      eq_taylor_sum_of_iteratedDeriv_eq_zero m hg'_cd hg'_zero
    let P : ℝ → ℝ := fun y ↦
      ∑ i ∈ Finset.range (m + 1), (iteratedDeriv i g 0 / (i.factorial : ℝ)) * y ^ i
    have hP_deriv : ∀ y : ℝ, HasDerivAt P (deriv g y) y := by
      intro y
      have hsum : HasDerivAt P
          (∑ i ∈ Finset.range (m + 1),
            (iteratedDeriv i g 0 / (i.factorial : ℝ)) * ((i : ℝ) * y ^ (i - 1))) y := by
        simpa [P] using HasDerivAt.fun_sum fun i _ ↦
          ((hasDerivAt_pow i y).const_mul (iteratedDeriv i g 0 / (i.factorial : ℝ)))
      convert hsum using 1
      rw [Finset.sum_range_succ']
      simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero]
      rw [hderiv_g y]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hj_fact : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
      have hj1 : ((j + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j)
      rw [iteratedDeriv_succ', Nat.factorial_succ, Nat.cast_mul, Nat.add_sub_cancel]
      field_simp [hj_fact, hj1]
    have hP_diff : Differentiable ℝ P := fun y ↦ (hP_deriv y).differentiableAt
    have hd_diff : Differentiable ℝ (fun y ↦ g y - P y) := hg_diff.sub hP_diff
    have hd_deriv : ∀ y : ℝ, deriv (fun z ↦ g z - P z) y = 0 := by
      intro y
      rw [deriv_fun_sub (hg_diff y) (hP_diff y), (hP_deriv y).deriv, sub_self]
    have hconst := is_const_of_deriv_eq_zero hd_diff hd_deriv x 0
    have hP0 : P 0 = g 0 := by
      simp [P, Finset.sum_range_succ']
    linarith

private lemma eq_zero_of_iteratedDeriv_eq_zero_of_tendsto_zero {k : ℕ} {g : ℝ → ℝ}
    (hg : ContDiff ℝ k g) (hzero : ∀ x : ℝ, iteratedDeriv k g x = 0)
    (htend : Tendsto g atTop (𝓝 0)) : ∀ x : ℝ, g x = 0 := by
  have htaylor := eq_taylor_sum_of_iteratedDeriv_eq_zero k hg hzero
  have htend_poly : Tendsto
      (fun x : ℝ ↦ ∑ i ∈ Finset.range k, (iteratedDeriv i g 0 / (i.factorial : ℝ)) * x ^ i)
      atTop (𝓝 0) :=
    htend.congr htaylor
  have hcoeff := polynomial_eq_zero_of_tendsto_zero k
    (fun i ↦ iteratedDeriv i g 0 / (i.factorial : ℝ)) htend_poly
  intro x
  rw [htaylor x]
  exact Finset.sum_eq_zero fun i hi ↦ by
    rw [hcoeff i (Finset.mem_range.mp hi), zero_mul]

/-- Parity transformation law for iterated derivatives: if `Υ` is `C^k` and satisfies
`Υ (-x) = (-1)^p * Υ x`, then its `k`-th derivative satisfies
`iteratedDeriv k Υ (-x) = (-1)^(k + p) * iteratedDeriv k Υ x`. -/
theorem iteratedDeriv_neg_eq_of_parity {k p : ℕ} {Υ : ℝ → ℝ}
    (hΥ : ContDiff ℝ k Υ) (hpar : ∀ x : ℝ, Υ (-x) = (-1 : ℝ) ^ p * Υ x) :
    ∀ x : ℝ, iteratedDeriv k Υ (-x) = (-1 : ℝ) ^ (k + p) * iteratedDeriv k Υ x := by
  intro x
  have hcomp : iteratedDeriv k (fun y ↦ Υ (-y)) x = (-1 : ℝ) ^ p * iteratedDeriv k Υ x := by
    rw [show (fun y ↦ Υ (-y)) = (fun y ↦ (-1 : ℝ) ^ p * Υ y) from funext hpar]
    exact iteratedDeriv_const_mul ((-1 : ℝ) ^ p) hΥ.contDiffAt
  rw [iteratedDeriv_comp_neg, smul_eq_mul] at hcomp
  calc
    iteratedDeriv k Υ (-x)
        = (-1 : ℝ) ^ k * ((-1 : ℝ) ^ k * iteratedDeriv k Υ (-x)) := by
            rw [← mul_assoc, ← pow_add, ← two_mul, (even_two_mul k).neg_one_pow, one_mul]
    _ = (-1 : ℝ) ^ k * ((-1 : ℝ) ^ p * iteratedDeriv k Υ x) := by rw [hcomp]
    _ = (-1 : ℝ) ^ (k + p) * iteratedDeriv k Υ x := by rw [← mul_assoc, ← pow_add]

/-- Parity obstruction: if `Φ` and `Υ` have the same parity `σ = 1` (both odd), `Υ` is
`C^{2n + 2 + σ}`, and `iteratedDeriv (2n + 2 + σ) Υ = Φ`, then `Φ` vanishes identically. -/
theorem eq_zero_of_iteratedDeriv_eq_of_odd_order_parity {n σ : ℕ} {Φ Υ : ℝ → ℝ}
    (hparΦ : ∀ x : ℝ, Φ (-x) = (-1 : ℝ) ^ σ * Φ x)
    (hparΥ : ∀ x : ℝ, Υ (-x) = (-1 : ℝ) ^ σ * Υ x)
    (hΥ : ContDiff ℝ (2 * n + 2 + σ) Υ)
    (hderiv : ∀ x : ℝ, iteratedDeriv (2 * n + 2 + σ) Υ x = Φ x)
    (hσ : σ = 1) :
    ∀ x : ℝ, Φ x = 0 := by
  subst hσ
  intro x
  have h1 : iteratedDeriv (2 * n + 2 + 1) Υ (-(-x)) =
      (-1 : ℝ) ^ ((2 * n + 2 + 1) + 1) * iteratedDeriv (2 * n + 2 + 1) Υ (-x) :=
    iteratedDeriv_neg_eq_of_parity hΥ hparΥ (-x)
  rw [neg_neg, hderiv x, hderiv (-x), hparΦ x] at h1
  have hexp : (-1 : ℝ) ^ ((2 * n + 2 + 1) + 1) = 1 := by
    rw [show (2 * n + 2 + 1) + 1 = 2 * (n + 2) by ring]
    exact (even_two_mul (n + 2)).neg_one_pow
  rw [hexp, one_mul] at h1
  simp only [pow_one, neg_mul, one_mul] at h1
  linarith

/-- Iterated improper antiderivative operator on `(-∞, x]`:
`antiderivIter Φ 0 x = Φ x` and `antiderivIter Φ (m + 1) x = ∫ t in Set.Iic x, antiderivIter Φ m t`.
-/
@[expose] noncomputable def antiderivIter (Φ : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0, x => Φ x
  | m + 1, x => ∫ t in Set.Iic x, antiderivIter Φ m t

/-- Base case (`m = 0`) of `antiderivIter`. -/
@[simp, grind =]
theorem antiderivIter_zero (Φ : ℝ → ℝ) (x : ℝ) : antiderivIter Φ 0 x = Φ x := rfl

/-- Inductive step (`m + 1`) of `antiderivIter`. -/
@[simp, grind =]
theorem antiderivIter_succ (Φ : ℝ → ℝ) (m : ℕ) (x : ℝ) :
    antiderivIter Φ (m + 1) x = ∫ t in Set.Iic x, antiderivIter Φ m t := rfl

private lemma antiderivIter_aux {k : ℕ} {Φ : ℝ → ℝ} {C a : ℝ}
    (hΦ : Continuous Φ) (hC : 0 < C) (ha : 0 < a)
    (hdecay : ∀ x : ℝ, |Φ x| ≤ C * Real.exp (-a * |x|))
    (hmom : ∀ p < k, ∫ x : ℝ, x ^ p * Φ x = 0) :
    ∀ m ≤ k, Continuous (antiderivIter Φ m) ∧
      (∃ C_m > 0, ∀ x : ℝ, |antiderivIter Φ m x| ≤ C_m * Real.exp (-a * |x|)) ∧
      ContDiff ℝ m (antiderivIter Φ m) ∧
      (∀ x : ℝ, iteratedDeriv m (antiderivIter Φ m) x = Φ x) ∧
      (∀ p : ℕ, m + p < k → ∫ x : ℝ, x ^ p * antiderivIter Φ m x = 0) := by
  intro m
  induction m with
  | zero =>
    intro _
    refine ⟨hΦ, ⟨C, hC, hdecay⟩, contDiff_zero.mpr hΦ, fun _ ↦ rfl, fun p hp ↦ ?_⟩
    simpa using hmom p (by simpa using hp)
  | succ m ih =>
    intro hm
    obtain ⟨hf_cont, ⟨C_m, hC_m, hf_decay⟩, hf_smooth, hf_deriv, hf_mom⟩ := ih (by omega)
    let f : ℝ → ℝ := antiderivIter Φ m
    let F : ℝ → ℝ := antiderivIter Φ (m + 1)
    have hf_int : Integrable f := by
      simpa using integrable_pow_mul_of_exp_decay hf_cont ha hf_decay 0
    -- Step 1: Differentiability, `C^{m+1}` regularity, and iterated derivative recovery.
    have hF_deriv : ∀ x : ℝ, HasDerivAt F (f x) x := by
      intro x
      have hsub : F = fun y : ℝ ↦ F 0 + ∫ t in (0 : ℝ)..y, f t := by
        ext y
        have hiic := intervalIntegral.integral_Iic_sub_Iic (f := f)
          hf_int.integrableOn hf_int.integrableOn (a := 0) (b := y)
        dsimp [F, f] at hiic ⊢
        linarith
      rw [hsub]
      exact (intervalIntegral.integral_hasDerivAt_right (hf_cont.intervalIntegrable 0 x)
        (hf_cont.stronglyMeasurableAtFilter volume (𝓝 x))
        (hf_cont.continuousAt (x := x))).const_add (F 0)
    have hF_cont : Continuous F :=
      continuous_iff_continuousAt.mpr fun x ↦ (hF_deriv x).continuousAt
    have hF_deriv_eq : deriv F = f := funext fun x ↦ (hF_deriv x).deriv
    have hF_smooth : ContDiff ℝ (m + 1) F := by
      refine contDiff_succ_iff_deriv.mpr ⟨fun x ↦ (hF_deriv x).differentiableAt, ?_, ?_⟩
      · simp
      · rw [hF_deriv_eq]
        exact hf_smooth
    have hF_iter : ∀ x : ℝ, iteratedDeriv (m + 1) F x = Φ x := by
      intro x
      rw [iteratedDeriv_succ', hF_deriv_eq]
      exact hf_deriv x
    -- Step 2: Exponential decay bound via left (`x ≤ 0`) and vanishing-mean right (`x > 0`) tails.
    have hf_zero : ∫ x : ℝ, f x = 0 := by
      simpa using hf_mom 0 (by omega)
    have hF_decay : ∃ C' > 0, ∀ x : ℝ, |F x| ≤ C' * Real.exp (-a * |x|) := by
      refine ⟨C_m / a, div_pos hC_m ha, fun x ↦ ?_⟩
      rcases le_or_gt x 0 with hx | hx
      · have hmono : ∫ t in Set.Iic x, |f t| ≤ ∫ t in Set.Iic x, C_m * Real.exp (a * t) := by
          refine setIntegral_mono_on hf_int.integrableOn.norm
            ((integrableOn_exp_mul_Iic ha x).const_mul C_m) measurableSet_Iic fun t ht ↦ ?_
          calc
            |f t| ≤ C_m * Real.exp (-a * |t|) := hf_decay t
            _ = C_m * Real.exp (a * t) := by
                rw [abs_of_nonpos (ht.trans hx)]
                ring_nf
        have hFx : F x = ∫ t in Set.Iic x, f t := antiderivIter_succ Φ m x
        calc
          |F x| = ‖∫ t in Set.Iic x, f t‖ := by rw [hFx, ← Real.norm_eq_abs]
          _ ≤ ∫ t in Set.Iic x, ‖f t‖ := norm_integral_le_integral_norm _
          _ = ∫ t in Set.Iic x, |f t| := by simp_rw [Real.norm_eq_abs]
          _ ≤ ∫ t in Set.Iic x, C_m * Real.exp (a * t) := hmono
          _ = C_m * (Real.exp (a * x) / a) := by
              rw [integral_const_mul, integral_exp_mul_Iic ha x]
          _ = (C_m / a) * Real.exp (-a * |x|) := by
              rw [abs_of_nonpos hx]
              ring_nf
      · have hsplit : F x = - ∫ t in Set.Ioi x, f t := by
          have hadd := intervalIntegral.integral_Iic_add_Ioi (f := f)
            hf_int.integrableOn hf_int.integrableOn (b := x)
          have hFx : F x = ∫ t in Set.Iic x, f t := antiderivIter_succ Φ m x
          linarith
        have hmono : ∫ t in Set.Ioi x, |f t| ≤ ∫ t in Set.Ioi x, C_m * Real.exp (-a * t) := by
          refine setIntegral_mono_on hf_int.integrableOn.norm
            ((integrableOn_exp_mul_Ioi (a := -a) (by linarith) x).const_mul C_m)
            measurableSet_Ioi fun t ht ↦ ?_
          calc
            |f t| ≤ C_m * Real.exp (-a * |t|) := hf_decay t
            _ = C_m * Real.exp (-a * t) := by rw [abs_of_pos (hx.trans ht)]
        calc
          |F x| = ‖- ∫ t in Set.Ioi x, f t‖ := by rw [hsplit, ← Real.norm_eq_abs]
          _ = ‖∫ t in Set.Ioi x, f t‖ := norm_neg _
          _ ≤ ∫ t in Set.Ioi x, ‖f t‖ := norm_integral_le_integral_norm _
          _ = ∫ t in Set.Ioi x, |f t| := by simp_rw [Real.norm_eq_abs]
          _ ≤ ∫ t in Set.Ioi x, C_m * Real.exp (-a * t) := hmono
          _ = C_m * (- Real.exp (-a * x) / (-a)) := by
              rw [integral_const_mul, integral_exp_mul_Ioi (a := -a) (by linarith) x]
          _ = (C_m / a) * Real.exp (-a * |x|) := by
              rw [abs_of_pos hx]
              ring
    obtain ⟨C', hC', hF_dec⟩ := hF_decay
    -- Step 3: Vanishing moments of order `p` with `(m + 1) + p < k` via integration by parts.
    have hF_mom : ∀ p : ℕ, (m + 1) + p < k → ∫ x : ℝ, x ^ p * F x = 0 := by
      intro p hp
      have hg_deriv : ∀ x : ℝ,
          HasDerivAt (fun y : ℝ ↦ y ^ (p + 1) * F y)
            (((p + 1 : ℕ) : ℝ) * x ^ p * F x + x ^ (p + 1) * f x) x := by
        intro x
        simpa [Nat.add_sub_cancel] using (hasDerivAt_pow (p + 1) x).fun_mul (hF_deriv x)
      have hint_g : Integrable (fun x : ℝ ↦ x ^ (p + 1) * F x) :=
        integrable_pow_mul_of_exp_decay hF_cont ha hF_dec (p + 1)
      have hint_1 : Integrable (fun x : ℝ ↦ ((p + 1 : ℕ) : ℝ) * x ^ p * F x) := by
        simpa [mul_assoc] using
          (integrable_pow_mul_of_exp_decay hF_cont ha hF_dec p).const_mul ((p + 1 : ℕ) : ℝ)
      have hint_2 : Integrable (fun x : ℝ ↦ x ^ (p + 1) * f x) :=
        integrable_pow_mul_of_exp_decay hf_cont ha hf_decay (p + 1)
      have htot : ∫ x : ℝ, (((p + 1 : ℕ) : ℝ) * x ^ p * F x + x ^ (p + 1) * f x) = 0 :=
        integral_eq_zero_of_hasDerivAt_of_integrable hg_deriv (hint_1.add hint_2) hint_g
      rw [integral_add hint_1 hint_2] at htot
      have h1_eq : ∫ x : ℝ, ((p + 1 : ℕ) : ℝ) * x ^ p * F x =
          ((p + 1 : ℕ) : ℝ) * ∫ x : ℝ, x ^ p * F x := by
        simpa [mul_assoc] using
          (integral_const_mul ((p + 1 : ℕ) : ℝ) (fun x : ℝ ↦ x ^ p * F x))
      have h2_zero : ∫ x : ℝ, x ^ (p + 1) * f x = 0 := hf_mom (p + 1) (by omega)
      rw [h1_eq, h2_zero, add_zero] at htot
      have hp1_ne : ((p + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero p)
      exact (mul_eq_zero.mp htot).resolve_left hp1_ne
    exact ⟨hF_cont, ⟨C', hC', hF_dec⟩, hF_smooth, hF_iter, hF_mom⟩

private lemma integral_pow_mul_eq_zero_of_odd_parity {p σ : ℕ} {Φ : ℝ → ℝ}
    (hpar : ∀ x : ℝ, Φ (-x) = (-1 : ℝ) ^ σ * Φ x) (hodd : Odd (p + σ)) :
    ∫ x : ℝ, x ^ p * Φ x = 0 := by
  have hneg : ∀ x : ℝ, (-x) ^ p * Φ (-x) = -(x ^ p * Φ x) := fun x ↦ by
    rw [neg_pow, hpar x]
    calc
      (-1 : ℝ) ^ p * x ^ p * ((-1 : ℝ) ^ σ * Φ x)
          = (-1 : ℝ) ^ (p + σ) * (x ^ p * Φ x) := by rw [pow_add]; ring
      _ = -(x ^ p * Φ x) := by rw [hodd.neg_one_pow, neg_one_mul]
  have hint_neg : ∫ x : ℝ, (-x) ^ p * Φ (-x) = ∫ x : ℝ, x ^ p * Φ x :=
    integral_neg_eq_self (fun x ↦ x ^ p * Φ x) volume
  simp_rw [hneg, integral_neg] at hint_neg
  linarith

/-- Properties of iterated antiderivatives `antiderivIter Φ m` for `m ≤ k`:
if `Φ` is continuous, decays exponentially, and has vanishing polynomial moments of order `< k`,
then for every `m ≤ k`, `antiderivIter Φ m` is continuous, decays exponentially, is `C^m`, and
satisfies `iteratedDeriv m (antiderivIter Φ m) = Φ`. -/
theorem antiderivIter_properties {k : ℕ} {Φ : ℝ → ℝ}
    (hΦ : Continuous Φ)
    (hdecay : ∃ C > 0, ∃ a > 0, ∀ x : ℝ, |Φ x| ≤ C * Real.exp (-a * |x|))
    (hmom : ∀ p < k, ∫ x : ℝ, x ^ p * Φ x = 0) :
    ∀ m ≤ k, Continuous (antiderivIter Φ m) ∧
      (∃ C' > 0, ∃ a' > 0, ∀ x : ℝ, |antiderivIter Φ m x| ≤ C' * Real.exp (-a' * |x|)) ∧
      ContDiff ℝ m (antiderivIter Φ m) ∧
      ∀ x : ℝ, iteratedDeriv m (antiderivIter Φ m) x = Φ x := by
  obtain ⟨C, hC, a, ha, hdec⟩ := hdecay
  have haux := antiderivIter_aux hΦ hC ha hdec hmom
  intro m hm
  obtain ⟨hcont, ⟨C', hC', hdec'⟩, hsmooth, hderiv, _⟩ := haux m hm
  exact ⟨hcont, ⟨C', hC', a, ha, hdec'⟩, hsmooth, hderiv⟩

/-- Existence of an even, exponentially decaying `C^{2n + 2 + σ}` iterated antiderivative of order
`2n + 2 + σ` for a continuous, exponentially decaying function `Φ` of parity `σ ∈ {0, 1}` whose
moments of order `2ρ + σ` vanish for all `ρ ≤ n`. -/
theorem exists_even_iteratedDeriv_eq_of_vanishing_moments {n σ : ℕ} {Φ : ℝ → ℝ}
    (hΦ : Continuous Φ)
    (hdecay : ∃ C > 0, ∃ a > 0, ∀ x : ℝ, |Φ x| ≤ C * Real.exp (-a * |x|))
    (hσ : σ = 0 ∨ σ = 1)
    (hpar : ∀ x : ℝ, Φ (-x) = (-1 : ℝ) ^ σ * Φ x)
    (hmom : ∀ ρ ≤ n, ∫ x : ℝ, x ^ (2 * ρ + σ) * Φ x = 0) :
    ∃ Υ : ℝ → ℝ, (∀ x : ℝ, Υ (-x) = Υ x) ∧ ContDiff ℝ (2 * n + 2 + σ) Υ ∧
      (∃ C' > 0, ∃ a' > 0, ∀ x : ℝ, |Υ x| ≤ C' * Real.exp (-a' * |x|)) ∧
      ∀ x : ℝ, iteratedDeriv (2 * n + 2 + σ) Υ x = Φ x := by
  let k : ℕ := 2 * n + 2 + σ
  -- Step 1: Extend vanishing moments to all `p < k` using odd-parity cancellation.
  have hmom_all : ∀ p < k, ∫ x : ℝ, x ^ p * Φ x = 0 := by
    intro p hp
    rcases Nat.even_or_odd p with ⟨ρ, hρ⟩ | ⟨ρ, hρ⟩
    · have hp_eq : p = 2 * ρ := by omega
      rcases hσ with rfl | rfl
      · simpa [hp_eq] using hmom ρ (by omega)
      · exact integral_pow_mul_eq_zero_of_odd_parity hpar ⟨ρ, by omega⟩
    · have hp_eq : p = 2 * ρ + 1 := hρ
      rcases hσ with rfl | rfl
      · exact integral_pow_mul_eq_zero_of_odd_parity hpar ⟨ρ, by omega⟩
      · simpa [hp_eq] using hmom ρ (by omega)
  -- Step 2: Construct `Υ = I^k Φ` and compare with its reflection `Ψ x = Υ (-x)`.
  let Υ : ℝ → ℝ := antiderivIter Φ k
  obtain ⟨_, ⟨C', hC', a', ha', hΥ_dec⟩, hΥ_smooth, hΥ_deriv⟩ :=
    antiderivIter_properties hΦ hdecay hmom_all k le_rfl
  let Ψ : ℝ → ℝ := fun x ↦ Υ (-x)
  have hΨ_smooth : ContDiff ℝ k Ψ := hΥ_smooth.comp contDiff_neg
  have hΨ_deriv : ∀ x : ℝ, iteratedDeriv k Ψ x = Φ x := by
    intro x
    rw [iteratedDeriv_comp_neg, smul_eq_mul, hΥ_deriv (-x), hpar x, ← mul_assoc, ← pow_add]
    have hks : k + σ = 2 * (n + 1 + σ) := by
      dsimp [k]
      ring
    rw [hks, (even_two_mul (n + 1 + σ)).neg_one_pow, one_mul]
  -- Step 3: Show `g = Υ - Ψ` vanishes identically via `g^{(k)} = 0` and decay at `+∞`.
  let g : ℝ → ℝ := fun x ↦ Υ x - Ψ x
  have hg_smooth : ContDiff ℝ k g := hΥ_smooth.sub hΨ_smooth
  have hg_zero : ∀ x : ℝ, iteratedDeriv k g x = 0 := by
    intro x
    rw [iteratedDeriv_fun_sub hΥ_smooth.contDiffAt hΨ_smooth.contDiffAt,
      hΥ_deriv x, hΨ_deriv x, sub_self]
  have hg_tend : Tendsto g atTop (𝓝 0) := by
    have hbound : ∀ x : ℝ, ‖g x‖ ≤ (2 * C') * Real.exp (-a' * x) := by
      intro x
      have h1 : |Υ x| ≤ C' * Real.exp (-a' * |x|) := hΥ_dec x
      have h2 : |Υ (-x)| ≤ C' * Real.exp (-a' * |x|) := by simpa [abs_neg] using hΥ_dec (-x)
      have hexp : Real.exp (-a' * |x|) ≤ Real.exp (-a' * x) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (le_abs_self x) (by linarith))
      rw [Real.norm_eq_abs]
      calc
        |Υ x - Υ (-x)| ≤ |Υ x| + |Υ (-x)| := abs_sub _ _
        _ ≤ C' * Real.exp (-a' * |x|) + C' * Real.exp (-a' * |x|) := add_le_add h1 h2
        _ = (2 * C') * Real.exp (-a' * |x|) := by ring
        _ ≤ (2 * C') * Real.exp (-a' * x) := mul_le_mul_of_nonneg_left hexp (by linarith)
    have hexp_tend : Tendsto (fun x : ℝ ↦ (2 * C') * Real.exp (-a' * x)) atTop (𝓝 0) := by
      have hlin : Tendsto (fun x : ℝ ↦ -a' * x) atTop atBot :=
        tendsto_const_nhds.neg_mul_atTop (neg_lt_zero.mpr ha') tendsto_id
      simpa using (tendsto_exp_atBot.comp hlin).const_mul (2 * C')
    exact squeeze_zero_norm hbound hexp_tend
  have hg_eq : ∀ x : ℝ, g x = 0 :=
    eq_zero_of_iteratedDeriv_eq_zero_of_tendsto_zero hg_smooth hg_zero hg_tend
  have hΥ_even : ∀ x : ℝ, Υ (-x) = Υ x := by
    intro x
    have hgx := hg_eq x
    dsimp [g, Ψ] at hgx
    linarith
  exact ⟨Υ, hΥ_even, hΥ_smooth, ⟨C', hC', a', ha', hΥ_dec⟩, hΥ_deriv⟩

/-- Concrete non-vacuity witness (`n = 0, σ = 1`): for the odd Gaussian–Hermite function
`Φ x = (-8 * x ^ 3 + 12 * x) * Real.exp (-x ^ 2)`, the even Gaussian `Υ x = Real.exp (-x ^ 2)` is
`C^3` and satisfies `iteratedDeriv 3 Υ = Φ`. -/
theorem exists_even_antideriv_odd_hermite_witness :
    let Φ : ℝ → ℝ := fun x ↦ (-8 * x ^ 3 + 12 * x) * Real.exp (-x ^ 2)
    ∃ Υ : ℝ → ℝ, (∀ x : ℝ, Υ (-x) = Υ x) ∧ ContDiff ℝ 3 Υ ∧
      ∀ x : ℝ, iteratedDeriv 3 Υ x = Φ x := by
  intro Φ
  let Υ : ℝ → ℝ := fun x ↦ Real.exp (-x ^ 2)
  refine ⟨Υ, fun x ↦ by simp [Υ], by fun_prop, fun x ↦ ?_⟩
  have hexp : ∀ y : ℝ,
      HasDerivAt (fun z : ℝ ↦ Real.exp (-z ^ 2)) ((-2 * y) * Real.exp (-y ^ 2)) y := by
    intro y
    have hsq : HasDerivAt (fun z : ℝ ↦ -z ^ 2) (-2 * y) y := by
      convert ((hasDerivAt_id' y).pow 2).neg using 1
      ring
    convert hsq.exp using 1
    ring
  have h1 : deriv Υ = fun y : ℝ ↦ (-2 * y) * Real.exp (-y ^ 2) :=
    funext fun y ↦ (hexp y).deriv
  have h2 : deriv (fun y : ℝ ↦ (-2 * y) * Real.exp (-y ^ 2)) =
      fun y : ℝ ↦ (4 * y ^ 2 - 2) * Real.exp (-y ^ 2) := by
    ext y
    have hd : HasDerivAt (fun z : ℝ ↦ (-2 * z) * Real.exp (-z ^ 2))
        ((4 * y ^ 2 - 2) * Real.exp (-y ^ 2)) y := by
      convert ((hasDerivAt_id' y).const_mul (-2)).mul (hexp y) using 1
      ring
    exact hd.deriv
  have h3 : deriv (fun y : ℝ ↦ (4 * y ^ 2 - 2) * Real.exp (-y ^ 2)) = Φ := by
    ext y
    have hd : HasDerivAt (fun z : ℝ ↦ (4 * z ^ 2 - 2) * Real.exp (-z ^ 2)) (Φ y) y := by
      convert ((((hasDerivAt_id' y).pow 2).const_mul 4).sub_const 2).mul (hexp y) using 1
      dsimp [Φ]
      ring
    exact hd.deriv
  simp only [iteratedDeriv_succ, iteratedDeriv_zero]
  rw [h1, h2, h3]

/-- Concrete parity obstruction witness (`n = 0, σ = 1`): for the odd Gaussian–Hermite function
`Φ x = (-8 * x ^ 3 + 12 * x) * Real.exp (-x ^ 2)`, there is no odd `C^3` function `Υ` satisfying
`iteratedDeriv 3 Υ = Φ`, since `Φ 1 = 4 * Real.exp (-1) ≠ 0`. -/
theorem not_exists_odd_antideriv_odd_hermite_witness :
    let Φ : ℝ → ℝ := fun x ↦ (-8 * x ^ 3 + 12 * x) * Real.exp (-x ^ 2)
    ¬ ∃ Υ : ℝ → ℝ, (∀ x : ℝ, Υ (-x) = -Υ x) ∧ ContDiff ℝ 3 Υ ∧
      ∀ x : ℝ, iteratedDeriv 3 Υ x = Φ x := by
  intro Φ ⟨Υ, hodd, hcd, hderiv⟩
  have hparΦ : ∀ x : ℝ, Φ (-x) = (-1 : ℝ) ^ 1 * Φ x := by
    intro x
    dsimp [Φ]
    ring_nf
  have hparΥ : ∀ x : ℝ, Υ (-x) = (-1 : ℝ) ^ 1 * Υ x := by
    intro x
    rw [hodd x]
    ring
  have hzero := eq_zero_of_iteratedDeriv_eq_of_odd_order_parity (n := 0) (σ := 1)
    hparΦ hparΥ hcd hderiv rfl 1
  have hval : Φ 1 = 4 * Real.exp (-1) := by
    dsimp [Φ]
    ring_nf
  have hpos : 0 < 4 * Real.exp (-1) := by positivity
  linarith

end MeasureTheory
