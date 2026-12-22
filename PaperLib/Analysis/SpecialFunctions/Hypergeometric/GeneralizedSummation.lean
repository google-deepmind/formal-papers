module

public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Balanced
public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.FrobeniusSolution

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.ComplexSummation
import Mathlib.Analysis.Complex.AbelLimit
import Mathlib.Analysis.PSeries
import Mathlib.NumberTheory.ZetaValues
import TauCeti.Analysis.Analytic.OfScalars
import TauCeti.RingTheory.Polynomial.Pochhammer

/-!
# Iterated Derivatives of `ₚF_q` and Unit-Circle Convergence of `_{q+1}F_q`

This module develops the analytic higher-derivative calculus of generalized hypergeometric
functions `ₚF_q(a; b; z)` (`p ≤ q + 1`) on the open unit disk `‖z‖ < 1`, together with the
coefficient asymptotic, unit-circle absolute convergence, and radial Abel limit of `_{q+1}F_q`:

1. **Power-series, smoothness, and iterated derivatives on `‖z‖ < 1`**:
   - unit-ball scalar power-series expansion `Hypergeometric.hasFPowerSeriesOnBall_generalized`;
   - `ContDiffOn` regularity `Hypergeometric.contDiffOn_generalized_ball_of_le` on
     `Metric.ball 0 1`;
   - `k`-th derivative formula `Hypergeometric.iteratedDeriv_generalized_of_norm_lt_one` via
     `HasFPowerSeriesOnBall.iteratedDeriv_eq_tsum_descFactorial_mul_pow`, first-derivative
     specializations (`Hypergeometric.hasDerivAt_generalized_of_norm_lt_one`,
     `Hypergeometric.deriv_generalized_of_norm_lt_one`), and scaled composition
     `Hypergeometric.iteratedDeriv_generalized_comp_const_mul`.
2. **Unit-circle convergence of `_{q+1}F_q` at `z = 1`**:
   - Euler–Gamma coefficient asymptotic `Hypergeometric.isEquivalent_generalizedCoeff_one` with
     decay exponent `-balanceExcess a b - 1`;
   - absolute summability and `HasSum` at `z = 1` under `0 < (balanceExcess a b).re`
     (`Hypergeometric.summable_norm_generalizedCoeff_one_of_re_pos`,
     `Hypergeometric.summable_generalizedCoeff_one`, `Hypergeometric.hasSum_generalized_one`);
   - radial limit `Hypergeometric.tendsto_generalized_one_left` along `𝓝[<] 1` via Abel's limit
     theorem.
3. **Concrete `₃F₂` witnesses and boundary sharpness**:
   - exact Basel evaluation `₃F₂(1, 1, 1; 2, 2; 1) = π² / 6`
     (`Hypergeometric.hasSum_three_two_one_witness`), terminating value
     `Hypergeometric.generalized_three_two_one_witness`, second-derivative witness
     `Hypergeometric.iteratedDeriv_three_two_witness`, and divergence on the boundary
     `balanceExcess = 0` (`Hypergeometric.not_summable_generalizedCoeff_one_sharp`).

## Main declarations

* `Hypergeometric.hasFPowerSeriesOnBall_generalized`,
  `Hypergeometric.contDiffOn_generalized_ball_of_le`,
  `Hypergeometric.iteratedDeriv_generalized_of_norm_lt_one`,
  `Hypergeometric.hasDerivAt_generalized_of_norm_lt_one`,
  `Hypergeometric.deriv_generalized_of_norm_lt_one`,
  `Hypergeometric.iteratedDeriv_generalized_comp_const_mul`.
* `Hypergeometric.isEquivalent_generalizedCoeff_one`,
  `Hypergeometric.summable_norm_generalizedCoeff_one_of_re_pos`,
  `Hypergeometric.summable_generalizedCoeff_one`,
  `Hypergeometric.hasSum_generalized_one`,
  `Hypergeometric.tendsto_generalized_one_left`.
* `Hypergeometric.hasSum_three_two_one_witness`,
  `Hypergeometric.generalized_three_two_one_witness`,
  `Hypergeometric.iteratedDeriv_three_two_witness`,
  `Hypergeometric.not_summable_generalizedCoeff_one_sharp`.

## References

* Luis Verde-Star, *Discrete orthogonality of hypergeometric polynomial sequences on linear and
  quadratic lattices*, arXiv:2202.06456 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

namespace Hypergeometric

open Filter Finset Polynomial
open scoped Asymptotics ENNReal Nat Topology

/-! ### 1. Power-Series Expansion, Smoothness, and Iterated Derivatives on `‖z‖ < 1` -/

section IteratedDerivatives

/-- Under `p ≤ q + 1` and `NonResonantLower b`, `Hypergeometric.generalized a b` admits the
scalar formal power series `ofScalars ℂ (generalizedCoeff a b 1)` on the open unit ball around
`0`. -/
theorem hasFPowerSeriesOnBall_generalized {p q : ℕ} (hpq : p ≤ q + 1) (a : Fin p → ℂ)
    {b : Fin q → ℂ} (hb : NonResonantLower b) :
    HasFPowerSeriesOnBall (generalized a b)
      (FormalMultilinearSeries.ofScalars ℂ (generalizedCoeff a b 1)) 0 1 := by
  have hrad : (1 : ℝ≥0∞) ≤
      (FormalMultilinearSeries.ofScalars ℂ (generalizedCoeff a b 1)).radius := by
    refine ENNReal.le_of_forall_nnreal_lt fun r hr ↦ ?_
    have hr' : (r : ℝ) < 1 := ENNReal.coe_lt_one_iff.mp hr
    have hr1 : ‖((r : ℝ) : ℂ)‖ < 1 := by
      simpa [Real.norm_of_nonneg r.val_nonneg] using hr'
    have hs := (summable_generalizedCoeff_of_norm_lt_one hpq a hb hr1).tendsto_atTop_zero.norm
    refine (FormalMultilinearSeries.ofScalars ℂ (generalizedCoeff a b 1)).le_radius_of_tendsto
      (l := 0) ?_
    rw [norm_zero] at hs
    refine hs.congr fun n ↦ ?_
    rw [FormalMultilinearSeries.ofScalars_norm, generalizedCoeff_eq_mul_pow a b ((r : ℝ) : ℂ) n,
      norm_mul, norm_pow]
    simp
  refine ⟨hrad, zero_lt_one, fun {y} hy ↦ ?_⟩
  have hy1 : ‖y‖ < 1 := by
    rwa [Metric.mem_eball, edist_zero_right, ← ofReal_norm, ENNReal.ofReal_lt_one] at hy
  rw [zero_add]
  refine (hasSum_generalized_of_norm_lt_one hpq a hb hy1).congr_fun fun n ↦ ?_
  rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]

/-- Under `p ≤ q + 1` and `NonResonantLower b`, `Hypergeometric.generalized a b` is `C^n` on
`Metric.ball 0 1` for every regularity order `n : WithTop ℕ∞`. -/
theorem contDiffOn_generalized_ball_of_le {p q : ℕ} (hpq : p ≤ q + 1) (a : Fin p → ℂ)
    {b : Fin q → ℂ} (hb : NonResonantLower b) {n : WithTop ℕ∞} :
    ContDiffOn ℂ n (generalized a b) (Metric.ball 0 1) :=
  (analyticOnNhd_generalized_ball_of_le hpq a hb).contDiffOn_of_completeSpace

private lemma nonResonantLower_add_natCast {q : ℕ} {b : Fin q → ℂ} (hb : NonResonantLower b)
    (k : ℕ) : NonResonantLower (fun j : Fin q ↦ b j + (k : ℂ)) := by
  rw [nonResonantLower_iff] at hb ⊢
  intro j m h0
  apply hb j (k + m)
  push_cast
  linear_combination h0

private lemma ascPochhammer_eval_ne_zero_of_nonResonantLower {q : ℕ} {b : Fin q → ℂ}
    (hb : NonResonantLower b) (k : ℕ) (j : Fin q) : (ascPochhammer ℂ k).eval (b j) ≠ 0 := by
  rw [Ne, ascPochhammer_eval_eq_zero_iff]
  rintro ⟨m, _, hm⟩
  exact hb j m (by linear_combination hm)

/-- **Iterated derivative of `ₚF_q` on the open unit disk**: for `p ≤ q + 1`,
`NonResonantLower b`, `k : ℕ`, and `‖z‖ < 1`,
`iteratedDeriv k (generalized a b) z =`
`((∏ i, (a i)_k) / ∏ j, (b j)_k) * generalized (a + k) (b + k) z`. -/
theorem iteratedDeriv_generalized_of_norm_lt_one {p q : ℕ} (hpq : p ≤ q + 1) (a : Fin p → ℂ)
    {b : Fin q → ℂ} (hb : NonResonantLower b) (k : ℕ) {z : ℂ} (hz : ‖z‖ < 1) :
    iteratedDeriv k (generalized a b) z =
      ((∏ i : Fin p, (ascPochhammer ℂ k).eval (a i)) /
        ∏ j : Fin q, (ascPochhammer ℂ k).eval (b j)) *
        generalized (fun i ↦ a i + (k : ℂ)) (fun j ↦ b j + (k : ℂ)) z := by
  have hz_e : ‖z‖ₑ < 1 := by
    rw [← ofReal_norm]
    exact ENNReal.ofReal_lt_one.mpr hz
  have hpow :=
    (hasFPowerSeriesOnBall_generalized hpq a hb).iteratedDeriv_eq_tsum_descFactorial_mul_pow
      hz_e k
  have hb_shift : NonResonantLower (fun j : Fin q ↦ b j + (k : ℂ)) :=
    nonResonantLower_add_natCast hb k
  have hpoch_b : (∏ j : Fin q, (ascPochhammer ℂ k).eval (b j)) ≠ 0 :=
    prod_ne_zero_iff.mpr fun j _ ↦ ascPochhammer_eval_ne_zero_of_nonResonantLower hb k j
  let C : ℂ := (∏ i : Fin p, (ascPochhammer ℂ k).eval (a i)) /
    ∏ j : Fin q, (ascPochhammer ℂ k).eval (b j)
  have hsum_shift : HasSum (fun r : ℕ ↦ C * (generalizedCoeff (fun i ↦ a i + (k : ℂ))
      (fun j ↦ b j + (k : ℂ)) 1 r * z ^ r))
      (C * generalized (fun i ↦ a i + (k : ℂ)) (fun j ↦ b j + (k : ℂ)) z) :=
    (hasSum_generalized_of_norm_lt_one hpq (fun i ↦ a i + (k : ℂ)) hb_shift hz).mul_left C
  have hsum_full : HasSum
      (fun m : ℕ ↦ (m.descFactorial k : ℂ) * generalizedCoeff a b 1 m * z ^ (m - k))
      (C * generalized (fun i ↦ a i + (k : ℂ)) (fun j ↦ b j + (k : ℂ)) z) := by
    refine ((add_left_injective k).hasSum_iff fun m hm ↦ ?_).mp (hsum_shift.congr_fun fun r ↦ ?_)
    · have hlt : m < k := Nat.lt_of_not_ge fun hle ↦ hm ⟨m - k, Nat.sub_add_cancel hle⟩
      simp [Nat.descFactorial_eq_zero_iff_lt.mpr hlt]
    · have hdesc : ((r + k).descFactorial k : ℂ) * (r ! : ℂ) = ((r + k)! : ℂ) := by
        have hnat : (r + k).descFactorial k * r ! = (r + k)! := by
          rw [Nat.descFactorial_eq_factorial_mul_choose, mul_comm (k !)]
          simpa [Nat.add_sub_cancel] using
            Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left k r)
        exact_mod_cast hnat
      have hpoch_a : ∏ i : Fin p, (ascPochhammer ℂ (r + k)).eval (a i) =
          (∏ i : Fin p, (ascPochhammer ℂ k).eval (a i)) *
            ∏ i : Fin p, (ascPochhammer ℂ r).eval (a i + (k : ℂ)) := by
        rw [← prod_mul_distrib]
        refine prod_congr rfl fun i _ ↦ ?_
        rw [add_comm r k, TauCeti.ascPochhammer_add_eval]
      have hpoch_b_split : ∏ j : Fin q, (ascPochhammer ℂ (r + k)).eval (b j) =
          (∏ j : Fin q, (ascPochhammer ℂ k).eval (b j)) *
            ∏ j : Fin q, (ascPochhammer ℂ r).eval (b j + (k : ℂ)) := by
        rw [← prod_mul_distrib]
        refine prod_congr rfl fun j _ ↦ ?_
        rw [add_comm r k, TauCeti.ascPochhammer_add_eval]
      have hpoch_br : (∏ j : Fin q, (ascPochhammer ℂ r).eval (b j + (k : ℂ))) ≠ 0 :=
        prod_ne_zero_iff.mpr fun j _ ↦
          ascPochhammer_eval_ne_zero_of_nonResonantLower hb_shift r j
      have hrf : (r ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr r.factorial_ne_zero
      have hrkf : ((r + k)! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (r + k).factorial_ne_zero
      dsimp only [Function.comp_apply, C]
      rw [Nat.add_sub_cancel, generalizedCoeff_def, generalizedCoeff_def, one_pow, one_pow,
        mul_one, mul_one, hpoch_a, hpoch_b_split, ← hdesc]
      field_simp [hpoch_b, hpoch_br, hrf, hrkf]
  rw [hpow, hsum_full.tsum_eq]

/-- **Differentiability and first-derivative `HasDerivAt` for `ₚF_q`** on `‖z‖ < 1` under
`p ≤ q + 1` and `NonResonantLower b`. -/
theorem hasDerivAt_generalized_of_norm_lt_one {p q : ℕ} (hpq : p ≤ q + 1) (a : Fin p → ℂ)
    {b : Fin q → ℂ} (hb : NonResonantLower b) {z : ℂ} (hz : ‖z‖ < 1) :
    HasDerivAt (generalized a b)
      (((∏ i : Fin p, a i) / ∏ j : Fin q, b j) *
        generalized (fun i ↦ a i + 1) (fun j ↦ b j + 1) z) z := by
  have hz_ball : z ∈ Metric.ball (0 : ℂ) 1 := by
    simpa [Metric.mem_ball, dist_zero_right] using hz
  have hdiff : DifferentiableAt ℂ (generalized a b) z :=
    (analyticOnNhd_generalized_ball_of_le hpq a hb z hz_ball).differentiableAt
  have h1 := iteratedDeriv_generalized_of_norm_lt_one hpq a hb 1 hz
  rw [iteratedDeriv_one] at h1
  simp only [ascPochhammer_one, eval_X, Nat.cast_one] at h1
  rw [← h1]
  exact hdiff.hasDerivAt

/-- **First derivative formula for `ₚF_q`** on `‖z‖ < 1` under `p ≤ q + 1` and
`NonResonantLower b`. -/
theorem deriv_generalized_of_norm_lt_one {p q : ℕ} (hpq : p ≤ q + 1) (a : Fin p → ℂ)
    {b : Fin q → ℂ} (hb : NonResonantLower b) {z : ℂ} (hz : ‖z‖ < 1) :
    deriv (generalized a b) z =
      ((∏ i : Fin p, a i) / ∏ j : Fin q, b j) *
        generalized (fun i ↦ a i + 1) (fun j ↦ b j + 1) z :=
  (hasDerivAt_generalized_of_norm_lt_one hpq a hb hz).deriv

private lemma iteratedDeriv_comp_const_mul_of_analyticOnNhd {f : ℂ → ℂ} {U : Set ℂ}
    (hU : IsOpen U) (hf : AnalyticOnNhd ℂ f U) (k : ℕ) (c : ℂ) :
    ∀ z : ℂ, c * z ∈ U →
      iteratedDeriv k (fun w : ℂ ↦ f (c * w)) z = c ^ k * iteratedDeriv k f (c * z) := by
  induction k with
  | zero => intro z _; simp
  | succ k ih =>
    intro z hz
    have hV : IsOpen {w : ℂ | c * w ∈ U} := hU.preimage (continuous_const.mul continuous_id)
    have heq : iteratedDeriv k (fun w : ℂ ↦ f (c * w)) =ᶠ[𝓝 z]
        fun w : ℂ ↦ c ^ k * iteratedDeriv k f (c * w) := by
      filter_upwards [hV.mem_nhds hz] with w hw
      exact ih w hw
    have hdiff_k : DifferentiableAt ℂ (iteratedDeriv k f) (c * z) := by
      rw [iteratedDeriv_eq_iterate (n := k) (f := f)]
      exact ((hf (c * z) hz).iterated_deriv k).differentiableAt
    have hmul : HasDerivAt (fun w : ℂ ↦ c * w) c z := by
      simpa using (hasDerivAt_id z).const_mul c
    have hcomp : HasDerivAt (fun w : ℂ ↦ iteratedDeriv k f (c * w))
        (deriv (iteratedDeriv k f) (c * z) * c) z := by
      convert hdiff_k.hasDerivAt.comp z hmul
      rfl
    rw [iteratedDeriv_succ, heq.deriv_eq, deriv_const_mul_field, hcomp.deriv,
      ← iteratedDeriv_succ, pow_succ]
    ring

/-- **Iterated derivative of the scaled hypergeometric function `w ↦ generalized a b (c * w)`**
at any point `z` with `‖c * z‖ < 1`. -/
theorem iteratedDeriv_generalized_comp_const_mul {p q : ℕ} (hpq : p ≤ q + 1)
    (a : Fin p → ℂ) {b : Fin q → ℂ} (hb : NonResonantLower b) (k : ℕ) (c : ℂ) {z : ℂ}
    (hz : ‖c * z‖ < 1) :
    iteratedDeriv k (fun w : ℂ ↦ generalized a b (c * w)) z =
      c ^ k * ((∏ i : Fin p, (ascPochhammer ℂ k).eval (a i)) /
          ∏ j : Fin q, (ascPochhammer ℂ k).eval (b j)) *
        generalized (fun i ↦ a i + (k : ℂ)) (fun j ↦ b j + (k : ℂ)) (c * z) := by
  have hz_ball : c * z ∈ Metric.ball (0 : ℂ) 1 := by
    simpa [Metric.mem_ball, dist_zero_right] using hz
  rw [iteratedDeriv_comp_const_mul_of_analyticOnNhd Metric.isOpen_ball
      (analyticOnNhd_generalized_ball_of_le hpq a hb) k c z hz_ball,
    iteratedDeriv_generalized_of_norm_lt_one hpq a hb k hz, mul_assoc]

end IteratedDerivatives

/-! ### 2. Coefficient Asymptotics and Unit-Circle Convergence of `_{q+1}F_q` -/

section UnitCircleConvergence

private lemma cpow_sum_univ {ι : Type*} [Fintype ι] {x : ℂ} (hx : x ≠ 0) (f : ι → ℂ) :
    ∏ i : ι, x ^ f i = x ^ (∑ i : ι, f i) := by
  classical
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, Complex.cpow_add _ _ hx]

/-- **Coefficient asymptotic for `_{q+1}F_q(a; b; 1)`**: when no upper parameter `a i` or lower
parameter `b j` is a nonpositive integer, `generalizedCoeff a b 1 n` is asymptotically
equivalent to `((∏ j, Γ(b j)) / ∏ i, Γ(a i)) * n ^ (-balanceExcess a b - 1)`. -/
theorem isEquivalent_generalizedCoeff_one {q : ℕ} (a : Fin (q + 1) → ℂ) {b : Fin q → ℂ}
    (ha : ∀ (i : Fin (q + 1)) (m : ℕ), a i ≠ -(m : ℂ)) (hb : NonResonantLower b) :
    (fun n : ℕ ↦ generalizedCoeff a b 1 n) ~[atTop]
      fun n : ℕ ↦ ((∏ j : Fin q, Complex.Gamma (b j)) /
        ∏ i : Fin (q + 1), Complex.Gamma (a i)) * (n : ℂ) ^ (-balanceExcess a b - 1) := by
  have hb' : ∀ (j : Fin q) (m : ℕ), b j ≠ -(m : ℂ) := fun j m hm ↦ hb j m (by rw [hm]; simp)
  have hGa : (∏ i : Fin (q + 1), Complex.Gamma (a i)) ≠ 0 :=
    prod_ne_zero_iff.mpr fun i _ ↦ Complex.Gamma_ne_zero (ha i)
  have hGb : (∏ j : Fin q, Complex.Gamma (b j)) ≠ 0 :=
    prod_ne_zero_iff.mpr fun j _ ↦ Complex.Gamma_ne_zero (hb' j)
  have hnum : (fun n : ℕ ↦ ∏ i : Fin (q + 1), Complex.Gamma ((n : ℂ) + 1 + (a i - 1))) ~[atTop]
      fun n : ℕ ↦ ∏ i : Fin (q + 1), (n : ℂ) ^ (a i - 1) * (n ! : ℂ) :=
    Asymptotics.IsEquivalent.finsetProd fun i _ ↦
      Complex.isEquivalent_Gamma_natCast_add_one_add (a i - 1)
  have hden : (fun n : ℕ ↦
      Complex.Gamma ((n : ℂ) + 1 + 0) *
        ∏ j : Fin q, Complex.Gamma ((n : ℂ) + 1 + (b j - 1))) ~[atTop]
      fun n : ℕ ↦ ((n : ℂ) ^ (0 : ℂ) * (n ! : ℂ)) *
        ∏ j : Fin q, (n : ℂ) ^ (b j - 1) * (n ! : ℂ) :=
    (Complex.isEquivalent_Gamma_natCast_add_one_add 0).mul
      (Asymptotics.IsEquivalent.finsetProd fun j _ ↦
        Complex.isEquivalent_Gamma_natCast_add_one_add (b j - 1))
  have hquot := (Asymptotics.IsEquivalent.refl (u := fun _ : ℕ ↦
      (∏ j : Fin q, Complex.Gamma (b j)) / ∏ i : Fin (q + 1), Complex.Gamma (a i))).mul
    (hnum.div hden)
  refine (hquot.congr_left ?_).congr_right ?_
  · refine Eventually.of_forall fun n ↦ ?_
    have hn_fac : (n ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
    have hGbn : (∏ j : Fin q, Complex.Gamma (b j + (n : ℂ))) ≠ 0 := by
      refine prod_ne_zero_iff.mpr fun j _ ↦ Complex.Gamma_ne_zero fun m hm ↦ ?_
      exact hb j (n + m) (by push_cast; linear_combination hm)
    have ha_poch : ∏ i : Fin (q + 1), (ascPochhammer ℂ n).eval (a i) =
        (∏ i : Fin (q + 1), Complex.Gamma (a i + (n : ℂ))) /
          ∏ i : Fin (q + 1), Complex.Gamma (a i) := by
      rw [← prod_div_distrib]
      exact prod_congr rfl fun i _ ↦ (Complex.Gamma_add_nat_div_Gamma_eq (a i) (ha i)).symm
    have hb_poch : ∏ j : Fin q, (ascPochhammer ℂ n).eval (b j) =
        (∏ j : Fin q, Complex.Gamma (b j + (n : ℂ))) /
          ∏ j : Fin q, Complex.Gamma (b j) := by
      rw [← prod_div_distrib]
      exact prod_congr rfl fun j _ ↦ (Complex.Gamma_add_nat_div_Gamma_eq (b j) (hb' j)).symm
    have hfac : Complex.Gamma ((n : ℂ) + 1 + 0) = (n ! : ℂ) := by
      rw [add_zero, Complex.Gamma_nat_eq_factorial]
    have ha_arg : ∀ i : Fin (q + 1), (n : ℂ) + 1 + (a i - 1) = a i + (n : ℂ) := fun _ ↦ by ring
    have hb_arg : ∀ j : Fin q, (n : ℂ) + 1 + (b j - 1) = b j + (n : ℂ) := fun _ ↦ by ring
    simp only [Pi.mul_apply, Pi.div_apply, ha_arg, hb_arg, hfac]
    rw [generalizedCoeff_def, one_pow, mul_one, ha_poch, hb_poch]
    field_simp [hGa, hGb, hn_fac, hGbn]
  · filter_upwards [eventually_ne_atTop 0] with n hn
    have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    have hn_fac : (n ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
    have hq_pow : (n ! : ℂ) ^ q ≠ 0 := pow_ne_zero q hn_fac
    have ha_prod : ∏ i : Fin (q + 1), (n : ℂ) ^ (a i - 1) * (n ! : ℂ) =
        (n : ℂ) ^ (∑ i : Fin (q + 1), (a i - 1)) * (n ! : ℂ) ^ (q + 1) := by
      rw [prod_mul_distrib, cpow_sum_univ hn_ne, prod_const, card_fin]
    have hb_prod : ∏ j : Fin q, (n : ℂ) ^ (b j - 1) * (n ! : ℂ) =
        (n : ℂ) ^ (∑ j : Fin q, (b j - 1)) * (n ! : ℂ) ^ q := by
      rw [prod_mul_distrib, cpow_sum_univ hn_ne, prod_const, card_fin]
    have hexp : (∑ i : Fin (q + 1), (a i - 1)) - ∑ j : Fin q, (b j - 1) =
        -balanceExcess a b - 1 := by
      rw [balanceExcess_def, sum_sub_distrib, sum_sub_distrib, sum_const, sum_const, card_fin,
        card_fin]
      ring
    simp only [Pi.mul_apply, Pi.div_apply, Complex.cpow_zero, one_mul, ha_prod, hb_prod]
    congr 1
    calc ((n : ℂ) ^ (∑ i : Fin (q + 1), (a i - 1)) * (n ! : ℂ) ^ (q + 1)) /
          ((n ! : ℂ) * ((n : ℂ) ^ (∑ j : Fin q, (b j - 1)) * (n ! : ℂ) ^ q))
        = (n : ℂ) ^ (∑ i : Fin (q + 1), (a i - 1)) / (n : ℂ) ^ (∑ j : Fin q, (b j - 1)) := by
          rw [pow_succ']
          field_simp [hn_fac, hq_pow]
      _ = (n : ℂ) ^ (-balanceExcess a b - 1) := by
          rw [← Complex.cpow_sub _ _ hn_ne, hexp]

/-- **Absolute summability of `_{q+1}F_q(a; b; 1)`**: under `NonResonantLower b` and
`0 < (balanceExcess a b).re`, the series `∑' n, ‖generalizedCoeff a b 1 n‖` converges. -/
theorem summable_norm_generalizedCoeff_one_of_re_pos {q : ℕ} (a : Fin (q + 1) → ℂ)
    {b : Fin q → ℂ} (hb : NonResonantLower b) (hex : 0 < (balanceExcess a b).re) :
    Summable (fun n : ℕ ↦ ‖generalizedCoeff a b 1 n‖) := by
  by_cases ha : ∀ (i : Fin (q + 1)) (m : ℕ), a i ≠ -(m : ℂ)
  · have hexp : (-balanceExcess a b - 1).re < -1 := by
      simp only [Complex.sub_re, Complex.neg_re, Complex.one_re] at hex ⊢
      linarith
    have hsum := (Real.summable_nat_rpow.mpr hexp).mul_left
      ‖(∏ j : Fin q, Complex.Gamma (b j)) / ∏ i : Fin (q + 1), Complex.Gamma (a i)‖
    refine summable_of_isBigO_nat hsum
      ((isEquivalent_generalizedCoeff_one a ha hb).isBigO.norm_left.trans ?_)
    refine Asymptotics.IsBigO.of_bound 1 ?_
    filter_upwards [eventually_ne_atTop 0] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    rw [one_mul, norm_mul, ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos,
      Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg hn_pos.le _))]
  · push Not at ha
    obtain ⟨i₀, m, hm⟩ := ha
    refine summable_of_ne_finset_zero (s := range (m + 1)) fun n hn ↦ ?_
    have hlt : m < n := by rw [mem_range, not_lt] at hn; omega
    rw [generalizedCoeff_neg_natCast_eq_zero_of_lt b (1 : ℂ) hm hlt, norm_zero]

/-- **Unconditional summability of `_{q+1}F_q(a; b; 1)`** under `NonResonantLower b` and
`0 < (balanceExcess a b).re`. -/
theorem summable_generalizedCoeff_one {q : ℕ} (a : Fin (q + 1) → ℂ) {b : Fin q → ℂ}
    (hb : NonResonantLower b) (hex : 0 < (balanceExcess a b).re) :
    Summable (generalizedCoeff a b 1) :=
  (summable_norm_generalizedCoeff_one_of_re_pos a hb hex).of_norm

/-- **`HasSum` at `z = 1` for `_{q+1}F_q(a; b; 1)`** under `NonResonantLower b` and
`0 < (balanceExcess a b).re`. -/
theorem hasSum_generalized_one {q : ℕ} (a : Fin (q + 1) → ℂ) {b : Fin q → ℂ}
    (hb : NonResonantLower b) (hex : 0 < (balanceExcess a b).re) :
    HasSum (generalizedCoeff a b 1) (generalized a b 1) := by
  rw [generalized_def]
  exact (summable_generalizedCoeff_one a hb hex).hasSum

/-- **Radial Abel limit at `z = 1` for `_{q+1}F_q`**: under `NonResonantLower b` and
`0 < (balanceExcess a b).re`, `generalized a b (r : ℂ) → generalized a b 1` as `r → 1⁻`. -/
theorem tendsto_generalized_one_left {q : ℕ} (a : Fin (q + 1) → ℂ) {b : Fin q → ℂ}
    (hb : NonResonantLower b) (hex : 0 < (balanceExcess a b).re) :
    Tendsto (fun r : ℝ ↦ generalized a b (r : ℂ)) (𝓝[<] 1) (𝓝 (generalized a b 1)) := by
  have hlim := Complex.tendsto_tsum_powerSeries_nhdsWithin_lt
    (hasSum_generalized_one a hb hex).tendsto_sum_nat
  have hfun : (fun r : ℝ ↦ generalized a b (r : ℂ)) =
      (fun z : ℂ ↦ ∑' n : ℕ, generalizedCoeff a b 1 n * z ^ n) ∘ Complex.ofReal := by
    ext r
    simp only [Function.comp_apply, generalized_def]
    exact tsum_congr fun n ↦ generalizedCoeff_eq_mul_pow a b (r : ℂ) n
  rw [hfun]
  exact hlim.comp tendsto_map

end UnitCircleConvergence

/-! ### 3. Concrete `₃F₂` Witnesses and Boundary Sharpness -/

section Witnesses

private lemma ascPochhammer_eval_two_eq_factorial_succ (n : ℕ) :
    (ascPochhammer ℂ n).eval (2 : ℂ) = ((n + 1)! : ℂ) := by
  have h1 : (ascPochhammer ℂ (n + 1)).eval (1 : ℂ) =
      (1 : ℂ) * (ascPochhammer ℂ n).eval (2 : ℂ) := by
    simpa [one_add_one_eq_two] using
      TauCeti.ascPochhammer_succ_eval_left (R := ℂ) n (1 : ℂ)
  rw [ascPochhammer_eval_one, one_mul] at h1
  exact h1.symm

/-- Non-terminating exact `₃F₂(1)` evaluation witness:
`∑_{n=0}^∞ generalizedCoeff ![1, 1, 1] ![2, 2] 1 n = ∑_{n=0}^∞ (n + 1)⁻² = π² / 6`. -/
theorem hasSum_three_two_one_witness :
    HasSum (generalizedCoeff ![1, 1, 1] ![2, 2] (1 : ℂ)) ((Real.pi : ℂ) ^ 2 / 6) := by
  have hzeta : HasSum (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1) ^ 2) (Real.pi ^ 2 / 6) := by
    have hshift := (hasSum_nat_add_iff' (f := fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ 2) 1).mpr
      hasSum_zeta_two
    simp only [range_one, sum_singleton, Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, div_zero, sub_zero, Nat.cast_add, Nat.cast_one] at hshift
    exact hshift
  have hC : HasSum (fun n : ℕ ↦ ((1 : ℝ) / ((n : ℝ) + 1) ^ 2 : ℂ))
      ((Real.pi : ℂ) ^ 2 / 6) := by
    simpa [Complex.ofRealCLM_apply, Complex.ofReal_div, Complex.ofReal_pow,
      Complex.ofReal_ofNat] using Complex.ofRealCLM.hasSum hzeta
  refine hC.congr_fun fun n ↦ ?_
  have hn_ne : (n ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  have hn1_ne : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  rw [generalizedCoeff_def, Fin.prod_univ_three, Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, one_pow, mul_one, ascPochhammer_eval_one,
    ascPochhammer_eval_two_eq_factorial_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
    Nat.cast_one, Complex.ofReal_one, Complex.ofReal_natCast]
  field_simp [hn_ne, hn1_ne]

/-- Exact terminating `₃F₂(1)` evaluation witness:
`generalized ![-(1 : ℂ), 1, 1] ![2, 2] 1 = 3 / 4`. -/
theorem generalized_three_two_one_witness :
    generalized ![-(1 : ℂ), 1, 1] ![2, 2] 1 = 3 / 4 := by
  rw [← terminatingGeneralized_eq_generalized _ 1 (m := 1) (i₀ := 0) (by simp),
    terminatingGeneralized_def, sum_range_succ, sum_range_one, generalizedCoeff_zero,
    generalizedCoeff_def, Fin.prod_univ_three, Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, one_pow, mul_one, ascPochhammer_one, eval_X, Nat.factorial_one, Nat.cast_one]
  norm_num

/-- Nonzero-point second-derivative witness:
`iteratedDeriv 2 (generalized ![-(3 : ℂ), 1, 1] ![2, 2]) (1 / 2) = 23 / 48`. -/
theorem iteratedDeriv_three_two_witness :
    iteratedDeriv 2 (generalized ![-(3 : ℂ), 1, 1] ![2, 2]) (1 / 2) = 23 / 48 := by
  have hb : NonResonantLower (![2, 2] : Fin 2 → ℂ) := by
    intro j m h0
    have hre := congrArg Complex.re h0
    fin_cases j <;>
      (simp only [Complex.add_re, Complex.natCast_re, Complex.zero_re] at hre
       norm_num at hre
       linarith [Nat.cast_nonneg (α := ℝ) m])
  have hz : ‖(1 / 2 : ℂ)‖ < 1 := by norm_num
  rw [iteratedDeriv_generalized_of_norm_lt_one (by decide : 3 ≤ 2 + 1) ![-(3 : ℂ), 1, 1] hb 2 hz]
  have ha_shift : (fun i : Fin 3 ↦ ![-(3 : ℂ), 1, 1] i + ((2 : ℕ) : ℂ)) =
      ![-(1 : ℂ), 3, 3] := by
    funext i; fin_cases i <;> norm_num
  have hb_shift : (fun j : Fin 2 ↦ ![2, 2] j + ((2 : ℕ) : ℂ)) = ![4, 4] := by
    funext j; fin_cases j <;> norm_num
  have hgen : generalized ![-(1 : ℂ), 3, 3] ![4, 4] (1 / 2) = 23 / 32 := by
    rw [← terminatingGeneralized_eq_generalized _ (1 / 2) (m := 1) (i₀ := 0) (by simp),
      terminatingGeneralized_def, sum_range_succ, sum_range_one, generalizedCoeff_zero,
      generalizedCoeff_def, Fin.prod_univ_three, Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, ascPochhammer_one, eval_X, pow_one, Nat.factorial_one, Nat.cast_one,
      one_mul]
    norm_num
  rw [ha_shift, hb_shift, hgen, Fin.prod_univ_three, Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, ascPochhammer_succ_eval, ascPochhammer_one, eval_X, Nat.cast_one]
  norm_num

/-- Sharpness witness for `0 < (balanceExcess a b).re`: at `(a; b) = (1, 1, 1; 1, 2)` the lower
parameters satisfy `NonResonantLower` and `balanceExcess = 0`, yet `generalizedCoeff` reduces to
`(n + 1)⁻¹` and is not summable. -/
theorem not_summable_generalizedCoeff_one_sharp :
    ¬ Summable (generalizedCoeff ![1, 1, 1] ![1, 2] (1 : ℂ)) := by
  intro hs
  have hre := Complex.reCLM.summable hs
  have hterm : (fun n : ℕ ↦ Complex.reCLM (generalizedCoeff ![1, 1, 1] ![1, 2] (1 : ℂ) n)) =
      fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1) := by
    funext n
    have hcoeff : generalizedCoeff ![1, 1, 1] ![1, 2] (1 : ℂ) n = ((n : ℂ) + 1)⁻¹ := by
      have hn_ne : (n ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
      have hn1_ne : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
      rw [generalizedCoeff_def, Fin.prod_univ_three, Fin.prod_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons, one_pow, mul_one, ascPochhammer_eval_one,
        ascPochhammer_eval_two_eq_factorial_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
        Nat.cast_one]
      field_simp [hn_ne, hn1_ne]
    rw [hcoeff, Complex.reCLM_apply]
    simp only [← Complex.ofReal_natCast, ← Complex.ofReal_one, ← Complex.ofReal_add,
      ← Complex.ofReal_inv, Complex.ofReal_re, one_div]
  rw [hterm] at hre
  exact Real.not_summable_one_div_natCast ((summable_nat_add_iff 1).mp (by simpa using hre))

end Witnesses

end Hypergeometric

end
