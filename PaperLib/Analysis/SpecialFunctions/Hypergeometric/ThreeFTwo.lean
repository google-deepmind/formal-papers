module

public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Dougall

import PaperLib.Analysis.SpecialFunctions.GaussHypergeomSum
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Balanced
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.PSeries
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Stirling.Sector
import TauCeti.RingTheory.Polynomial.Pochhammer

/-!
# Generalized `${}_{m+1}F_m` Convergence, Prudnikov's `${}_3F_2(1)` Formula, and Dixon's Theorem

This module develops unit-disk and closed-disk absolute convergence and boundary continuity for
`${}_{m+1}F_m`, Prudnikov's `${}_3F_2(a, b, 1; c, 2 + a + b - c; 1)` summation formula (7.4.4.28),
Dixon's `${}_3F_2(a, b, c; 1 + a - b, 1 + a - c; 1)` summation theorem (regularized and quotient
forms), and the complex Gamma half-argument duplication and logarithmic-zeta power series.

## Main declarations

* `Hypergeometric.summable_norm_generalizedCoeff_of_norm_lt_one`,
  `Hypergeometric.summable_generalizedCoeff_succ_of_norm_lt_one`,
  `Hypergeometric.hasSum_generalizedCoeff_of_norm_lt_one`,
  `Hypergeometric.summable_norm_generalizedCoeff_of_re_pos`,
  `Hypergeometric.summable_generalizedCoeff_of_re_pos`,
  `Hypergeometric.hasSum_generalizedCoeff_of_re_pos`,
  `Hypergeometric.continuousOn_generalized_closedUnitBall`,
  `Hypergeometric.tendsto_generalized_closedUnitBall_one`,
  `Hypergeometric.tendsto_generalized_one_left`.
* `Hypergeometric.threeFTwo_prudnikov_regularized`, `Hypergeometric.threeFTwo_prudnikov`,
  `Hypergeometric.sum_choose_mul_ascPochhammer_div_eq`, `Complex.summable_norm_dixonRegularized`,
  `Complex.hasSum_dixonRegularized`, `Complex.tsum_dixonRegularized`,
  `Hypergeometric.threeFTwo_dixon`, `Complex.Gamma_one_sub_div_two_eq`,
  `Complex.Gamma_one_sub_div_two_eq_exp_tsum_riemannZeta`.
* `Hypergeometric.threeFTwo_prudnikov_one_one_five_halves`,
  `Hypergeometric.threeFTwo_dixon_one_half_half`,
  `Hypergeometric.threeFTwo_one_half_one_half_one_three_halves`,
  `Hypergeometric.threeFTwo_prudnikov_rhs_ne_at_one_half`,
  `Hypergeometric.threeFTwo_prudnikov_rhs_ne_at_zero_zero_one`,
  `Hypergeometric.not_summable_dixon_two_one_one`.

## References

* Zhonghua Li, Yutong Song, *Ohno-Zagier type relation for multiple $t$-values*,
  arXiv:2204.07785 (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Finset MeasureTheory Polynomial
open scoped Asymptotics ENNReal Nat Topology

/-! ### 1. General `${}_{m+1}F_m` Unit-Disk & Unit-Circle Convergence and Boundary Continuity -/

namespace Hypergeometric

private lemma ascPochhammer_eval_ne_zero {K : Type*} [Field K] {c : K} {n : ℕ}
    (hc : ∀ k < n, c + k ≠ 0) : (ascPochhammer K n).eval c ≠ 0 := by
  rw [Ne, ascPochhammer_eval_eq_zero_iff]
  rintro ⟨k, hk, hkc⟩
  exact hc k hk (by linear_combination hkc)

private lemma tendsto_add_div_natCast (w : ℂ) :
    Tendsto (fun n : ℕ ↦ (w + n) / (n : ℂ)) atTop (𝓝 1) := by
  have h0 : Tendsto (fun n : ℕ ↦ w / (n : ℂ)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    exact (tendsto_const_nhds (x := ‖w‖).div_atTop
      (tendsto_natCast_atTop_atTop (R := ℝ))).congr fun n ↦ by simp
  refine (by simpa using h0.add_const (1 : ℂ) :
    Tendsto (fun n : ℕ ↦ w / (n : ℂ) + 1) atTop (𝓝 1)).congr' ?_
  filter_upwards [eventually_ne_atTop 0] with n hn
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  field_simp [hn']

private lemma tendsto_prod_add_div_pow :
    ∀ {p : ℕ} (v : Fin p → ℂ),
      Tendsto (fun n : ℕ ↦ (∏ i : Fin p, (v i + n)) / (n : ℂ) ^ p) atTop (𝓝 1)
  | 0, _ => by simp
  | p + 1, v => by
    have h1 := (tendsto_add_div_natCast (v 0)).mul (tendsto_prod_add_div_pow (fun i ↦ v i.succ))
    rw [one_mul] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ne_atTop 0] with n _
    rw [Fin.prod_univ_succ, pow_succ', div_mul_div_comm]

/-- **Unit-disk absolute summability of `${}_{m+1}F_m`** via the ratio test: if `‖z‖ < 1` and no
lower parameter is a nonpositive integer (`∀ j n, b j + n ≠ 0`), then
`fun n ↦ ‖generalizedCoeff a b z n‖` is summable. -/
theorem summable_norm_generalizedCoeff_of_norm_lt_one {m : ℕ} (a : Fin (m + 1) → ℂ)
    {b : Fin m → ℂ} {z : ℂ} (hz : ‖z‖ < 1) (hb : ∀ j : Fin m, ∀ n : ℕ, b j + (n : ℂ) ≠ 0) :
    Summable (fun n : ℕ ↦ ‖generalizedCoeff a b z n‖) := by
  let r : ℕ → ℂ := fun n ↦
    ((∏ i : Fin (m + 1), (a i + n)) * z) / ((n + 1 : ℂ) * ∏ j : Fin m, (b j + n))
  have hr_lim : Tendsto r atTop (𝓝 z) := by
    have hnum := (tendsto_prod_add_div_pow a).mul_const z
    have h1 : Tendsto (fun n : ℕ ↦ ((n : ℂ) + 1) / (n : ℂ)) atTop (𝓝 1) := by
      simpa only [add_comm (1 : ℂ)] using tendsto_add_div_natCast 1
    have hden := h1.mul (tendsto_prod_add_div_pow b)
    rw [one_mul] at hnum hden
    have hquot := hnum.div hden one_ne_zero
    rw [div_one] at hquot
    refine hquot.congr' ?_
    filter_upwards [eventually_ne_atTop 0] with n hn
    have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    dsimp only [r, Pi.div_apply]; rw [pow_succ']; field_simp [hn']
  obtain ⟨ρ, hzr, hρ1⟩ := exists_between hz
  have hρ0 : 0 ≤ ρ := (norm_nonneg z).trans hzr.le
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hr_lim.norm.eventually (gt_mem_nhds hzr))
  have hstep : ∀ k : ℕ, ‖generalizedCoeff a b z (k + N)‖ ≤
      ‖generalizedCoeff a b z N‖ * ρ ^ k := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      have hfac : (((k + N + 1).factorial : ℕ) : ℂ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hb_poch : ∀ j : Fin m, (ascPochhammer ℂ (k + N + 1)).eval (b j) ≠ 0 := fun j ↦
        ascPochhammer_eval_ne_zero fun l _ ↦ hb j l
      rw [Nat.succ_add, generalizedCoeff_succ a b z (k + N) hfac hb_poch, norm_mul]
      calc ‖r (k + N)‖ * ‖generalizedCoeff a b z (k + N)‖
          ≤ ρ * (‖generalizedCoeff a b z N‖ * ρ ^ k) :=
            mul_le_mul (hN (k + N) (Nat.le_add_left N k)).le ih (norm_nonneg _) hρ0
        _ = ‖generalizedCoeff a b z N‖ * ρ ^ (k + 1) := by rw [pow_succ]; ring
  rw [← summable_nat_add_iff N]
  exact Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hstep
    ((summable_geometric_of_lt_one hρ0 hρ1).mul_left _)

private lemma coeff_eq_one_mul_pow {K : Type*} [Field K] {p q : ℕ}
    (a : Fin p → K) (b : Fin q → K) (z : K) (k : ℕ) :
    generalizedCoeff a b z k = generalizedCoeff a b 1 k * z ^ k := by
  rw [generalizedCoeff_def, generalizedCoeff_def, one_pow, mul_one, mul_div_right_comm]

/-- **Unit-disk summability of `${}_{m+1}F_m`** via the ratio test (complementing
`Hypergeometric.summable_generalizedCoeff_of_norm_lt_one` in `FrobeniusSolution`). -/
theorem summable_generalizedCoeff_succ_of_norm_lt_one {m : ℕ} (a : Fin (m + 1) → ℂ)
    {b : Fin m → ℂ} {z : ℂ} (hz : ‖z‖ < 1) (hb : ∀ j : Fin m, ∀ n : ℕ, b j + (n : ℂ) ≠ 0) :
    Summable (fun n : ℕ ↦ generalizedCoeff a b z n) :=
  (summable_norm_generalizedCoeff_of_norm_lt_one a hz hb).of_norm

/-- `HasSum` evaluation of `${}_{m+1}F_m` on the open unit disk `‖z‖ < 1`. -/
theorem hasSum_generalizedCoeff_of_norm_lt_one {m : ℕ} (a : Fin (m + 1) → ℂ)
    {b : Fin m → ℂ} {z : ℂ} (hz : ‖z‖ < 1) (hb : ∀ j : Fin m, ∀ n : ℕ, b j + (n : ℂ) ≠ 0) :
    HasSum (fun n : ℕ ↦ generalizedCoeff a b z n) (generalized a b z) := by
  rw [generalized_def]
  exact (summable_generalizedCoeff_succ_of_norm_lt_one a hz hb).hasSum

private lemma isEquivalent_finset_prod {ι : Type*} (s : Finset ι)
    (f g : ι → ℕ → ℂ) (h : ∀ i ∈ s, f i ~[atTop] g i) :
    (fun n ↦ ∏ i ∈ s, f i n) ~[atTop] fun n ↦ ∏ i ∈ s, g i n := by
  classical
  induction s using Finset.cons_induction with
  | empty => simpa using Asymptotics.IsEquivalent.refl
  | cons a s has ih =>
    have ha := h a (mem_cons_self a s)
    have hs := ih fun i hi ↦ h i (mem_cons_of_mem hi)
    refine ((ha.mul hs).congr_left (Eventually.of_forall fun n ↦ ?_)).congr_right
      (Eventually.of_forall fun n ↦ ?_)
    · dsimp only [Pi.mul_apply]; exact (prod_cons (f := fun i ↦ f i n) has).symm
    · dsimp only [Pi.mul_apply]; exact (prod_cons (f := fun i ↦ g i n) has).symm

private lemma prod_cpow_eq_cpow_sum {ι : Type*} (s : Finset ι) {x : ℂ}
    (hx : x ≠ 0) (v : ι → ℂ) : (∏ i ∈ s, x ^ v i) = x ^ (∑ i ∈ s, v i) := by
  classical
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s _ ih => rw [prod_cons, sum_cons, ih, Complex.cpow_add _ _ hx]

private lemma isEquivalent_generalizedCoeff_one {m : ℕ} {a : Fin (m + 1) → ℂ} {b : Fin m → ℂ}
    (ha : ∀ i : Fin (m + 1), ∀ k : ℕ, a i ≠ -(k : ℂ))
    (hb : ∀ j : Fin m, ∀ n : ℕ, b j + (n : ℂ) ≠ 0) :
    (fun n : ℕ ↦ generalizedCoeff a b 1 n) ~[atTop]
      fun n : ℕ ↦ ((∏ j : Fin m, Complex.Gamma (b j)) /
        (∏ i : Fin (m + 1), Complex.Gamma (a i))) *
        (n : ℂ) ^ (∑ i : Fin (m + 1), a i - ∑ j : Fin m, b j - 1) := by
  have hb' : ∀ j : Fin m, ∀ k : ℕ, b j ≠ -(k : ℂ) := fun j k hk ↦ hb j k (by linear_combination hk)
  have hGa := prod_ne_zero_iff.mpr fun i (_ : i ∈ univ) ↦ Complex.Gamma_ne_zero (ha i)
  have hGb := prod_ne_zero_iff.mpr fun j (_ : j ∈ univ) ↦ Complex.Gamma_ne_zero (hb' j)
  have hnum := isEquivalent_finset_prod (univ : Finset (Fin (m + 1)))
    (fun i n ↦ Complex.Gamma ((n : ℂ) + 1 + (a i - 1)))
    (fun i n ↦ (n : ℂ) ^ (a i - 1) * (n ! : ℂ))
    (fun i _ ↦ Complex.isEquivalent_Gamma_natCast_add_one_add (a i - 1))
  have hden := (Asymptotics.IsEquivalent.refl (u := fun n : ℕ ↦ (n ! : ℂ))).mul
    (isEquivalent_finset_prod (univ : Finset (Fin m))
      (fun j n ↦ Complex.Gamma ((n : ℂ) + 1 + (b j - 1)))
      (fun j n ↦ (n : ℂ) ^ (b j - 1) * (n ! : ℂ))
      (fun j _ ↦ Complex.isEquivalent_Gamma_natCast_add_one_add (b j - 1)))
  have hquot := (Asymptotics.IsEquivalent.refl (u := fun _ : ℕ ↦
    (∏ j : Fin m, Complex.Gamma (b j)) / (∏ i : Fin (m + 1), Complex.Gamma (a i)))).mul
    (hnum.div hden)
  refine (hquot.congr_left ?_).congr_right ?_
  · refine Eventually.of_forall fun n ↦ ?_
    have hGbn : (∏ j : Fin m, Complex.Gamma (b j + n)) ≠ 0 :=
      prod_ne_zero_iff.mpr fun j _ ↦ Complex.Gamma_ne_zero fun k hk ↦
        hb j (n + k) (by push_cast; linear_combination hk)
    have hfac : (n ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
    have ha_eq : (∏ i : Fin (m + 1), (ascPochhammer ℂ n).eval (a i)) =
        (∏ i : Fin (m + 1), Complex.Gamma (a i + n)) / ∏ i : Fin (m + 1), Complex.Gamma (a i) := by
      rw [← prod_div_distrib]
      exact prod_congr rfl fun i _ ↦ (Complex.Gamma_add_nat_div_Gamma_eq (a i) (ha i)).symm
    have hb_eq : (∏ j : Fin m, (ascPochhammer ℂ n).eval (b j)) =
        (∏ j : Fin m, Complex.Gamma (b j + n)) / ∏ j : Fin m, Complex.Gamma (b j) := by
      rw [← prod_div_distrib]
      exact prod_congr rfl fun j _ ↦ (Complex.Gamma_add_nat_div_Gamma_eq (b j) (hb' j)).symm
    simp only [Pi.mul_apply, Pi.div_apply]
    simp_rw [show ∀ i : Fin (m + 1), (n : ℂ) + 1 + (a i - 1) = a i + n from fun _ ↦ by ring,
      show ∀ j : Fin m, (n : ℂ) + 1 + (b j - 1) = b j + n from fun _ ↦ by ring]
    rw [generalizedCoeff_def, one_pow, mul_one, ha_eq, hb_eq]
    field_simp [hGa, hGb, hGbn, hfac]
  · filter_upwards [eventually_ne_atTop 0] with n hn
    have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    have hfac_pow : ((n ! : ℂ) ^ (m + 1)) ≠ 0 :=
      pow_ne_zero _ (Nat.cast_ne_zero.mpr n.factorial_ne_zero)
    simp only [Pi.mul_apply, Pi.div_apply]; congr 1
    rw [prod_mul_distrib, prod_mul_distrib, prod_const, prod_const, card_univ, Fintype.card_fin,
      card_univ, Fintype.card_fin, prod_cpow_eq_cpow_sum univ hn_ne,
      prod_cpow_eq_cpow_sum univ hn_ne,
      show (n ! : ℂ) * ((n : ℂ) ^ (∑ x : Fin m, (b x - 1)) * (n ! : ℂ) ^ m) =
        (n : ℂ) ^ (∑ x : Fin m, (b x - 1)) * (n ! : ℂ) ^ (m + 1) by rw [pow_succ']; ring,
      mul_div_mul_right _ _ hfac_pow, ← Complex.cpow_sub _ _ hn_ne]
    congr 1
    simp only [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
      Nat.cast_add, Nat.cast_one]; ring

/-- **Closed-unit-disk absolute summability of `${}_{m+1}F_m`**: if `‖z‖ ≤ 1`,
`∀ j n, b j + n ≠ 0`, and `0 < (∑ j, b j - ∑ i, a i).re`, then
`fun n ↦ ‖generalizedCoeff a b z n‖` is summable. -/
theorem summable_norm_generalizedCoeff_of_re_pos {m : ℕ} (a : Fin (m + 1) → ℂ)
    {b : Fin m → ℂ} {z : ℂ} (hz : ‖z‖ ≤ 1) (hb : ∀ j : Fin m, ∀ n : ℕ, b j + (n : ℂ) ≠ 0)
    (hre : 0 < (∑ j : Fin m, b j - ∑ i : Fin (m + 1), a i).re) :
    Summable (fun n : ℕ ↦ ‖generalizedCoeff a b z n‖) := by
  suffices h1 : Summable (fun n : ℕ ↦ ‖generalizedCoeff a b 1 n‖) by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) h1
    rw [coeff_eq_one_mul_pow, norm_mul, norm_pow]
    exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg z) hz)
  by_cases ha : ∃ i : Fin (m + 1), ∃ k : ℕ, a i = -(k : ℂ)
  · obtain ⟨i₀, k, hk⟩ := ha
    refine summable_of_ne_finset_zero (s := range (k + 1)) fun n hn ↦ ?_
    rw [generalizedCoeff_neg_natCast_eq_zero_of_lt b 1 hk
      (by rw [mem_range, not_lt] at hn; omega), norm_zero]
  push Not at ha
  have hexp : (∑ i : Fin (m + 1), a i - ∑ j : Fin m, b j - 1).re < -1 := by
    simp only [Complex.sub_re, Complex.one_re] at hre ⊢; linarith
  let C : ℝ := ‖(∏ j : Fin m, Complex.Gamma (b j)) / (∏ i : Fin (m + 1), Complex.Gamma (a i))‖
  refine summable_of_isBigO_nat ((Real.summable_nat_rpow.mpr hexp).mul_left C)
    ((isEquivalent_generalizedCoeff_one ha hb).isBigO.norm_left.trans
      (Asymptotics.IsBigO.of_bound 1 ?_))
  filter_upwards [eventually_ne_atTop 0] with n hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  rw [one_mul, norm_mul, ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos,
    Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg hn_pos.le _))]

/-- **Closed-unit-disk summability of `${}_{m+1}F_m`** under `0 < (∑ j, b j - ∑ i, a i).re`. -/
theorem summable_generalizedCoeff_of_re_pos {m : ℕ} (a : Fin (m + 1) → ℂ)
    {b : Fin m → ℂ} {z : ℂ} (hz : ‖z‖ ≤ 1) (hb : ∀ j : Fin m, ∀ n : ℕ, b j + (n : ℂ) ≠ 0)
    (hre : 0 < (∑ j : Fin m, b j - ∑ i : Fin (m + 1), a i).re) :
    Summable (fun n : ℕ ↦ generalizedCoeff a b z n) :=
  (summable_norm_generalizedCoeff_of_re_pos a hz hb hre).of_norm

/-- `HasSum` evaluation of `${}_{m+1}F_m` on `‖z‖ ≤ 1` under `0 < (∑ j, b j - ∑ i, a i).re`. -/
theorem hasSum_generalizedCoeff_of_re_pos {m : ℕ} (a : Fin (m + 1) → ℂ)
    {b : Fin m → ℂ} {z : ℂ} (hz : ‖z‖ ≤ 1) (hb : ∀ j : Fin m, ∀ n : ℕ, b j + (n : ℂ) ≠ 0)
    (hre : 0 < (∑ j : Fin m, b j - ∑ i : Fin (m + 1), a i).re) :
    HasSum (fun n : ℕ ↦ generalizedCoeff a b z n) (generalized a b z) := by
  rw [generalized_def]
  exact (summable_generalizedCoeff_of_re_pos a hz hb hre).hasSum

/-- **Continuity of `${}_{m+1}F_m(a; b; z)` on the closed unit disk `{z : ℂ | ‖z‖ ≤ 1}`** under
`0 < (∑ j, b j - ∑ i, a i).re` and `∀ j n, b j + n ≠ 0`. -/
theorem continuousOn_generalized_closedUnitBall {m : ℕ} (a : Fin (m + 1) → ℂ) {b : Fin m → ℂ}
    (hb : ∀ j : Fin m, ∀ n : ℕ, b j + (n : ℂ) ≠ 0)
    (hre : 0 < (∑ j : Fin m, b j - ∑ i : Fin (m + 1), a i).re) :
    ContinuousOn (generalized a b) {z : ℂ | ‖z‖ ≤ 1} := by
  intro z₀ _
  rw [ContinuousWithinAt, generalized_def]
  have hmaj := summable_norm_generalizedCoeff_of_re_pos a (z := 1) (by simp) hb hre
  refine (tendsto_tsum_of_dominated_convergence hmaj (fun n ↦ ?_) ?_).congr
    fun z ↦ (generalized_def a b z).symm
  · have hfn : (fun z : ℂ ↦ generalizedCoeff a b z n) =
        fun z ↦ generalizedCoeff a b 1 n * z ^ n := funext fun z ↦ coeff_eq_one_mul_pow a b z n
    have hcont : Continuous (fun z : ℂ ↦ generalizedCoeff a b z n) := by rw [hfn]; fun_prop
    exact hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  · rw [eventually_nhdsWithin_iff]
    refine Eventually.of_forall fun z hz n ↦ ?_
    change ‖z‖ ≤ 1 at hz
    rw [coeff_eq_one_mul_pow, norm_mul, norm_pow]
    exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg z) hz)

/-- **Boundary limit of `${}_{m+1}F_m(a; b; z)` at `z = 1` along `{z : ℂ | ‖z‖ ≤ 1}`** under
`0 < (∑ j, b j - ∑ i, a i).re`. -/
theorem tendsto_generalized_closedUnitBall_one {m : ℕ} (a : Fin (m + 1) → ℂ) {b : Fin m → ℂ}
    (hb : ∀ j : Fin m, ∀ n : ℕ, b j + (n : ℂ) ≠ 0)
    (hre : 0 < (∑ j : Fin m, b j - ∑ i : Fin (m + 1), a i).re) :
    Tendsto (generalized a b) (𝓝[{z : ℂ | ‖z‖ ≤ 1}] 1) (𝓝 (generalized a b 1)) :=
  continuousOn_generalized_closedUnitBall a hb hre 1 (by simp)

/-- **Left-hand radial limit of `${}_{m+1}F_m(a; b; x)` as `x → 1⁻`** under
`0 < (∑ j, b j - ∑ i, a i).re`. -/
private theorem tendsto_generalized_one_left {m : ℕ} (a : Fin (m + 1) → ℂ) {b : Fin m → ℂ}
    (hb : ∀ j : Fin m, ∀ n : ℕ, b j + (n : ℂ) ≠ 0)
    (hre : 0 < (∑ j : Fin m, b j - ∑ i : Fin (m + 1), a i).re) :
    Tendsto (fun x : ℝ ↦ generalized a b (x : ℂ)) (𝓝[<] 1) (𝓝 (generalized a b 1)) := by
  have hmap : Tendsto (fun x : ℝ ↦ (x : ℂ)) (𝓝[<] 1) (𝓝[{z : ℂ | ‖z‖ ≤ 1}] 1) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨(Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
      (Eventually.of_forall fun _ ↦ rfl), ?_⟩
    filter_upwards [Ioo_mem_nhdsLT (by norm_num : (-1 : ℝ) < 1)] with x hx
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact (abs_lt.mpr hx).le
  exact (tendsto_generalized_closedUnitBall_one a hb hre).comp hmap

/-! ### 2. Prudnikov's `${}_3F_2(a, b, 1; c, 2 + a + b - c; 1)` Summation Formula (7.4.4.28) -/

/-- **Prudnikov's `${}_3F_2(1)` summation formula (regularized form)**: for all `a, b, c : ℂ` with
`∀ k : ℕ, c + k ≠ 0`, `∀ k : ℕ, 2 + a + b - c + k ≠ 0`, `1 + a - c ≠ 0`, and `1 + b - c ≠ 0`,
`₃F₂(a, b, 1; c, 2 + a + b - c; 1) =`
`((1 - c)(1 + a + b - c) + Γ(c)Γ(2 + a + b - c) / (Γ(a)Γ(b))) / ((1 + a - c)(1 + b - c))`. -/
theorem threeFTwo_prudnikov_regularized (a b c : ℂ)
    (hc : ∀ k : ℕ, c + k ≠ 0) (hd : ∀ k : ℕ, 2 + a + b - c + k ≠ 0)
    (hac : 1 + a - c ≠ 0) (hbc : 1 + b - c ≠ 0) :
    generalized ![a, b, 1] ![c, 2 + a + b - c] 1 =
      ((1 - c) * (1 + a + b - c) +
        Complex.Gamma c * Complex.Gamma (2 + a + b - c) /
          (Complex.Gamma a * Complex.Gamma b)) /
      ((1 + a - c) * (1 + b - c)) := by
  set d : ℂ := 2 + a + b - c
  have hlow : ∀ j : Fin 2, ∀ n : ℕ, (![c, d] : Fin 2 → ℂ) j + (n : ℂ) ≠ 0 := fun j n ↦ by
    fin_cases j <;> simp [hc n, hd n]
  have hre : 0 < (∑ j : Fin 2, (![c, d] : Fin 2 → ℂ) j -
      ∑ i : Fin 3, (![a, b, 1] : Fin 3 → ℂ) i).re := by
    rw [Fin.sum_univ_two, Fin.sum_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, d]
    rw [show c + (2 + a + b - c) - (a + b + 1) = (1 : ℂ) by ring]; norm_num
  have hsum := hasSum_generalizedCoeff_of_re_pos ![a, b, 1] (z := 1) (by simp) hlow hre
  let w : ℕ → ℂ := fun n ↦ match n with
    | 0 => (c - 1) * (1 + a + b - c)
    | m + 1 =>
      ((ascPochhammer ℂ (m + 1)).eval a * (ascPochhammer ℂ (m + 1)).eval b) /
        ((ascPochhammer ℂ m).eval c * (ascPochhammer ℂ m).eval d)
  have htele : ∀ n : ℕ, w (n + 1) - w n =
      (1 + a - c) * (1 + b - c) * generalizedCoeff ![a, b, 1] ![c, d] 1 n := fun n ↦ by
    cases n with
    | zero =>
      change w 1 - w 0 = _
      dsimp only [w]
      simp only [generalizedCoeff_zero, ascPochhammer_succ_eval, ascPochhammer_zero, eval_one,
        Nat.cast_zero, add_zero, one_mul, div_one]
      ring
    | succ m =>
      have hcm : (ascPochhammer ℂ m).eval c ≠ 0 := ascPochhammer_eval_ne_zero fun j _ ↦ hc j
      have hdm : (ascPochhammer ℂ m).eval d ≠ 0 := ascPochhammer_eval_ne_zero fun j _ ↦ hd j
      have hcm1 : c + (m : ℂ) ≠ 0 := hc m
      have hdm1 : d + (m : ℂ) ≠ 0 := hd m
      have hfac : (((m + 1).factorial : ℕ) : ℂ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (m + 1).factorial_ne_zero
      change w (m + 2) - w (m + 1) = _
      dsimp only [w]
      rw [generalizedCoeff_def, Fin.prod_univ_three, Fin.prod_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons, ascPochhammer_eval_one, one_pow, mul_one]
      rw [ascPochhammer_succ_eval (m + 1) a, ascPochhammer_succ_eval (m + 1) b,
        ascPochhammer_succ_eval m c, ascPochhammer_succ_eval m d]
      field_simp [hcm, hdm, hcm1, hdm1, hfac]
      push_cast; simp only [d]; ring
  have hw_lim : Tendsto w atTop
      (𝓝 (Complex.Gamma c * Complex.Gamma d / (Complex.Gamma a * Complex.Gamma b))) := by
    refine (tendsto_add_atTop_iff_nat 1).mp ?_
    by_cases hab_pole : (∃ k : ℕ, a = -(k : ℂ)) ∨ ∃ k : ℕ, b = -(k : ℂ)
    · rcases hab_pole with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · rw [Complex.Gamma_neg_nat_eq_zero, zero_mul, div_zero]
        refine tendsto_atTop_of_eventually_const (i₀ := k) fun m hm ↦ ?_
        dsimp only [w]; rw [ascPochhammer_eval_neg_natCast_of_lt (by omega), zero_mul, zero_div]
      · rw [Complex.Gamma_neg_nat_eq_zero, mul_zero, div_zero]
        refine tendsto_atTop_of_eventually_const (i₀ := k) fun m hm ↦ ?_
        dsimp only [w]; rw [ascPochhammer_eval_neg_natCast_of_lt (by omega), mul_zero, zero_div]
    push Not at hab_pole
    have hc' : ∀ k : ℕ, c ≠ -(k : ℂ) := fun k hk ↦ hc k (by linear_combination hk)
    have hd' : ∀ k : ℕ, d ≠ -(k : ℂ) := fun k hk ↦ hd k (by linear_combination hk)
    have hGa := Complex.Gamma_ne_zero hab_pole.1; have hGb := Complex.Gamma_ne_zero hab_pole.2
    have hGc := Complex.Gamma_ne_zero hc'; have hGd := Complex.Gamma_ne_zero hd'
    have heq := (Asymptotics.IsEquivalent.refl (u := fun _ : ℕ ↦
        Complex.Gamma c * Complex.Gamma d / (Complex.Gamma a * Complex.Gamma b))).mul
      (((Complex.isEquivalent_Gamma_natCast_add_one_add a).mul
        (Complex.isEquivalent_Gamma_natCast_add_one_add b)).div
        ((Complex.isEquivalent_Gamma_natCast_add_one_add (c - 1)).mul
          (Complex.isEquivalent_Gamma_natCast_add_one_add (d - 1))))
    have hconst_lim : Tendsto (fun m : ℕ ↦
        (Complex.Gamma c * Complex.Gamma d / (Complex.Gamma a * Complex.Gamma b)) *
          (((m : ℂ) ^ a * (m ! : ℂ) * ((m : ℂ) ^ b * (m ! : ℂ))) /
            ((m : ℂ) ^ (c - 1) * (m ! : ℂ) * ((m : ℂ) ^ (d - 1) * (m ! : ℂ))))) atTop
        (𝓝 (Complex.Gamma c * Complex.Gamma d / (Complex.Gamma a * Complex.Gamma b))) := by
      refine (tendsto_const_nhds (x :=
        Complex.Gamma c * Complex.Gamma d / (Complex.Gamma a * Complex.Gamma b))).congr' ?_
      filter_upwards [eventually_ne_atTop 0] with m hm
      have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm
      have hfac : (m ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
      have h1 : ((m : ℂ) ^ a * (m ! : ℂ) * ((m : ℂ) ^ b * (m ! : ℂ))) /
          ((m : ℂ) ^ (c - 1) * (m ! : ℂ) * ((m : ℂ) ^ (d - 1) * (m ! : ℂ))) =
          ((m : ℂ) ^ a * (m : ℂ) ^ b) / ((m : ℂ) ^ (c - 1) * (m : ℂ) ^ (d - 1)) := by
        field_simp [hfac]
      rw [h1, ← Complex.cpow_add _ _ hm_ne, ← Complex.cpow_add _ _ hm_ne,
        ← Complex.cpow_sub _ _ hm_ne,
        show a + b - (c - 1 + (d - 1)) = (0 : ℂ) by simp only [d]; ring,
        Complex.cpow_zero, mul_one]
    refine (heq.symm.tendsto_nhds hconst_lim).congr fun m ↦ ?_
    have hGcm := Complex.Gamma_ne_zero (s := c + m) fun k hk ↦
      hc (m + k) (by push_cast; linear_combination hk)
    have hGdm := Complex.Gamma_ne_zero (s := d + m) fun k hk ↦
      hd (m + k) (by push_cast; linear_combination hk)
    dsimp only [w, Pi.mul_apply, Pi.div_apply]
    rw [show (m : ℂ) + 1 + a = a + ((m + 1 : ℕ) : ℂ) by push_cast; ring,
      show (m : ℂ) + 1 + b = b + ((m + 1 : ℕ) : ℂ) by push_cast; ring,
      show (m : ℂ) + 1 + (c - 1) = c + (m : ℂ) by ring,
      show (m : ℂ) + 1 + (d - 1) = d + (m : ℂ) by ring,
      ← Complex.Gamma_add_nat_div_Gamma_eq a hab_pole.1,
      ← Complex.Gamma_add_nat_div_Gamma_eq b hab_pole.2,
      ← Complex.Gamma_add_nat_div_Gamma_eq c hc', ← Complex.Gamma_add_nat_div_Gamma_eq d hd']
    field_simp [hGa, hGb, hGc, hGd, hGcm, hGdm]
  have hpart1 := ((hsum.mul_left ((1 + a - c) * (1 + b - c))).congr_fun htele).tendsto_sum_nat
  have hpart2 : Tendsto (fun N : ℕ ↦ ∑ n ∈ range N, (w (n + 1) - w n)) atTop
      (𝓝 (Complex.Gamma c * Complex.Gamma d / (Complex.Gamma a * Complex.Gamma b) -
        (c - 1) * (1 + a + b - c))) := by
    have hsub : (fun N : ℕ ↦ ∑ n ∈ range N, (w (n + 1) - w n)) =
        fun N ↦ w N - (c - 1) * (1 + a + b - c) := funext fun N ↦ by rw [sum_range_sub]
    rw [hsub]; exact hw_lim.sub_const _
  have heq_lim := tendsto_nhds_unique hpart1 hpart2
  rw [eq_div_iff (mul_ne_zero hac hbc)]; linear_combination heq_lim

/-- **Prudnikov's `${}_3F_2(1)` summation formula (7.4.4.28)**: when in addition
`1 + a + b - c ≠ 0`,
`₃F₂(a, b, 1; c, 2 + a + b - c; 1) =`
`(1 + a + b - c) / ((1 + a - c)(1 + b - c)) * (1 - c + Γ(c)Γ(1 + a + b - c) / (Γ(a)Γ(b)))`. -/
theorem threeFTwo_prudnikov (a b c : ℂ)
    (hc : ∀ k : ℕ, c + k ≠ 0) (hd : ∀ k : ℕ, 2 + a + b - c + k ≠ 0)
    (hac : 1 + a - c ≠ 0) (hbc : 1 + b - c ≠ 0) (habc : 1 + a + b - c ≠ 0) :
    generalized ![a, b, 1] ![c, 2 + a + b - c] 1 =
      (1 + a + b - c) / ((1 + a - c) * (1 + b - c)) *
        (1 - c + Complex.Gamma c * Complex.Gamma (1 + a + b - c) /
          (Complex.Gamma a * Complex.Gamma b)) := by
  rw [threeFTwo_prudnikov_regularized a b c hc hd hac hbc,
    show (2 : ℂ) + a + b - c = (1 + a + b - c) + 1 by ring,
    Complex.Gamma_add_one (1 + a + b - c) habc]
  ring

/-! ### 3. Dixon's `${}_3F_2(1)` Summation Theorem -/

private lemma setIntegral_sum_range {s : Set ℝ} :
    ∀ (m : ℕ) (f : ℕ → ℝ → ℝ), (∀ k < m, IntegrableOn (f k) s) →
      (∫ t in s, ∑ k ∈ range m, f k t) = ∑ k ∈ range m, ∫ t in s, f k t ∧
        IntegrableOn (fun t ↦ ∑ k ∈ range m, f k t) s
  | 0, _, _ => by simp
  | m + 1, f, hf => by
    obtain ⟨heq, hint_m⟩ := setIntegral_sum_range m f fun k hk ↦ hf k (Nat.lt_succ_of_lt hk)
    have hfm := hf m (Nat.lt_succ_self m)
    simp_rw [sum_range_succ]
    exact ⟨by rw [integral_add hint_m hfm, heq], hint_m.add hfm⟩

/-- **Finite Beta-integral Pochhammer identity**: for `0 < a` (`a : ℝ`) and `n : ℕ`,
`∑ k ∈ range (n + 1), C(n, k) * (a)_k / (1 + a + n)_k = (1 + a)_n / (1 + a / 2)_n`. -/
theorem sum_choose_mul_ascPochhammer_div_eq {a : ℝ} (ha : 0 < a) (n : ℕ) :
    ∑ k ∈ range (n + 1),
        (n.choose k : ℝ) * (ascPochhammer ℝ k).eval a /
          (ascPochhammer ℝ k).eval (1 + a + n) =
      (ascPochhammer ℝ n).eval (1 + a) / (ascPochhammer ℝ n).eval (1 + a / 2) := by
  let I : ℝ := ∫ t in Set.Ioo (0 : ℝ) 1, t ^ (a - 1) * (1 - t ^ 2) ^ n
  have ha_np : ∀ k : ℕ, a ≠ -(k : ℝ) := fun k _ ↦ by linarith [Nat.cast_nonneg (α := ℝ) k]
  have h1a_np : ∀ k : ℕ, 1 + a ≠ -(k : ℝ) := fun k _ ↦ by linarith [Nat.cast_nonneg (α := ℝ) k]
  have h1an_np : ∀ k : ℕ, 1 + a + (n : ℝ) ≠ -(k : ℝ) := fun k _ ↦ by
    linarith [Nat.cast_nonneg (α := ℝ) n, Nat.cast_nonneg (α := ℝ) k]
  have ha2_np : ∀ k : ℕ, 1 + a / 2 ≠ -(k : ℝ) := fun k _ ↦ by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hGa := (Real.Gamma_pos_of_pos ha).ne'; have hGa2 := (Real.Gamma_pos_of_pos (half_pos ha)).ne'
  have hGn1 : Real.Gamma ((n : ℝ) + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hp1a := ascPochhammer_eval_ne_zero (n := n) (c := 1 + a) fun j _ ↦ by
    linarith [Nat.cast_nonneg (α := ℝ) j]
  have hp1a2 := ascPochhammer_eval_ne_zero (n := n) (c := 1 + a / 2) fun j _ ↦ by
    linarith [Nat.cast_nonneg (α := ℝ) j]
  have hway1 : I = Real.Gamma ((n : ℝ) + 1) / (a * (ascPochhammer ℝ n).eval (1 + a)) *
      ∑ k ∈ range (n + 1),
        (n.choose k : ℝ) * (ascPochhammer ℝ k).eval a /
          (ascPochhammer ℝ k).eval (1 + a + n) := by
    have hcongr : Set.EqOn (fun t : ℝ ↦ t ^ (a - 1) * (1 - t ^ 2) ^ n)
        (fun t : ℝ ↦ ∑ k ∈ range (n + 1),
          (n.choose k : ℝ) * (t ^ (a + (k : ℝ) - 1) * (1 - t) ^ (((n : ℝ) + 1) - 1)))
        (Set.Ioo 0 1) := fun t ht ↦ by
      dsimp only
      have hbin : (1 + t) ^ n = ∑ k ∈ range (n + 1), (n.choose k : ℝ) * t ^ k := by
        simpa [add_comm, one_pow, mul_one, mul_comm] using add_pow t (1 : ℝ) n
      rw [show 1 - t ^ 2 = (1 - t) * (1 + t) by ring, mul_pow, hbin, mul_sum, mul_sum]
      refine sum_congr rfl fun k _ ↦ ?_
      rw [show a + (k : ℝ) - 1 = (a - 1) + (k : ℝ) by ring, Real.rpow_add ht.1, Real.rpow_natCast,
        add_sub_cancel_right, Real.rpow_natCast]; ring
    have hint : ∀ k < n + 1, IntegrableOn
        (fun t : ℝ ↦ (n.choose k : ℝ) * (t ^ (a + (k : ℝ) - 1) * (1 - t) ^ (((n : ℝ) + 1) - 1)))
        (Set.Ioo 0 1) := fun k _ ↦ by
      have h0 : IntegrableOn
          (fun t : ℝ ↦ t ^ (a + (k : ℝ) - 1) * (1 - t) ^ (((n : ℝ) + 1) - 1)) (Set.Ioo 0 1) :=
        TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff.mpr ⟨by positivity, by positivity⟩
      exact h0.const_mul _
    dsimp only [I]
    rw [setIntegral_congr_fun measurableSet_Ioo hcongr, (setIntegral_sum_range (n + 1) _ hint).1,
      mul_sum]
    refine sum_congr rfl fun k _ ↦ ?_
    have hp1ank := ascPochhammer_eval_ne_zero (n := k) (c := 1 + a + n) fun j _ ↦ by
      linarith [Nat.cast_nonneg (α := ℝ) n, Nat.cast_nonneg (α := ℝ) j]
    have hGk : Real.Gamma (a + k) = Real.Gamma a * (ascPochhammer ℝ k).eval a := by
      rw [(div_eq_iff hGa).mp (Real.Gamma_add_nat_div_Gamma_eq a ha_np)]; ring
    have hGden : Real.Gamma (a + (k : ℝ) + ((n : ℝ) + 1)) =
        a * Real.Gamma a * (ascPochhammer ℝ n).eval (1 + a) *
          (ascPochhammer ℝ k).eval (1 + a + n) := by
      have h1 := (div_eq_iff (Real.Gamma_pos_of_pos (by positivity : 0 < 1 + a)).ne').mp
        (Real.Gamma_add_nat_div_Gamma_eq (n := n) (1 + a) h1a_np)
      have h2 := (div_eq_iff (Real.Gamma_pos_of_pos (by positivity : 0 < 1 + a + (n : ℝ))).ne').mp
        (Real.Gamma_add_nat_div_Gamma_eq (n := k) (1 + a + n) h1an_np)
      rw [show a + (k : ℝ) + ((n : ℝ) + 1) = 1 + a + (n : ℝ) + (k : ℝ) by ring, h2, h1,
        show (1 : ℝ) + a = a + 1 by ring, Real.Gamma_add_one ha.ne']; ring
    rw [integral_const_mul, Real.betaIntegral_eq_gamma_div (by positivity) (by positivity), hGk,
      hGden]; field_simp [ha.ne', hGa, hp1a, hp1ank]
  have hway2 : 2 * I =
      2 * (Real.Gamma ((n : ℝ) + 1) / (a * (ascPochhammer ℝ n).eval (1 + a / 2))) := by
    have himg : (fun x : ℝ ↦ x ^ 2) '' Set.Ioo (0 : ℝ) 1 = Set.Ioo (0 : ℝ) 1 := by
      ext u; constructor
      · rintro ⟨t, ht, rfl⟩; exact ⟨sq_pos_of_pos ht.1, by nlinarith [ht.1, ht.2]⟩
      · intro hu
        exact ⟨√u, ⟨Real.sqrt_pos.mpr hu.1,
          by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt hu.1.le hu.2⟩, Real.sq_sqrt hu.1.le⟩
    have hsub := integral_image_eq_integral_abs_deriv_smul (s := Set.Ioo (0 : ℝ) 1)
      measurableSet_Ioo (f' := fun t : ℝ ↦ ((2 : ℕ) : ℝ) * t ^ (2 - 1))
      (fun t _ ↦ (hasDerivAt_pow 2 t).hasDerivWithinAt)
      (fun x hx y hy hxy ↦ (sq_eq_sq₀ hx.1.le hy.1.le).mp hxy)
      (fun u : ℝ ↦ u ^ (a / 2 - 1) * (1 - u) ^ (((n : ℝ) + 1) - 1))
    have hrhs_eq : Set.EqOn
        (fun t : ℝ ↦ |((2 : ℕ) : ℝ) * t ^ (2 - 1)| •
          ((t ^ 2) ^ (a / 2 - 1) * (1 - t ^ 2) ^ (((n : ℝ) + 1) - 1)))
        (fun t : ℝ ↦ 2 * (t ^ (a - 1) * (1 - t ^ 2) ^ n)) (Set.Ioo 0 1) := fun t ht ↦ by
      have ht0 : 0 < t := ht.1
      have ht2 : (t ^ 2) ^ (a / 2 - 1) = t ^ (a - 2) := by
        rw [← Real.rpow_natCast t 2, Nat.cast_ofNat, ← Real.rpow_mul ht0.le]; congr 1; ring
      have ht1 : t * t ^ (a - 2) = t ^ (a - 1) := by
        rw [show a - 1 = 1 + (a - 2) by ring, Real.rpow_add ht0, Real.rpow_one]
      dsimp only; rw [Nat.cast_ofNat, pow_one, smul_eq_mul, abs_of_pos (by positivity),
        add_sub_cancel_right, Real.rpow_natCast, ht2]
      linear_combination 2 * (1 - t ^ 2) ^ n * ht1
    rw [himg, setIntegral_congr_fun measurableSet_Ioo hrhs_eq, integral_const_mul,
      Real.betaIntegral_eq_gamma_div (half_pos ha) (by positivity)] at hsub
    have hGden2 : Real.Gamma (a / 2 + ((n : ℝ) + 1)) =
        (a / 2) * Real.Gamma (a / 2) * (ascPochhammer ℝ n).eval (1 + a / 2) := by
      have h1 := (div_eq_iff (Real.Gamma_pos_of_pos (by positivity : 0 < 1 + a / 2)).ne').mp
        (Real.Gamma_add_nat_div_Gamma_eq (n := n) (1 + a / 2) ha2_np)
      rw [show a / 2 + ((n : ℝ) + 1) = 1 + a / 2 + (n : ℝ) by ring, h1,
        show (1 : ℝ) + a / 2 = a / 2 + 1 by ring, Real.Gamma_add_one (half_pos ha).ne']; ring
    rw [← hsub, hGden2]; field_simp [ha.ne', hGa2]
  have hI2 : I = Real.Gamma ((n : ℝ) + 1) / (a * (ascPochhammer ℝ n).eval (1 + a / 2)) := by
    linarith
  apply mul_left_cancel₀ (div_ne_zero hGn1 (mul_ne_zero ha.ne' hp1a))
  rw [← hway1, hI2]; field_simp [ha.ne', hp1a, hp1a2]

end Hypergeometric

namespace Complex

private def dixonRegTerm (a b c : ℂ) (n : ℕ) : ℂ :=
  (ascPochhammer ℂ n).eval a * (ascPochhammer ℂ n).eval b * (ascPochhammer ℂ n).eval c /
    (n ! : ℂ) * (1 / Gamma (1 + a - b + n)) * (1 / Gamma (1 + a - c + n))

private def dixonRegRhs (a b c : ℂ) : ℂ :=
  ↑(√Real.pi) / (2 : ℂ) ^ a * Gamma (1 + a / 2 - b - c) *
    (1 / Gamma ((1 + a) / 2)) * (1 / Gamma (1 + a / 2 - b)) *
    (1 / Gamma (1 + a / 2 - c)) * (1 / Gamma (1 + a - b - c))

private lemma ennreal_tsum_range_add_sub (H : ℕ → ℕ → ℝ≥0∞) :
    (∑' n : ℕ, ∑ k ∈ range (n + 1), H k (n - k)) = ∑' k : ℕ, ∑' m : ℕ, H k m := by
  let J : ℕ → ℕ → ℝ≥0∞ := fun n k ↦ if k ≤ n then H k (n - k) else 0
  have hrow : ∀ n : ℕ, (∑ k ∈ range (n + 1), H k (n - k)) = ∑' k : ℕ, J n k := fun n ↦ by
    rw [tsum_eq_sum (s := range (n + 1)) fun k hk ↦ by
      dsimp only [J]; rw [mem_range, not_lt] at hk; exact ite_eq_right_iff.mpr fun hle ↦ (by omega)]
    exact sum_congr rfl fun k hk ↦
      (ite_eq_left_iff.mpr fun hnot ↦ (hnot (Nat.lt_succ_iff.mp (mem_range.mp hk))).elim).symm
  have hcol : ∀ k : ℕ, (∑' n : ℕ, J n k) = ∑' m : ℕ, H k m := fun k ↦ by
    have hinj : Function.Injective (fun m : ℕ ↦ k + m) := fun _ _ h ↦ Nat.add_left_cancel h
    rw [← hinj.tsum_eq fun n hn ↦ by
      have hkn : k ≤ n := by
        by_contra hnot
        exact hn (by dsimp only [J]; exact ite_eq_right_iff.mpr fun h ↦ (hnot h).elim)
      exact ⟨n - k, Nat.add_sub_of_le hkn⟩]
    exact tsum_congr fun m ↦ by
      dsimp only [J]
      rw [ite_eq_left_iff.mpr fun hnot ↦ (hnot (Nat.le_add_right k m)).elim,
        Nat.add_sub_cancel_left]
  simp_rw [hrow]; rw [tsum_comm]; simp_rw [hcol]

private lemma ascPochhammer_real_pos {x : ℝ} (hx : 0 < x) (n : ℕ) :
    0 < (ascPochhammer ℝ n).eval x := by
  induction n with
  | zero => simp
  | succ n ih => rw [ascPochhammer_succ_eval]; positivity

private lemma hasSum_gauss_ascPochhammer_real {b c γ : ℝ}
    (hb : 0 < b) (hc : 0 < c) (hbc : b + c < γ) :
    HasSum (fun m : ℕ ↦ (ascPochhammer ℝ m).eval b * (ascPochhammer ℝ m).eval c /
        ((m ! : ℝ) * (ascPochhammer ℝ m).eval γ))
      (Real.Gamma γ * Real.Gamma (γ - b - c) / (Real.Gamma (γ - b) * Real.Gamma (γ - c))) := by
  have hγ : 0 < γ := by linarith
  have hb_np : ∀ k : ℕ, b ≠ -(k : ℝ) := fun k _ ↦ by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hc_np : ∀ k : ℕ, c ≠ -(k : ℝ) := fun k _ ↦ by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hγ_np : ∀ k : ℕ, γ ≠ -(k : ℝ) := fun k _ ↦ by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hGb := (Real.Gamma_pos_of_pos hb).ne'; have hGc := (Real.Gamma_pos_of_pos hc).ne'
  have hGγ := (Real.Gamma_pos_of_pos hγ).ne'
  have hg := (Real.hasSum_gaussHypergeom_one hb hc hbc).mul_left
    (Real.Gamma γ / (Real.Gamma b * Real.Gamma c))
  have hval : Real.Gamma γ / (Real.Gamma b * Real.Gamma c) *
      (Real.Gamma b * Real.Gamma c * Real.Gamma (γ - b - c) /
        (Real.Gamma (γ - b) * Real.Gamma (γ - c))) =
      Real.Gamma γ * Real.Gamma (γ - b - c) / (Real.Gamma (γ - b) * Real.Gamma (γ - c)) := by
    field_simp [hGb, hGc]
  rw [hval] at hg
  refine hg.congr_fun fun m ↦ ?_
  have hGγm : Real.Gamma (γ + m) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hfac : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
  rw [← Real.Gamma_add_nat_div_Gamma_eq b hb_np, ← Real.Gamma_add_nat_div_Gamma_eq c hc_np,
    ← Real.Gamma_add_nat_div_Gamma_eq γ hγ_np]
  field_simp [hGb, hGc, hGγ, hGγm, hfac]

private def dixonRealDoubleTerm (a b c : ℝ) (k m : ℕ) : ℝ :=
  ((ascPochhammer ℝ k).eval a * (ascPochhammer ℝ k).eval b * (ascPochhammer ℝ k).eval c /
    ((k ! : ℝ) * (ascPochhammer ℝ (2 * k)).eval (1 + a))) *
  ((ascPochhammer ℝ m).eval (b + k) * (ascPochhammer ℝ m).eval (c + k) /
    ((m ! : ℝ) * (ascPochhammer ℝ m).eval (1 + a + 2 * (k : ℝ))))

private lemma dixonRealDoubleTerm_diag {a b c : ℝ} (ha : 0 < a) (n k : ℕ)
    (hk : k ∈ range (n + 1)) :
    dixonRealDoubleTerm a b c k (n - k) =
      ((ascPochhammer ℝ n).eval b * (ascPochhammer ℝ n).eval c /
        ((n ! : ℝ) * (ascPochhammer ℝ n).eval (1 + a))) *
      ((n.choose k : ℝ) * (ascPochhammer ℝ k).eval a /
        (ascPochhammer ℝ k).eval (1 + a + n)) := by
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
  have hchoose : (n.choose k : ℝ) * (k ! : ℝ) * ((n - k)! : ℝ) = (n ! : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn
  have hb_sp : (ascPochhammer ℝ n).eval b =
      (ascPochhammer ℝ k).eval b * (ascPochhammer ℝ (n - k)).eval (b + k) := by
    conv_lhs => rw [← Nat.add_sub_of_le hkn, TauCeti.ascPochhammer_add_eval]
  have hc_sp : (ascPochhammer ℝ n).eval c =
      (ascPochhammer ℝ k).eval c * (ascPochhammer ℝ (n - k)).eval (c + k) := by
    conv_lhs => rw [← Nat.add_sub_of_le hkn, TauCeti.ascPochhammer_add_eval]
  have ha_sp : (ascPochhammer ℝ n).eval (1 + a) * (ascPochhammer ℝ k).eval (1 + a + n) =
      (ascPochhammer ℝ (2 * k)).eval (1 + a) *
        (ascPochhammer ℝ (n - k)).eval (1 + a + 2 * (k : ℝ)) := by
    rw [show 1 + a + (n : ℝ) = (1 + a) + n by ring,
      ← TauCeti.ascPochhammer_add_eval (1 + a) n k,
      show n + k = 2 * k + (n - k) by omega,
      TauCeti.ascPochhammer_add_eval (1 + a) (2 * k) (n - k),
      Nat.cast_mul, Nat.cast_ofNat, add_assoc]
  have hk_ne : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  have hmk_ne : ((n - k)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (n - k).factorial_ne_zero
  have hch_ne : (n.choose k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hkn).ne'
  have hp3 := (ascPochhammer_real_pos (by positivity : 0 < 1 + a) n).ne'
  have hp4 := (ascPochhammer_real_pos (by positivity : 0 < 1 + a + (n : ℝ)) k).ne'
  dsimp only [dixonRealDoubleTerm]
  rw [div_mul_div_comm,
    show ((k ! : ℝ) * (ascPochhammer ℝ (2 * k)).eval (1 + a)) *
      (((n - k)! : ℝ) * (ascPochhammer ℝ (n - k)).eval (1 + a + 2 * (k : ℝ))) =
      ((k ! : ℝ) * ((n - k)! : ℝ)) * ((ascPochhammer ℝ (2 * k)).eval (1 + a) *
        (ascPochhammer ℝ (n - k)).eval (1 + a + 2 * (k : ℝ))) by ring,
    ← ha_sp, hb_sp, hc_sp, ← hchoose]
  field_simp [hk_ne, hmk_ne, hch_ne, hp3, hp4]

private lemma hasSum_dixonRegTerm_of_real_pos {a b c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hbc : b + c < 1 + a / 2) :
    HasSum (dixonRegTerm (a : ℂ) (b : ℂ) (c : ℂ)) (dixonRegRhs (a : ℂ) (b : ℂ) (c : ℂ)) := by
  have habc1 : 0 < 1 + a - b - c := by linarith
  have hab2 : 0 < 1 + a / 2 - b := by linarith
  have hac2 : 0 < 1 + a / 2 - c := by linarith
  have habc2 : 0 < 1 + a / 2 - b - c := by linarith
  let H : ℕ → ℕ → ℝ := dixonRealDoubleTerm a b c
  let f : ℕ → ℝ := fun k ↦
    (ascPochhammer ℝ k).eval a * (ascPochhammer ℝ k).eval b * (ascPochhammer ℝ k).eval c /
      (k ! : ℝ) * (1 / Real.Gamma (1 + a - b + k)) * (1 / Real.Gamma (1 + a - c + k))
  let S : ℝ :=
    √Real.pi / (2 : ℝ) ^ a * Real.Gamma (1 + a / 2 - b - c) *
      (1 / Real.Gamma ((1 + a) / 2)) * (1 / Real.Gamma (1 + a / 2 - b)) *
      (1 / Real.Gamma (1 + a / 2 - c)) * (1 / Real.Gamma (1 + a - b - c))
  have hH_nn : ∀ k m : ℕ, 0 ≤ H k m := fun k m ↦
    mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg (ascPochhammer_real_pos ha k).le
      (ascPochhammer_real_pos hb k).le) (ascPochhammer_real_pos hc k).le)
      (mul_nonneg (Nat.cast_nonneg _) (ascPochhammer_real_pos (by positivity) _).le))
      (div_nonneg (mul_nonneg (ascPochhammer_real_pos (by positivity) m).le
        (ascPochhammer_real_pos (by positivity) m).le)
        (mul_nonneg (Nat.cast_nonneg _) (ascPochhammer_real_pos (by positivity) m).le))
  have hf_nn : ∀ k : ℕ, 0 ≤ f k := fun k ↦
    mul_nonneg (mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg
      (ascPochhammer_real_pos ha k).le (ascPochhammer_real_pos hb k).le)
      (ascPochhammer_real_pos hc k).le) (Nat.cast_nonneg _))
      (one_div_nonneg.mpr (Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) k])).le))
      (one_div_nonneg.mpr (Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) k])).le)
  have houter_row : ∀ n : ℕ, ∑ k ∈ range (n + 1), H k (n - k) =
      (ascPochhammer ℝ n).eval b * (ascPochhammer ℝ n).eval c /
        ((n ! : ℝ) * (ascPochhammer ℝ n).eval (1 + a / 2)) := fun n ↦ by
    rw [sum_congr rfl (dixonRealDoubleTerm_diag ha n), ← mul_sum,
      Hypergeometric.sum_choose_mul_ascPochhammer_div_eq ha n]
    have hp1a := (ascPochhammer_real_pos (by positivity : 0 < 1 + a) n).ne'
    have hp1a2 := (ascPochhammer_real_pos (by positivity : 0 < 1 + a / 2) n).ne'
    field_simp [hp1a, hp1a2, (Nat.cast_ne_zero.mpr n.factorial_ne_zero : (n ! : ℝ) ≠ 0)]
  have hinner_col : ∀ k : ℕ, (∑' m : ℕ, ENNReal.ofReal (H k m)) =
      ENNReal.ofReal (Real.Gamma (1 + a) * Real.Gamma (1 + a - b - c) * f k) := fun k ↦ by
    have hc0_nn : 0 ≤ (ascPochhammer ℝ k).eval a * (ascPochhammer ℝ k).eval b *
        (ascPochhammer ℝ k).eval c / ((k ! : ℝ) * (ascPochhammer ℝ (2 * k)).eval (1 + a)) :=
      div_nonneg (mul_nonneg (mul_nonneg (ascPochhammer_real_pos ha k).le
        (ascPochhammer_real_pos hb k).le) (ascPochhammer_real_pos hc k).le)
        (mul_nonneg (Nat.cast_nonneg _) (ascPochhammer_real_pos (by positivity) _).le)
    have hg_k := hasSum_gauss_ascPochhammer_real (b := b + k) (c := c + k)
      (γ := 1 + a + 2 * (k : ℝ)) (by positivity) (by positivity) (by linarith)
    have hg_nn : ∀ m : ℕ, 0 ≤ (ascPochhammer ℝ m).eval (b + k) * (ascPochhammer ℝ m).eval (c + k) /
        ((m ! : ℝ) * (ascPochhammer ℝ m).eval (1 + a + 2 * (k : ℝ))) := fun m ↦
      div_nonneg (mul_nonneg (ascPochhammer_real_pos (by positivity) m).le
        (ascPochhammer_real_pos (by positivity) m).le)
        (mul_nonneg (Nat.cast_nonneg _) (ascPochhammer_real_pos (by positivity) m).le)
    have hsplit : ∀ m : ℕ, ENNReal.ofReal (H k m) =
        ENNReal.ofReal ((ascPochhammer ℝ k).eval a * (ascPochhammer ℝ k).eval b *
          (ascPochhammer ℝ k).eval c / ((k ! : ℝ) * (ascPochhammer ℝ (2 * k)).eval (1 + a))) *
        ENNReal.ofReal ((ascPochhammer ℝ m).eval (b + k) * (ascPochhammer ℝ m).eval (c + k) /
          ((m ! : ℝ) * (ascPochhammer ℝ m).eval (1 + a + 2 * (k : ℝ)))) := fun _ ↦
      ENNReal.ofReal_mul hc0_nn
    simp_rw [hsplit, ENNReal.tsum_mul_left, ← ENNReal.ofReal_tsum_of_nonneg hg_nn hg_k.summable,
      hg_k.tsum_eq, ← ENNReal.ofReal_mul hc0_nn]
    congr 1
    have h1a_np : ∀ j : ℕ, 1 + a ≠ -(j : ℝ) := fun j _ ↦ by linarith [Nat.cast_nonneg (α := ℝ) j]
    have hG1a := (Real.Gamma_pos_of_pos (by positivity : 0 < 1 + a)).ne'
    have hG2k : Real.Gamma (1 + a + 2 * (k : ℝ)) =
        Real.Gamma (1 + a) * (ascPochhammer ℝ (2 * k)).eval (1 + a) := by
      have h1 := (div_eq_iff hG1a).mp (Real.Gamma_add_nat_div_Gamma_eq (n := 2 * k) (1 + a) h1a_np)
      rw [Nat.cast_mul, Nat.cast_ofNat] at h1; linarith
    have hp2k := (ascPochhammer_real_pos (by positivity : 0 < 1 + a) (2 * k)).ne'
    have hk_ne : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
    have hGabk := (Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) k] :
      0 < 1 + a - b + (k : ℝ))).ne'
    have hgack := (Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) k] :
      0 < 1 + a - c + (k : ℝ))).ne'
    rw [show 1 + a + 2 * (k : ℝ) - (b + (k : ℝ)) - (c + (k : ℝ)) = 1 + a - b - c by ring,
      show 1 + a + 2 * (k : ℝ) - (b + (k : ℝ)) = 1 + a - b + (k : ℝ) by ring,
      show 1 + a + 2 * (k : ℝ) - (c + (k : ℝ)) = 1 + a - c + (k : ℝ) by ring, hG2k]
    dsimp only [f]; field_simp [hp2k, hk_ne, hGabk, hgack]
  have hg_outer := hasSum_gauss_ascPochhammer_real hb hc hbc
  have hg_outer_nn : ∀ n : ℕ, 0 ≤ (ascPochhammer ℝ n).eval b * (ascPochhammer ℝ n).eval c /
      ((n ! : ℝ) * (ascPochhammer ℝ n).eval (1 + a / 2)) := fun n ↦
    div_nonneg (mul_nonneg (ascPochhammer_real_pos hb n).le (ascPochhammer_real_pos hc n).le)
      (mul_nonneg (Nat.cast_nonneg _) (ascPochhammer_real_pos (by positivity) n).le)
  have hprod_pos : 0 < Real.Gamma (1 + a) * Real.Gamma (1 + a - b - c) :=
    mul_pos (Real.Gamma_pos_of_pos (by positivity)) (Real.Gamma_pos_of_pos habc1)
  let L : ℝ := Real.Gamma (1 + a / 2) * Real.Gamma (1 + a / 2 - b - c) /
    (Real.Gamma (1 + a / 2 - b) * Real.Gamma (1 + a / 2 - c))
  have hL_nn : 0 ≤ L := div_nonneg
    (mul_nonneg (Real.Gamma_pos_of_pos (by positivity)).le (Real.Gamma_pos_of_pos habc2).le)
    (mul_nonneg (Real.Gamma_pos_of_pos hab2).le (Real.Gamma_pos_of_pos hac2).le)
  have htsum_enn : (∑' k : ℕ, ENNReal.ofReal (Real.Gamma (1 + a) * Real.Gamma (1 + a - b - c) *
      f k)) = ENNReal.ofReal L := by
    calc _ = ∑' k : ℕ, ∑' m : ℕ, ENNReal.ofReal (H k m) := tsum_congr fun k ↦ (hinner_col k).symm
      _ = ∑' n : ℕ, ∑ k ∈ range (n + 1), ENNReal.ofReal (H k (n - k)) :=
          (ennreal_tsum_range_add_sub fun k m ↦ ENNReal.ofReal (H k m)).symm
      _ = ∑' n : ℕ, ENNReal.ofReal ((ascPochhammer ℝ n).eval b * (ascPochhammer ℝ n).eval c /
            ((n ! : ℝ) * (ascPochhammer ℝ n).eval (1 + a / 2))) := tsum_congr fun n ↦ by
          rw [← ENNReal.ofReal_sum_of_nonneg fun k _ ↦ hH_nn k (n - k), houter_row n]
      _ = ENNReal.ofReal L := by
          rw [← ENNReal.ofReal_tsum_of_nonneg hg_outer_nn hg_outer.summable, hg_outer.tsum_eq]
  have hf_sum_prod : Summable (fun k ↦ Real.Gamma (1 + a) * Real.Gamma (1 + a - b - c) * f k) :=
    summable_of_sum_le (c := L) (fun k ↦ mul_nonneg hprod_pos.le (hf_nn k)) fun s ↦ by
      rw [← ENNReal.ofReal_le_ofReal_iff hL_nn,
        ENNReal.ofReal_sum_of_nonneg fun k _ ↦ mul_nonneg hprod_pos.le (hf_nn k), ← htsum_enn]
      exact sum_le_tsum s
  have hf_summable : Summable f :=
    (hf_sum_prod.mul_left (Real.Gamma (1 + a) * Real.Gamma (1 + a - b - c))⁻¹).congr fun k ↦
      inv_mul_cancel_left₀ hprod_pos.ne' (f k)
  have htsum_prod : (∑' k : ℕ, Real.Gamma (1 + a) * Real.Gamma (1 + a - b - c) * f k) = L := by
    rwa [← ENNReal.ofReal_eq_ofReal_iff (tsum_nonneg fun k ↦ mul_nonneg hprod_pos.le (hf_nn k))
      hL_nn, ENNReal.ofReal_tsum_of_nonneg (fun k ↦ mul_nonneg hprod_pos.le (hf_nn k)) hf_sum_prod]
  have hdup := Real.Gamma_mul_Gamma_add_half ((1 + a) / 2)
  rw [show (1 + a) / 2 + (1 / 2 : ℝ) = 1 + a / 2 by ring, show 2 * ((1 + a) / 2) = 1 + a by ring,
    show 1 - (1 + a) = -a by ring, Real.rpow_neg zero_le_two] at hdup
  have hS_eq : Real.Gamma (1 + a) * Real.Gamma (1 + a - b - c) * S = L := by
    have hG1a2_half := (Real.Gamma_pos_of_pos (by positivity : 0 < (1 + a) / 2)).ne'
    have hdup' : Real.Gamma (1 + a) * (√Real.pi / (2 : ℝ) ^ a) *
        (Real.Gamma ((1 + a) / 2))⁻¹ = Real.Gamma (1 + a / 2) :=
      mul_right_cancel₀ hG1a2_half (by
        rw [div_eq_mul_inv, mul_assoc _ _ (Real.Gamma _), inv_mul_cancel₀ hG1a2_half, mul_one,
          mul_comm (Real.Gamma (1 + a / 2)), hdup]; ring)
    dsimp only [S, L]
    rw [show Real.Gamma (1 + a) * Real.Gamma (1 + a - b - c) *
        (√Real.pi / (2 : ℝ) ^ a * Real.Gamma (1 + a / 2 - b - c) *
          (1 / Real.Gamma ((1 + a) / 2)) * (1 / Real.Gamma (1 + a / 2 - b)) *
          (1 / Real.Gamma (1 + a / 2 - c)) * (1 / Real.Gamma (1 + a - b - c))) =
        (Real.Gamma (1 + a) * (√Real.pi / (2 : ℝ) ^ a) * (Real.Gamma ((1 + a) / 2))⁻¹) *
          (Real.Gamma (1 + a - b - c) * (Real.Gamma (1 + a - b - c))⁻¹) *
          Real.Gamma (1 + a / 2 - b - c) * (Real.Gamma (1 + a / 2 - b))⁻¹ *
          (Real.Gamma (1 + a / 2 - c))⁻¹ by simp only [one_div]; ring,
      hdup', mul_inv_cancel₀ (Real.Gamma_pos_of_pos habc1).ne', mul_one]
    simp only [div_eq_mul_inv, mul_inv]; ring
  have htsum_f : (∑' k : ℕ, f k) = S :=
    mul_left_cancel₀ hprod_pos.ne' (by rw [← tsum_mul_left, htsum_prod, hS_eq])
  have hpoch_cast : ∀ (x : ℝ) (k : ℕ),
      (((ascPochhammer ℝ k).eval x : ℝ) : ℂ) = (ascPochhammer ℂ k).eval (x : ℂ) := fun x k ↦ by
    induction k with
    | zero => simp
    | succ k ih => rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval]; push_cast; rw [ih]
  refine ((ofRealCLM.hasSum (htsum_f ▸ hf_summable.hasSum)).congr_fun fun k ↦ ?_).trans_eq ?_
  · simp only [ofRealCLM_apply, f, ofReal_mul, ofReal_div, ofReal_one, ofReal_natCast,
      hpoch_cast, ← Gamma_ofReal, dixonRegTerm]; push_cast; rfl
  · simp only [ofRealCLM_apply, S, ofReal_mul, ofReal_div, ofReal_one, ← Gamma_ofReal,
      ofReal_cpow zero_le_two, dixonRegRhs]; push_cast; rfl

private lemma abs_log_norm_Gamma_add_nat_sub_le (R : ℝ) (hR : 1 ≤ R) :
    ∃ C : ℝ, ∀ w : ℂ, ‖w‖ ≤ R → ∀ n : ℕ, 2 * R ≤ (n : ℝ) →
      |Real.log ‖Gamma (w + n)‖ -
        (((n : ℝ) + w.re - 1 / 2) * Real.log (n : ℝ) - (n : ℝ) +
          Real.log (2 * Real.pi) / 2)| ≤ C := by
  refine ⟨2 + 2 * R + (R + 1 / 2) + R * (Real.pi / 2) + R, fun w hw n hn ↦ ?_⟩
  have hn_pos : (0 : ℝ) < n := by linarith
  have hwre : |w.re| ≤ R := (abs_re_le_norm w).trans hw
  have hwim : |w.im| ≤ R := (abs_im_le_norm w).trans hw
  have hs_re : (n : ℝ) / 2 ≤ (w + n).re := by
    rw [add_re, natCast_re]; linarith [(abs_le.mp hwre).1]
  have hs_ne : w + n ≠ 0 := fun h0 ↦ by
    have h0re := congrArg Complex.re h0; rw [zero_re] at h0re; linarith
  have hs_norm_pos : 0 < ‖w + n‖ := norm_pos_iff.mpr hs_ne
  have hs_norm_lo : (n : ℝ) / 2 ≤ ‖w + n‖ := hs_re.trans (re_le_norm _)
  have hnorm_sub : |‖w + n‖ - (n : ℝ)| ≤ R := by
    rw [abs_le]
    have h1 := norm_add_le w (n : ℂ); rw [Complex.norm_natCast] at h1
    have h2 := norm_sub_le (w + n) w; rw [add_sub_cancel_left, Complex.norm_natCast] at h2
    exact ⟨by linarith, by linarith⟩
  have hs_arg : |(w + n).arg| ≤ Real.pi / 2 := abs_arg_le_pi_div_two_iff.mpr (by linarith)
  have hst2 : |Real.log ‖Gamma (w + n)‖ -
      (((w + n).re - 1 / 2) * Real.log ‖w + n‖ - (w + n).im * (w + n).arg - (w + n).re +
        Real.log (2 * Real.pi) / 2)| ≤ 2 := by
    have hst := TauCeti.abs_log_norm_Gamma_sub_stirling_lt (δ := Real.pi / 2) (by positivity)
      (by simpa [show Real.pi - Real.pi / 2 = Real.pi / 2 by ring] using hs_arg) hs_ne
    refine hst.le.trans ?_
    rw [show Real.pi / 2 / 2 = Real.pi / 4 by ring, Real.sin_pi_div_four, div_pow,
      Real.sq_sqrt zero_le_two, div_le_iff₀ (by positivity)]
    linarith
  have hupper : Real.log ‖w + n‖ - Real.log (n : ℝ) ≤ R / (n : ℝ) := by
    rw [← Real.log_div hs_norm_pos.ne' hn_pos.ne']
    refine (Real.log_le_sub_one_of_pos (div_pos hs_norm_pos hn_pos)).trans ?_
    rw [show ‖w + n‖ / (n : ℝ) - 1 = (‖w + n‖ - (n : ℝ)) / (n : ℝ) by field_simp [hn_pos.ne']]
    exact div_le_div_of_nonneg_right (abs_le.mp hnorm_sub).2 hn_pos.le
  have hlower : -(2 * R / (n : ℝ)) ≤ Real.log ‖w + n‖ - Real.log (n : ℝ) := by
    have hinv := Real.log_le_sub_one_of_pos (div_pos hn_pos hs_norm_pos)
    rw [Real.log_div hn_pos.ne' hs_norm_pos.ne',
      show (n : ℝ) / ‖w + n‖ - 1 = ((n : ℝ) - ‖w + n‖) / ‖w + n‖ by
        field_simp [hs_norm_pos.ne']] at hinv
    have h2 : ((n : ℝ) - ‖w + n‖) / ‖w + n‖ ≤ 2 * R / (n : ℝ) :=
      (div_le_div_of_nonneg_right (by linarith [(abs_le.mp hnorm_sub).1]) (norm_nonneg _)).trans
        ((div_le_div_of_nonneg_left (by linarith : 0 ≤ R) (by positivity) hs_norm_lo).trans_eq
          (by field_simp [hn_pos.ne']))
    linarith
  have hlog_abs : |Real.log ‖w + n‖ - Real.log (n : ℝ)| ≤ 2 * R / (n : ℝ) :=
    abs_le.mpr ⟨hlower, hupper.trans (div_le_div_of_nonneg_right (by linarith) hn_pos.le)⟩
  have hlog_diff : |Real.log ‖w + n‖ - Real.log (n : ℝ)| ≤ 1 :=
    hlog_abs.trans ((div_le_one hn_pos).mpr hn)
  have hn_log : |(n : ℝ) * (Real.log ‖w + n‖ - Real.log (n : ℝ))| ≤ 2 * R := by
    rw [abs_mul, abs_of_pos hn_pos]
    exact (mul_le_mul_of_nonneg_left hlog_abs hn_pos.le).trans_eq (mul_div_cancel₀ _ hn_pos.ne')
  have hw_log : |(w.re - 1 / 2) * (Real.log ‖w + n‖ - Real.log (n : ℝ))| ≤ R + 1 / 2 := by
    rw [abs_mul]
    have h1 : |w.re - 1 / 2| ≤ R + 1 / 2 :=
      (abs_sub _ _).trans (by rw [abs_of_pos (by positivity : (0 : ℝ) < 1 / 2)]; linarith)
    exact (mul_le_mul h1 hlog_diff (abs_nonneg _) (by linarith)).trans_eq (mul_one _)
  have him_arg : |w.im * (w + n).arg| ≤ R * (Real.pi / 2) := by
    rw [abs_mul]; exact mul_le_mul hwim hs_arg (abs_nonneg _) (by linarith)
  set A := Real.log ‖Gamma (w + n)‖ -
    (((w + n).re - 1 / 2) * Real.log ‖w + n‖ - (w + n).im * (w + n).arg - (w + n).re +
      Real.log (2 * Real.pi) / 2)
  set B := (n : ℝ) * (Real.log ‖w + n‖ - Real.log (n : ℝ))
  set D := (w.re - 1 / 2) * (Real.log ‖w + n‖ - Real.log (n : ℝ))
  set E := w.im * (w + n).arg
  rw [show Real.log ‖Gamma (w + n)‖ -
      (((n : ℝ) + w.re - 1 / 2) * Real.log (n : ℝ) - (n : ℝ) + Real.log (2 * Real.pi) / 2) =
      (((A + B) + D) - E) - w.re by
    simp only [A, B, D, E, add_re, add_im, natCast_re, natCast_im, add_zero]; ring]
  have h1 := abs_sub (((A + B) + D) - E) w.re; have h2 := abs_sub ((A + B) + D) E
  have h3 := abs_add_le (A + B) D; have h4 := abs_add_le A B
  linarith

private lemma differentiable_ascPochhammer_eval_comp {f : ℂ → ℂ} (hf : Differentiable ℂ f) :
    ∀ n : ℕ, Differentiable ℂ (fun z ↦ (ascPochhammer ℂ n).eval (f z))
  | 0 => by simp [differentiable_const]
  | n + 1 => by
    simp_rw [ascPochhammer_succ_eval]
    exact (differentiable_ascPochhammer_eval_comp hf n).mul (hf.add (differentiable_const _))

private lemma exists_norm_ascPochhammer_le_norm_Gamma {R : ℝ} (hR : 1 ≤ R) :
    ∃ K > 0, ∀ w : ℂ, ‖w‖ ≤ R → ∀ n : ℕ, ⌈2 * R⌉₊ ≤ n →
      ‖(ascPochhammer ℂ n).eval w‖ ≤ K * ‖Gamma (w + n)‖ := by
  let m : ℕ := ⌈2 * R⌉₊
  let ψ : ℂ → ℂ := fun w ↦ (ascPochhammer ℂ m).eval w * (Gamma (w + m))⁻¹
  have hcont : Continuous ψ :=
    (differentiable_ascPochhammer_eval_comp differentiable_id m).continuous.mul
      (differentiable_one_div_Gamma.continuous.comp (continuous_id.add continuous_const))
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : ℂ) R).exists_bound_of_continuousOn hcont.continuousOn
  refine ⟨max B 1, lt_of_lt_of_le zero_lt_one (le_max_right B 1), fun w hw n hmn ↦ ?_⟩
  have hwm_pos : 0 < (w + m).re := by
    rw [add_re, natCast_re]
    linarith [(abs_le.mp ((abs_re_le_norm w).trans hw)).1, (Nat.le_ceil (2 * R) : 2 * R ≤ (m : ℝ))]
  have hwm_np : ∀ k : ℕ, w + (m : ℂ) ≠ -(k : ℂ) := fun k hk ↦ by
    have hre := congrArg Complex.re hk; rw [neg_re, natCast_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have hsplit : (ascPochhammer ℂ n).eval w = ψ w * Gamma (w + n) := by
    conv_lhs => rw [← Nat.add_sub_of_le hmn, TauCeti.ascPochhammer_add_eval]
    rw [← Gamma_add_nat_div_Gamma_eq (w + m) hwm_np,
      show w + (m : ℂ) + ((n - m : ℕ) : ℂ) = w + (n : ℂ) by
        rw [add_assoc, ← Nat.cast_add, Nat.add_sub_of_le hmn]]
    dsimp only [ψ, m]; field_simp [Gamma_ne_zero hwm_np]
  rw [hsplit, norm_mul]
  exact mul_le_mul_of_nonneg_right
    ((hB w (by rwa [Metric.mem_closedBall, dist_zero_right])).trans (le_max_left B 1))
    (norm_nonneg _)

private lemma norm_dixonRegTerm_bound {R : ℝ} (hR : 1 ≤ R) (δ : ℝ) :
    ∃ M > 0, ∃ N : ℕ, ∀ a b c : ℂ,
      ‖a‖ ≤ R → ‖b‖ ≤ R → ‖c‖ ≤ R →
      -2 + δ ≤ (a - 2 * b - 2 * c).re →
      ∀ n : ℕ, N ≤ n → ‖dixonRegTerm a b c n‖ ≤ M * (n : ℝ) ^ (-(1 + δ)) := by
  let R' : ℝ := 2 * R + 1
  have hR' : 1 ≤ R' := by change 1 ≤ 2 * R + 1; linarith
  obtain ⟨K, _, hK_bound⟩ := exists_norm_ascPochhammer_le_norm_Gamma hR
  obtain ⟨C, hC⟩ := abs_log_norm_Gamma_add_nat_sub_le R' hR'
  refine ⟨K ^ 3 * Real.exp (6 * C), by positivity, ⌈2 * R'⌉₊ + 1, fun a b c ha hb hc hre n hn ↦ ?_⟩
  have hn_ge' : 2 * R' ≤ (n : ℝ) := by
    have h1 : (⌈2 * R'⌉₊ : ℝ) + 1 ≤ n := by exact_mod_cast hn
    linarith [Nat.le_ceil (2 * R')]
  have hn_pos : (0 : ℝ) < n := by linarith
  have hm_le : ⌈2 * R⌉₊ ≤ n := by
    have hle : 2 * R ≤ 2 * R' := by change 2 * R ≤ 2 * (2 * R + 1); linarith
    exact (Nat.ceil_mono hle).trans (Nat.le_of_succ_le hn)
  have ha' : ‖a‖ ≤ R' := ha.trans (by change R ≤ 2 * R + 1; linarith)
  have hb' : ‖b‖ ≤ R' := hb.trans (by change R ≤ 2 * R + 1; linarith)
  have hc' : ‖c‖ ≤ R' := hc.trans (by change R ≤ 2 * R + 1; linarith)
  have h1' : ‖(1 : ℂ)‖ ≤ R' := by rw [norm_one]; exact hR'
  have hab' : ‖1 + a - b‖ ≤ R' := by
    have h1 := norm_sub_le (1 + a) b; have h2 := norm_add_le (1 : ℂ) a; rw [norm_one] at h2
    change ‖1 + a - b‖ ≤ 2 * R + 1; linarith
  have hac' : ‖1 + a - c‖ ≤ R' := by
    have h1 := norm_sub_le (1 + a) c; have h2 := norm_add_le (1 : ℂ) a; rw [norm_one] at h2
    change ‖1 + a - c‖ ≤ 2 * R + 1; linarith
  have hpos_arg : ∀ w : ℂ, ‖w‖ ≤ R' → 0 < (w + n).re := fun w hw ↦ by
    rw [add_re, natCast_re]; linarith [(abs_le.mp ((abs_re_le_norm w).trans hw)).1]
  have hGa := norm_pos_iff.mpr (Gamma_ne_zero_of_re_pos (hpos_arg a ha'))
  have hGb := norm_pos_iff.mpr (Gamma_ne_zero_of_re_pos (hpos_arg b hb'))
  have hGc := norm_pos_iff.mpr (Gamma_ne_zero_of_re_pos (hpos_arg c hc'))
  have hG1 := norm_pos_iff.mpr (Gamma_ne_zero_of_re_pos (hpos_arg 1 h1'))
  have hGab := norm_pos_iff.mpr (Gamma_ne_zero_of_re_pos (hpos_arg (1 + a - b) hab'))
  have hGac := norm_pos_iff.mpr (Gamma_ne_zero_of_re_pos (hpos_arg (1 + a - c) hac'))
  have hnum_le : ‖(ascPochhammer ℂ n).eval a‖ * ‖(ascPochhammer ℂ n).eval b‖ *
      ‖(ascPochhammer ℂ n).eval c‖ ≤
      K ^ 3 * (‖Gamma (a + n)‖ * ‖Gamma (b + n)‖ * ‖Gamma (c + n)‖) := by
    calc _ ≤ (K * ‖Gamma (a + n)‖) * (K * ‖Gamma (b + n)‖) * (K * ‖Gamma (c + n)‖) :=
          mul_le_mul (mul_le_mul (hK_bound a ha n hm_le) (hK_bound b hb n hm_le)
            (norm_nonneg _) (by positivity)) (hK_bound c hc n hm_le) (norm_nonneg _) (by positivity)
      _ = K ^ 3 * (‖Gamma (a + n)‖ * ‖Gamma (b + n)‖ * ‖Gamma (c + n)‖) := by ring
  have hlog_ratio : Real.log ((‖Gamma (a + n)‖ * ‖Gamma (b + n)‖ * ‖Gamma (c + n)‖) /
      (‖Gamma (1 + n)‖ * ‖Gamma (1 + a - b + n)‖ * ‖Gamma (1 + a - c + n)‖)) ≤
      6 * C + (-(1 + δ)) * Real.log (n : ℝ) := by
    rw [Real.log_div (mul_pos (mul_pos hGa hGb) hGc).ne' (mul_pos (mul_pos hG1 hGab) hGac).ne',
      Real.log_mul (mul_pos hGa hGb).ne' hGc.ne', Real.log_mul hGa.ne' hGb.ne',
      Real.log_mul (mul_pos hG1 hGab).ne' hGac.ne', Real.log_mul hG1.ne' hGab.ne']
    have s1 := abs_le.mp (hC a ha' n hn_ge'); have s2 := abs_le.mp (hC b hb' n hn_ge')
    have s3 := abs_le.mp (hC c hc' n hn_ge'); have s4 := abs_le.mp (hC 1 h1' n hn_ge')
    have s5 := abs_le.mp (hC (1 + a - b) hab' n hn_ge')
    have s6 := abs_le.mp (hC (1 + a - c) hac' n hn_ge')
    have hre_diff : a.re + b.re + c.re - (1 : ℂ).re - (1 + a - b).re - (1 + a - c).re ≤
        -(1 + δ) := by
      simp only [sub_re, add_re, mul_re, re_ofNat, im_ofNat, zero_mul, sub_zero, one_re] at hre ⊢
      linarith
    have hlog_mul := mul_le_mul_of_nonneg_right hre_diff
      (Real.log_nonneg (by linarith : (1 : ℝ) ≤ n))
    linarith
  have hratio_le : (‖Gamma (a + n)‖ * ‖Gamma (b + n)‖ * ‖Gamma (c + n)‖) /
      (‖Gamma (1 + n)‖ * ‖Gamma (1 + a - b + n)‖ * ‖Gamma (1 + a - c + n)‖) ≤
      Real.exp (6 * C) * (n : ℝ) ^ (-(1 + δ)) := by
    rw [← Real.exp_log (div_pos (mul_pos (mul_pos hGa hGb) hGc) (mul_pos (mul_pos hG1 hGab) hGac)),
      Real.rpow_def_of_pos hn_pos, ← Real.exp_add, mul_comm (Real.log (n : ℝ))]
    exact Real.exp_le_exp.mpr hlog_ratio
  have hfac_eq : ‖(n ! : ℂ)‖ = ‖Gamma (1 + n)‖ := by rw [add_comm 1 (n : ℂ), Gamma_nat_eq_factorial]
  have hterm_norm : ‖dixonRegTerm a b c n‖ =
      (‖(ascPochhammer ℂ n).eval a‖ * ‖(ascPochhammer ℂ n).eval b‖ *
        ‖(ascPochhammer ℂ n).eval c‖) /
      (‖Gamma (1 + n)‖ * ‖Gamma (1 + a - b + n)‖ * ‖Gamma (1 + a - c + n)‖) := by
    simp only [dixonRegTerm, norm_mul, norm_div, norm_one, hfac_eq]; ring
  rw [hterm_norm]
  calc _ ≤ K ^ 3 * ((‖Gamma (a + n)‖ * ‖Gamma (b + n)‖ * ‖Gamma (c + n)‖) /
          (‖Gamma (1 + n)‖ * ‖Gamma (1 + a - b + n)‖ * ‖Gamma (1 + a - c + n)‖)) := by
        rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right hnum_le (by positivity)
    _ ≤ K ^ 3 * (Real.exp (6 * C) * (n : ℝ) ^ (-(1 + δ))) :=
        mul_le_mul_of_nonneg_left hratio_le (by positivity)
    _ = K ^ 3 * Real.exp (6 * C) * (n : ℝ) ^ (-(1 + δ)) := by ring

private lemma summable_nat_rpow_neg {δ : ℝ} (hδ : 0 < δ) :
    Summable (fun n : ℕ ↦ (n : ℝ) ^ (-(1 + δ))) :=
  (Real.summable_nat_rpow_inv.mpr (by linarith : 1 < 1 + δ)).congr fun n ↦
    (Real.rpow_neg (Nat.cast_nonneg n) _).symm

/-- **Absolute summability of the pole-free regularized Dixon `${}_3F_2(1)` series** on the
half-space `-2 < (a - 2 * b - 2 * c).re`. -/
theorem summable_norm_dixonRegularized {a b c : ℂ} (hre : -2 < (a - 2 * b - 2 * c).re) :
    Summable (fun n : ℕ ↦
      ‖(ascPochhammer ℂ n).eval a * (ascPochhammer ℂ n).eval b * (ascPochhammer ℂ n).eval c /
        (n ! : ℂ) * (1 / Gamma (1 + a - b + n)) * (1 / Gamma (1 + a - c + n))‖) := by
  let δ : ℝ := (a - 2 * b - 2 * c).re + 2
  have hδ : 0 < δ := by change 0 < (a - 2 * b - 2 * c).re + 2; linarith
  let R : ℝ := max 1 (max ‖a‖ (max ‖b‖ ‖c‖))
  obtain ⟨M, _, N, hbound⟩ := norm_dixonRegTerm_bound (R := R) (le_max_left _ _) δ
  have hmaj : Summable (fun k : ℕ ↦ M * ((k + N : ℕ) : ℝ) ^ (-(1 + δ))) :=
    (summable_nat_add_iff N).mpr ((summable_nat_rpow_neg hδ).mul_left M)
  rw [← summable_nat_add_iff N]
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hmaj
  exact hbound a b c
    ((le_max_left _ _).trans (le_max_right _ _))
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
    (by change -2 + ((a - 2 * b - 2 * c).re + 2) ≤ (a - 2 * b - 2 * c).re; linarith)
    (k + N) (Nat.le_add_left N k)

private lemma analyticOnNhd_dixonSum_of_affine
    {a₀ b₀ c₀ α β γ : ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hre : ∀ z ∈ U, -2 < ((a₀ + α * z) - 2 * (b₀ + β * z) - 2 * (c₀ + γ * z)).re) :
    AnalyticOnNhd ℂ
      (fun z ↦ ∑' n : ℕ, dixonRegTerm (a₀ + α * z) (b₀ + β * z) (c₀ + γ * z) n) U := by
  refine DifferentiableOn.analyticOnNhd ?_ hU
  have hloc : HasSumLocallyUniformlyOn
      (fun n z ↦ dixonRegTerm (a₀ + α * z) (b₀ + β * z) (c₀ + γ * z) n)
      (fun z ↦ ∑' n : ℕ, dixonRegTerm (a₀ + α * z) (b₀ + β * z) (c₀ + γ * z) n) U := by
    apply hasSumLocallyUniformlyOn_of_forall_compact hU
    intro K hKU hK
    rcases K.eq_empty_or_nonempty with rfl | hKne
    · exact HasSumUniformlyOn.of_norm_le_summable (u := fun _ : ℕ ↦ (0 : ℝ)) summable_zero
        fun _ _ hx ↦ hx.elim
    obtain ⟨Rz, hRz⟩ := hK.exists_bound_of_continuousOn continuous_id.continuousOn
    let g : ℂ → ℝ := fun z ↦ ((a₀ + α * z) - 2 * (b₀ + β * z) - 2 * (c₀ + γ * z)).re
    obtain ⟨z₀, hz₀K, hz₀_min⟩ := hK.exists_isMinOn hKne (by fun_prop : Continuous g).continuousOn
    let δ : ℝ := g z₀ + 2
    let R : ℝ := max 1 (max (‖a₀‖ + ‖α‖ * max Rz 0)
      (max (‖b₀‖ + ‖β‖ * max Rz 0) (‖c₀‖ + ‖γ‖ * max Rz 0)))
    obtain ⟨M, _, N, hbound⟩ := norm_dixonRegTerm_bound (R := R) (le_max_left _ _) δ
    have hδ_pos : 0 < δ := by
      have hz₀_re := hre z₀ (hKU hz₀K)
      change -2 < g z₀ at hz₀_re
      change 0 < g z₀ + 2; linarith
    refine HasSumUniformlyOn.of_norm_le_summable_eventually
      ((summable_nat_rpow_neg hδ_pos).mul_left M) ?_
    rw [Filter.eventually_cofinite]
    refine (Set.finite_Iio N).subset fun n hn ↦ ?_
    by_contra hnot; apply hn; intro z hz
    have hzn : ‖z‖ ≤ max Rz 0 := (hRz z hz).trans (le_max_left _ _)
    have hna : ‖a₀ + α * z‖ ≤ R := ((norm_add_le _ _).trans (by rw [norm_mul]; gcongr)).trans
      ((le_max_left _ _).trans (le_max_right _ _))
    have hnb : ‖b₀ + β * z‖ ≤ R := ((norm_add_le _ _).trans (by rw [norm_mul]; gcongr)).trans
      ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
    have hnc : ‖c₀ + γ * z‖ ≤ R := ((norm_add_le _ _).trans (by rw [norm_mul]; gcongr)).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
    have hgre : -2 + δ ≤ g z := by
      have hmin : g z₀ ≤ g z := hz₀_min hz
      change -2 + (g z₀ + 2) ≤ g z; linarith
    exact hbound _ _ _ hna hnb hnc hgre n (not_lt.mp hnot)
  refine hloc.differentiableOn
    (Eventually.of_forall fun _ ↦ DifferentiableOn.fun_sum fun n _ ↦ ?_) hU
  have hd : ∀ (f : ℂ → ℂ), Differentiable ℂ f → Differentiable ℂ (fun z ↦ 1 / Gamma (f z)) :=
    fun f hf ↦ by simp_rw [one_div]; exact differentiable_one_div_Gamma.comp hf
  have hpa := differentiable_ascPochhammer_eval_comp (f := fun z ↦ a₀ + α * z) (by fun_prop) n
  have hpb := differentiable_ascPochhammer_eval_comp (f := fun z ↦ b₀ + β * z) (by fun_prop) n
  have hpc := differentiable_ascPochhammer_eval_comp (f := fun z ↦ c₀ + γ * z) (by fun_prop) n
  have hd1 := hd (fun z ↦ 1 + (a₀ + α * z) - (b₀ + β * z) + n) (by fun_prop)
  have hd2 := hd (fun z ↦ 1 + (a₀ + α * z) - (c₀ + γ * z) + n) (by fun_prop)
  exact (((((hpa.mul hpb).mul hpc).div_const _).mul hd1).mul hd2).differentiableOn

private lemma analyticOnNhd_dixonRhs_of_affine
    {a₀ b₀ c₀ α β γ : ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hre : ∀ z ∈ U, -2 < ((a₀ + α * z) - 2 * (b₀ + β * z) - 2 * (c₀ + γ * z)).re) :
    AnalyticOnNhd ℂ
      (fun z ↦ dixonRegRhs (a₀ + α * z) (b₀ + β * z) (c₀ + γ * z)) U := by
  refine DifferentiableOn.analyticOnNhd ?_ hU
  have h2pow : DifferentiableOn ℂ (fun z ↦ (↑(√Real.pi) : ℂ) / (2 : ℂ) ^ (a₀ + α * z)) U :=
    fun z _ ↦ ((differentiableAt_const _).div
      (DifferentiableAt.const_cpow (by fun_prop) (Or.inl two_ne_zero))
      (by rw [cpow_def_of_ne_zero two_ne_zero]; exact exp_ne_zero _)).differentiableWithinAt
  have hG : DifferentiableOn ℂ
      (fun z ↦ Gamma (1 + (a₀ + α * z) / 2 - (b₀ + β * z) - (c₀ + γ * z))) U := fun z hz ↦ by
    have hpos : 0 < (1 + (a₀ + α * z) / 2 - (b₀ + β * z) - (c₀ + γ * z)).re := by
      have hzre := hre z hz
      rw [show 1 + (a₀ + α * z) / 2 - (b₀ + β * z) - (c₀ + γ * z) =
        1 + ((a₀ + α * z) - 2 * (b₀ + β * z) - 2 * (c₀ + γ * z)) / 2 by ring,
        add_re, one_re, div_ofNat_re]; linarith
    refine ((differentiableAt_Gamma _ fun m hm ↦ ?_).comp z (by fun_prop)).differentiableWithinAt
    have hmre := congrArg Complex.re hm; rw [neg_re, natCast_re] at hmre
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hd : ∀ (f : ℂ → ℂ), Differentiable ℂ f → DifferentiableOn ℂ (fun z ↦ 1 / Gamma (f z)) U :=
    fun f hf ↦ by simp_rw [one_div]; exact (differentiable_one_div_Gamma.comp hf).differentiableOn
  exact (((((h2pow.mul hG).mul (hd _ (by fun_prop))).mul (hd _ (by fun_prop))).mul
    (hd _ (by fun_prop))).mul (hd _ (by fun_prop)))

private lemma eq_of_analyticOnNhd_of_real_Ioo
    {f g : ℂ → ℂ} {U : Set ℂ} (hU_pre : IsPreconnected U)
    (hf : AnalyticOnNhd ℂ f U) (hg : AnalyticOnNhd ℂ g U)
    {r₀ r₁ : ℝ} (hr : r₀ < r₁) (hsub : ∀ t ∈ Set.Ioo r₀ r₁, (t : ℂ) ∈ U)
    (hbase : ∀ t ∈ Set.Ioo r₀ r₁, f (t : ℂ) = g (t : ℂ))
    {z : ℂ} (hz : z ∈ U) : f z = g z := by
  let x₀ : ℝ := (r₀ + r₁) / 2
  have hx₀_mem : x₀ ∈ Set.Ioo r₀ r₁ := ⟨by change r₀ < (r₀ + r₁) / 2; linarith,
    by change (r₀ + r₁) / 2 < r₁; linarith⟩
  have hmap : Tendsto ((↑) : ℝ → ℂ) (𝓝[≠] x₀) (𝓝[≠] (x₀ : ℂ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨tendsto_nhdsWithin_of_tendsto_nhds continuous_ofReal.continuousAt, ?_⟩
    exact eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun t ht ↦ mt ofReal_inj.mp ht)
  have hev : ∀ᶠ t : ℝ in 𝓝 x₀, f (t : ℂ) = g (t : ℂ) :=
    Filter.Eventually.mono (Ioo_mem_nhds hx₀_mem.1 hx₀_mem.2) hbase
  have hfreq : ∃ᶠ w : ℂ in 𝓝[≠] (x₀ : ℂ), f w = g w :=
    hmap.frequently ((Filter.Eventually.filter_mono nhdsWithin_le_nhds hev).frequently)
  exact hf.eqOn_of_preconnected_of_frequently_eq hg hU_pre (hsub x₀ hx₀_mem) hfreq hz

private lemma tsum_dixonRegTerm_step1 {a b : ℝ} {c : ℂ}
    (ha : 0 < a) (hb : 0 < b) (hba : b < 1 + a / 2) (hc : c.re < 1 + a / 2 - b) :
    (∑' n : ℕ, dixonRegTerm (a : ℂ) (b : ℂ) c n) = dixonRegRhs (a : ℂ) (b : ℂ) c := by
  let M : ℝ := 1 + a / 2 - b
  have hre : ∀ w ∈ {w : ℂ | w.re < M},
      -2 < (((a : ℂ) + 0 * w) - 2 * ((b : ℂ) + 0 * w) - 2 * (0 + 1 * w)).re := fun w hw ↦ by
    change w.re < 1 + a / 2 - b at hw
    simp only [zero_mul, add_zero, zero_add, one_mul, sub_re, mul_re, re_ofNat, im_ofNat,
      sub_zero, ofReal_re]; linarith
  simpa only [zero_mul, add_zero, zero_add, one_mul] using
    eq_of_analyticOnNhd_of_real_Ioo (U := {w : ℂ | w.re < M})
      (convex_halfSpace_re_lt M).isPreconnected
      (analyticOnNhd_dixonSum_of_affine (isOpen_re_lt M) hre)
      (analyticOnNhd_dixonRhs_of_affine (isOpen_re_lt M) hre)
      (r₀ := 0) (r₁ := M) (by change 0 < 1 + a / 2 - b; linarith)
      (fun t ht ↦ by change ((t : ℂ)).re < M; rw [ofReal_re]; exact ht.2)
      (fun t ht ↦ by
        have hbt : b + t < 1 + a / 2 := by have h2 : t < 1 + a / 2 - b := ht.2; linarith
        simpa only [zero_mul, add_zero, zero_add, one_mul] using
          (hasSum_dixonRegTerm_of_real_pos ha hb ht.1 hbt).tsum_eq)
      (z := c) hc

private lemma tsum_dixonRegTerm_step2 {a : ℝ} {b c : ℂ}
    (ha : 0 < a) (hca : c.re < 1 + a / 2) (hre0 : b.re + c.re < 1 + a / 2) :
    (∑' n : ℕ, dixonRegTerm (a : ℂ) b c n) = dixonRegRhs (a : ℂ) b c := by
  let M : ℝ := 1 + a / 2 - c.re
  let r₁ : ℝ := min (1 + a / 2) M
  have hre : ∀ w ∈ {w : ℂ | w.re < M},
      -2 < (((a : ℂ) + 0 * w) - 2 * (0 + 1 * w) - 2 * (c + 0 * w)).re := fun w hw ↦ by
    change w.re < 1 + a / 2 - c.re at hw
    simp only [zero_mul, add_zero, zero_add, one_mul, sub_re, mul_re, re_ofNat, im_ofNat,
      sub_zero, ofReal_re]; linarith
  simpa only [zero_mul, add_zero, zero_add, one_mul] using
    eq_of_analyticOnNhd_of_real_Ioo (U := {w : ℂ | w.re < M})
      (convex_halfSpace_re_lt M).isPreconnected
      (analyticOnNhd_dixonSum_of_affine (isOpen_re_lt M) hre)
      (analyticOnNhd_dixonRhs_of_affine (isOpen_re_lt M) hre)
      (r₀ := 0) (r₁ := r₁) (lt_min (by positivity) (by change 0 < 1 + a / 2 - c.re; linarith))
      (fun t ht ↦ by
        change ((t : ℂ)).re < M; rw [ofReal_re]; exact ht.2.trans_le (min_le_right _ _))
      (fun t ht ↦ by
        have ht1 : t < 1 + a / 2 := ht.2.trans_le (min_le_left _ _)
        have ht2 : t < 1 + a / 2 - c.re := ht.2.trans_le (min_le_right _ _)
        simpa only [zero_mul, add_zero, zero_add, one_mul] using
          tsum_dixonRegTerm_step1 ha ht.1 ht1 (by linarith))
      (z := b) (by change b.re < 1 + a / 2 - c.re; linarith)

/-- **Pole-free regularized Dixon `${}_3F_2(1)` summation theorem (`HasSum` form)**: for all
`a, b, c : ℂ` with `-2 < (a - 2 * b - 2 * c).re`,
`∑_{n ≥ 0} (a)_n (b)_n (c)_n / (n! Γ(1 + a - b + n) Γ(1 + a - c + n))` converges unconditionally
to `(√π / 2^a) Γ(1 + a/2 - b - c)` times the product of the four reciprocal Gamma factors. -/
theorem hasSum_dixonRegularized {a b c : ℂ} (hre : -2 < (a - 2 * b - 2 * c).re) :
    HasSum
      (fun n : ℕ ↦
        (ascPochhammer ℂ n).eval a * (ascPochhammer ℂ n).eval b * (ascPochhammer ℂ n).eval c /
          (n ! : ℂ) * (1 / Gamma (1 + a - b + n)) * (1 / Gamma (1 + a - c + n)))
      (↑(√Real.pi) / (2 : ℂ) ^ a * Gamma (1 + a / 2 - b - c) *
        (1 / Gamma ((1 + a) / 2)) * (1 / Gamma (1 + a / 2 - b)) *
        (1 / Gamma (1 + a / 2 - c)) * (1 / Gamma (1 + a - b - c))) := by
  change HasSum (dixonRegTerm a b c) (dixonRegRhs a b c)
  have hsum : Summable (dixonRegTerm a b c) := (summable_norm_dixonRegularized hre).of_norm
  suffices htsum : (∑' n : ℕ, dixonRegTerm a b c n) = dixonRegRhs a b c by
    have hs := hsum.hasSum; rwa [htsum] at hs
  let M : ℝ := 2 * (b.re + c.re) - 2
  let r₀ : ℝ := max 0 (max (2 * c.re - 2) M) + 1
  have hU_re : ∀ w ∈ {w : ℂ | M < w.re},
      -2 < ((0 + 1 * w) - 2 * (b + 0 * w) - 2 * (c + 0 * w)).re := fun w hw ↦ by
    change 2 * (b.re + c.re) - 2 < w.re at hw
    simp only [zero_mul, add_zero, zero_add, one_mul, sub_re, mul_re, re_ofNat, im_ofNat, sub_zero]
    linarith
  have ha_mem : a ∈ {w : ℂ | M < w.re} := by
    change 2 * (b.re + c.re) - 2 < a.re
    simp only [sub_re, mul_re, re_ofNat, im_ofNat, zero_mul, sub_zero] at hre; linarith
  simpa only [zero_mul, add_zero, zero_add, one_mul] using
    eq_of_analyticOnNhd_of_real_Ioo (U := {w : ℂ | M < w.re})
      (convex_halfSpace_re_gt M).isPreconnected
      (analyticOnNhd_dixonSum_of_affine (isOpen_re_gt M) hU_re)
      (analyticOnNhd_dixonRhs_of_affine (isOpen_re_gt M) hU_re)
      (r₀ := r₀) (r₁ := r₀ + 1) (by linarith)
      (fun t ht ↦ by
        change M < ((t : ℂ)).re; rw [ofReal_re]
        have hm : M ≤ max 0 (max (2 * c.re - 2) M) := (le_max_right _ _).trans (le_max_right _ _)
        have ht1 : max 0 (max (2 * c.re - 2) M) + 1 < t := ht.1
        linarith)
      (fun t ht ↦ by
        have h0 : 0 ≤ max 0 (max (2 * c.re - 2) M) := le_max_left _ _
        have hc_le : 2 * c.re - 2 ≤ max 0 (max (2 * c.re - 2) M) :=
          (le_max_left _ _).trans (le_max_right _ _)
        have hm : 2 * (b.re + c.re) - 2 ≤ max 0 (max (2 * c.re - 2) M) :=
          (le_max_right _ _).trans (le_max_right _ _)
        have ht1 : max 0 (max (2 * c.re - 2) M) + 1 < t := ht.1
        simpa only [zero_mul, add_zero, zero_add, one_mul] using
          tsum_dixonRegTerm_step2 (by linarith) (by linarith) (by linarith))
      ha_mem

/-- **Pole-free regularized Dixon `${}_3F_2(1)` summation theorem (`tsum` form)**. -/
theorem tsum_dixonRegularized {a b c : ℂ} (hre : -2 < (a - 2 * b - 2 * c).re) :
    (∑' n : ℕ,
      (ascPochhammer ℂ n).eval a * (ascPochhammer ℂ n).eval b * (ascPochhammer ℂ n).eval c /
        (n ! : ℂ) * (1 / Gamma (1 + a - b + n)) * (1 / Gamma (1 + a - c + n))) =
      ↑(√Real.pi) / (2 : ℂ) ^ a * Gamma (1 + a / 2 - b - c) *
        (1 / Gamma ((1 + a) / 2)) * (1 / Gamma (1 + a / 2 - b)) *
        (1 / Gamma (1 + a / 2 - c)) * (1 / Gamma (1 + a - b - c)) :=
  (hasSum_dixonRegularized hre).tsum_eq

end Complex

namespace Hypergeometric

/-- **Dixon's `${}_3F_2(1)` summation theorem**: for all `a, b, c : ℂ` satisfying
`∀ k : ℕ, 1 + a - b + k ≠ 0`, `∀ k : ℕ, 1 + a - c + k ≠ 0`, and `-2 < (a - 2 * b - 2 * c).re`,
`₃F₂(a, b, c; 1 + a - b, 1 + a - c; 1) =`
`(√π / 2^a) * (Γ(1 + a - b) Γ(1 + a - c) Γ(1 + a/2 - b - c)) /`
`(Γ((1 + a)/2) Γ(1 + a/2 - b) Γ(1 + a/2 - c) Γ(1 + a - b - c))`. -/
theorem threeFTwo_dixon (a b c : ℂ)
    (hab : ∀ k : ℕ, 1 + a - b + k ≠ 0) (hac : ∀ k : ℕ, 1 + a - c + k ≠ 0)
    (hre : -2 < (a - 2 * b - 2 * c).re) :
    generalized ![a, b, c] ![1 + a - b, 1 + a - c] 1 =
      (↑(√Real.pi) / (2 : ℂ) ^ a) *
        (Complex.Gamma (1 + a - b) * Complex.Gamma (1 + a - c) *
          Complex.Gamma (1 + a / 2 - b - c)) /
        (Complex.Gamma ((1 + a) / 2) * Complex.Gamma (1 + a / 2 - b) *
          Complex.Gamma (1 + a / 2 - c) * Complex.Gamma (1 + a - b - c)) := by
  have hab' : ∀ k : ℕ, 1 + a - b ≠ -(k : ℂ) := fun k hk ↦ hab k (by linear_combination hk)
  have hac' : ∀ k : ℕ, 1 + a - c ≠ -(k : ℂ) := fun k hk ↦ hac k (by linear_combination hk)
  have hGab := Complex.Gamma_ne_zero hab'; have hGac := Complex.Gamma_ne_zero hac'
  have hterm : ∀ n : ℕ, generalizedCoeff ![a, b, c] ![1 + a - b, 1 + a - c] 1 n =
      Complex.Gamma (1 + a - b) * Complex.Gamma (1 + a - c) *
        ((ascPochhammer ℂ n).eval a * (ascPochhammer ℂ n).eval b * (ascPochhammer ℂ n).eval c /
          (n ! : ℂ) * (1 / Complex.Gamma (1 + a - b + n)) *
          (1 / Complex.Gamma (1 + a - c + n))) := fun n ↦ by
    have hGabn := Complex.Gamma_ne_zero (s := 1 + a - b + n) fun k hk ↦
      hab (n + k) (by push_cast; linear_combination hk)
    have hGacn := Complex.Gamma_ne_zero (s := 1 + a - c + n) fun k hk ↦
      hac (n + k) (by push_cast; linear_combination hk)
    have hfac : (n ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
    rw [generalizedCoeff_def, Fin.prod_univ_three, Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, one_pow, mul_one]
    rw [← Complex.Gamma_add_nat_div_Gamma_eq (1 + a - b) hab',
      ← Complex.Gamma_add_nat_div_Gamma_eq (1 + a - c) hac']
    field_simp [hGab, hGac, hGabn, hGacn, hfac]
  rw [generalized_def, tsum_congr hterm, tsum_mul_left, Complex.tsum_dixonRegularized hre]
  simp only [div_eq_mul_inv, mul_inv]; ring

end Hypergeometric

/-! ### 4. Gamma Half-Argument Duplication and Log-Zeta Power Series -/

namespace Complex

/-- **Gamma half-argument duplication quotient**: if `∀ k : ℕ, 1 - z / 2 + k ≠ 0`, then
`Γ((1 - z) / 2) = √π * 2 ^ z * Γ(1 - z) / Γ(1 - z / 2)`. -/
theorem Gamma_one_sub_div_two_eq {z : ℂ} (hz : ∀ k : ℕ, 1 - z / 2 + (k : ℂ) ≠ 0) :
    Gamma ((1 - z) / 2) = ↑(√Real.pi) * (2 : ℂ) ^ z * Gamma (1 - z) / Gamma (1 - z / 2) := by
  have hG : Gamma (1 - z / 2) ≠ 0 := Gamma_ne_zero fun k hk ↦ hz k (by linear_combination hk)
  have hdup := Gamma_mul_Gamma_add_half ((1 - z) / 2)
  rw [show (1 - z) / 2 + (1 / 2 : ℂ) = 1 - z / 2 by ring,
    show 2 * ((1 - z) / 2) = 1 - z by ring, show 1 - (1 - z) = z by ring] at hdup
  rw [eq_div_iff hG]; linear_combination hdup

private lemma summable_riemannZeta_div_mul_pow {w : ℂ} (hw : ‖w‖ < 1) :
    Summable (fun n : ℕ ↦ riemannZeta ((n : ℂ) + 2) / ((n : ℂ) + 2) * w ^ (n + 2)) := by
  have hsq : Summable (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1) ^ 2) := by
    simpa using (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)
  let B : ℝ := ∑' k : ℕ, (1 : ℝ) / ((k : ℝ) + 1) ^ 2
  have hB : ∀ n : ℕ, ‖riemannZeta ((n : ℂ) + 2) / ((n : ℂ) + 2)‖ ≤ B := fun n ↦ by
    have hs2 : 2 ≤ ((n : ℂ) + 2).re := by
      simp only [add_re, natCast_re, re_ofNat]; linarith [Nat.cast_nonneg (α := ℝ) n]
    have hterm : ∀ k : ℕ, ‖(1 : ℂ) / ((k : ℂ) + 1) ^ ((n : ℂ) + 2)‖ ≤
        (1 : ℝ) / ((k : ℝ) + 1) ^ 2 := fun k ↦ by
      rw [norm_div, norm_one, show ((k : ℂ) + 1) = (((k : ℝ) + 1 : ℝ) : ℂ) by push_cast; ring,
        norm_cpow_eq_rpow_re_of_pos (by positivity)]
      have hrp : ((k : ℝ) + 1) ^ (2 : ℝ) ≤ ((k : ℝ) + 1) ^ (((n : ℂ) + 2).re) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith [Nat.cast_nonneg (α := ℝ) k]) hs2
      rw [Real.rpow_two] at hrp; exact one_div_le_one_div_of_le (by positivity) hrp
    have hsc := hsq.of_norm_bounded hterm
    have hzeta : ‖riemannZeta ((n : ℂ) + 2)‖ ≤ B := by
      rw [zeta_eq_tsum_one_div_nat_add_one_cpow (by linarith : 1 < ((n : ℂ) + 2).re)]
      exact (norm_tsum_le_tsum_norm hsc.norm).trans (Summable.tsum_le_tsum hterm hsc.norm hsq)
    have hden_norm : ‖(n : ℂ) + 2‖ = (n : ℝ) + 2 := by
      rw [show ((n : ℂ) + 2) = (((n : ℝ) + 2 : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    rw [norm_div, hden_norm]
    exact (div_le_self (norm_nonneg _) (by linarith [Nat.cast_nonneg (α := ℝ) n])).trans hzeta
  have hgeom : Summable (fun n : ℕ ↦ B * ‖w‖ ^ (n + 2)) :=
    ((summable_geometric_of_lt_one (norm_nonneg w) hw).mul_left B).comp_injective
      (fun _ _ h ↦ Nat.add_right_cancel (m := 2) h)
  exact hgeom.of_norm_bounded fun n ↦ by
    rw [norm_mul, norm_pow]; exact mul_le_mul_of_nonneg_right (hB n) (pow_nonneg (norm_nonneg w) _)

/-- **Logarithmic-zeta power series for `Γ((1 - z) / 2)` on the open unit disk `‖z‖ < 1`**:
`Γ((1 - z) / 2) = √π * exp((γ / 2 + log 2) * z + ∑_{n ≥ 0} (1 - 1 / 2^(n + 2)) *`
`ζ(n + 2) / (n + 2) * z ^ (n + 2))`. -/
theorem Gamma_one_sub_div_two_eq_exp_tsum_riemannZeta {z : ℂ} (hz : ‖z‖ < 1) :
    Gamma ((1 - z) / 2) =
      ↑(√Real.pi) *
        exp ((Real.eulerMascheroniConstant / 2 + Real.log 2) * z +
          ∑' n : ℕ, (1 - 1 / (2 : ℂ) ^ (n + 2)) *
            (riemannZeta ((n : ℂ) + 2) / ((n : ℂ) + 2)) * z ^ (n + 2)) := by
  have hz2 : ‖z / 2‖ < 1 := by rw [norm_div, Complex.norm_two]; linarith [norm_nonneg z]
  have hnp : ∀ k : ℕ, 1 - z / 2 + (k : ℂ) ≠ 0 := fun k hk ↦ by
    have hre := congrArg Complex.re hk
    rw [add_re, sub_re, one_re, natCast_re, zero_re] at hre
    linarith [re_le_norm (z / 2), Nat.cast_nonneg (α := ℝ) k]
  have h2z : (2 : ℂ) ^ z = exp (Real.log 2 * z) := by
    rw [cpow_def_of_ne_zero two_ne_zero,
      show Complex.log (2 : ℂ) = (Real.log 2 : ℂ) by rw [← ofReal_ofNat, ofReal_log zero_le_two]]
  have hs1 := summable_riemannZeta_div_mul_pow hz
  have hs2 := summable_riemannZeta_div_mul_pow hz2
  rw [Gamma_one_sub_div_two_eq hnp, Gamma_one_sub_eq_exp_tsum_riemannZeta hz,
    Gamma_one_sub_eq_exp_tsum_riemannZeta hz2, h2z, mul_assoc (↑(√Real.pi) : ℂ), ← exp_add,
    mul_div_assoc, ← exp_sub]
  congr 2
  have hdiff : (∑' n : ℕ, riemannZeta ((n : ℂ) + 2) / ((n : ℂ) + 2) * z ^ (n + 2)) -
      (∑' n : ℕ, riemannZeta ((n : ℂ) + 2) / ((n : ℂ) + 2) * (z / 2) ^ (n + 2)) =
      ∑' n : ℕ, (1 - 1 / (2 : ℂ) ^ (n + 2)) *
        (riemannZeta ((n : ℂ) + 2) / ((n : ℂ) + 2)) * z ^ (n + 2) := by
    rw [← hs1.tsum_sub hs2]; exact tsum_congr fun n ↦ by rw [div_pow]; ring
  linear_combination hdiff

end Complex

/-! ### 5. Non-Vacuity Evaluations and Hypothesis-Sharpness Witnesses -/

namespace Hypergeometric

private lemma gamma_one_half_complex : Complex.Gamma (1 / 2 : ℂ) = ↑(√Real.pi) := by
  rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.Gamma_ofReal,
    Real.Gamma_one_half_eq]

private lemma gamma_three_halves_complex : Complex.Gamma (3 / 2 : ℂ) = 1 / 2 * ↑(√Real.pi) := by
  rw [show (3 / 2 : ℂ) = (1 / 2 : ℂ) + 1 by norm_num, Complex.Gamma_add_one _ (by norm_num),
    gamma_one_half_complex]

private lemma gamma_five_halves_complex : Complex.Gamma (5 / 2 : ℂ) = 3 / 4 * ↑(√Real.pi) := by
  rw [show (5 / 2 : ℂ) = (3 / 2 : ℂ) + 1 by norm_num, Complex.Gamma_add_one _ (by norm_num),
    gamma_three_halves_complex]; ring

private lemma add_nat_ne_zero_of_re_pos {w : ℂ} (hw : 0 < w.re) (k : ℕ) : w + (k : ℂ) ≠ 0 :=
  fun h ↦ by
    have hre := congrArg Complex.re h
    rw [Complex.add_re, Complex.natCast_re, Complex.zero_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) k]

/-- **Concrete Prudnikov evaluation at `(a, b, c) = (1, 1, 5 / 2)`**:
`₃F₂(1, 1, 1; 5 / 2, 3 / 2; 1) = (3 * π - 6) / 2`. -/
theorem threeFTwo_prudnikov_one_one_five_halves :
    generalized ![(1 : ℂ), 1, 1] ![5 / 2, 3 / 2] 1 = (3 * (Real.pi : ℂ) - 6) / 2 := by
  have hd_eq : (2 : ℂ) + 1 + 1 - 5 / 2 = 3 / 2 := by norm_num
  rw [← hd_eq, threeFTwo_prudnikov 1 1 (5 / 2)
    (add_nat_ne_zero_of_re_pos (by norm_num))
    (by rw [hd_eq]; exact add_nat_ne_zero_of_re_pos (by norm_num))
    (by norm_num) (by norm_num) (by norm_num)]
  have hsq : (↑(√Real.pi) : ℂ) * ↑(√Real.pi) = (Real.pi : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt Real.pi_pos.le]
  rw [show (1 : ℂ) + 1 + 1 - 5 / 2 = 1 / 2 by norm_num,
    show (1 : ℂ) + 1 - 5 / 2 = -1 / 2 by norm_num, show (1 : ℂ) - 5 / 2 = -3 / 2 by norm_num,
    gamma_five_halves_complex, gamma_one_half_complex, Complex.Gamma_one]
  linear_combination (3 / 2 : ℂ) * hsq

/-- **Concrete non-terminating Dixon evaluation at `(a, b, c) = (1, 1 / 2, 1 / 2)`**:
`₃F₂(1, 1 / 2, 1 / 2; 3 / 2, 3 / 2; 1) = π ^ 2 / 8`. -/
theorem threeFTwo_dixon_one_half_half :
    generalized ![(1 : ℂ), 1 / 2, 1 / 2] ![3 / 2, 3 / 2] 1 = (Real.pi : ℂ) ^ 2 / 8 := by
  have hb_eq : (1 : ℂ) + 1 - 1 / 2 = 3 / 2 := by norm_num
  have h32 : ∀ k : ℕ, (1 : ℂ) + 1 - 1 / 2 + k ≠ 0 := by
    rw [hb_eq]; exact add_nat_ne_zero_of_re_pos (by norm_num)
  rw [← hb_eq, threeFTwo_dixon 1 (1 / 2) (1 / 2) h32 h32 (by norm_num)]
  have hsq : (↑(√Real.pi) : ℂ) * ↑(√Real.pi) = (Real.pi : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt Real.pi_pos.le]
  rw [hb_eq, show (1 : ℂ) + 1 / 2 - 1 / 2 - 1 / 2 = 1 / 2 by norm_num,
    show ((1 : ℂ) + 1) / 2 = 1 by norm_num, show (1 : ℂ) + 1 / 2 - 1 / 2 = 1 by norm_num,
    show (3 / 2 : ℂ) - 1 / 2 = 1 by norm_num, Complex.cpow_one, gamma_three_halves_complex,
    gamma_one_half_complex, Complex.Gamma_one]
  linear_combination ((1 / 8 : ℂ) * ((↑(√Real.pi) : ℂ) * ↑(√Real.pi) + (Real.pi : ℂ))) * hsq

/-- Evaluation of `₃F₂(1 / 2, 1 / 2, 1; 3 / 2, 3 / 2; 1) = π ^ 2 / 8` by upper-parameter
permutation from Dixon's theorem. -/
theorem threeFTwo_one_half_one_half_one_three_halves :
    generalized ![(1 / 2 : ℂ), 1 / 2, 1] ![3 / 2, 3 / 2] 1 = (Real.pi : ℂ) ^ 2 / 8 := by
  let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 2
  have hperm : (![(1 / 2 : ℂ), 1 / 2, 1] : Fin 3 → ℂ) = ![(1 : ℂ), 1 / 2, 1 / 2] ∘ σ := by
    funext i; fin_cases i <;> rfl
  rw [hperm, generalized_def, ← threeFTwo_dixon_one_half_half, generalized_def]
  exact tsum_congr fun k ↦ generalizedCoeff_comp_perm_upper _ _ _ k σ

/-- **Sharpness witness for `1 + a - c ≠ 0` in Prudnikov's formula**: at
`(a, b, c) = (1 / 2, 1 / 2, 3 / 2)` (where `c` and `2 + a + b - c = 3 / 2` avoid nonpositive
integers and `1 + a + b - c = 1 / 2 ≠ 0`, while `1 + a - c = 0`), the series converges to
`π ^ 2 / 8 ≠ 0`, whereas Prudnikov's quotient expression vanishes. -/
theorem threeFTwo_prudnikov_rhs_ne_at_one_half :
    generalized ![(1 / 2 : ℂ), 1 / 2, (1 : ℂ)]
        ![(3 / 2 : ℂ), 2 + (1 / 2 : ℂ) + 1 / 2 - 3 / 2] 1 ≠
      (1 + (1 / 2 : ℂ) + 1 / 2 - 3 / 2) /
        ((1 + (1 / 2 : ℂ) - 3 / 2) * (1 + (1 / 2 : ℂ) - 3 / 2)) *
        (1 - (3 / 2 : ℂ) +
          Complex.Gamma (3 / 2 : ℂ) * Complex.Gamma (1 + (1 / 2 : ℂ) + 1 / 2 - 3 / 2) /
            (Complex.Gamma (1 / 2 : ℂ) * Complex.Gamma (1 / 2 : ℂ))) := by
  rw [show (2 : ℂ) + 1 / 2 + 1 / 2 - 3 / 2 = 3 / 2 by norm_num,
    threeFTwo_one_half_one_half_one_three_halves,
    show (1 : ℂ) + 1 / 2 - 3 / 2 = 0 by norm_num, zero_mul, div_zero, zero_mul]
  exact div_ne_zero (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) (by norm_num)

/-- **Sharpness witness for `1 + a + b - c ≠ 0` in Prudnikov's factored formula at `(0, 0, 1)`**:
the series `₃F₂(0, 0, 1; 1, 1; 1)` equals `1`, whereas the factored prefactor `1 + a + b - c`
vanishes. -/
theorem threeFTwo_prudnikov_rhs_ne_at_zero_zero_one :
    generalized ![(0 : ℂ), 0, 1] ![(1 : ℂ), 2 + 0 + 0 - 1] 1 ≠
      (1 + (0 : ℂ) + 0 - 1) / ((1 + (0 : ℂ) - 1) * (1 + (0 : ℂ) - 1)) *
        (1 - (1 : ℂ) + Complex.Gamma (1 : ℂ) * Complex.Gamma (1 + (0 : ℂ) + 0 - 1) /
          (Complex.Gamma (0 : ℂ) * Complex.Gamma (0 : ℂ))) := by
  have h0 : (![(0 : ℂ), 0, 1] : Fin 3 → ℂ) 0 = -((0 : ℕ) : ℂ) := by simp
  rw [← terminatingGeneralized_eq_generalized _ 1 h0, terminatingGeneralized_zero,
    show (1 : ℂ) + 0 + 0 - 1 = 0 by norm_num, zero_div, zero_mul]
  exact one_ne_zero

/-- **Boundary-sharpness witness for `-2 < (a - 2 * b - 2 * c).re` in Dixon's theorem**: at
`(a, b, c) = (2, 1, 1)` (where `1 + a - b = 1 + a - c = 2` avoids all nonpositive integer poles and
`(a - 2 * b - 2 * c).re = -2`), the `n`-th Dixon coefficient equals `(n + 1)⁻¹`, so the series
diverges. -/
theorem not_summable_dixon_two_one_one :
    ¬ Summable (generalizedCoeff ![(2 : ℂ), 1, 1] ![1 + 2 - 1, 1 + 2 - 1] 1) := by
  intro hs
  have hre := Complex.reCLM.summable hs
  have hterm : (fun n : ℕ ↦
      Complex.reCLM (generalizedCoeff ![(2 : ℂ), 1, 1] ![1 + 2 - 1, 1 + 2 - 1] 1 n)) =
      fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1) := by
    funext n
    have h2 : (ascPochhammer ℂ n).eval (2 : ℂ) = ((n + 1)! : ℂ) := by
      have h1 : (ascPochhammer ℂ (n + 1)).eval (1 : ℂ) =
          (1 : ℂ) * (ascPochhammer ℂ n).eval (2 : ℂ) := by
        simpa [one_add_one_eq_two] using TauCeti.ascPochhammer_succ_eval_left (R := ℂ) n (1 : ℂ)
      rw [ascPochhammer_eval_one, one_mul] at h1; exact h1.symm
    have hcoeff : generalizedCoeff ![(2 : ℂ), 1, 1] ![1 + 2 - 1, 1 + 2 - 1] 1 n =
        ((n : ℂ) + 1)⁻¹ := by
      rw [show (1 : ℂ) + 2 - 1 = 2 by norm_num, generalizedCoeff_def, Fin.prod_univ_three,
        Fin.prod_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons, ascPochhammer_eval_one, h2, one_pow, mul_one, Nat.factorial_succ,
        Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      have hn_ne : (n ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
      have hn1_ne : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
      field_simp [hn_ne, hn1_ne]
    rw [hcoeff, Complex.reCLM_apply]
    simp only [← Complex.ofReal_natCast, ← Complex.ofReal_one, ← Complex.ofReal_add,
      ← Complex.ofReal_inv, Complex.ofReal_re, one_div]
  rw [hterm] at hre
  exact Real.not_summable_one_div_natCast ((summable_nat_add_iff 1).mp (by simpa using hre))

end Hypergeometric

end
