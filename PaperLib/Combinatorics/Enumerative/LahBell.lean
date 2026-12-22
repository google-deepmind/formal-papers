module

public import PaperLib.Combinatorics.Enumerative.BellPolynomial
public import PaperLib.Combinatorics.Enumerative.ExponentialBell
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.Enumerative.Bell
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Mathlib.RingTheory.PowerSeries.WellKnown
public import TauCeti.Analysis.CompletelyMonotone.FiniteDifference.Basic
public import TauCeti.Combinatorics.Enumerative.Lah

import PaperLib.Combinatorics.Enumerative.StirlingGenerating
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Complex.TaylorSeries
import TauCeti.Analysis.Analytic.TaylorSeries

/-!
# Touchard, Lah--Bell, and Exponential Bell Polynomials and Forward Differences

Touchard polynomials, Lah--Bell numbers and polynomials, formal and convergent exponential
generating series over `Nat.lah`, factorial and power-series identities for exponential Bell
polynomials (`Combinatorics.incompleteBellPoly`, `Combinatorics.completeBellPoly`), and
polynomial/rising-factorial identities for mixed forward differences (`TauCeti.fwdDiffList`).

## Main declarations
- `Polynomial.bellPoly`, `Polynomial.eval_one_bellPoly`, `PowerSeries.subst_exp_C_mul_exp_sub_one`
- `Nat.lahBell`, `Polynomial.lahBellPoly`, `PowerSeries.lahPow`,
  `PowerSeries.invOneSubPow_one_sub_one_pow_eq_factorial_smul_lahPow`,
  `PowerSeries.lahPow_eq_inv_factorial_smul_pow`,
  `PowerSeries.subst_exp_C_mul_invOneSubPow_sub_one`, `Real.hasSum_lah_div_factorial`,
  `Real.hasSum_lahBellPoly_div_factorial`
- `Combinatorics.incompleteBellPoly_congr_sharp`,
  `Combinatorics.incompleteBellPoly_eq_sum_multinomial`,
  `PowerSeries.coeff_pow_eq_incompleteBellPoly`,
  `PowerSeries.coeff_subst_exp_eq_completeBellPoly`,
  `Combinatorics.incompleteBellPoly_factorial`, `Combinatorics.completeBellPoly_factorial`
- `Combinatorics.fwdDiffList_finsetSum`, `Combinatorics.fwdDiffList_of_map_add_eq_mul`,
  `Combinatorics.fwdDiffList_inv_one_sub_rpow`,
  `Polynomial.fwdDiffList_eval_eq_zero_of_natDegree_lt`,
  `Combinatorics.fwdDiffList_ascPochhammer_eq_zero_of_lt`,
  `Real.hasSum_ascPochhammer_div_factorial`,
  `Real.hasSum_fwdDiffList_ascPochhammer_div_factorial`

## References

- L. Comtet, *Advanced Combinatorics*, Springer, 1974.
- R. P. Stanley, *Enumerative Combinatorics*, Vol. 2, Cambridge Univ. Press, 1999.
- G. N. Raney, *Functional composition patterns and power series reversion*, Trans. Amer. Math.
  Soc. **94** (1960), 441–451.
- L. C. Hsu and P. J.-S. Shiue, *A unified approach to generalized Stirling numbers*, Adv. in Appl.
  Math. **20** (1998), 366–384.
- S. M. Tanny, *On some numbers related to the Bell numbers*, Canad. Math. Bull. **17** (1975),
  733–738.
-/

public section

open Finset
open scoped Polynomial PowerSeries

/-! ### Single-variable Bell (Touchard) polynomials -/

namespace Polynomial

private lemma coeff_sum_natCast_X_pow {R : Type*} [Semiring R] (a : ℕ → ℕ → ℕ)
    (ha : ∀ {n k}, n < k → a n k = 0) (n k : ℕ) :
    (∑ j ∈ Finset.range (n + 1), C (a n j : R) * X ^ j).coeff k = (a n k : R) := by
  rw [finsetSum_coeff]
  simp_rw [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_range]
  split_ifs with hk
  · rfl
  · symm
    simp [ha (by omega : n < k)]

/-- The $n$-th single-variable Bell (Touchard) polynomial
$B_n(X) = \sum_{k=0}^{n} \genfrac{\{}{\}}{0pt}{}{n}{k} X^k \in R[X]$ over a semiring $R$. -/
@[expose] noncomputable def bellPoly (R : Type*) [Semiring R] (n : ℕ) : R[X] :=
  Combinatorics.touchardBellPoly n X

section BellPolyAPI

variable {R : Type*} [Semiring R]

theorem bellPoly_def (n : ℕ) :
    bellPoly R n = ∑ k ∈ Finset.range (n + 1), C (Nat.stirlingSecond n k : R) * X ^ k := by
  simp [bellPoly, Combinatorics.touchardBellPoly_def]

@[simp, grind =] theorem coeff_bellPoly (n k : ℕ) :
    (bellPoly R n).coeff k = (Nat.stirlingSecond n k : R) := by
  rw [bellPoly_def]
  exact coeff_sum_natCast_X_pow Nat.stirlingSecond Nat.stirlingSecond_eq_zero_of_lt n k

@[simp] theorem bellPoly_zero : bellPoly R 0 = 1 := by simp [bellPoly_def]

@[simp] theorem bellPoly_one : bellPoly R 1 = X := by
  rw [bellPoly_def, Finset.sum_range_succ, Finset.sum_range_one]
  simp [Nat.stirlingSecond_self]

/-- Second Bell polynomial $B_2(X) = X + X^2$. -/
theorem bellPoly_two : bellPoly R 2 = X + X ^ 2 := by
  rw [bellPoly_def, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp [Nat.stirlingSecond_succ_succ, Nat.stirlingSecond_self]

/-- Evaluation of `Polynomial.bellPoly R n` at $x \in R$. -/
theorem eval_bellPoly (n : ℕ) (x : R) :
    (bellPoly R n).eval x = ∑ k ∈ range (n + 1), (Nat.stirlingSecond n k : R) * x ^ k := by
  simp [bellPoly_def, eval_finsetSum]

@[simp] theorem map_bellPoly {S : Type*} [Semiring S] (f : R →+* S) (n : ℕ) :
    (bellPoly R n).map f = bellPoly S n := by
  rw [bellPoly_def, bellPoly_def, Polynomial.map_sum]
  exact sum_congr rfl fun _ _ ↦ by simp

/-- Evaluating `Polynomial.bellPoly R n` at $1$ recovers the $n$-th Bell number `Nat.bell n`. -/
@[simp] theorem eval_one_bellPoly (n : ℕ) : (bellPoly R n).eval 1 = (Nat.bell n : R) := by
  have hnat : ∑ k ∈ range (n + 1), n.stirlingSecond k = Nat.bell n := by
    simpa [Combinatorics.touchardBellPoly_def] using
      (Combinatorics.completeBellPoly_const_eq_touchardBellPoly n (1 : ℕ)).symm.trans
        (Combinatorics.completeBellPoly_const_one n)
  rw [eval_bellPoly, ← hnat, Nat.cast_sum]
  simp

/-- Evaluating `Polynomial.bellPoly R n` at $0$ gives $\delta_{n, 0}$. -/
theorem eval_zero_bellPoly (n : ℕ) : (bellPoly R n).eval 0 = if n = 0 then 1 else 0 := by
  rw [← coeff_zero_eq_eval_zero, coeff_bellPoly]
  cases n <;> simp

end BellPolyAPI

/-- Algebra evaluation of `Polynomial.bellPoly R n` at $x \in A$. -/
theorem aeval_bellPoly {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A] (n : ℕ) (x : A) :
    aeval x (bellPoly R n) = ∑ k ∈ range (n + 1), (Nat.stirlingSecond n k : A) * x ^ k := by
  rw [bellPoly_def, map_sum]
  exact sum_congr rfl fun _ _ ↦ by simp

end Polynomial

/-! ### Lah--Bell numbers, Lah--Bell polynomials, and formal generating series -/

namespace Nat

/-- The $n$-th Lah--Bell number $LB_n = \sum_{k=0}^{n} L(n, k) \in \mathbb{N}$. -/
@[expose] def lahBell (n : ℕ) : ℕ := ∑ k ∈ range (n + 1), Nat.lah n k

theorem lahBell_def (n : ℕ) : lahBell n = ∑ k ∈ range (n + 1), Nat.lah n k := rfl

@[simp] theorem lahBell_zero : lahBell 0 = 1 := by simp [lahBell_def]

@[simp] theorem lahBell_one : lahBell 1 = 1 := by
  simp [lahBell_def, Finset.sum_range_succ, Nat.lah_succ_zero]

/-- Second Lah--Bell number $LB_2 = 3$. -/
theorem lahBell_two : lahBell 2 = 3 := by
  simp [lahBell_def, Finset.sum_range_succ, Nat.lah_succ_succ, Nat.lah_succ_zero]

end Nat

namespace Polynomial

/-- The $n$-th Lah--Bell polynomial $LB_n(X) = \sum_{k=0}^{n} L(n, k) X^k \in R[X]$. -/
@[expose] noncomputable def lahBellPoly (R : Type*) [Semiring R] (n : ℕ) : R[X] :=
  ∑ k ∈ range (n + 1), C (Nat.lah n k : R) * X ^ k

section LahBellPolyAPI

variable {R : Type*} [Semiring R]

theorem lahBellPoly_def (n : ℕ) :
    lahBellPoly R n = ∑ k ∈ range (n + 1), C (Nat.lah n k : R) * X ^ k := rfl

@[simp, grind =] theorem coeff_lahBellPoly (n k : ℕ) :
    (lahBellPoly R n).coeff k = (Nat.lah n k : R) :=
  coeff_sum_natCast_X_pow Nat.lah Nat.lah_eq_zero_of_lt n k

@[simp] theorem lahBellPoly_zero : lahBellPoly R 0 = 1 := by simp [lahBellPoly_def]

@[simp] theorem lahBellPoly_one : lahBellPoly R 1 = X := by
  rw [lahBellPoly_def, sum_range_succ, sum_range_one]
  simp

/-- Second Lah--Bell polynomial $LB_2(X) = 2 X + X^2$. -/
theorem lahBellPoly_two : lahBellPoly R 2 = 2 * X + X ^ 2 := by
  rw [lahBellPoly_def, sum_range_succ, sum_range_succ, sum_range_one]
  simp [Nat.lah_succ_succ, C_ofNat]

/-- Evaluation of `Polynomial.lahBellPoly R n` at $x \in R$. -/
theorem eval_lahBellPoly (n : ℕ) (x : R) :
    (lahBellPoly R n).eval x = ∑ k ∈ range (n + 1), (Nat.lah n k : R) * x ^ k := by
  simp [lahBellPoly_def, eval_finsetSum]

@[simp] theorem map_lahBellPoly {S : Type*} [Semiring S] (f : R →+* S) (n : ℕ) :
    (lahBellPoly R n).map f = lahBellPoly S n := by
  rw [lahBellPoly_def, lahBellPoly_def, Polynomial.map_sum]
  exact sum_congr rfl fun _ _ ↦ by simp

/-- Evaluating `Polynomial.lahBellPoly R n` at $1$ recovers `Nat.lahBell n`. -/
@[simp] theorem eval_one_lahBellPoly (n : ℕ) : (lahBellPoly R n).eval 1 = (Nat.lahBell n : R) := by
  rw [eval_lahBellPoly, Nat.lahBell_def]
  simp

/-- Evaluating `Polynomial.lahBellPoly R n` at $0$ gives $\delta_{n, 0}$. -/
theorem eval_zero_lahBellPoly (n : ℕ) : (lahBellPoly R n).eval 0 = if n = 0 then 1 else 0 := by
  rw [← coeff_zero_eq_eval_zero, coeff_lahBellPoly]
  cases n <;> simp

end LahBellPolyAPI

/-- Algebra evaluation of `Polynomial.lahBellPoly R n` at $x \in A$. -/
theorem aeval_lahBellPoly {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A] (n : ℕ)
    (x : A) :
    aeval x (lahBellPoly R n) = ∑ k ∈ range (n + 1), (Nat.lah n k : A) * x ^ k := by
  rw [lahBellPoly_def, map_sum]
  exact sum_congr rfl fun _ _ ↦ by simp

end Polynomial

namespace PowerSeries

private lemma invOneSubPow_one_sub_one_eq_X_mul {R : Type*} [CommRing R] :
    ((invOneSubPow R 1 : R⟦X⟧) - 1) = X * (invOneSubPow R 1 : R⟦X⟧) := by
  ext n
  cases n <;> simp [invOneSubPow_val_succ_eq_mk_add_choose]

private lemma invOneSubPow_one_pow_eq {R : Type*} [CommRing R] (d : ℕ) :
    ((invOneSubPow R 1 : R⟦X⟧) ^ d) = (invOneSubPow R d : R⟦X⟧) := by
  induction d with
  | zero => simp [invOneSubPow_zero]
  | succ _ ih => rw [pow_succ, ih, ← Units.val_mul, ← invOneSubPow_add]

private lemma subst_exp_C_mul_eq_mk_sum {R : Type*} [CommRing R] [Algebra ℚ R] {b : R⟦X⟧}
    (hb0 : HasSubst b) (a : ℕ → ℕ → ℕ) (ha_lt : ∀ {n k}, n < k → a n k = 0)
    (hpow : ∀ k, b ^ k = (k.factorial : R) •
      mk fun n ↦ algebraMap ℚ R ((a n k : ℚ) / (n.factorial : ℚ))) (x : R) :
    (exp R).subst (C x * b) = mk fun n ↦ algebraMap ℚ R (1 / (n.factorial : ℚ)) *
      ∑ k ∈ range (n + 1), (a n k : R) * x ^ k := by
  ext n
  rw [coeff_subst' hb0.mul_right, coeff_mk, mul_sum]
  have hterm : ∀ k : ℕ, coeff k (exp R) • coeff n ((C x * b) ^ k) =
      algebraMap ℚ R (1 / (n.factorial : ℚ)) * ((a n k : R) * x ^ k) := fun k ↦ by
    rw [mul_pow, ← map_pow, hpow k, smul_eq_C_mul, ← mul_assoc, ← map_mul, coeff_C_mul, coeff_mk,
      coeff_exp, smul_eq_mul, ← mul_assoc]
    have hfac : algebraMap ℚ R (1 / (k.factorial : ℚ)) * (x ^ k * (k.factorial : R)) = x ^ k := by
      rw [mul_comm (x ^ k), ← mul_assoc, ← map_natCast (algebraMap ℚ R), ← map_mul,
        one_div_mul_cancel (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)), map_one, one_mul]
    rw [hfac, mul_comm (x ^ k), one_div, ← map_natCast (algebraMap ℚ R), ← mul_assoc, ← map_mul,
      div_eq_mul_inv, mul_comm (a n k : ℚ)]
  simp_rw [hterm]
  refine finsum_eq_sum_of_support_subset _ (s := range (n + 1)) fun k hk ↦ ?_
  rw [Function.mem_support] at hk
  by_contra hkn
  apply hk
  rw [ha_lt (Nat.lt_of_not_ge fun hle ↦ hkn (mem_range.mpr (Nat.lt_succ_of_le hle))),
    Nat.cast_zero, zero_mul, mul_zero]

/-- Formal EGF $\exp(x (e^X - 1)) = \sum_{n=0}^{\infty} \frac{B_n(x)}{n!} X^n$. -/
theorem subst_exp_C_mul_exp_sub_one {R : Type*} [CommRing R] [Algebra ℚ R] (x : R) :
    (exp R).subst (C x * (exp R - 1)) =
      mk fun n ↦ algebraMap ℚ R (1 / (n.factorial : ℚ)) * (Polynomial.bellPoly R n).eval x := by
  simp_rw [Polynomial.eval_bellPoly]
  exact subst_exp_C_mul_eq_mk_sum HasSubst.exp_sub_one Nat.stirlingSecond
    Nat.stirlingSecond_eq_zero_of_lt exp_sub_one_pow_eq_factorial_smul_stirlingSecondPow x

/-- The $k$-th formal EGF $\sum_{n=0}^{\infty} \frac{L(n, k)}{n!} X^n \in R\llbracket X \rrbracket$
of `Nat.lah`. -/
@[expose] def lahPow (R : Type*) [CommRing R] [Algebra ℚ R] (k : ℕ) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ algebraMap ℚ R ((Nat.lah n k : ℚ) / (n.factorial : ℚ))

section LahSeries

variable {R : Type*} [CommRing R] [Algebra ℚ R]

theorem lahPow_def (k : ℕ) :
    lahPow R k =
      PowerSeries.mk fun n ↦ algebraMap ℚ R ((Nat.lah n k : ℚ) / (n.factorial : ℚ)) := rfl

@[simp, grind =] theorem coeff_lahPow (k n : ℕ) :
    coeff n (lahPow R k) = algebraMap ℚ R ((Nat.lah n k : ℚ) / (n.factorial : ℚ)) :=
  coeff_mk _ _

@[simp] theorem constantCoeff_lahPow (k : ℕ) :
    constantCoeff (lahPow R k) = if k = 0 then 1 else 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_lahPow]
  cases k <;> simp [Nat.lah_zero_succ]

@[simp] theorem map_lahPow {S : Type*} [CommRing S] [Algebra ℚ S] (f : R →+* S) (k : ℕ) :
    map f (lahPow R k) = lahPow S k := by
  ext n
  simp [RingHom.map_rat_algebraMap]

@[simp] theorem lahPow_zero : lahPow R 0 = 1 := by
  ext n
  cases n with
  | zero => simp
  | succ n => simp [Nat.lah_succ_zero]

/-- Formal power-series identity $\bigl(\frac{1}{1 - X} - 1\bigr)^k = k!\, L_k(X)$. -/
theorem invOneSubPow_one_sub_one_pow_eq_factorial_smul_lahPow (k : ℕ) :
    ((invOneSubPow R 1 : R⟦X⟧) - 1) ^ k = (k.factorial : R) • lahPow R k := by
  rcases k with _ | k
  · simp
  rw [invOneSubPow_one_sub_one_eq_X_mul, mul_pow, invOneSubPow_one_pow_eq]
  ext n
  rw [coeff_X_pow_mul', coeff_smul, coeff_lahPow, smul_eq_mul,
    ← map_natCast (algebraMap ℚ R), ← map_mul]
  split_ifs with hge
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hge
    rw [Nat.add_sub_cancel_left, invOneSubPow_val_succ_eq_mk_add_choose, coeff_mk]
    have hnat := Nat.lah_succ_succ_mul_factorial (k + m) k
    rw [show k + m + 1 = k + 1 + m by omega] at hnat
    have hq : ((k + 1).factorial : ℚ) * (Nat.lah (k + 1 + m) (k + 1) : ℚ) =
        ((k + 1 + m).factorial : ℚ) * ((k + m).choose k : ℚ) := by
      have : (Nat.lah (k + 1 + m) (k + 1) : ℚ) * ((k + 1).factorial : ℚ) =
          ((k + m).choose k : ℚ) * ((k + 1 + m).factorial : ℚ) := by exact_mod_cast hnat
      linarith
    rw [← mul_div_assoc, hq,
      mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)), map_natCast]
  · rw [Nat.lah_eq_zero_of_lt (by omega : n < k + 1)]
    simp

/-- Divided EGF $L_k(X) = \frac{1}{k!} \bigl(\frac{1}{1 - X} - 1\bigr)^k$ of `Nat.lah`. -/
theorem lahPow_eq_inv_factorial_smul_pow (k : ℕ) :
    lahPow R k = algebraMap ℚ R (1 / (k.factorial : ℚ)) • ((invOneSubPow R 1 : R⟦X⟧) - 1) ^ k := by
  rw [invOneSubPow_one_sub_one_pow_eq_factorial_smul_lahPow, smul_smul,
    ← map_natCast (algebraMap ℚ R), ← map_mul,
    one_div_mul_cancel (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)), map_one, one_smul]

/-- Formal EGF $\exp\bigl(x \bigl(\frac{1}{1 - X} - 1\bigr)\bigr) = \sum_{n=0}^{\infty}
\frac{LB_n(x)}{n!} X^n$ of `Polynomial.lahBellPoly`. -/
theorem subst_exp_C_mul_invOneSubPow_sub_one (x : R) :
    (exp R).subst (C x * ((invOneSubPow R 1 : R⟦X⟧) - 1)) =
      mk fun n ↦ algebraMap ℚ R (1 / (n.factorial : ℚ)) * (Polynomial.lahBellPoly R n).eval x := by
  simp_rw [Polynomial.eval_lahBellPoly]
  exact subst_exp_C_mul_eq_mk_sum
    (invOneSubPow_one_sub_one_eq_X_mul (R := R) ▸ HasSubst.X'.mul_left) Nat.lah
    Nat.lah_eq_zero_of_lt invOneSubPow_one_sub_one_pow_eq_factorial_smul_lahPow x

end LahSeries

end PowerSeries

/-! ### Convergent real exponential generating series for Lah numbers and Lah--Bell polynomials -/

section LahAnalytic

private lemma taylorSeries_complex_exp_zero :
    TauCeti.taylorSeries Complex.exp 0 = PowerSeries.exp ℂ := by
  ext n
  have hexp : HasFPowerSeriesAt Complex.exp (NormedSpace.expSeries ℂ ℂ) 0 :=
    Complex.exp_eq_exp_ℂ ▸ NormedSpace.exp_hasFPowerSeriesAt_zero
  rw [hexp.coeff_taylorSeries, PowerSeries.coeff_exp, eq_ratCast]
  change (NormedSpace.expSeries ℂ ℂ n) (fun _ ↦ 1) = _
  rw [NormedSpace.expSeries_apply_eq]
  simp

private lemma taylorSeries_complex_inv_one_sub_sub_one :
    TauCeti.taylorSeries (fun w : ℂ ↦ 1 / (1 - w) - 1) 0 =
      (PowerSeries.invOneSubPow ℂ 1 : ℂ⟦X⟧) - 1 := by
  let g : ℂ → ℂ := fun w ↦ 1 / (1 - w)
  let q : ℂ → ℂ := fun w ↦ 1 - w
  have hg : AnalyticAt ℂ g 0 := analyticAt_const.div (analyticAt_const.sub analyticAt_id) (by simp)
  have hq : AnalyticAt ℂ q 0 := analyticAt_const.sub analyticAt_id
  have hq_ts : TauCeti.taylorSeries q 0 = 1 - PowerSeries.X := by
    have hq_eq : q = (fun _ ↦ (1 : ℂ)) + (fun _ ↦ (-1 : ℂ)) * (fun w : ℂ ↦ w - 0) :=
      funext fun w ↦ by simp [q, sub_eq_add_neg]
    rw [hq_eq, TauCeti.taylorSeries_add analyticAt_const
      (analyticAt_const.mul (analyticAt_id.sub analyticAt_const)),
      TauCeti.taylorSeries_mul analyticAt_const (analyticAt_id.sub analyticAt_const),
      TauCeti.taylorSeries_const, TauCeti.taylorSeries_const, TauCeti.taylorSeries_sub_const]
    simp [sub_eq_add_neg]
  have hprod : q * g =ᶠ[nhds (0 : ℂ)] fun _ ↦ (1 : ℂ) := by
    filter_upwards [isOpen_ne.mem_nhds (by norm_num : (0 : ℂ) ≠ 1)] with w hw
    exact mul_one_div_cancel (sub_ne_zero.mpr hw.symm)
  have hmul : (1 - PowerSeries.X) * TauCeti.taylorSeries g 0 = 1 := by
    rw [← hq_ts, ← TauCeti.taylorSeries_mul hq hg, TauCeti.taylorSeries_congr hprod,
      TauCeti.taylorSeries_const, map_one]
  have hunit := (PowerSeries.invOneSubPow ℂ 1).val_inv
  rw [PowerSeries.invOneSubPow_inv_eq_one_sub_pow, pow_one] at hunit
  have hg_ts : TauCeti.taylorSeries g 0 = (PowerSeries.invOneSubPow ℂ 1 : ℂ⟦X⟧) := by
    rw [← one_mul (TauCeti.taylorSeries g 0), ← hunit, mul_assoc, hmul, mul_one]
  rw [show (fun w : ℂ ↦ 1 / (1 - w) - 1) = g + fun _ ↦ (-1 : ℂ) from
    funext fun _ ↦ by simp [g, sub_eq_add_neg],
    TauCeti.taylorSeries_add hg analyticAt_const, hg_ts, TauCeti.taylorSeries_const,
    map_neg, map_one, sub_eq_add_neg]

private lemma differentiableAt_inv_one_sub_sub_one {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    DifferentiableAt ℂ (fun z : ℂ ↦ 1 / (1 - z) - 1) w := by
  have hw1 : 1 - w ≠ 0 := fun h0 ↦ by
    have hnorm : ‖w‖ = 1 := by rw [(sub_eq_zero.mp h0).symm, norm_one]
    have hlt : ‖w‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hw
    linarith
  exact ((differentiableAt_const 1).div ((differentiableAt_const 1).sub differentiableAt_id)
    hw1).sub (differentiableAt_const 1)

private lemma real_hasSum_of_complex_ball {h : ℂ → ℂ} (a : ℕ → ℝ) (L : ℝ) {t : ℝ} (ht : |t| < 1)
    (hh_an : AnalyticAt ℂ h 0) (hh_diff : DifferentiableOn ℂ h (Metric.ball (0 : ℂ) 1))
    (hcoeff : ∀ n, PowerSeries.coeff n (TauCeti.taylorSeries h 0) = ((a n : ℂ) / (n.factorial : ℂ)))
    (hval : h (t : ℂ) = (L : ℂ)) : HasSum (fun n : ℕ ↦ a n * t ^ n / (n.factorial : ℝ)) L := by
  have hz : (t : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by simpa [Metric.mem_ball, dist_zero_right] using ht
  have hsumC : HasSum (fun n : ℕ ↦ (((a n * t ^ n / (n.factorial : ℝ)) : ℝ) : ℂ)) (L : ℂ) := by
    rw [← hval]
    refine (Complex.hasSum_taylorSeries_on_ball hh_diff hz).congr_fun fun n ↦ ?_
    have hc : (n.factorial : ℂ)⁻¹ * iteratedDeriv n h 0 =
        PowerSeries.coeff n (TauCeti.taylorSeries h 0) := by
      rw [hh_an.hasFPowerSeriesAt.coeff_taylorSeries,
        FormalMultilinearSeries.coeff_ofScalars, div_eq_inv_mul]
    rw [sub_zero, smul_eq_mul, smul_eq_mul, mul_left_comm, hc, hcoeff n]
    push_cast
    ring
  have hRe := Complex.hasSum_re hsumC
  rw [Complex.ofReal_re] at hRe
  exact hRe.congr_fun fun _ ↦ Complex.ofReal_re _

namespace Real

/-- Convergent real exponential generating series
$\sum_{n=0}^{\infty} L(n, k) \frac{t^n}{n!} = \frac{1}{k!} \bigl(\frac{1}{1 - t} - 1\bigr)^k$
for $|t| < 1$. -/
theorem hasSum_lah_div_factorial (k : ℕ) {t : ℝ} (ht : |t| < 1) :
    HasSum (fun n : ℕ ↦ (Nat.lah n k : ℝ) * t ^ n / (n.factorial : ℝ))
      ((1 / (1 - t) - 1) ^ k / (k.factorial : ℝ)) := by
  let u : ℂ → ℂ := fun w ↦ 1 / (1 - w) - 1
  have hu_an : AnalyticAt ℂ u 0 :=
    (analyticAt_const.div (analyticAt_const.sub analyticAt_id) (by simp)).sub analyticAt_const
  have hts : TauCeti.taylorSeries (u ^ k) 0 = (k.factorial : ℂ) • PowerSeries.lahPow ℂ k := by
    rw [TauCeti.taylorSeries_pow hu_an k, taylorSeries_complex_inv_one_sub_sub_one,
      PowerSeries.invOneSubPow_one_sub_one_pow_eq_factorial_smul_lahPow]
  have hk0 : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hsum := real_hasSum_of_complex_ball (h := u ^ k)
    (fun n ↦ (k.factorial : ℝ) * (Nat.lah n k : ℝ)) ((1 / (1 - t) - 1) ^ k) ht (hu_an.pow k)
    (fun _ hw ↦ ((differentiableAt_inv_one_sub_sub_one hw).pow k).differentiableWithinAt)
    (fun n ↦ by
      rw [hts, PowerSeries.coeff_smul, PowerSeries.coeff_lahPow, smul_eq_mul, eq_ratCast]
      push_cast
      ring)
    (by simp only [u, Pi.pow_apply]; push_cast; rfl)
  exact (hsum.div_const (k.factorial : ℝ)).congr_fun fun _ ↦ by field_simp [hk0]

/-- Convergent real exponential generating series
$\sum_{n=0}^{\infty} LB_n(x) \frac{t^n}{n!} = \exp\!\bigl(x \bigl(\frac{1}{1 - t} - 1\bigr)\bigr)$
of `Polynomial.lahBellPoly` for $|t| < 1$. -/
theorem hasSum_lahBellPoly_div_factorial (x : ℝ) {t : ℝ} (ht : |t| < 1) :
    HasSum (fun n : ℕ ↦ (Polynomial.lahBellPoly ℝ n).eval x * t ^ n / (n.factorial : ℝ))
      (Real.exp (x * (1 / (1 - t) - 1))) := by
  let u : ℂ → ℂ := fun w ↦ (x : ℂ) * (1 / (1 - w) - 1)
  have hu0_an : AnalyticAt ℂ (fun w : ℂ ↦ 1 / (1 - w) - 1) 0 :=
    (analyticAt_const.div (analyticAt_const.sub analyticAt_id) (by simp)).sub analyticAt_const
  have hu_an : AnalyticAt ℂ u 0 := analyticAt_const.mul hu0_an
  have hu0 : u 0 = 0 := by simp [u]
  have hts : TauCeti.taylorSeries (fun w ↦ Complex.exp (u w)) 0 =
      PowerSeries.mk fun n ↦
        algebraMap ℚ ℂ (1 / (n.factorial : ℚ)) * (Polynomial.lahBellPoly ℂ n).eval (x : ℂ) := by
    have hu_ts : TauCeti.taylorSeries u 0 =
        PowerSeries.C (x : ℂ) * ((PowerSeries.invOneSubPow ℂ 1 : ℂ⟦X⟧) - 1) := by
      change TauCeti.taylorSeries ((fun _ : ℂ ↦ (x : ℂ)) * (fun w : ℂ ↦ 1 / (1 - w) - 1)) 0 = _
      rw [TauCeti.taylorSeries_mul analyticAt_const hu0_an, TauCeti.taylorSeries_const,
        taylorSeries_complex_inv_one_sub_sub_one]
    have hcomp := TauCeti.taylorSeries_comp (F := Complex.exp) (φ := u) (a := 0)
      (hu0.symm ▸ analyticAt_cexp) hu_an
    rw [hu0, map_zero, sub_zero, taylorSeries_complex_exp_zero, hu_ts,
      PowerSeries.subst_exp_C_mul_invOneSubPow_sub_one] at hcomp
    exact hcomp
  exact real_hasSum_of_complex_ball (h := fun w ↦ Complex.exp (u w))
    (fun n ↦ (Polynomial.lahBellPoly ℝ n).eval x) (Real.exp (x * (1 / (1 - t) - 1))) ht
    (analyticAt_cexp.comp_of_eq hu_an hu0)
    (fun w hw ↦ (Complex.differentiable_exp.differentiableAt.comp w
      ((differentiableAt_const (x : ℂ)).mul
        (differentiableAt_inv_one_sub_sub_one hw))).differentiableWithinAt)
    (fun n ↦ by
      rw [hts, PowerSeries.coeff_mk, eq_ratCast, Polynomial.eval_lahBellPoly,
        Polynomial.eval_lahBellPoly]
      push_cast
      ring)
    (by simp only [u]; rw [Complex.ofReal_exp]; congr 1; push_cast; rfl)

end Real

end LahAnalytic

/-! ### Exponential partial and complete Bell polynomial identities -/

namespace Combinatorics

/-- Sharp support congruence for `incompleteBellPoly`: $B_{n, k}(x)$ depends only on
$x_1, \dots, x_{n - k + 1}$, without requiring $1 \le k \le n$. -/
theorem incompleteBellPoly_congr_sharp {R : Type*} [CommSemiring R] {n k : ℕ} {x y : ℕ → R}
    (h : ∀ j, 1 ≤ j → j ≤ n - k + 1 → x j = y j) :
    incompleteBellPoly n k x = incompleteBellPoly n k y := by
  rcases k with _ | k
  · cases n <;> rfl
  · rcases lt_or_ge n (k + 1) with hlt | hle
    · rw [incompleteBellPoly_eq_zero_of_lt hlt, incompleteBellPoly_eq_zero_of_lt hlt]
    · exact incompleteBellPoly_congr_sub (Nat.succ_pos k) hle h

/-- Comtet's multinomial expansion of `incompleteBellPoly n k x` over a filtered `piFinset` for
`k ≤ n`. -/
theorem incompleteBellPoly_eq_sum_multinomial {R : Type*} [CommRing R] [Algebra ℚ R] {n k : ℕ}
    (hkn : k ≤ n) (x : ℕ → R) :
    incompleteBellPoly n k x =
      ∑ c ∈ (Fintype.piFinset fun _ : Fin (n - k + 1) ↦ Finset.range (k + 1)).filter
          (fun c ↦ (∑ i, c i = k) ∧ (∑ i : Fin (n - k + 1), (i.val + 1) * c i = n)),
        algebraMap ℚ R ((n.factorial : ℚ) / (∏ i, ((c i).factorial : ℚ))) *
          ∏ i : Fin (n - k + 1),
            (algebraMap ℚ R (1 / (((i.val + 1).factorial : ℚ))) * x (i.val + 1)) ^ c i := by
  rw [incompleteBellPoly_eq_sum_fin hkn x]
  have hset :
      (Finset.finAntidiagonal (n - k + 1) k).filter
          (fun c ↦ ∑ j : Fin (n - k + 1), (j.val + 1) * c j = n) =
        (Fintype.piFinset fun _ : Fin (n - k + 1) ↦ range (k + 1)).filter
          (fun c ↦ (∑ i, c i = k) ∧ (∑ i : Fin (n - k + 1), (i.val + 1) * c i = n)) := by
    ext c
    simp only [mem_filter, mem_finAntidiagonal, Fintype.mem_piFinset, mem_range]
    refine ⟨fun ⟨hs, hn⟩ ↦ ⟨fun i ↦ Nat.lt_succ_of_le ?_, hs, hn⟩,
      fun ⟨_, hs, hn⟩ ↦ ⟨hs, hn⟩⟩
    rw [← hs]
    exact single_le_sum (fun j _ ↦ Nat.zero_le (c j)) (mem_univ i)
  rw [hset]
  simp only [one_div]

end Combinatorics

section PowerSeriesBell

open Combinatorics

variable {R : Type*} [CommRing R] [Algebra ℚ R]

private lemma expGenSeries_factorial_coeff_eq {f : R⟦X⟧}
    (hf : PowerSeries.constantCoeff f = 0) :
    PowerSeries.expGenSeries (fun j ↦ (j.factorial : R) * PowerSeries.coeff j f) = f := by
  ext m
  cases m with
  | zero => simpa using hf.symm
  | succ m =>
    simp only [PowerSeries.coeff_expGenSeries_succ, ← mul_assoc, ← map_natCast (algebraMap ℚ R),
      ← map_mul]
    rw [inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m + 1))), map_one, one_mul]

/-- Formal EGF `[X^n]((1/k!) f^k) = (1/n!) B_{n, k}(1! [X^1]f, 2! [X^2]f, ...)` when `f(0) = 0`. -/
theorem PowerSeries.coeff_pow_eq_incompleteBellPoly {f : R⟦X⟧}
    (hf : PowerSeries.constantCoeff f = 0) (n k : ℕ) :
    PowerSeries.coeff n (algebraMap ℚ R (1 / (k.factorial : ℚ)) • f ^ k) =
      algebraMap ℚ R (1 / (n.factorial : ℚ)) *
        incompleteBellPoly n k (fun j ↦ (j.factorial : R) * PowerSeries.coeff j f) := by
  simpa only [one_div, expGenSeries_factorial_coeff_eq hf] using
    PowerSeries.coeff_inv_factorial_smul_expGenSeries_pow n k
      (fun j ↦ (j.factorial : R) * PowerSeries.coeff j f)

/-- Faà di Bruno formula `[X^n] exp(f) = (1/n!) B_n(1! [X^1]f, 2! [X^2]f, ...)` when `f(0) = 0`. -/
theorem PowerSeries.coeff_subst_exp_eq_completeBellPoly {f : R⟦X⟧}
    (hf : PowerSeries.constantCoeff f = 0) (n : ℕ) :
    PowerSeries.coeff n ((PowerSeries.exp R).subst f) = algebraMap ℚ R (1 / (n.factorial : ℚ)) *
      completeBellPoly n (fun j ↦ (j.factorial : R) * PowerSeries.coeff j f) := by
  conv_lhs => rw [← expGenSeries_factorial_coeff_eq hf]
  rw [PowerSeries.subst_exp_expGenSeries_eq_completeBellSeries,
    PowerSeries.coeff_completeBellSeries, one_div]

end PowerSeriesBell

namespace Combinatorics

section PartialBellSpecializations

private lemma incompleteBellPoly_factorial_rat (n k : ℕ) :
    incompleteBellPoly n k (fun j ↦ (j.factorial : ℚ)) = (Nat.lah n k : ℚ) := by
  let f : ℚ⟦X⟧ := (PowerSeries.invOneSubPow ℚ 1 : ℚ⟦X⟧) - 1
  have h1 := PowerSeries.coeff_pow_eq_incompleteBellPoly (f := f) (by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    simp [f, PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose]) n k
  rw [← PowerSeries.lahPow_eq_inv_factorial_smul_pow, PowerSeries.coeff_lahPow] at h1
  simp only [eq_ratCast, Rat.cast_id] at h1
  rw [show incompleteBellPoly n k (fun j ↦ (j.factorial : ℚ) * PowerSeries.coeff j f) =
      incompleteBellPoly n k (fun j ↦ (j.factorial : ℚ)) from
    incompleteBellPoly_congr_sharp fun j hj1 _ ↦ by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hj1
      simp [f, PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose]] at h1
  field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)] at h1
  exact h1.symm

/-- Evaluating `incompleteBellPoly n k` on $x_j = j!$ yields `Nat.lah n k`. -/
theorem incompleteBellPoly_factorial {R : Type*} [CommSemiring R] (n k : ℕ) :
    incompleteBellPoly n k (fun j ↦ (j.factorial : R)) = (Nat.lah n k : R) := by
  have hnat : incompleteBellPoly n k (fun j ↦ j.factorial) = Nat.lah n k := by
    apply Nat.cast_injective (R := ℚ)
    simpa [incompleteBellPoly_factorial_rat] using
      map_incompleteBellPoly (Nat.castRingHom ℚ) n k (fun j ↦ j.factorial)
  simpa [hnat] using (map_incompleteBellPoly (Nat.castRingHom R) n k (fun j ↦ j.factorial)).symm

/-- Evaluating `completeBellPoly n` on $x_j = j!$ yields `Nat.lahBell n`. -/
theorem completeBellPoly_factorial {R : Type*} [CommSemiring R] (n : ℕ) :
    completeBellPoly n (fun j ↦ (j.factorial : R)) = (Nat.lahBell n : R) := by
  rw [completeBellPoly_def, Nat.lahBell_def, Nat.cast_sum]
  exact sum_congr rfl fun k _ ↦ incompleteBellPoly_factorial n k

end PartialBellSpecializations

/-! ### Mixed forward difference identities over `TauCeti.fwdDiffList` -/

section FwdDiffListIdentities

/-- Mixed forward differences commute with finite sums. -/
@[simp] theorem fwdDiffList_finsetSum {M G α : Type*} [AddCommMonoid M] [AddCommGroup G]
    (l : List M) (s : Finset α) (f : α → M → G) :
    TauCeti.fwdDiffList l (∑ k ∈ s, f k) = ∑ k ∈ s, TauCeti.fwdDiffList l (f k) := by
  induction l with
  | nil => simp [TauCeti.fwdDiffList_nil]
  | cons h t ih =>
    rw [TauCeti.fwdDiffList_cons, ih, fwdDiff_finsetSum]
    simp_rw [TauCeti.fwdDiffList_cons]

/-- Multiplicative eigenfunction identity for `TauCeti.fwdDiffList`. -/
theorem fwdDiffList_of_map_add_eq_mul {M R : Type*} [AddCommMonoid M] [CommRing R]
    (l : List M) {φ : M → R} (hφ : ∀ a b, φ (a + b) = φ a * φ b) (x : M) :
    TauCeti.fwdDiffList l φ x = (l.map fun h ↦ φ h - 1).prod * φ x := by
  induction l generalizing x with
  | nil => simp [TauCeti.fwdDiffList_nil]
  | cons h t ih =>
    rw [TauCeti.fwdDiffList_cons, fwdDiff, ih (x + h), ih x, hφ x h, List.map_cons, List.prod_cons]
    ring

/-- Real power specialization of `TauCeti.fwdDiffList` for `t < 1`. -/
theorem fwdDiffList_inv_one_sub_rpow {t : ℝ} (ht : t < 1) (l : List ℝ) (x : ℝ) :
    TauCeti.fwdDiffList l (fun z : ℝ ↦ ((1 - t)⁻¹ : ℝ) ^ z) x =
      (l.map fun h ↦ ((1 - t)⁻¹ : ℝ) ^ h - 1).prod * ((1 - t)⁻¹ : ℝ) ^ x :=
  fwdDiffList_of_map_add_eq_mul l (fun a b ↦ Real.rpow_add (inv_pos.mpr (sub_pos.mpr ht)) a b) x

private lemma fwdDiffList_pow_eq_zero_of_lt {R : Type*} [CommRing R] {j : ℕ} {l : List R}
    (hj : j < l.length) : TauCeti.fwdDiffList l (fun x : R ↦ x ^ j) = 0 := by
  induction l generalizing j with
  | nil => exact absurd hj (Nat.not_lt_zero j)
  | cons h t ih =>
    have hdiff : fwdDiff h (fun x : R ↦ x ^ j) =
        ∑ i ∈ range j, ((j.choose i : R) * h ^ (j - i)) • (fun x : R ↦ x ^ i) := by
      ext x
      simp only [fwdDiff, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [add_pow x h j, sum_range_succ, Nat.sub_self, pow_zero, mul_one, Nat.choose_self,
        Nat.cast_one, mul_one, add_sub_cancel_right]
      exact sum_congr rfl fun _ _ ↦ by ring
    rw [TauCeti.fwdDiffList_cons_eq_fwdDiffList_fwdDiff, hdiff, fwdDiffList_finsetSum]
    exact sum_eq_zero fun i hi ↦ by
      have hi' : i < t.length := lt_of_lt_of_le (mem_range.mp hi) (Nat.lt_succ_iff.mp hj)
      rw [show (((j.choose i : R) * h ^ (j - i)) • (fun x : R ↦ x ^ i)) =
        (fun x : R ↦ ((j.choose i : R) * h ^ (j - i)) • x ^ i) from rfl,
        TauCeti.fwdDiffList_const_smul, ih hi']
      ext x
      simp

end FwdDiffListIdentities

end Combinatorics

section FwdDiffListPolyAnalytic

open Combinatorics

/-- Any mixed forward difference along `l` annihilates polynomial functions of
`natDegree < l.length`. -/
theorem Polynomial.fwdDiffList_eval_eq_zero_of_natDegree_lt {R : Type*} [CommRing R] {p : R[X]}
    {l : List R} (hp : p.natDegree < l.length) :
    TauCeti.fwdDiffList l (fun x : R ↦ p.eval x) = 0 := by
  have heval : (fun x : R ↦ p.eval x) = ∑ j ∈ range l.length, p.coeff j • (fun x : R ↦ x ^ j) := by
    ext x
    rw [Polynomial.eval_eq_sum_range' hp x, Finset.sum_apply]
    simp [smul_eq_mul]
  rw [heval, fwdDiffList_finsetSum]
  exact sum_eq_zero fun j hj ↦ by
    rw [show (p.coeff j • (fun x : R ↦ x ^ j)) = (fun x : R ↦ p.coeff j • x ^ j) from rfl,
      TauCeti.fwdDiffList_const_smul, fwdDiffList_pow_eq_zero_of_lt (mem_range.mp hj)]
    ext x
    simp

private lemma natDegree_ascPochhammer_le (R : Type*) [Semiring R] (n : ℕ) :
    (ascPochhammer R n).natDegree ≤ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ascPochhammer_succ_right]
    refine le_trans Polynomial.natDegree_mul_le (Nat.add_le_add ih ?_)
    exact le_trans (Polynomial.natDegree_add_le _ _)
      (max_le Polynomial.natDegree_X_le (by rw [Polynomial.natDegree_natCast]; exact Nat.zero_le 1))

/-- Any mixed forward difference along `l` annihilates `ascPochhammer R n` whenever
`n < l.length`. -/
theorem Combinatorics.fwdDiffList_ascPochhammer_eq_zero_of_lt {R : Type*} [CommRing R] {n : ℕ}
    {l : List R} (hnl : n < l.length) :
    TauCeti.fwdDiffList l (fun x : R ↦ (ascPochhammer R n).eval x) = 0 :=
  Polynomial.fwdDiffList_eval_eq_zero_of_natDegree_lt
    (lt_of_le_of_lt (natDegree_ascPochhammer_le R n) hnl)

private lemma eval_neg_descPochhammer_real (n : ℕ) (z : ℝ) :
    (descPochhammer ℝ n).eval (-z) = (-1 : ℝ) ^ n * (ascPochhammer ℝ n).eval z := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [descPochhammer_succ_right, ascPochhammer_succ_right]
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_X,
      Polynomial.eval_natCast, ih, pow_succ]
    ring

/-- Convergent real rising-factorial binomial series for `|t| < 1`. -/
theorem Real.hasSum_ascPochhammer_div_factorial {t : ℝ} (ht : |t| < 1) (z : ℝ) :
    HasSum (fun n : ℕ ↦ (ascPochhammer ℝ n).eval z * t ^ n / (n.factorial : ℝ))
      (((1 - t)⁻¹ : ℝ) ^ z) := by
  have hsum := Real.hasSum_choose_mul_pow (a := -z) (by simpa using ht : |-t| < 1)
  have hpos : 0 ≤ 1 - t := by linarith [(abs_lt.mp ht).2]
  rw [← sub_eq_add_neg, Real.rpow_neg hpos, ← Real.inv_rpow hpos] at hsum
  refine hsum.congr_fun fun n ↦ ?_
  have hch := PowerSeries.factorial_mul_coeff_binomialSeries (-z) n
  rw [PowerSeries.binomialSeries_coeff, smul_eq_mul, mul_one, eval_neg_descPochhammer_real] at hch
  have hch' : Ring.choose (-z) n = (-1 : ℝ) ^ n * (ascPochhammer ℝ n).eval z / (n.factorial : ℝ) :=
    (eq_div_iff (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))).mpr (by linarith)
  rw [← neg_one_mul t, mul_pow, hch', show ((-1 : ℝ) ^ n * (ascPochhammer ℝ n).eval z /
      (n.factorial : ℝ)) * ((-1 : ℝ) ^ n * t ^ n) =
    ((-1 : ℝ) ^ n * (-1 : ℝ) ^ n) * ((ascPochhammer ℝ n).eval z * t ^ n / (n.factorial : ℝ)) by
    ring, ← mul_pow]
  simp

/-- Convergent rising-factorial exponential generating series of `TauCeti.fwdDiffList` for
`|t| < 1`. -/
theorem Real.hasSum_fwdDiffList_ascPochhammer_div_factorial {t : ℝ} (ht : |t| < 1)
    (l : List ℝ) (x : ℝ) :
    HasSum (fun n : ℕ ↦
        TauCeti.fwdDiffList l (fun z : ℝ ↦ (ascPochhammer ℝ n).eval z) x * t ^ n /
          (n.factorial : ℝ))
      (TauCeti.fwdDiffList l (fun z : ℝ ↦ ((1 - t)⁻¹ : ℝ) ^ z) x) := by
  induction l generalizing x with
  | nil => simpa [TauCeti.fwdDiffList_nil] using Real.hasSum_ascPochhammer_div_factorial ht x
  | cons h l ih =>
    simpa only [TauCeti.fwdDiffList_cons, fwdDiff, sub_mul, sub_div] using
      (ih (x + h)).sub (ih x)

end FwdDiffListPolyAnalytic

/- Concrete non-vacuity witness over `ℚ`. -/
example :
    ∃ x : ℕ → ℚ, x 1 = 2 ∧ x 2 = 5 ∧ x 3 = 7 ∧
      Combinatorics.incompleteBellPoly 3 2 x = 30 ∧
      Combinatorics.completeBellPoly 3 x = 45 ∧ Nat.lahBell 3 = 13 ∧
      (Polynomial.bellPoly ℚ 3).eval 2 = 22 ∧ (Polynomial.lahBellPoly ℚ 3).eval 2 = 44 ∧
      TauCeti.fwdDiffList [1, 2] (fun z : ℚ ↦ (ascPochhammer ℚ 2).eval z) 0 = 4 := by
  open Combinatorics in
  let x : ℕ → ℚ := fun j ↦ match j with | 1 => 2 | 2 => 5 | 3 => 7 | _ => 0
  have hp32 : incompleteBellPoly 3 2 x = 30 := by
    rw [incompleteBellPoly_succ_succ, sum_range_succ, sum_range_succ, sum_range_one]
    rw [incompleteBellPoly_one (by decide), incompleteBellPoly_one (by decide),
      incompleteBellPoly_zero_succ]
    norm_num [x]
  have hc3 : completeBellPoly 3 x = 45 := by
    rw [completeBellPoly_def, sum_range_succ, sum_range_succ, sum_range_succ, sum_range_one,
      incompleteBellPoly_succ_zero, incompleteBellPoly_one (by decide), hp32,
      incompleteBellPoly_self]
    norm_num [x]
  have hb3 : (Polynomial.bellPoly ℚ 3).eval 2 = 22 := by
    rw [Polynomial.eval_bellPoly, sum_range_succ, sum_range_succ, sum_range_succ, sum_range_one]
    simp only [Nat.stirlingSecond_succ_zero, Nat.stirlingSecond_succ_succ, Nat.stirlingSecond_self]
    norm_num
  have hlbp3 : (Polynomial.lahBellPoly ℚ 3).eval 2 = 44 := by
    rw [Polynomial.eval_lahBellPoly, sum_range_succ, sum_range_succ, sum_range_succ, sum_range_one]
    simp only [Nat.lah_succ_zero, Nat.lah_succ_succ, Nat.lah_self]
    norm_num
  have hlb3 : Nat.lahBell 3 = 13 := by
    simp [Nat.lahBell_def, Finset.sum_range_succ, Nat.lah_succ_succ, Nat.lah_succ_zero]
  have hmfd : TauCeti.fwdDiffList [1, 2] (fun z : ℚ ↦ (ascPochhammer ℚ 2).eval z) 0 = 4 := by
    rw [TauCeti.fwdDiffList_cons, TauCeti.fwdDiffList_cons, TauCeti.fwdDiffList_nil]
    simp only [fwdDiff, ascPochhammer_succ_right, ascPochhammer_zero, Polynomial.eval_mul,
      Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_natCast]
    norm_num
  exact ⟨x, rfl, rfl, rfl, hp32, hc3, hlb3, hb3, hlbp3, hmfd⟩
