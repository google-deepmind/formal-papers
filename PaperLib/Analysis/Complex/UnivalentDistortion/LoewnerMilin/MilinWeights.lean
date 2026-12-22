module

public import PaperLib.Analysis.Complex.UnivalentDistortion.LoewnerMilin.AskeyGasper

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Polynomial

/-!
# de Branges Weight System for Milin's Logarithmic Coefficient Functional

Constructs de Branges' weight functions `Real.deBrangesWeight` $\tau_{r, k}(t)$ ($1 \le k \le r$)
via the integral representation
$\tau_{r, k}(t) = k \int_0^{e^{-t}} x^{k-1} \sum_{j=0}^{r-k} P_j^{(2k, 0)}(1 - 2x)\,dx$
and proves all analytic and differential properties required for the subordination-chain proof of
Milin's inequality: derivative formula, monotonicity $\tau_{r, k}'(t) \le 0$ on $[0, \infty)$ from
Askey-Gasper positivity, nonnegativity, the coupled difference-differential identity
$\tau_{r, k}(t) - \tau_{r, k+1}(t) = -\tau_{r, k}'(t)/k - \tau_{r, k+1}'(t)/(k + 1)$, initial
values $\tau_{r, k}(0) = r + 1 - k$, exponential decay at $+\infty$, and uniform quadratic Taylor
remainder bounds on $[0, \infty)$.

## Main declarations

* `Real.deBrangesWeight`, `Real.deBrangesWeight_def`, `Real.deBrangesWeight_zero_right`,
  `Real.deBrangesWeight_eq_zero_of_lt`, `Real.deBrangesWeight_self`: definition and boundary index
  formulas for de Branges' weight system.
* `Real.hasDerivAt_deBrangesWeight`, `Real.deriv_deBrangesWeight_nonpos`,
  `Real.deBrangesWeight_nonneg`: derivative formula and positivity/monotonicity on `[0, ∞)`.
* `Real.deBrangesWeight_sub_succ`, `Real.deBrangesWeight_zero`: coupled ODE and initial values
  `deBrangesWeight r k 0 = ((r + 1 - k : ℕ) : ℝ)`.
* `Real.deBrangesWeight_le_mul_exp_neg`, `Real.tendsto_deBrangesWeight_atTop`,
  `Real.exists_taylor_bound_deBrangesWeight`: exponential decay and uniform second-order Taylor
  remainder estimate on `[0, ∞)`.
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory Polynomial Set
open scoped Topology

namespace Real

private lemma nat_choose_succ_mul_aux (A q : ℕ) :
    ((q + 1 : ℕ) : ℝ) * (A.choose (q + 1) : ℝ) =
      (((A - q : ℕ) : ℝ)) * (A.choose q : ℝ) := by
  rcases lt_or_ge A (q + 1) with hlt | hge
  · have h1 : A.choose (q + 1) = 0 := Nat.choose_eq_zero_of_lt hlt
    have h2 : A - q = 0 := by omega
    simp [h1, h2]
  · have hf1 := Nat.choose_mul_factorial_mul_factorial hge
    have hf2 := Nat.choose_mul_factorial_mul_factorial (Nat.le_of_succ_le hge)
    have hsub : A - q = (A - (q + 1)) + 1 := by omega
    have hfac1 : (q + 1).factorial = (q + 1) * q.factorial := Nat.factorial_succ q
    have hfac2 : (A - q).factorial = (A - q) * (A - (q + 1)).factorial := by
      rw [hsub, Nat.factorial_succ, ← hsub]
    have hmul : (q + 1) * A.choose (q + 1) * (q.factorial * (A - (q + 1)).factorial) =
        (A - q) * A.choose q * (q.factorial * (A - (q + 1)).factorial) := by
      calc
        (q + 1) * A.choose (q + 1) * (q.factorial * (A - (q + 1)).factorial)
            = A.choose (q + 1) * (q + 1).factorial * (A - (q + 1)).factorial := by
              rw [hfac1]
              ring
        _ = A.factorial := hf1
        _ = A.choose q * q.factorial * (A - q).factorial := hf2.symm
        _ = (A - q) * A.choose q * (q.factorial * (A - (q + 1)).factorial) := by
              rw [hfac2]
              ring
    exact_mod_cast Nat.eq_of_mul_eq_mul_right
      (Nat.mul_pos (Nat.factorial_pos q) (Nat.factorial_pos _)) hmul

private lemma nat_choose_top_succ_aux (A r : ℕ) (hr : r ≤ A + 1) :
    (((A + 1 - r : ℕ) : ℝ)) * ((A + 1).choose r : ℝ) =
      (((A + 1 : ℕ) : ℝ)) * (A.choose r : ℝ) := by
  rcases eq_or_lt_of_le hr with rfl | hlt
  · simp
  · have hrA : r ≤ A := Nat.lt_succ_iff.mp hlt
    have hf1 := Nat.choose_mul_factorial_mul_factorial hr
    have hf2 := Nat.choose_mul_factorial_mul_factorial hrA
    have hsub : A + 1 - r = (A - r) + 1 := by omega
    have hfac1 : (A + 1).factorial = (A + 1) * A.factorial := Nat.factorial_succ A
    have hfac2 : (A + 1 - r).factorial = (A + 1 - r) * (A - r).factorial := by
      rw [hsub, Nat.factorial_succ, ← hsub]
    have hmul : (A + 1 - r) * (A + 1).choose r * (r.factorial * (A - r).factorial) =
        (A + 1) * A.choose r * (r.factorial * (A - r).factorial) := by
      calc
        (A + 1 - r) * (A + 1).choose r * (r.factorial * (A - r).factorial)
            = (A + 1).choose r * r.factorial * (A + 1 - r).factorial := by
              rw [hfac2]
              ring
        _ = (A + 1).factorial := hf1
        _ = (A + 1) * (A.choose r * r.factorial * (A - r).factorial) := by
              rw [hfac1, hf2]
        _ = (A + 1) * A.choose r * (r.factorial * (A - r).factorial) := by ring
    exact_mod_cast Nat.eq_of_mul_eq_mul_right
      (Nat.mul_pos (Nat.factorial_pos r) (Nat.factorial_pos _)) hmul

/-- **de Branges' weight functions** $\tau_{r, k}(t)$ (`1 ≤ k ≤ r`, vanishing outside this range),
defined for `t : ℝ` by the integral representation
$\tau_{r, k}(t) = k \int_0^{e^{-t}} x^{k-1} \sum_{j=0}^{r-k} P_j^{(2k, 0)}(1 - 2x)\,dx$. -/
noncomputable def deBrangesWeight (r k : ℕ) (t : ℝ) : ℝ :=
  if 1 ≤ k ∧ k ≤ r then
    (k : ℝ) * ∫ x in (0 : ℝ)..Real.exp (-t),
      x ^ (k - 1) * ∑ j ∈ Finset.range (r - k + 1),
        (Polynomial.jacobiPoly ℝ (2 * (k : ℝ)) 0 j).eval (1 - 2 * x)
  else 0

/-- Definitional formula for `Real.deBrangesWeight`. -/
theorem deBrangesWeight_def (r k : ℕ) (t : ℝ) :
    deBrangesWeight r k t =
      if 1 ≤ k ∧ k ≤ r then
        (k : ℝ) * ∫ x in (0 : ℝ)..Real.exp (-t),
          x ^ (k - 1) * ∑ j ∈ Finset.range (r - k + 1),
            (Polynomial.jacobiPoly ℝ (2 * (k : ℝ)) 0 j).eval (1 - 2 * x)
      else 0 :=
  rfl

/-- Vanishing of `Real.deBrangesWeight` at `k = 0`. -/
@[simp]
theorem deBrangesWeight_zero_right (r : ℕ) (t : ℝ) :
    deBrangesWeight r 0 t = 0 := by
  simp [deBrangesWeight_def]

/-- Vanishing of `Real.deBrangesWeight r k` when `r < k`. -/
theorem deBrangesWeight_eq_zero_of_lt {r k : ℕ} (h : r < k) (t : ℝ) :
    deBrangesWeight r k t = 0 := by
  have hnot : ¬ (1 ≤ k ∧ k ≤ r) := by omega
  simp only [deBrangesWeight_def, hnot, ↓reduceIte]

private noncomputable def deBrangesWeightPoly (r k : ℕ) : ℝ[X] :=
  if 1 ≤ k ∧ k ≤ r then
    ∑ m ∈ Finset.range (r - k + 1),
      C (((k : ℝ) / (((k + m : ℕ) : ℝ))) *
        ((∑ j ∈ Finset.range (r - k + 1),
          (jacobiPoly ℝ (2 * (k : ℝ)) 0 j).comp (1 - C 2 * X)).coeff m)) *
        X ^ (k + m)
  else 0

private lemma deBrangesWeight_eq_eval_poly (r k : ℕ) (t : ℝ) :
    deBrangesWeight r k t = (deBrangesWeightPoly r k).eval (Real.exp (-t)) := by
  rw [deBrangesWeight_def, deBrangesWeightPoly]
  split_ifs with hk
  · let Q : ℝ[X] := ∑ j ∈ Finset.range (r - k + 1),
      (jacobiPoly ℝ (2 * (k : ℝ)) 0 j).comp (1 - C 2 * X)
    have hQ_deg : Q.natDegree ≤ r - k := by
      dsimp only [Q]
      refine (natDegree_sum_le _ _).trans (Finset.sup_le fun j hj ↦ ?_)
      have hjn : j ≤ r - k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hlin : (1 - C (2 : ℝ) * X).natDegree ≤ 1 := by
        refine (natDegree_sub_le _ _).trans (max_le (by simp) ?_)
        exact (natDegree_C_mul_le _ _).trans (by simp)
      exact (natDegree_comp.trans_le
        (Nat.mul_le_mul (natDegree_jacobiPoly_le ℝ _ _ j) hlin)).trans (by omega)
    have hQ_eq : ∀ x : ℝ,
        (∑ j ∈ Finset.range (r - k + 1),
          (jacobiPoly ℝ (2 * (k : ℝ)) 0 j).eval (1 - 2 * x)) =
        ∑ m ∈ Finset.range (r - k + 1), Q.coeff m * x ^ m := fun x ↦ by
      have h1 : (∑ j ∈ Finset.range (r - k + 1),
          (jacobiPoly ℝ (2 * (k : ℝ)) 0 j).eval (1 - 2 * x)) = Q.eval x := by
        dsimp only [Q]
        rw [eval_finsetSum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [eval_comp]
        simp
      rw [h1]
      nth_rw 1 [Q.as_sum_range' (r - k + 1) (Nat.lt_succ_of_le hQ_deg)]
      rw [eval_finsetSum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [eval_monomial]
    have hfun :
        (fun x : ℝ ↦ x ^ (k - 1) * ∑ j ∈ Finset.range (r - k + 1),
          (jacobiPoly ℝ (2 * (k : ℝ)) 0 j).eval (1 - 2 * x)) =
        fun x : ℝ ↦ ∑ m ∈ Finset.range (r - k + 1), Q.coeff m * x ^ (k - 1 + m) := by
      ext x
      rw [hQ_eq x, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [← mul_assoc, mul_comm (x ^ (k - 1)), mul_assoc, ← pow_add]
    rw [hfun, intervalIntegral.integral_finsetSum]
    · rw [Finset.mul_sum, eval_finsetSum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      have hden_m : ((k - 1 + m : ℕ) : ℝ) + 1 = ((k + m : ℕ) : ℝ) := by
        have hm_eq : k - 1 + m + 1 = k + m := by omega
        rw [← hm_eq]
        push_cast
        rfl
      rw [intervalIntegral.integral_const_mul, integral_pow, hden_m,
        show k - 1 + m + 1 = k + m by omega,
        zero_pow (by omega : k + m ≠ 0), sub_zero, eval_mul, eval_C, eval_pow, eval_X]
      ring
    · intro m _
      exact (continuous_const.mul (continuous_pow (k - 1 + m))).intervalIntegrable _ _
  · simp

/-- Top-index weight $\tau_{r, r}(t) = e^{-rt}$ for `1 ≤ r`. -/
theorem deBrangesWeight_self {r : ℕ} (hr : 1 ≤ r) (t : ℝ) :
    deBrangesWeight r r t = Real.exp (-(r : ℝ) * t) := by
  have hcond : 1 ≤ r ∧ r ≤ r := ⟨hr, le_rfl⟩
  simp only [deBrangesWeight_def, hcond, and_self, ↓reduceIte, Nat.sub_self, zero_add,
    Finset.range_one, Finset.sum_singleton, jacobiPoly_zero, eval_one, mul_one, integral_pow,
    show r - 1 + 1 = r by omega, zero_pow (by omega : r ≠ 0), sub_zero]
  have hr_den : ((r - 1 : ℕ) : ℝ) + 1 = (r : ℝ) := by
    have hr_eq : r - 1 + 1 = r := by omega
    nth_rw 2 [← hr_eq]
    push_cast
    rfl
  have hr_ne : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [hr_den, mul_div_cancel₀ _ hr_ne, ← exp_natCast_mul]
  congr 1
  ring

/-- Derivative of `Real.deBrangesWeight r k` for `1 ≤ k ≤ r`:
$\tau_{r, k}'(t) = -k e^{-kt} \sum_{j=0}^{r-k} P_j^{(2k, 0)}(1 - 2 e^{-t})$. -/
theorem hasDerivAt_deBrangesWeight {r k : ℕ} (hk1 : 1 ≤ k) (hkr : k ≤ r) (t : ℝ) :
    HasDerivAt (deBrangesWeight r k)
      (-(k : ℝ) * Real.exp (-(k : ℝ) * t) *
        ∑ j ∈ Finset.range (r - k + 1),
          (Polynomial.jacobiPoly ℝ (2 * (k : ℝ)) 0 j).eval (1 - 2 * Real.exp (-t))) t := by
  let g : ℝ → ℝ := fun x ↦ x ^ (k - 1) * ∑ j ∈ Finset.range (r - k + 1),
    (Polynomial.jacobiPoly ℝ (2 * (k : ℝ)) 0 j).eval (1 - 2 * x)
  have hg_cont : Continuous g := by
    refine (continuous_pow (k - 1)).mul (continuous_finsetSum _ fun j _ ↦ ?_)
    exact (Polynomial.jacobiPoly ℝ (2 * (k : ℝ)) 0 j).continuous.comp
      (continuous_const.sub (continuous_const.mul continuous_id))
  have hftc : HasDerivAt (fun u : ℝ ↦ ∫ x in (0 : ℝ)..u, g x) (g (Real.exp (-t)))
      (Real.exp (-t)) :=
    intervalIntegral.integral_hasDerivAt_right (hg_cont.intervalIntegrable 0 (Real.exp (-t)))
      (hg_cont.stronglyMeasurableAtFilter volume (𝓝 (Real.exp (-t)))) hg_cont.continuousAt
  have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t :=
    (((hasDerivAt_id' t).fun_neg).exp).congr_deriv (by ring)
  have hcomp := (hftc.comp t hexp).const_mul (k : ℝ)
  change HasDerivAt (fun s : ℝ ↦ (k : ℝ) * ∫ x in (0 : ℝ)..Real.exp (-s), g x)
    ((k : ℝ) * (g (Real.exp (-t)) * -Real.exp (-t))) t at hcomp
  have hfun : (fun s : ℝ ↦ (k : ℝ) * ∫ x in (0 : ℝ)..Real.exp (-s), g x) =
      deBrangesWeight r k := by
    ext s
    have hcond : 1 ≤ k ∧ k ≤ r := ⟨hk1, hkr⟩
    simp only [deBrangesWeight_def, hcond, and_self, ↓reduceIte]
    rfl
  rw [hfun] at hcomp
  refine hcomp.congr_deriv ?_
  dsimp only [g]
  have hexp_pow : (Real.exp (-t)) ^ (k - 1) * Real.exp (-t) = Real.exp (-(k : ℝ) * t) := by
    rw [← pow_succ, show k - 1 + 1 = k by omega, ← exp_natCast_mul]
    congr 1
    ring
  linear_combination
    -(k : ℝ) * (∑ j ∈ Finset.range (r - k + 1),
      (Polynomial.jacobiPoly ℝ (2 * (k : ℝ)) 0 j).eval (1 - 2 * Real.exp (-t))) * hexp_pow

/-- **Monotonicity of de Branges' weights:** for every `r k : ℕ` and every `t : ℝ` with `0 ≤ t`,
`deriv (deBrangesWeight r k) t ≤ 0`. -/
theorem deriv_deBrangesWeight_nonpos (r k : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    deriv (deBrangesWeight r k) t ≤ 0 := by
  by_cases hk : 1 ≤ k ∧ k ≤ r
  · rw [(hasDerivAt_deBrangesWeight hk.1 hk.2 t).deriv]
    have hexp_le : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hexp_pos : 0 < Real.exp (-t) := Real.exp_pos (-t)
    have hy : 1 - 2 * Real.exp (-t) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
    have hag := Polynomial.sum_jacobiPoly_two_mul_zero_eval_nonneg hk.1 (r - k)
      (1 - 2 * Real.exp (-t)) hy
    have hpos : 0 ≤ (k : ℝ) * Real.exp (-(k : ℝ) * t) := by positivity
    nlinarith
  · have hzero : deBrangesWeight r k = fun _ ↦ 0 := by
      ext s
      simp only [deBrangesWeight_def, hk, ↓reduceIte]
    rw [hzero, deriv_const]

/-- Nonnegativity `0 ≤ deBrangesWeight r k t` for all `r k : ℕ` and `0 ≤ t`. -/
theorem deBrangesWeight_nonneg (r k : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ deBrangesWeight r k t := by
  rw [deBrangesWeight_def]
  split_ifs with hk
  · refine mul_nonneg (Nat.cast_nonneg k) ?_
    refine intervalIntegral.integral_nonneg (Real.exp_pos (-t)).le fun x hx ↦ ?_
    have hexp_le : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hy : 1 - 2 * x ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [hx.2], by linarith [hx.1]⟩
    exact mul_nonneg (pow_nonneg hx.1 _)
      (Polynomial.sum_jacobiPoly_two_mul_zero_eval_nonneg hk.1 (r - k) (1 - 2 * x) hy)
  · exact le_rfl

/-- **Coupled de Branges weight differential equation:** for `1 ≤ k ≤ r` and all `t : ℝ`,
$\tau_{r, k}(t) - \tau_{r, k+1}(t) = -\tau_{r, k}'(t) / k - \tau_{r, k+1}'(t) / (k + 1)$. -/
theorem deBrangesWeight_sub_succ {r k : ℕ} (hk1 : 1 ≤ k) (hkr : k ≤ r) (t : ℝ) :
    deBrangesWeight r k t - deBrangesWeight r (k + 1) t =
      -deriv (deBrangesWeight r k) t / (k : ℝ) -
        deriv (deBrangesWeight r (k + 1)) t / ((k : ℝ) + 1) := by
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hk1_ne : (k : ℝ) + 1 ≠ 0 := by positivity
  rcases eq_or_lt_of_le hkr with rfl | hklt
  · have hzero : deBrangesWeight k (k + 1) = fun _ ↦ 0 := by
      ext s
      exact deBrangesWeight_eq_zero_of_lt (Nat.lt_succ_self k) s
    simp only [hzero, deriv_const, zero_div, sub_zero]
    rw [deBrangesWeight_self hk1 t, (hasDerivAt_deBrangesWeight hk1 le_rfl t).deriv,
      Nat.sub_self, zero_add, Finset.range_one]
    simp only [Finset.sum_singleton, jacobiPoly_zero, eval_one, mul_one]
    field_simp [hk_ne]
  · have hk1_le_r : k + 1 ≤ r := by omega
    rw [deBrangesWeight_eq_eval_poly r k t, deBrangesWeight_eq_eval_poly r (k + 1) t,
      (hasDerivAt_deBrangesWeight hk1 hkr t).deriv,
      (hasDerivAt_deBrangesWeight (by omega : 1 ≤ k + 1) hk1_le_r t).deriv]
    set u : ℝ := Real.exp (-t)
    have hexp_k : Real.exp (-(k : ℝ) * t) = u ^ k := by
      dsimp only [u]
      rw [← exp_natCast_mul]
      congr 1
      ring
    have hexp_k1 : Real.exp (-(((k + 1 : ℕ) : ℝ)) * t) = u ^ (k + 1) := by
      dsimp only [u]
      rw [← exp_natCast_mul]
      congr 1
      ring
    have hcast_k1 : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by
      push_cast
      ring
    rw [hexp_k, hexp_k1]
    set Qk : ℝ[X] := ∑ j ∈ Finset.range (r - k + 1),
      (jacobiPoly ℝ (2 * (k : ℝ)) 0 j).comp (1 - C 2 * X)
    set Qk1 : ℝ[X] := ∑ j ∈ Finset.range (r - (k + 1) + 1),
      (jacobiPoly ℝ (2 * ((k + 1 : ℕ) : ℝ)) 0 j).comp (1 - C 2 * X)
    have hrhs :
        -(-(k : ℝ) * u ^ k * ∑ j ∈ Finset.range (r - k + 1),
            (jacobiPoly ℝ (2 * (k : ℝ)) 0 j).eval (1 - 2 * u)) / (k : ℝ) -
          (-(((k + 1 : ℕ) : ℝ)) * u ^ (k + 1) * ∑ j ∈ Finset.range (r - (k + 1) + 1),
            (jacobiPoly ℝ (2 * ((k + 1 : ℕ) : ℝ)) 0 j).eval (1 - 2 * u)) / ((k : ℝ) + 1) =
        (X ^ k * Qk + X ^ (k + 1) * Qk1).eval u := by
      have hev1 : (∑ j ∈ Finset.range (r - k + 1),
          (jacobiPoly ℝ (2 * (k : ℝ)) 0 j).eval (1 - 2 * u)) = Qk.eval u := by
        dsimp only [Qk]
        rw [eval_finsetSum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [eval_comp]
        simp
      have hev2 : (∑ j ∈ Finset.range (r - (k + 1) + 1),
          (jacobiPoly ℝ (2 * ((k + 1 : ℕ) : ℝ)) 0 j).eval (1 - 2 * u)) = Qk1.eval u := by
        dsimp only [Qk1]
        rw [eval_finsetSum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [eval_comp]
        simp
      rw [hev1, hev2, hcast_k1, eval_add, eval_mul, eval_mul, eval_pow, eval_pow, eval_X]
      field_simp [hk_ne, hk1_ne]
      ring
    rw [hrhs, ← eval_sub]
    refine congrArg (eval u) ?_
    have hQk_coeff : ∀ m : ℕ, Qk.coeff m =
        if m ≤ r - k then
          (-1 : ℝ) ^ m * ((2 * (k : ℝ) + 1 + (m : ℝ)) / (2 * (k : ℝ) + 1 + 2 * (m : ℝ))) *
            (((2 * k + 1 + (r - k)).choose (r - k - m) : ℕ) : ℝ) *
            (((2 * k + 1 + (r - k) + m).choose m : ℕ) : ℝ)
        else 0 := fun m ↦ by
      dsimp only [Qk]
      rw [Polynomial.sum_jacobiPoly_two_mul_zero_comp_one_sub_two_X, finsetSum_coeff]
      simp only [coeff_C_mul, coeff_X_pow]
      split_ifs with hle
      · rw [Finset.sum_eq_single m]
        · simp
        · intro j _ hjm
          simp [hjm.symm]
        · intro hnot
          exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hle)) hnot
      · refine Finset.sum_eq_zero fun j hj ↦ ?_
        have hjm : m ≠ j := by
          have hjn : j ≤ r - k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          omega
        simp [hjm]
    have hQk1_coeff : ∀ q : ℕ, Qk1.coeff q =
        if q ≤ r - (k + 1) then
          (-1 : ℝ) ^ q *
            ((2 * ((k + 1 : ℕ) : ℝ) + 1 + (q : ℝ)) /
              (2 * ((k + 1 : ℕ) : ℝ) + 1 + 2 * (q : ℝ))) *
            (((2 * (k + 1) + 1 + (r - (k + 1))).choose (r - (k + 1) - q) : ℕ) : ℝ) *
            (((2 * (k + 1) + 1 + (r - (k + 1)) + q).choose q : ℕ) : ℝ)
        else 0 := fun q ↦ by
      dsimp only [Qk1]
      rw [Polynomial.sum_jacobiPoly_two_mul_zero_comp_one_sub_two_X, finsetSum_coeff]
      simp only [coeff_C_mul, coeff_X_pow]
      split_ifs with hle
      · rw [Finset.sum_eq_single q]
        · simp
        · intro j _ hjq
          simp [hjq.symm]
        · intro hnot
          exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hle)) hnot
      · refine Finset.sum_eq_zero fun j hj ↦ ?_
        have hjq : q ≠ j := by
          have hjn : j ≤ r - (k + 1) := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          omega
        simp [hjq]
    have hrel : ∀ q : ℕ, q ≤ r - (k + 1) →
        -((q : ℝ) + 1) * Qk.coeff (q + 1) =
          (2 * (k : ℝ) + 2 + (q : ℝ)) * Qk1.coeff q := fun q hq ↦ by
      have hq1 : q + 1 ≤ r - k := by omega
      rw [hQk_coeff (q + 1), hQk1_coeff q]
      simp only [hq1, hq, ↓reduceIte]
      set n := r - k
      have hn1 : r - (k + 1) = n - 1 := by omega
      rw [hn1]
      have hA1 := nat_choose_succ_mul_aux (2 * k + 2 + n + q) q
      rw [show 2 * k + 2 + n + q - q = 2 * k + 2 + n by omega] at hA1
      have hA2 := nat_choose_top_succ_aux (2 * k + 1 + n) (n - 1 - q) (by omega)
      rw [show 2 * k + 1 + n + 1 - (n - 1 - q) = 2 * k + 3 + q by omega,
        show 2 * k + 1 + n + 1 = 2 * k + 2 + n by omega] at hA2
      have hsub1 : n - (q + 1) = n - 1 - q := by omega
      have hadd1 : 2 * k + 1 + n + (q + 1) = 2 * k + 2 + n + q := by omega
      have hadd2 : 2 * (k + 1) + 1 + (n - 1) = 2 * k + 2 + n := by omega
      rw [hsub1, hadd1, hadd2, pow_succ]
      have hd1 : 2 * (k : ℝ) + 1 + 2 * ((q + 1 : ℕ) : ℝ) = 2 * (k : ℝ) + 3 + 2 * (q : ℝ) := by
        push_cast
        ring
      have hd2 : 2 * ((k + 1 : ℕ) : ℝ) + 1 + 2 * (q : ℝ) = 2 * (k : ℝ) + 3 + 2 * (q : ℝ) := by
        push_cast
        ring
      have hn_q1 : (q : ℝ) + 1 = ((q + 1 : ℕ) : ℝ) := by
        push_cast
        ring
      have hn_num1 : 2 * (k : ℝ) + 1 + ((q + 1 : ℕ) : ℝ) = 2 * (k : ℝ) + 2 + (q : ℝ) := by
        push_cast
        ring
      have hn_num2 : 2 * ((k + 1 : ℕ) : ℝ) + 1 + (q : ℝ) = (((2 * k + 3 + q : ℕ) : ℝ)) := by
        push_cast
        ring
      rw [hd1, hd2, hn_num1, hn_num2, hn_q1]
      have hcore_num :
          (((q + 1 : ℕ) : ℝ)) * (((2 * k + 1 + n).choose (n - 1 - q) : ℕ) : ℝ) *
            (((2 * k + 2 + n + q).choose (q + 1) : ℕ) : ℝ) =
          (((2 * k + 3 + q : ℕ) : ℝ)) * (((2 * k + 2 + n).choose (n - 1 - q) : ℕ) : ℝ) *
            (((2 * k + 2 + n + q).choose q : ℕ) : ℝ) := by
        linear_combination
          (((2 * k + 1 + n).choose (n - 1 - q) : ℕ) : ℝ) * hA1 -
            (((2 * k + 2 + n + q).choose q : ℕ) : ℝ) * hA2
      calc
        -(((q + 1 : ℕ) : ℝ)) *
            ((-1 : ℝ) ^ q * -1 *
              ((2 * (k : ℝ) + 2 + (q : ℝ)) / (2 * (k : ℝ) + 3 + 2 * (q : ℝ))) *
              (((2 * k + 1 + n).choose (n - 1 - q) : ℕ) : ℝ) *
              (((2 * k + 2 + n + q).choose (q + 1) : ℕ) : ℝ))
            = (-1 : ℝ) ^ q *
                ((2 * (k : ℝ) + 2 + (q : ℝ)) / (2 * (k : ℝ) + 3 + 2 * (q : ℝ))) *
                ((((q + 1 : ℕ) : ℝ)) * (((2 * k + 1 + n).choose (n - 1 - q) : ℕ) : ℝ) *
                  (((2 * k + 2 + n + q).choose (q + 1) : ℕ) : ℝ)) := by ring
        _ = (-1 : ℝ) ^ q *
              ((2 * (k : ℝ) + 2 + (q : ℝ)) / (2 * (k : ℝ) + 3 + 2 * (q : ℝ))) *
              ((((2 * k + 3 + q : ℕ) : ℝ)) * (((2 * k + 2 + n).choose (n - 1 - q) : ℕ) : ℝ) *
                (((2 * k + 2 + n + q).choose q : ℕ) : ℝ)) := by rw [hcore_num]
        _ = _ := by ring
    ext p
    have hc_k : 1 ≤ k ∧ k ≤ r := ⟨hk1, hkr⟩
    have hc_k1 : 1 ≤ k + 1 ∧ k + 1 ≤ r := ⟨by omega, hk1_le_r⟩
    rw [deBrangesWeightPoly, deBrangesWeightPoly]
    simp only [hc_k, hc_k1, and_self, ↓reduceIte]
    change (∑ m ∈ Finset.range (r - k + 1),
        C ((k : ℝ) / ((k + m : ℕ) : ℝ) * Qk.coeff m) * X ^ (k + m) -
      ∑ q ∈ Finset.range (r - (k + 1) + 1),
        C (((k + 1 : ℕ) : ℝ) / ((k + 1 + q : ℕ) : ℝ) * Qk1.coeff q) * X ^ (k + 1 + q)).coeff p =
      (X ^ k * Qk + X ^ (k + 1) * Qk1).coeff p
    simp only [coeff_sub, coeff_add, finsetSum_coeff, coeff_C_mul, coeff_X_pow]
    rcases lt_trichotomy p k with hplt | heq | hpgt
    · have hs1 : (∑ m ∈ Finset.range (r - k + 1),
          (k : ℝ) / ((k + m : ℕ) : ℝ) * Qk.coeff m * if p = k + m then 1 else 0) = 0 :=
        Finset.sum_eq_zero fun m _ ↦ by
          simp only [show p ≠ k + m by omega, ↓reduceIte, mul_zero]
      have hs2 : (∑ q ∈ Finset.range (r - (k + 1) + 1),
          ((k + 1 : ℕ) : ℝ) / ((k + 1 + q : ℕ) : ℝ) * Qk1.coeff q *
            if p = k + 1 + q then 1 else 0) = 0 :=
        Finset.sum_eq_zero fun q _ ↦ by
          simp only [show p ≠ k + 1 + q by omega, ↓reduceIte, mul_zero]
      have hnot1 : ¬ (k ≤ p) := hplt.not_ge
      have hnot2 : ¬ (k + 1 ≤ p) := by omega
      rw [hs1, hs2, sub_zero, coeff_X_pow_mul' Qk k p, coeff_X_pow_mul' Qk1 (k + 1) p]
      simp only [hnot1, hnot2, ↓reduceIte, add_zero]
    · subst heq
      rw [Finset.sum_eq_single 0]
      · have hs2 : (∑ m ∈ Finset.range (r - (p + 1) + 1),
            ((p + 1 : ℕ) : ℝ) / ((p + 1 + m : ℕ) : ℝ) * Qk1.coeff m *
              if p = p + 1 + m then 1 else 0) = 0 :=
          Finset.sum_eq_zero fun m _ ↦ by
            simp only [show p ≠ p + 1 + m by omega, ↓reduceIte, mul_zero]
        have hnot2 : ¬ (p + 1 ≤ p) := by omega
        rw [hs2, sub_zero, coeff_X_pow_mul' Qk p p, coeff_X_pow_mul' Qk1 (p + 1) p]
        simp only [add_zero, ↓reduceIte, mul_one, le_refl, hnot2, Nat.sub_self, div_self hk_ne,
          one_mul]
      · intro m _ hm0
        simp only [show p ≠ p + m by omega, ↓reduceIte, mul_zero]
      · intro hnot
        exact absurd (Finset.mem_range.mpr (Nat.succ_pos _)) hnot
    · set q := p - (k + 1)
      have hp_eq : p = k + 1 + q := by omega
      have hle1 : k ≤ p := hpgt.le
      have hle2 : k + 1 ≤ p := by omega
      rw [coeff_X_pow_mul' Qk k p, coeff_X_pow_mul' Qk1 (k + 1) p]
      simp only [hle1, hle2, ↓reduceIte]
      rw [show p - k = q + 1 by omega, show p - (k + 1) = q by rfl]
      by_cases hq : q ≤ r - (k + 1)
      · rw [Finset.sum_eq_single (q + 1)]
        · rw [Finset.sum_eq_single q]
          · simp only [hp_eq, show k + (q + 1) = k + 1 + q by omega, ↓reduceIte, mul_one]
            have hrel_q := hrel q hq
            have hden : ((k + 1 + q : ℕ) : ℝ) ≠ 0 := by positivity
            have hd_cast : ((k + 1 + q : ℕ) : ℝ) = (k : ℝ) + 1 + (q : ℝ) := by
              push_cast
              ring
            rw [hcast_k1, hd_cast]
            field_simp [hd_cast ▸ hden]
            linear_combination hrel_q
          · intro j _ hjq
            simp [show p ≠ k + 1 + j by omega]
          · intro hnot
            exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hq)) hnot
        · intro m _ hm
          simp [show p ≠ k + m by omega]
        · intro hnot
          exact absurd (Finset.mem_range.mpr (by omega)) hnot
      · have hs1 : (∑ m ∈ Finset.range (r - k + 1),
            (k : ℝ) / ((k + m : ℕ) : ℝ) * Qk.coeff m * if p = k + m then 1 else 0) = 0 :=
          Finset.sum_eq_zero fun m hm ↦ by
            have hmlt : m < r - k + 1 := Finset.mem_range.mp hm
            simp [show p ≠ k + m by omega]
        have hs2 : (∑ j ∈ Finset.range (r - (k + 1) + 1),
            ((k + 1 : ℕ) : ℝ) / ((k + 1 + j : ℕ) : ℝ) * Qk1.coeff j *
              if p = k + 1 + j then 1 else 0) = 0 :=
          Finset.sum_eq_zero fun j hj ↦ by
            have hjlt : j < r - (k + 1) + 1 := Finset.mem_range.mp hj
            simp [show p ≠ k + 1 + j by omega]
        have hnot_q1 : ¬ (q + 1 ≤ r - k) := by omega
        rw [hs1, hs2, sub_zero, hQk_coeff (q + 1), hQk1_coeff q]
        simp only [hnot_q1, hq, ↓reduceIte, add_zero]

private lemma sum_neg_one_pow_add_succ (n : ℕ) :
    (∑ j ∈ Finset.range (n + 2), (-1 : ℝ) ^ j) +
      (∑ j ∈ Finset.range (n + 1), (-1 : ℝ) ^ j) = 1 := by
  induction n with
  | zero => norm_num [Finset.sum_range_succ]
  | succ n ih =>
    have h1 := Finset.sum_range_succ (fun j ↦ (-1 : ℝ) ^ j) (n + 2)
    have h2 := Finset.sum_range_succ (fun j ↦ (-1 : ℝ) ^ j) (n + 1)
    have hpow : (-1 : ℝ) ^ (n + 2) + (-1 : ℝ) ^ (n + 1) = 0 := by
      rw [pow_succ (-1 : ℝ) (n + 1)]
      ring
    linarith

/-- **Initial values of de Branges' weights:** for `1 ≤ k ≤ r`,
`deBrangesWeight r k 0 = ((r + 1 - k : ℕ) : ℝ)`. -/
theorem deBrangesWeight_zero {r k : ℕ} (hk1 : 1 ≤ k) (hkr : k ≤ r) :
    deBrangesWeight r k 0 = ((r + 1 - k : ℕ) : ℝ) := by
  suffices h : ∀ d : ℕ, d < r →
      deBrangesWeight r (r - d) 0 = ((r + 1 - (r - d) : ℕ) : ℝ) by
    have heq := h (r - k) (by omega)
    rwa [show r - (r - k) = k by omega] at heq
  intro d
  induction d with
  | zero =>
    intro hd_lt_r
    rw [Nat.sub_zero, deBrangesWeight_self (by omega), mul_zero, Real.exp_zero,
      show r + 1 - r = 1 by omega, Nat.cast_one]
  | succ d ih =>
    intro hd_lt_r
    have hk_pos : 1 ≤ r - (d + 1) := by omega
    have hsucc : r - (d + 1) + 1 = r - d := by omega
    have hstep := deBrangesWeight_sub_succ hk_pos (by omega : r - (d + 1) ≤ r) 0
    rw [hsucc, ih (by omega),
      (hasDerivAt_deBrangesWeight hk_pos (by omega) 0).deriv,
      (hasDerivAt_deBrangesWeight (by omega) (by omega) 0).deriv] at hstep
    have hjac0 : ∀ (α : ℝ) (j : ℕ),
        (jacobiPoly ℝ α 0 j).eval (1 - 2 * Real.exp (-0)) = (-1 : ℝ) ^ j := fun α j ↦ by
      rw [neg_zero, Real.exp_zero, show (1 : ℝ) - 2 * 1 = -1 by ring, eval_neg_one_jacobiPoly,
        zero_add, Ring.choose_natCast, Nat.choose_self, Nat.cast_one, mul_one]
    simp only [mul_zero, Real.exp_zero, mul_one, hjac0] at hstep
    have hk_ne : ((r - (d + 1) : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hk1_ne : ((r - (d + 1) : ℕ) : ℝ) + 1 ≠ 0 := by positivity
    have hcast1 : (((r - d : ℕ) : ℝ)) = ((r - (d + 1) : ℕ) : ℝ) + 1 := by
      rw [← hsucc]
      push_cast
      ring
    rw [hcast1] at hstep
    have hdiv1 :
        -(-((r - (d + 1) : ℕ) : ℝ) * ∑ j ∈ Finset.range (r - (r - (d + 1)) + 1), (-1 : ℝ) ^ j) /
          ((r - (d + 1) : ℕ) : ℝ) =
        ∑ j ∈ Finset.range (d + 2), (-1 : ℝ) ^ j := by
      rw [show r - (r - (d + 1)) + 1 = d + 2 by omega]
      field_simp [hk_ne]
    have hdiv2 :
        (-(((r - (d + 1) : ℕ) : ℝ) + 1) * ∑ j ∈ Finset.range (r - (r - d) + 1), (-1 : ℝ) ^ j) /
          (((r - (d + 1) : ℕ) : ℝ) + 1) =
        -(∑ j ∈ Finset.range (d + 1), (-1 : ℝ) ^ j) := by
      rw [show r - (r - d) + 1 = d + 1 by omega]
      field_simp [hk1_ne]
    rw [hdiv1, hdiv2] at hstep
    have hsum1 := sum_neg_one_pow_add_succ d
    have hcast_goal : ((r + 1 - (r - (d + 1)) : ℕ) : ℝ) =
        ((r + 1 - (r - d) : ℕ) : ℝ) + 1 := by
      have h1 : r + 1 - (r - (d + 1)) = d + 2 := by omega
      have h2 : r + 1 - (r - d) = d + 1 := by omega
      rw [h1, h2]
      push_cast
      ring
    rw [hcast_goal]
    linarith

/-- Exponential decay bound for `Real.deBrangesWeight r k` on `[0, ∞)`: there exists `C ≥ 0`
such that `deBrangesWeight r k t ≤ C * Real.exp (-t)` for all `0 ≤ t`. -/
theorem deBrangesWeight_le_mul_exp_neg (r k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {t : ℝ}, 0 ≤ t → deBrangesWeight r k t ≤ C * Real.exp (-t) := by
  let g : ℝ → ℝ := fun x ↦ x ^ (k - 1) * ∑ j ∈ Finset.range (r - k + 1),
    (Polynomial.jacobiPoly ℝ (2 * (k : ℝ)) 0 j).eval (1 - 2 * x)
  have hg_cont : ContinuousOn g (Set.Icc 0 1) := by
    refine ((continuous_pow (k - 1)).mul (continuous_finsetSum _ fun j _ ↦ ?_)).continuousOn
    exact (Polynomial.jacobiPoly ℝ (2 * (k : ℝ)) 0 j).continuous.comp
      (continuous_const.sub (continuous_const.mul continuous_id))
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hg_cont
  refine ⟨(k : ℝ) * max M 0, by positivity, fun {t} ht ↦ ?_⟩
  rw [deBrangesWeight_def]
  split_ifs with hk
  · have hexp_le : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hexp_pos : 0 ≤ Real.exp (-t) := (Real.exp_pos (-t)).le
    have hint_le :
        ∫ x in (0 : ℝ)..Real.exp (-t), g x ≤
          ∫ _ in (0 : ℝ)..Real.exp (-t), max M 0 := by
      refine intervalIntegral.integral_mono_on hexp_pos
        (hg_cont.mono (Set.Icc_subset_Icc_right hexp_le) |>.intervalIntegrable_of_Icc hexp_pos)
        intervalIntegrable_const fun x hx ↦ ?_
      have hx1 : x ∈ Set.Icc (0 : ℝ) 1 := ⟨hx.1, hx.2.trans hexp_le⟩
      exact (le_abs_self (g x)).trans ((hM x hx1).trans (le_max_left M 0))
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hint_le
    calc
      (k : ℝ) * ∫ x in (0 : ℝ)..Real.exp (-t), g x
          ≤ (k : ℝ) * (Real.exp (-t) * max M 0) :=
            mul_le_mul_of_nonneg_left hint_le (Nat.cast_nonneg k)
      _ = (k : ℝ) * max M 0 * Real.exp (-t) := by ring
  · positivity

/-- Vanishing at infinity: `Tendsto (deBrangesWeight r k) atTop (𝓝 0)`. -/
theorem tendsto_deBrangesWeight_atTop (r k : ℕ) :
    Tendsto (deBrangesWeight r k) atTop (𝓝 0) := by
  obtain ⟨C, _, hC⟩ := deBrangesWeight_le_mul_exp_neg r k
  have hlim : Tendsto (fun t : ℝ ↦ C * Real.exp (-t)) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.const_mul C)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht using deBrangesWeight_nonneg r k ht
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht using hC ht

/-- Uniform quadratic Taylor remainder bound for `Real.deBrangesWeight r k` on `[0, ∞)`:
there exists `C ≥ 0` such that
`|deBrangesWeight r k t₂ - deBrangesWeight r k t₁ - deriv (deBrangesWeight r k) t₂ * (t₂ - t₁)| ≤
  C * (t₂ - t₁) ^ 2` for all `0 ≤ t₁ ≤ t₂`. -/
theorem exists_taylor_bound_deBrangesWeight (r k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {t₁ t₂ : ℝ}, 0 ≤ t₁ → t₁ ≤ t₂ →
      |deBrangesWeight r k t₂ - deBrangesWeight r k t₁ -
        deriv (deBrangesWeight r k) t₂ * (t₂ - t₁)| ≤ C * (t₂ - t₁) ^ 2 := by
  set P := deBrangesWeightPoly r k
  have hd1 : ∀ s : ℝ,
      HasDerivAt (deBrangesWeight r k) (-P.derivative.eval (Real.exp (-s)) * Real.exp (-s)) s :=
    fun s ↦ by
      have hexp : HasDerivAt (fun u : ℝ ↦ Real.exp (-u)) (-Real.exp (-s)) s :=
        (((hasDerivAt_id' s).fun_neg).exp).congr_deriv (by ring)
      have hp := (P.hasDerivAt (Real.exp (-s))).comp s hexp
      change HasDerivAt (fun u : ℝ ↦ P.eval (Real.exp (-u)))
        (P.derivative.eval (Real.exp (-s)) * -Real.exp (-s)) s at hp
      have hfun : (fun u : ℝ ↦ P.eval (Real.exp (-u))) = deBrangesWeight r k := by
        ext u
        exact (deBrangesWeight_eq_eval_poly r k u).symm
      rw [hfun] at hp
      exact hp.congr_deriv (by ring)
  let Q : ℝ[X] := X * P.derivative + X ^ 2 * P.derivative.derivative
  have hd2 : ∀ s : ℝ,
      HasDerivAt (deriv (deBrangesWeight r k)) (Q.eval (Real.exp (-s))) s := fun s ↦ by
    have hfun' : deriv (deBrangesWeight r k) =
        fun u : ℝ ↦ -(X * P.derivative).eval (Real.exp (-u)) := by
      ext u
      rw [(hd1 u).deriv, eval_mul, eval_X]
      ring
    rw [hfun']
    have hexp : HasDerivAt (fun u : ℝ ↦ Real.exp (-u)) (-Real.exp (-s)) s :=
      (((hasDerivAt_id' s).fun_neg).exp).congr_deriv (by ring)
    have hp := (((X * P.derivative).hasDerivAt (Real.exp (-s))).comp s hexp).neg
    refine hp.congr_deriv ?_
    rw [derivative_mul, derivative_X, one_mul]
    simp only [Q, eval_add, eval_mul, eval_pow, eval_X]
    ring
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Set.Icc (0 : ℝ) 1) Q.continuous.continuousOn
  set C := max M 0
  refine ⟨C, le_max_right M 0, fun {t₁ t₂} ht₁ ht₁₂ ↦ ?_⟩
  have hQ_le : ∀ s : ℝ, 0 ≤ s → ‖Q.eval (Real.exp (-s))‖ ≤ C := fun s hs ↦ by
    have hexp_mem : Real.exp (-s) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨(Real.exp_pos (-s)).le, Real.exp_le_one_iff.mpr (by linarith)⟩
    exact (hM _ hexp_mem).trans (le_max_left M 0)
  have hf'_lip : ∀ s ∈ Set.Icc t₁ t₂,
      ‖deriv (deBrangesWeight r k) s - deriv (deBrangesWeight r k) t₂‖ ≤
        C * (t₂ - t₁) := fun s hs ↦ by
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := deriv (deBrangesWeight r k)) (f' := fun u ↦ Q.eval (Real.exp (-u)))
      (s := Set.Icc t₁ t₂) (C := C)
      (fun u _ ↦ (hd2 u).hasDerivWithinAt)
      (fun u hu ↦ hQ_le u (ht₁.trans hu.1))
      (convex_Icc t₁ t₂) ⟨ht₁₂, le_rfl⟩ hs
    simp only [Real.norm_eq_abs] at hmvt
    rw [abs_of_nonpos (sub_nonpos.mpr hs.2)] at hmvt
    exact hmvt.trans (mul_le_mul_of_nonneg_left (by linarith [hs.1]) (le_max_right M 0))
  let g : ℝ → ℝ := fun s ↦
    deBrangesWeight r k s - deBrangesWeight r k t₂ -
      deriv (deBrangesWeight r k) t₂ * (s - t₂)
  have hg_deriv : ∀ s : ℝ,
      HasDerivAt g (deriv (deBrangesWeight r k) s - deriv (deBrangesWeight r k) t₂) s :=
    fun s ↦ by
      have h1 := ((hd1 s).sub_const (deBrangesWeight r k t₂)).sub
        (((hasDerivAt_id s).sub_const t₂).const_mul (deriv (deBrangesWeight r k) t₂))
      rw [← (hd1 s).deriv] at h1
      exact h1.congr_deriv (by ring)
  have hmvt2 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := g) (f' := fun s ↦ deriv (deBrangesWeight r k) s - deriv (deBrangesWeight r k) t₂)
    (s := Set.Icc t₁ t₂) (C := C * (t₂ - t₁))
    (fun s _ ↦ (hg_deriv s).hasDerivWithinAt)
    hf'_lip (convex_Icc t₁ t₂) ⟨ht₁₂, le_rfl⟩ ⟨le_rfl, ht₁₂⟩
  have hg_diff : g t₁ - g t₂ =
      -(deBrangesWeight r k t₂ - deBrangesWeight r k t₁ -
        deriv (deBrangesWeight r k) t₂ * (t₂ - t₁)) := by
    dsimp only [g]
    ring
  rw [hg_diff, norm_neg] at hmvt2
  simp only [Real.norm_eq_abs] at hmvt2
  rw [abs_of_nonpos (sub_nonpos.mpr ht₁₂)] at hmvt2
  exact hmvt2.trans_eq (by ring)

end Real
