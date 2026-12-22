module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Analytic.Composition
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Analytic.ConvergenceRadius

/-!
# Real-Analytic Autonomous Systems and Closed-Interval Analytic Extensions

Local real-analytic Cauchy existence and uniqueness for autonomous first-order ordinary differential
equations `Z'(t) = P(Z(t))` on an arbitrary real Banach space `E`, together with interior
analyticity and open-neighborhood analytic extension across compact intervals `[a, b]`.

The existence theorem uses Cauchy's method of majorants directly on the `FormalMultilinearSeries`
expansion of `P`: after recentering to `(t₀, z₀) = (0, 0)` and obtaining a geometric coefficient
bound `‖p k‖ * r ^ k ≤ M`, we construct the formal Taylor coefficients `a n : E` recursively over
`Composition n` and compare `‖a n‖` termwise against the scalar majorant `b n : ℝ` solving
`w'(t) = M / (1 - w(t) / r)` with `w(0) = 0`, whose explicit real-analytic solution
`w(t) = r * (1 - (1 - 2 * M * t / r) ^ (1 / 2))` certifies a positive radius of convergence.

## Main declarations

- `ODE.exists_analyticAt_autonomous_ode_cauchy`: local real-analytic solution on an open interval
  `(t₀ - δ, t₀ + δ)` for any vector field `P : E → E` real-analytic at `z₀` on a real Banach space
  `E`.
- `ODE.eventuallyEq_of_hasDerivAt_autonomous_ode`: local germ uniqueness for any two solutions of an
  autonomous ODE `Z'(t) = P(Z(t))` agreeing at `t₀` where `P` is real-analytic at `Z t₀`.
- `ODE.exists_unique_analyticAt_autonomous_ode_cauchy`: germ existence and uniqueness of a
  real-analytic solution to `Z'(t) = P(Z(t))`, `Z(t₀) = z₀`.
- `ODE.eqOn_Icc_of_hasDerivWithinAt_autonomous_ode`: uniqueness on a compact interval `[a, b]` for
  solutions of `Z'(t) = P(Z(t))` with `P` real-analytic along the trajectory.
- `ODE.analyticOnNhd_Ioo_of_hasDerivWithinAt_Icc`: interior real-analyticity on `(a, b)` of any
  `[a, b]`-solution to an autonomous ODE whose vector field is real-analytic along the trajectory.
- `ODE.exists_analyticOnNhd_Ioo_sub_add_of_hasDerivWithinAt_Icc`: closed-interval analytic extension
  producing `ε > 0` and an analytic solution `Z_ext` on `(a - ε, b + ε)` agreeing with `Z` on
  `[a, b]`.
- `ODE.exists_analytic_extension_exp_witness`, `ODE.not_unique_autonomous_ode_two_sqrt_abs`:
  nontrivial active witness (`Z' = Z`, `Z = exp` on `[0, 1]`) and sharpness counterexample
  (`P z = 2 * √|z|`, Peano non-uniqueness when analyticity fails).

## References

* Andronikos Paliathanasis, *New cosmological solutions in hybrid metric-Palatini gravity from
  dynamical symmetries*, arXiv:2011.05615 (2020) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Metric Set Topology
open scoped ENNReal NNReal

namespace ODE

/-! ### 1. Banach-Space Cauchy Majorant Machinery -/

section MajorantHelpers

/-- Formal multilinear series `∑ n, (t ^ n) • a n` on `ℝ → E` with Taylor coefficients `a`. -/
private def vecSeries {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : ℕ → E) : FormalMultilinearSeries ℝ ℝ E :=
  fun n ↦ ContinuousMultilinearMap.mkPiRing ℝ (Fin n) (a n)

private lemma vecSeries_apply_ones {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : ℕ → E) (n : ℕ) : vecSeries a n (fun _ ↦ (1 : ℝ)) = a n := by
  simp [vecSeries]

private lemma norm_vecSeries {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : ℕ → E) (n : ℕ) : ‖vecSeries a n‖ = ‖a n‖ := by
  simp [vecSeries]

private lemma vecSeries_applyComposition_ones {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : ℕ → E) {n : ℕ} (c : Composition n) :
    (vecSeries a).applyComposition c (fun _ ↦ (1 : ℝ)) = fun i ↦ a (c.blocksFun i) := by
  ext i
  simp [FormalMultilinearSeries.applyComposition, vecSeries]

private lemma vecSeries_comp_apply_ones {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : FormalMultilinearSeries ℝ E E) (a : ℕ → E) (n : ℕ) :
    (p.comp (vecSeries a)) n (fun _ ↦ (1 : ℝ)) =
      ∑ c : Composition n, p c.length (fun i ↦ a (c.blocksFun i)) := by
  simp [FormalMultilinearSeries.comp, vecSeries_applyComposition_ones]

/-- Structural recursion building the prefix `0..n` of formal Taylor coefficients of
`Z'(t) = P(Z(t))` with `Z(0) = 0`, where `P` has formal multilinear series `p` at `0`. -/
private noncomputable def cauchyPrefix {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : FormalMultilinearSeries ℝ E E) : ℕ → (ℕ → E)
  | 0 => fun _ ↦ 0
  | n + 1 =>
    let prev := cauchyPrefix p n
    fun k ↦ if k = n + 1 then
      ((n + 1 : ℝ)⁻¹) • ∑ c : Composition n, p c.length (fun i ↦ prev (c.blocksFun i))
    else prev k

/-- The `n`-th Taylor coefficient of the formal solution to `Z' = p(Z)`, `Z(0) = 0`. -/
private noncomputable def cauchyCoeff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : FormalMultilinearSeries ℝ E E) (n : ℕ) : E :=
  cauchyPrefix p n n

private lemma cauchyPrefix_eq_of_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : FormalMultilinearSeries ℝ E E) :
    ∀ {n k : ℕ}, k ≤ n → cauchyPrefix p n k = cauchyCoeff p k
  | 0, k, hk => by obtain rfl : k = 0 := Nat.eq_zero_of_le_zero hk; rfl
  | n + 1, k, hk => by
    by_cases hkn : k = n + 1
    · subst hkn; rfl
    · simp only [cauchyPrefix, hkn, ↓reduceIte]
      exact cauchyPrefix_eq_of_le p (Nat.le_of_lt_succ (lt_of_le_of_ne hk hkn))

private lemma cauchyCoeff_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : FormalMultilinearSeries ℝ E E) : cauchyCoeff p 0 = 0 := rfl

private lemma cauchyCoeff_succ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : FormalMultilinearSeries ℝ E E) (n : ℕ) :
    cauchyCoeff p (n + 1) =
      ((n + 1 : ℝ)⁻¹) •
        ∑ c : Composition n, p c.length (fun i ↦ cauchyCoeff p (c.blocksFun i)) := by
  change cauchyPrefix p (n + 1) (n + 1) = _
  simp only [cauchyPrefix, ↓reduceIte]
  congr 1
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  congr 1
  ext i
  exact cauchyPrefix_eq_of_le p (c.blocksFun_le i)

private lemma nat_smul_cauchyCoeff_succ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : FormalMultilinearSeries ℝ E E) (n : ℕ) :
    (n + 1) • cauchyCoeff p (n + 1) =
      (p.comp (vecSeries (cauchyCoeff p))) n (fun _ ↦ (1 : ℝ)) := by
  rw [cauchyCoeff_succ, vecSeries_comp_apply_ones, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
    Nat.cast_add, Nat.cast_one]
  have hne : (n : ℝ) + 1 ≠ 0 := by positivity
  rw [mul_inv_cancel₀ hne, one_smul]

/-- Formal multilinear series for the scalar geometric majorant `y ↦ M / (1 - y / r)`. -/
private noncomputable def majorantSeries (M r : ℝ) : FormalMultilinearSeries ℝ ℝ ℝ :=
  FormalMultilinearSeries.ofScalars ℝ (fun k ↦ M / r ^ k)

private lemma majorantSeries_apply (M r : ℝ) (k : ℕ) (v : Fin k → ℝ) :
    majorantSeries M r k v = (M / r ^ k) * ∏ i, v i := by
  simp [majorantSeries, FormalMultilinearSeries.ofScalars, List.prod_ofFn]

private lemma majorantSeries_hasFPowerSeriesOnBall {M r : ℝ} (hr : 0 < r) :
    HasFPowerSeriesOnBall (fun y : ℝ ↦ M / (1 - y / r)) (majorantSeries M r) 0 ‖r‖ₑ := by
  have h1 : HasFPowerSeriesOnBall (fun y : ℝ ↦ 1 / (r - y))
      (FormalMultilinearSeries.ofScalars ℝ fun n ↦ (r ^ (n + 1))⁻¹) 0 ‖r‖ₑ :=
    Real.one_div_sub_hasFPowerSeriesOnBall_zero hr.ne'
  have h2 := h1.const_smul (c := M * r)
  have hser : (M * r) • FormalMultilinearSeries.ofScalars ℝ (fun n ↦ (r ^ (n + 1))⁻¹) =
      majorantSeries M r := by
    rw [← FormalMultilinearSeries.ofScalars_smul]
    congr 1
    ext n
    simp only [Pi.smul_apply, smul_eq_mul]
    have hpow : r * (r ^ (n + 1))⁻¹ = (r ^ n)⁻¹ := by
      rw [pow_succ, mul_inv, mul_comm (r ^ n)⁻¹, ← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul]
    calc
      M * r * (r ^ (n + 1))⁻¹ = M * (r * (r ^ (n + 1))⁻¹) := by ring
      _ = M * (r ^ n)⁻¹ := by rw [hpow]
      _ = M / r ^ n := by rw [div_eq_mul_inv]
  rw [hser] at h2
  refine h2.congr fun y hy ↦ ?_
  simp only [Pi.smul_apply, smul_eq_mul]
  have hrne : r ≠ 0 := hr.ne'
  have hsub : r - y ≠ 0 := by
    have hy' : |y| < r := by
      simpa [Metric.mem_eball, edist_zero_right, eNorm_eq_nnNorm, Real.norm_of_nonneg hr.le,
        Real.norm_eq_abs] using hy
    linarith [(abs_lt.mp hy').2]
  field_simp [hrne, hsub]

/-- Explicit closed-form real-analytic solution `w(t) = r * (1 - (1 - 2 * M * t / r) ^ (1 / 2))` of
the scalar majorant ODE `w'(t) = M / (1 - w(t) / r)`, `w(0) = 0`. -/
private noncomputable def majorantSol (M r : ℝ) (t : ℝ) : ℝ :=
  r * (1 - (1 - 2 * M * t / r) ^ ((1 : ℝ) / 2))

private lemma majorantSol_zero (M r : ℝ) : majorantSol M r 0 = 0 := by
  simp [majorantSol]

private lemma majorantSol_hasDerivAt {M r t : ℝ} (hr : 0 < r)
    (ht : 0 < 1 - 2 * M * t / r) :
    HasDerivAt (majorantSol M r) (M / (1 - majorantSol M r t / r)) t := by
  have hinner : HasDerivAt (fun s : ℝ ↦ 1 - 2 * M * s / r) (-(2 * M / r)) t := by
    have h1 : HasDerivAt (fun s : ℝ ↦ (2 * M / r) * s) (2 * M / r) t := by
      simpa using (hasDerivAt_id t).const_mul (2 * M / r)
    have h2 : HasDerivAt (fun s : ℝ ↦ 1 - (2 * M / r) * s) (0 - 2 * M / r) t :=
      (hasDerivAt_const t (1 : ℝ)).sub h1
    convert h2 using 1
    · ext s; ring
    · ring
  have hrpow : HasDerivAt (fun s : ℝ ↦ (1 - 2 * M * s / r) ^ ((1 : ℝ) / 2))
      ((-(2 * M / r)) * ((1 : ℝ) / 2) * (1 - 2 * M * t / r) ^ ((1 : ℝ) / 2 - 1)) t :=
    hinner.rpow_const (Or.inl ht.ne')
  have hsub := (hasDerivAt_const t (1 : ℝ)).sub hrpow
  have hmul := hsub.const_mul r
  have hpos_pow : 0 < (1 - 2 * M * t / r) ^ ((1 : ℝ) / 2) := Real.rpow_pos_of_pos ht _
  have hexp : (1 - 2 * M * t / r) ^ ((1 : ℝ) / 2 - 1) =
      ((1 - 2 * M * t / r) ^ ((1 : ℝ) / 2))⁻¹ := by
    rw [show ((1 : ℝ) / 2 - 1 : ℝ) = -((1 : ℝ) / 2) by ring, Real.rpow_neg ht.le]
  have hdenom : 1 - majorantSol M r t / r = (1 - 2 * M * t / r) ^ ((1 : ℝ) / 2) := by
    simp only [majorantSol]
    field_simp [hr.ne']
    ring
  have hval : r * (0 - -(2 * M / r) * ((1 : ℝ) / 2) * (1 - 2 * M * t / r) ^ ((1 : ℝ) / 2 - 1)) =
      M / (1 - majorantSol M r t / r) := by
    rw [hdenom, hexp, zero_sub, neg_mul, neg_mul, neg_neg, div_eq_mul_inv]
    calc
      r * (2 * M / r * ((1 : ℝ) / 2) * ((1 - 2 * M * t / r) ^ ((1 : ℝ) / 2))⁻¹)
          = (r * (2 * M / r) * ((1 : ℝ) / 2)) * ((1 - 2 * M * t / r) ^ ((1 : ℝ) / 2))⁻¹ := by ring
      _ = M * ((1 - 2 * M * t / r) ^ ((1 : ℝ) / 2))⁻¹ := by
          congr 1; field_simp [hr.ne']
  rw [← hval]
  exact hmul

private lemma majorantSol_analyticAt_zero {M r : ℝ} :
    AnalyticAt ℝ (majorantSol M r) 0 := by
  have hcomp : AnalyticAt ℝ (fun t : ℝ ↦ (1 + (-(2 * M / r) * t)) ^ ((1 : ℝ) / 2)) 0 :=
    (Real.one_add_rpow_hasFPowerSeriesAt_zero (a := (1 : ℝ) / 2)).analyticAt.comp_of_eq
      (analyticAt_const.mul analyticAt_id) (by simp)
  refine ((analyticAt_const (v := r)).mul ((analyticAt_const (v := (1 : ℝ))).sub hcomp)).congr
    (Eventually.of_forall fun t ↦ ?_)
  simp only [majorantSol, Pi.mul_apply, Pi.sub_apply]
  rw [show 1 + -(2 * M / r) * t = 1 - 2 * M * t / r by ring]

private lemma hasFPowerSeriesAt_majorantSol_eq_vecSeries {M r : ℝ} (hr : 0 < r) :
    HasFPowerSeriesAt (majorantSol M r) (vecSeries (cauchyCoeff (majorantSeries M r))) 0 := by
  obtain ⟨q, hq⟩ := majorantSol_analyticAt_zero (M := M) (r := r)
  have hq0 : q 0 (fun _ ↦ 0) = 0 := by
    rw [hq.coeff_zero, majorantSol_zero]
  have hmaj : HasFPowerSeriesAt (fun y : ℝ ↦ M / (1 - y / r)) (majorantSeries M r)
      (majorantSol M r 0) := by
    rw [majorantSol_zero]
    exact (majorantSeries_hasFPowerSeriesOnBall (M := M) hr).hasFPowerSeriesAt
  have hcomp : HasFPowerSeriesAt (fun t : ℝ ↦ M / (1 - majorantSol M r t / r))
      ((majorantSeries M r).comp q) 0 :=
    hmaj.comp hq
  have hderiv : HasFPowerSeriesAt (deriv (majorantSol M r))
      ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).compFormalMultilinearSeries q.derivSeries) 0 := by
    obtain ⟨ρ, hρ⟩ := hq
    have happ := (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).comp_hasFPowerSeriesOnBall hρ.fderiv
    have hfun : (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)) ∘ fderiv ℝ (majorantSol M r) =
        deriv (majorantSol M r) := by
      ext t; rfl
    rw [hfun] at happ
    exact happ.hasFPowerSeriesAt
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ),
      deriv (majorantSol M r) t = M / (1 - majorantSol M r t / r) := by
    have hcont : Continuous (fun t : ℝ ↦ 1 - 2 * M * t / r) := by fun_prop
    have hopen : IsOpen {t : ℝ | 0 < 1 - 2 * M * t / r} := isOpen_lt continuous_const hcont
    have hmem : (0 : ℝ) ∈ {t : ℝ | 0 < 1 - 2 * M * t / r} := by simp
    filter_upwards [hopen.mem_nhds hmem] with t ht
    exact (majorantSol_hasDerivAt hr ht).deriv
  have hseries_eq :
      (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).compFormalMultilinearSeries q.derivSeries =
        (majorantSeries M r).comp q :=
    hderiv.eq_formalMultilinearSeries_of_eventually hcomp hev
  have hq_eq : ∀ n, q n (fun _ ↦ (1 : ℝ)) = cauchyCoeff (majorantSeries M r) n := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      rcases n with _ | m
      · rw [cauchyCoeff_zero]
        have : (fun _ : Fin 0 ↦ (1 : ℝ)) = (fun _ : Fin 0 ↦ (0 : ℝ)) := by ext i; exact Fin.elim0 i
        rw [this, hq0]
      · have hstep := congrArg (fun S : FormalMultilinearSeries ℝ ℝ ℝ ↦ S m (fun _ ↦ (1 : ℝ)))
          hseries_eq
        simp only [ContinuousLinearMap.compFormalMultilinearSeries_apply,
          ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply,
          ContinuousLinearMap.apply_apply] at hstep
        have hlhs : q.derivSeries m (fun _ ↦ (1 : ℝ)) 1 = (m + 1) • q (m + 1) (fun _ ↦ (1 : ℝ)) :=
          q.derivSeries_apply_diag m 1
        rw [hlhs] at hstep
        have hrhs : ((majorantSeries M r).comp q) m (fun _ ↦ (1 : ℝ)) =
            ∑ c : Composition m,
              majorantSeries M r c.length
                (fun i ↦ cauchyCoeff (majorantSeries M r) (c.blocksFun i)) := by
          simp only [FormalMultilinearSeries.comp, sum_apply,
            FormalMultilinearSeries.compAlongComposition_apply]
          refine Finset.sum_congr rfl fun c _ ↦ ?_
          congr 1
          ext i
          simp only [FormalMultilinearSeries.applyComposition]
          exact ih (c.blocksFun i) (Nat.lt_succ_of_le (c.blocksFun_le i))
        rw [hrhs, nsmul_eq_mul, Nat.cast_add, Nat.cast_one] at hstep
        rw [cauchyCoeff_succ, smul_eq_mul, ← hstep]
        have hne : (m : ℝ) + 1 ≠ 0 := by positivity
        field_simp [hne]
  have hq_vec : q = vecSeries (cauchyCoeff (majorantSeries M r)) := by
    ext n
    rw [← ContinuousMultilinearMap.mkPiRing_apply_one_eq_self (q n), hq_eq n]
    rfl
  rwa [hq_vec] at hq

private lemma cauchyCoeff_majorant_nonneg {M r : ℝ} (hM : 0 ≤ M) (hr : 0 < r) :
    ∀ n, 0 ≤ cauchyCoeff (majorantSeries M r) n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | m
    · rw [cauchyCoeff_zero]
    · rw [cauchyCoeff_succ, smul_eq_mul]
      refine mul_nonneg (inv_nonneg.mpr (by positivity)) (Finset.sum_nonneg fun c _ ↦ ?_)
      rw [majorantSeries_apply]
      refine mul_nonneg (div_nonneg hM (pow_nonneg hr.le _)) (Finset.prod_nonneg fun i _ ↦ ?_)
      exact ih (c.blocksFun i) (Nat.lt_succ_of_le (c.blocksFun_le i))

private lemma norm_cauchyCoeff_le_majorant {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p : FormalMultilinearSeries ℝ E E} {M r : ℝ} (hM : 0 ≤ M) (hr : 0 < r)
    (hp : ∀ k, ‖p k‖ * r ^ k ≤ M) :
    ∀ n, ‖cauchyCoeff p n‖ ≤ cauchyCoeff (majorantSeries M r) n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | m
    · rw [cauchyCoeff_zero, cauchyCoeff_zero, norm_zero]
    · rw [cauchyCoeff_succ, cauchyCoeff_succ, norm_smul, Real.norm_of_nonneg (by positivity),
        smul_eq_mul]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun c _ ↦ ?_)
      rw [majorantSeries_apply]
      have hpk : ‖p c.length‖ ≤ M / r ^ c.length :=
        (le_div_iff₀ (pow_pos hr _)).2 (hp c.length)
      calc
        ‖p c.length (fun i ↦ cauchyCoeff p (c.blocksFun i))‖
            ≤ ‖p c.length‖ * ∏ i, ‖cauchyCoeff p (c.blocksFun i)‖ :=
          (p c.length).le_opNorm _
        _ ≤ (M / r ^ c.length) * ∏ i, cauchyCoeff (majorantSeries M r) (c.blocksFun i) := by
          refine mul_le_mul hpk ?_ (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
            (div_nonneg hM (pow_nonneg hr.le _))
          gcongr with i _
          exact ih (c.blocksFun i) (Nat.lt_succ_of_le (c.blocksFun_le i))

private lemma exists_pos_lt_radius_vecSeries_cauchyCoeff {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {p : FormalMultilinearSeries ℝ E E} (hp : 0 < p.radius) :
    0 < (vecSeries (cauchyCoeff p)).radius := by
  obtain ⟨r0, hr0_pos, hr0_lt⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hp
  have hr_pos : 0 < (r0 : ℝ) := NNReal.coe_pos.mpr (by exact_mod_cast hr0_pos)
  obtain ⟨C, hC_pos, hC⟩ := p.norm_mul_pow_le_of_lt_radius hr0_lt
  have hmaj_fps := hasFPowerSeriesAt_majorantSol_eq_vecSeries (M := C) hr_pos
  obtain ⟨ρ0, hρ0⟩ := hmaj_fps
  have hρ0_pos : 0 < (vecSeries (cauchyCoeff (majorantSeries C (r0 : ℝ)))).radius :=
    lt_of_lt_of_le hρ0.r_pos hρ0.r_le
  have hle : (vecSeries (cauchyCoeff (majorantSeries C (r0 : ℝ)))).radius ≤
      (vecSeries (cauchyCoeff p)).radius := by
    have hbigO : (fun n ↦ ‖vecSeries (cauchyCoeff p) n‖) =O[atTop]
        fun n ↦ ((1 : ℝ≥0) : ℝ) ^ n * ‖vecSeries (cauchyCoeff (majorantSeries C (r0 : ℝ))) n‖ := by
      refine Asymptotics.IsBigO.of_bound 1 (Filter.Eventually.of_forall fun n ↦ ?_)
      simp only [NNReal.coe_one, one_pow, one_mul, Real.norm_of_nonneg (norm_nonneg _),
        norm_vecSeries, Real.norm_of_nonneg (cauchyCoeff_majorant_nonneg hC_pos.le hr_pos n)]
      exact norm_cauchyCoeff_le_majorant hC_pos.le hr_pos hC n
    simpa using FormalMultilinearSeries.div_le_radius_of_isBigO hbigO
  exact lt_of_lt_of_le hρ0_pos hle

/-- Local real-analytic autonomous Cauchy existence centered at `t₀ = 0`, `z₀ = 0`. -/
private lemma exists_analyticAt_autonomous_ode_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {P : E → E} (hP : AnalyticAt ℝ P 0) :
    ∃ δ > 0, ∃ Z : ℝ → E, Z 0 = 0 ∧ AnalyticOnNhd ℝ Z (Ioo (-δ) δ) ∧
      ∀ t ∈ Ioo (-δ) δ, HasDerivAt Z (P (Z t)) t := by
  obtain ⟨p, hp⟩ := hP
  obtain ⟨rP, hrP⟩ := hp
  have hp_rad : 0 < p.radius := lt_of_lt_of_le hrP.r_pos hrP.r_le
  set q : FormalMultilinearSeries ℝ ℝ E := vecSeries (cauchyCoeff p)
  have hq_rad : 0 < q.radius := exists_pos_lt_radius_vecSeries_cauchyCoeff hp_rad
  have hZ_ball : HasFPowerSeriesOnBall q.sum q 0 q.radius := q.hasFPowerSeriesOnBall hq_rad
  have hZ0 : q.sum 0 = 0 := by
    rw [← hZ_ball.coeff_zero (fun _ ↦ (1 : ℝ)), show q 0 (fun _ ↦ (1 : ℝ)) = cauchyCoeff p 0 from
      vecSeries_apply_ones (cauchyCoeff p) 0]
    exact cauchyCoeff_zero p
  have hZ_at : HasFPowerSeriesAt q.sum q 0 := hZ_ball.hasFPowerSeriesAt
  have hP_at : HasFPowerSeriesAt P p (q.sum 0) := by
    rw [hZ0]; exact hrP.hasFPowerSeriesAt
  have hcomp : HasFPowerSeriesAt (fun t ↦ P (q.sum t)) (p.comp q) 0 := hP_at.comp hZ_at
  have hderiv : HasFPowerSeriesAt (deriv q.sum)
      ((ContinuousLinearMap.apply ℝ E (1 : ℝ)).compFormalMultilinearSeries q.derivSeries) 0 := by
    have happ := (ContinuousLinearMap.apply ℝ E (1 : ℝ)).comp_hasFPowerSeriesOnBall hZ_ball.fderiv
    have hfun : (ContinuousLinearMap.apply ℝ E (1 : ℝ)) ∘ fderiv ℝ q.sum = deriv q.sum := by
      ext t; rfl
    rw [hfun] at happ
    exact happ.hasFPowerSeriesAt
  have hseries_eq :
      (ContinuousLinearMap.apply ℝ E (1 : ℝ)).compFormalMultilinearSeries q.derivSeries =
        p.comp q := by
    ext n
    rw [← ContinuousMultilinearMap.mkPiRing_apply_one_eq_self
      (((ContinuousLinearMap.apply ℝ E (1 : ℝ)).compFormalMultilinearSeries q.derivSeries) n),
      ← ContinuousMultilinearMap.mkPiRing_apply_one_eq_self ((p.comp q) n)]
    congr 1
    simp only [ContinuousLinearMap.compFormalMultilinearSeries_apply,
      ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply,
      ContinuousLinearMap.apply_apply, q.derivSeries_apply_diag n 1]
    have hq_succ : q (n + 1) (fun _ ↦ (1 : ℝ)) = cauchyCoeff p (n + 1) :=
      vecSeries_apply_ones (cauchyCoeff p) (n + 1)
    rw [hq_succ]
    exact congrArg (ContinuousMultilinearMap.mkPiRing ℝ (Fin n)) (nat_smul_cauchyCoeff_succ p n)
  have hev : deriv q.sum =ᶠ[𝓝 (0 : ℝ)] fun t ↦ P (q.sum t) := by
    rw [hseries_eq] at hderiv
    obtain ⟨rd, hrd⟩ := hderiv
    obtain ⟨rc, hrc⟩ := hcomp
    have hmin_pos : 0 < min rd rc := lt_min hrd.r_pos hrc.r_pos
    have hball_mem : Metric.eball (0 : ℝ) (min rd rc) ∈ 𝓝 (0 : ℝ) :=
      Metric.eball_mem_nhds 0 hmin_pos
    refine Filter.mem_of_superset hball_mem fun t ht ↦ ?_
    have hd_sum : HasSum (fun n ↦ (p.comp q) n (fun _ ↦ t)) (deriv q.sum t) := by
      simpa using hrd.hasSum (Metric.eball_subset_eball (min_le_left _ _) ht)
    have hc_sum : HasSum (fun n ↦ (p.comp q) n (fun _ ↦ t)) (P (q.sum t)) := by
      simpa using hrc.hasSum (Metric.eball_subset_eball (min_le_right _ _) ht)
    exact hd_sum.unique hc_sum
  obtain ⟨r₁, hr₁_pos, hr₁_sub⟩ := Metric.eventually_nhds_iff.mp hev
  obtain ⟨r₂, hr₂_pos, hr₂_lt⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hq_rad
  have hr₂_real : 0 < (r₂ : ℝ) := NNReal.coe_pos.mpr (by exact_mod_cast hr₂_pos)
  set δ : ℝ := min r₁ (r₂ : ℝ)
  have hδ_pos : 0 < δ := lt_min hr₁_pos hr₂_real
  have hmem_ball : ∀ t ∈ Ioo (-δ) δ, t ∈ Metric.eball (0 : ℝ) q.radius := fun t ht ↦ by
    rw [Metric.mem_eball, edist_zero_right]
    have htnorm : ‖t‖ < (r₂ : ℝ) := by
      rw [Real.norm_eq_abs, abs_lt]
      exact ⟨lt_of_le_of_lt (neg_le_neg (min_le_right _ _)) ht.1,
        lt_of_lt_of_le ht.2 (min_le_right _ _)⟩
    exact (eNorm_lt_coe.mpr (by exact_mod_cast htnorm)).trans hr₂_lt
  refine ⟨δ, hδ_pos, q.sum, hZ0, fun t ht ↦ hZ_ball.analyticAt_of_mem (hmem_ball t ht), ?_⟩
  intro t ht
  have hdiff : DifferentiableAt ℝ q.sum t :=
    (hZ_ball.analyticAt_of_mem (hmem_ball t ht)).differentiableAt
  have hdist : dist t 0 < r₁ := by
    rw [Real.dist_eq, sub_zero, abs_lt]
    exact ⟨lt_of_le_of_lt (neg_le_neg (min_le_left _ _)) ht.1,
      lt_of_lt_of_le ht.2 (min_le_left _ _)⟩
  have hdeq : deriv q.sum t = P (q.sum t) := hr₁_sub hdist
  rw [← hdeq]
  exact hdiff.hasDerivAt

end MajorantHelpers

/-! ### 2. Local Real-Analytic Autonomous Cauchy Existence and Uniqueness -/

section LocalCauchy

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Local real-analytic Cauchy existence for autonomous systems**: if `P : E → E` is real-analytic
at `z₀` on a real Banach space `E`, then for any `t₀ : ℝ` there exist `δ > 0` and a curve
`Z : ℝ → E` that is real-analytic on `(t₀ - δ, t₀ + δ)`, satisfies `Z t₀ = z₀`, and solves
`Z'(t) = P (Z t)` on `(t₀ - δ, t₀ + δ)`. -/
theorem exists_analyticAt_autonomous_ode_cauchy [CompleteSpace E] {P : E → E} {t₀ : ℝ} {z₀ : E}
    (hP : AnalyticAt ℝ P z₀) :
    ∃ δ > 0, ∃ Z : ℝ → E, Z t₀ = z₀ ∧ AnalyticOnNhd ℝ Z (Ioo (t₀ - δ) (t₀ + δ)) ∧
      ∀ t ∈ Ioo (t₀ - δ) (t₀ + δ), HasDerivAt Z (P (Z t)) t := by
  have hP0 : AnalyticAt ℝ (fun y : E ↦ P (z₀ + y)) 0 :=
    hP.comp_of_eq (analyticAt_const.add analyticAt_id) (by simp)
  obtain ⟨δ, hδ, Z₀, hZ₀0, hZ₀_an, hZ₀_ode⟩ := exists_analyticAt_autonomous_ode_zero hP0
  refine ⟨δ, hδ, fun t ↦ z₀ + Z₀ (t - t₀), by simp [hZ₀0], ?_, ?_⟩
  · intro t ht
    have hshift : t - t₀ ∈ Ioo (-δ) δ := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    exact analyticAt_const.add
      ((hZ₀_an (t - t₀) hshift).comp_of_eq (analyticAt_id.sub analyticAt_const) rfl)
  · intro t ht
    have hshift : t - t₀ ∈ Ioo (-δ) δ := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have h1 : HasDerivAt (fun s ↦ Z₀ (s - t₀)) (P (z₀ + Z₀ (t - t₀))) t := by
      simpa [Function.comp_def] using
        (hZ₀_ode (t - t₀) hshift).scomp t ((hasDerivAt_id t).sub_const t₀)
    exact h1.const_add z₀

/-- Local forward-and-backward Grönwall uniqueness on a small ball around `t₀` whenever `P` is
strictly differentiable (in particular real-analytic) at `Z₁ t₀`. -/
private lemma eventuallyEq_of_hasDerivWithinAt_autonomous_ode_aux {P : E → E} {Z₁ Z₂ : ℝ → E}
    {t₀ a b : ℝ} (ht₀ : t₀ ∈ Icc a b) (hZ₁_eq : Z₁ t₀ = Z₂ t₀)
    (hP : AnalyticAt ℝ P (Z₁ t₀))
    (hZ₁_cont : ContinuousOn Z₁ (Icc a b))
    (hZ₂_cont : ContinuousOn Z₂ (Icc a b))
    (hZ₁_ode : ∀ t ∈ Icc a b, HasDerivWithinAt Z₁ (P (Z₁ t)) (Icc a b) t)
    (hZ₂_ode : ∀ t ∈ Icc a b, HasDerivWithinAt Z₂ (P (Z₂ t)) (Icc a b) t) :
    Z₁ =ᶠ[𝓝[Icc a b] t₀] Z₂ := by
  obtain ⟨K, U, hU_mem, hlip⟩ := hP.hasStrictFDerivAt.exists_lipschitzOnWith
  have hZ₁_nhds : ContinuousWithinAt Z₁ (Icc a b) t₀ := hZ₁_cont t₀ ht₀
  have hZ₂_nhds : ContinuousWithinAt Z₂ (Icc a b) t₀ := hZ₂_cont t₀ ht₀
  have hmem₁ : ∀ᶠ t in 𝓝[Icc a b] t₀, Z₁ t ∈ U := hZ₁_nhds.eventually hU_mem
  have hmem₂ : ∀ᶠ t in 𝓝[Icc a b] t₀, Z₂ t ∈ U :=
    hZ₂_nhds.eventually (hZ₁_eq ▸ hU_mem)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.mp (hmem₁.and hmem₂)
  have hsub_nhds : Metric.ball t₀ ε ∩ Icc a b ∈ 𝓝[Icc a b] t₀ := by
    rw [Set.inter_comm]
    exact inter_mem_nhdsWithin _ (Metric.ball_mem_nhds t₀ hε)
  refine Filter.mem_of_superset hsub_nhds fun t ht ↦ ?_
  have ht_dist : dist t t₀ < ε := Metric.mem_ball.mp ht.1
  have ht_Icc : t ∈ Icc a b := ht.2
  rcases le_total t₀ t with hle | hle
  · -- Forward uniqueness on `[t₀, t]`
    have hsub : Icc t₀ t ⊆ Icc a b := Icc_subset_Icc ht₀.1 ht_Icc.2
    have ht_lt : t - t₀ < ε := by
      rwa [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hle)] at ht_dist
    have hmemU : ∀ s ∈ Ico t₀ t, Z₁ s ∈ U ∧ Z₂ s ∈ U := fun s hs ↦
      hball ⟨by
        rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs.1)]
        linarith [hs.2], hsub (Ico_subset_Icc_self hs)⟩
    have hdist_le := dist_le_of_trajectories_ODE_of_mem
      (v := fun _ ↦ P) (s := fun _ ↦ U) (K := K) (a := t₀) (b := t) (δ := 0)
      (fun _ _ ↦ hlip) (hZ₁_cont.mono hsub)
      (fun s hs ↦ (hZ₁_ode s (hsub (Ico_subset_Icc_self hs))).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem ⟨ht₀.1.trans hs.1, hs.2.trans_le ht_Icc.2⟩))
      (fun s hs ↦ (hmemU s hs).1) (hZ₂_cont.mono hsub)
      (fun s hs ↦ (hZ₂_ode s (hsub (Ico_subset_Icc_self hs))).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem ⟨ht₀.1.trans hs.1, hs.2.trans_le ht_Icc.2⟩))
      (fun s hs ↦ (hmemU s hs).2) (by rw [hZ₁_eq, dist_self])
    have h0 := hdist_le t ⟨hle, le_rfl⟩
    simp only [zero_mul] at h0
    exact dist_le_zero.mp h0
  · -- Backward uniqueness on `[t, t₀]` via time reversal `s ↦ Z (-s)` on `[-t₀, -t]`
    have hsub : Icc t t₀ ⊆ Icc a b := Icc_subset_Icc ht_Icc.1 ht₀.2
    have hneg_lip : LipschitzOnWith K (fun x ↦ -P x) U := fun x hx y hy ↦ by
      simpa [edist_neg_neg] using hlip hx hy
    have hrev_cont : ∀ {Z : ℝ → E}, ContinuousOn Z (Icc a b) →
        ContinuousOn (fun s ↦ Z (-s)) (Icc (-t₀) (-t)) := fun hZ ↦
      hZ.comp continuousOn_neg fun s hs ↦ hsub ⟨by linarith [hs.2], by linarith [hs.1]⟩
    have hrev_ode : ∀ {Z : ℝ → E},
        (∀ s ∈ Icc a b, HasDerivWithinAt Z (P (Z s)) (Icc a b) s) →
        ∀ s ∈ Ico (-t₀) (-t), HasDerivWithinAt (fun u ↦ Z (-u)) (-P (Z (-s))) (Ici s) s := by
      intro Z hZ s hs
      have hmaps : MapsTo (fun u : ℝ ↦ -u) (Icc s (-t)) (Icc a b) := fun u hu ↦
        hsub ⟨by linarith [hu.2], by linarith [hu.1, hs.1]⟩
      have hZ_within := hZ (-s) (hsub ⟨by linarith [hs.2], by linarith [hs.1]⟩)
      have hcomp' : HasDerivWithinAt (fun u ↦ Z (-u)) (-P (Z (-s))) (Icc s (-t)) s := by
        simpa [Function.comp_def] using
          (hZ_within.scomp s ((hasDerivAt_neg s).hasDerivWithinAt) hmaps)
      exact hcomp'.mono_of_mem_nhdsWithin (Icc_mem_nhdsGE hs.2)
    have ht_lt : t₀ - t < ε := by
      rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hle)] at ht_dist; linarith
    have hmemU : ∀ s ∈ Ico (-t₀) (-t), Z₁ (-s) ∈ U ∧ Z₂ (-s) ∈ U := fun s hs ↦
      hball ⟨by
        rw [Metric.mem_ball, Real.dist_eq, abs_of_nonpos (by linarith [hs.1])]
        linarith [hs.2], hsub ⟨by linarith [hs.2], by linarith [hs.1]⟩⟩
    have hdist_le := dist_le_of_trajectories_ODE_of_mem
      (v := fun _ x ↦ -P x) (s := fun _ ↦ U) (K := K) (a := -t₀) (b := -t) (δ := 0)
      (fun _ _ ↦ hneg_lip) (hrev_cont hZ₁_cont) (hrev_ode hZ₁_ode) (fun s hs ↦ (hmemU s hs).1)
      (hrev_cont hZ₂_cont) (hrev_ode hZ₂_ode) (fun s hs ↦ (hmemU s hs).2) (by simp [hZ₁_eq])
    have h0 := hdist_le (-t) ⟨neg_le_neg hle, le_rfl⟩
    simp only [neg_neg, zero_mul] at h0
    exact dist_le_zero.mp h0

/-- **Local germ uniqueness for real-analytic autonomous ODEs**: any two trajectories solving
`Z'(t) = P (Z t)` on a neighborhood of `t₀` and sharing the same value at `t₀` coincide on a
neighborhood of `t₀` whenever `P` is real-analytic at `Z₁ t₀`. -/
theorem eventuallyEq_of_hasDerivAt_autonomous_ode {P : E → E} {Z₁ Z₂ : ℝ → E} {t₀ : ℝ}
    (hZ₁_eq : Z₁ t₀ = Z₂ t₀) (hP : AnalyticAt ℝ P (Z₁ t₀))
    (hZ₁ : ∀ᶠ t in 𝓝 t₀, HasDerivAt Z₁ (P (Z₁ t)) t)
    (hZ₂ : ∀ᶠ t in 𝓝 t₀, HasDerivAt Z₂ (P (Z₂ t)) t) :
    Z₁ =ᶠ[𝓝 t₀] Z₂ := by
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp (hZ₁.and hZ₂)
  let a : ℝ := t₀ - r / 2
  let b : ℝ := t₀ + r / 2
  have ha_lt : a < t₀ := by dsimp [a]; linarith
  have hb_gt : t₀ < b := by dsimp [b]; linarith
  have ht₀ : t₀ ∈ Icc a b := ⟨ha_lt.le, hb_gt.le⟩
  have hsub : Icc a b ⊆ Metric.ball t₀ r := fun t ht ↦ by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    have h1 : t₀ - r / 2 ≤ t := ht.1
    have h2 : t ≤ t₀ + r / 2 := ht.2
    exact ⟨by linarith, by linarith⟩
  have hZ₁_ode : ∀ t ∈ Icc a b, HasDerivWithinAt Z₁ (P (Z₁ t)) (Icc a b) t := fun t ht ↦
    (hball (hsub ht)).1.hasDerivWithinAt
  have hZ₂_ode : ∀ t ∈ Icc a b, HasDerivWithinAt Z₂ (P (Z₂ t)) (Icc a b) t := fun t ht ↦
    (hball (hsub ht)).2.hasDerivWithinAt
  have hwithin := eventuallyEq_of_hasDerivWithinAt_autonomous_ode_aux ht₀ hZ₁_eq hP
    (fun t ht ↦ (hZ₁_ode t ht).continuousWithinAt)
    (fun t ht ↦ (hZ₂_ode t ht).continuousWithinAt)
    hZ₁_ode hZ₂_ode
  have hIcc_mem : Icc a b ∈ 𝓝 t₀ := Icc_mem_nhds ha_lt hb_gt
  rwa [nhdsWithin_eq_nhds.mpr hIcc_mem] at hwithin

/-- **Local germ existence and uniqueness for real-analytic autonomous ODEs**: if `P : E → E` is
real-analytic at `z₀` on a real Banach space `E`, then there exists a local real-analytic solution
`Z` with `Z t₀ = z₀` and `Z' = P ∘ Z` near `t₀`, and any other local solution agrees with `Z` on a
neighborhood of `t₀`. -/
theorem exists_unique_analyticAt_autonomous_ode_cauchy [CompleteSpace E] {P : E → E} {t₀ : ℝ}
    {z₀ : E} (hP : AnalyticAt ℝ P z₀) :
    ∃ Z : ℝ → E, AnalyticAt ℝ Z t₀ ∧ Z t₀ = z₀ ∧
      (∀ᶠ t in 𝓝 t₀, HasDerivAt Z (P (Z t)) t) ∧
      ∀ Z' : ℝ → E, Z' t₀ = z₀ → (∀ᶠ t in 𝓝 t₀, HasDerivAt Z' (P (Z' t)) t) →
        Z' =ᶠ[𝓝 t₀] Z := by
  obtain ⟨δ, hδ, Z, hZt₀, hZ_an, hZ_ode⟩ := exists_analyticAt_autonomous_ode_cauchy hP
  have hIoo_mem : Ioo (t₀ - δ) (t₀ + δ) ∈ 𝓝 t₀ :=
    Ioo_mem_nhds (by linarith) (by linarith)
  refine ⟨Z, hZ_an t₀ ⟨by linarith, by linarith⟩, hZt₀,
    Filter.mem_of_superset hIoo_mem hZ_ode, fun Z' hZ't₀ hZ'_ode ↦ ?_⟩
  exact eventuallyEq_of_hasDerivAt_autonomous_ode (hZ't₀.trans hZt₀.symm)
    (hZ't₀.symm ▸ hP) hZ'_ode (Filter.mem_of_superset hIoo_mem hZ_ode)

end LocalCauchy

/-! ### 3. Compact-Interval Uniqueness, Interior Analyticity, and Analytic Extension -/

section ClosedIntervalExtension

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Compact-interval uniqueness for autonomous ODEs**: if two continuous curves `Z₁, Z₂` on
`[a, b]` solve `Z'(t) = P (Z t)` within `[a, b]`, agree at some `t₀ ∈ [a, b]`, and `P` is
real-analytic at every point `Z₁ t` (`t ∈ [a, b]`), then `Z₁ = Z₂` on all of `[a, b]`. -/
theorem eqOn_Icc_of_hasDerivWithinAt_autonomous_ode {P : E → E} {Z₁ Z₂ : ℝ → E} {a b t₀ : ℝ}
    (ht₀ : t₀ ∈ Icc a b) (hZ₁_eq : Z₁ t₀ = Z₂ t₀)
    (hZ₁_cont : ContinuousOn Z₁ (Icc a b)) (hZ₂_cont : ContinuousOn Z₂ (Icc a b))
    (hZ₁_ode : ∀ t ∈ Icc a b, HasDerivWithinAt Z₁ (P (Z₁ t)) (Icc a b) t)
    (hZ₂_ode : ∀ t ∈ Icc a b, HasDerivWithinAt Z₂ (P (Z₂ t)) (Icc a b) t)
    (hP : ∀ t ∈ Icc a b, AnalyticAt ℝ P (Z₁ t)) :
    EqOn Z₁ Z₂ (Icc a b) := by
  let S : Set (Icc a b) := {x : Icc a b | Z₁ x = Z₂ x}
  have hS_closed : IsClosed S :=
    isClosed_eq hZ₁_cont.domRestrict hZ₂_cont.domRestrict
  have hS_open : IsOpen S := by
    rw [isOpen_iff_mem_nhds]
    intro x hx
    have hev : Z₁ =ᶠ[𝓝[Icc a b] (x : ℝ)] Z₂ :=
      eventuallyEq_of_hasDerivWithinAt_autonomous_ode_aux x.property hx (hP x x.property)
        hZ₁_cont hZ₂_cont hZ₁_ode hZ₂_ode
    rw [eventuallyEq_iff_exists_mem] at hev
    obtain ⟨U, hU_mem, hU_eq⟩ := hev
    rw [mem_nhdsWithin] at hU_mem
    obtain ⟨V, hV_open, hxV, hVU⟩ := hU_mem
    refine Filter.mem_of_superset (hV_open.preimage continuous_subtypeVal |>.mem_nhds hxV) ?_
    intro y hy
    exact hU_eq (hVU ⟨hy, y.property⟩)
  have : PreconnectedSpace (Icc a b) := Subtype.preconnectedSpace isPreconnected_Icc
  have hclopen : IsClopen S := ⟨hS_closed, hS_open⟩
  have hne : S.Nonempty := ⟨⟨t₀, ht₀⟩, hZ₁_eq⟩
  have huniv : S = univ := hclopen.eq_univ hne
  intro t ht
  have : (⟨t, ht⟩ : Icc a b) ∈ S := by rw [huniv]; trivial
  exact this

/-- **Interior real-analyticity for autonomous ODEs on `[a, b]`**: any solution `Z` on `[a, b]` of
`Z'(t) = P (Z t)` on a real Banach space `E`, with `P` real-analytic at every point `Z t`
(`t ∈ [a, b]`), is real-analytic on the open interior `(a, b)`. -/
theorem analyticOnNhd_Ioo_of_hasDerivWithinAt_Icc [CompleteSpace E] {P : E → E} {Z : ℝ → E}
    {a b : ℝ} (hZ_ode : ∀ t ∈ Icc a b, HasDerivWithinAt Z (P (Z t)) (Icc a b) t)
    (hP : ∀ t ∈ Icc a b, AnalyticAt ℝ P (Z t)) :
    AnalyticOnNhd ℝ Z (Ioo a b) := by
  intro t ht
  have ht_Icc : t ∈ Icc a b := Ioo_subset_Icc_self ht
  obtain ⟨δ, hδ, W, hWt, hW_an, hW_ode⟩ := exists_analyticAt_autonomous_ode_cauchy (t₀ := t)
    (hP t ht_Icc)
  have hZ_ev : ∀ᶠ s in 𝓝 t, HasDerivAt Z (P (Z s)) s := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
    exact (hZ_ode s (Ioo_subset_Icc_self hs)).hasDerivAt (Icc_mem_nhds hs.1 hs.2)
  have hW_ev : ∀ᶠ s in 𝓝 t, HasDerivAt W (P (W s)) s := by
    filter_upwards [Ioo_mem_nhds (sub_lt_self t hδ) (lt_add_of_pos_right t hδ)] with s hs
    exact hW_ode s hs
  have heq : Z =ᶠ[𝓝 t] W :=
    eventuallyEq_of_hasDerivAt_autonomous_ode hWt.symm (hP t ht_Icc) hZ_ev hW_ev
  exact (hW_an t ⟨sub_lt_self t hδ, lt_add_of_pos_right t hδ⟩).congr heq.symm

/-- **Closed-interval real-analytic extension for autonomous ODEs**: given `a < b` and a continuous
curve `Z : ℝ → E` on `[a, b]` in a real Banach space `E` solving `Z'(t) = P (Z t)` within `[a, b]`
with `P` real-analytic at every `Z t` (`t ∈ [a, b]`), there exist `ε > 0` and a curve
`Z_ext : ℝ → E` that is real-analytic on `(a - ε, b + ε)`, agrees with `Z` on `[a, b]`, and solves
`Z_ext'(t) = P (Z_ext t)` for every `t ∈ (a - ε, b + ε)`. -/
theorem exists_analyticOnNhd_Ioo_sub_add_of_hasDerivWithinAt_Icc [CompleteSpace E] {P : E → E}
    {Z : ℝ → E} {a b : ℝ} (hab : a < b)
    (hZ_cont : ContinuousOn Z (Icc a b))
    (hZ_ode : ∀ t ∈ Icc a b, HasDerivWithinAt Z (P (Z t)) (Icc a b) t)
    (hP : ∀ t ∈ Icc a b, AnalyticAt ℝ P (Z t)) :
    ∃ ε > 0, ∃ Z_ext : ℝ → E,
      AnalyticOnNhd ℝ Z_ext (Ioo (a - ε) (b + ε)) ∧
      EqOn Z_ext Z (Icc a b) ∧
      ∀ t ∈ Ioo (a - ε) (b + ε), HasDerivAt Z_ext (P (Z_ext t)) t := by
  have ha_mem : a ∈ Icc a b := ⟨le_rfl, hab.le⟩
  have hb_mem : b ∈ Icc a b := ⟨hab.le, le_rfl⟩
  obtain ⟨δ₁, hδ₁, Z₁, hZ₁a, hZ₁_an, hZ₁_ode⟩ :=
    exists_analyticAt_autonomous_ode_cauchy (t₀ := a) (hP a ha_mem)
  obtain ⟨δ₂, hδ₂, Z₂, hZ₂b, hZ₂_an, hZ₂_ode⟩ :=
    exists_analyticAt_autonomous_ode_cauchy (t₀ := b) (hP b hb_mem)
  set ε : ℝ := min δ₁ (min δ₂ ((b - a) / 2))
  have hε_pos : 0 < ε := lt_min hδ₁ (lt_min hδ₂ (by linarith))
  have hε_le₁ : ε ≤ δ₁ := min_le_left _ _
  have hε_le₂ : ε ≤ δ₂ := (min_le_right _ _).trans (min_le_left _ _)
  have hε_le_half : ε ≤ (b - a) / 2 := (min_le_right _ _).trans (min_le_right _ _)
  -- `Z₁` agrees with `Z` on `[a, a + ε)`
  have hZ₁_eq : ∀ t ∈ Ico a (a + ε), Z₁ t = Z t := by
    intro t ht
    have hsub : Icc a t ⊆ Icc a b := Icc_subset_Icc_right (by linarith [ht.2, hε_le_half])
    have hsub_open : Icc a t ⊆ Ioo (a - δ₁) (a + δ₁) := fun s hs ↦
      ⟨by linarith [hs.1, hδ₁], by linarith [hs.2, ht.2, hε_le₁]⟩
    have heq := eqOn_Icc_of_hasDerivWithinAt_autonomous_ode
      (a := a) (b := t) (t₀ := a) ⟨le_rfl, ht.1⟩ (by simp [hZ₁a])
      (hZ_cont.mono hsub)
      (fun s hs ↦ (hZ₁_ode s (hsub_open hs)).continuousAt.continuousWithinAt)
      (fun s hs ↦ (hZ_ode s (hsub hs)).mono hsub)
      (fun s hs ↦ (hZ₁_ode s (hsub_open hs)).hasDerivWithinAt)
      (fun s hs ↦ hP s (hsub hs))
    exact (heq ⟨ht.1, le_rfl⟩).symm
  -- `Z₂` agrees with `Z` on `(b - ε, b]`
  have hZ₂_eq : ∀ t ∈ Ioc (b - ε) b, Z₂ t = Z t := by
    intro t ht
    have hsub : Icc t b ⊆ Icc a b := Icc_subset_Icc_left (by linarith [ht.1, hε_le_half])
    have hsub_open : Icc t b ⊆ Ioo (b - δ₂) (b + δ₂) := fun s hs ↦
      ⟨by linarith [hs.1, ht.1, hε_le₂], by linarith [hs.2, hδ₂]⟩
    have heq := eqOn_Icc_of_hasDerivWithinAt_autonomous_ode
      (a := t) (b := b) (t₀ := b) ⟨ht.2, le_rfl⟩ (by simp [hZ₂b])
      (hZ_cont.mono hsub)
      (fun s hs ↦ (hZ₂_ode s (hsub_open hs)).continuousAt.continuousWithinAt)
      (fun s hs ↦ (hZ_ode s (hsub hs)).mono hsub)
      (fun s hs ↦ (hZ₂_ode s (hsub_open hs)).hasDerivWithinAt)
      (fun s hs ↦ hP s (hsub hs))
    exact (heq ⟨le_rfl, ht.2⟩).symm
  classical
  let Z_ext : ℝ → E := fun t ↦ if t < a then Z₁ t else if t ≤ b then Z t else Z₂ t
  have hExt_eq_Z : EqOn Z_ext Z (Icc a b) := fun t ht ↦ by
    simp only [Z_ext, not_lt.mpr ht.1, ↓reduceIte, ht.2]
  have hExt_eq_Z₁ : EqOn Z_ext Z₁ (Ioo (a - ε) (a + ε)) := fun t ht ↦ by
    simp only [Z_ext]
    split_ifs with h1 h2
    · rfl
    · exact (hZ₁_eq t ⟨not_lt.mp h1, ht.2⟩).symm
    · linarith [ht.2, hε_le_half]
  have hExt_eq_Z₂ : EqOn Z_ext Z₂ (Ioo (b - ε) (b + ε)) := fun t ht ↦ by
    simp only [Z_ext]
    split_ifs with h1 h2
    · linarith [ht.1, hε_le_half]
    · exact (hZ₂_eq t ⟨ht.1, h2⟩).symm
    · rfl
  have hZ_an_Ioo : AnalyticOnNhd ℝ Z (Ioo a b) :=
    analyticOnNhd_Ioo_of_hasDerivWithinAt_Icc hZ_ode hP
  have hlocal : ∀ t ∈ Ioo (a - ε) (b + ε),
      AnalyticAt ℝ Z_ext t ∧ HasDerivAt Z_ext (P (Z_ext t)) t := by
    intro t ht
    by_cases h1 : t < a + ε
    · have ht₁ : t ∈ Ioo (a - ε) (a + ε) := ⟨ht.1, h1⟩
      have ht₁' : t ∈ Ioo (a - δ₁) (a + δ₁) :=
        ⟨by linarith [ht.1, hε_le₁], by linarith [h1, hε_le₁]⟩
      have hev : Z_ext =ᶠ[𝓝 t] Z₁ := Filter.mem_of_superset (Ioo_mem_nhds ht₁.1 ht₁.2) hExt_eq_Z₁
      refine ⟨(hZ₁_an t ht₁').congr hev.symm, ?_⟩
      rw [hExt_eq_Z₁ ht₁]
      exact (hZ₁_ode t ht₁').congr_of_eventuallyEq hev
    · by_cases h2 : b - ε < t
      · have ht₂ : t ∈ Ioo (b - ε) (b + ε) := ⟨h2, ht.2⟩
        have ht₂' : t ∈ Ioo (b - δ₂) (b + δ₂) :=
          ⟨by linarith [h2, hε_le₂], by linarith [ht.2, hε_le₂]⟩
        have hev : Z_ext =ᶠ[𝓝 t] Z₂ := Filter.mem_of_superset (Ioo_mem_nhds ht₂.1 ht₂.2) hExt_eq_Z₂
        refine ⟨(hZ₂_an t ht₂').congr hev.symm, ?_⟩
        rw [hExt_eq_Z₂ ht₂]
        exact (hZ₂_ode t ht₂').congr_of_eventuallyEq hev
      · have ht_mid : t ∈ Ioo a b := ⟨by linarith [not_lt.mp h1, hε_pos],
          by linarith [not_lt.mp h2, hε_pos]⟩
        have hev : Z_ext =ᶠ[𝓝 t] Z := Filter.mem_of_superset (Ioo_mem_nhds ht_mid.1 ht_mid.2)
          fun s hs ↦ hExt_eq_Z (Ioo_subset_Icc_self hs)
        refine ⟨(hZ_an_Ioo t ht_mid).congr hev.symm, ?_⟩
        rw [hExt_eq_Z (Ioo_subset_Icc_self ht_mid)]
        exact ((hZ_ode t (Ioo_subset_Icc_self ht_mid)).hasDerivAt
          (Icc_mem_nhds ht_mid.1 ht_mid.2)).congr_of_eventuallyEq hev
  exact ⟨ε, hε_pos, Z_ext, fun t ht ↦ (hlocal t ht).1, hExt_eq_Z, fun t ht ↦ (hlocal t ht).2⟩

end ClosedIntervalExtension

/-! ### 4. Nontrivial Active Witness and Non-Analytic Sharpness Counterexample -/

section Witnesses

/-- Active witness on `[0, 1]` for `Z'(t) = Z(t)` on `ℝ`: `Real.exp` satisfies all hypotheses of
`exists_analyticOnNhd_Ioo_sub_add_of_hasDerivWithinAt_Icc` and admits an explicit analytic extension
solving the ODE on `(-ε, 1 + ε)`. -/
theorem exists_analytic_extension_exp_witness :
    ∃ ε > 0, ∃ Z_ext : ℝ → ℝ,
      AnalyticOnNhd ℝ Z_ext (Ioo (0 - ε) (1 + ε)) ∧
      EqOn Z_ext Real.exp (Icc 0 1) ∧
      ∀ t ∈ Ioo (0 - ε) (1 + ε), HasDerivAt Z_ext (Z_ext t) t :=
  exists_analyticOnNhd_Ioo_sub_add_of_hasDerivWithinAt_Icc (P := id) (Z := Real.exp)
    zero_lt_one Real.continuous_exp.continuousOn
    (fun t _ ↦ (Real.hasDerivAt_exp t).hasDerivWithinAt)
    (fun _ _ ↦ analyticAt_id)

/-- Sharpness counterexample when real-analyticity of `P` is dropped: for the continuous
non-analytic Peano vector field `P z = 2 * √|z|` on `ℝ`, the zero trajectory `Z₁ t = 0` and the
quadratic trajectory `Z₂ t = (max t 0) ^ 2` both satisfy `Z'(t) = P (Z t)` everywhere on `ℝ` and
agree at `t₀ = 0`, yet are not eventually equal near `0`. -/
theorem not_unique_autonomous_ode_two_sqrt_abs :
    let P : ℝ → ℝ := fun z ↦ 2 * Real.sqrt |z|
    let Z₁ : ℝ → ℝ := fun _ ↦ 0
    let Z₂ : ℝ → ℝ := fun t ↦ (max t 0) ^ 2
    Z₁ 0 = Z₂ 0 ∧
    (∀ t : ℝ, HasDerivAt Z₁ (P (Z₁ t)) t) ∧
    (∀ t : ℝ, HasDerivAt Z₂ (P (Z₂ t)) t) ∧
    ¬ (Z₁ =ᶠ[𝓝 (0 : ℝ)] Z₂) := by
  intro P Z₁ Z₂
  refine ⟨by simp [Z₁, Z₂], fun t ↦ by simpa [P, Z₁] using hasDerivAt_const t (0 : ℝ), ?_, ?_⟩
  · intro t
    rcases lt_trichotomy t 0 with ht | rfl | ht
    · have hev : Z₂ =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := by
        filter_upwards [Iio_mem_nhds ht] with s hs
        simp [Z₂, max_eq_right (le_of_lt hs)]
      have h0 : HasDerivAt (fun _ : ℝ ↦ (0 : ℝ)) (P (Z₂ t)) t := by
        simpa [P, Z₂, max_eq_right (le_of_lt ht)] using hasDerivAt_const t (0 : ℝ)
      exact h0.congr_of_eventuallyEq hev
    · rw [hasDerivAt_iff_tendsto_slope_zero]
      have hP0 : P (Z₂ 0) = 0 := by simp [P, Z₂]
      rw [hP0]
      refine squeeze_zero_norm (a := fun s : ℝ ↦ |s|) (fun s ↦ ?_)
        ((continuous_abs.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds |>.trans (by simp))
      simp only [Z₂, max_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero,
        zero_add, smul_eq_mul, norm_mul, norm_inv, Real.norm_eq_abs, abs_pow]
      by_cases hs : s ≤ 0
      · simp [max_eq_right hs]
      · push Not at hs
        rw [max_eq_left hs.le, abs_of_pos hs]
        field_simp [hs.ne']
        rfl
    · have hev : Z₂ =ᶠ[𝓝 t] fun s ↦ s ^ 2 := by
        filter_upwards [Ioi_mem_nhds ht] with s hs
        simp [Z₂, max_eq_left (le_of_lt hs)]
      have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2) (P (Z₂ t)) t := by
        have h1 : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by
          simpa using (hasDerivAt_pow 2 t)
        have hPeq : P (Z₂ t) = 2 * t := by
          simp only [P, Z₂, max_eq_left ht.le, abs_of_nonneg (sq_nonneg t),
            Real.sqrt_sq ht.le]
        rwa [hPeq]
      exact hsq.congr_of_eventuallyEq hev
  · intro hev
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hev
    have hmem : dist (δ / 2) 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ)]
      exact half_lt_self hδ
    have heq : Z₁ (δ / 2) = Z₂ (δ / 2) := hball hmem
    simp only [Z₁, Z₂, max_eq_left (half_pos hδ).le] at heq
    have hpos : (0 : ℝ) < (δ / 2) ^ 2 := sq_pos_of_pos (half_pos hδ)
    linarith

end Witnesses

end ODE
