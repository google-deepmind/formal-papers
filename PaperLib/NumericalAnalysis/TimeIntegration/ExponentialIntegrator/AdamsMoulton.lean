/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumericalAnalysis.TimeIntegration.ExponentialIntegrator.PhiSeries
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.LinearAlgebra.Lagrange

import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Topology.ContinuousMap.Polynomial

/-!
# Variable-Step Exponential Adams–Moulton Quadrature and Rescaled $\varphi$-Moments

Domain-agnostic theory of rescaled exponential moments
$M_m(\tau, L) = m!\,\tau\,\varphi_{m+1}(\tau L)$ built on `NumericalAnalysis.phiSeries`, nodal
Lagrange Exponential Time Differencing Adams–Moulton (ETD-AM) quadrature weights, closed-form
variable-step stencils and sign structure for orders $1, 2, 3$ ($r = 0, 1, 2$), nonnegativity
clamping contraction, and explicit $(r + 1)$-th order local quadrature error bounds via Taylor's
theorem.

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

* `NumericalAnalysis.etdMoment`: rescaled exponential moment
  $M_m(\tau, L) = m!\,\tau\,\varphi_{m+1}(\tau L)$ resolving removable singularities at
  $\tau = 0$ and $L = 0$.
* `NumericalAnalysis.etdLagrangeWeight`: exponentially weighted Lagrange quadrature weight
  $W_j(t_0, t_1, L; \mathbf{s}) = \int_{t_0}^{t_1} e^{(t_1 - t) L}\,\ell_j(t)\,dt$.
* `NumericalAnalysis.lagrangeQuadWeight`: classical unweighted Lagrange quadrature weight
  $w_j(t_0, t_1; \mathbf{s}) = \int_{t_0}^{t_1} \ell_j(t)\,dt$.
* `NumericalAnalysis.etdAMNodes0`, `NumericalAnalysis.etdAMNodes1`, `NumericalAnalysis.etdAMNodes2`:
  canonical implicit variable-step Adams–Moulton stencils of orders $1, 2, 3$ ($r = 0, 1, 2$).
* `NumericalAnalysis.etdLagrangeLebesgueBound`: explicit algebraic nodal Lebesgue bound
  $\Lambda_r^{\mathrm{nod}}([a, b]; \mathbf{s}) = \sum_{j=0}^r \prod_{k \ne j} (b - a)/|s_j - s_k|$.

## Main results

* `NumericalAnalysis.phiSeries_succ_pos`, `NumericalAnalysis.mul_etdMoment_succ_add`,
  `NumericalAnalysis.etdMoment_zero_of_ne_zero`, `NumericalAnalysis.etdMoment_succ_of_ne_zero`,
  `NumericalAnalysis.integral_exp_mul_pow_eq_etdMoment`,
  `NumericalAnalysis.etdMoment_eq_integral_shift`, `NumericalAnalysis.etdMoment_pos`,
  `NumericalAnalysis.etdMoment_succ_lt`, `NumericalAnalysis.etdMoment_zero_le_mul_exp`:
  recurrences, Duhamel integral identities, strict positivity, and strict decay of `etdMoment`.
* `NumericalAnalysis.sum_etdLagrangeWeight_mul_eval_eq_integral`,
  `NumericalAnalysis.sum_lagrangeQuadWeight_mul_eval_eq_integral`,
  `NumericalAnalysis.sum_etdLagrangeWeight`, `NumericalAnalysis.sum_lagrangeQuadWeight`:
  degree-$\le r$ polynomial exactness and partition-of-unity sums for pairwise distinct nodes.
* `NumericalAnalysis.etdLagrangeWeight_etdAMNodes0_zero`,
  `NumericalAnalysis.etdLagrangeWeight_etdAMNodes1_zero`,
  `NumericalAnalysis.etdLagrangeWeight_etdAMNodes1_one`,
  `NumericalAnalysis.etdLagrangeWeight_etdAMNodes2_zero`,
  `NumericalAnalysis.etdLagrangeWeight_etdAMNodes2_one`,
  `NumericalAnalysis.etdLagrangeWeight_etdAMNodes2_two`, together with `lagrangeQuadWeight_*`
  and sign laws `*_pos` / `*_neg`: closed-form variable-step weights for $r = 0, 1, 2$ and
  universal sign structure.
* `NumericalAnalysis.abs_max_zero_sub_le_abs_sub`,
  `NumericalAnalysis.one_le_etdLagrangeLebesgueBound`,
  `NumericalAnalysis.sum_abs_etdLagrangeWeight_le`,
  `NumericalAnalysis.abs_integral_sub_sum_etdLagrangeWeight_le`,
  `NumericalAnalysis.abs_integral_sub_sum_lagrangeQuadWeight_le`,
  `NumericalAnalysis.abs_max_zero_sum_etdLagrangeWeight_sub_integral_le`, and separation witnesses
  `NumericalAnalysis.exists_*`: clamping contraction and $(r + 1)$-th order local error bounds.

## References

* S. M. Cox and P. C. Matthews, "Exponential Time Differencing for Stiff Systems,"
  *Journal of Computational Physics* 176(2):430--455, 2002.
  DOI: `10.1006/jcph.2002.6995`.
* N. J. Higham, *Functions of Matrices: Theory and Computation*, SIAM, Philadelphia, 2008.
  DOI: `10.1137/1.9780898717778`.
* M. Hochbruck and A. Ostermann, "Exponential integrators,"
  *Acta Numerica* 19:209--286, 2010.
  DOI: `10.1017/s0962492910000048`.
* M. Hochbruck and A. Ostermann, "Exponential multistep methods of Adams-type,"
  *BIT Numerical Mathematics* 51(4):889--908, 2011.
  DOI: `10.1007/s10543-011-0332-6`.
* E. Süli and D. F. Mayers, *An Introduction to Numerical Analysis*,
  Cambridge University Press, 2003.
  DOI: `10.1017/cbo9780511801181`.
* Dianming Hou, Lili Ju, Zhonghua Qiao, *Energy-dissipative spectral renormalization exponential
  integrator method for gradient flow problems*, arXiv:2310.00824 (2023) (source licensed under
  CC BY 4.0).

## Tags

numerical analysis, exponential integrators, Adams-Moulton quadrature, phi-functions, Lebesgue bound
-/

public section

open MeasureTheory Polynomial

namespace NumericalAnalysis

/-! ### 1. Rescaled Exponential Moments (`etdMoment`) -/

/-- For every $m \in \mathbb{N}$ and real argument $a \in \mathbb{R}$, $\varphi_{m+1}(a) > 0$. -/
theorem phiSeries_succ_pos (m : ℕ) (a : ℝ) : 0 < phiSeries (m + 1) a := by
  rw [phiSeries_succ_eq_integral]
  have hrew : (fun θ : ℝ ↦ (θ ^ m / (m.factorial : ℝ)) • NormedSpace.exp ((1 - θ) • a)) =
      fun θ : ℝ ↦ (θ ^ m / (m.factorial : ℝ)) * Real.exp ((1 - θ) * a) := by
    ext θ; simp [← Real.exp_eq_exp_ℝ]
  rw [hrew]
  refine intervalIntegral.integral_pos zero_lt_one (by fun_prop)
    (fun θ hθ ↦ mul_nonneg (div_nonneg (pow_nonneg hθ.1.le m) (Nat.cast_nonneg _))
      (Real.exp_nonneg _)) ⟨1, ⟨zero_le_one, le_rfl⟩, ?_⟩
  simp only [one_pow, sub_self, zero_mul, Real.exp_zero, mul_one]
  exact div_pos zero_lt_one (Nat.cast_pos.mpr m.factorial_pos)

/-- Rescaled exponential moment $M_m(\tau, L) = m!\,\tau\,\varphi_{m+1}(\tau L)$ resolving the
removable singularities of $\int_{t_0}^{t_0 + \tau} e^{(t_0 + \tau - t) L}((t - t_0)/\tau)^m\,dt$
at $\tau = 0$ and $L = 0$. -/
@[expose]
noncomputable def etdMoment (m : ℕ) (τ L : ℝ) : ℝ :=
  (m.factorial : ℝ) * τ * phiSeries (m + 1) (τ * L)

/-- Definitional formula for `etdMoment`. -/
theorem etdMoment_def (m : ℕ) (τ L : ℝ) :
    etdMoment m τ L = (m.factorial : ℝ) * τ * phiSeries (m + 1) (τ * L) := rfl

@[simp, grind =] theorem etdMoment_zero_step (m : ℕ) (L : ℝ) : etdMoment m 0 L = 0 := by
  simp [etdMoment]

@[simp, grind =] theorem etdMoment_zero_linear (m : ℕ) (τ : ℝ) :
    etdMoment m τ 0 = τ / ((m : ℝ) + 1) := by
  rw [etdMoment_def, mul_zero, phiSeries_apply_zero_field, Nat.factorial_succ, Nat.cast_mul,
    Nat.cast_add, Nat.cast_one]
  have hmf : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
  have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
  field_simp

/-- Zeroth rescaled moment at $L = 0$: $M_0(\tau, 0) = \tau$. -/
theorem etdMoment_zero_zero_linear (τ : ℝ) : etdMoment 0 τ 0 = τ := by simp

/-- First rescaled moment at $L = 0$: $M_1(\tau, 0) = \tau / 2$. -/
theorem etdMoment_one_zero_linear (τ : ℝ) : etdMoment 1 τ 0 = τ / 2 := by
  rw [etdMoment_zero_linear]; norm_num

/-- Second rescaled moment at $L = 0$: $M_2(\tau, 0) = \tau / 3$. -/
theorem etdMoment_two_zero_linear (τ : ℝ) : etdMoment 2 τ 0 = τ / 3 := by
  rw [etdMoment_zero_linear]; norm_num

/-- Invertibility-free algebraic recurrence: $(\tau L) M_{m+1}(\tau, L) + \tau = (m + 1) M_m$. -/
theorem mul_etdMoment_succ_add (m : ℕ) (τ L : ℝ) :
    (τ * L) * etdMoment (m + 1) τ L + τ = ((m : ℝ) + 1) * etdMoment m τ L := by
  have hphi := mul_phiSeries_succ (m + 1) (τ * L)
  rw [← Algebra.algebraMap_eq_smul_one, map_inv₀, map_natCast] at hphi
  have hmf : (((m + 1).factorial : ℝ)) ≠ 0 := Nat.cast_ne_zero.mpr (m + 1).factorial_ne_zero
  calc (τ * L) * etdMoment (m + 1) τ L + τ
      = ((m + 1).factorial : ℝ) * τ * ((τ * L) * phiSeries (m + 2) (τ * L)) + τ := by
          rw [etdMoment_def]; ring
    _ = ((m + 1).factorial : ℝ) * τ *
          (phiSeries (m + 1) (τ * L) - (((m + 1).factorial : ℝ))⁻¹) + τ := by rw [hphi]
    _ = ((m + 1).factorial : ℝ) * τ * phiSeries (m + 1) (τ * L) := by field_simp; ring
    _ = ((m : ℝ) + 1) * etdMoment m τ L := by
          rw [etdMoment_def, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]; ring

/-- Closed-form zeroth moment for $L \ne 0$: $M_0(\tau, L) = -(1 / L)(1 - e^{L \tau})$. -/
theorem etdMoment_zero_of_ne_zero {τ L : ℝ} (hL : L ≠ 0) :
    etdMoment 0 τ L = -(1 / L) * (1 - Real.exp (L * τ)) := by
  have hphi := mul_phiSeries_succ 0 (τ * L)
  rw [phiSeries_zero, ← congrFun Real.exp_eq_exp_ℝ (τ * L), Nat.factorial_zero, Nat.cast_one,
    inv_one, one_smul] at hphi
  refine mul_left_cancel₀ hL ?_
  calc L * etdMoment 0 τ L
      = (τ * L) * phiSeries 1 (τ * L) := by rw [etdMoment_def, Nat.factorial_zero]; norm_num; ring
    _ = Real.exp (τ * L) - 1 := hphi
    _ = L * (-(1 / L) * (1 - Real.exp (L * τ))) := by rw [mul_comm τ L]; field_simp; ring

/-- Quotient recurrence for `etdMoment` when $\tau \ne 0$ and $L \ne 0$. -/
theorem etdMoment_succ_of_ne_zero (m : ℕ) {τ L : ℝ} (hτ : τ ≠ 0) (hL : L ≠ 0) :
    etdMoment (m + 1) τ L = -(τ - ((m : ℝ) + 1) * etdMoment m τ L) / (L * τ) :=
  (eq_div_iff (mul_ne_zero hL hτ)).mpr (by linarith [mul_etdMoment_succ_add m τ L])

/-- Explicit quotient formula for $M_1(\tau, L)$ when $\tau \ne 0$ and $L \ne 0$. -/
theorem etdMoment_one_of_ne_zero {τ L : ℝ} (hτ : τ ≠ 0) (hL : L ≠ 0) :
    etdMoment 1 τ L = -(τ - etdMoment 0 τ L) / (L * τ) := by
  simpa using etdMoment_succ_of_ne_zero 0 hτ hL

/-- Explicit quotient formula for $M_2(\tau, L)$ when $\tau \ne 0$ and $L \ne 0$. -/
theorem etdMoment_two_of_ne_zero {τ L : ℝ} (hτ : τ ≠ 0) (hL : L ≠ 0) :
    etdMoment 2 τ L = -(τ - 2 * etdMoment 1 τ L) / (L * τ) := by
  simpa [one_add_one_eq_two] using etdMoment_succ_of_ne_zero 1 hτ hL

/-- Monomial Duhamel integral representation of `etdMoment` on $[0, \tau]$:
$\int_0^\tau e^{(\tau - s) L} s^m\,ds = \tau^m M_m(\tau, L)$. -/
theorem integral_exp_mul_pow_eq_etdMoment (m : ℕ) (τ L : ℝ) :
    ∫ s in (0 : ℝ)..τ, Real.exp ((τ - s) * L) * s ^ m = τ ^ m * etdMoment m τ L := by
  by_cases hτ : τ = 0
  · subst hτ; simp
  · have hcomp := intervalIntegral.integral_comp_mul_left
      (fun s : ℝ ↦ Real.exp ((τ - s) * L) * s ^ m) (a := (0 : ℝ)) (b := (1 : ℝ)) (c := τ) hτ
    simp only [mul_zero, mul_one, smul_eq_mul] at hcomp
    have hsubst : ∫ s in (0 : ℝ)..τ, Real.exp ((τ - s) * L) * s ^ m =
        τ * ∫ θ in (0 : ℝ)..1, Real.exp ((τ - τ * θ) * L) * (τ * θ) ^ m := by
      rw [hcomp, ← mul_assoc, mul_inv_cancel₀ hτ, one_mul]
    rw [hsubst, etdMoment_def, phiSeries_succ_eq_integral]
    have hmf : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
    calc τ * ∫ θ in (0 : ℝ)..1, Real.exp ((τ - τ * θ) * L) * (τ * θ) ^ m
        = ∫ θ in (0 : ℝ)..1, τ * (Real.exp ((τ - τ * θ) * L) * (τ * θ) ^ m) :=
            (intervalIntegral.integral_const_mul _ _).symm
      _ = ∫ θ in (0 : ℝ)..1, (τ ^ m * ((m.factorial : ℝ) * τ)) *
            ((θ ^ m / (m.factorial : ℝ)) • NormedSpace.exp ((1 - θ) • (τ * L))) := by
            refine intervalIntegral.integral_congr fun θ _ ↦ ?_
            simp only [smul_eq_mul, ← Real.exp_eq_exp_ℝ]
            rw [show (τ - τ * θ) * L = (1 - θ) * (τ * L) by ring, mul_pow]; field_simp
      _ = τ ^ m * ((m.factorial : ℝ) * τ * ∫ θ in (0 : ℝ)..1,
            (θ ^ m / (m.factorial : ℝ)) • NormedSpace.exp ((1 - θ) • (τ * L))) := by
            rw [intervalIntegral.integral_const_mul]; ring

/-- Shifted Duhamel integral representation of `etdMoment` over $[t_0, t_0 + \tau]$ for
$\tau \ne 0$: $M_m(\tau, L) = \int_{t_0}^{t_0 + \tau} e^{(t_0 + \tau - t) L}
((t - t_0) / \tau)^m\,dt$. -/
theorem etdMoment_eq_integral_shift (m : ℕ) (t₀ : ℝ) {τ : ℝ} (hτ : τ ≠ 0) (L : ℝ) :
    etdMoment m τ L =
      ∫ t in t₀..(t₀ + τ), Real.exp ((t₀ + τ - t) * L) * ((t - t₀) / τ) ^ m := by
  have hcomp := intervalIntegral.integral_comp_add_left
    (fun t : ℝ ↦ Real.exp ((t₀ + τ - t) * L) * ((t - t₀) / τ) ^ m) t₀ (a := (0 : ℝ)) (b := τ)
  rw [add_zero] at hcomp; rw [← hcomp]
  have hrew : (fun s : ℝ ↦ Real.exp ((t₀ + τ - (t₀ + s)) * L) * ((t₀ + s - t₀) / τ) ^ m) =
      fun s : ℝ ↦ (Real.exp ((τ - s) * L) * s ^ m) / τ ^ m := by
    ext s; rw [show t₀ + τ - (t₀ + s) = τ - s by ring, add_sub_cancel_left, div_pow, mul_div_assoc]
  rw [hrew, intervalIntegral.integral_div, integral_exp_mul_pow_eq_etdMoment,
    mul_div_cancel_left₀ _ (pow_ne_zero m hτ)]

/-- Unconditional shifted integral representation for $M_0(\tau, L)$:
$M_0(\tau, L) = \int_{t_0}^{t_0 + \tau} e^{(t_0 + \tau - t) L}\,dt$. -/
theorem etdMoment_zero_eq_integral_shift (t₀ τ L : ℝ) :
    etdMoment 0 τ L = ∫ t in t₀..(t₀ + τ), Real.exp ((t₀ + τ - t) * L) := by
  have hcomp := intervalIntegral.integral_comp_add_left
    (fun t : ℝ ↦ Real.exp ((t₀ + τ - t) * L)) t₀ (a := (0 : ℝ)) (b := τ)
  rw [add_zero] at hcomp; rw [← hcomp]
  have h0 := integral_exp_mul_pow_eq_etdMoment 0 τ L
  simp only [pow_zero, mul_one, one_mul] at h0; rw [← h0]
  exact intervalIntegral.integral_congr fun s _ ↦ by rw [show t₀ + τ - (t₀ + s) = τ - s by ring]

/-- Strict positivity of `etdMoment`: for $\tau > 0$, $M_m(\tau, L) > 0$ for all $m \in \mathbb{N}$
and $L \in \mathbb{R}$. -/
theorem etdMoment_pos (m : ℕ) {τ : ℝ} (hτ : 0 < τ) (L : ℝ) : 0 < etdMoment m τ L := by
  rw [etdMoment_def]
  exact mul_pos (mul_pos (Nat.cast_pos.mpr m.factorial_pos) hτ) (phiSeries_succ_pos m (τ * L))

/-- Strict decay of `etdMoment` in $m$: for $\tau > 0$ and every $L \in \mathbb{R}$,
$M_{m+1}(\tau, L) < M_m(\tau, L)$. -/
theorem etdMoment_succ_lt (m : ℕ) {τ : ℝ} (hτ : 0 < τ) (L : ℝ) :
    etdMoment (m + 1) τ L < etdMoment m τ L := by
  have hne : τ ≠ 0 := hτ.ne'
  rw [← sub_pos, etdMoment_eq_integral_shift m 0 hne L,
    etdMoment_eq_integral_shift (m + 1) 0 hne L, zero_add]
  have hint1 : IntervalIntegrable
      (fun t : ℝ ↦ Real.exp ((τ - t) * L) * ((t - 0) / τ) ^ m) volume 0 τ :=
    Continuous.intervalIntegrable (by fun_prop) 0 τ
  have hint2 : IntervalIntegrable
      (fun t : ℝ ↦ Real.exp ((τ - t) * L) * ((t - 0) / τ) ^ (m + 1)) volume 0 τ :=
    Continuous.intervalIntegrable (by fun_prop) 0 τ
  rw [← intervalIntegral.integral_sub hint1 hint2]
  refine intervalIntegral.integral_pos hτ (by fun_prop) (fun t ht ↦ ?_)
    ⟨τ / 2, ⟨by linarith, by linarith⟩, ?_⟩
  · have h0 : 0 ≤ t / τ := div_nonneg ht.1.le hτ.le
    have h1 : t / τ ≤ 1 := (div_le_one hτ).mpr ht.2
    have hfac : Real.exp ((τ - t) * L) * ((t - 0) / τ) ^ m -
        Real.exp ((τ - t) * L) * ((t - 0) / τ) ^ (m + 1) =
        Real.exp ((τ - t) * L) * ((t / τ) ^ m * (1 - t / τ)) := by
      rw [sub_zero, pow_succ]; ring
    rw [hfac]
    exact mul_nonneg (Real.exp_nonneg _) (mul_nonneg (pow_nonneg h0 m) (sub_nonneg.mpr h1))
  · have hhalf : (τ / 2 - 0) / τ = 1 / 2 := by field_simp; ring
    rw [hhalf, pow_succ, ← mul_sub]
    refine mul_pos (Real.exp_pos _) ?_
    have hp : 0 < (1 / 2 : ℝ) ^ m := by positivity
    linarith

/-- Upper bound on $M_0(\tau, L)$ for $\tau \ge 0$: $M_0(\tau, L) \le e^{\tau \max(L, 0)} \tau$. -/
theorem etdMoment_zero_le_mul_exp {τ : ℝ} (hτ : 0 ≤ τ) (L : ℝ) :
    etdMoment 0 τ L ≤ Real.exp (τ * max L 0) * τ := by
  rw [etdMoment_zero_eq_integral_shift 0 τ L, zero_add]
  have hle : ∫ t in (0 : ℝ)..τ, Real.exp ((τ - t) * L) ≤
      ∫ _ in (0 : ℝ)..τ, Real.exp (τ * max L 0) := by
    refine intervalIntegral.integral_mono_on hτ (Continuous.intervalIntegrable (by fun_prop) 0 τ)
      intervalIntegrable_const fun t ht ↦ Real.exp_le_exp.mpr ?_
    calc (τ - t) * L ≤ (τ - t) * max L 0 :=
          mul_le_mul_of_nonneg_left (le_max_left L 0) (sub_nonneg.mpr ht.2)
      _ ≤ τ * max L 0 := mul_le_mul_of_nonneg_right (by linarith [ht.1]) (le_max_right L 0)
  simpa [mul_comm] using hle

/-! ### 2. Nodal Lagrange ETD-AM Weights (`etdLagrangeWeight`, `lagrangeQuadWeight`) -/

/-- Exponentially weighted Lagrange quadrature weight
$W_j(t_0, t_1, L; \mathbf{s}) = \int_{t_0}^{t_1} e^{(t_1 - t) L}\,\ell_j(t)\,dt$. -/
@[expose]
noncomputable def etdLagrangeWeight {r : ℕ} (t₀ t₁ L : ℝ) (nodes : Fin (r + 1) → ℝ)
    (j : Fin (r + 1)) : ℝ :=
  ∫ t in t₀..t₁, Real.exp ((t₁ - t) * L) * (Lagrange.basis Finset.univ nodes j).eval t

/-- Definitional formula for `etdLagrangeWeight`. -/
theorem etdLagrangeWeight_def {r : ℕ} (t₀ t₁ L : ℝ) (nodes : Fin (r + 1) → ℝ) (j : Fin (r + 1)) :
    etdLagrangeWeight t₀ t₁ L nodes j =
      ∫ t in t₀..t₁, Real.exp ((t₁ - t) * L) * (Lagrange.basis Finset.univ nodes j).eval t := rfl

/-- Classical unweighted Lagrange quadrature weight $w_j = \int_{t_0}^{t_1} \ell_j(t)\,dt$. -/
@[expose]
noncomputable def lagrangeQuadWeight {r : ℕ} (t₀ t₁ : ℝ) (nodes : Fin (r + 1) → ℝ)
    (j : Fin (r + 1)) : ℝ :=
  ∫ t in t₀..t₁, (Lagrange.basis Finset.univ nodes j).eval t

/-- Definitional formula for `lagrangeQuadWeight`. -/
theorem lagrangeQuadWeight_def {r : ℕ} (t₀ t₁ : ℝ) (nodes : Fin (r + 1) → ℝ) (j : Fin (r + 1)) :
    lagrangeQuadWeight t₀ t₁ nodes j =
      ∫ t in t₀..t₁, (Lagrange.basis Finset.univ nodes j).eval t := rfl

@[simp, grind =] theorem etdLagrangeWeight_zero_linear {r : ℕ} (t₀ t₁ : ℝ)
    (nodes : Fin (r + 1) → ℝ) (j : Fin (r + 1)) :
    etdLagrangeWeight t₀ t₁ 0 nodes j = lagrangeQuadWeight t₀ t₁ nodes j := by
  simp [etdLagrangeWeight, lagrangeQuadWeight]

@[simp, grind =] theorem etdLagrangeWeight_self {r : ℕ} (t₀ L : ℝ) (nodes : Fin (r + 1) → ℝ)
    (j : Fin (r + 1)) : etdLagrangeWeight t₀ t₀ L nodes j = 0 := by simp [etdLagrangeWeight]

@[simp, grind =] theorem lagrangeQuadWeight_self {r : ℕ} (t₀ : ℝ) (nodes : Fin (r + 1) → ℝ)
    (j : Fin (r + 1)) : lagrangeQuadWeight t₀ t₀ nodes j = 0 := by simp [lagrangeQuadWeight]

/-- Exponentially weighted polynomial exactness: for pairwise distinct nodes
$\mathbf{s} \in \mathbb{R}^{r+1}$ and any $p \in \mathbb{R}[X]$ of degree at most $r$,
$\sum_{j=0}^r W_j(t_0, t_1, L; \mathbf{s})\,p(s_j) = \int_{t_0}^{t_1} e^{(t_1 - t) L} p(t)\,dt$. -/
theorem sum_etdLagrangeWeight_mul_eval_eq_integral {r : ℕ} (t₀ t₁ L : ℝ)
    {nodes : Fin (r + 1) → ℝ} (hnodes : Function.Injective nodes) {p : ℝ[X]}
    (hp : p ∈ Polynomial.degreeLE ℝ r) :
    ∑ j : Fin (r + 1), etdLagrangeWeight t₀ t₁ L nodes j * p.eval (nodes j) =
      ∫ t in t₀..t₁, Real.exp ((t₁ - t) * L) * p.eval t := by
  have hdeg : p.degree < (Finset.univ : Finset (Fin (r + 1))).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact Polynomial.mem_degreeLT.mp ((Polynomial.degreeLT_succ_eq_degreeLE (R := ℝ)).symm ▸ hp)
  have hinterp : ∀ t : ℝ, p.eval t =
      ∑ j : Fin (r + 1), (Lagrange.basis Finset.univ nodes j).eval t * p.eval (nodes j) := by
    intro t
    conv_lhs => rw [Lagrange.eq_interpolate hnodes.injOn hdeg]
    simp only [Lagrange.interpolate_apply, Polynomial.eval_finsetSum, Polynomial.eval_mul,
      Polynomial.eval_C, mul_comm]
  have hrew : (fun t : ℝ ↦ Real.exp ((t₁ - t) * L) * p.eval t) = fun t : ℝ ↦ ∑ j : Fin (r + 1),
        (Real.exp ((t₁ - t) * L) * (Lagrange.basis Finset.univ nodes j).eval t) *
          p.eval (nodes j) := by
    ext t; rw [hinterp t, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hrew, intervalIntegral.integral_finsetSum]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [intervalIntegral.integral_mul_const, etdLagrangeWeight_def]
  · intro j _
    exact (((Real.continuous_exp.comp ((continuous_const.sub continuous_id).mul
      continuous_const)).mul (Lagrange.basis Finset.univ nodes j).continuous).mul
        continuous_const).intervalIntegrable t₀ t₁

/-- Classical polynomial exactness: for pairwise distinct nodes $\mathbf{s} \in \mathbb{R}^{r+1}$
and any $p \in \mathbb{R}[X]$ of degree at most $r$,
$\sum_{j=0}^r w_j(t_0, t_1; \mathbf{s})\,p(s_j) = \int_{t_0}^{t_1} p(t)\,dt$. -/
theorem sum_lagrangeQuadWeight_mul_eval_eq_integral {r : ℕ} (t₀ t₁ : ℝ)
    {nodes : Fin (r + 1) → ℝ} (hnodes : Function.Injective nodes) {p : ℝ[X]}
    (hp : p ∈ Polynomial.degreeLE ℝ r) :
    ∑ j : Fin (r + 1), lagrangeQuadWeight t₀ t₁ nodes j * p.eval (nodes j) =
      ∫ t in t₀..t₁, p.eval t := by
  simpa using sum_etdLagrangeWeight_mul_eval_eq_integral t₀ t₁ 0 hnodes hp

/-- Partition-of-unity sum of `etdLagrangeWeight` for pairwise distinct nodes:
$\sum_{j=0}^r W_j(t_0, t_1, L; \mathbf{s}) = M_0(t_1 - t_0, L)$. -/
theorem sum_etdLagrangeWeight {r : ℕ} (t₀ t₁ L : ℝ) {nodes : Fin (r + 1) → ℝ}
    (hnodes : Function.Injective nodes) :
    ∑ j : Fin (r + 1), etdLagrangeWeight t₀ t₁ L nodes j = etdMoment 0 (t₁ - t₀) L := by
  have hp : (1 : ℝ[X]) ∈ Polynomial.degreeLE ℝ r :=
    Polynomial.mem_degreeLE.mpr (Polynomial.degree_one_le.trans (WithBot.coe_le_coe.mpr r.zero_le))
  have h1 := sum_etdLagrangeWeight_mul_eval_eq_integral t₀ t₁ L hnodes hp
  simp only [Polynomial.eval_one, mul_one] at h1
  rw [h1, etdMoment_zero_eq_integral_shift t₀ (t₁ - t₀) L, add_sub_cancel]

/-- Partition-of-unity sum of `lagrangeQuadWeight` for pairwise distinct nodes:
$\sum_{j=0}^r w_j(t_0, t_1; \mathbf{s}) = t_1 - t_0$. -/
theorem sum_lagrangeQuadWeight {r : ℕ} (t₀ t₁ : ℝ) {nodes : Fin (r + 1) → ℝ}
    (hnodes : Function.Injective nodes) :
    ∑ j : Fin (r + 1), lagrangeQuadWeight t₀ t₁ nodes j = t₁ - t₀ := by
  simpa using sum_etdLagrangeWeight t₀ t₁ 0 hnodes

/-! ### 3. Closed-Form Variable-Step Stencils for Orders $1, 2, 3$ ($r = 0, 1, 2$) -/

/-- Canonical implicit 1-node ($r = 0$, order 1) stencil $(t_n + \tau_1)$. -/
@[expose]
def etdAMNodes0 (tₙ τ₁ : ℝ) : Fin 1 → ℝ := ![tₙ + τ₁]

/-- Definitional formula for `etdAMNodes0`. -/
theorem etdAMNodes0_def (tₙ τ₁ : ℝ) : etdAMNodes0 tₙ τ₁ = ![tₙ + τ₁] := rfl

@[simp, grind =] theorem etdAMNodes0_zero (tₙ τ₁ : ℝ) : etdAMNodes0 tₙ τ₁ 0 = tₙ + τ₁ := rfl

/-- Unconditional injectivity of the 1-node stencil `etdAMNodes0`. -/
theorem etdAMNodes0_injective (tₙ τ₁ : ℝ) : Function.Injective (etdAMNodes0 tₙ τ₁) :=
  fun i j _ ↦ Subsingleton.elim i j

/-- Canonical implicit 2-node ($r = 1$, order 2) stencil $(t_n + \tau_1, t_n)$. -/
@[expose]
def etdAMNodes1 (tₙ τ₁ : ℝ) : Fin 2 → ℝ := ![tₙ + τ₁, tₙ]

/-- Definitional formula for `etdAMNodes1`. -/
theorem etdAMNodes1_def (tₙ τ₁ : ℝ) : etdAMNodes1 tₙ τ₁ = ![tₙ + τ₁, tₙ] := rfl

@[simp, grind =] theorem etdAMNodes1_zero (tₙ τ₁ : ℝ) : etdAMNodes1 tₙ τ₁ 0 = tₙ + τ₁ := rfl

@[simp, grind =] theorem etdAMNodes1_one (tₙ τ₁ : ℝ) : etdAMNodes1 tₙ τ₁ 1 = tₙ := rfl

/-- Injectivity of `etdAMNodes1` whenever $\tau_1 \ne 0$. -/
theorem etdAMNodes1_injective (tₙ : ℝ) {τ₁ : ℝ} (hτ₁ : τ₁ ≠ 0) :
    Function.Injective (etdAMNodes1 tₙ τ₁) := by
  intro i j hij; fin_cases i <;> fin_cases j <;> simp_all

/-- Canonical implicit variable-step 3-node ($r = 2$, order 3) stencil
$(t_n + \tau_1, t_n, t_n - \tau_0)$. -/
@[expose]
def etdAMNodes2 (tₙ τ₀ τ₁ : ℝ) : Fin 3 → ℝ := ![tₙ + τ₁, tₙ, tₙ - τ₀]

/-- Definitional formula for `etdAMNodes2`. -/
theorem etdAMNodes2_def (tₙ τ₀ τ₁ : ℝ) : etdAMNodes2 tₙ τ₀ τ₁ = ![tₙ + τ₁, tₙ, tₙ - τ₀] := rfl

@[simp, grind =] theorem etdAMNodes2_zero (tₙ τ₀ τ₁ : ℝ) : etdAMNodes2 tₙ τ₀ τ₁ 0 = tₙ + τ₁ := rfl

@[simp, grind =] theorem etdAMNodes2_one (tₙ τ₀ τ₁ : ℝ) : etdAMNodes2 tₙ τ₀ τ₁ 1 = tₙ := rfl

@[simp, grind =] theorem etdAMNodes2_two (tₙ τ₀ τ₁ : ℝ) : etdAMNodes2 tₙ τ₀ τ₁ 2 = tₙ - τ₀ := rfl

/-- Injectivity of `etdAMNodes2` for positive step sizes $\tau_0 > 0$ and $\tau_1 > 0$. -/
theorem etdAMNodes2_injective (tₙ : ℝ) {τ₀ τ₁ : ℝ} (hτ₀ : 0 < τ₀) (hτ₁ : 0 < τ₁) :
    Function.Injective (etdAMNodes2 tₙ τ₀ τ₁) := by
  intro i j hij; fin_cases i <;> fin_cases j <;> simp_all <;> linarith

/-- Closed-form ETD-AM1 ($r = 0$) weight: $W_0 = M_0(\tau_1, L)$. -/
theorem etdLagrangeWeight_etdAMNodes0_zero (tₙ τ₁ L : ℝ) :
    etdLagrangeWeight tₙ (tₙ + τ₁) L (etdAMNodes0 tₙ τ₁) 0 = etdMoment 0 τ₁ L := by
  simpa [Fin.sum_univ_one] using sum_etdLagrangeWeight tₙ (tₙ + τ₁) L (etdAMNodes0_injective tₙ τ₁)

/-- Closed-form classical AM1 ($r = 0$) weight: $w_0 = \tau_1$. -/
theorem lagrangeQuadWeight_etdAMNodes0_zero (tₙ τ₁ : ℝ) :
    lagrangeQuadWeight tₙ (tₙ + τ₁) (etdAMNodes0 tₙ τ₁) 0 = τ₁ := by
  rw [← etdLagrangeWeight_zero_linear, etdLagrangeWeight_etdAMNodes0_zero,
    etdMoment_zero_zero_linear]

/-- Closed-form ETD-AM2 ($r = 1$) weight at $j = 0$ ($t_{n+1}$) for $\tau_1 \ne 0$:
$W_0 = M_1(\tau_1, L)$. -/
theorem etdLagrangeWeight_etdAMNodes1_zero (tₙ : ℝ) {τ₁ : ℝ} (hτ₁ : τ₁ ≠ 0) (L : ℝ) :
    etdLagrangeWeight tₙ (tₙ + τ₁) L (etdAMNodes1 tₙ τ₁) 0 = etdMoment 1 τ₁ L := by
  rw [etdLagrangeWeight_def, etdMoment_eq_integral_shift 1 tₙ hτ₁ L]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  have herase : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
  rw [Lagrange.basis, herase, Finset.prod_singleton]
  simp only [Lagrange.basisDivisor, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
    Polynomial.eval_X, etdAMNodes1_zero, etdAMNodes1_one, add_sub_cancel_left, pow_one,
    div_eq_inv_mul]

/-- Closed-form classical AM2 ($r = 1$) weight at $j = 0$ ($t_{n+1}$) for $\tau_1 \ne 0$:
$w_0 = \tau_1 / 2$. -/
theorem lagrangeQuadWeight_etdAMNodes1_zero (tₙ : ℝ) {τ₁ : ℝ} (hτ₁ : τ₁ ≠ 0) :
    lagrangeQuadWeight tₙ (tₙ + τ₁) (etdAMNodes1 tₙ τ₁) 0 = τ₁ / 2 := by
  rw [← etdLagrangeWeight_zero_linear, etdLagrangeWeight_etdAMNodes1_zero tₙ hτ₁ 0,
    etdMoment_one_zero_linear]

/-- Closed-form ETD-AM2 ($r = 1$) weight at $j = 1$ ($t_n$) for $\tau_1 \ne 0$:
$W_1 = M_0(\tau_1, L) - M_1(\tau_1, L)$. -/
theorem etdLagrangeWeight_etdAMNodes1_one (tₙ : ℝ) {τ₁ : ℝ} (hτ₁ : τ₁ ≠ 0) (L : ℝ) :
    etdLagrangeWeight tₙ (tₙ + τ₁) L (etdAMNodes1 tₙ τ₁) 1 =
      etdMoment 0 τ₁ L - etdMoment 1 τ₁ L := by
  have hsum := sum_etdLagrangeWeight tₙ (tₙ + τ₁) L (etdAMNodes1_injective tₙ hτ₁)
  rw [Fin.sum_univ_two, etdLagrangeWeight_etdAMNodes1_zero tₙ hτ₁ L, add_sub_cancel_left] at hsum
  linarith

/-- Closed-form classical AM2 ($r = 1$) weight at $j = 1$ ($t_n$) for $\tau_1 \ne 0$:
$w_1 = \tau_1 / 2$. -/
theorem lagrangeQuadWeight_etdAMNodes1_one (tₙ : ℝ) {τ₁ : ℝ} (hτ₁ : τ₁ ≠ 0) :
    lagrangeQuadWeight tₙ (tₙ + τ₁) (etdAMNodes1 tₙ τ₁) 1 = τ₁ / 2 := by
  rw [← etdLagrangeWeight_zero_linear, etdLagrangeWeight_etdAMNodes1_one tₙ hτ₁ 0,
    etdMoment_zero_zero_linear, etdMoment_one_zero_linear]; ring

private theorem exp_shift_integrable (tₙ τ₁ L : ℝ) (m : ℕ) :
    IntervalIntegrable
      (fun t : ℝ ↦ Real.exp ((tₙ + τ₁ - t) * L) * ((t - tₙ) / τ₁) ^ m) volume tₙ (tₙ + τ₁) :=
  Continuous.intervalIntegrable (by fun_prop) tₙ (tₙ + τ₁)

/-- Closed-form variable-step ETD-AM3 ($r = 2$) weight at $j = 0$ ($t_{n+1}$) with step ratio
$\gamma = \tau_1 / \tau_0$ ($\tau_0 > 0, \tau_1 > 0$):
$W_0 = \bigl(M_1(\tau_1, L) + \gamma M_2(\tau_1, L)\bigr) / (1 + \gamma)$. -/
theorem etdLagrangeWeight_etdAMNodes2_zero (tₙ : ℝ) {τ₀ τ₁ : ℝ} (hτ₀ : 0 < τ₀) (hτ₁ : 0 < τ₁)
    (L : ℝ) :
    etdLagrangeWeight tₙ (tₙ + τ₁) L (etdAMNodes2 tₙ τ₀ τ₁) 0 =
      (etdMoment 1 τ₁ L + (τ₁ / τ₀) * etdMoment 2 τ₁ L) / (1 + τ₁ / τ₀) := by
  have hτ₀_ne : τ₀ ≠ 0 := hτ₀.ne'
  have hτ₁_ne : τ₁ ≠ 0 := hτ₁.ne'
  have hbasis : ∀ t : ℝ, (Lagrange.basis Finset.univ (etdAMNodes2 tₙ τ₀ τ₁) 0).eval t =
      (((t - tₙ) / τ₁) ^ 1 + (τ₁ / τ₀) * ((t - tₙ) / τ₁) ^ 2) / (1 + τ₁ / τ₀) := by
    intro t
    have herase : (Finset.univ : Finset (Fin 3)).erase 0 = {1, 2} := by decide
    rw [Lagrange.basis, herase, Finset.prod_pair (by decide), Polynomial.eval_mul]
    simp only [Lagrange.basisDivisor, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
      Polynomial.eval_X, etdAMNodes2_zero, etdAMNodes2_one, etdAMNodes2_two, add_sub_cancel_left]
    rw [show tₙ + τ₁ - (tₙ - τ₀) = τ₁ + τ₀ by ring]
    have hsum_ne : τ₁ + τ₀ ≠ 0 := by linarith
    have h1γ_ne : 1 + τ₁ / τ₀ ≠ 0 := by positivity
    field_simp [hsum_ne, h1γ_ne, hτ₀_ne, hτ₁_ne]; ring
  rw [etdLagrangeWeight_def]
  have hrew : (fun t : ℝ ↦ Real.exp ((tₙ + τ₁ - t) * L) *
          (Lagrange.basis Finset.univ (etdAMNodes2 tₙ τ₀ τ₁) 0).eval t) =
      fun t : ℝ ↦ (Real.exp ((tₙ + τ₁ - t) * L) * ((t - tₙ) / τ₁) ^ 1 +
        (τ₁ / τ₀) * (Real.exp ((tₙ + τ₁ - t) * L) * ((t - tₙ) / τ₁) ^ 2)) / (1 + τ₁ / τ₀) := by
    ext t; rw [hbasis t]; ring
  rw [hrew, intervalIntegral.integral_div,
    intervalIntegral.integral_add (exp_shift_integrable tₙ τ₁ L 1)
      ((exp_shift_integrable tₙ τ₁ L 2).const_mul (τ₁ / τ₀)),
    intervalIntegral.integral_const_mul, ← etdMoment_eq_integral_shift 1 tₙ hτ₁_ne L,
    ← etdMoment_eq_integral_shift 2 tₙ hτ₁_ne L]

/-- Closed-form variable-step classical AM3 ($r = 2$) weight at $j = 0$ ($t_{n+1}$):
$w_0 = \tau_1 (2 \gamma + 3) / \bigl(6 (1 + \gamma)\bigr)$. -/
theorem lagrangeQuadWeight_etdAMNodes2_zero (tₙ : ℝ) {τ₀ τ₁ : ℝ} (hτ₀ : 0 < τ₀) (hτ₁ : 0 < τ₁) :
    lagrangeQuadWeight tₙ (tₙ + τ₁) (etdAMNodes2 tₙ τ₀ τ₁) 0 =
      τ₁ * (2 * (τ₁ / τ₀) + 3) / (6 * (1 + τ₁ / τ₀)) := by
  have h1γ_ne : 1 + τ₁ / τ₀ ≠ 0 := by positivity
  rw [← etdLagrangeWeight_zero_linear, etdLagrangeWeight_etdAMNodes2_zero tₙ hτ₀ hτ₁ 0,
    etdMoment_one_zero_linear, etdMoment_two_zero_linear]; field_simp [h1γ_ne]; ring

/-- Closed-form variable-step ETD-AM3 ($r = 2$) weight at $j = 2$ ($t_{n-1}$) with step ratio
$\gamma = \tau_1 / \tau_0$ ($\tau_0 > 0, \tau_1 > 0$):
$W_2 = -(\gamma^2 / (1 + \gamma))\bigl(M_1(\tau_1, L) - M_2(\tau_1, L)\bigr)$. -/
theorem etdLagrangeWeight_etdAMNodes2_two (tₙ : ℝ) {τ₀ τ₁ : ℝ} (hτ₀ : 0 < τ₀) (hτ₁ : 0 < τ₁)
    (L : ℝ) :
    etdLagrangeWeight tₙ (tₙ + τ₁) L (etdAMNodes2 tₙ τ₀ τ₁) 2 =
      -((τ₁ / τ₀) ^ 2 / (1 + τ₁ / τ₀)) * (etdMoment 1 τ₁ L - etdMoment 2 τ₁ L) := by
  have hτ₀_ne : τ₀ ≠ 0 := hτ₀.ne'
  have hτ₁_ne : τ₁ ≠ 0 := hτ₁.ne'
  have hbasis : ∀ t : ℝ, (Lagrange.basis Finset.univ (etdAMNodes2 tₙ τ₀ τ₁) 2).eval t =
      -((τ₁ / τ₀) ^ 2 / (1 + τ₁ / τ₀)) * (((t - tₙ) / τ₁) ^ 1 - ((t - tₙ) / τ₁) ^ 2) := by
    intro t
    have herase : (Finset.univ : Finset (Fin 3)).erase 2 = {0, 1} := by decide
    rw [Lagrange.basis, herase, Finset.prod_pair (by decide), Polynomial.eval_mul]
    simp only [Lagrange.basisDivisor, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
      Polynomial.eval_X, etdAMNodes2_zero, etdAMNodes2_one, etdAMNodes2_two]
    rw [show tₙ - τ₀ - (tₙ + τ₁) = -(τ₀ + τ₁) by ring, show tₙ - τ₀ - tₙ = -τ₀ by ring]
    have hsum_ne : τ₀ + τ₁ ≠ 0 := by linarith
    have h1γ_ne : 1 + τ₁ / τ₀ ≠ 0 := by positivity
    field_simp [hsum_ne, h1γ_ne, hτ₀_ne, hτ₁_ne]; ring
  rw [etdLagrangeWeight_def]
  have hrew : (fun t : ℝ ↦ Real.exp ((tₙ + τ₁ - t) * L) *
          (Lagrange.basis Finset.univ (etdAMNodes2 tₙ τ₀ τ₁) 2).eval t) =
      fun t : ℝ ↦ (-((τ₁ / τ₀) ^ 2 / (1 + τ₁ / τ₀))) *
        (Real.exp ((tₙ + τ₁ - t) * L) * ((t - tₙ) / τ₁) ^ 1 -
          Real.exp ((tₙ + τ₁ - t) * L) * ((t - tₙ) / τ₁) ^ 2) := by
    ext t; rw [hbasis t]; ring
  rw [hrew, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub (exp_shift_integrable tₙ τ₁ L 1) (exp_shift_integrable tₙ τ₁ L 2),
    ← etdMoment_eq_integral_shift 1 tₙ hτ₁_ne L, ← etdMoment_eq_integral_shift 2 tₙ hτ₁_ne L]

/-- Closed-form variable-step classical AM3 ($r = 2$) weight at $j = 2$ ($t_{n-1}$):
$w_2 = -(\gamma^2 \tau_1) / \bigl(6 (1 + \gamma)\bigr)$. -/
theorem lagrangeQuadWeight_etdAMNodes2_two (tₙ : ℝ) {τ₀ τ₁ : ℝ} (hτ₀ : 0 < τ₀) (hτ₁ : 0 < τ₁) :
    lagrangeQuadWeight tₙ (tₙ + τ₁) (etdAMNodes2 tₙ τ₀ τ₁) 2 =
      -((τ₁ / τ₀) ^ 2 * τ₁) / (6 * (1 + τ₁ / τ₀)) := by
  have h1γ_ne : 1 + τ₁ / τ₀ ≠ 0 := by positivity
  rw [← etdLagrangeWeight_zero_linear, etdLagrangeWeight_etdAMNodes2_two tₙ hτ₀ hτ₁ 0,
    etdMoment_one_zero_linear, etdMoment_two_zero_linear]; field_simp [h1γ_ne]; ring

/-- Closed-form variable-step ETD-AM3 ($r = 2$) weight at $j = 1$ ($t_n$) with step ratio
$\gamma = \tau_1 / \tau_0$ ($\tau_0 > 0, \tau_1 > 0$):
$W_1 = M_0(\tau_1, L) - M_1(\tau_1, L) + \gamma\bigl(M_1(\tau_1, L) - M_2(\tau_1, L)\bigr)$. -/
theorem etdLagrangeWeight_etdAMNodes2_one (tₙ : ℝ) {τ₀ τ₁ : ℝ} (hτ₀ : 0 < τ₀) (hτ₁ : 0 < τ₁)
    (L : ℝ) :
    etdLagrangeWeight tₙ (tₙ + τ₁) L (etdAMNodes2 tₙ τ₀ τ₁) 1 =
      etdMoment 0 τ₁ L - etdMoment 1 τ₁ L +
        (τ₁ / τ₀) * (etdMoment 1 τ₁ L - etdMoment 2 τ₁ L) := by
  have hsum := sum_etdLagrangeWeight tₙ (tₙ + τ₁) L (etdAMNodes2_injective tₙ hτ₀ hτ₁)
  rw [Fin.sum_univ_three, add_sub_cancel_left, etdLagrangeWeight_etdAMNodes2_zero tₙ hτ₀ hτ₁ L,
    etdLagrangeWeight_etdAMNodes2_two tₙ hτ₀ hτ₁ L] at hsum
  have h1γ_ne : 1 + τ₁ / τ₀ ≠ 0 := by positivity
  have hlin : etdLagrangeWeight tₙ (tₙ + τ₁) L (etdAMNodes2 tₙ τ₀ τ₁) 1 =
      etdMoment 0 τ₁ L - (etdMoment 1 τ₁ L + (τ₁ / τ₀) * etdMoment 2 τ₁ L) / (1 + τ₁ / τ₀) -
        (-((τ₁ / τ₀) ^ 2 / (1 + τ₁ / τ₀)) * (etdMoment 1 τ₁ L - etdMoment 2 τ₁ L)) := by linarith
  rw [hlin]; field_simp [h1γ_ne]; ring

/-- Closed-form variable-step classical AM3 ($r = 2$) weight at $j = 1$ ($t_n$):
$w_1 = \frac{3 + \gamma}{6} \tau_1$. -/
theorem lagrangeQuadWeight_etdAMNodes2_one (tₙ : ℝ) {τ₀ τ₁ : ℝ} (hτ₀ : 0 < τ₀) (hτ₁ : 0 < τ₁) :
    lagrangeQuadWeight tₙ (tₙ + τ₁) (etdAMNodes2 tₙ τ₀ τ₁) 1 = (3 + τ₁ / τ₀) / 6 * τ₁ := by
  rw [← etdLagrangeWeight_zero_linear, etdLagrangeWeight_etdAMNodes2_one tₙ hτ₀ hτ₁ 0,
    etdMoment_zero_zero_linear, etdMoment_one_zero_linear, etdMoment_two_zero_linear]; ring

/-- Strict positivity of ETD-AM1 ($r = 0$) weights for $\tau_1 > 0$ and every $L \in \mathbb{R}$. -/
theorem etdLagrangeWeight_etdAMNodes0_pos (tₙ : ℝ) {τ₁ : ℝ} (hτ₁ : 0 < τ₁) (L : ℝ) (j : Fin 1) :
    0 < etdLagrangeWeight tₙ (tₙ + τ₁) L (etdAMNodes0 tₙ τ₁) j := by
  rw [Subsingleton.elim j 0, etdLagrangeWeight_etdAMNodes0_zero]; exact etdMoment_pos 0 hτ₁ L

/-- Strict positivity of classical AM1 ($r = 0$) weights for $\tau_1 > 0$. -/
theorem lagrangeQuadWeight_etdAMNodes0_pos (tₙ : ℝ) {τ₁ : ℝ} (hτ₁ : 0 < τ₁) (j : Fin 1) :
    0 < lagrangeQuadWeight tₙ (tₙ + τ₁) (etdAMNodes0 tₙ τ₁) j := by
  simpa using etdLagrangeWeight_etdAMNodes0_pos tₙ hτ₁ 0 j

/-- Strict positivity of all ETD-AM2 ($r = 1$) weights for $\tau_1 > 0$ and $L \in \mathbb{R}$. -/
theorem etdLagrangeWeight_etdAMNodes1_pos (tₙ : ℝ) {τ₁ : ℝ} (hτ₁ : 0 < τ₁) (L : ℝ) (j : Fin 2) :
    0 < etdLagrangeWeight tₙ (tₙ + τ₁) L (etdAMNodes1 tₙ τ₁) j := by
  fin_cases j
  · change 0 < etdLagrangeWeight tₙ (tₙ + τ₁) L (etdAMNodes1 tₙ τ₁) 0
    rw [etdLagrangeWeight_etdAMNodes1_zero tₙ hτ₁.ne' L]; exact etdMoment_pos 1 hτ₁ L
  · change 0 < etdLagrangeWeight tₙ (tₙ + τ₁) L (etdAMNodes1 tₙ τ₁) 1
    rw [etdLagrangeWeight_etdAMNodes1_one tₙ hτ₁.ne' L]
    exact sub_pos.mpr (etdMoment_succ_lt 0 hτ₁ L)

/-- Strict positivity of all classical AM2 ($r = 1$) weights for $\tau_1 > 0$. -/
theorem lagrangeQuadWeight_etdAMNodes1_pos (tₙ : ℝ) {τ₁ : ℝ} (hτ₁ : 0 < τ₁) (j : Fin 2) :
    0 < lagrangeQuadWeight tₙ (tₙ + τ₁) (etdAMNodes1 tₙ τ₁) j := by
  simpa using etdLagrangeWeight_etdAMNodes1_pos tₙ hτ₁ 0 j

/-- Strict positivity of the $j = 0$ ($t_{n+1}$) ETD-AM3 ($r = 2$) weight. -/
theorem etdLagrangeWeight_etdAMNodes2_zero_pos (tₙ : ℝ) {τ₀ τ₁ : ℝ} (hτ₀ : 0 < τ₀)
    (hτ₁ : 0 < τ₁) (L : ℝ) : 0 < etdLagrangeWeight tₙ (tₙ + τ₁) L (etdAMNodes2 tₙ τ₀ τ₁) 0 := by
  rw [etdLagrangeWeight_etdAMNodes2_zero tₙ hτ₀ hτ₁ L]
  have hm1 := etdMoment_pos 1 hτ₁ L; have hm2 := etdMoment_pos 2 hτ₁ L; positivity

/-- Strict positivity of the $j = 0$ ($t_{n+1}$) classical AM3 ($r = 2$) weight. -/
theorem lagrangeQuadWeight_etdAMNodes2_zero_pos (tₙ : ℝ) {τ₀ τ₁ : ℝ} (hτ₀ : 0 < τ₀)
    (hτ₁ : 0 < τ₁) : 0 < lagrangeQuadWeight tₙ (tₙ + τ₁) (etdAMNodes2 tₙ τ₀ τ₁) 0 := by
  simpa using etdLagrangeWeight_etdAMNodes2_zero_pos tₙ hτ₀ hτ₁ 0

/-- Strict positivity of the $j = 1$ ($t_n$) ETD-AM3 ($r = 2$) weight. -/
theorem etdLagrangeWeight_etdAMNodes2_one_pos (tₙ : ℝ) {τ₀ τ₁ : ℝ} (hτ₀ : 0 < τ₀)
    (hτ₁ : 0 < τ₁) (L : ℝ) : 0 < etdLagrangeWeight tₙ (tₙ + τ₁) L (etdAMNodes2 tₙ τ₀ τ₁) 1 := by
  rw [etdLagrangeWeight_etdAMNodes2_one tₙ hτ₀ hτ₁ L]
  have hd0 := sub_pos.mpr (etdMoment_succ_lt 0 hτ₁ L)
  have hd1 := sub_pos.mpr (etdMoment_succ_lt 1 hτ₁ L); positivity

/-- Strict positivity of the $j = 1$ ($t_n$) classical AM3 ($r = 2$) weight. -/
theorem lagrangeQuadWeight_etdAMNodes2_one_pos (tₙ : ℝ) {τ₀ τ₁ : ℝ} (hτ₀ : 0 < τ₀)
    (hτ₁ : 0 < τ₁) : 0 < lagrangeQuadWeight tₙ (tₙ + τ₁) (etdAMNodes2 tₙ τ₀ τ₁) 1 := by
  simpa using etdLagrangeWeight_etdAMNodes2_one_pos tₙ hτ₀ hτ₁ 0

/-- Strict negativity of the $j = 2$ ($t_{n-1}$) tail ETD-AM3 ($r = 2$) weight. -/
theorem etdLagrangeWeight_etdAMNodes2_two_neg (tₙ : ℝ) {τ₀ τ₁ : ℝ} (hτ₀ : 0 < τ₀)
    (hτ₁ : 0 < τ₁) (L : ℝ) : etdLagrangeWeight tₙ (tₙ + τ₁) L (etdAMNodes2 tₙ τ₀ τ₁) 2 < 0 := by
  rw [etdLagrangeWeight_etdAMNodes2_two tₙ hτ₀ hτ₁ L, neg_mul, neg_lt_zero]
  have hd1 := sub_pos.mpr (etdMoment_succ_lt 1 hτ₁ L); positivity

/-- Strict negativity of the $j = 2$ ($t_{n-1}$) tail classical AM3 ($r = 2$) weight. -/
theorem lagrangeQuadWeight_etdAMNodes2_two_neg (tₙ : ℝ) {τ₀ τ₁ : ℝ} (hτ₀ : 0 < τ₀)
    (hτ₁ : 0 < τ₁) : lagrangeQuadWeight tₙ (tₙ + τ₁) (etdAMNodes2 tₙ τ₀ τ₁) 2 < 0 := by
  simpa using etdLagrangeWeight_etdAMNodes2_two_neg tₙ hτ₀ hτ₁ 0

/-! ### 4. Local $(r + 1)$-th Order Quadrature Error Bounds, Clamping, and Sharpness Witnesses -/

/-- Nonnegativity clamping contraction: projecting $q \in \mathbb{R}$ onto $[0, \infty)$ via
$\max(q, 0)$ never increases its distance to a nonnegative target $I \ge 0$. -/
theorem abs_max_zero_sub_le_abs_sub {q I : ℝ} (hI : 0 ≤ I) : |max q 0 - I| ≤ |q - I| := by
  rcases le_total 0 q with hq | hq
  · rw [max_eq_left hq]
  · rw [max_eq_right hq, zero_sub, abs_neg, abs_of_nonneg hI,
      abs_of_nonpos (sub_nonpos.mpr (hq.trans hI))]; linarith

/-- Explicit algebraic nodal Lebesgue bound
$\Lambda_r^{\mathrm{nod}}([a, b]; \mathbf{s}) = \sum_{j=0}^r \prod_{k \ne j} (b - a)/|s_j - s_k|$
majorizing $\sum_{j=0}^r |\ell_j(t)|$ uniformly for all $t \in [a, b]$ when $s_k \in [a, b]$. -/
@[expose]
noncomputable def etdLagrangeLebesgueBound {r : ℕ} (a b : ℝ) (nodes : Fin (r + 1) → ℝ) : ℝ :=
  ∑ j : Fin (r + 1), ∏ k ∈ Finset.univ.erase j, ((b - a) / |nodes j - nodes k|)

/-- Definitional formula for `etdLagrangeLebesgueBound`. -/
theorem etdLagrangeLebesgueBound_def {r : ℕ} (a b : ℝ) (nodes : Fin (r + 1) → ℝ) :
    etdLagrangeLebesgueBound a b nodes =
      ∑ j : Fin (r + 1), ∏ k ∈ Finset.univ.erase j, ((b - a) / |nodes j - nodes k|) := rfl

@[simp, grind =] theorem etdLagrangeLebesgueBound_fin_one (a b : ℝ) (nodes : Fin 1 → ℝ) :
    etdLagrangeLebesgueBound a b nodes = 1 := by simp [etdLagrangeLebesgueBound]

/-- Nonnegativity of `etdLagrangeLebesgueBound` whenever $a \le b$. -/
theorem etdLagrangeLebesgueBound_nonneg {r : ℕ} {a b : ℝ} (hab : a ≤ b)
    (nodes : Fin (r + 1) → ℝ) : 0 ≤ etdLagrangeLebesgueBound a b nodes :=
  Finset.sum_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦
    div_nonneg (sub_nonneg.mpr hab) (abs_nonneg _)

private theorem sum_abs_eval_basis_le {r : ℕ} {a b t : ℝ} {nodes : Fin (r + 1) → ℝ}
    (ht : t ∈ Set.Icc a b) (hnodes_mem : ∀ k, nodes k ∈ Set.Icc a b) :
    ∑ j : Fin (r + 1), |(Lagrange.basis Finset.univ nodes j).eval t| ≤
      etdLagrangeLebesgueBound a b nodes := by
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [Lagrange.basis, Polynomial.eval_prod, Finset.abs_prod]
  gcongr with k _
  simp only [Lagrange.basisDivisor, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
    Polynomial.eval_X, ← div_eq_inv_mul, abs_div]
  exact div_le_div_of_nonneg_right
    (abs_le.mpr ⟨by linarith [ht.1, (hnodes_mem k).2], by linarith [ht.2, (hnodes_mem k).1]⟩)
    (abs_nonneg _)

/-- For pairwise distinct nodes in $[a, b]$, `etdLagrangeLebesgueBound` is at least $1$. -/
theorem one_le_etdLagrangeLebesgueBound {r : ℕ} {a b : ℝ} {nodes : Fin (r + 1) → ℝ}
    (hnodes : Function.Injective nodes) (hnodes_mem : ∀ j, nodes j ∈ Set.Icc a b) :
    1 ≤ etdLagrangeLebesgueBound a b nodes := by
  have hsum : ∑ j : Fin (r + 1), (Lagrange.basis Finset.univ nodes j).eval (nodes 0) = 1 := by
    rw [← Polynomial.eval_finsetSum, Lagrange.sum_basis hnodes.injOn Finset.univ_nonempty,
      Polynomial.eval_one]
  calc (1 : ℝ)
      = |∑ j : Fin (r + 1), (Lagrange.basis Finset.univ nodes j).eval (nodes 0)| := by simp [hsum]
    _ ≤ ∑ j : Fin (r + 1), |(Lagrange.basis Finset.univ nodes j).eval (nodes 0)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ etdLagrangeLebesgueBound a b nodes := sum_abs_eval_basis_le (hnodes_mem 0) hnodes_mem

/-- Sum of absolute ETD-AM Lagrange weights on $[t_0, t_1] \subseteq [a, b]$ ($t_0 \le t_1$)
bounded by `etdLagrangeLebesgueBound a b nodes * etdMoment 0 (t₁ - t₀) L`. -/
theorem sum_abs_etdLagrangeWeight_le {r : ℕ} {a b t₀ t₁ : ℝ} {nodes : Fin (r + 1) → ℝ}
    (ht₀ : t₀ ∈ Set.Icc a b) (ht₁ : t₁ ∈ Set.Icc a b) (ht₀₁ : t₀ ≤ t₁)
    (hnodes_mem : ∀ j, nodes j ∈ Set.Icc a b) (L : ℝ) :
    ∑ j : Fin (r + 1), |etdLagrangeWeight t₀ t₁ L nodes j| ≤
      etdLagrangeLebesgueBound a b nodes * etdMoment 0 (t₁ - t₀) L := by
  have hcont_abs : ∀ j : Fin (r + 1), Continuous
      (fun t : ℝ ↦ |Real.exp ((t₁ - t) * L) * (Lagrange.basis Finset.univ nodes j).eval t|) :=
    fun j ↦ ((Real.continuous_exp.comp ((continuous_const.sub continuous_id).mul
      continuous_const)).mul (Lagrange.basis Finset.univ nodes j).continuous).abs
  have hcont_sum : Continuous (fun t : ℝ ↦ ∑ j : Fin (r + 1),
      |Real.exp ((t₁ - t) * L) * (Lagrange.basis Finset.univ nodes j).eval t|) :=
    continuous_finsetSum _ fun j _ ↦ hcont_abs j
  calc ∑ j : Fin (r + 1), |etdLagrangeWeight t₀ t₁ L nodes j|
      ≤ ∑ j : Fin (r + 1), ∫ t in t₀..t₁,
          |Real.exp ((t₁ - t) * L) * (Lagrange.basis Finset.univ nodes j).eval t| :=
        Finset.sum_le_sum fun j _ ↦ intervalIntegral.abs_integral_le_integral_abs ht₀₁
    _ = ∫ t in t₀..t₁, ∑ j : Fin (r + 1),
          |Real.exp ((t₁ - t) * L) * (Lagrange.basis Finset.univ nodes j).eval t| :=
        (intervalIntegral.integral_finsetSum fun j _ ↦ (hcont_abs j).intervalIntegrable t₀ t₁).symm
    _ ≤ ∫ t in t₀..t₁, etdLagrangeLebesgueBound a b nodes * Real.exp ((t₁ - t) * L) := by
        refine intervalIntegral.integral_mono_on ht₀₁ (hcont_sum.intervalIntegrable t₀ t₁)
          (Continuous.intervalIntegrable (by fun_prop) t₀ t₁) fun t ht ↦ ?_
        have htab : t ∈ Set.Icc a b := ⟨ht₀.1.trans ht.1, ht.2.trans ht₁.2⟩
        simp_rw [abs_mul, abs_of_pos (Real.exp_pos _), ← Finset.mul_sum]
        rw [mul_comm (Real.exp _)]
        exact mul_le_mul_of_nonneg_right (sum_abs_eval_basis_le htab hnodes_mem) (Real.exp_nonneg _)
    _ = etdLagrangeLebesgueBound a b nodes * etdMoment 0 (t₁ - t₀) L := by
        rw [intervalIntegral.integral_const_mul,
          etdMoment_zero_eq_integral_shift t₀ (t₁ - t₀) L, add_sub_cancel]

/-- Sum of absolute unweighted Lagrange quadrature weights on $[t_0, t_1] \subseteq [a, b]$
($t_0 \le t_1$) bounded by `etdLagrangeLebesgueBound a b nodes * (t₁ - t₀)`. -/
theorem sum_abs_lagrangeQuadWeight_le {r : ℕ} {a b t₀ t₁ : ℝ} {nodes : Fin (r + 1) → ℝ}
    (ht₀ : t₀ ∈ Set.Icc a b) (ht₁ : t₁ ∈ Set.Icc a b) (ht₀₁ : t₀ ≤ t₁)
    (hnodes_mem : ∀ j, nodes j ∈ Set.Icc a b) :
    ∑ j : Fin (r + 1), |lagrangeQuadWeight t₀ t₁ nodes j| ≤
      etdLagrangeLebesgueBound a b nodes * (t₁ - t₀) := by
  simpa using sum_abs_etdLagrangeWeight_le ht₀ ht₁ ht₀₁ hnodes_mem 0

private noncomputable def taylorPolyWithin (u : ℝ → ℝ) (r : ℕ) (s : Set ℝ) (x₀ : ℝ) : ℝ[X] :=
  ∑ k ∈ Finset.range (r + 1),
    Polynomial.C (((k.factorial : ℝ)⁻¹) * iteratedDerivWithin k u s x₀) *
      (Polynomial.X - Polynomial.C x₀) ^ k

private theorem taylorPolyWithin_mem_degreeLE (u : ℝ → ℝ) (r : ℕ) (s : Set ℝ) (x₀ : ℝ) :
    taylorPolyWithin u r s x₀ ∈ Polynomial.degreeLE ℝ r := by
  refine Submodule.sum_mem _ fun k hk ↦ Polynomial.mem_degreeLE.mpr ?_
  have hkr : k ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hpow : ((Polynomial.X - Polynomial.C x₀) ^ k).degree ≤ (k : WithBot ℕ) := by
    rw [Polynomial.degree_pow, Polynomial.degree_X_sub_C, nsmul_one]
  exact (Polynomial.degree_mul_le _ _).trans ((add_le_add Polynomial.degree_C_le hpow).trans
    (by rw [zero_add]; exact WithBot.coe_le_coe.mpr hkr))

private theorem eval_taylorPolyWithin (u : ℝ → ℝ) (r : ℕ) (s : Set ℝ) (x₀ x : ℝ) :
    (taylorPolyWithin u r s x₀).eval x = taylorWithinEval u r s x₀ x := by
  rw [taylorPolyWithin, Polynomial.eval_finsetSum, taylor_within_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_sub,
    Polynomial.eval_X, smul_eq_mul]; ring

private theorem abs_sub_eval_taylorPolyWithin_le {r : ℕ} {a b M : ℝ} {u : ℝ → ℝ}
    (hab : a < b) (hu : ContDiffOn ℝ (r + 1) u (Set.Icc a b))
    (hM : ∀ t ∈ Set.Icc a b, ‖iteratedDerivWithin (r + 1) u (Set.Icc a b) t‖ ≤ M)
    {x₀ x : ℝ} (hx₀ : x₀ ∈ Set.Icc a b) (hx : x ∈ Set.Icc a b) :
    |u x - (taylorPolyWithin u r (Set.Icc a b) x₀).eval x| ≤
      M * (b - a) ^ (r + 1) / ((r + 1).factorial : ℝ) := by
  -- Step 1: Differentiate `g y := taylorWithinEval u r [a, b] y x` wrt the center `y` on `(a, b)`.
  have hM_nn : 0 ≤ M := (norm_nonneg _).trans (hM a ⟨le_rfl, hab.le⟩)
  have hud : UniqueDiffOn ℝ (Set.Icc a b) := uniqueDiffOn_Icc hab
  have hu_r : ContDiffOn ℝ r u (Set.Icc a b) := hu.of_succ
  have hu_diff : DifferentiableOn ℝ (iteratedDerivWithin r u (Set.Icc a b)) (Set.Icc a b) :=
    hu.differentiableOn_iteratedDerivWithin (Nat.cast_lt.mpr (Nat.lt_succ_self r)) hud
  have hu_top_cont : ContinuousOn (iteratedDerivWithin (r + 1) u (Set.Icc a b)) (Set.Icc a b) :=
    hu.continuousOn_iteratedDerivWithin le_rfl hud
  let g : ℝ → ℝ := fun y ↦ taylorWithinEval u r (Set.Icc a b) y x
  let g' : ℝ → ℝ := fun y ↦
    ((r.factorial : ℝ)⁻¹ * (x - y) ^ r) * iteratedDerivWithin (r + 1) u (Set.Icc a b) y
  have hg_cont : ContinuousOn g (Set.Icc a b) := continuousOn_taylorWithinEval hud hu_r
  have hg'_cont : ContinuousOn g' (Set.Icc a b) :=
    (continuousOn_const.mul ((continuousOn_const.sub continuousOn_id).pow r)).mul hu_top_cont
  have hg_deriv : ∀ y ∈ Set.Ioo a b, HasDerivAt g (g' y) y := fun y hy ↦ by
    simpa [g, g', smul_eq_mul] using
      taylorWithinEval_hasDerivAt_Ioo x hy hu_r (hu_diff.mono Set.Ioo_subset_Icc_self)
  rw [eval_taylorPolyWithin, ← taylorWithinEval_self u r (Set.Icc a b) x]
  change |g x - g x₀| ≤ _
  -- Step 2: Apply FTC between ordered endpoints `u₁ ≤ u₂` in `[a, b]` and bound `|g' y|`.
  have hftc_bound : ∀ {u₁ u₂ : ℝ}, u₁ ∈ Set.Icc a b → u₂ ∈ Set.Icc a b → u₁ ≤ u₂ →
      ∀ f : ℝ → ℝ, Continuous f →
        (∀ y ∈ Set.Icc u₁ u₂, |x - y| = f y) →
        (∫ y in u₁..u₂, f y ^ r / (r.factorial : ℝ)) =
          (u₂ - u₁) ^ (r + 1) / ((r + 1).factorial : ℝ) →
      |g u₂ - g u₁| ≤ M * (b - a) ^ (r + 1) / ((r + 1).factorial : ℝ) := by
    intro u₁ u₂ hu₁ hu₂ hle f hf_cont hf_eq hf_int
    have hsub : Set.Icc u₁ u₂ ⊆ Set.Icc a b := Set.Icc_subset_Icc hu₁.1 hu₂.2
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hle (hg_cont.mono hsub)
      (fun y hy ↦ hg_deriv y ⟨hu₁.1.trans_lt hy.1, hy.2.trans_le hu₂.2⟩)
      ((hg'_cont.mono hsub).intervalIntegrable_of_Icc hle)
    rw [← hftc]
    refine (intervalIntegral.abs_integral_le_integral_abs hle).trans
      ((intervalIntegral.integral_mono_on (g := fun y : ℝ ↦ M * (f y ^ r / (r.factorial : ℝ)))
        hle ((hg'_cont.mono hsub).abs.intervalIntegrable_of_Icc hle)
        (Continuous.intervalIntegrable (by fun_prop) u₁ u₂) fun y hy ↦ ?_).trans ?_)
    · have hMy : |iteratedDerivWithin (r + 1) u (Set.Icc a b) y| ≤ M := by
        simpa [Real.norm_eq_abs] using hM y (hsub hy)
      have hterm_nn : 0 ≤ (r.factorial : ℝ)⁻¹ * f y ^ r :=
        mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
          (pow_nonneg (hf_eq y hy ▸ abs_nonneg _) _)
      simp only [g', abs_mul, abs_inv, Nat.abs_cast, abs_pow, hf_eq y hy]
      exact (mul_le_mul_of_nonneg_left hMy hterm_nn).trans_eq (by ring)
    · rw [intervalIntegral.integral_const_mul, hf_int, ← mul_div_assoc]
      have hba : u₂ - u₁ ≤ b - a := by linarith [hu₁.1, hu₂.2]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sub_nonneg.mpr hle) hba (r + 1)) hM_nn)
        (Nat.cast_nonneg _)
  rcases le_total x₀ x with hle | hle
  · refine hftc_bound hx₀ hx hle (fun y ↦ x - y) (continuous_const.sub continuous_id)
      (fun y hy ↦ abs_of_nonneg (sub_nonneg.mpr hy.2)) ?_
    have hcomp := intervalIntegral.integral_comp_sub_left
      (fun z : ℝ ↦ z ^ r / (r.factorial : ℝ)) x (a := x₀) (b := x)
    simp only [sub_self, intervalIntegral.integral_div, integral_pow,
      zero_pow (Nat.succ_ne_zero r), sub_zero] at hcomp
    rw [intervalIntegral.integral_div, hcomp, div_div, Nat.factorial_succ, Nat.cast_mul,
      Nat.cast_add, Nat.cast_one]
  · rw [abs_sub_comm]
    refine hftc_bound hx hx₀ hle (fun y ↦ y - x) (continuous_id.sub continuous_const)
      (fun y hy ↦ by rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hy.1)]) ?_
    have hcomp := intervalIntegral.integral_comp_sub_right
      (fun z : ℝ ↦ z ^ r / (r.factorial : ℝ)) x (a := x) (b := x₀)
    simp only [sub_self, intervalIntegral.integral_div, integral_pow,
      zero_pow (Nat.succ_ne_zero r), sub_zero] at hcomp
    rw [intervalIntegral.integral_div, hcomp, div_div, Nat.factorial_succ, Nat.cast_mul,
      Nat.cast_add, Nat.cast_one]

/-- Local $(r + 1)$-th order ETD-AM quadrature error bound on $[t_0, t_1] \subseteq [a, b]$:
for $a < b$, $t_0 \le t_1$ in $[a, b]$, pairwise distinct nodes $s_j \in [a, b]$, and
$u \in C^{r+1}([a, b])$ with $\|u^{(r+1)}(t)\| \le M$ on $[a, b]$,
$\left|\int_{t_0}^{t_1} e^{(t_1 - t) L} u(t)\,dt - \sum_{j=0}^r W_j u(s_j)\right|
\le e^{(t_1 - t_0) \max(L, 0)} (1 + \Lambda_r^{\mathrm{nod}}([a, b]; \mathbf{s})) \frac{M}{(r + 1)!}
(t_1 - t_0)(b - a)^{r+1}$. -/
theorem abs_integral_sub_sum_etdLagrangeWeight_le {r : ℕ} {a b t₀ t₁ L M : ℝ}
    {nodes : Fin (r + 1) → ℝ} {u : ℝ → ℝ} (hab : a < b)
    (ht₀ : t₀ ∈ Set.Icc a b) (ht₁ : t₁ ∈ Set.Icc a b) (ht₀₁ : t₀ ≤ t₁)
    (hnodes : Function.Injective nodes) (hnodes_mem : ∀ j, nodes j ∈ Set.Icc a b)
    (hu : ContDiffOn ℝ (r + 1) u (Set.Icc a b))
    (hM : ∀ t ∈ Set.Icc a b, ‖iteratedDerivWithin (r + 1) u (Set.Icc a b) t‖ ≤ M) :
    |(∫ t in t₀..t₁, Real.exp ((t₁ - t) * L) * u t) -
        ∑ j : Fin (r + 1), etdLagrangeWeight t₀ t₁ L nodes j * u (nodes j)| ≤
      Real.exp ((t₁ - t₀) * max L 0) * (1 + etdLagrangeLebesgueBound a b nodes) *
        (M / ((r + 1).factorial : ℝ)) * ((t₁ - t₀) * (b - a) ^ (r + 1)) := by
  -- Step 1: Subtract the degree-`≤ r` Taylor polynomial `p` centered at `t₀`, which is integrated
  -- exactly by the quadrature rule.
  let p : ℝ[X] := taylorPolyWithin u r (Set.Icc a b) t₀
  let E : ℝ := M * (b - a) ^ (r + 1) / ((r + 1).factorial : ℝ)
  have hM_nn : 0 ≤ M := (norm_nonneg _).trans (hM a ⟨le_rfl, hab.le⟩)
  have hE_nn : 0 ≤ E := div_nonneg
    (mul_nonneg hM_nn (pow_nonneg (sub_nonneg.mpr hab.le) _)) (Nat.cast_nonneg _)
  have hp_exact := sum_etdLagrangeWeight_mul_eval_eq_integral t₀ t₁ L hnodes
    (taylorPolyWithin_mem_degreeLE u r (Set.Icc a b) t₀)
  have hsub_Icc : Set.Icc t₀ t₁ ⊆ Set.Icc a b := Set.Icc_subset_Icc ht₀.1 ht₁.2
  have hu_cont : ContinuousOn u (Set.Icc t₀ t₁) := hu.continuousOn.mono hsub_Icc
  have hexp_cont : ContinuousOn (fun t : ℝ ↦ Real.exp ((t₁ - t) * L)) (Set.Icc t₀ t₁) :=
    (Real.continuous_exp.comp ((continuous_const.sub continuous_id).mul
      continuous_const)).continuousOn
  have hcp : Continuous fun t : ℝ ↦ p.eval t := p.continuous
  have hint_u : IntervalIntegrable (fun t : ℝ ↦ Real.exp ((t₁ - t) * L) * u t) volume t₀ t₁ :=
    (hexp_cont.mul hu_cont).intervalIntegrable_of_Icc ht₀₁
  have hint_p : IntervalIntegrable (fun t : ℝ ↦ Real.exp ((t₁ - t) * L) * p.eval t) volume t₀ t₁ :=
    (hexp_cont.mul hcp.continuousOn).intervalIntegrable_of_Icc ht₀₁
  have hint_rem : IntervalIntegrable
      (fun t : ℝ ↦ |Real.exp ((t₁ - t) * L) * (u t - p.eval t)|) volume t₀ t₁ :=
    (hexp_cont.mul (hu_cont.sub hcp.continuousOn)).abs.intervalIntegrable_of_Icc ht₀₁
  have hdiff : (∫ t in t₀..t₁, Real.exp ((t₁ - t) * L) * u t) -
        ∑ j : Fin (r + 1), etdLagrangeWeight t₀ t₁ L nodes j * u (nodes j) =
      (∫ t in t₀..t₁, Real.exp ((t₁ - t) * L) * (u t - p.eval t)) -
        ∑ j : Fin (r + 1),
          etdLagrangeWeight t₀ t₁ L nodes j * (u (nodes j) - p.eval (nodes j)) := by
    have h1 : ∫ t in t₀..t₁, Real.exp ((t₁ - t) * L) * (u t - p.eval t) =
        (∫ t in t₀..t₁, Real.exp ((t₁ - t) * L) * u t) -
          ∫ t in t₀..t₁, Real.exp ((t₁ - t) * L) * p.eval t :=
      (intervalIntegral.integral_congr fun t _ ↦ mul_sub _ _ _).trans
        (intervalIntegral.integral_sub hint_u hint_p)
    have h2 : (∑ j : Fin (r + 1),
          etdLagrangeWeight t₀ t₁ L nodes j * (u (nodes j) - p.eval (nodes j))) =
        (∑ j : Fin (r + 1), etdLagrangeWeight t₀ t₁ L nodes j * u (nodes j)) -
          ∑ j : Fin (r + 1), etdLagrangeWeight t₀ t₁ L nodes j * p.eval (nodes j) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib]
    rw [h1, h2, hp_exact]; ring
  -- Step 2: Bound the integral and quadrature-sum remainder terms using `etdMoment 0` and
  -- `etdLagrangeLebesgueBound`.
  have hrem : ∀ s ∈ Set.Icc a b, |u s - p.eval s| ≤ E := fun s hs ↦
    abs_sub_eval_taylorPolyWithin_le hab hu hM ht₀ hs
  have hint_bound : |∫ t in t₀..t₁, Real.exp ((t₁ - t) * L) * (u t - p.eval t)| ≤
      etdMoment 0 (t₁ - t₀) L * E := by
    refine (intervalIntegral.abs_integral_le_integral_abs ht₀₁).trans
      ((intervalIntegral.integral_mono_on (g := fun t : ℝ ↦ Real.exp ((t₁ - t) * L) * E) ht₀₁
        hint_rem (Continuous.intervalIntegrable (by fun_prop) t₀ t₁) fun t ht ↦ ?_).trans_eq ?_)
    · rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_left (hrem t (hsub_Icc ht)) (Real.exp_nonneg _)
    · rw [intervalIntegral.integral_mul_const,
        etdMoment_zero_eq_integral_shift t₀ (t₁ - t₀) L, add_sub_cancel]
  have hsum_bound : |∑ j : Fin (r + 1),
        etdLagrangeWeight t₀ t₁ L nodes j * (u (nodes j) - p.eval (nodes j))| ≤
      (etdLagrangeLebesgueBound a b nodes * etdMoment 0 (t₁ - t₀) L) * E := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum
      (g := fun j ↦ |etdLagrangeWeight t₀ t₁ L nodes j| * E) fun j _ ↦ ?_).trans ?_)
    · rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hrem (nodes j) (hnodes_mem j)) (abs_nonneg _)
    · rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right
        (sum_abs_etdLagrangeWeight_le ht₀ ht₁ ht₀₁ hnodes_mem L) hE_nn
  -- Step 3: Combine both bounds and apply `etdMoment_zero_le_mul_exp`.
  have hm0_le := etdMoment_zero_le_mul_exp (sub_nonneg.mpr ht₀₁) L
  have hΛ_nn := add_nonneg zero_le_one (etdLagrangeLebesgueBound_nonneg hab.le nodes)
  rw [hdiff]
  refine (abs_sub _ _).trans ((add_le_add hint_bound hsum_bound).trans ?_)
  calc etdMoment 0 (t₁ - t₀) L * E +
          (etdLagrangeLebesgueBound a b nodes * etdMoment 0 (t₁ - t₀) L) * E
      = etdMoment 0 (t₁ - t₀) L * ((1 + etdLagrangeLebesgueBound a b nodes) * E) := by ring
    _ ≤ (Real.exp ((t₁ - t₀) * max L 0) * (t₁ - t₀)) *
          ((1 + etdLagrangeLebesgueBound a b nodes) * E) :=
        mul_le_mul_of_nonneg_right hm0_le (mul_nonneg hΛ_nn hE_nn)
    _ = Real.exp ((t₁ - t₀) * max L 0) * (1 + etdLagrangeLebesgueBound a b nodes) *
          (M / ((r + 1).factorial : ℝ)) * ((t₁ - t₀) * (b - a) ^ (r + 1)) := by dsimp [E]; ring

/-- Local $(r + 1)$-th order unweighted Lagrange quadrature error bound on
$[t_0, t_1] \subseteq [a, b]$. -/
theorem abs_integral_sub_sum_lagrangeQuadWeight_le {r : ℕ} {a b t₀ t₁ M : ℝ}
    {nodes : Fin (r + 1) → ℝ} {u : ℝ → ℝ} (hab : a < b)
    (ht₀ : t₀ ∈ Set.Icc a b) (ht₁ : t₁ ∈ Set.Icc a b) (ht₀₁ : t₀ ≤ t₁)
    (hnodes : Function.Injective nodes) (hnodes_mem : ∀ j, nodes j ∈ Set.Icc a b)
    (hu : ContDiffOn ℝ (r + 1) u (Set.Icc a b))
    (hM : ∀ t ∈ Set.Icc a b, ‖iteratedDerivWithin (r + 1) u (Set.Icc a b) t‖ ≤ M) :
    |(∫ t in t₀..t₁, u t) - ∑ j : Fin (r + 1), lagrangeQuadWeight t₀ t₁ nodes j * u (nodes j)| ≤
      (1 + etdLagrangeLebesgueBound a b nodes) *
        (M / ((r + 1).factorial : ℝ)) * ((t₁ - t₀) * (b - a) ^ (r + 1)) := by
  simpa using abs_integral_sub_sum_etdLagrangeWeight_le (L := 0) hab ht₀ ht₁ ht₀₁ hnodes
    hnodes_mem hu hM

/-- Clamped ETD-AM $(r + 1)$-th order quadrature error bound on nonnegative integrands: if
$u(t) \ge 0$ on $[t_0, t_1]$, $\max(Q, 0)$ preserves the $(r + 1)$-th order error bound. -/
theorem abs_max_zero_sum_etdLagrangeWeight_sub_integral_le {r : ℕ} {a b t₀ t₁ L M : ℝ}
    {nodes : Fin (r + 1) → ℝ} {u : ℝ → ℝ} (hab : a < b)
    (ht₀ : t₀ ∈ Set.Icc a b) (ht₁ : t₁ ∈ Set.Icc a b) (ht₀₁ : t₀ ≤ t₁)
    (hnodes : Function.Injective nodes) (hnodes_mem : ∀ j, nodes j ∈ Set.Icc a b)
    (hu : ContDiffOn ℝ (r + 1) u (Set.Icc a b))
    (hM : ∀ t ∈ Set.Icc a b, ‖iteratedDerivWithin (r + 1) u (Set.Icc a b) t‖ ≤ M)
    (hu_nn : ∀ t ∈ Set.Icc t₀ t₁, 0 ≤ u t) :
    |max (∑ j : Fin (r + 1), etdLagrangeWeight t₀ t₁ L nodes j * u (nodes j)) 0 -
        ∫ t in t₀..t₁, Real.exp ((t₁ - t) * L) * u t| ≤
      Real.exp ((t₁ - t₀) * max L 0) * (1 + etdLagrangeLebesgueBound a b nodes) *
        (M / ((r + 1).factorial : ℝ)) * ((t₁ - t₀) * (b - a) ^ (r + 1)) := by
  have hI_nn : 0 ≤ ∫ t in t₀..t₁, Real.exp ((t₁ - t) * L) * u t :=
    intervalIntegral.integral_nonneg ht₀₁ fun t ht ↦ mul_nonneg (Real.exp_nonneg _) (hu_nn t ht)
  refine (abs_max_zero_sub_le_abs_sub hI_nn).trans ?_
  rw [abs_sub_comm]
  exact abs_integral_sub_sum_etdLagrangeWeight_le hab ht₀ ht₁ ht₀₁ hnodes hnodes_mem hu hM

/-! ### 5. Separation and Hypothesis-Sharpness Witnesses -/

/-- Separation witness demonstrating why unclamped 3-step ($r = 2$) ETD-AM fails to preserve
nonnegativity: on $u(t) = (t - 1)^2 (t - 2)^2 \ge 0$ with $t_n = 1, \tau_0 = 1, \tau_1 = 1$,
for every $L \in \mathbb{R}$ the exact Duhamel integral over $[1, 2]$ is strictly positive while
the unclamped ETD-AM3 quadrature sum is strictly negative, and $\max(\cdot, 0)$ clamping strictly
reduces the quadrature error. -/
theorem exists_etdAMNodes2_quadrature_neg_of_nonneg (L : ℝ) :
    ∃ u : ℝ → ℝ, (∀ t : ℝ, 0 ≤ u t) ∧ ContDiff ℝ ⊤ u ∧
      0 < (∫ t in (1 : ℝ)..2, Real.exp ((2 - t) * L) * u t) ∧
      (∑ j : Fin 3, etdLagrangeWeight 1 2 L (etdAMNodes2 1 1 1) j *
          u (etdAMNodes2 1 1 1 j)) < 0 ∧
      |max (∑ j : Fin 3, etdLagrangeWeight 1 2 L (etdAMNodes2 1 1 1) j *
            u (etdAMNodes2 1 1 1 j)) 0 -
          ∫ t in (1 : ℝ)..2, Real.exp ((2 - t) * L) * u t| <
        |(∑ j : Fin 3, etdLagrangeWeight 1 2 L (etdAMNodes2 1 1 1) j *
            u (etdAMNodes2 1 1 1 j)) -
          ∫ t in (1 : ℝ)..2, Real.exp ((2 - t) * L) * u t| := by
  let u : ℝ → ℝ := fun t ↦ (t - 1) ^ 2 * (t - 2) ^ 2
  have hu_nn : ∀ t : ℝ, 0 ≤ u t := fun t ↦ by dsimp [u]; positivity
  have hI_pos : 0 < ∫ t in (1 : ℝ)..2, Real.exp ((2 - t) * L) * u t := by
    refine intervalIntegral.integral_pos (by norm_num) (by dsimp [u]; fun_prop)
      (fun t _ ↦ mul_nonneg (Real.exp_nonneg _) (hu_nn t)) ⟨3 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
    refine mul_pos (Real.exp_pos _) (by dsimp [u]; norm_num)
  have hQ_neg : (∑ j : Fin 3, etdLagrangeWeight 1 2 L (etdAMNodes2 1 1 1) j *
      u (etdAMNodes2 1 1 1 j)) < 0 := by
    rw [Fin.sum_univ_three]
    have hu0 : u (etdAMNodes2 1 1 1 0) = 0 := by dsimp [u, etdAMNodes2]; norm_num
    have hu1 : u (etdAMNodes2 1 1 1 1) = 0 := by dsimp [u, etdAMNodes2]; norm_num
    have hu2 : u (etdAMNodes2 1 1 1 2) = 4 := by dsimp [u, etdAMNodes2]; norm_num
    rw [hu0, hu1, hu2, mul_zero, mul_zero, zero_add, zero_add]
    have hw2 := etdLagrangeWeight_etdAMNodes2_two_neg 1 zero_lt_one zero_lt_one L
    norm_num at hw2; linarith
  refine ⟨u, hu_nn, by dsimp [u]; fun_prop, hI_pos, hQ_neg, ?_⟩
  set Q := ∑ j : Fin 3, etdLagrangeWeight 1 2 L (etdAMNodes2 1 1 1) j * u (etdAMNodes2 1 1 1 j)
  set I := ∫ t in (1 : ℝ)..2, Real.exp ((2 - t) * L) * u t
  rw [max_eq_right hQ_neg.le, zero_sub, abs_neg, abs_of_pos hI_pos,
    abs_of_neg (by linarith [hQ_neg, hI_pos])]; linarith

/-- Sharpness of the nonnegativity hypothesis $0 \le I$ in `abs_max_zero_sub_le_abs_sub`: when
$I < 0$, clamping at $0$ can strictly increase the error. -/
theorem exists_abs_max_zero_sub_gt_abs_sub :
    ∃ q I : ℝ, I < 0 ∧ |q - I| < |max q 0 - I| :=
  ⟨-1, -1, by norm_num, by norm_num⟩

/-- Degree-sharpness witness for `sum_etdLagrangeWeight_mul_eval_eq_integral`: for $r = 1$ on
$[0, 1]$ with `etdAMNodes1 0 1`, the degree-$2$ polynomial $p(X) = X(X - 1)$ is not integrated
exactly for any $L \in \mathbb{R}$. -/
theorem exists_degree_two_etdAMNodes1_quadrature_ne_integral (L : ℝ) :
    ∃ p : ℝ[X], p.natDegree = 2 ∧
      (∑ j : Fin 2, etdLagrangeWeight 0 1 L (etdAMNodes1 0 1) j * p.eval (etdAMNodes1 0 1 j)) ≠
        ∫ t in (0 : ℝ)..1, Real.exp ((1 - t) * L) * p.eval t := by
  let p : ℝ[X] := Polynomial.X * (Polynomial.X - 1)
  have hp_deg : p.natDegree = 2 := by
    have h1 : (Polynomial.X - (1 : ℝ[X])) = Polynomial.X - Polynomial.C 1 := by simp
    rw [show p = Polynomial.X * (Polynomial.X - Polynomial.C 1) by simp [p, h1],
      Polynomial.natDegree_mul Polynomial.X_ne_zero (Polynomial.X_sub_C_ne_zero 1),
      Polynomial.natDegree_X, Polynomial.natDegree_X_sub_C]
  refine ⟨p, hp_deg, ?_⟩
  have hsum : (∑ j : Fin 2,
      etdLagrangeWeight 0 1 L (etdAMNodes1 0 1) j * p.eval (etdAMNodes1 0 1 j)) = 0 := by
    rw [Fin.sum_univ_two]; simp [p]
  have hint_neg : ∫ t in (0 : ℝ)..1, Real.exp ((1 - t) * L) * p.eval t < 0 := by
    have hneg : -(∫ t in (0 : ℝ)..1, Real.exp ((1 - t) * L) * p.eval t) > 0 := by
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_pos zero_lt_one
        ((Real.continuous_exp.comp (by fun_prop : Continuous fun t : ℝ ↦ (1 - t) * L)).mul
          p.continuous).neg.continuousOn
        (fun t ht ↦ ?_) ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
      · simp only [p, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
          Polynomial.eval_one]
        have hle : t * (t - 1) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht.1.le (sub_nonpos.mpr ht.2)
        nlinarith [Real.exp_pos ((1 - t) * L)]
      · simp only [p, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
          Polynomial.eval_one]
        linarith [Real.exp_pos ((1 - (1 / 2 : ℝ)) * L)]
    linarith
  linarith

/-- Non-vanishing vector-valued witness on any nontrivial real vector space $E$: for any
$r \in \mathbb{N}$, $t_0 \in \mathbb{R}$, $\tau > 0$, $L \in \mathbb{R}$, and pairwise distinct
nodes $\mathbf{s} \in \mathbb{R}^{r+1}$, there exists $v \in E$ such that
$\sum_{j=0}^r W_j(t_0, t_0 + \tau, L; \mathbf{s}) \cdot v \ne 0$. -/
theorem exists_etdLagrangeWeight_smul_ne_zero {E : Type*} [AddCommGroup E] [Module ℝ E]
    [Nontrivial E] (r : ℕ) (t₀ : ℝ) {τ : ℝ} (hτ : 0 < τ) (L : ℝ)
    {nodes : Fin (r + 1) → ℝ} (hnodes : Function.Injective nodes) :
    ∃ v : E, ∑ j : Fin (r + 1), etdLagrangeWeight t₀ (t₀ + τ) L nodes j • v ≠ 0 := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  refine ⟨v, ?_⟩
  rw [← Finset.sum_smul, sum_etdLagrangeWeight t₀ (t₀ + τ) L hnodes, add_sub_cancel_left]
  exact smul_ne_zero (etdMoment_pos 0 hτ L).ne' hv

end NumericalAnalysis
