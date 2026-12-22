module

public import PaperLib.Optimization.SumOfSquares.GramMatrix
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.MvPolynomial
import TauCeti.Algebra.MvPolynomial.PDeriv
import TauCeti.Analysis.MvPolynomial.Jacobian

/-!
# Polynomial Lie Derivatives, Trigonometric Autonomous Lifts, and SOS $\mathcal{S}$-Procedure
Bounds

This module develops sum-of-squares (SOS) auxiliary-function and $\mathcal{S}$-procedure machinery
for bounding finite-horizon and asymptotic time averages of polynomial observables along ordinary
differential equations:

1. **Formal polynomial Lie derivative and analytic chain rule**:
`PaperLib.Dynamics.AuxiliaryFunction.polyLieDeriv p V`
   computes `∑ i, p i * MvPolynomial.pderiv i V` without `[DecidableEq]` binders, satisfies
   derivation and degree bounds, and agrees with Fréchet differentiation and differentiation along
   ODE trajectories.
2. **Autonomous polynomial lifting of trigonometric and quasiperiodic ODEs**: invariant-circle
   conservation and exact trigonometric characterizations for both harmonic orientations,
   origin-exclusion necessity, multi-frequency quasiperiodic and single-frequency autonomous lifted
   vector fields on invariant tori, and recursive higher-harmonic polynomials.
3. **Sum-of-squares $\mathcal{S}$-procedure certificates, convexity, hierarchy monotonicity, and
   Putinar completeness**: bounded-degree semialgebraic certificates
   `PaperLib.Dynamics.AuxiliaryFunction.IsSOSSProcedureCert`
   and single-equality certificates `PaperLib.Dynamics.AuxiliaryFunction.IsEqualitySOSCert`,
   pointwise,
   finite-horizon, and
   guarded `Filter.limsup` time-average bounds, convexity, hierarchy antitonicity of
   `PaperLib.Dynamics.AuxiliaryFunction.optimalSOSBound`, and Putinar Archimedean `ε`-completeness
   on
   coordinate boxes.
4. **Concrete witnesses on $S^1 \subset \mathbb{R}^2$**: explicit degree-2 SOS certificates
   achieving `U = 1 / 2` for `Φ = X 0 ^ 2` under harmonic rotation, contrasted with the degree-0
   lower bound `1 ≤ U` certifying the strict `1 / 2 < 1` hierarchy gap.

## Main definitions

- `PaperLib.Dynamics.AuxiliaryFunction.polyLieDeriv`,
  `PaperLib.Dynamics.AuxiliaryFunction.quasiperiodicLiftField`,
  `PaperLib.Dynamics.AuxiliaryFunction.trigLiftField`,
  `PaperLib.Dynamics.AuxiliaryFunction.cosHarmonicPoly`,
  `PaperLib.Dynamics.AuxiliaryFunction.sinHarmonicPoly`,
  `PaperLib.Dynamics.AuxiliaryFunction.semialgebraicSet`,
  `PaperLib.Dynamics.AuxiliaryFunction.IsEqualitySOSCert`,
  `PaperLib.Dynamics.AuxiliaryFunction.IsSOSSProcedureCert`,
  `PaperLib.Dynamics.AuxiliaryFunction.sosFeasibleBounds`,
  `PaperLib.Dynamics.AuxiliaryFunction.optimalSOSBound`.

## Main results

- `PaperLib.Dynamics.AuxiliaryFunction.totalDegree_polyLieDeriv_le`,
  `PaperLib.Dynamics.AuxiliaryFunction.hasFDerivAt_mvPolynomial_eval`,
  `PaperLib.Dynamics.AuxiliaryFunction.eval_polyLieDeriv_eq_fderiv`,
  `PaperLib.Dynamics.AuxiliaryFunction.hasDerivAt_mvPolynomial_eval_comp`.
- `PaperLib.Dynamics.AuxiliaryFunction.harmonic_add_sq_eq_initial`,
  `PaperLib.Dynamics.AuxiliaryFunction.harmonic_unit_circle_iff_initial`,
  `PaperLib.Dynamics.AuxiliaryFunction.harmonic_cos_sin_iff`,
  `PaperLib.Dynamics.AuxiliaryFunction.harmonic_sin_cos_iff`,
  `PaperLib.Dynamics.AuxiliaryFunction.harmonic_zero_solution_not_unit_circle`,
  `PaperLib.Dynamics.AuxiliaryFunction.quasiperiodicLift_torus_iff`,
  `PaperLib.Dynamics.AuxiliaryFunction.hasDerivAt_trigLift_zero_phase_iff`,
  `PaperLib.Dynamics.AuxiliaryFunction.trigLift_unit_circle_iff`.
- `PaperLib.Dynamics.AuxiliaryFunction.IsSOSSProcedureCert.eval_add_polyLieDeriv_le`,
  `PaperLib.Dynamics.AuxiliaryFunction.IsSOSSProcedureCert.timeAvg_le_of_hasDerivAt`,
  `PaperLib.Dynamics.AuxiliaryFunction.IsSOSSProcedureCert.limsup_timeAvg_le`,
  `PaperLib.Dynamics.AuxiliaryFunction.convex_setOf_isSOSSProcedureCert`,
  `PaperLib.Dynamics.AuxiliaryFunction.optimalSOSBound_anti`,
  `PaperLib.Dynamics.AuxiliaryFunction.mem_quadraticModuleClosure_polyLieDeriv_of_box`,
  `PaperLib.Dynamics.AuxiliaryFunction.exists_isSOSSProcedureCert_of_semialgebraic_box_bound`.
- `PaperLib.Dynamics.AuxiliaryFunction.isEqualitySOSCert_harmonic_cos_sin`,
  `PaperLib.Dynamics.AuxiliaryFunction.isEqualitySOSCert_harmonic_sin_cos`,
  `PaperLib.Dynamics.AuxiliaryFunction.one_le_of_totalDegree_eq_zero_on_unitCircle`,
  `PaperLib.Dynamics.AuxiliaryFunction.strict_degree_gap_unitCircle_X_zero_sq`.

## References

- S. I. Chernyshenko, P. Goulart, D. Huang, and A. Papachristodoulou, "Polynomial sum of squares
  in fluid dynamics: a review with a look ahead", *Phil. Trans. R. Soc. A* (2014),
  DOI `10.1098/rsta.2013.0350`.
- P. A. Parrilo, "Semidefinite programming relaxations for semialgebraic problems",
  *Math. Program.* (2003), DOI `10.1007/s10107-003-0387-5`.
- I. Tobasco, D. Goluskin, and C. R. Doering, "Optimal bounds and extremal trajectories for time
  averages in nonlinear dynamical systems", *Phys. Lett. A* (2018),
  DOI `10.1016/j.physleta.2017.12.023`.
* Andrew McMillan, Yin Lu Young, Mary Robinson, *Stability of a Parametrically Driven, Coupled
  Oscillator System: An Auxillary Function Method Approach*, arXiv:2110.12021 (2021) (source
  licensed under CC BY 4.0).
-/

public section

open MvPolynomial
open scoped Matrix

namespace PaperLib.Dynamics.AuxiliaryFunction

/-! ### 1. Formal polynomial Lie derivative and analytic chain rule -/

private lemma totalDegree_finset_sum_le {σ ι : Type*} (s : Finset ι)
    (f : ι → MvPolynomial σ ℝ) {n : ℕ} (hf : ∀ i ∈ s, (f i).totalDegree ≤ n) :
    (∑ i ∈ s, f i).totalDegree ≤ n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (MvPolynomial.totalDegree_add _ _).trans <|
      max_le (hf a (Finset.mem_insert_self a s))
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

section PolyLieDeriv

variable {σ : Type*} [Fintype σ]

/-- Formal polynomial Lie derivative `∑ i, p i * pderiv i V` of `V : MvPolynomial σ ℝ` along a
polynomial vector field `p : σ → MvPolynomial σ ℝ`. -/
@[expose] noncomputable def polyLieDeriv (p : σ → MvPolynomial σ ℝ) (V : MvPolynomial σ ℝ) :
    MvPolynomial σ ℝ :=
  ∑ i : σ, p i * pderiv i V

/-- Definitional formula for `PaperLib.Dynamics.AuxiliaryFunction.polyLieDeriv`. -/
theorem polyLieDeriv_def (p : σ → MvPolynomial σ ℝ) (V : MvPolynomial σ ℝ) :
    polyLieDeriv p V = ∑ i : σ, p i * pderiv i V := rfl

@[simp] theorem polyLieDeriv_zero (p : σ → MvPolynomial σ ℝ) : polyLieDeriv p 0 = 0 := by
  simp [polyLieDeriv_def]

@[simp] theorem polyLieDeriv_one (p : σ → MvPolynomial σ ℝ) : polyLieDeriv p 1 = 0 := by
  simp [polyLieDeriv_def]

@[simp] theorem polyLieDeriv_C (p : σ → MvPolynomial σ ℝ) (c : ℝ) : polyLieDeriv p (C c) = 0 := by
  simp [polyLieDeriv_def]

@[simp] theorem polyLieDeriv_X (p : σ → MvPolynomial σ ℝ) (j : σ) : polyLieDeriv p (X j) = p j := by
  classical
  rw [polyLieDeriv_def]
  have hterm : ∀ i : σ, p i * pderiv i (X j : MvPolynomial σ ℝ) =
      if j = i then p i else 0 := fun i ↦ by
    by_cases hji : j = i
    · subst hji; simp
    · simp [pderiv_X_of_ne hji, hji]
  simp_rw [hterm]
  simp

@[simp] theorem polyLieDeriv_add (p : σ → MvPolynomial σ ℝ) (V W : MvPolynomial σ ℝ) :
    polyLieDeriv p (V + W) = polyLieDeriv p V + polyLieDeriv p W := by
  simp only [polyLieDeriv_def, map_add, mul_add, Finset.sum_add_distrib]

@[simp] theorem polyLieDeriv_sub (p : σ → MvPolynomial σ ℝ) (V W : MvPolynomial σ ℝ) :
    polyLieDeriv p (V - W) = polyLieDeriv p V - polyLieDeriv p W := by
  simp only [polyLieDeriv_def, map_sub, mul_sub, Finset.sum_sub_distrib]

@[simp] theorem polyLieDeriv_neg (p : σ → MvPolynomial σ ℝ) (V : MvPolynomial σ ℝ) :
    polyLieDeriv p (-V) = -polyLieDeriv p V := by
  simp only [polyLieDeriv_def, map_neg, mul_neg, Finset.sum_neg_distrib]

@[simp] theorem polyLieDeriv_smul (p : σ → MvPolynomial σ ℝ) (c : ℝ) (V : MvPolynomial σ ℝ) :
    polyLieDeriv p (c • V) = c • polyLieDeriv p V := by
  simp only [polyLieDeriv_def, Derivation.map_smul, mul_smul_comm, Finset.smul_sum]

@[simp] theorem polyLieDeriv_mul (p : σ → MvPolynomial σ ℝ) (V W : MvPolynomial σ ℝ) :
    polyLieDeriv p (V * W) = polyLieDeriv p V * W + V * polyLieDeriv p W := by
  simp only [polyLieDeriv_def, pderiv_mul, Finset.sum_mul, Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Pointwise evaluation formula for `PaperLib.Dynamics.AuxiliaryFunction.polyLieDeriv`. -/
@[simp, grind =] theorem eval_polyLieDeriv (p : σ → MvPolynomial σ ℝ) (V : MvPolynomial σ ℝ)
    (x : σ → ℝ) :
    eval x (polyLieDeriv p V) = ∑ i : σ, eval x (p i) * eval x (pderiv i V) := by
  simp [polyLieDeriv_def]

/-- Any polynomial of total degree zero has vanishing formal Lie derivative. -/
theorem polyLieDeriv_eq_zero_of_totalDegree_eq_zero (p : σ → MvPolynomial σ ℝ)
    {V : MvPolynomial σ ℝ} (hV : V.totalDegree = 0) :
    polyLieDeriv p V = 0 := by
  rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hV, polyLieDeriv_C]

/-- Total-degree bound for `PaperLib.Dynamics.AuxiliaryFunction.polyLieDeriv`: if `∀ i, (p
i).totalDegree ≤
dP` and
`V.totalDegree ≤ dV`, then `(polyLieDeriv p V).totalDegree ≤ dP + (dV - 1)`. -/
theorem totalDegree_polyLieDeriv_le {dP dV : ℕ} {p : σ → MvPolynomial σ ℝ}
    {V : MvPolynomial σ ℝ} (hp : ∀ i, (p i).totalDegree ≤ dP) (hV : V.totalDegree ≤ dV) :
    (polyLieDeriv p V).totalDegree ≤ dP + (dV - 1) := by
  by_cases hV0 : V.totalDegree = 0
  · rw [polyLieDeriv_eq_zero_of_totalDegree_eq_zero p hV0, totalDegree_zero]
    exact Nat.zero_le _
  · rw [polyLieDeriv_def]
    refine totalDegree_finset_sum_le Finset.univ _ fun i _ ↦ ?_
    calc (p i * pderiv i V).totalDegree
        ≤ (p i).totalDegree + (pderiv i V).totalDegree := totalDegree_mul _ _
      _ ≤ dP + (V.totalDegree - 1) :=
          Nat.add_le_add (hp i) (MvPolynomial.totalDegree_pderiv_le i V)
      _ ≤ dP + (dV - 1) := Nat.add_le_add_left (Nat.sub_le_sub_right hV 1) dP

/-- The evaluation map `y ↦ MvPolynomial.eval y V` on `σ → ℝ` has Fréchet derivative at `x`
sending `v : σ → ℝ` to `∑ i, v i * MvPolynomial.eval x (MvPolynomial.pderiv i V)`. -/
theorem hasFDerivAt_mvPolynomial_eval (V : MvPolynomial σ ℝ) (x : σ → ℝ) :
    HasFDerivAt (fun y : σ → ℝ ↦ eval y V)
      (∑ i : σ, (ContinuousLinearMap.proj i : (σ → ℝ) →L[ℝ] ℝ).smulRight
        (eval x (pderiv i V))) x := by
  convert V.hasFDerivAt_eval x using 1
  ext v
  simp [mul_comm]

/-- Evaluating `fderiv ℝ (fun y ↦ MvPolynomial.eval y V) x` on `v : σ → ℝ` gives
`∑ i, v i * MvPolynomial.eval x (MvPolynomial.pderiv i V)`. -/
@[simp] theorem fderiv_mvPolynomial_eval_apply (V : MvPolynomial σ ℝ) (x v : σ → ℝ) :
    fderiv ℝ (fun y : σ → ℝ ↦ eval y V) x v = ∑ i : σ, v i * eval x (pderiv i V) := by
  rw [(hasFDerivAt_mvPolynomial_eval V x).fderiv]
  simp

/-- Pointwise evaluation of `PaperLib.Dynamics.AuxiliaryFunction.polyLieDeriv p V` agrees with
`fderiv` of
evaluation along
`fun i ↦ MvPolynomial.eval x (p i)`. -/
theorem eval_polyLieDeriv_eq_fderiv (p : σ → MvPolynomial σ ℝ) (V : MvPolynomial σ ℝ)
    (x : σ → ℝ) :
    eval x (polyLieDeriv p V) =
      fderiv ℝ (fun y : σ → ℝ ↦ eval y V) x (fun i ↦ eval x (p i)) := by
  rw [fderiv_mvPolynomial_eval_apply, eval_polyLieDeriv]

/-- Chain rule along a trajectory `z : ℝ → (σ → ℝ)` solving
`HasDerivAt z (fun i ↦ MvPolynomial.eval (z t) (p i)) t`. -/
theorem hasDerivAt_mvPolynomial_eval_comp {p : σ → MvPolynomial σ ℝ} (V : MvPolynomial σ ℝ)
    {z : ℝ → σ → ℝ} {t : ℝ} (hz : HasDerivAt z (fun i ↦ eval (z t) (p i)) t) :
    HasDerivAt (fun s ↦ eval (z s) V) (eval (z t) (polyLieDeriv p V)) t := by
  refine (HasFDerivAt.comp_hasDerivAt t (hasFDerivAt_mvPolynomial_eval V (z t)) hz).congr_deriv ?_
  simp [eval_polyLieDeriv]

/-- Within-set chain rule along a trajectory `z : ℝ → (σ → ℝ)` solving
`HasDerivWithinAt z (fun i ↦ MvPolynomial.eval (z t) (p i)) S t`. -/
theorem hasDerivWithinAt_mvPolynomial_eval_comp {p : σ → MvPolynomial σ ℝ} (V : MvPolynomial σ ℝ)
    {z : ℝ → σ → ℝ} {S : Set ℝ} {t : ℝ}
    (hz : HasDerivWithinAt z (fun i ↦ eval (z t) (p i)) S t) :
    HasDerivWithinAt (fun s ↦ eval (z s) V) (eval (z t) (polyLieDeriv p V)) S t := by
  refine (HasFDerivAt.comp_hasDerivWithinAt t
    (hasFDerivAt_mvPolynomial_eval V (z t)) hz).congr_deriv ?_
  simp [eval_polyLieDeriv]

end PolyLieDeriv

/-! ### 2. Autonomous polynomial lifting of trigonometric and quasiperiodic ODEs -/

section TrigPolynomialLift

private lemma eq_initial_of_hasDerivAt_zero {f : ℝ → ℝ}
    (hf : ∀ t : ℝ, HasDerivAt f 0 t) (t : ℝ) : f t = f 0 := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := t)
    (fun s _ ↦ hf s) intervalIntegrable_const
  rw [intervalIntegral.integral_zero] at h
  linarith

private lemma exists_angle_of_sq_add_sq_eq_one {a b : ℝ} (hab : a ^ 2 + b ^ 2 = 1) :
    ∃ θ : ℝ, Real.cos θ = a ∧ Real.sin θ = b := by
  have hb1 : -1 ≤ b := by nlinarith [sq_nonneg a]
  have hb2 : b ≤ 1 := by nlinarith [sq_nonneg a]
  have ha_sq : 1 - b ^ 2 = a ^ 2 := by linarith
  by_cases ha : 0 ≤ a
  · refine ⟨Real.arcsin b, ?_, Real.sin_arcsin hb1 hb2⟩
    rw [Real.cos_arcsin, ha_sq, Real.sqrt_sq ha]
  · push Not at ha
    refine ⟨Real.pi - Real.arcsin b, ?_, ?_⟩
    · rw [Real.cos_pi_sub, Real.cos_arcsin, ha_sq, Real.sqrt_sq_eq_abs, abs_of_neg ha, neg_neg]
    · rw [Real.sin_pi_sub, Real.sin_arcsin hb1 hb2]

private lemma hasDerivAt_cos_linear (ω θ t : ℝ) :
    HasDerivAt (fun s ↦ Real.cos (ω * s + θ)) (-ω * Real.sin (ω * t + θ)) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ ω * s + θ) ω t := by
    simpa only [id_eq, mul_one, add_zero] using ((hasDerivAt_id t).const_mul ω).add_const θ
  refine ((Real.hasDerivAt_cos (ω * t + θ)).comp t hlin).congr_deriv ?_
  ring

private lemma hasDerivAt_sin_linear (ω θ t : ℝ) :
    HasDerivAt (fun s ↦ Real.sin (ω * s + θ)) (ω * Real.cos (ω * t + θ)) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ ω * s + θ) ω t := by
    simpa only [id_eq, mul_one, add_zero] using ((hasDerivAt_id t).const_mul ω).add_const θ
  refine ((Real.hasDerivAt_sin (ω * t + θ)).comp t hlin).congr_deriv ?_
  ring

private lemma harmonic_cos_sin_eq_of_initial {u v : ℝ → ℝ} {ω θ : ℝ}
    (hu : ∀ t, HasDerivAt u (-ω * v t) t) (hv : ∀ t, HasDerivAt v (ω * u t) t)
    (hu0 : u 0 = Real.cos θ) (hv0 : v 0 = Real.sin θ) (t : ℝ) :
    u t = Real.cos (ω * t + θ) ∧ v t = Real.sin (ω * t + θ) := by
  have ha : u t * Real.cos (ω * t) + v t * Real.sin (ω * t) = Real.cos θ := by
    have h := eq_initial_of_hasDerivAt_zero
      (f := fun s ↦ u s * Real.cos (ω * s) + v s * Real.sin (ω * s)) (fun s ↦ ?_) t
    · simpa only [mul_zero, Real.cos_zero, Real.sin_zero, mul_one, add_zero, hu0] using h
    · have hc : HasDerivAt (fun r ↦ Real.cos (ω * r)) (-ω * Real.sin (ω * s)) s := by
        simpa only [add_zero] using hasDerivAt_cos_linear ω 0 s
      have hs : HasDerivAt (fun r ↦ Real.sin (ω * r)) (ω * Real.cos (ω * s)) s := by
        simpa only [add_zero] using hasDerivAt_sin_linear ω 0 s
      exact (((hu s).mul hc).add ((hv s).mul hs)).congr_deriv (by ring)
  have hb : v t * Real.cos (ω * t) - u t * Real.sin (ω * t) = Real.sin θ := by
    have h := eq_initial_of_hasDerivAt_zero
      (f := fun s ↦ v s * Real.cos (ω * s) - u s * Real.sin (ω * s)) (fun s ↦ ?_) t
    · simpa only [mul_zero, Real.cos_zero, Real.sin_zero, mul_one, sub_zero, hv0] using h
    · have hc : HasDerivAt (fun r ↦ Real.cos (ω * r)) (-ω * Real.sin (ω * s)) s := by
        simpa only [add_zero] using hasDerivAt_cos_linear ω 0 s
      have hs : HasDerivAt (fun r ↦ Real.sin (ω * r)) (ω * Real.cos (ω * s)) s := by
        simpa only [add_zero] using hasDerivAt_sin_linear ω 0 s
      exact (((hv s).mul hc).sub ((hu s).mul hs)).congr_deriv (by ring)
  have hcs : Real.cos (ω * t) ^ 2 + Real.sin (ω * t) ^ 2 = 1 := Real.cos_sq_add_sin_sq (ω * t)
  refine ⟨?_, ?_⟩
  · rw [add_comm (ω * t) θ, Real.cos_add]
    calc u t = u t * (Real.cos (ω * t) ^ 2 + Real.sin (ω * t) ^ 2) := by rw [hcs, mul_one]
      _ = (u t * Real.cos (ω * t) + v t * Real.sin (ω * t)) * Real.cos (ω * t) -
            (v t * Real.cos (ω * t) - u t * Real.sin (ω * t)) * Real.sin (ω * t) := by ring
      _ = Real.cos θ * Real.cos (ω * t) - Real.sin θ * Real.sin (ω * t) := by rw [ha, hb]
  · rw [add_comm (ω * t) θ, Real.sin_add]
    calc v t = v t * (Real.cos (ω * t) ^ 2 + Real.sin (ω * t) ^ 2) := by rw [hcs, mul_one]
      _ = (u t * Real.cos (ω * t) + v t * Real.sin (ω * t)) * Real.sin (ω * t) +
            (v t * Real.cos (ω * t) - u t * Real.sin (ω * t)) * Real.cos (ω * t) := by ring
      _ = Real.sin θ * Real.cos (ω * t) + Real.cos θ * Real.sin (ω * t) := by rw [ha, hb]; ring

/-- **Invariant-circle conservation (cosine–sine orientation)**: for any solution `(u, v)` of
`u'(t) = -ω v(t), v'(t) = ω u(t)` on `ℝ`, `u(t)^2 + v(t)^2 = u(0)^2 + v(0)^2` for all `t : ℝ`. -/
theorem harmonic_add_sq_eq_initial {u v : ℝ → ℝ} {ω : ℝ}
    (hu : ∀ t, HasDerivAt u (-ω * v t) t) (hv : ∀ t, HasDerivAt v (ω * u t) t) (t : ℝ) :
    u t ^ 2 + v t ^ 2 = u 0 ^ 2 + v 0 ^ 2 :=
  eq_initial_of_hasDerivAt_zero (f := fun s ↦ u s ^ 2 + v s ^ 2)
    (fun s ↦ (((hu s).pow 2).add ((hv s).pow 2)).congr_deriv (by ring)) t

/-- **Unit-circle invariance (cosine–sine orientation)**: along any solution of
`u'(t) = -ω v(t), v'(t) = ω u(t)`, `∀ t, u t ^ 2 + v t ^ 2 = 1` holds iff `u 0 ^ 2 + v 0 ^ 2 = 1`.
-/
theorem harmonic_unit_circle_iff_initial {u v : ℝ → ℝ} {ω : ℝ}
    (hu : ∀ t, HasDerivAt u (-ω * v t) t) (hv : ∀ t, HasDerivAt v (ω * u t) t) :
    (∀ t, u t ^ 2 + v t ^ 2 = 1) ↔ u 0 ^ 2 + v 0 ^ 2 = 1 :=
  ⟨fun h ↦ h 0, fun h0 t ↦ (harmonic_add_sq_eq_initial hu hv t).trans h0⟩

/-- **Exact trigonometric characterization (cosine–sine orientation)**: `(u, v)` solves
`u'(t) = -ω v(t), v'(t) = ω u(t)` with `u(0)^2 + v(0)^2 = 1` iff
`(u(t), v(t)) = (cos(ω t + θ), sin(ω t + θ))` for some phase `θ : ℝ`. -/
theorem harmonic_cos_sin_iff {u v : ℝ → ℝ} {ω : ℝ} :
    ((∀ t, HasDerivAt u (-ω * v t) t ∧ HasDerivAt v (ω * u t) t) ∧ u 0 ^ 2 + v 0 ^ 2 = 1) ↔
      ∃ θ : ℝ, ∀ t : ℝ, u t = Real.cos (ω * t + θ) ∧ v t = Real.sin (ω * t + θ) := by
  refine ⟨fun ⟨huv, h0⟩ ↦ ?_, fun ⟨θ, hθ⟩ ↦ ?_⟩
  · obtain ⟨θ, hcos, hsin⟩ := exists_angle_of_sq_add_sq_eq_one h0
    exact ⟨θ, harmonic_cos_sin_eq_of_initial (fun t ↦ (huv t).1) (fun t ↦ (huv t).2)
      hcos.symm hsin.symm⟩
  · have hu_eq : u = fun s ↦ Real.cos (ω * s + θ) := funext fun s ↦ (hθ s).1
    have hv_eq : v = fun s ↦ Real.sin (ω * s + θ) := funext fun s ↦ (hθ s).2
    refine ⟨fun t ↦ ?_, ?_⟩
    · rw [hu_eq, hv_eq]
      exact ⟨hasDerivAt_cos_linear ω θ t, hasDerivAt_sin_linear ω θ t⟩
    · rw [(hθ 0).1, (hθ 0).2, mul_zero, zero_add]
      exact Real.cos_sq_add_sin_sq θ

/-- **Invariant-circle conservation (sine–cosine orientation)**: for any solution `(u, v)` of
`u'(t) = γ v(t), v'(t) = -γ u(t)` on `ℝ`, `u(t)^2 + v(t)^2 = u(0)^2 + v(0)^2` for all `t : ℝ`. -/
theorem harmonic_sin_cos_add_sq_eq_initial {u v : ℝ → ℝ} {γ : ℝ}
    (hu : ∀ t, HasDerivAt u (γ * v t) t) (hv : ∀ t, HasDerivAt v (-γ * u t) t) (t : ℝ) :
    u t ^ 2 + v t ^ 2 = u 0 ^ 2 + v 0 ^ 2 := by
  rw [add_comm (u t ^ 2), add_comm (u 0 ^ 2)]
  exact harmonic_add_sq_eq_initial hv hu t

/-- **Exact trigonometric characterization (sine–cosine orientation)**: `(u, v)` solves
`u'(t) = γ v(t), v'(t) = -γ u(t)` with `u(0)^2 + v(0)^2 = 1` iff
`(u(t), v(t)) = (sin(γ t + θ), cos(γ t + θ))` for some phase `θ : ℝ`. -/
theorem harmonic_sin_cos_iff {u v : ℝ → ℝ} {γ : ℝ} :
    ((∀ t, HasDerivAt u (γ * v t) t ∧ HasDerivAt v (-γ * u t) t) ∧ u 0 ^ 2 + v 0 ^ 2 = 1) ↔
      ∃ θ : ℝ, ∀ t : ℝ, u t = Real.sin (γ * t + θ) ∧ v t = Real.cos (γ * t + θ) := by
  have hswap :
      ((∀ t, HasDerivAt u (γ * v t) t ∧ HasDerivAt v (-γ * u t) t) ∧ u 0 ^ 2 + v 0 ^ 2 = 1) ↔
        ((∀ t, HasDerivAt v (-γ * u t) t ∧ HasDerivAt u (γ * v t) t) ∧
          v 0 ^ 2 + u 0 ^ 2 = 1) :=
    and_congr (forall_congr' fun _ ↦ and_comm) (by rw [add_comm])
  rw [hswap, harmonic_cos_sin_iff]
  exact exists_congr fun _ ↦ forall_congr' fun _ ↦ and_comm

/-- **Origin-exclusion necessity**: `(u, v) = (0, 0)` solves `u' = -ω v, v' = ω u` with
`u(t)^2 + v(t)^2 = 0 ≠ 1` and admits no unit-circle trigonometric representation. -/
theorem harmonic_zero_solution_not_unit_circle (ω : ℝ) :
    (∀ t : ℝ, HasDerivAt (0 : ℝ → ℝ) (-ω * (0 : ℝ → ℝ) t) t ∧
        HasDerivAt (0 : ℝ → ℝ) (ω * (0 : ℝ → ℝ) t) t) ∧
      (∀ t : ℝ, (0 : ℝ → ℝ) t ^ 2 + (0 : ℝ → ℝ) t ^ 2 = 0) ∧
      ¬ ∃ θ : ℝ, ∀ t : ℝ, (0 : ℝ → ℝ) t = Real.cos (ω * t + θ) ∧
          (0 : ℝ → ℝ) t = Real.sin (ω * t + θ) := by
  refine ⟨fun t ↦ ?_, fun _ ↦ by simp, fun ⟨θ, hθ⟩ ↦ ?_⟩
  · simp only [Pi.zero_apply, mul_zero]
    exact ⟨hasDerivAt_const t 0, hasDerivAt_const t 0⟩
  · have h0 := hθ 0
    simp only [Pi.zero_apply, mul_zero, zero_add] at h0
    have h1 := Real.cos_sq_add_sin_sq θ
    rw [← h0.1, ← h0.2] at h1
    norm_num at h1

/-- Autonomous lifted vector field on `E × (ι → ℝ × ℝ)` associated to a multi-frequency
quasiperiodic vector field `F : E → (ι → ℝ × ℝ) → E` with frequencies `ω : ι → ℝ`. -/
@[expose] def quasiperiodicLiftField {E ι : Type*} (F : E → (ι → ℝ × ℝ) → E) (ω : ι → ℝ)
    (z : E × (ι → ℝ × ℝ)) : E × (ι → ℝ × ℝ) :=
  (F z.1 z.2, fun j ↦ (-ω j * (z.2 j).2, ω j * (z.2 j).1))

/-- Definitional formula for `PaperLib.Dynamics.AuxiliaryFunction.quasiperiodicLiftField`. -/
theorem quasiperiodicLiftField_def {E ι : Type*} (F : E → (ι → ℝ × ℝ) → E) (ω : ι → ℝ)
    (z : E × (ι → ℝ × ℝ)) :
    quasiperiodicLiftField F ω z =
      (F z.1 z.2, fun j ↦ (-ω j * (z.2 j).2, ω j * (z.2 j).1)) := rfl

@[simp, grind =] theorem quasiperiodicLiftField_fst {E ι : Type*} (F : E → (ι → ℝ × ℝ) → E)
    (ω : ι → ℝ) (z : E × (ι → ℝ × ℝ)) :
    (quasiperiodicLiftField F ω z).1 = F z.1 z.2 := rfl

@[simp, grind =] theorem quasiperiodicLiftField_snd {E ι : Type*} (F : E → (ι → ℝ × ℝ) → E)
    (ω : ι → ℝ) (z : E × (ι → ℝ × ℝ)) (j : ι) :
    (quasiperiodicLiftField F ω z).2 j = (-ω j * (z.2 j).2, ω j * (z.2 j).1) := rfl

/-- **Pinned-phase multi-frequency quasiperiodic autonomous lift equivalence**: trajectories
`(x, w)` of `PaperLib.Dynamics.AuxiliaryFunction.quasiperiodicLiftField F ω` with `w 0 j = (cos (θ
j), sin
(θ j))` correspond
exactly to trajectories `x` of `x'(t) = F(x(t), j ↦ (cos(ω_j t + θ_j), sin(ω_j t + θ_j)))`. -/
theorem hasDerivAt_quasiperiodicLift_iff_of_initial
    {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Finite ι]
    (F : E → (ι → ℝ × ℝ) → E) (ω θ : ι → ℝ) {x : ℝ → E} {w : ℝ → ι → ℝ × ℝ} :
    ((∀ t, HasDerivAt (fun s ↦ (x s, w s)) (quasiperiodicLiftField F ω (x t, w t)) t) ∧
        w 0 = fun j ↦ (Real.cos (θ j), Real.sin (θ j))) ↔
      (∀ t, HasDerivAt x (F (x t) (fun j ↦ (Real.cos (ω j * t + θ j),
          Real.sin (ω j * t + θ j)))) t) ∧
        ∀ t, w t = fun j ↦ (Real.cos (ω j * t + θ j), Real.sin (ω j * t + θ j)) := by
  cases nonempty_fintype ι
  refine ⟨fun ⟨hderiv, hw0⟩ ↦ ?_, fun ⟨hx, hw⟩ ↦ ?_⟩
  · have hw_eq : ∀ t, w t = fun j ↦ (Real.cos (ω j * t + θ j), Real.sin (ω j * t + θ j)) := by
      intro t
      ext j : 1
      have hwj : ∀ s, HasDerivAt (fun r ↦ w r j) (-ω j * (w s j).2, ω j * (w s j).1) s :=
        fun s ↦ hasDerivAt_pi.mp (hderiv s).snd j
      have h0j : w 0 j = (Real.cos (θ j), Real.sin (θ j)) := congrFun hw0 j
      have hcs := harmonic_cos_sin_eq_of_initial (fun s ↦ (hwj s).fst) (fun s ↦ (hwj s).snd)
        (congrArg Prod.fst h0j) (congrArg Prod.snd h0j) t
      exact Prod.ext hcs.1 hcs.2
    refine ⟨fun t ↦ ?_, hw_eq⟩
    have hxt : HasDerivAt x (F (x t) (w t)) t := (hderiv t).fst
    rwa [hw_eq t] at hxt
  · have hw_fun : w = fun s j ↦ (Real.cos (ω j * s + θ j), Real.sin (ω j * s + θ j)) :=
      funext hw
    refine ⟨fun t ↦ ?_, ?_⟩
    · rw [quasiperiodicLiftField_def]
      refine HasDerivAt.prodMk ?_ ?_
      · dsimp only
        rw [hw t]
        exact hx t
      · rw [hw_fun]
        exact hasDerivAt_pi.mpr fun j ↦
          (hasDerivAt_cos_linear (ω j) (θ j) t).prodMk (hasDerivAt_sin_linear (ω j) (θ j) t)
    · ext j <;> simp [hw 0]

/-- **Multi-frequency quasiperiodic autonomous lift on the invariant torus**: `(x, w)` solves
`PaperLib.Dynamics.AuxiliaryFunction.quasiperiodicLiftField F ω` with `∀ j, (w 0 j).1 ^ 2 + (w 0
j).2 ^ 2 =
1` iff there
exists `θ : ι → ℝ` such that `x` solves `x'(t) = F(x(t), j ↦ (cos(ω_j t + θ_j), sin(ω_j t + θ_j)))`
and `w t j = (cos(ω_j t + θ_j), sin(ω_j t + θ_j))` for all `t, j`. -/
theorem quasiperiodicLift_torus_iff
    {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Finite ι]
    (F : E → (ι → ℝ × ℝ) → E) (ω : ι → ℝ) {x : ℝ → E} {w : ℝ → ι → ℝ × ℝ} :
    ((∀ t, HasDerivAt (fun s ↦ (x s, w s)) (quasiperiodicLiftField F ω (x t, w t)) t) ∧
        ∀ j, (w 0 j).1 ^ 2 + (w 0 j).2 ^ 2 = 1) ↔
      ∃ θ : ι → ℝ,
        (∀ t, HasDerivAt x (F (x t) (fun j ↦ (Real.cos (ω j * t + θ j),
            Real.sin (ω j * t + θ j)))) t) ∧
          ∀ t j, w t j = (Real.cos (ω j * t + θ j), Real.sin (ω j * t + θ j)) := by
  refine ⟨fun ⟨hderiv, htorus⟩ ↦ ?_, fun ⟨θ, hx, hw⟩ ↦ ?_⟩
  · let θ : ι → ℝ := fun j ↦ (exists_angle_of_sq_add_sq_eq_one (htorus j)).choose
    have hθ : w 0 = fun j ↦ (Real.cos (θ j), Real.sin (θ j)) := by
      ext j : 1
      have hspec := (exists_angle_of_sq_add_sq_eq_one (htorus j)).choose_spec
      exact Prod.ext hspec.1.symm hspec.2.symm
    obtain ⟨hx, hw⟩ := (hasDerivAt_quasiperiodicLift_iff_of_initial F ω θ).mp ⟨hderiv, hθ⟩
    exact ⟨θ, hx, fun t j ↦ congrFun (hw t) j⟩
  · obtain ⟨hderiv, -⟩ :=
      (hasDerivAt_quasiperiodicLift_iff_of_initial F ω θ).mpr ⟨hx, fun t ↦ funext (hw t)⟩
    refine ⟨hderiv, fun j ↦ ?_⟩
    rw [hw 0 j, mul_zero, zero_add]
    exact Real.cos_sq_add_sin_sq (θ j)

/-- Autonomous lifted vector field on `E × ℝ × ℝ` associated to
`x'(t) = F(x(t), cos(ω t), sin(ω t))`. -/
@[expose] def trigLiftField {E : Type*} (F : E → ℝ → ℝ → E) (ω : ℝ) (z : E × ℝ × ℝ) : E × ℝ × ℝ :=
  (F z.1 z.2.1 z.2.2, (-ω * z.2.2, ω * z.2.1))

/-- Definitional formula for `PaperLib.Dynamics.AuxiliaryFunction.trigLiftField`. -/
theorem trigLiftField_def {E : Type*} (F : E → ℝ → ℝ → E) (ω : ℝ) (z : E × ℝ × ℝ) :
    trigLiftField F ω z = (F z.1 z.2.1 z.2.2, (-ω * z.2.2, ω * z.2.1)) := rfl

@[simp, grind =] theorem trigLiftField_fst {E : Type*} (F : E → ℝ → ℝ → E) (ω : ℝ)
    (z : E × ℝ × ℝ) : (trigLiftField F ω z).1 = F z.1 z.2.1 z.2.2 := rfl

@[simp, grind =] theorem trigLiftField_snd {E : Type*} (F : E → ℝ → ℝ → E) (ω : ℝ)
    (z : E × ℝ × ℝ) : (trigLiftField F ω z).2 = (-ω * z.2.2, ω * z.2.1) := rfl

/-- **Single-frequency trigonometric autonomous lift (zero initial phase)**: `(x, u, v)` solves
`x' = F(x, u, v), u' = -ω v, v' = ω u` with `(u 0, v 0) = (1, 0)` iff `x` solves
`x'(t) = F(x(t), cos(ω t), sin(ω t))` and `(u(t), v(t)) = (cos(ω t), sin(ω t))`. -/
theorem hasDerivAt_trigLift_zero_phase_iff
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : E → ℝ → ℝ → E) (ω : ℝ) {x : ℝ → E} {u v : ℝ → ℝ} :
    ((∀ t, HasDerivAt (fun s ↦ (x s, u s, v s)) (trigLiftField F ω (x t, u t, v t)) t) ∧
        u 0 = 1 ∧ v 0 = 0) ↔
      (∀ t, HasDerivAt x (F (x t) (Real.cos (ω * t)) (Real.sin (ω * t))) t) ∧
        ∀ t, u t = Real.cos (ω * t) ∧ v t = Real.sin (ω * t) := by
  let F' : E → (Unit → ℝ × ℝ) → E := fun y w ↦ F y (w ()).1 (w ()).2
  let w : ℝ → Unit → ℝ × ℝ := fun t _ ↦ (u t, v t)
  have hiff := hasDerivAt_quasiperiodicLift_iff_of_initial F' (fun _ ↦ ω) (fun _ ↦ 0)
    (x := x) (w := w)
  refine ⟨fun ⟨hderiv, hu0, hv0⟩ ↦ ?_, fun ⟨hx, huv⟩ ↦ ?_⟩
  · have hw_deriv : ∀ t, HasDerivAt (fun s ↦ (x s, w s))
        (quasiperiodicLiftField F' (fun _ ↦ ω) (x t, w t)) t := fun t ↦
      HasDerivAt.prodMk (hderiv t).fst (hasDerivAt_pi.mpr fun _ ↦ (hderiv t).snd)
    have hw0 : w 0 = fun _ ↦ (Real.cos 0, Real.sin 0) := by ext ⟨⟩ <;> simp [w, hu0, hv0]
    obtain ⟨hx, hw⟩ := hiff.mp ⟨hw_deriv, hw0⟩
    exact ⟨fun t ↦ by simpa only [F', add_zero] using hx t,
      fun t ↦ by simpa only [w, Prod.mk.injEq, add_zero] using congrFun (hw t) ()⟩
  · have hx' : ∀ t, HasDerivAt x (F' (x t)
        (fun _ ↦ (Real.cos (ω * t + 0), Real.sin (ω * t + 0)))) t :=
      fun t ↦ by simpa only [F', add_zero] using hx t
    have hw' : ∀ t, w t = fun _ ↦ (Real.cos (ω * t + 0), Real.sin (ω * t + 0)) := by
      intro t; ext ⟨⟩ <;> simp [w, (huv t).1, (huv t).2]
    obtain ⟨hderiv, -⟩ := hiff.mpr ⟨hx', hw'⟩
    refine ⟨fun t ↦ HasDerivAt.prodMk (hderiv t).fst (hasDerivAt_pi.mp (hderiv t).snd ()), ?_⟩
    simp [(huv 0).1, (huv 0).2]

/-- **Single-frequency trigonometric autonomous lift on the unit circle**: `(x, u, v)` solves
`x' = F(x, u, v), u' = -ω v, v' = ω u` with `u(0)^2 + v(0)^2 = 1` iff there exists `θ : ℝ` such
that `x` solves `x'(t) = F(x(t), cos(ω t + θ), sin(ω t + θ))` and
`(u(t), v(t)) = (cos(ω t + θ), sin(ω t + θ))`. -/
theorem trigLift_unit_circle_iff
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : E → ℝ → ℝ → E) (ω : ℝ) {x : ℝ → E} {u v : ℝ → ℝ} :
    ((∀ t, HasDerivAt (fun s ↦ (x s, u s, v s)) (trigLiftField F ω (x t, u t, v t)) t) ∧
        u 0 ^ 2 + v 0 ^ 2 = 1) ↔
      ∃ θ : ℝ,
        (∀ t, HasDerivAt x (F (x t) (Real.cos (ω * t + θ)) (Real.sin (ω * t + θ))) t) ∧
          ∀ t, u t = Real.cos (ω * t + θ) ∧ v t = Real.sin (ω * t + θ) := by
  let F' : E → (Unit → ℝ × ℝ) → E := fun y w ↦ F y (w ()).1 (w ()).2
  let w : ℝ → Unit → ℝ × ℝ := fun t _ ↦ (u t, v t)
  have hiff := quasiperiodicLift_torus_iff F' (fun _ ↦ ω) (x := x) (w := w)
  refine ⟨fun ⟨hderiv, h0⟩ ↦ ?_, fun ⟨θ, hx, huv⟩ ↦ ?_⟩
  · have hw_deriv : ∀ t, HasDerivAt (fun s ↦ (x s, w s))
        (quasiperiodicLiftField F' (fun _ ↦ ω) (x t, w t)) t := fun t ↦
      HasDerivAt.prodMk (hderiv t).fst (hasDerivAt_pi.mpr fun _ ↦ (hderiv t).snd)
    obtain ⟨θ, hx, hw⟩ := hiff.mp ⟨hw_deriv, fun _ ↦ h0⟩
    exact ⟨θ (), hx, fun t ↦ by simpa only [w, Prod.mk.injEq] using hw t ()⟩
  · have hw' : ∀ t (j : Unit), w t j = (Real.cos (ω * t + θ), Real.sin (ω * t + θ)) :=
      fun t _ ↦ Prod.ext (huv t).1 (huv t).2
    obtain ⟨hderiv, h0⟩ := hiff.mpr ⟨fun _ ↦ θ, hx, hw'⟩
    exact ⟨fun t ↦ HasDerivAt.prodMk (hderiv t).fst (hasDerivAt_pi.mp (hderiv t).snd ()), h0 ()⟩

/-- Simultaneous angle-addition polynomial pair `(cosHarmonicPoly n, sinHarmonicPoly n)` in
`MvPolynomial (Fin 2) ℝ`. -/
@[expose] noncomputable def harmonicPolyPair :
    ℕ → MvPolynomial (Fin 2) ℝ × MvPolynomial (Fin 2) ℝ
  | 0 => (1, 0)
  | n + 1 =>
    let cs := harmonicPolyPair n
    (cs.1 * X 0 - cs.2 * X 1, cs.2 * X 0 + cs.1 * X 1)

@[simp] theorem harmonicPolyPair_zero : harmonicPolyPair 0 = (1, 0) := rfl

@[simp] theorem harmonicPolyPair_succ (n : ℕ) :
    harmonicPolyPair (n + 1) =
      ((harmonicPolyPair n).1 * X 0 - (harmonicPolyPair n).2 * X 1,
        (harmonicPolyPair n).2 * X 0 + (harmonicPolyPair n).1 * X 1) := rfl

/-- Bivariate real polynomial expressing `cos(n θ)` in `(X 0, X 1) = (cos θ, sin θ)`. -/
@[expose] noncomputable def cosHarmonicPoly (n : ℕ) : MvPolynomial (Fin 2) ℝ :=
  (harmonicPolyPair n).1

/-- Bivariate real polynomial expressing `sin(n θ)` in `(X 0, X 1) = (cos θ, sin θ)`. -/
@[expose] noncomputable def sinHarmonicPoly (n : ℕ) : MvPolynomial (Fin 2) ℝ :=
  (harmonicPolyPair n).2

/-- Definitional formula for `PaperLib.Dynamics.AuxiliaryFunction.cosHarmonicPoly`. -/
theorem cosHarmonicPoly_def (n : ℕ) : cosHarmonicPoly n = (harmonicPolyPair n).1 := rfl

/-- Definitional formula for `PaperLib.Dynamics.AuxiliaryFunction.sinHarmonicPoly`. -/
theorem sinHarmonicPoly_def (n : ℕ) : sinHarmonicPoly n = (harmonicPolyPair n).2 := rfl

@[simp] theorem cosHarmonicPoly_zero : cosHarmonicPoly 0 = 1 := rfl

@[simp] theorem sinHarmonicPoly_zero : sinHarmonicPoly 0 = 0 := rfl

@[simp] theorem cosHarmonicPoly_succ (n : ℕ) :
    cosHarmonicPoly (n + 1) = cosHarmonicPoly n * X 0 - sinHarmonicPoly n * X 1 := rfl

@[simp] theorem sinHarmonicPoly_succ (n : ℕ) :
    sinHarmonicPoly (n + 1) = sinHarmonicPoly n * X 0 + cosHarmonicPoly n * X 1 := rfl

theorem cosHarmonicPoly_one : cosHarmonicPoly 1 = X 0 := by simp

theorem sinHarmonicPoly_one : sinHarmonicPoly 1 = X 1 := by simp

private lemma eval_harmonicPolyPair (n : ℕ) (θ : ℝ) :
    eval ![Real.cos θ, Real.sin θ] (cosHarmonicPoly n) = Real.cos (n * θ) ∧
      eval ![Real.cos θ, Real.sin θ] (sinHarmonicPoly n) = Real.sin (n * θ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [cosHarmonicPoly_succ, sinHarmonicPoly_succ, map_sub, map_add, map_mul, map_mul, map_mul,
      map_mul, eval_X, eval_X, ih.1, ih.2, Nat.cast_add, Nat.cast_one, add_mul, one_mul,
      Real.cos_add, Real.sin_add]
    exact ⟨rfl, rfl⟩

/-- Evaluating `PaperLib.Dynamics.AuxiliaryFunction.cosHarmonicPoly n` at `(cos θ, sin θ)` yields
`cos(n
θ)`. -/
@[simp, grind =] theorem eval_cosHarmonicPoly (n : ℕ) (θ : ℝ) :
    eval ![Real.cos θ, Real.sin θ] (cosHarmonicPoly n) = Real.cos (n * θ) :=
  (eval_harmonicPolyPair n θ).1

/-- Evaluating `PaperLib.Dynamics.AuxiliaryFunction.sinHarmonicPoly n` at `(cos θ, sin θ)` yields
`sin(n
θ)`. -/
@[simp, grind =] theorem eval_sinHarmonicPoly (n : ℕ) (θ : ℝ) :
    eval ![Real.cos θ, Real.sin θ] (sinHarmonicPoly n) = Real.sin (n * θ) :=
  (eval_harmonicPolyPair n θ).2

private lemma totalDegree_sub_le_max {σ : Type*} (p q : MvPolynomial σ ℝ) :
    (p - q).totalDegree ≤ max p.totalDegree q.totalDegree := by
  have hneg : (-q).totalDegree ≤ q.totalDegree := by
    rw [show -q = (-1 : ℝ) • q by simp]
    exact totalDegree_smul_le (-1 : ℝ) q
  rw [sub_eq_add_neg]
  exact (totalDegree_add p (-q)).trans (max_le_max_left p.totalDegree hneg)

private lemma totalDegree_harmonicPolyPair_le (n : ℕ) :
    (cosHarmonicPoly n).totalDegree ≤ n ∧ (sinHarmonicPoly n).totalDegree ≤ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hX0 : (X (0 : Fin 2) : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 1 := by simp [totalDegree_X]
    have hX1 : (X (1 : Fin 2) : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 1 := by simp [totalDegree_X]
    exact ⟨cosHarmonicPoly_succ n ▸ (totalDegree_sub_le_max _ _).trans (max_le
        ((totalDegree_mul _ _).trans (Nat.add_le_add ih.1 hX0))
        ((totalDegree_mul _ _).trans (Nat.add_le_add ih.2 hX1))),
      sinHarmonicPoly_succ n ▸ (totalDegree_add _ _).trans (max_le
        ((totalDegree_mul _ _).trans (Nat.add_le_add ih.2 hX0))
        ((totalDegree_mul _ _).trans (Nat.add_le_add ih.1 hX1)))⟩

/-- Total degree of `PaperLib.Dynamics.AuxiliaryFunction.cosHarmonicPoly n` is at most `n`. -/
theorem totalDegree_cosHarmonicPoly_le (n : ℕ) : (cosHarmonicPoly n).totalDegree ≤ n :=
  (totalDegree_harmonicPolyPair_le n).1

/-- Total degree of `PaperLib.Dynamics.AuxiliaryFunction.sinHarmonicPoly n` is at most `n`. -/
theorem totalDegree_sinHarmonicPoly_le (n : ℕ) : (sinHarmonicPoly n).totalDegree ≤ n :=
  (totalDegree_harmonicPolyPair_le n).2

end TrigPolynomialLift

/-! ### 3. Sum-of-squares $\mathcal{S}$-procedure certificates, convexity, hierarchy, and Putinar
-/

section SemialgebraicDefs

variable {σ ι κ : Type*}

/-- Basic closed semialgebraic constraint set
`{x : σ → ℝ | (∀ j, 0 ≤ eval x (g j)) ∧ ∀ k, eval x (h k) = 0}`. -/
@[expose]
def semialgebraicSet (g : ι → MvPolynomial σ ℝ) (h : κ → MvPolynomial σ ℝ) : Set (σ → ℝ) :=
  {x : σ → ℝ | (∀ j, 0 ≤ eval x (g j)) ∧ ∀ k, eval x (h k) = 0}

/-- Definitional formula for `PaperLib.Dynamics.AuxiliaryFunction.semialgebraicSet`. -/
theorem semialgebraicSet_def (g : ι → MvPolynomial σ ℝ) (h : κ → MvPolynomial σ ℝ) :
    semialgebraicSet g h = {x : σ → ℝ | (∀ j, 0 ≤ eval x (g j)) ∧ ∀ k, eval x (h k) = 0} := rfl

@[grind =] theorem mem_semialgebraicSet_iff {g : ι → MvPolynomial σ ℝ}
    {h : κ → MvPolynomial σ ℝ} {x : σ → ℝ} :
    x ∈ semialgebraicSet g h ↔ (∀ j, 0 ≤ eval x (g j)) ∧ ∀ k, eval x (h k) = 0 := Iff.rfl

private lemma exists_abs_eval_le_of_box (P : MvPolynomial σ ℝ) (M : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x : σ → ℝ, (∀ i, |x i| ≤ M) → |eval x P| ≤ B := by
  let R : ℝ := max M 0
  let K : Set (σ → ℝ) := Set.univ.pi fun _ : σ ↦ Set.Icc (-R) R
  have hK : IsCompact K := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hcont : Continuous (fun x : σ → ℝ ↦ |eval x P|) :=
    continuous_abs.comp (MvPolynomial.continuous_eval P)
  obtain ⟨B₀, hB₀⟩ := (hK.image hcont).bddAbove
  refine ⟨max B₀ 0, le_max_right B₀ 0, fun x hx ↦ ?_⟩
  have hxK : x ∈ K := fun i _ ↦ by
    have hi := abs_le.mp (hx i)
    exact ⟨by linarith [le_max_left M 0], by linarith [le_max_left M 0]⟩
  exact (hB₀ ⟨x, hxK, rfl⟩).trans (le_max_left B₀ 0)

/-- **Explicit boundedness of finite-horizon time averages on a box**: if `z : ℝ → (σ → ℝ)` is
continuous on `[0, ∞)` and remains in `|z t i| ≤ M`, then `T ↦ T⁻¹ * ∫ t in 0..T, eval (z t) Φ` is
bounded above and below (hence cobounded) along `Filter.atTop`, guarding `Filter.limsup` in `ℝ`. -/
theorem isBoundedUnder_timeAvg_of_box_bound (Φ : MvPolynomial σ ℝ)
    {z : ℝ → σ → ℝ} (hz_cont : ContinuousOn z (Set.Ici 0))
    (hbox : ∃ M : ℝ, ∀ t ≥ 0, ∀ i, |z t i| ≤ M) :
    Filter.IsBoundedUnder (· ≤ ·) Filter.atTop
        (fun T : ℝ ↦ T⁻¹ * ∫ t in (0 : ℝ)..T, eval (z t) Φ) ∧
      Filter.IsBoundedUnder (· ≥ ·) Filter.atTop
        (fun T : ℝ ↦ T⁻¹ * ∫ t in (0 : ℝ)..T, eval (z t) Φ) ∧
      Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop
        (fun T : ℝ ↦ T⁻¹ * ∫ t in (0 : ℝ)..T, eval (z t) Φ) := by
  obtain ⟨M, hM⟩ := hbox
  obtain ⟨B, _, hB⟩ := exists_abs_eval_le_of_box Φ M
  have hbound : ∀ T : ℝ, 1 ≤ T →
      -B ≤ T⁻¹ * ∫ t in (0 : ℝ)..T, eval (z t) Φ ∧
        T⁻¹ * ∫ t in (0 : ℝ)..T, eval (z t) Φ ≤ B := fun T hT1 ↦ by
    have hT0 : 0 < T := by linarith
    have hint : IntervalIntegrable (fun t : ℝ ↦ eval (z t) Φ) MeasureTheory.volume 0 T := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le hT0.le]
      exact (MvPolynomial.continuous_eval Φ).comp_continuousOn (hz_cont.mono fun _ ht ↦ ht.1)
    have hup : ∫ t in (0 : ℝ)..T, eval (z t) Φ ≤ ∫ _t in (0 : ℝ)..T, B :=
      intervalIntegral.integral_mono_on hT0.le hint intervalIntegrable_const fun t ht ↦
        (abs_le.mp (hB (z t) (hM t ht.1))).2
    have hlo : ∫ _t in (0 : ℝ)..T, (-B) ≤ ∫ t in (0 : ℝ)..T, eval (z t) Φ :=
      intervalIntegral.integral_mono_on hT0.le intervalIntegrable_const hint fun t ht ↦
        (abs_le.mp (hB (z t) (hM t ht.1))).1
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hup hlo
    exact ⟨(by field_simp [hT0.ne'] : -B = T⁻¹ * (T * (-B))).trans_le
        (mul_le_mul_of_nonneg_left hlo (inv_nonneg.mpr hT0.le)),
      (mul_le_mul_of_nonneg_left hup (inv_nonneg.mpr hT0.le)).trans_eq (by field_simp [hT0.ne'])⟩
  have hup : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop
      (fun T : ℝ ↦ T⁻¹ * ∫ t in (0 : ℝ)..T, eval (z t) Φ) :=
    ⟨B, Filter.eventually_atTop.mpr ⟨1, fun T hT ↦ (hbound T hT).2⟩⟩
  have hlow : Filter.IsBoundedUnder (· ≥ ·) Filter.atTop
      (fun T : ℝ ↦ T⁻¹ * ∫ t in (0 : ℝ)..T, eval (z t) Φ) :=
    ⟨-B, Filter.eventually_atTop.mpr ⟨1, fun T hT ↦ (hbound T hT).1⟩⟩
  exact ⟨hup, hlow, hlow.isCobounded_le⟩

end SemialgebraicDefs

section EqualitySOSCert

variable {σ : Type*} [Fintype σ]

private theorem timeAvg_le_of_pointwise_bound
    {p : σ → MvPolynomial σ ℝ} {Φ V : MvPolynomial σ ℝ} {U : ℝ}
    {z : ℝ → σ → ℝ} {T : ℝ} (hT : 0 < T)
    (hz : ∀ t ∈ Set.Icc (0 : ℝ) T, HasDerivAt z (fun i ↦ eval (z t) (p i)) t)
    (hpt : ∀ t ∈ Set.Icc (0 : ℝ) T, eval (z t) Φ + eval (z t) (polyLieDeriv p V) ≤ U) :
    T⁻¹ * ∫ t in (0 : ℝ)..T, eval (z t) Φ ≤ U + (eval (z 0) V - eval (z T) V) / T := by
  have hz_cont : ContinuousOn z (Set.uIcc 0 T) := by
    rw [Set.uIcc_of_le hT.le]
    exact fun t ht ↦ (hz t ht).continuousAt.continuousWithinAt
  have hint_Φ : IntervalIntegrable (fun t : ℝ ↦ eval (z t) Φ) MeasureTheory.volume 0 T :=
    ((MvPolynomial.continuous_eval Φ).comp_continuousOn hz_cont).intervalIntegrable
  have hint_L : IntervalIntegrable (fun t : ℝ ↦ eval (z t) (polyLieDeriv p V))
      MeasureTheory.volume 0 T :=
    ((MvPolynomial.continuous_eval (polyLieDeriv p V)).comp_continuousOn
    hz_cont).intervalIntegrable
  have hftc : ∫ t in (0 : ℝ)..T, eval (z t) (polyLieDeriv p V) = eval (z T) V - eval (z 0) V :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht ↦ hasDerivAt_mvPolynomial_eval_comp V
        (hz t (by rwa [Set.uIcc_of_le hT.le] at ht))) hint_L
  have hmono : ∫ t in (0 : ℝ)..T, eval (z t) Φ ≤
      ∫ t in (0 : ℝ)..T, (U - eval (z t) (polyLieDeriv p V)) :=
    intervalIntegral.integral_mono_on hT.le hint_Φ (intervalIntegrable_const.sub hint_L)
      fun t ht ↦ by linarith [hpt t ht]
  rw [intervalIntegral.integral_sub intervalIntegrable_const hint_L,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul, hftc] at hmono
  calc T⁻¹ * ∫ t in (0 : ℝ)..T, eval (z t) Φ
      ≤ T⁻¹ * (T * U - (eval (z T) V - eval (z 0) V)) :=
        mul_le_mul_of_nonneg_left hmono (inv_nonneg.mpr hT.le)
    _ = U + (eval (z 0) V - eval (z T) V) / T := by field_simp [hT.ne']; ring

private theorem limsup_timeAvg_le_of_pointwise_bound
    {p : σ → MvPolynomial σ ℝ} {Φ V : MvPolynomial σ ℝ} {U : ℝ} {z : ℝ → σ → ℝ}
    (hz : ∀ t ≥ 0, HasDerivAt z (fun i ↦ eval (z t) (p i)) t)
    (hbox : ∃ M : ℝ, ∀ t ≥ 0, ∀ i, |z t i| ≤ M)
    (hpt : ∀ t ≥ 0, eval (z t) Φ + eval (z t) (polyLieDeriv p V) ≤ U) :
    Filter.limsup (fun T : ℝ ↦ T⁻¹ * ∫ t in (0 : ℝ)..T, eval (z t) Φ) Filter.atTop ≤ U := by
  have hz_cont : ContinuousOn z (Set.Ici 0) :=
    fun t ht ↦ (hz t ht).continuousAt.continuousWithinAt
  have hcobdd := (isBoundedUnder_timeAvg_of_box_bound Φ hz_cont hbox).2.2
  obtain ⟨M, hM⟩ := hbox
  obtain ⟨BV, _, hBV⟩ := exists_abs_eval_le_of_box V M
  refine le_of_forall_pos_le_add fun ε hε ↦ Filter.limsup_le_of_le hcobdd ?_
  rw [Filter.eventually_atTop]
  refine ⟨max 1 ((2 * BV + 1) / ε), fun T hT ↦ ?_⟩
  have hT0 : 0 < T := lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans hT)
  have hT_eps : 2 * BV + 1 ≤ T * ε :=
    (div_le_iff₀ hε).mp ((le_max_right _ _).trans hT)
  have hfin := timeAvg_le_of_pointwise_bound hT0
    (fun t ht ↦ hz t ht.1) (fun t ht ↦ hpt t ht.1)
  have hv0 := abs_le.mp (hBV (z 0) (hM 0 le_rfl))
  have hvT := abs_le.mp (hBV (z T) (hM T hT0.le))
  have hdiv : (eval (z 0) V - eval (z T) V) / T ≤ ε := by
    rw [div_le_iff₀ hT0]
    linarith
  linarith

/-- Single-equality sum-of-squares $\mathcal{S}$-procedure certificate
`IsSumSq (C U - Φ - polyLieDeriv p V + S * h)` on `{x : σ → ℝ | eval x h = 0}`. -/
@[expose] def IsEqualitySOSCert (p : σ → MvPolynomial σ ℝ) (Φ h : MvPolynomial σ ℝ)
    (U : ℝ) (V S : MvPolynomial σ ℝ) : Prop :=
  IsSumSq (C U - Φ - polyLieDeriv p V + S * h)

/-- Definitional formula for `PaperLib.Dynamics.AuxiliaryFunction.IsEqualitySOSCert`. -/
theorem isEqualitySOSCert_def (p : σ → MvPolynomial σ ℝ) (Φ h : MvPolynomial σ ℝ)
    (U : ℝ) (V S : MvPolynomial σ ℝ) :
    IsEqualitySOSCert p Φ h U V S = IsSumSq (C U - Φ - polyLieDeriv p V + S * h) := rfl

@[simp, grind =] theorem isEqualitySOSCert_iff {p : σ → MvPolynomial σ ℝ}
    {Φ h : MvPolynomial σ ℝ} {U : ℝ} {V S : MvPolynomial σ ℝ} :
    IsEqualitySOSCert p Φ h U V S ↔ IsSumSq (C U - Φ - polyLieDeriv p V + S * h) := Iff.rfl

/-- **Pointwise bound soundness (`IsEqualitySOSCert`)**: `eval x h = 0` implies
`eval x Φ + eval x (polyLieDeriv p V) ≤ U`. -/
theorem IsEqualitySOSCert.eval_add_polyLieDeriv_le
    {p : σ → MvPolynomial σ ℝ} {Φ h : MvPolynomial σ ℝ} {U : ℝ} {V S : MvPolynomial σ ℝ}
    (hcert : IsEqualitySOSCert p Φ h U V S) {x : σ → ℝ} (hx : eval x h = 0) :
    eval x Φ + eval x (polyLieDeriv p V) ≤ U := by
  have hnn := MvPolynomial.isSumSq_eval_nonneg hcert x
  simp only [map_add, map_sub, map_mul, eval_C, hx, mul_zero, add_zero] at hnn
  linarith

/-- **Finite-horizon integral bound soundness (`IsEqualitySOSCert`)** on `{x | eval x h = 0}`. -/
theorem IsEqualitySOSCert.timeAvg_le_of_hasDerivAt
    {p : σ → MvPolynomial σ ℝ} {Φ h : MvPolynomial σ ℝ} {U : ℝ} {V S : MvPolynomial σ ℝ}
    (hcert : IsEqualitySOSCert p Φ h U V S) {z : ℝ → σ → ℝ} {T : ℝ} (hT : 0 < T)
    (hz : ∀ t ≥ 0, HasDerivAt z (fun i ↦ eval (z t) (p i)) t)
    (hmem : ∀ t ≥ 0, eval (z t) h = 0) :
    T⁻¹ * ∫ t in (0 : ℝ)..T, eval (z t) Φ ≤ U + (eval (z 0) V - eval (z T) V) / T :=
  timeAvg_le_of_pointwise_bound hT (fun t ht ↦ hz t ht.1)
    (fun t ht ↦ hcert.eval_add_polyLieDeriv_le (hmem t ht.1))

/-- **Asymptotic long-time average soundness (`IsEqualitySOSCert`)** on `{x | eval x h = 0}`. -/
theorem IsEqualitySOSCert.limsup_timeAvg_le
    {p : σ → MvPolynomial σ ℝ} {Φ h : MvPolynomial σ ℝ} {U : ℝ} {V S : MvPolynomial σ ℝ}
    (hcert : IsEqualitySOSCert p Φ h U V S) {z : ℝ → σ → ℝ}
    (hz : ∀ t ≥ 0, HasDerivAt z (fun i ↦ eval (z t) (p i)) t)
    (hbox : ∃ M : ℝ, ∀ t ≥ 0, ∀ i, |z t i| ≤ M)
    (hmem : ∀ t ≥ 0, eval (z t) h = 0) :
    Filter.limsup (fun T : ℝ ↦ T⁻¹ * ∫ t in (0 : ℝ)..T, eval (z t) Φ) Filter.atTop ≤ U :=
  limsup_timeAvg_le_of_pointwise_bound hz hbox
    (fun t ht ↦ hcert.eval_add_polyLieDeriv_le (hmem t ht))

/-- **Convexity of single-equality SOS certificates**: the set of triples `(U, V, S)` satisfying
`PaperLib.Dynamics.AuxiliaryFunction.IsEqualitySOSCert p Φ h U V S` is convex over `ℝ`. -/
theorem convex_setOf_isEqualitySOSCert (p : σ → MvPolynomial σ ℝ) (Φ h : MvPolynomial σ ℝ) :
    Convex ℝ {UVS : ℝ × MvPolynomial σ ℝ × MvPolynomial σ ℝ |
      IsEqualitySOSCert p Φ h UVS.1 UVS.2.1 UVS.2.2} := by
  rintro ⟨U₁, V₁, S₁⟩ h₁ ⟨U₂, V₂, S₂⟩ h₂ a b ha hb hab
  simp only [Set.mem_ofPred_eq, isEqualitySOSCert_iff, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
  have hΦ : (Φ : MvPolynomial σ ℝ) = a • Φ + b • Φ := by rw [← add_smul, hab, one_smul]
  have hrew : C (a * U₁ + b * U₂) - Φ - polyLieDeriv p (a • V₁ + b • V₂) +
      (a • S₁ + b • S₂) * h =
      a • (C U₁ - Φ - polyLieDeriv p V₁ + S₁ * h) +
        b • (C U₂ - Φ - polyLieDeriv p V₂ + S₂ * h) := by
    rw [map_add, map_mul, map_mul, polyLieDeriv_add, polyLieDeriv_smul, polyLieDeriv_smul]
    conv_lhs => rw [hΦ]
    simp only [smul_eq_C_mul]
    ring
  rw [hrew]
  exact Optimization.SumOfSquares.convex_setOf_isSumSq σ h₁ h₂ ha hb hab

end EqualitySOSCert

section GeneralSOSSProcedure

variable {σ ι κ : Type*} [Fintype σ] [Fintype ι] [Fintype κ]

/-- Bounded-degree sum-of-squares $\mathcal{S}$-procedure certificate for an upper bound `U` and
auxiliary polynomial `V` on `PaperLib.Dynamics.AuxiliaryFunction.semialgebraicSet g h` at degree
triple
`(dV, dS, dQ)`. -/
@[expose] def IsSOSSProcedureCert (p : σ → MvPolynomial σ ℝ) (Φ : MvPolynomial σ ℝ)
    (g : ι → MvPolynomial σ ℝ) (h : κ → MvPolynomial σ ℝ)
    (dV dS dQ : ℕ) (U : ℝ) (V : MvPolynomial σ ℝ) : Prop :=
  V.totalDegree ≤ dV ∧
    ∃ (s₀ : MvPolynomial σ ℝ) (s : ι → MvPolynomial σ ℝ) (q : κ → MvPolynomial σ ℝ),
      Optimization.SumOfSquares.IsBoundedDegreeSOS dS s₀ ∧
      (∀ j, Optimization.SumOfSquares.IsBoundedDegreeSOS dS (s j)) ∧
      (∀ k, (q k).totalDegree ≤ dQ) ∧
      C U - Φ - polyLieDeriv p V = s₀ + ∑ j, s j * g j + ∑ k, q k * h k

/-- Definitional formula for `PaperLib.Dynamics.AuxiliaryFunction.IsSOSSProcedureCert`. -/
theorem isSOSSProcedureCert_def (p : σ → MvPolynomial σ ℝ) (Φ : MvPolynomial σ ℝ)
    (g : ι → MvPolynomial σ ℝ) (h : κ → MvPolynomial σ ℝ)
    (dV dS dQ : ℕ) (U : ℝ) (V : MvPolynomial σ ℝ) :
    IsSOSSProcedureCert p Φ g h dV dS dQ U V =
      (V.totalDegree ≤ dV ∧
        ∃ (s₀ : MvPolynomial σ ℝ) (s : ι → MvPolynomial σ ℝ) (q : κ → MvPolynomial σ ℝ),
          Optimization.SumOfSquares.IsBoundedDegreeSOS dS s₀ ∧
          (∀ j, Optimization.SumOfSquares.IsBoundedDegreeSOS dS (s j)) ∧
          (∀ k, (q k).totalDegree ≤ dQ) ∧
          C U - Φ - polyLieDeriv p V = s₀ + ∑ j, s j * g j + ∑ k, q k * h k) := rfl

@[grind =] theorem isSOSSProcedureCert_iff {p : σ → MvPolynomial σ ℝ} {Φ : MvPolynomial σ ℝ}
    {g : ι → MvPolynomial σ ℝ} {h : κ → MvPolynomial σ ℝ}
    {dV dS dQ : ℕ} {U : ℝ} {V : MvPolynomial σ ℝ} :
    IsSOSSProcedureCert p Φ g h dV dS dQ U V ↔
      V.totalDegree ≤ dV ∧
        ∃ (s₀ : MvPolynomial σ ℝ) (s : ι → MvPolynomial σ ℝ) (q : κ → MvPolynomial σ ℝ),
          Optimization.SumOfSquares.IsBoundedDegreeSOS dS s₀ ∧
          (∀ j, Optimization.SumOfSquares.IsBoundedDegreeSOS dS (s j)) ∧
          (∀ k, (q k).totalDegree ≤ dQ) ∧
          C U - Φ - polyLieDeriv p V = s₀ + ∑ j, s j * g j + ∑ k, q k * h k := Iff.rfl

/-- Every `PaperLib.Dynamics.AuxiliaryFunction.IsEqualitySOSCert` yields a bounded-degree
`PaperLib.Dynamics.AuxiliaryFunction.IsSOSSProcedureCert`. -/
theorem IsEqualitySOSCert.exists_isSOSSProcedureCert
    {p : σ → MvPolynomial σ ℝ} {Φ h : MvPolynomial σ ℝ} {U : ℝ} {V S : MvPolynomial σ ℝ}
    (hcert : IsEqualitySOSCert p Φ h U V S) :
    ∃ dS : ℕ, IsSOSSProcedureCert p Φ Fin.elim0 (fun _ : Unit ↦ h)
      V.totalDegree dS S.totalDegree U V := by
  obtain ⟨dS, hdS⟩ := Optimization.SumOfSquares.isSumSq_iff_exists_isBoundedDegreeSOS.mp hcert
  refine ⟨dS, le_rfl, C U - Φ - polyLieDeriv p V + S * h, Fin.elim0, fun _ ↦ -S,
    hdS, fun j ↦ j.elim0, fun _ ↦ ?_, by simp [sub_eq_add_neg]⟩
  rw [show -S = (-1 : ℝ) • S by simp]
  exact totalDegree_smul_le (-1 : ℝ) S

/-- **Pointwise bound soundness (`IsSOSSProcedureCert`)**: at every
`x ∈ PaperLib.Dynamics.AuxiliaryFunction.semialgebraicSet g h`, `eval x Φ + eval x (polyLieDeriv p
V) ≤ U`.
-/
theorem IsSOSSProcedureCert.eval_add_polyLieDeriv_le
    {p : σ → MvPolynomial σ ℝ} {Φ : MvPolynomial σ ℝ}
    {g : ι → MvPolynomial σ ℝ} {h : κ → MvPolynomial σ ℝ}
    {dV dS dQ : ℕ} {U : ℝ} {V : MvPolynomial σ ℝ}
    (hcert : IsSOSSProcedureCert p Φ g h dV dS dQ U V)
    {x : σ → ℝ} (hx : x ∈ semialgebraicSet g h) :
    eval x Φ + eval x (polyLieDeriv p V) ≤ U := by
  obtain ⟨-, s₀, s, q, hs₀, hs, -, heq⟩ := hcert
  have hev := congrArg (eval x) heq
  simp only [map_sub, map_add, map_sum, map_mul, eval_C] at hev
  have hs₀_nn : 0 ≤ eval x s₀ := hs₀.eval_nonneg x
  have hg_nn : 0 ≤ ∑ j : ι, eval x (s j) * eval x (g j) :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg ((hs j).eval_nonneg x) (hx.1 j)
  have hh_zero : ∑ k : κ, eval x (q k) * eval x (h k) = 0 :=
    Finset.sum_eq_zero fun k _ ↦ by rw [hx.2 k, mul_zero]
  linarith

/-- **Finite-horizon integral bound soundness (`IsSOSSProcedureCert`)**. -/
theorem IsSOSSProcedureCert.timeAvg_le_of_hasDerivAt
    {p : σ → MvPolynomial σ ℝ} {Φ : MvPolynomial σ ℝ}
    {g : ι → MvPolynomial σ ℝ} {h : κ → MvPolynomial σ ℝ}
    {dV dS dQ : ℕ} {U : ℝ} {V : MvPolynomial σ ℝ}
    (hcert : IsSOSSProcedureCert p Φ g h dV dS dQ U V) {z : ℝ → σ → ℝ} {T : ℝ} (hT : 0 < T)
    (hz : ∀ t ≥ 0, HasDerivAt z (fun i ↦ eval (z t) (p i)) t)
    (hmem : ∀ t ≥ 0, z t ∈ semialgebraicSet g h) :
    T⁻¹ * ∫ t in (0 : ℝ)..T, eval (z t) Φ ≤ U + (eval (z 0) V - eval (z T) V) / T :=
  timeAvg_le_of_pointwise_bound hT (fun t ht ↦ hz t ht.1)
    (fun t ht ↦ hcert.eval_add_polyLieDeriv_le (hmem t ht.1))

/-- **Asymptotic long-time average soundness (`IsSOSSProcedureCert`)**. -/
theorem IsSOSSProcedureCert.limsup_timeAvg_le
    {p : σ → MvPolynomial σ ℝ} {Φ : MvPolynomial σ ℝ}
    {g : ι → MvPolynomial σ ℝ} {h : κ → MvPolynomial σ ℝ}
    {dV dS dQ : ℕ} {U : ℝ} {V : MvPolynomial σ ℝ}
    (hcert : IsSOSSProcedureCert p Φ g h dV dS dQ U V) {z : ℝ → σ → ℝ}
    (hz : ∀ t ≥ 0, HasDerivAt z (fun i ↦ eval (z t) (p i)) t)
    (hbox : ∃ M : ℝ, ∀ t ≥ 0, ∀ i, |z t i| ≤ M)
    (hmem : ∀ t ≥ 0, z t ∈ semialgebraicSet g h) :
    Filter.limsup (fun T : ℝ ↦ T⁻¹ * ∫ t in (0 : ℝ)..T, eval (z t) Φ) Filter.atTop ≤ U :=
  limsup_timeAvg_le_of_pointwise_bound hz hbox
    (fun t ht ↦ hcert.eval_add_polyLieDeriv_le (hmem t ht))

/-- **Convexity of fixed-degree SOS $\mathcal{S}$-procedure certificates**: the set of pairs
`(U, V)` admitting `PaperLib.Dynamics.AuxiliaryFunction.IsSOSSProcedureCert p Φ g h dV dS dQ U V` is
convex
over `ℝ`. -/
theorem convex_setOf_isSOSSProcedureCert (p : σ → MvPolynomial σ ℝ) (Φ : MvPolynomial σ ℝ)
    (g : ι → MvPolynomial σ ℝ) (h : κ → MvPolynomial σ ℝ) (dV dS dQ : ℕ) :
    Convex ℝ {UV : ℝ × MvPolynomial σ ℝ |
      IsSOSSProcedureCert p Φ g h dV dS dQ UV.1 UV.2} := by
  rintro ⟨U₁, V₁⟩ ⟨hdV₁, s₀₁, s₁, q₁, hs₀₁, hs₁, hq₁, heq₁⟩
    ⟨U₂, V₂⟩ ⟨hdV₂, s₀₂, s₂, q₂, hs₀₂, hs₂, hq₂, heq₂⟩ a b ha hb hab
  simp only [Set.mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hdV₁ heq₁ hdV₂ heq₂ ⊢
  refine ⟨(totalDegree_add _ _).trans
      (max_le ((totalDegree_smul_le a V₁).trans hdV₁) ((totalDegree_smul_le b V₂).trans hdV₂)),
    a • s₀₁ + b • s₀₂, fun j ↦ a • s₁ j + b • s₂ j, fun k ↦ a • q₁ k + b • q₂ k,
    (hs₀₁.smul ha).add (hs₀₂.smul hb), fun j ↦ ((hs₁ j).smul ha).add ((hs₂ j).smul hb),
    fun k ↦ (totalDegree_add _ _).trans
      (max_le ((totalDegree_smul_le a (q₁ k)).trans (hq₁ k))
        ((totalDegree_smul_le b (q₂ k)).trans (hq₂ k))), ?_⟩
  have hΦ : (Φ : MvPolynomial σ ℝ) = a • Φ + b • Φ := by rw [← add_smul, hab, one_smul]
  calc C (a * U₁ + b * U₂) - Φ - polyLieDeriv p (a • V₁ + b • V₂)
      = a • (C U₁ - Φ - polyLieDeriv p V₁) + b • (C U₂ - Φ - polyLieDeriv p V₂) := by
          rw [map_add, map_mul, map_mul, polyLieDeriv_add, polyLieDeriv_smul, polyLieDeriv_smul]
          conv_lhs => rw [hΦ]
          simp only [smul_eq_C_mul]; ring
    _ = (a • s₀₁ + b • s₀₂) + ∑ j, (a • s₁ j + b • s₂ j) * g j +
          ∑ k, (a • q₁ k + b • q₂ k) * h k := by
          rw [heq₁, heq₂, smul_add, smul_add, smul_add, smul_add, Finset.smul_sum,
            Finset.smul_sum, Finset.smul_sum, Finset.smul_sum]
          simp only [add_mul, smul_mul_assoc, Finset.sum_add_distrib]
          abel

/-- **Degree-hierarchy monotonicity of `IsSOSSProcedureCert`**. -/
theorem IsSOSSProcedureCert.mono
    {p : σ → MvPolynomial σ ℝ} {Φ : MvPolynomial σ ℝ}
    {g : ι → MvPolynomial σ ℝ} {h : κ → MvPolynomial σ ℝ}
    {dV₁ dV₂ dS₁ dS₂ dQ₁ dQ₂ : ℕ} {U : ℝ} {V : MvPolynomial σ ℝ}
    (hdV : dV₁ ≤ dV₂) (hdS : dS₁ ≤ dS₂) (hdQ : dQ₁ ≤ dQ₂)
    (hcert : IsSOSSProcedureCert p Φ g h dV₁ dS₁ dQ₁ U V) :
    IsSOSSProcedureCert p Φ g h dV₂ dS₂ dQ₂ U V := by
  obtain ⟨hdegV, s₀, s, q, hs₀, hs, hq, heq⟩ := hcert
  exact ⟨hdegV.trans hdV, s₀, s, q, hs₀.mono hdS, fun j ↦ (hs j).mono hdS,
    fun k ↦ (hq k).trans hdQ, heq⟩

/-- Set of upper bounds `U : ℝ` certified by
`PaperLib.Dynamics.AuxiliaryFunction.IsSOSSProcedureCert` at
`(dV, dS, dQ)`. -/
@[expose] def sosFeasibleBounds (p : σ → MvPolynomial σ ℝ) (Φ : MvPolynomial σ ℝ)
    (g : ι → MvPolynomial σ ℝ) (h : κ → MvPolynomial σ ℝ) (dV dS dQ : ℕ) : Set ℝ :=
  {U : ℝ | ∃ V : MvPolynomial σ ℝ, IsSOSSProcedureCert p Φ g h dV dS dQ U V}

/-- Definitional formula for `PaperLib.Dynamics.AuxiliaryFunction.sosFeasibleBounds`. -/
theorem sosFeasibleBounds_def (p : σ → MvPolynomial σ ℝ) (Φ : MvPolynomial σ ℝ)
    (g : ι → MvPolynomial σ ℝ) (h : κ → MvPolynomial σ ℝ) (dV dS dQ : ℕ) :
    sosFeasibleBounds p Φ g h dV dS dQ =
      {U : ℝ | ∃ V : MvPolynomial σ ℝ, IsSOSSProcedureCert p Φ g h dV dS dQ U V} := rfl

@[grind =] theorem mem_sosFeasibleBounds_iff {p : σ → MvPolynomial σ ℝ}
    {Φ : MvPolynomial σ ℝ} {g : ι → MvPolynomial σ ℝ} {h : κ → MvPolynomial σ ℝ}
    {dV dS dQ : ℕ} {U : ℝ} :
    U ∈ sosFeasibleBounds p Φ g h dV dS dQ ↔
      ∃ V : MvPolynomial σ ℝ, IsSOSSProcedureCert p Φ g h dV dS dQ U V := Iff.rfl

/-- Optimal SOS $\mathcal{S}$-procedure upper bound `sInf (sosFeasibleBounds p Φ g h dV dS dQ)`. -/
@[expose] noncomputable def optimalSOSBound (p : σ → MvPolynomial σ ℝ) (Φ : MvPolynomial σ ℝ)
    (g : ι → MvPolynomial σ ℝ) (h : κ → MvPolynomial σ ℝ) (dV dS dQ : ℕ) : ℝ :=
  sInf (sosFeasibleBounds p Φ g h dV dS dQ)

/-- Definitional formula for `PaperLib.Dynamics.AuxiliaryFunction.optimalSOSBound`. -/
theorem optimalSOSBound_def (p : σ → MvPolynomial σ ℝ) (Φ : MvPolynomial σ ℝ)
    (g : ι → MvPolynomial σ ℝ) (h : κ → MvPolynomial σ ℝ) (dV dS dQ : ℕ) :
    optimalSOSBound p Φ g h dV dS dQ = sInf (sosFeasibleBounds p Φ g h dV dS dQ) := rfl

/-- Monotonicity of `PaperLib.Dynamics.AuxiliaryFunction.sosFeasibleBounds` in `(dV, dS, dQ)`. -/
theorem sosFeasibleBounds_mono {p : σ → MvPolynomial σ ℝ} {Φ : MvPolynomial σ ℝ}
    {g : ι → MvPolynomial σ ℝ} {h : κ → MvPolynomial σ ℝ} {dV₁ dV₂ dS₁ dS₂ dQ₁ dQ₂ : ℕ}
    (hdV : dV₁ ≤ dV₂) (hdS : dS₁ ≤ dS₂) (hdQ : dQ₁ ≤ dQ₂) :
    sosFeasibleBounds p Φ g h dV₁ dS₁ dQ₁ ⊆ sosFeasibleBounds p Φ g h dV₂ dS₂ dQ₂ :=
  fun _ ⟨V, hV⟩ ↦ ⟨V, hV.mono hdV hdS hdQ⟩

/-- Any equilibrium `x₀ ∈ semialgebraicSet g h` (`∀ i, eval x₀ (p i) = 0`) bounds
`PaperLib.Dynamics.AuxiliaryFunction.sosFeasibleBounds` from below by `eval x₀ Φ`. -/
theorem bddBelow_sosFeasibleBounds_of_equilibrium {p : σ → MvPolynomial σ ℝ}
    {Φ : MvPolynomial σ ℝ} {g : ι → MvPolynomial σ ℝ} {h : κ → MvPolynomial σ ℝ}
    (dV dS dQ : ℕ) {x₀ : σ → ℝ} (hx₀ : x₀ ∈ semialgebraicSet g h)
    (heq : ∀ i, eval x₀ (p i) = 0) :
    BddBelow (sosFeasibleBounds p Φ g h dV dS dQ) := by
  refine ⟨eval x₀ Φ, fun U ⟨V, hcert⟩ ↦ ?_⟩
  have hle := hcert.eval_add_polyLieDeriv_le hx₀
  rw [eval_polyLieDeriv, Finset.sum_eq_zero fun i _ ↦ by rw [heq i, zero_mul]] at hle
  linarith

/-- Any periodic trajectory `z` of period `T > 0` (`z T = z 0`) in `semialgebraicSet g h` bounds
every feasible SOS bound `U` from below by `T⁻¹ * ∫ t in 0..T, eval (z t) Φ`. -/
theorem le_of_periodic_trajectory {p : σ → MvPolynomial σ ℝ} {Φ : MvPolynomial σ ℝ}
    {g : ι → MvPolynomial σ ℝ} {h : κ → MvPolynomial σ ℝ}
    {dV dS dQ : ℕ} {U : ℝ} {V : MvPolynomial σ ℝ}
    (hcert : IsSOSSProcedureCert p Φ g h dV dS dQ U V)
    {z : ℝ → σ → ℝ} {T : ℝ} (hT : 0 < T) (hper : z T = z 0)
    (hz : ∀ t ∈ Set.Icc (0 : ℝ) T, HasDerivAt z (fun i ↦ eval (z t) (p i)) t)
    (hmem : ∀ t ∈ Set.Icc (0 : ℝ) T, z t ∈ semialgebraicSet g h) :
    T⁻¹ * ∫ t in (0 : ℝ)..T, eval (z t) Φ ≤ U := by
  have hfin := timeAvg_le_of_pointwise_bound hT hz
    (fun t ht ↦ hcert.eval_add_polyLieDeriv_le (hmem t ht))
  simpa [hper] using hfin

/-- Any periodic trajectory in `semialgebraicSet g h` automatically ensures `BddBelow` for
`PaperLib.Dynamics.AuxiliaryFunction.sosFeasibleBounds`. -/
theorem bddBelow_sosFeasibleBounds_of_periodic_trajectory {p : σ → MvPolynomial σ ℝ}
    {Φ : MvPolynomial σ ℝ} {g : ι → MvPolynomial σ ℝ} {h : κ → MvPolynomial σ ℝ}
    (dV dS dQ : ℕ) {z : ℝ → σ → ℝ} {T : ℝ} (hT : 0 < T) (hper : z T = z 0)
    (hz : ∀ t ∈ Set.Icc (0 : ℝ) T, HasDerivAt z (fun i ↦ eval (z t) (p i)) t)
    (hmem : ∀ t ∈ Set.Icc (0 : ℝ) T, z t ∈ semialgebraicSet g h) :
    BddBelow (sosFeasibleBounds p Φ g h dV dS dQ) :=
  ⟨T⁻¹ * ∫ t in (0 : ℝ)..T, eval (z t) Φ,
    fun _ ⟨_, hcert⟩ ↦ le_of_periodic_trajectory hcert hT hper hz hmem⟩

/-- Any bounded forward trajectory in `semialgebraicSet g h` automatically ensures `BddBelow` for
`PaperLib.Dynamics.AuxiliaryFunction.sosFeasibleBounds`. -/
theorem bddBelow_sosFeasibleBounds_of_bounded_trajectory {p : σ → MvPolynomial σ ℝ}
    {Φ : MvPolynomial σ ℝ} {g : ι → MvPolynomial σ ℝ} {h : κ → MvPolynomial σ ℝ}
    (dV dS dQ : ℕ) {z : ℝ → σ → ℝ}
    (hz : ∀ t ≥ 0, HasDerivAt z (fun i ↦ eval (z t) (p i)) t)
    (hbox : ∃ M : ℝ, ∀ t ≥ 0, ∀ i, |z t i| ≤ M)
    (hmem : ∀ t ≥ 0, z t ∈ semialgebraicSet g h) :
    BddBelow (sosFeasibleBounds p Φ g h dV dS dQ) :=
  ⟨Filter.limsup (fun T : ℝ ↦ T⁻¹ * ∫ t in (0 : ℝ)..T, eval (z t) Φ) Filter.atTop,
    fun _ ⟨_, hcert⟩ ↦ hcert.limsup_timeAvg_le hz hbox hmem⟩

/-- **Degree-hierarchy antitonicity of `optimalSOSBound`**. -/
theorem optimalSOSBound_anti {p : σ → MvPolynomial σ ℝ} {Φ : MvPolynomial σ ℝ}
    {g : ι → MvPolynomial σ ℝ} {h : κ → MvPolynomial σ ℝ} {dV₁ dV₂ dS₁ dS₂ dQ₁ dQ₂ : ℕ}
    (hdV : dV₁ ≤ dV₂) (hdS : dS₁ ≤ dS₂) (hdQ : dQ₁ ≤ dQ₂)
    (hne : (sosFeasibleBounds p Φ g h dV₁ dS₁ dQ₁).Nonempty)
    (hbdd : BddBelow (sosFeasibleBounds p Φ g h dV₂ dS₂ dQ₂)) :
    optimalSOSBound p Φ g h dV₂ dS₂ dQ₂ ≤ optimalSOSBound p Φ g h dV₁ dS₁ dQ₁ :=
  csInf_le_csInf hbdd hne (sosFeasibleBounds_mono hdV hdS hdQ)

/-- Whenever `sosFeasibleBounds` is nonempty, `optimalSOSBound` bounds the asymptotic time average
of every bounded trajectory in `semialgebraicSet g h`. -/
theorem limsup_timeAvg_le_optimalSOSBound {p : σ → MvPolynomial σ ℝ} {Φ : MvPolynomial σ ℝ}
    {g : ι → MvPolynomial σ ℝ} {h : κ → MvPolynomial σ ℝ} {dV dS dQ : ℕ}
    (hne : (sosFeasibleBounds p Φ g h dV dS dQ).Nonempty) {z : ℝ → σ → ℝ}
    (hz : ∀ t ≥ 0, HasDerivAt z (fun i ↦ eval (z t) (p i)) t)
    (hbox : ∃ M : ℝ, ∀ t ≥ 0, ∀ i, |z t i| ≤ M)
    (hmem : ∀ t ≥ 0, z t ∈ semialgebraicSet g h) :
    Filter.limsup (fun T : ℝ ↦ T⁻¹ * ∫ t in (0 : ℝ)..T, eval (z t) Φ) Filter.atTop ≤
      optimalSOSBound p Φ g h dV dS dQ :=
  le_csInf hne fun _ ⟨_, hcert⟩ ↦ hcert.limsup_timeAvg_le hz hbox hmem

end GeneralSOSSProcedure

/-! ### Putinar Archimedean asymptotic completeness -/

section PutinarCompleteness

/-- Generator set encoding `[-R, R]^σ ∩ PaperLib.Dynamics.AuxiliaryFunction.semialgebraicSet g h`
via `g j`,
`h k`, `-h k`,
`X i - C (-R)`, and `C R - X i`. -/
@[expose] noncomputable def boxSemialgebraicGenSet {σ ι κ : Type*} (R : ℝ)
    (g : ι → MvPolynomial σ ℝ) (h : κ → MvPolynomial σ ℝ) : Set (MvPolynomial σ ℝ) :=
  Set.range g ∪ Set.range h ∪ Set.range (fun k ↦ -h k) ∪
    Set.range (fun i : σ ↦ X i - C (-R)) ∪ Set.range (fun i : σ ↦ C R - X i)

/-- Definitional formula for `PaperLib.Dynamics.AuxiliaryFunction.boxSemialgebraicGenSet`. -/
theorem boxSemialgebraicGenSet_def {σ ι κ : Type*} (R : ℝ)
    (g : ι → MvPolynomial σ ℝ) (h : κ → MvPolynomial σ ℝ) :
    boxSemialgebraicGenSet R g h =
      Set.range g ∪ Set.range h ∪ Set.range (fun k ↦ -h k) ∪
        Set.range (fun i : σ ↦ X i - C (-R)) ∪ Set.range (fun i : σ ↦ C R - X i) := rfl

/-- The basic closed locus of `PaperLib.Dynamics.AuxiliaryFunction.boxSemialgebraicGenSet R g h` is
`{x : σ → ℝ | (∀ i, |x i| ≤ R) ∧ x ∈ PaperLib.Dynamics.AuxiliaryFunction.semialgebraicSet g h}`. -/
@[simp] theorem basicClosedSet_boxSemialgebraicGenSet {σ ι κ : Type*} (R : ℝ)
    (g : ι → MvPolynomial σ ℝ) (h : κ → MvPolynomial σ ℝ) :
    MvPolynomial.basicClosedSet (boxSemialgebraicGenSet R g h) =
      {x : σ → ℝ | (∀ i, |x i| ≤ R) ∧ x ∈ semialgebraicSet g h} := by
  ext x
  rw [MvPolynomial.mem_basicClosedSet_iff, Set.mem_ofPred_eq, mem_semialgebraicSet_iff]
  refine ⟨fun hx ↦ ⟨fun i ↦ ?_, fun j ↦ ?_, fun k ↦ ?_⟩, fun ⟨hbox, hgj, hhk⟩ f hf ↦ ?_⟩
  · have h1 := hx _ (Or.inl (Or.inr (Set.mem_range_self i)))
    have h2 := hx _ (Or.inr (Set.mem_range_self i))
    simp only [map_sub, map_neg, eval_C, eval_X] at h1 h2
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · exact hx (g j) (Or.inl (Or.inl (Or.inl (Or.inl (Set.mem_range_self j)))))
  · have h1 := hx (h k) (Or.inl (Or.inl (Or.inl (Or.inr (Set.mem_range_self k)))))
    have h2 := hx (-h k) (Or.inl (Or.inl (Or.inr (Set.mem_range_self k))))
    rw [map_neg] at h2
    linarith
  · rcases hf with (((⟨j, rfl⟩ | ⟨k, rfl⟩) | ⟨k, rfl⟩) | ⟨i, rfl⟩) | ⟨i, rfl⟩
    · exact hgj j
    · rw [hhk k]
    · rw [map_neg, hhk k, neg_zero]
    · simp only [map_sub, map_neg, eval_C, eval_X]; linarith [(abs_le.mp (hbox i)).1]
    · simp only [map_sub, eval_C, eval_X]; linarith [(abs_le.mp (hbox i)).2]

/-- **Putinar Archimedean `ε`-completeness (general generator set)**: if `G` contains coordinate
box
bounds and `eval x Φ + eval x (polyLieDeriv p V) ≤ U` on `MvPolynomial.basicClosedSet G`, then for
every `ε > 0`, `C (U + ε) - Φ - polyLieDeriv p V ∈ AddSubmonoid.quadraticModuleClosure G`. -/
theorem mem_quadraticModuleClosure_polyLieDeriv_of_box {σ : Type*} [Fintype σ]
    {G : Set (MvPolynomial σ ℝ)} {a b : σ → ℝ}
    (ha : ∀ i, X i - C (a i) ∈ G) (hb : ∀ i, C (b i) - X i ∈ G)
    {p : σ → MvPolynomial σ ℝ} {Φ V : MvPolynomial σ ℝ} {U : ℝ}
    (hbound : ∀ x ∈ MvPolynomial.basicClosedSet G, eval x Φ + eval x (polyLieDeriv p V) ≤ U)
    {ε : ℝ} (hε : 0 < ε) :
    C (U + ε) - Φ - polyLieDeriv p V ∈ AddSubmonoid.quadraticModuleClosure G := by
  refine Optimization.SumOfSquares.mem_quadraticModuleClosure_of_box_bounds_of_forall_eval_pos
    ha hb fun x hx ↦ ?_
  have hle := hbound x hx
  simp only [map_sub, eval_C]
  linarith

/-- **Putinar Archimedean `ε`-completeness on `[-R, R]^σ ∩ semialgebraicSet g h`**. -/
theorem mem_quadraticModuleClosure_boxSemialgebraicGenSet_of_le {σ ι κ : Type*} [Fintype σ]
    {R : ℝ} {g : ι → MvPolynomial σ ℝ} {h : κ → MvPolynomial σ ℝ}
    {p : σ → MvPolynomial σ ℝ} {Φ V : MvPolynomial σ ℝ} {U : ℝ}
    (hbound : ∀ x ∈ semialgebraicSet g h, (∀ i, |x i| ≤ R) →
      eval x Φ + eval x (polyLieDeriv p V) ≤ U)
    {ε : ℝ} (hε : 0 < ε) :
    C (U + ε) - Φ - polyLieDeriv p V ∈
      AddSubmonoid.quadraticModuleClosure (boxSemialgebraicGenSet R g h) := by
  refine mem_quadraticModuleClosure_polyLieDeriv_of_box
    (a := fun _ ↦ -R) (b := fun _ ↦ R)
    (fun i ↦ Or.inl (Or.inr (Set.mem_range_self i)))
    (fun i ↦ Or.inr (Set.mem_range_self i)) (fun x hx ↦ ?_) hε
  rw [basicClosedSet_boxSemialgebraicGenSet] at hx
  exact hbound x hx.2 hx.1

/-- **Finite-degree `IsSOSSProcedureCert` completeness from Putinar**: when `g` includes coordinate
box bounds `X i - C (-R)` and `C R - X i`, any valid bound `U` for `(Φ, V)` on
`semialgebraicSet g h` admits a finite-degree `IsSOSSProcedureCert` for `U + ε` for every `ε > 0`.
-/
theorem exists_isSOSSProcedureCert_of_semialgebraic_box_bound
    {σ ι κ : Type*} [Fintype σ] [Fintype ι] [Fintype κ]
    {R : ℝ} {g : ι → MvPolynomial σ ℝ} {h : κ → MvPolynomial σ ℝ}
    (hlow : ∀ i : σ, ∃ j : ι, g j = X i - C (-R))
    (hhigh : ∀ i : σ, ∃ j : ι, g j = C R - X i)
    {p : σ → MvPolynomial σ ℝ} {Φ V : MvPolynomial σ ℝ} {U : ℝ}
    (hbound : ∀ x ∈ semialgebraicSet g h, eval x Φ + eval x (polyLieDeriv p V) ≤ U)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ dS dQ : ℕ, IsSOSSProcedureCert p Φ g h V.totalDegree dS dQ (U + ε) V := by
  classical
  let G : Set (MvPolynomial σ ℝ) := Set.range g ∪ Set.range h ∪ Set.range (fun k ↦ -h k)
  have ha : ∀ i : σ, X i - C (-R) ∈ G := fun i ↦
    let ⟨j, hj⟩ := hlow i; Or.inl (Or.inl ⟨j, hj⟩)
  have hb : ∀ i : σ, C R - X i ∈ G := fun i ↦
    let ⟨j, hj⟩ := hhigh i; Or.inl (Or.inl ⟨j, hj⟩)
  have hG_sub : MvPolynomial.basicClosedSet G ⊆ semialgebraicSet g h := fun x hx ↦ by
    rw [MvPolynomial.mem_basicClosedSet_iff] at hx
    refine ⟨fun j ↦ hx (g j) (Or.inl (Or.inl (Set.mem_range_self j))), fun k ↦ ?_⟩
    have h1 := hx (h k) (Or.inl (Or.inr (Set.mem_range_self k)))
    have h2 := hx (-h k) (Or.inr (Set.mem_range_self k))
    rw [map_neg] at h2; linarith
  have hmem := mem_quadraticModuleClosure_polyLieDeriv_of_box ha hb
    (fun x hx ↦ hbound x (hG_sub hx)) hε
  let M_cert : AddSubmonoid (MvPolynomial σ ℝ) :=
    { carrier := {f | ∃ (s₀ : MvPolynomial σ ℝ) (s : ι → MvPolynomial σ ℝ)
          (q : κ → MvPolynomial σ ℝ),
        IsSumSq s₀ ∧ (∀ j, IsSumSq (s j)) ∧ f = s₀ + ∑ j, s j * g j + ∑ k, q k * h k}
      zero_mem' := ⟨0, 0, 0, IsSumSq.zero, fun _ ↦ IsSumSq.zero, by simp⟩
      add_mem' := fun ⟨s₀₁, s₁, q₁, hs₀₁, hs₁, hf₁⟩ ⟨s₀₂, s₂, q₂, hs₀₂, hs₂, hf₂⟩ ↦
        ⟨s₀₁ + s₀₂, s₁ + s₂, q₁ + q₂, hs₀₁.add hs₀₂, fun j ↦ (hs₁ j).add (hs₂ j), by
          rw [hf₁, hf₂]; simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]; abel⟩ }
  have hM_qm : M_cert.IsQuadraticModule := by
    refine AddSubmonoid.isQuadraticModule_iff.mpr ⟨⟨1, 0, 0, IsSumSq.one,
      fun _ ↦ IsSumSq.zero, by simp⟩, fun a f hf ↦ ?_⟩
    obtain ⟨s₀, s, q, hs₀, hs, rfl⟩ := hf
    refine ⟨a ^ 2 * s₀, fun j ↦ a ^ 2 * s j, fun k ↦ a ^ 2 * q k,
      (IsSquare.sq a).isSumSq.mul hs₀, fun j ↦ (IsSquare.sq a).isSumSq.mul (hs j), ?_⟩
    rw [mul_add, mul_add, Finset.mul_sum, Finset.mul_sum]
    simp only [mul_assoc]
  have hG_le : G ⊆ M_cert := by
    rintro f ((⟨j₀, rfl⟩ | ⟨k₀, rfl⟩) | ⟨k₀, rfl⟩)
    · refine ⟨0, Pi.single j₀ 1, 0, IsSumSq.zero, fun j ↦ ?_, by simp [Pi.single_apply]⟩
      by_cases hj : j = j₀
      · subst hj; simp [IsSumSq.one]
      · simp [Pi.single_eq_of_ne hj, IsSumSq.zero]
    · exact ⟨0, 0, Pi.single k₀ 1, IsSumSq.zero, fun _ ↦ IsSumSq.zero, by simp [Pi.single_apply]⟩
    · exact ⟨0, 0, Pi.single k₀ (-1), IsSumSq.zero, fun _ ↦ IsSumSq.zero,
        by simp [Pi.single_apply]⟩
  obtain ⟨s₀, s, q, hs₀, hs, heq⟩ :=
    (AddSubmonoid.quadraticModuleClosure_le_iff hM_qm).mpr hG_le hmem
  have hd₀ := Optimization.SumOfSquares.isSumSq_iff_exists_isBoundedDegreeSOS.mp hs₀
  have hd_s : ∀ j, ∃ d : ℕ, Optimization.SumOfSquares.IsBoundedDegreeSOS d (s j) :=
    fun j ↦ Optimization.SumOfSquares.isSumSq_iff_exists_isBoundedDegreeSOS.mp (hs j)
  let dS : ℕ := max hd₀.choose (Finset.univ.sup fun j : ι ↦ (hd_s j).choose)
  let dQ : ℕ := Finset.univ.sup fun k : κ ↦ (q k).totalDegree
  refine ⟨dS, dQ, le_rfl, s₀, s, q, hd₀.choose_spec.mono (le_max_left _ _), fun j ↦
    (hd_s j).choose_spec.mono ((Finset.le_sup (f := fun i : ι ↦ (hd_s i).choose)
      (Finset.mem_univ j)).trans (le_max_right _ _)),
    fun k ↦ Finset.le_sup (f := fun i : κ ↦ (q i).totalDegree) (Finset.mem_univ k), heq⟩

end PutinarCompleteness

/-! ### 4. Concrete witnesses and strict degree-hierarchy gap on $S^1 \subset \mathbb{R}^2$ -/

section Witnesses

/-- Planar harmonic rotation vector field `(X 1, -X 0)` (`x₀' = x₁, x₁' = -x₀`). -/
@[expose] noncomputable def harmonicSinCosField : Fin 2 → MvPolynomial (Fin 2) ℝ := ![X 1, -X 0]

/-- Planar harmonic rotation vector field `(-X 1, X 0)` (`x₀' = -x₁, x₁' = x₀`). -/
@[expose] noncomputable def harmonicCosSinField : Fin 2 → MvPolynomial (Fin 2) ℝ := ![-X 1, X 0]

/-- Unit-circle constraint polynomial `1 - X 0 ^ 2 - X 1 ^ 2` in `MvPolynomial (Fin 2) ℝ`. -/
@[expose] noncomputable def unitCirclePoly : MvPolynomial (Fin 2) ℝ := 1 - X 0 ^ 2 - X 1 ^ 2

theorem harmonicSinCosField_def : harmonicSinCosField = ![X (1 : Fin 2), -X 0] := rfl

theorem harmonicCosSinField_def : harmonicCosSinField = ![-X (1 : Fin 2), X 0] := rfl

theorem unitCirclePoly_def :
    unitCirclePoly = (1 : MvPolynomial (Fin 2) ℝ) - X 0 ^ 2 - X 1 ^ 2 := rfl

@[simp, grind =] theorem eval_unitCirclePoly (x : Fin 2 → ℝ) :
    eval x unitCirclePoly = 1 - x 0 ^ 2 - x 1 ^ 2 := by simp [unitCirclePoly_def]

private lemma polyLieDeriv_C_mul_X0_X1 (p : Fin 2 → MvPolynomial (Fin 2) ℝ) (c : ℝ) :
    polyLieDeriv p (C c * X 0 * X 1) = p 0 * (C c * X 1) + p 1 * (C c * X 0) := by
  have hp01 : pderiv (0 : Fin 2) (X 1 : MvPolynomial (Fin 2) ℝ) = 0 :=
    pderiv_X_of_ne (by decide)
  have hp10 : pderiv (1 : Fin 2) (X 0 : MvPolynomial (Fin 2) ℝ) = 0 :=
    pderiv_X_of_ne (by decide)
  rw [polyLieDeriv_def, Fin.sum_univ_two]
  simp only [pderiv_mul, pderiv_C, pderiv_X_self, hp01, hp10, mul_zero, zero_mul, add_zero,
    zero_add, mul_one]

private lemma cosSin_witness_identity :
    C (1 / 2 : ℝ) - (X (0 : Fin 2) : MvPolynomial (Fin 2) ℝ) ^ 2 -
      polyLieDeriv harmonicCosSinField (C (-1 / 2) * X 0 * X 1) +
        C (-1 / 2) * unitCirclePoly = 0 := by
  rw [polyLieDeriv_C_mul_X0_X1, harmonicCosSinField_def, unitCirclePoly_def]
  refine MvPolynomial.funext fun x ↦ ?_
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, map_add, map_sub, map_mul, map_pow,
    map_neg, map_one, map_zero, eval_C, eval_X]
  ring

/-- **Witness 1a (Cosine–Sine harmonic rotation on $S^1$)**: `V = C (-1 / 2) * X 0 * X 1` and
`S = C (-1 / 2)` satisfy `C (1 / 2) - X 0 ^ 2 - polyLieDeriv harmonicCosSinField V + S * h = 0`,
certifying `U = 1 / 2`. -/
theorem isEqualitySOSCert_harmonic_cos_sin :
    IsEqualitySOSCert harmonicCosSinField (X 0 ^ 2) unitCirclePoly
      (1 / 2) (C (-1 / 2) * X 0 * X 1) (C (-1 / 2)) := by
  rw [isEqualitySOSCert_iff, cosSin_witness_identity]
  exact IsSumSq.zero

/-- **Witness 1b (Sine–Cosine harmonic rotation on $S^1$)**: `V = C (1 / 2) * X 0 * X 1` and
`S = C (-1 / 2)` certify `U = 1 / 2` for `harmonicSinCosField = ![X 1, -X 0]`. -/
theorem isEqualitySOSCert_harmonic_sin_cos :
    IsEqualitySOSCert harmonicSinCosField (X 0 ^ 2) unitCirclePoly
      (1 / 2) (C (1 / 2) * X 0 * X 1) (C (-1 / 2)) := by
  rw [isEqualitySOSCert_iff]
  have hid : C (1 / 2 : ℝ) - (X (0 : Fin 2) : MvPolynomial (Fin 2) ℝ) ^ 2 -
      polyLieDeriv harmonicSinCosField (C (1 / 2) * X 0 * X 1) +
        C (-1 / 2) * unitCirclePoly = 0 := by
    rw [polyLieDeriv_C_mul_X0_X1, harmonicSinCosField_def, unitCirclePoly_def]
    refine MvPolynomial.funext fun x ↦ ?_
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, map_add, map_sub, map_mul, map_pow,
      map_neg, map_one, map_zero, eval_C, eval_X]
    ring
  rw [hid]
  exact IsSumSq.zero

/-- Bounded-degree `IsSOSSProcedureCert` witness at `(dV, dS, dQ) = (2, 0, 0)` certifying
`U = 1 / 2` for `Φ = X 0 ^ 2` along `harmonicCosSinField` on $S^1$. -/
theorem isSOSSProcedureCert_harmonic_cos_sin :
    IsSOSSProcedureCert harmonicCosSinField (X 0 ^ 2) Fin.elim0
      (fun _ : Unit ↦ unitCirclePoly) 2 0 0 (1 / 2) (C (-1 / 2) * X 0 * X 1) := by
  refine ⟨?_, 0, Fin.elim0, fun _ ↦ C (1 / 2),
    Optimization.SumOfSquares.isBoundedDegreeSOS_zero 0, fun j ↦ j.elim0,
    fun _ ↦ by simp, ?_⟩
  · calc (C (-1 / 2 : ℝ) * (X (0 : Fin 2) : MvPolynomial (Fin 2) ℝ) * X 1).totalDegree
        ≤ (C (-1 / 2 : ℝ) * (X (0 : Fin 2) : MvPolynomial (Fin 2) ℝ)).totalDegree +
            (X (1 : Fin 2) : MvPolynomial (Fin 2) ℝ).totalDegree := totalDegree_mul _ _
      _ ≤ ((C (-1 / 2 : ℝ) : MvPolynomial (Fin 2) ℝ).totalDegree +
            (X (0 : Fin 2) : MvPolynomial (Fin 2) ℝ).totalDegree) + 1 :=
          Nat.add_le_add (totalDegree_mul _ _) (by simp [totalDegree_X])
      _ ≤ 2 := by simp [totalDegree_X]
  · simp only [Finset.univ_eq_empty, Finset.sum_empty, Fintype.sum_unique, zero_add]
    have hsum : (C (-1 / 2 : ℝ) + C (1 / 2 : ℝ) : MvPolynomial (Fin 2) ℝ) = 0 := by
      rw [← map_add]
      norm_num
    calc C (1 / 2 : ℝ) - (X (0 : Fin 2) : MvPolynomial (Fin 2) ℝ) ^ 2 -
          polyLieDeriv harmonicCosSinField (C (-1 / 2) * X 0 * X 1)
        = (C (1 / 2 : ℝ) - (X (0 : Fin 2) : MvPolynomial (Fin 2) ℝ) ^ 2 -
            polyLieDeriv harmonicCosSinField (C (-1 / 2) * X 0 * X 1) +
              C (-1 / 2) * unitCirclePoly) + C (1 / 2) * unitCirclePoly -
            (C (-1 / 2) + C (1 / 2)) * unitCirclePoly := by ring
      _ = C (1 / 2) * unitCirclePoly := by
          rw [cosSin_witness_identity, hsum, zero_add, zero_mul, sub_zero]

/-- **Witness 2 (Degree-0 lower bound on $S^1$)**: for any degree-0 auxiliary polynomial `V`,
every valid bound on $S^1$ for `Φ = X 0 ^ 2` satisfies `1 ≤ U`. -/
theorem one_le_of_totalDegree_eq_zero_on_unitCircle
    (p : Fin 2 → MvPolynomial (Fin 2) ℝ) {V : MvPolynomial (Fin 2) ℝ}
    (hV : V.totalDegree = 0) {U : ℝ}
    (hbound : ∀ x : Fin 2 → ℝ, eval x unitCirclePoly = 0 →
      eval x (X 0 ^ 2) + eval x (polyLieDeriv p V) ≤ U) :
    1 ≤ U := by
  have hle := hbound ![1, 0] (by simp [eval_unitCirclePoly])
  rw [polyLieDeriv_eq_zero_of_totalDegree_eq_zero p hV] at hle
  simpa using hle

/-- **Strict degree-0 vs degree-2 SOS hierarchy gap on $S^1$**: at `dV = 0`, every SOS
$\mathcal{S}$-procedure bound `U` on $S^1$ satisfies `1 ≤ U`, whereas `dV = 2` achieves
`U = 1 / 2 < 1`. -/
theorem strict_degree_gap_unitCircle_X_zero_sq (dS dQ : ℕ) :
    (1 / 2 : ℝ) ∈ sosFeasibleBounds harmonicCosSinField (X 0 ^ 2) Fin.elim0
        (fun _ : Unit ↦ unitCirclePoly) 2 dS dQ ∧
      (∀ U ∈ sosFeasibleBounds harmonicCosSinField (X 0 ^ 2) Fin.elim0
        (fun _ : Unit ↦ unitCirclePoly) 0 dS dQ, 1 ≤ U) ∧
      (1 / 2 : ℝ) < 1 := by
  refine ⟨⟨C (-1 / 2) * X 0 * X 1,
      isSOSSProcedureCert_harmonic_cos_sin.mono le_rfl (Nat.zero_le dS) (Nat.zero_le dQ)⟩,
    fun U ⟨V, hcert⟩ ↦ ?_, by norm_num⟩
  exact one_le_of_totalDegree_eq_zero_on_unitCircle harmonicCosSinField
    (Nat.eq_zero_of_le_zero hcert.1) fun x hx ↦
      hcert.eval_add_polyLieDeriv_le ⟨fun j ↦ j.elim0, fun _ ↦ hx⟩

end Witnesses

end PaperLib.Dynamics.AuxiliaryFunction
