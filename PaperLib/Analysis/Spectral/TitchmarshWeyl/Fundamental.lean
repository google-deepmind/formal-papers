/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ODE.LogarithmicNorm
public import PaperLib.Analysis.ODE.Wronskian

import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Foundational ODE and Entire-Function Theory for 1D Titchmarsh–Weyl Theory

Develops the integral Carathéodory ODE theory, Wronskian and Lagrange–Green identities, canonical
fundamental solutions $(\theta, \phi)$, Schwarz and reflection symmetries, holomorphic entireness
in $\lambda \in \mathbb{C}$, and explicit order-$1/2$ exponential growth bounds for the 1D
Schrödinger eigenvalue equation $-u'' + V(x) u = \lambda u$ ($x \in \mathbb{R}$,
$\lambda \in \mathbb{C}$) with locally integrable real potential $V \in L^1_{\mathrm{loc}}$.

## Main declarations

* `TitchmarshWeyl.IsSchrodingerSolOn`, `TitchmarshWeyl.isSchrodingerSolOn_def`,
  `TitchmarshWeyl.isSchrodingerSolOn_iff`: Carathéodory integral solutions of
  $-u'' + V u = \lambda u$ on $S \subseteq \mathbb{R}$, with `continuousOn`, `continuousOn_deriv`,
  `mono`, `zero`, `neg`, `const_mul`, `add`, `sub`, `conj`, `reflect`, `shift_potential`,
  `of_hasDerivWithinAt`, and `of_hasDerivAt`.
* `TitchmarshWeyl.scalarWronskian_sub_eq_integral`,
  `TitchmarshWeyl.scalarWronskian_eq_of_isSchrodingerSolOn`,
  `TitchmarshWeyl.scalarWronskian_eq_of_isSchrodingerSolOn_uIcc`,
  `TitchmarshWeyl.conj_mul_deriv_sub`, `TitchmarshWeyl.im_conj_mul_deriv_sub`,
  `TitchmarshWeyl.im_conj_mul_deriv_sub_uIcc`: Lagrange–Green Wronskian identity, constancy of the
  scalar Wronskian, and imaginary-part Green's identity.
* `TitchmarshWeyl.schrodingerGenerator`, `TitchmarshWeyl.thetaSol`, `TitchmarshWeyl.thetaDeriv`,
  `TitchmarshWeyl.phiSol`, `TitchmarshWeyl.phiDeriv`: companion operator on $\mathbb{C} \times
  \mathbb{C}$ and fundamental solutions via `ODE.l1LinearPropagator`, with `@[simp]` initial values
  at $x_0$, global solution theorems `isSchrodingerSolOn_thetaSol` and `isSchrodingerSolOn_phiSol`,
  unit Wronskian `scalarWronskian_thetaSol_phiSol` and
  `thetaSol_mul_phiDeriv_sub_thetaDeriv_mul_phiSol`, Cauchy span `eq_linear_comb_theta_phi` and
  uniqueness `eqOn_of_isSchrodingerSolOn`, Schwarz symmetry, reality on $\mathbb{R}$, reflection
  symmetry, and basepoint transition.
* `TitchmarshWeyl.differentiable_thetaSol`, `TitchmarshWeyl.differentiable_thetaDeriv`,
  `TitchmarshWeyl.differentiable_phiSol`, `TitchmarshWeyl.differentiable_phiDeriv`: holomorphic
  entireness in $\lambda \in \mathbb{C}$ via uniform convergence of polynomial Picard iterates.
* `TitchmarshWeyl.norm_thetaSol_le_exp_sqrt`, `TitchmarshWeyl.norm_thetaDeriv_le_sqrt_mul_exp_sqrt`,
  `TitchmarshWeyl.norm_phiSol_le_inv_sqrt_mul_exp_sqrt`, `TitchmarshWeyl.norm_phiDeriv_le_exp_sqrt`,
  `TitchmarshWeyl.norm_thetaSol_le_exp_rpow_half`,
  `TitchmarshWeyl.norm_thetaDeriv_le_exp_rpow_half`, `TitchmarshWeyl.norm_phiSol_le_exp_rpow_half`,
  `TitchmarshWeyl.norm_phiDeriv_le_exp_rpow_half`: order-$1/2$ exponential growth bounds in
  $\lambda$.
* `TitchmarshWeyl.thetaSol_zero_zero`, `TitchmarshWeyl.phiSol_zero_zero`,
  `TitchmarshWeyl.thetaSol_zero_sq`, `TitchmarshWeyl.phiSol_zero_sq`,
  `TitchmarshWeyl.thetaSol_sub_mul_phiSol_zero_neg_sq`: free-particle ($V = 0$) witnesses.

## References

* Matthias Ehrhardt, Chunxiong Zheng, *Absorbing Boundary Conditions for Variable Potential
  Schr\"odinger Equations via Titchmarsh-Weyl Theory*, arXiv:2408.00671 (2024) (source licensed
  under CC BY 4.0).
-/

public section

open Filter Function MeasureTheory Set
open scoped Topology

namespace TitchmarshWeyl

/-! ### 1. Integral Carathéodory Solutions of the 1D Schrödinger Equation -/

section SolPredicate

/-- A pair `(u, u')` is a **Carathéodory solution** of `-u'' + V(x) u = lam * u` on `S ⊆ ℝ` if `u'`
is continuous on `S`, `HasDerivWithinAt u (u' x) S x` holds on `S`, and for all `a, b ∈ S` with
`a ≤ b`, `t ↦ ((V t : ℂ) - lam) * u t` is interval-integrable on `a..b` with
`u' b - u' a = ∫ t in a..b, ((V t : ℂ) - lam) * u t`. -/
def IsSchrodingerSolOn (V : ℝ → ℝ) (lam : ℂ) (u u' : ℝ → ℂ) (S : Set ℝ) : Prop :=
  ContinuousOn u' S ∧ (∀ x ∈ S, HasDerivWithinAt u (u' x) S x) ∧
    (∀ a ∈ S, ∀ b ∈ S, a ≤ b →
      IntervalIntegrable (fun t : ℝ ↦ ((V t : ℂ) - lam) * u t) volume a b ∧
        u' b - u' a = ∫ t in a..b, ((V t : ℂ) - lam) * u t)

/-- Definitional unfolding of `TitchmarshWeyl.IsSchrodingerSolOn`. -/
theorem isSchrodingerSolOn_def (V : ℝ → ℝ) (lam : ℂ) (u u' : ℝ → ℂ) (S : Set ℝ) :
    IsSchrodingerSolOn V lam u u' S =
      (ContinuousOn u' S ∧ (∀ x ∈ S, HasDerivWithinAt u (u' x) S x) ∧
        (∀ a ∈ S, ∀ b ∈ S, a ≤ b →
          IntervalIntegrable (fun t : ℝ ↦ ((V t : ℂ) - lam) * u t) volume a b ∧
            u' b - u' a = ∫ t in a..b, ((V t : ℂ) - lam) * u t)) := by rfl

@[grind =]
theorem isSchrodingerSolOn_iff (V : ℝ → ℝ) (lam : ℂ) (u u' : ℝ → ℂ) (S : Set ℝ) :
    IsSchrodingerSolOn V lam u u' S ↔
      ContinuousOn u' S ∧ (∀ x ∈ S, HasDerivWithinAt u (u' x) S x) ∧
        (∀ a ∈ S, ∀ b ∈ S, a ≤ b →
          IntervalIntegrable (fun t : ℝ ↦ ((V t : ℂ) - lam) * u t) volume a b ∧
            u' b - u' a = ∫ t in a..b, ((V t : ℂ) - lam) * u t) := by
  rw [isSchrodingerSolOn_def]

namespace IsSchrodingerSolOn
variable {V : ℝ → ℝ} {lam : ℂ} {u u' v v' : ℝ → ℂ} {S T : Set ℝ}

/-- Continuity of `u'` on `S`. -/
theorem continuousOn_deriv (h : IsSchrodingerSolOn V lam u u' S) : ContinuousOn u' S := h.1

/-- Pointwise derivative `HasDerivWithinAt u (u' x) S x` for `x ∈ S`. -/
theorem hasDerivWithinAt (h : IsSchrodingerSolOn V lam u u' S) {x : ℝ} (hx : x ∈ S) :
    HasDerivWithinAt u (u' x) S x := h.2.1 x hx

/-- Interior derivative `HasDerivAt u (u' x) x` when `S ∈ 𝓝 x`. -/
theorem hasDerivAt_of_mem_nhds (h : IsSchrodingerSolOn V lam u u' S) {x : ℝ} (hxS : S ∈ 𝓝 x) :
    HasDerivAt u (u' x) x := (h.hasDerivWithinAt (mem_of_mem_nhds hxS)).hasDerivAt hxS

/-- Global derivative `HasDerivAt u (u' x) x` on `Set.univ`. -/
theorem hasDerivAt (h : IsSchrodingerSolOn V lam u u' Set.univ) (x : ℝ) :
    HasDerivAt u (u' x) x := h.hasDerivAt_of_mem_nhds Filter.univ_mem

/-- Continuity of `u` on `S`. -/
theorem continuousOn (h : IsSchrodingerSolOn V lam u u' S) : ContinuousOn u S :=
  fun _ hx ↦ (h.hasDerivWithinAt hx).continuousWithinAt

/-- Global continuity of `u` on `Set.univ`. -/
theorem continuous (h : IsSchrodingerSolOn V lam u u' Set.univ) : Continuous u :=
  continuousOn_univ.mp h.continuousOn

/-- Global continuity of `u'` on `Set.univ`. -/
theorem continuous_deriv (h : IsSchrodingerSolOn V lam u u' Set.univ) : Continuous u' :=
  continuousOn_univ.mp h.continuousOn_deriv

/-- Interval integrability of `((V t : ℂ) - lam) * u t` on `a..b` for `a, b ∈ S` with `a ≤ b`. -/
theorem intervalIntegrable_of_le (h : IsSchrodingerSolOn V lam u u' S)
    {a b : ℝ} (ha : a ∈ S) (hb : b ∈ S) (hab : a ≤ b) :
    IntervalIntegrable (fun t : ℝ ↦ ((V t : ℂ) - lam) * u t) volume a b := (h.2.2 a ha b hb hab).1

/-- Integral evolution `u' b - u' a = ∫ t in a..b, ((V t : ℂ) - lam) * u t` for `a ≤ b` in `S`. -/
theorem deriv_sub_eq_integral_of_le (h : IsSchrodingerSolOn V lam u u' S)
    {a b : ℝ} (ha : a ∈ S) (hb : b ∈ S) (hab : a ≤ b) :
    u' b - u' a = ∫ t in a..b, ((V t : ℂ) - lam) * u t := (h.2.2 a ha b hb hab).2

/-- Oriented interval integrability of `((V t : ℂ) - lam) * u t` on `a..b` for any `a, b ∈ S`. -/
theorem intervalIntegrable (h : IsSchrodingerSolOn V lam u u' S)
    {a b : ℝ} (ha : a ∈ S) (hb : b ∈ S) :
    IntervalIntegrable (fun t : ℝ ↦ ((V t : ℂ) - lam) * u t) volume a b :=
  (le_total a b).elim (h.intervalIntegrable_of_le ha hb) fun hba ↦
    (h.intervalIntegrable_of_le hb ha hba).symm

/-- Oriented integral identity `u' b - u' a = ∫ t in a..b, ((V t : ℂ) - lam) * u t` for `a, b ∈ S`.
-/
theorem deriv_sub_eq_integral (h : IsSchrodingerSolOn V lam u u' S)
    {a b : ℝ} (ha : a ∈ S) (hb : b ∈ S) :
    u' b - u' a = ∫ t in a..b, ((V t : ℂ) - lam) * u t := by
  rcases le_total a b with hab | hba
  · exact h.deriv_sub_eq_integral_of_le ha hb hab
  · rw [intervalIntegral.integral_symm, ← h.deriv_sub_eq_integral_of_le hb ha hba]; ring

/-- Fundamental theorem of calculus `u b - u a = ∫ t in a..b, u' t` whenever `uIcc a b ⊆ S`. -/
theorem sub_eq_integral_deriv (h : IsSchrodingerSolOn V lam u u' S)
    {a b : ℝ} (hS : uIcc a b ⊆ S) : u b - u a = ∫ t in a..b, u' t := by
  refine (intervalIntegral.integral_eq_sub_of_hasDeriv_right (h.continuousOn.mono hS)
    (fun t ht ↦ ?_) (h.continuousOn_deriv.mono hS).intervalIntegrable).symm
  exact (h.hasDerivAt_of_mem_nhds (Filter.mem_of_superset (Ioo_mem_nhds ht.1 ht.2)
    (Ioo_subset_Icc_self.trans hS))).hasDerivWithinAt

/-- Restriction of `IsSchrodingerSolOn` to `T ⊆ S`. -/
theorem mono (h : IsSchrodingerSolOn V lam u u' S) (hTS : T ⊆ S) :
    IsSchrodingerSolOn V lam u u' T :=
  ⟨h.continuousOn_deriv.mono hTS, fun _ hx ↦ (h.hasDerivWithinAt (hTS hx)).mono hTS,
    fun _ ha _ hb hab ↦ ⟨h.intervalIntegrable_of_le (hTS ha) (hTS hb) hab,
      h.deriv_sub_eq_integral_of_le (hTS ha) (hTS hb) hab⟩⟩

/-- The zero pair `(0, 0)` solves `-u'' + V u = lam * u` on any `S`. -/
@[simp]
theorem zero (V : ℝ → ℝ) (lam : ℂ) (S : Set ℝ) : IsSchrodingerSolOn V lam 0 0 S :=
  ⟨continuousOn_const, fun x _ ↦ hasDerivWithinAt_const x S (0 : ℂ),
    fun _ _ _ _ _ ↦ ⟨by simp, by simp⟩⟩

/-- Negation stability of `IsSchrodingerSolOn`. -/
theorem neg (h : IsSchrodingerSolOn V lam u u' S) :
    IsSchrodingerSolOn V lam (fun x ↦ -u x) (fun x ↦ -u' x) S := by
  refine ⟨h.continuousOn_deriv.neg, fun _ hx ↦ (h.hasDerivWithinAt hx).neg, fun a ha b hb hab ↦ ?_⟩
  have hfun : (fun t : ℝ ↦ ((V t : ℂ) - lam) * -u t) = fun t ↦ -(((V t : ℂ) - lam) * u t) :=
    funext fun _ ↦ by ring
  rw [hfun]; refine ⟨(h.intervalIntegrable_of_le ha hb hab).neg, ?_⟩
  rw [intervalIntegral.integral_neg, ← h.deriv_sub_eq_integral_of_le ha hb hab]; ring

/-- Scalar multiplication stability of `IsSchrodingerSolOn`. -/
theorem const_mul (h : IsSchrodingerSolOn V lam u u' S) (c : ℂ) :
    IsSchrodingerSolOn V lam (fun x ↦ c * u x) (fun x ↦ c * u' x) S := by
  refine ⟨continuousOn_const.mul h.continuousOn_deriv,
    fun _ hx ↦ (h.hasDerivWithinAt hx).const_mul c, fun a ha b hb hab ↦ ?_⟩
  have hfun : (fun t : ℝ ↦ ((V t : ℂ) - lam) * (c * u t)) =
      fun t ↦ c * (((V t : ℂ) - lam) * u t) := funext fun _ ↦ by ring
  rw [hfun]; refine ⟨(h.intervalIntegrable_of_le ha hb hab).const_mul c, ?_⟩
  rw [intervalIntegral.integral_const_mul, ← h.deriv_sub_eq_integral_of_le ha hb hab]; ring

/-- Addition stability of `IsSchrodingerSolOn`. -/
theorem add (hu : IsSchrodingerSolOn V lam u u' S) (hv : IsSchrodingerSolOn V lam v v' S) :
    IsSchrodingerSolOn V lam (fun x ↦ u x + v x) (fun x ↦ u' x + v' x) S := by
  refine ⟨hu.continuousOn_deriv.add hv.continuousOn_deriv,
    fun _ hx ↦ (hu.hasDerivWithinAt hx).add (hv.hasDerivWithinAt hx), fun a ha b hb hab ↦ ?_⟩
  have hfun : (fun t : ℝ ↦ ((V t : ℂ) - lam) * (u t + v t)) =
      fun t ↦ ((V t : ℂ) - lam) * u t + ((V t : ℂ) - lam) * v t := funext fun _ ↦ by ring
  rw [hfun]
  have hiu := hu.intervalIntegrable_of_le ha hb hab
  have hiv := hv.intervalIntegrable_of_le ha hb hab
  refine ⟨hiu.add hiv, ?_⟩
  rw [intervalIntegral.integral_add hiu hiv,
    ← hu.deriv_sub_eq_integral_of_le ha hb hab, ← hv.deriv_sub_eq_integral_of_le ha hb hab]; ring

/-- Subtraction stability of `IsSchrodingerSolOn`. -/
theorem sub (hu : IsSchrodingerSolOn V lam u u' S) (hv : IsSchrodingerSolOn V lam v v' S) :
    IsSchrodingerSolOn V lam (fun x ↦ u x - v x) (fun x ↦ u' x - v' x) S := by
  simpa only [sub_eq_add_neg] using hu.add hv.neg

/-- **Schwarz conjugation stability**: conjugating `(u, u')` yields a Carathéodory solution for
`starRingEnd ℂ lam`. -/
theorem conj (h : IsSchrodingerSolOn V lam u u' S) :
    IsSchrodingerSolOn V (starRingEnd ℂ lam)
      (fun x ↦ starRingEnd ℂ (u x)) (fun x ↦ starRingEnd ℂ (u' x)) S := by
  let L : ℂ →L[ℝ] ℂ := Complex.conjCLE.toContinuousLinearMap
  have hL : ∀ z : ℂ, L z = starRingEnd ℂ z := fun _ ↦ rfl
  refine ⟨Complex.continuous_conj.comp_continuousOn h.continuousOn_deriv,
    fun x hx ↦ L.hasFDerivAt.comp_hasDerivWithinAt x (h.hasDerivWithinAt hx),
    fun a ha b hb hab ↦ ?_⟩
  have hfun : (fun t : ℝ ↦ ((V t : ℂ) - starRingEnd ℂ lam) * starRingEnd ℂ (u t)) =
      fun t ↦ L (((V t : ℂ) - lam) * u t) := funext fun _ ↦ by simp [hL]
  rw [hfun]
  have hi := h.intervalIntegrable_of_le ha hb hab
  refine ⟨by rw [intervalIntegrable_iff] at hi ⊢; exact L.integrable_comp hi, ?_⟩
  change L (u' b) - L (u' a) = _
  rw [← map_sub, h.deriv_sub_eq_integral_of_le ha hb hab, L.intervalIntegral_comp_comm hi]

/-- **Spatial reflection symmetry** around `x₀ : ℝ`: `v y = u (2 * x₀ - y)`,
`v' y = -u' (2 * x₀ - y)` solves `-v'' + V(2 * x₀ - ·) v = lam * v` on `(2 * x₀ - ·) ⁻¹' S`. -/
theorem reflect (h : IsSchrodingerSolOn V lam u u' S) (x₀ : ℝ) :
    IsSchrodingerSolOn (fun y ↦ V (2 * x₀ - y)) lam
      (fun y ↦ u (2 * x₀ - y)) (fun y ↦ -u' (2 * x₀ - y)) ((fun y ↦ 2 * x₀ - y) ⁻¹' S) := by
  let r : ℝ → ℝ := fun y ↦ 2 * x₀ - y
  refine ⟨(h.continuousOn_deriv.comp (continuous_const.sub continuous_id).continuousOn
    (mapsTo_preimage r S)).neg, fun y hy ↦ ?_, fun a ha b hb hab ↦ ?_⟩
  · have hr_d : HasDerivWithinAt r (-1) (r ⁻¹' S) y :=
      ((hasDerivWithinAt_const y (r ⁻¹' S) (2 * x₀)).sub
        (hasDerivWithinAt_id y (r ⁻¹' S))).congr_deriv (by ring)
    exact ((h.hasDerivWithinAt hy).scomp y hr_d (mapsTo_preimage r S)).congr_deriv (by simp)
  · have hba : 2 * x₀ - b ≤ 2 * x₀ - a := by linarith
    have hi := (h.intervalIntegrable_of_le hb ha hba).symm.comp_sub_left (2 * x₀)
    refine ⟨by simpa only [r, sub_sub_cancel] using hi, ?_⟩
    rw [intervalIntegral.integral_comp_sub_left (fun t : ℝ ↦ ((V t : ℂ) - lam) * u t) (2 * x₀),
      ← h.deriv_sub_eq_integral_of_le hb ha hba]; ring

/-- Shifting `V` and `lam` by a real constant `c : ℝ` preserves `IsSchrodingerSolOn`. -/
theorem shift_potential (h : IsSchrodingerSolOn V lam u u' S) (c : ℝ) :
    IsSchrodingerSolOn (fun x ↦ V x + c) (lam + c) u u' S := by
  have hsub : ∀ t : ℝ, (((V t + c : ℝ) : ℂ) - (lam + c)) = (V t : ℂ) - lam := fun _ ↦ by
    push_cast; ring
  simpa only [isSchrodingerSolOn_iff, hsub] using h

/-- **Classical-to-Carathéodory bridge** on an order-connected set `S` with continuous `V`. -/
theorem of_hasDerivWithinAt (hS : S.OrdConnected) (hV : ContinuousOn V S)
    (hu : ∀ x ∈ S, HasDerivWithinAt u (u' x) S x)
    (hu' : ∀ x ∈ S, HasDerivWithinAt u' (((V x : ℂ) - lam) * u x) S x) :
    IsSchrodingerSolOn V lam u u' S := by
  have hu'_c : ContinuousOn u' S := fun _ hx ↦ (hu' _ hx).continuousWithinAt
  have hg_c : ContinuousOn (fun t : ℝ ↦ ((V t : ℂ) - lam) * u t) S :=
    ((Complex.continuous_ofReal.comp_continuousOn hV).sub continuousOn_const).mul
      fun _ hx ↦ (hu _ hx).continuousWithinAt
  refine ⟨hu'_c, hu, fun a ha b hb hab ↦ ?_⟩
  have hIcc : Icc a b ⊆ S := hS.out ha hb
  have hgi : IntervalIntegrable (fun t : ℝ ↦ ((V t : ℂ) - lam) * u t) volume a b :=
    (hg_c.mono (uIcc_of_le hab ▸ hIcc)).intervalIntegrable
  refine ⟨hgi, (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab (hu'_c.mono hIcc)
    (fun t ht ↦ ?_) hgi).symm⟩
  exact (hu' t (hIcc (Ioo_subset_Icc_self ht))).hasDerivAt
    (Filter.mem_of_superset (Ioo_mem_nhds ht.1 ht.2) (Ioo_subset_Icc_self.trans hIcc))

/-- **Global classical-to-Carathéodory bridge** on `Set.univ` for continuous `V : ℝ → ℝ`. -/
theorem of_hasDerivAt (hV : Continuous V) (hu : ∀ x, HasDerivAt u (u' x) x)
    (hu' : ∀ x, HasDerivAt u' (((V x : ℂ) - lam) * u x) x) :
    IsSchrodingerSolOn V lam u u' Set.univ :=
  of_hasDerivWithinAt ordConnected_univ hV.continuousOn
    (fun x _ ↦ (hu x).hasDerivWithinAt) (fun x _ ↦ (hu' x).hasDerivWithinAt)

end IsSchrodingerSolOn
end SolPredicate

/-! ### 2. Wronskian Constancy and Green's Identity -/

section WronskianAndGreen
variable {V : ℝ → ℝ} {lam lam₁ lam₂ : ℂ} {u u' v v' : ℝ → ℂ} {S : Set ℝ} {a b : ℝ}

private lemma ac_and_ae_deriv_of_isSchrodingerSolOn
    (hu : IsSchrodingerSolOn V lam u u' S) (hab : a ≤ b) (hS : Icc a b ⊆ S) :
    AbsolutelyContinuousOnInterval u a b ∧ AbsolutelyContinuousOnInterval u' a b ∧
      (∀ᵐ t, t ∈ uIoc a b → HasDerivAt u (u' t) t) ∧
      (∀ᵐ t, t ∈ uIoc a b → HasDerivAt u' (((V t : ℂ) - lam) * u t) t) := by
  have huIcc : uIcc a b ⊆ S := uIcc_of_le hab ▸ hS
  have hu_d : ∀ t ∈ Ioo a b, HasDerivAt u (u' t) t := fun t ht ↦
    hu.hasDerivAt_of_mem_nhds
      (Filter.mem_of_superset (Ioo_mem_nhds ht.1 ht.2) (Ioo_subset_Icc_self.trans hS))
  have hu_ac := ContinuousOn.absolutelyContinuousOnInterval_of_hasDerivAt_off_countable (s := ∅)
    (hu.continuousOn.mono huIcc) countable_empty
    (fun t ht ↦ hu_d t (by simpa [min_eq_left hab, max_eq_right hab] using ht.1))
    (hu.continuousOn_deriv.mono huIcc).intervalIntegrable
  have hg_int : IntegrableOn (fun t : ℝ ↦ ((V t : ℂ) - lam) * u t) (Icc a b) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mp
      (hu.intervalIntegrable_of_le (hS (left_mem_Icc.mpr hab)) (hS (right_mem_Icc.mpr hab)) hab)
  obtain ⟨hu'_ac, hu'_ae⟩ :=
    (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral hab
      hg_int).mpr fun t ht ↦ eq_add_of_sub_eq'
        (hu.deriv_sub_eq_integral_of_le (hS (left_mem_Icc.mpr hab)) (hS ht) ht.1)
  have hne_b : ∀ᵐ t : ℝ, t ≠ b := by simp [ae_iff, measure_singleton]
  refine ⟨hu_ac, hu'_ac, ?_, ?_⟩
  · filter_upwards [hne_b] with t htb ht
    rw [uIoc_of_le hab] at ht; exact hu_d t ⟨ht.1, ht.2.lt_of_ne htb⟩
  · filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hu'_ae] with t ht hmem
    exact ht (uIcc_of_le hab ▸ uIoc_subset_uIcc hmem)

/-- **Two-parameter Lagrange–Green Wronskian identity** on `Icc a b ⊆ S` (`a ≤ b`). -/
theorem scalarWronskian_sub_eq_integral_of_le
    (hu : IsSchrodingerSolOn V lam₁ u u' S) (hv : IsSchrodingerSolOn V lam₂ v v' S)
    (hab : a ≤ b) (hS : Icc a b ⊆ S) :
    TauCeti.scalarWronskian u u' v v' b - TauCeti.scalarWronskian u u' v v' a =
      (lam₁ - lam₂) * ∫ t in a..b, u t * v t := by
  obtain ⟨hu_ac, hu'_ac, hu_d, hu'_d⟩ := ac_and_ae_deriv_of_isSchrodingerSolOn hu hab hS
  obtain ⟨hv_ac, hv'_ac, hv_d, hv'_d⟩ := ac_and_ae_deriv_of_isSchrodingerSolOn hv hab hS
  have hibp₁ := hu_ac.integral_mul_deriv_eq_deriv_mul_of_ae_hasDerivAt hv'_ac hu_d hv'_d
  have hibp₂ := hu'_ac.integral_mul_deriv_eq_deriv_mul_of_ae_hasDerivAt hv_ac hu'_d hv_d
  have hi₁ := (hv.intervalIntegrable_of_le (hS (left_mem_Icc.mpr hab)) (hS (right_mem_Icc.mpr hab))
    hab).continuousOn_mul (hu.continuousOn.mono (uIcc_of_le hab ▸ hS))
  have hi₂ := (hu.intervalIntegrable_of_le (hS (left_mem_Icc.mpr hab)) (hS (right_mem_Icc.mpr hab))
    hab).mul_continuousOn (hv.continuousOn.mono (uIcc_of_le hab ▸ hS))
  have hsub := intervalIntegral.integral_sub hi₁ hi₂
  have halg : (fun t ↦ u t * (((V t : ℂ) - lam₂) * v t) - (((V t : ℂ) - lam₁) * u t) * v t) =
      fun t ↦ (lam₁ - lam₂) * (u t * v t) := funext fun _ ↦ by ring
  rw [halg, intervalIntegral.integral_const_mul] at hsub
  simp only [TauCeti.scalarWronskian_apply]
  linear_combination -hibp₁ + hibp₂ - hsub

/-- **Oriented two-parameter Lagrange–Green Wronskian identity** whenever `uIcc a b ⊆ S`. -/
theorem scalarWronskian_sub_eq_integral
    (hu : IsSchrodingerSolOn V lam₁ u u' S) (hv : IsSchrodingerSolOn V lam₂ v v' S)
    (hS : uIcc a b ⊆ S) :
    TauCeti.scalarWronskian u u' v v' b - TauCeti.scalarWronskian u u' v v' a =
      (lam₁ - lam₂) * ∫ t in a..b, u t * v t := by
  rcases le_total a b with hab | hba
  · exact scalarWronskian_sub_eq_integral_of_le hu hv hab (uIcc_of_le hab ▸ hS)
  · rw [intervalIntegral.integral_symm, mul_neg,
      ← scalarWronskian_sub_eq_integral_of_le hu hv hba (uIcc_of_ge hba ▸ hS)]; ring

/-- **Wronskian constancy** for two Carathéodory solutions on `Icc a b ⊆ S` (`a ≤ b`). -/
theorem scalarWronskian_eq_of_isSchrodingerSolOn
    (hu : IsSchrodingerSolOn V lam u u' S) (hv : IsSchrodingerSolOn V lam v v' S)
    (hab : a ≤ b) (hS : Icc a b ⊆ S) :
    TauCeti.scalarWronskian u u' v v' a = TauCeti.scalarWronskian u u' v v' b := by
  have h := scalarWronskian_sub_eq_integral_of_le hu hv hab hS
  rw [sub_self, zero_mul, sub_eq_zero] at h; exact h.symm

/-- **Unoriented Wronskian constancy** whenever `uIcc a b ⊆ S`. -/
theorem scalarWronskian_eq_of_isSchrodingerSolOn_uIcc
    (hu : IsSchrodingerSolOn V lam u u' S) (hv : IsSchrodingerSolOn V lam v v' S)
    (hS : uIcc a b ⊆ S) :
    TauCeti.scalarWronskian u u' v v' a = TauCeti.scalarWronskian u u' v v' b := by
  have h := scalarWronskian_sub_eq_integral hu hv hS
  rw [sub_self, zero_mul, sub_eq_zero] at h; exact h.symm

/-- **Full complex Green's identity** on `Icc a b ⊆ S` (`a ≤ b`). -/
theorem conj_mul_deriv_sub
    (hu : IsSchrodingerSolOn V lam u u' S) (hab : a ≤ b) (hS : Icc a b ⊆ S) :
    starRingEnd ℂ (u b) * u' b - starRingEnd ℂ (u a) * u' a =
      (∫ t in a..b, (‖u' t‖ : ℂ) ^ 2) +
        ∫ t in a..b, ((V t : ℂ) - lam) * (‖u t‖ : ℂ) ^ 2 := by
  obtain ⟨huc_ac, _, huc_d, _⟩ := ac_and_ae_deriv_of_isSchrodingerSolOn hu.conj hab hS
  obtain ⟨_, hu'_ac, _, hu'_d⟩ := ac_and_ae_deriv_of_isSchrodingerSolOn hu hab hS
  have hibp := huc_ac.integral_mul_deriv_eq_deriv_mul_of_ae_hasDerivAt hu'_ac huc_d hu'_d
  have h1 : (fun t ↦ starRingEnd ℂ (u' t) * u' t) = fun t ↦ (‖u' t‖ : ℂ) ^ 2 :=
    funext fun t ↦ Complex.conj_mul' (u' t)
  have h2 : (fun t ↦ starRingEnd ℂ (u t) * (((V t : ℂ) - lam) * u t)) =
      fun t ↦ ((V t : ℂ) - lam) * (‖u t‖ : ℂ) ^ 2 := funext fun t ↦ by
    rw [show starRingEnd ℂ (u t) * (((V t : ℂ) - lam) * u t) =
      ((V t : ℂ) - lam) * (starRingEnd ℂ (u t) * u t) by ring, Complex.conj_mul']
  rw [h1, h2] at hibp; linear_combination -hibp

/-- **Imaginary-part Green's identity** on `Icc a b ⊆ S` (`a ≤ b`):
`(conj (u b) * u' b).im - (conj (u a) * u' a).im = -lam.im * ∫ t in a..b, ‖u t‖ ^ 2`. -/
theorem im_conj_mul_deriv_sub
    (hu : IsSchrodingerSolOn V lam u u' S) (hab : a ≤ b) (hS : Icc a b ⊆ S) :
    (starRingEnd ℂ (u b) * u' b).im - (starRingEnd ℂ (u a) * u' a).im =
      -lam.im * ∫ t in a..b, ‖u t‖ ^ 2 := by
  have hW_im := congrArg Complex.im (scalarWronskian_sub_eq_integral_of_le hu.conj hu hab hS)
  have hi_real : IntervalIntegrable (fun t ↦ ‖u t‖ ^ 2) volume a b :=
    ((continuous_norm.pow 2).comp_continuousOn
      (hu.continuousOn.mono (uIcc_of_le hab ▸ hS))).intervalIntegrable
  have hprod : (fun t ↦ starRingEnd ℂ (u t) * u t) = fun t ↦ Complex.ofRealCLM (‖u t‖ ^ 2) := by
    ext t; rw [Complex.conj_mul', Complex.ofRealCLM_apply]; push_cast; rfl
  have hcomm : (∫ t in a..b, Complex.ofRealCLM (‖u t‖ ^ 2)) =
      Complex.ofRealCLM (∫ t in a..b, ‖u t‖ ^ 2) :=
    Complex.ofRealCLM.intervalIntegral_comp_comm hi_real
  rw [hprod, hcomm] at hW_im
  simp only [TauCeti.scalarWronskian_apply, Complex.ofRealCLM_apply, Complex.sub_im,
    Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]
    at hW_im ⊢
  linarith

/-- **Unoriented imaginary-part Green's identity** whenever `uIcc a b ⊆ S`. -/
theorem im_conj_mul_deriv_sub_uIcc
    (hu : IsSchrodingerSolOn V lam u u' S) (hS : uIcc a b ⊆ S) :
    (starRingEnd ℂ (u b) * u' b).im - (starRingEnd ℂ (u a) * u' a).im =
      -lam.im * ∫ t in a..b, ‖u t‖ ^ 2 := by
  rcases le_total a b with hab | hba
  · exact im_conj_mul_deriv_sub hu hab (uIcc_of_le hab ▸ hS)
  · rw [intervalIntegral.integral_symm, mul_neg,
      ← im_conj_mul_deriv_sub hu hba (uIcc_of_ge hba ▸ hS)]; ring

end WronskianAndGreen

/-! ### 3. Companion Operator and Canonical Fundamental Solutions -/

section FundamentalDefs

private noncomputable def companionCLM (q : ℂ) : (ℂ × ℂ) →L[ℝ] (ℂ × ℂ) :=
  (ContinuousLinearMap.snd ℝ ℂ ℂ).prod
    ((ContinuousLinearMap.mul ℝ ℂ q).comp (ContinuousLinearMap.fst ℝ ℂ ℂ))

private lemma continuous_companionCLM : Continuous companionCLM := by
  let E₁ : (ℂ × ℂ) →L[ℝ] (ℂ × ℂ) := (ContinuousLinearMap.snd ℝ ℂ ℂ).prod 0
  let L₂ : ℂ →ₗ[ℝ] ((ℂ × ℂ) →L[ℝ] (ℂ × ℂ)) :=
    { toFun := fun q ↦ (0 : (ℂ × ℂ) →L[ℝ] ℂ).prod
        ((ContinuousLinearMap.mul ℝ ℂ q).comp (ContinuousLinearMap.fst ℝ ℂ ℂ))
      map_add' := fun _ _ ↦ ContinuousLinearMap.ext fun z ↦ Prod.ext (by simp) (add_mul _ _ z.1)
      map_smul' := fun _ _ ↦ ContinuousLinearMap.ext fun _ ↦
        Prod.ext (by simp) (by simp [Algebra.smul_def, mul_assoc]) }
  have heq : companionCLM = fun q ↦ E₁ + L₂ q :=
    funext fun _ ↦ ContinuousLinearMap.ext fun _ ↦ Prod.ext (by simp [companionCLM, E₁, L₂])
      (by simp [companionCLM, E₁, L₂])
  rw [heq]; exact continuous_const.add L₂.continuous_of_finiteDimensional

/-- The first-order real-linear **Schrödinger companion generator** on `ℂ × ℂ`, mapping `(u, u')`
to `(u', ((V x : ℂ) - lam) * u)` at `x : ℝ`. -/
noncomputable def schrodingerGenerator (V : ℝ → ℝ) (lam : ℂ) (x : ℝ) : (ℂ × ℂ) →L[ℝ] (ℂ × ℂ) :=
  companionCLM ((V x : ℂ) - lam)

/-- Definitional unfolding of `TitchmarshWeyl.schrodingerGenerator`. -/
theorem schrodingerGenerator_def (V : ℝ → ℝ) (lam : ℂ) (x : ℝ) :
    schrodingerGenerator V lam x =
      (ContinuousLinearMap.snd ℝ ℂ ℂ).prod
        ((ContinuousLinearMap.mul ℝ ℂ ((V x : ℂ) - lam)).comp
          (ContinuousLinearMap.fst ℝ ℂ ℂ)) := by rfl

@[simp, grind =]
theorem schrodingerGenerator_apply (V : ℝ → ℝ) (lam : ℂ) (x : ℝ) (z : ℂ × ℂ) :
    schrodingerGenerator V lam x z = (z.2, ((V x : ℂ) - lam) * z.1) := by rfl

/-- Pointwise operator-norm bound `‖schrodingerGenerator V lam x‖ ≤ 1 + |V x| + ‖lam‖` on `ℂ × ℂ`.
-/
theorem norm_schrodingerGenerator_le (V : ℝ → ℝ) (lam : ℂ) (x : ℝ) :
    ‖schrodingerGenerator V lam x‖ ≤ 1 + |V x| + ‖lam‖ := by
  have hpos : 0 ≤ 1 + |V x| + ‖lam‖ := by positivity
  refine ContinuousLinearMap.opNorm_le_bound _ hpos fun z ↦ ?_
  rw [schrodingerGenerator_apply, Prod.norm_def, max_le_iff]
  exact ⟨(one_mul ‖z.2‖).symm.trans_le (mul_le_mul (by linarith [abs_nonneg (V x), norm_nonneg lam])
      (norm_snd_le z) (norm_nonneg _) hpos),
    (norm_mul _ _).trans_le <| (mul_le_mul_of_nonneg_right
      ((norm_sub_le _ _).trans_eq (by rw [Complex.norm_real, Real.norm_eq_abs]))
      (norm_nonneg _)).trans (mul_le_mul (by linarith) (norm_fst_le z) (norm_nonneg _) hpos)⟩

private noncomputable def propTraj (V : ℝ → ℝ) (x₀ : ℝ) (lam : ℂ) (w₀ : ℂ × ℂ) (x : ℝ) : ℂ × ℂ :=
  ODE.l1LinearPropagator (schrodingerGenerator V lam) x x₀ w₀

@[simp]
private lemma propTraj_self (V : ℝ → ℝ) (x₀ : ℝ) (lam : ℂ) (w₀ : ℂ × ℂ) :
    propTraj V x₀ lam w₀ x₀ = w₀ := by simp [propTraj]

/-- The canonical cosine-like **fundamental solution** `θ(x; x₀, lam)` of `-u'' + V u = lam * u`
with `θ(x₀) = 1` and `θ'(x₀) = 0`. -/
noncomputable def thetaSol (V : ℝ → ℝ) (x₀ : ℝ) (lam : ℂ) (x : ℝ) : ℂ :=
  (ODE.l1LinearPropagator (schrodingerGenerator V lam) x x₀ (1, 0)).1

/-- The spatial derivative `θ'(x; x₀, lam)` of `thetaSol`. -/
noncomputable def thetaDeriv (V : ℝ → ℝ) (x₀ : ℝ) (lam : ℂ) (x : ℝ) : ℂ :=
  (ODE.l1LinearPropagator (schrodingerGenerator V lam) x x₀ (1, 0)).2

/-- The canonical sine-like **fundamental solution** `φ(x; x₀, lam)` of `-u'' + V u = lam * u`
with `φ(x₀) = 0` and `φ'(x₀) = 1`. -/
noncomputable def phiSol (V : ℝ → ℝ) (x₀ : ℝ) (lam : ℂ) (x : ℝ) : ℂ :=
  (ODE.l1LinearPropagator (schrodingerGenerator V lam) x x₀ (0, 1)).1

/-- The spatial derivative `φ'(x; x₀, lam)` of `phiSol`. -/
noncomputable def phiDeriv (V : ℝ → ℝ) (x₀ : ℝ) (lam : ℂ) (x : ℝ) : ℂ :=
  (ODE.l1LinearPropagator (schrodingerGenerator V lam) x x₀ (0, 1)).2

/-- Definitional formula for `TitchmarshWeyl.thetaSol`. -/
theorem thetaSol_def (V : ℝ → ℝ) (x₀ : ℝ) (lam : ℂ) (x : ℝ) :
    thetaSol V x₀ lam x = (ODE.l1LinearPropagator (schrodingerGenerator V lam) x x₀ (1, 0)).1 := by
  rfl

/-- Definitional formula for `TitchmarshWeyl.thetaDeriv`. -/
theorem thetaDeriv_def (V : ℝ → ℝ) (x₀ : ℝ) (lam : ℂ) (x : ℝ) :
    thetaDeriv V x₀ lam x =
      (ODE.l1LinearPropagator (schrodingerGenerator V lam) x x₀ (1, 0)).2 := by rfl

/-- Definitional formula for `TitchmarshWeyl.phiSol`. -/
theorem phiSol_def (V : ℝ → ℝ) (x₀ : ℝ) (lam : ℂ) (x : ℝ) :
    phiSol V x₀ lam x = (ODE.l1LinearPropagator (schrodingerGenerator V lam) x x₀ (0, 1)).1 := by
  rfl

/-- Definitional formula for `TitchmarshWeyl.phiDeriv`. -/
theorem phiDeriv_def (V : ℝ → ℝ) (x₀ : ℝ) (lam : ℂ) (x : ℝ) :
    phiDeriv V x₀ lam x = (ODE.l1LinearPropagator (schrodingerGenerator V lam) x x₀ (0, 1)).2 := by
  rfl

@[simp, grind =]
theorem thetaSol_self (V : ℝ → ℝ) (x₀ : ℝ) (lam : ℂ) : thetaSol V x₀ lam x₀ = 1 := by
  simp [thetaSol]

@[simp, grind =]
theorem thetaDeriv_self (V : ℝ → ℝ) (x₀ : ℝ) (lam : ℂ) : thetaDeriv V x₀ lam x₀ = 0 := by
  simp [thetaDeriv]

@[simp, grind =]
theorem phiSol_self (V : ℝ → ℝ) (x₀ : ℝ) (lam : ℂ) : phiSol V x₀ lam x₀ = 0 := by
  simp [phiSol]

@[simp, grind =]
theorem phiDeriv_self (V : ℝ → ℝ) (x₀ : ℝ) (lam : ℂ) : phiDeriv V x₀ lam x₀ = 1 := by
  simp [phiDeriv]

/-- **Constant potential-shift invariance** of `schrodingerGenerator`. -/
theorem schrodingerGenerator_add_const (V : ℝ → ℝ) (c : ℝ) (lam : ℂ) :
    schrodingerGenerator (fun x ↦ V x + c) (lam + c) = schrodingerGenerator V lam :=
  funext fun _ ↦ ContinuousLinearMap.ext fun _ ↦ Prod.ext rfl (by simp)

@[simp]
theorem thetaSol_add_const (V : ℝ → ℝ) (c x₀ : ℝ) (lam : ℂ) (x : ℝ) :
    thetaSol (fun y ↦ V y + c) x₀ (lam + c) x = thetaSol V x₀ lam x := by
  simp [thetaSol, schrodingerGenerator_add_const]

@[simp]
theorem thetaDeriv_add_const (V : ℝ → ℝ) (c x₀ : ℝ) (lam : ℂ) (x : ℝ) :
    thetaDeriv (fun y ↦ V y + c) x₀ (lam + c) x = thetaDeriv V x₀ lam x := by
  simp [thetaDeriv, schrodingerGenerator_add_const]

@[simp]
theorem phiSol_add_const (V : ℝ → ℝ) (c x₀ : ℝ) (lam : ℂ) (x : ℝ) :
    phiSol (fun y ↦ V y + c) x₀ (lam + c) x = phiSol V x₀ lam x := by
  simp [phiSol, schrodingerGenerator_add_const]

@[simp]
theorem phiDeriv_add_const (V : ℝ → ℝ) (c x₀ : ℝ) (lam : ℂ) (x : ℝ) :
    phiDeriv (fun y ↦ V y + c) x₀ (lam + c) x = phiDeriv V x₀ lam x := by
  simp [phiDeriv, schrodingerGenerator_add_const]

end FundamentalDefs

section FundamentalProperties
variable {V : ℝ → ℝ}

private lemma schrodingerGenerator_Icc (hV : LocallyIntegrable V volume) (lam : ℂ) (a b : ℝ) :
    AEStronglyMeasurable (schrodingerGenerator V lam) (volume.restrict (Icc a b)) ∧
      IntegrableOn (fun x ↦ ‖schrodingerGenerator V lam x‖) (Icc a b) := by
  have hVK : IntegrableOn V (Icc a b) := hV.integrableOn_isCompact isCompact_Icc
  have hmeas : AEStronglyMeasurable (schrodingerGenerator V lam) (volume.restrict (Icc a b)) :=
    (continuous_companionCLM.comp
      (Complex.continuous_ofReal.sub continuous_const)).comp_aestronglyMeasurable
      hVK.aestronglyMeasurable
  have hdom : IntegrableOn (fun x : ℝ ↦ 1 + |V x| + ‖lam‖) (Icc a b) :=
    ((integrableOn_const (hs := measure_Icc_lt_top.ne)).add hVK.abs).add
      (integrableOn_const (hs := measure_Icc_lt_top.ne))
  refine ⟨hmeas, hdom.mono' hmeas.norm ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Icc] with x _
  rw [Real.norm_eq_abs, abs_norm]; exact norm_schrodingerGenerator_le V lam x

private lemma integrableOn_gen_apply (hV : LocallyIntegrable V volume) (lam : ℂ)
    {z : ℝ → ℂ × ℂ} {a b : ℝ} (hz : ContinuousOn z (Icc a b)) :
    IntegrableOn (fun t ↦ schrodingerGenerator V lam t (z t)) (Icc a b) := by
  have h1 : IntegrableOn (fun t ↦ (z t).2) (Icc a b) :=
    (continuous_snd.comp_continuousOn hz).integrableOn_compact isCompact_Icc
  have hV_c : IntegrableOn (fun t ↦ ((V t : ℂ) - lam)) (Icc a b) :=
    (Complex.ofRealCLM.integrable_comp (hV.integrableOn_isCompact isCompact_Icc)).sub
      (integrableOn_const (hs := measure_Icc_lt_top.ne))
  exact h1.prodMk (hV_c.mul_continuousOn (continuous_fst.comp_continuousOn hz) isCompact_Icc)

private lemma intervalIntegrable_gen_apply (hV : LocallyIntegrable V volume) (lam : ℂ)
    {z : ℝ → ℂ × ℂ} (hz : Continuous z) (a b : ℝ) :
    IntervalIntegrable (fun t ↦ schrodingerGenerator V lam t (z t)) volume a b := by
  rcases le_total a b with hab | hba
  · exact (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
      (integrableOn_gen_apply hV lam hz.continuousOn)
  · exact ((intervalIntegrable_iff_integrableOn_Icc_of_le hba).mpr
      (integrableOn_gen_apply hV lam hz.continuousOn)).symm

private lemma propTraj_integral_Icc (hV : LocallyIntegrable V volume) (x₀ : ℝ) (lam : ℂ)
    (w₀ : ℂ × ℂ) {c d : ℝ} (hcd : c ≤ d) (hx₀ : x₀ ∈ Icc c d) :
    ContinuousOn (propTraj V x₀ lam w₀) (Icc c d) ∧
      ∀ r ∈ Icc c d, propTraj V x₀ lam w₀ r = propTraj V x₀ lam w₀ c +
        ∫ τ in c..r, schrodingerGenerator V lam τ (propTraj V x₀ lam w₀ τ) := by
  obtain ⟨hA_m, hA_n⟩ := schrodingerGenerator_Icc hV lam c d
  let ev : ((ℂ × ℂ) →L[ℝ] (ℂ × ℂ)) →L[ℝ] (ℂ × ℂ) := ContinuousLinearMap.apply ℝ (ℂ × ℂ) w₀
  have hz_ac : AbsolutelyContinuousOnInterval (propTraj V x₀ lam w₀) c d :=
    ev.lipschitzWith.comp_absolutelyContinuousOnInterval
      (ODE.absolutelyContinuousOnInterval_l1LinearPropagator hcd hA_m hA_n hx₀)
  have hz_cont : ContinuousOn (propTraj V x₀ lam w₀) (Icc c d) :=
    uIcc_of_le hcd ▸ hz_ac.continuousOn
  have hz_ae : ∀ᵐ r ∂volume.restrict (Icc c d),
      HasDerivAt (propTraj V x₀ lam w₀)
        (schrodingerGenerator V lam r (propTraj V x₀ lam w₀ r)) r :=
    (ODE.ae_hasDerivAt_l1LinearPropagator hcd hA_m hA_n hx₀).mono fun r hr ↦
      ev.hasFDerivAt.comp_hasDerivAt r hr
  exact ⟨hz_cont, (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
    hcd (integrableOn_gen_apply hV lam hz_cont)).mp ⟨hz_ac, hz_ae⟩⟩

private lemma isSchrodingerSolOn_propTraj (hV : LocallyIntegrable V volume) (x₀ : ℝ) (lam : ℂ)
    (w₀ : ℂ × ℂ) :
    IsSchrodingerSolOn V lam (fun x ↦ (propTraj V x₀ lam w₀ x).1)
      (fun x ↦ (propTraj V x₀ lam w₀ x).2) Set.univ := by
  let z := propTraj V x₀ lam w₀
  have hloc : ∀ x : ℝ, ContinuousAt z x ∧
      ((fun r ↦ (z r).1) =ᶠ[𝓝 x] fun r ↦ (z (min x₀ (x - 1))).1 +
        (∫ τ in min x₀ (x - 1)..r, schrodingerGenerator V lam τ (z τ)).1) := fun x ↦ by
    set c := min x₀ (x - 1); set d := max x₀ (x + 1)
    have hc_lt : c < x := (min_le_right _ _).trans_lt (by linarith)
    have hx_lt : x < d := (by linarith : x < x + 1).trans_le (le_max_right _ _)
    obtain ⟨hz_c, hz_i⟩ := propTraj_integral_Icc hV x₀ lam w₀ (c := c) (d := d)
      ((min_le_left x₀ (x - 1)).trans (le_max_left x₀ (x + 1)))
      ⟨min_le_left _ _, le_max_left _ _⟩
    refine ⟨(hz_c x ⟨hc_lt.le, hx_lt.le⟩).continuousAt (Icc_mem_nhds hc_lt hx_lt), ?_⟩
    filter_upwards [Ioo_mem_nhds hc_lt hx_lt] with r hr
    simpa only [Prod.fst_add] using congrArg Prod.fst (hz_i r (Ioo_subset_Icc_self hr))
  have hz_cont : Continuous z := continuous_iff_continuousAt.mpr fun x ↦ (hloc x).1
  have hu'_cont : Continuous (fun x ↦ (z x).2) := continuous_snd.comp hz_cont
  refine ⟨hu'_cont.continuousOn, fun x _ ↦ ?_, fun a _ b _ hab ↦ ?_⟩
  · have hev : (fun r ↦ (z r).1) =ᶠ[𝓝 x]
        fun r ↦ (z (min x₀ (x - 1))).1 + ∫ τ in min x₀ (x - 1)..r, (z τ).2 := by
      filter_upwards [(hloc x).2] with r hr
      exact hr.trans (congrArg ((z (min x₀ (x - 1))).1 + ·)
        ((ContinuousLinearMap.fst ℝ ℂ ℂ).intervalIntegral_comp_comm
          (intervalIntegrable_gen_apply hV lam hz_cont (min x₀ (x - 1)) r)).symm)
    exact (((hu'_cont.integral_hasStrictDerivAt (min x₀ (x - 1)) x).hasDerivAt.const_add
      _).congr_of_eventuallyEq hev).hasDerivWithinAt
  · set c := min x₀ a; set d := max x₀ b
    have ha_mem : a ∈ Icc c d := ⟨min_le_right _ _, hab.trans (le_max_right _ _)⟩
    have hb_mem : b ∈ Icc c d := ⟨(min_le_right _ _).trans hab, le_max_right _ _⟩
    obtain ⟨_, hz_int⟩ := propTraj_integral_Icc hV x₀ lam w₀ (c := c) (d := d)
      ((min_le_left x₀ a).trans (le_max_left x₀ b)) ⟨min_le_left x₀ a, le_max_left x₀ b⟩
    let sndL := ContinuousLinearMap.snd ℝ ℂ ℂ
    have hi_cd : IntegrableOn (fun τ : ℝ ↦ ((V τ : ℂ) - lam) * (z τ).1) (Icc c d) :=
      sndL.integrable_comp (integrableOn_gen_apply hV lam hz_cont.continuousOn)
    have hi_ab : IntervalIntegrable (fun τ : ℝ ↦ ((V τ : ℂ) - lam) * (z τ).1) volume a b :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
        (hi_cd.mono_set (Icc_subset_Icc ha_mem.1 hb_mem.2))
    have hi_ca : IntervalIntegrable (fun τ : ℝ ↦ ((V τ : ℂ) - lam) * (z τ).1) volume c a :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ha_mem.1).mpr
        (hi_cd.mono_set (Icc_subset_Icc_right ha_mem.2))
    have hza := congrArg sndL (hz_int a ha_mem)
    have hzb := congrArg sndL (hz_int b hb_mem)
    rw [map_add, ← sndL.intervalIntegral_comp_comm
      (intervalIntegrable_gen_apply hV lam hz_cont c a)] at hza
    rw [map_add, ← sndL.intervalIntegral_comp_comm
      (intervalIntegrable_gen_apply hV lam hz_cont c b)] at hzb
    simp only [sndL, ContinuousLinearMap.coe_snd', schrodingerGenerator_apply] at hza hzb
    exact ⟨hi_ab, by linear_combination hzb - hza -
      intervalIntegral.integral_add_adjacent_intervals hi_ca hi_ab⟩

private lemma propTraj_eq_add_integral (hV : LocallyIntegrable V volume) (x₀ : ℝ) (lam : ℂ)
    (w₀ : ℂ × ℂ) :
    Continuous (propTraj V x₀ lam w₀) ∧
      ∀ r : ℝ, propTraj V x₀ lam w₀ r =
        w₀ + ∫ τ in x₀..r, schrodingerGenerator V lam τ (propTraj V x₀ lam w₀ τ) := by
  have hsol := isSchrodingerSolOn_propTraj hV x₀ lam w₀
  have hz_cont : Continuous (propTraj V x₀ lam w₀) := hsol.continuous.prodMk hsol.continuous_deriv
  refine ⟨hz_cont, fun r ↦ ?_⟩
  have hgi := intervalIntegrable_gen_apply hV lam hz_cont x₀ r
  ext
  · have h1 := hsol.sub_eq_integral_deriv (a := x₀) (b := r) (subset_univ _)
    have hfst : (∫ τ in x₀..r, schrodingerGenerator V lam τ (propTraj V x₀ lam w₀ τ)).1 =
        ∫ τ in x₀..r, (propTraj V x₀ lam w₀ τ).2 :=
      ((ContinuousLinearMap.fst ℝ ℂ ℂ).intervalIntegral_comp_comm hgi).symm
    rw [Prod.fst_add, hfst, ← h1, propTraj_self]; ring
  · have h2 := hsol.deriv_sub_eq_integral (mem_univ x₀) (mem_univ r)
    have hsnd : (∫ τ in x₀..r, schrodingerGenerator V lam τ (propTraj V x₀ lam w₀ τ)).2 =
        ∫ τ in x₀..r, ((V τ : ℂ) - lam) * (propTraj V x₀ lam w₀ τ).1 :=
      ((ContinuousLinearMap.snd ℝ ℂ ℂ).intervalIntegral_comp_comm hgi).symm
    rw [Prod.snd_add, hsnd, ← h2, propTraj_self]; ring

/-- **Global Carathéodory solution property of `(thetaSol, thetaDeriv)`** on `Set.univ`. -/
theorem isSchrodingerSolOn_thetaSol (hV : LocallyIntegrable V volume) (x₀ : ℝ) (lam : ℂ) :
    IsSchrodingerSolOn V lam (thetaSol V x₀ lam) (thetaDeriv V x₀ lam) Set.univ :=
  isSchrodingerSolOn_propTraj hV x₀ lam (1, 0)

/-- **Global Carathéodory solution property of `(phiSol, phiDeriv)`** on `Set.univ`. -/
theorem isSchrodingerSolOn_phiSol (hV : LocallyIntegrable V volume) (x₀ : ℝ) (lam : ℂ) :
    IsSchrodingerSolOn V lam (phiSol V x₀ lam) (phiDeriv V x₀ lam) Set.univ :=
  isSchrodingerSolOn_propTraj hV x₀ lam (0, 1)

/-- Pointwise spatial derivative `HasDerivAt (thetaSol V x₀ lam) (thetaDeriv V x₀ lam x) x`. -/
theorem hasDerivAt_thetaSol (hV : LocallyIntegrable V volume) (x₀ : ℝ) (lam : ℂ) (x : ℝ) :
    HasDerivAt (thetaSol V x₀ lam) (thetaDeriv V x₀ lam x) x :=
  (isSchrodingerSolOn_thetaSol hV x₀ lam).hasDerivAt x

/-- Pointwise spatial derivative `HasDerivAt (phiSol V x₀ lam) (phiDeriv V x₀ lam x) x`. -/
theorem hasDerivAt_phiSol (hV : LocallyIntegrable V volume) (x₀ : ℝ) (lam : ℂ) (x : ℝ) :
    HasDerivAt (phiSol V x₀ lam) (phiDeriv V x₀ lam x) x :=
  (isSchrodingerSolOn_phiSol hV x₀ lam).hasDerivAt x

/-- **Unit scalar Wronskian** of `(thetaSol, thetaDeriv)` and `(phiSol, phiDeriv)` on `ℝ`. -/
theorem scalarWronskian_thetaSol_phiSol (hV : LocallyIntegrable V volume) (x₀ : ℝ) (lam : ℂ)
    (x : ℝ) :
    TauCeti.scalarWronskian (thetaSol V x₀ lam) (thetaDeriv V x₀ lam)
      (phiSol V x₀ lam) (phiDeriv V x₀ lam) x = 1 := by
  rw [scalarWronskian_eq_of_isSchrodingerSolOn_uIcc (isSchrodingerSolOn_thetaSol hV x₀ lam)
    (isSchrodingerSolOn_phiSol hV x₀ lam) (subset_univ (uIcc x x₀))]; simp

/-- **Unit Wronskian determinant identity**:
`thetaSol V x₀ lam x * phiDeriv V x₀ lam x - thetaDeriv V x₀ lam x * phiSol V x₀ lam x = 1`. -/
theorem thetaSol_mul_phiDeriv_sub_thetaDeriv_mul_phiSol (hV : LocallyIntegrable V volume)
    (x₀ : ℝ) (lam : ℂ) (x : ℝ) :
    thetaSol V x₀ lam x * phiDeriv V x₀ lam x -
      thetaDeriv V x₀ lam x * phiSol V x₀ lam x = 1 := by
  simpa only [TauCeti.scalarWronskian_apply] using scalarWronskian_thetaSol_phiSol hV x₀ lam x

/-- **Cauchy uniqueness and fundamental basis representation** whenever `uIcc x₀ x ⊆ S`. -/
theorem eq_linear_comb_theta_phi (hV : LocallyIntegrable V volume) {lam : ℂ} {u u' : ℝ → ℂ}
    {S : Set ℝ} (hu : IsSchrodingerSolOn V lam u u' S) {x₀ x : ℝ} (hS : uIcc x₀ x ⊆ S) :
    u x = u x₀ * thetaSol V x₀ lam x + u' x₀ * phiSol V x₀ lam x ∧
      u' x = u x₀ * thetaDeriv V x₀ lam x + u' x₀ * phiDeriv V x₀ lam x := by
  have hθ := (isSchrodingerSolOn_thetaSol hV x₀ lam).mono (subset_univ S)
  have hφ := (isSchrodingerSolOn_phiSol hV x₀ lam).mono (subset_univ S)
  have hW₁ := scalarWronskian_eq_of_isSchrodingerSolOn_uIcc hu hφ hS
  have hW₂ := scalarWronskian_eq_of_isSchrodingerSolOn_uIcc hθ hu hS
  have hdet := thetaSol_mul_phiDeriv_sub_thetaDeriv_mul_phiSol hV x₀ lam x
  simp only [TauCeti.scalarWronskian_apply, thetaSol_self, thetaDeriv_self, phiSol_self,
    phiDeriv_self, mul_one, mul_zero, sub_zero, zero_mul] at hW₁ hW₂
  exact ⟨by linear_combination -u x * hdet - thetaSol V x₀ lam x * hW₁ - phiSol V x₀ lam x * hW₂,
    by linear_combination -u' x * hdet - thetaDeriv V x₀ lam x * hW₁ -
        phiDeriv V x₀ lam x * hW₂⟩

/-- **Cauchy initial-value uniqueness** on an order-connected set `S`. -/
theorem eqOn_of_isSchrodingerSolOn (hV : LocallyIntegrable V volume) {lam : ℂ}
    {u u' v v' : ℝ → ℂ} {S : Set ℝ} (hS : S.OrdConnected) (hu : IsSchrodingerSolOn V lam u u' S)
    (hv : IsSchrodingerSolOn V lam v v' S) {x₀ : ℝ} (hx₀ : x₀ ∈ S)
    (h₀ : u x₀ = v x₀) (h₀' : u' x₀ = v' x₀) :
    EqOn u v S ∧ EqOn u' v' S :=
  ⟨fun _ hx ↦ by
    rw [(eq_linear_comb_theta_phi hV hu (hS.uIcc_subset hx₀ hx)).1,
      (eq_linear_comb_theta_phi hV hv (hS.uIcc_subset hx₀ hx)).1, h₀, h₀'],
   fun _ hx ↦ by
    rw [(eq_linear_comb_theta_phi hV hu (hS.uIcc_subset hx₀ hx)).2,
      (eq_linear_comb_theta_phi hV hv (hS.uIcc_subset hx₀ hx)).2, h₀, h₀']⟩

/-- **Change-of-reference-point identity for `thetaSol` and `thetaDeriv`**. -/
theorem thetaSol_change_basepoint (hV : LocallyIntegrable V volume) (x₀ x₁ : ℝ) (lam : ℂ)
    (x : ℝ) :
    thetaSol V x₀ lam x =
      thetaSol V x₀ lam x₁ * thetaSol V x₁ lam x +
        thetaDeriv V x₀ lam x₁ * phiSol V x₁ lam x ∧
    thetaDeriv V x₀ lam x =
      thetaSol V x₀ lam x₁ * thetaDeriv V x₁ lam x +
        thetaDeriv V x₀ lam x₁ * phiDeriv V x₁ lam x :=
  eq_linear_comb_theta_phi hV (isSchrodingerSolOn_thetaSol hV x₀ lam) (subset_univ _)

/-- **Change-of-reference-point identity for `phiSol` and `phiDeriv`**. -/
theorem phiSol_change_basepoint (hV : LocallyIntegrable V volume) (x₀ x₁ : ℝ) (lam : ℂ) (x : ℝ) :
    phiSol V x₀ lam x =
      phiSol V x₀ lam x₁ * thetaSol V x₁ lam x +
        phiDeriv V x₀ lam x₁ * phiSol V x₁ lam x ∧
    phiDeriv V x₀ lam x =
      phiSol V x₀ lam x₁ * thetaDeriv V x₁ lam x +
        phiDeriv V x₀ lam x₁ * phiDeriv V x₁ lam x :=
  eq_linear_comb_theta_phi hV (isSchrodingerSolOn_phiSol hV x₀ lam) (subset_univ _)

/-- **Schwarz conjugation symmetry** of `thetaSol`. -/
theorem conj_thetaSol (hV : LocallyIntegrable V volume) (x₀ : ℝ) (lam : ℂ) (x : ℝ) :
    starRingEnd ℂ (thetaSol V x₀ lam x) = thetaSol V x₀ (starRingEnd ℂ lam) x := by
  simpa using (eq_linear_comb_theta_phi hV
    (isSchrodingerSolOn_thetaSol hV x₀ lam).conj (subset_univ (uIcc x₀ x))).1

/-- **Schwarz conjugation symmetry** of `thetaDeriv`. -/
theorem conj_thetaDeriv (hV : LocallyIntegrable V volume) (x₀ : ℝ) (lam : ℂ) (x : ℝ) :
    starRingEnd ℂ (thetaDeriv V x₀ lam x) = thetaDeriv V x₀ (starRingEnd ℂ lam) x := by
  simpa using (eq_linear_comb_theta_phi hV
    (isSchrodingerSolOn_thetaSol hV x₀ lam).conj (subset_univ (uIcc x₀ x))).2

/-- **Schwarz conjugation symmetry** of `phiSol`. -/
theorem conj_phiSol (hV : LocallyIntegrable V volume) (x₀ : ℝ) (lam : ℂ) (x : ℝ) :
    starRingEnd ℂ (phiSol V x₀ lam x) = phiSol V x₀ (starRingEnd ℂ lam) x := by
  simpa using (eq_linear_comb_theta_phi hV
    (isSchrodingerSolOn_phiSol hV x₀ lam).conj (subset_univ (uIcc x₀ x))).1

/-- **Schwarz conjugation symmetry** of `phiDeriv`. -/
theorem conj_phiDeriv (hV : LocallyIntegrable V volume) (x₀ : ℝ) (lam : ℂ) (x : ℝ) :
    starRingEnd ℂ (phiDeriv V x₀ lam x) = phiDeriv V x₀ (starRingEnd ℂ lam) x := by
  simpa using (eq_linear_comb_theta_phi hV
    (isSchrodingerSolOn_phiSol hV x₀ lam).conj (subset_univ (uIcc x₀ x))).2

/-- **Reality of `thetaSol` for real spectral parameter** `μ : ℝ`. -/
theorem im_thetaSol_ofReal (hV : LocallyIntegrable V volume) (x₀ μ x : ℝ) :
    (thetaSol V x₀ (μ : ℂ) x).im = 0 :=
  Complex.conj_eq_iff_im.mp (by simpa using conj_thetaSol hV x₀ (μ : ℂ) x)

/-- **Reality of `thetaDeriv` for real spectral parameter** `μ : ℝ`. -/
theorem im_thetaDeriv_ofReal (hV : LocallyIntegrable V volume) (x₀ μ x : ℝ) :
    (thetaDeriv V x₀ (μ : ℂ) x).im = 0 :=
  Complex.conj_eq_iff_im.mp (by simpa using conj_thetaDeriv hV x₀ (μ : ℂ) x)

/-- **Reality of `phiSol` for real spectral parameter** `μ : ℝ`. -/
theorem im_phiSol_ofReal (hV : LocallyIntegrable V volume) (x₀ μ x : ℝ) :
    (phiSol V x₀ (μ : ℂ) x).im = 0 :=
  Complex.conj_eq_iff_im.mp (by simpa using conj_phiSol hV x₀ (μ : ℂ) x)

/-- **Reality of `phiDeriv` for real spectral parameter** `μ : ℝ`. -/
theorem im_phiDeriv_ofReal (hV : LocallyIntegrable V volume) (x₀ μ x : ℝ) :
    (phiDeriv V x₀ (μ : ℂ) x).im = 0 :=
  Complex.conj_eq_iff_im.mp (by simpa using conj_phiDeriv hV x₀ (μ : ℂ) x)

private lemma locallyIntegrable_reflect (hV : LocallyIntegrable V volume) (x₀ : ℝ) :
    LocallyIntegrable (fun y ↦ V (2 * x₀ - y)) volume := fun x ↦ by
  refine ⟨Icc (x - 1) (x + 1), Icc_mem_nhds (by linarith) (by linarith), ?_⟩
  have hpre : (fun y ↦ 2 * x₀ - y) ⁻¹' Icc (2 * x₀ - (x + 1)) (2 * x₀ - (x - 1)) =
      Icc (x - 1) (x + 1) := by
    ext y; simp only [mem_preimage, mem_Icc]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
  have hmp := (Measure.measurePreserving_sub_left (volume : Measure ℝ) (2 * x₀)).restrict_preimage
    (s := Icc (2 * x₀ - (x + 1)) (2 * x₀ - (x - 1))) measurableSet_Icc
  rw [hpre] at hmp
  exact hmp.integrable_comp_of_integrable (hV.integrableOn_isCompact isCompact_Icc)

/-- **Reflection identity for `thetaSol` and `thetaDeriv`** around `x₀ : ℝ`. -/
theorem thetaSol_reflect (hV : LocallyIntegrable V volume) (x₀ : ℝ) (lam : ℂ) (y : ℝ) :
    thetaSol (fun z ↦ V (2 * x₀ - z)) x₀ lam y = thetaSol V x₀ lam (2 * x₀ - y) ∧
      thetaDeriv (fun z ↦ V (2 * x₀ - z)) x₀ lam y = -thetaDeriv V x₀ lam (2 * x₀ - y) := by
  have h := eq_linear_comb_theta_phi (locallyIntegrable_reflect hV x₀)
    ((isSchrodingerSolOn_thetaSol hV x₀ lam).reflect x₀) (subset_univ (uIcc x₀ y))
  simp only [show 2 * x₀ - x₀ = x₀ by ring, thetaSol_self, thetaDeriv_self, neg_zero, one_mul,
    zero_mul, add_zero] at h
  exact ⟨h.1.symm, h.2.symm⟩

/-- **Reflection identity for `phiSol` and `phiDeriv`** around `x₀ : ℝ`. -/
theorem phiSol_reflect (hV : LocallyIntegrable V volume) (x₀ : ℝ) (lam : ℂ) (y : ℝ) :
    phiSol (fun z ↦ V (2 * x₀ - z)) x₀ lam y = -phiSol V x₀ lam (2 * x₀ - y) ∧
      phiDeriv (fun z ↦ V (2 * x₀ - z)) x₀ lam y = phiDeriv V x₀ lam (2 * x₀ - y) := by
  have h := eq_linear_comb_theta_phi (locallyIntegrable_reflect hV x₀)
    ((isSchrodingerSolOn_phiSol hV x₀ lam).reflect x₀) (subset_univ (uIcc x₀ y))
  simp only [show 2 * x₀ - x₀ = x₀ by ring, phiSol_self, phiDeriv_self, zero_mul, zero_add,
    neg_one_mul] at h
  exact ⟨by linear_combination h.1, by linear_combination h.2⟩

end FundamentalProperties

/-! ### 4. Holomorphic Entireness in the Spectral Parameter $\lambda$ -/

section Entireness
variable {V : ℝ → ℝ}

private def IsPolyProfile (f : ℂ → ℝ → ℂ) : Prop :=
  ∃ (N : ℕ) (c : ℕ → ℝ → ℂ), (∀ k, Continuous (c k)) ∧
    ∀ lam t, f lam t = ∑ k ∈ Finset.range N, c k t * lam ^ k

private lemma isPolyProfile_const (z : ℂ) : IsPolyProfile (fun _ _ ↦ z) :=
  ⟨1, fun _ _ ↦ z, fun _ ↦ continuous_const, fun _ _ ↦ by simp⟩

private lemma IsPolyProfile.continuous {f : ℂ → ℝ → ℂ} (hf : IsPolyProfile f) (lam : ℂ) :
    Continuous (f lam) := by
  obtain ⟨N, c, hc, heq⟩ := hf
  rw [funext (heq lam)]; fun_prop

private lemma IsPolyProfile.differentiable {f : ℂ → ℝ → ℂ} (hf : IsPolyProfile f) (t : ℝ) :
    Differentiable ℂ (fun lam ↦ f lam t) := by
  obtain ⟨N, c, _, heq⟩ := hf
  have h : (fun lam ↦ f lam t) = fun lam ↦ ∑ k ∈ Finset.range N, c k t * lam ^ k :=
    funext fun lam ↦ heq lam t
  rw [h]; exact fun _ ↦ DifferentiableAt.fun_sum fun k _ ↦
    (differentiableAt_const (c k t)).mul (differentiableAt_id.pow k)

private lemma IsPolyProfile.congr {f g : ℂ → ℝ → ℂ} (hf : IsPolyProfile f)
    (h : ∀ lam t, g lam t = f lam t) : IsPolyProfile g := by
  obtain ⟨N, c, hc, heq⟩ := hf
  exact ⟨N, c, hc, fun lam t ↦ (h lam t).trans (heq lam t)⟩

private lemma IsPolyProfile.add {f g : ℂ → ℝ → ℂ} (hf : IsPolyProfile f) (hg : IsPolyProfile g) :
    IsPolyProfile (fun lam t ↦ f lam t + g lam t) := by
  obtain ⟨M, a, ha, hfa⟩ := hf; obtain ⟨N, b, hb, hgb⟩ := hg
  refine ⟨max M N, fun k t ↦ (if k < M then a k t else 0) + (if k < N then b k t else 0),
    fun k ↦ ?_, fun lam t ↦ ?_⟩
  · refine Continuous.add ?_ ?_
    · by_cases hk : k < M <;> simp [hk, ha k, continuous_const]
    · by_cases hk : k < N <;> simp [hk, hb k, continuous_const]
  · dsimp only
    simp_rw [add_mul, Finset.sum_add_distrib, hfa lam t, hgb lam t]
    congr 1
    · rw [← Finset.sum_subset (Finset.range_mono (le_max_left M N))
        fun k _ hk ↦ by have hkm : ¬ k < M := Finset.mem_range.mpr.mt hk; simp [hkm]]
      exact Finset.sum_congr rfl fun k hk ↦ by simp [Finset.mem_range.mp hk]
    · rw [← Finset.sum_subset (Finset.range_mono (le_max_right M N))
        fun k _ hk ↦ by have hkn : ¬ k < N := Finset.mem_range.mpr.mt hk; simp [hkn]]
      exact Finset.sum_congr rfl fun k hk ↦ by simp [Finset.mem_range.mp hk]

private lemma IsPolyProfile.neg {f : ℂ → ℝ → ℂ} (hf : IsPolyProfile f) :
    IsPolyProfile (fun lam t ↦ -f lam t) := by
  obtain ⟨N, c, hc, heq⟩ := hf
  exact ⟨N, fun k t ↦ -c k t, fun k ↦ (hc k).neg,
    fun lam t ↦ by dsimp only; simp_rw [heq lam t, neg_mul, Finset.sum_neg_distrib]⟩

private lemma IsPolyProfile.mul_lam {f : ℂ → ℝ → ℂ} (hf : IsPolyProfile f) :
    IsPolyProfile (fun lam t ↦ lam * f lam t) := by
  obtain ⟨N, c, hc, heq⟩ := hf
  refine ⟨N + 1, fun j t ↦ match j with | 0 => 0 | k + 1 => c k t,
    fun j ↦ by cases j with | zero => exact continuous_const | succ k => exact hc k,
    fun lam t ↦ ?_⟩
  dsimp only
  rw [heq lam t, Finset.mul_sum, Finset.sum_range_succ' _ N]
  simp only [zero_mul, add_zero]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

private lemma IsPolyProfile.prim {w : ℝ → ℂ} (hw : LocallyIntegrable w volume) (x₀ : ℝ)
    {f : ℂ → ℝ → ℂ} (hf : IsPolyProfile f) :
    IsPolyProfile (fun lam t ↦ ∫ τ in x₀..t, w τ * f lam τ) := by
  obtain ⟨N, c, hc, heq⟩ := hf
  have hwi : ∀ k a b, IntervalIntegrable (fun τ ↦ w τ * c k τ) volume a b := fun k a b ↦ by
    rcases le_total a b with hab | hba
    · exact (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
        ((hw.integrableOn_isCompact isCompact_Icc).mul_continuousOn (hc k).continuousOn
          isCompact_Icc)
    · exact ((intervalIntegrable_iff_integrableOn_Icc_of_le hba).mpr
        ((hw.integrableOn_isCompact isCompact_Icc).mul_continuousOn (hc k).continuousOn
          isCompact_Icc)).symm
  refine ⟨N, fun k t ↦ ∫ τ in x₀..t, w τ * c k τ,
    fun k ↦ intervalIntegral.continuous_primitive (hwi k) x₀, fun lam t ↦ ?_⟩
  dsimp only
  have hcongr : (fun τ ↦ w τ * f lam τ) =
      fun τ ↦ ∑ k ∈ Finset.range N, (w τ * c k τ) * lam ^ k := funext fun τ ↦ by
    rw [heq lam τ, Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hcongr, intervalIntegral.integral_finsetSum
    (f := fun k τ ↦ (w τ * c k τ) * lam ^ k) (fun k _ ↦ (hwi k x₀ t).mul_const _)]
  exact Finset.sum_congr rfl fun k _ ↦ intervalIntegral.integral_mul_const _ _

private noncomputable def picardIter (V : ℝ → ℝ) (x₀ : ℝ) (w₀ : ℂ × ℂ) : ℕ → ℂ → ℝ → ℂ × ℂ
  | 0, _, _ => w₀
  | n + 1, lam, t =>
      w₀ + ∫ τ in x₀..t, schrodingerGenerator V lam τ (picardIter V x₀ w₀ n lam τ)

private lemma picardIter_succ (V : ℝ → ℝ) (x₀ : ℝ) (w₀ : ℂ × ℂ) (n : ℕ) (lam : ℂ) (t : ℝ) :
    picardIter V x₀ w₀ (n + 1) lam t =
      w₀ + ∫ τ in x₀..t, schrodingerGenerator V lam τ (picardIter V x₀ w₀ n lam τ) := rfl

private lemma isPolyProfile_picardIter (hV : LocallyIntegrable V volume) (x₀ : ℝ) (w₀ : ℂ × ℂ) :
    ∀ n : ℕ, IsPolyProfile (fun lam t ↦ (picardIter V x₀ w₀ n lam t).1) ∧
      IsPolyProfile (fun lam t ↦ (picardIter V x₀ w₀ n lam t).2) := by
  have hVc : LocallyIntegrable (fun τ ↦ (V τ : ℂ)) volume := fun x ↦ by
    obtain ⟨s, hs, hi⟩ := hV x; exact ⟨s, hs, Complex.ofRealCLM.integrable_comp hi⟩
  intro n; induction n with
  | zero => exact ⟨isPolyProfile_const w₀.1, isPolyProfile_const w₀.2⟩
  | succ n ih =>
    have hp_cont : ∀ lam, Continuous (picardIter V x₀ w₀ n lam) :=
      fun lam ↦ (ih.1.continuous lam).prodMk (ih.2.continuous lam)
    have hp₁ := (isPolyProfile_const w₀.1).add (ih.2.prim (locallyIntegrable_const 1) x₀)
    have hp₂ := ((isPolyProfile_const w₀.2).add (ih.1.prim hVc x₀)).add
      (ih.1.prim (locallyIntegrable_const 1) x₀).mul_lam.neg
    refine ⟨hp₁.congr fun lam t ↦ ?_, hp₂.congr fun lam t ↦ ?_⟩
    · have hgi := intervalIntegrable_gen_apply hV lam (hp_cont lam) x₀ t
      have hfst : (∫ τ in x₀..t, schrodingerGenerator V lam τ (picardIter V x₀ w₀ n lam τ)).1 =
          ∫ τ in x₀..t, (picardIter V x₀ w₀ n lam τ).2 :=
        ((ContinuousLinearMap.fst ℝ ℂ ℂ).intervalIntegral_comp_comm hgi).symm
      simp only [picardIter_succ, Prod.fst_add, hfst, one_mul]
    · have hgi := intervalIntegrable_gen_apply hV lam (hp_cont lam) x₀ t
      have hsnd : (∫ τ in x₀..t, schrodingerGenerator V lam τ (picardIter V x₀ w₀ n lam τ)).2 =
          ∫ τ in x₀..t, ((V τ : ℂ) - lam) * (picardIter V x₀ w₀ n lam τ).1 :=
        ((ContinuousLinearMap.snd ℝ ℂ ℂ).intervalIntegral_comp_comm hgi).symm
      have hi₁ : IntervalIntegrable (fun τ ↦ (V τ : ℂ) * (picardIter V x₀ w₀ n lam τ).1)
          volume x₀ t := by
        rcases le_total x₀ t with hab | hba
        · exact (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
            ((hVc.integrableOn_isCompact isCompact_Icc).mul_continuousOn
              (ih.1.continuous lam).continuousOn isCompact_Icc)
        · exact ((intervalIntegrable_iff_integrableOn_Icc_of_le hba).mpr
            ((hVc.integrableOn_isCompact isCompact_Icc).mul_continuousOn
              (ih.1.continuous lam).continuousOn isCompact_Icc)).symm
      have hi₂ : IntervalIntegrable (fun τ ↦ lam * (picardIter V x₀ w₀ n lam τ).1) volume x₀ t :=
        ((ih.1.continuous lam).intervalIntegrable x₀ t).const_mul lam
      have hsub : (fun τ ↦ ((V τ : ℂ) - lam) * (picardIter V x₀ w₀ n lam τ).1) =
          fun τ ↦ (V τ : ℂ) * (picardIter V x₀ w₀ n lam τ).1 -
            lam * (picardIter V x₀ w₀ n lam τ).1 := funext fun _ ↦ sub_mul _ _ _
      simp only [picardIter_succ, Prod.snd_add, hsnd, one_mul]
      rw [hsub, intervalIntegral.integral_sub hi₁ hi₂, intervalIntegral.integral_const_mul]; ring

private lemma integral_mul_exp_two_integral
    {k : ℝ → ℝ} {a b r : ℝ} (hab : a ≤ b) (hk : IntegrableOn k (Icc a b)) (hr : r ∈ Icc a b) :
    (∫ s in a..r, k s * Real.exp (2 * ∫ τ in a..s, k τ)) =
      (Real.exp (2 * ∫ τ in a..r, k τ) - 1) / 2 := by
  have hk_i : IntervalIntegrable k volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hk
  let K : ℝ → ℝ := fun s ↦ ∫ τ in a..s, k τ
  let Ψ : ℝ → ℝ := fun s ↦ Real.exp (2 * K s) / 2
  have hΨ_ac : AbsolutelyContinuousOnInterval Ψ a r :=
    (((hk_i.absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc).const_mul
      2).comp_of_contDiffAt (φ := fun u ↦ Real.exp u / 2)
      fun _ _ ↦ (Real.contDiff_exp.div_const 2).contDiffAt).mono
      (by rw [uIcc_of_le hr.1, uIcc_of_le hab]; exact Icc_subset_Icc_right hr.2)
  have hcongr : ∀ᵐ s, s ∈ uIoc a r → k s * Real.exp (2 * K s) = deriv Ψ s := by
    filter_upwards [hk_i.ae_hasDerivAt_integral] with s hs hsr
    rw [uIoc_of_le hr.1] at hsr
    have hdK := hs (uIcc_of_le hab ▸ ⟨hsr.1.le, hsr.2.trans hr.2⟩) a left_mem_uIcc
    exact ((((hdK.const_mul 2).exp).div_const 2).congr_deriv (by ring)).deriv.symm
  rw [intervalIntegral.integral_congr_ae hcongr, hΨ_ac.integral_deriv_eq_sub]
  simp only [Ψ, K, intervalIntegral.integral_same, mul_zero, Real.exp_zero]; ring

private lemma differentiable_propTraj_of_le (hV : LocallyIntegrable V volume) {x₀ x : ℝ}
    (hx : x₀ ≤ x) (w₀ : ℂ × ℂ) :
    Differentiable ℂ (fun lam ↦ (propTraj V x₀ lam w₀ x).1) ∧
      Differentiable ℂ (fun lam ↦ (propTraj V x₀ lam w₀ x).2) := by
  suffices hball : ∀ R : ℝ, 0 < R →
      DifferentiableOn ℂ (fun lam ↦ (propTraj V x₀ lam w₀ x).1) (Metric.ball 0 R) ∧
        DifferentiableOn ℂ (fun lam ↦ (propTraj V x₀ lam w₀ x).2) (Metric.ball 0 R) by
    refine ⟨fun lam ↦ ?_, fun lam ↦ ?_⟩
    · have hm : lam ∈ Metric.ball (0 : ℂ) (‖lam‖ + 1) := by simp
      exact ((hball (‖lam‖ + 1) (by positivity)).1 lam hm).differentiableAt
        (Metric.isOpen_ball.mem_nhds hm)
    · have hm : lam ∈ Metric.ball (0 : ℂ) (‖lam‖ + 1) := by simp
      exact ((hball (‖lam‖ + 1) (by positivity)).2 lam hm).differentiableAt
        (Metric.isOpen_ball.mem_nhds hm)
  intro R hR
  let k : ℝ → ℝ := fun τ ↦ 1 + |V τ| + R
  have hk_nn : ∀ τ, 0 ≤ k τ := fun τ ↦ by dsimp [k]; positivity
  have hk_int : IntegrableOn k (Icc x₀ x) :=
    ((integrableOn_const (hs := measure_Icc_lt_top.ne)).add
      (hV.integrableOn_isCompact isCompact_Icc).abs).add
      (integrableOn_const (hs := measure_Icc_lt_top.ne))
  have hk_iv : IntervalIntegrable k volume x₀ x :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hx).mpr hk_int
  let K : ℝ → ℝ := fun r ↦ ∫ τ in x₀..r, k τ
  have hK_cont : Continuous K := by
    refine intervalIntegral.continuous_primitive (fun a b ↦ ?_) x₀
    have hi : IntegrableOn k (Icc (min a b) (max a b)) :=
      ((integrableOn_const (hs := measure_Icc_lt_top.ne)).add
        (hV.integrableOn_isCompact isCompact_Icc).abs).add
        (integrableOn_const (hs := measure_Icc_lt_top.ne))
    rcases le_total a b with hab | hba
    · exact (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
        (by simpa [min_eq_left hab, max_eq_right hab] using hi)
    · exact ((intervalIntegrable_iff_integrableOn_Icc_of_le hba).mpr
        (by simpa [min_eq_right hba, max_eq_left hba] using hi)).symm
  let C₀ : ℝ := (1 + Real.exp (K x)) * ‖w₀‖
  have hbnd : ∀ (n : ℕ) (lam : ℂ), lam ∈ Metric.ball (0 : ℂ) R → ∀ r ∈ Icc x₀ x,
      ‖picardIter V x₀ w₀ n lam r - propTraj V x₀ lam w₀ r‖ ≤
        C₀ * (1 / 2 : ℝ) ^ n * Real.exp (2 * K r) := by
    intro n; induction n with
    | zero =>
      intro lam hlam r hr
      have hlam_le : ‖lam‖ ≤ R := (mem_ball_zero_iff.mp hlam).le
      obtain ⟨hA_m, hA_n⟩ := schrodingerGenerator_Icc hV lam (min x₀ r) (max x₀ r)
      have hint_le : (∫ τ in uIcc x₀ r, ‖schrodingerGenerator V lam τ‖) ≤ K x := by
        rw [uIcc_of_le hr.1, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hr.1]
        refine (intervalIntegral.integral_mono_on hr.1
          ((intervalIntegrable_iff_integrableOn_Icc_of_le hr.1).mpr (uIcc_of_le hr.1 ▸ hA_n))
          (hk_iv.mono_set (uIcc_of_le hx ▸ uIcc_of_le hr.1 ▸ Icc_subset_Icc_right hr.2))
          fun τ _ ↦ (norm_schrodingerGenerator_le V lam τ).trans (by dsimp [k]; linarith)).trans
          (intervalIntegral.integral_mono_interval le_rfl hr.1 hr.2
            (Eventually.of_forall hk_nn) hk_iv)
      have hzr_le : ‖propTraj V x₀ lam w₀ r‖ ≤ Real.exp (K x) * ‖w₀‖ :=
        ((ODE.l1LinearPropagator (schrodingerGenerator V lam) r x₀).le_opNorm w₀).trans
          (mul_le_mul_of_nonneg_right ((ODE.norm_l1LinearPropagator_le_exp_integral_norm hA_m
            hA_n).trans (Real.exp_le_exp.mpr hint_le)) (norm_nonneg w₀))
      have hexp_ge : 1 ≤ Real.exp (2 * K r) :=
        Real.one_le_exp (mul_nonneg zero_le_two
          (intervalIntegral.integral_nonneg hr.1 fun τ _ ↦ hk_nn τ))
      calc ‖picardIter V x₀ w₀ 0 lam r - propTraj V x₀ lam w₀ r‖
          ≤ ‖w₀‖ + ‖propTraj V x₀ lam w₀ r‖ := norm_sub_le _ _
        _ ≤ C₀ * (1 / 2 : ℝ) ^ 0 * 1 := by dsimp [C₀]; linarith
        _ ≤ C₀ * (1 / 2 : ℝ) ^ 0 * Real.exp (2 * K r) :=
            mul_le_mul_of_nonneg_left hexp_ge (by dsimp [C₀]; positivity)
    | succ n ih =>
      intro lam hlam r hr
      have hlam_le : ‖lam‖ ≤ R := (mem_ball_zero_iff.mp hlam).le
      obtain ⟨hp₁, hp₂⟩ := isPolyProfile_picardIter hV x₀ w₀ n
      have hp_cont : Continuous (picardIter V x₀ w₀ n lam) :=
        (hp₁.continuous lam).prodMk (hp₂.continuous lam)
      obtain ⟨hz_cont, hz_int⟩ := propTraj_eq_add_integral hV x₀ lam w₀
      have hgi₁ := intervalIntegrable_gen_apply hV lam hp_cont x₀ r
      have hgi₂ := intervalIntegrable_gen_apply hV lam hz_cont x₀ r
      have hdiff_eq : picardIter V x₀ w₀ (n + 1) lam r - propTraj V x₀ lam w₀ r =
          ∫ τ in x₀..r, schrodingerGenerator V lam τ
            (picardIter V x₀ w₀ n lam τ - propTraj V x₀ lam w₀ τ) := by
        rw [picardIter_succ, hz_int r, add_sub_add_left_eq_sub,
          ← intervalIntegral.integral_sub hgi₁ hgi₂]
        exact intervalIntegral.integral_congr fun τ _ ↦ (map_sub _ _ _).symm
      have hgi_sub : IntervalIntegrable (fun τ ↦ ‖schrodingerGenerator V lam τ
          (picardIter V x₀ w₀ n lam τ - propTraj V x₀ lam w₀ τ)‖) volume x₀ r := by
        simpa only [map_sub] using (hgi₁.sub hgi₂).norm
      have hki₂ : IntervalIntegrable
          (fun τ ↦ C₀ * (1 / 2 : ℝ) ^ n * (k τ * Real.exp (2 * K τ))) volume x₀ r :=
        ((intervalIntegrable_iff_integrableOn_Icc_of_le hr.1).mpr
          ((hk_int.mono_set (Icc_subset_Icc_right hr.2)).mul_continuousOn
            (Real.continuous_exp.comp (continuous_const.mul hK_cont)).continuousOn
            isCompact_Icc)).const_mul _
      rw [hdiff_eq]
      calc ‖∫ τ in x₀..r, schrodingerGenerator V lam τ
              (picardIter V x₀ w₀ n lam τ - propTraj V x₀ lam w₀ τ)‖
          ≤ ∫ τ in x₀..r, ‖schrodingerGenerator V lam τ
              (picardIter V x₀ w₀ n lam τ - propTraj V x₀ lam w₀ τ)‖ :=
            intervalIntegral.norm_integral_le_integral_norm hr.1
        _ ≤ ∫ τ in x₀..r, C₀ * (1 / 2 : ℝ) ^ n * (k τ * Real.exp (2 * K τ)) :=
            intervalIntegral.integral_mono_on hr.1 hgi_sub hki₂ fun τ hτ ↦
              ((schrodingerGenerator V lam τ).le_opNorm _).trans <|
                (mul_le_mul ((norm_schrodingerGenerator_le V lam τ).trans (by dsimp [k]; linarith))
                  (ih lam hlam τ ⟨hτ.1, hτ.2.trans hr.2⟩) (norm_nonneg _) (hk_nn τ)).trans_eq
                  (by ring)
        _ = C₀ * (1 / 2 : ℝ) ^ n * ((Real.exp (2 * K r) - 1) / 2) := by
            rw [intervalIntegral.integral_const_mul, integral_mul_exp_two_integral hx hk_int hr]
        _ ≤ C₀ * (1 / 2 : ℝ) ^ (n + 1) * Real.exp (2 * K r) := by
            have hnn : 0 ≤ C₀ * (1 / 2 : ℝ) ^ n := by dsimp [C₀]; positivity
            rw [pow_succ]; linarith
  have hlim : Tendsto (fun n : ℕ ↦ C₀ * Real.exp (2 * K x) * (1 / 2 : ℝ) ^ n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
      (by norm_num : (1 / 2 : ℝ) < 1)).const_mul (C₀ * Real.exp (2 * K x))
  have hunif₁ : TendstoUniformlyOn (fun n lam ↦ (picardIter V x₀ w₀ n lam x).1)
      (fun lam ↦ (propTraj V x₀ lam w₀ x).1) atTop (Metric.ball 0 R) := by
    rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
    filter_upwards [hlim.eventually (gt_mem_nhds hε)] with n hn lam hlam
    rw [dist_eq_norm, norm_sub_rev]
    exact ((norm_fst_le (picardIter V x₀ w₀ n lam x - propTraj V x₀ lam w₀ x)).trans
      (hbnd n lam hlam x ⟨hx, le_rfl⟩)).trans_lt (by linarith)
  have hunif₂ : TendstoUniformlyOn (fun n lam ↦ (picardIter V x₀ w₀ n lam x).2)
      (fun lam ↦ (propTraj V x₀ lam w₀ x).2) atTop (Metric.ball 0 R) := by
    rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
    filter_upwards [hlim.eventually (gt_mem_nhds hε)] with n hn lam hlam
    rw [dist_eq_norm, norm_sub_rev]
    exact ((norm_snd_le (picardIter V x₀ w₀ n lam x - propTraj V x₀ lam w₀ x)).trans
      (hbnd n lam hlam x ⟨hx, le_rfl⟩)).trans_lt (by linarith)
  exact ⟨hunif₁.tendstoLocallyUniformlyOn.differentiableOn
      (Eventually.of_forall fun n ↦ ((isPolyProfile_picardIter hV x₀ w₀ n).1.differentiable
        x).differentiableOn) Metric.isOpen_ball,
    hunif₂.tendstoLocallyUniformlyOn.differentiableOn
      (Eventually.of_forall fun n ↦ ((isPolyProfile_picardIter hV x₀ w₀ n).2.differentiable
        x).differentiableOn) Metric.isOpen_ball⟩

/-- **Holomorphic entireness of `thetaSol`** in `lam ∈ ℂ`. -/
theorem differentiable_thetaSol (hV : LocallyIntegrable V volume) (x₀ x : ℝ) :
    Differentiable ℂ (fun lam ↦ thetaSol V x₀ lam x) := by
  rcases le_total x₀ x with hx | hx
  · exact (differentiable_propTraj_of_le hV hx (1, 0)).1
  · have href : (fun lam ↦ thetaSol V x₀ lam x) =
        fun lam ↦ thetaSol (fun z ↦ V (2 * x₀ - z)) x₀ lam (2 * x₀ - x) :=
      funext fun lam ↦ by
        simpa [show 2 * x₀ - (2 * x₀ - x) = x by ring] using
          (thetaSol_reflect hV x₀ lam (2 * x₀ - x)).1.symm
    rw [href]
    exact (differentiable_propTraj_of_le (locallyIntegrable_reflect hV x₀)
      (by linarith : x₀ ≤ 2 * x₀ - x) (1, 0)).1

/-- **Holomorphic entireness of `thetaDeriv`** in `lam ∈ ℂ`. -/
theorem differentiable_thetaDeriv (hV : LocallyIntegrable V volume) (x₀ x : ℝ) :
    Differentiable ℂ (fun lam ↦ thetaDeriv V x₀ lam x) := by
  rcases le_total x₀ x with hx | hx
  · exact (differentiable_propTraj_of_le hV hx (1, 0)).2
  · have href : (fun lam ↦ thetaDeriv V x₀ lam x) =
        fun lam ↦ -thetaDeriv (fun z ↦ V (2 * x₀ - z)) x₀ lam (2 * x₀ - x) := funext fun lam ↦ by
      have h := (thetaSol_reflect hV x₀ lam (2 * x₀ - x)).2
      rw [show 2 * x₀ - (2 * x₀ - x) = x by ring] at h; linear_combination h
    rw [href]
    exact (differentiable_propTraj_of_le (locallyIntegrable_reflect hV x₀)
      (by linarith : x₀ ≤ 2 * x₀ - x) (1, 0)).2.neg

/-- **Holomorphic entireness of `phiSol`** in `lam ∈ ℂ`. -/
theorem differentiable_phiSol (hV : LocallyIntegrable V volume) (x₀ x : ℝ) :
    Differentiable ℂ (fun lam ↦ phiSol V x₀ lam x) := by
  rcases le_total x₀ x with hx | hx
  · exact (differentiable_propTraj_of_le hV hx (0, 1)).1
  · have href : (fun lam ↦ phiSol V x₀ lam x) =
        fun lam ↦ -phiSol (fun z ↦ V (2 * x₀ - z)) x₀ lam (2 * x₀ - x) := funext fun lam ↦ by
      have h := (phiSol_reflect hV x₀ lam (2 * x₀ - x)).1
      rw [show 2 * x₀ - (2 * x₀ - x) = x by ring] at h; linear_combination h
    rw [href]
    exact (differentiable_propTraj_of_le (locallyIntegrable_reflect hV x₀)
      (by linarith : x₀ ≤ 2 * x₀ - x) (0, 1)).1.neg

/-- **Holomorphic entireness of `phiDeriv`** in `lam ∈ ℂ`. -/
theorem differentiable_phiDeriv (hV : LocallyIntegrable V volume) (x₀ x : ℝ) :
    Differentiable ℂ (fun lam ↦ phiDeriv V x₀ lam x) := by
  rcases le_total x₀ x with hx | hx
  · exact (differentiable_propTraj_of_le hV hx (0, 1)).2
  · have href : (fun lam ↦ phiDeriv V x₀ lam x) =
        fun lam ↦ phiDeriv (fun z ↦ V (2 * x₀ - z)) x₀ lam (2 * x₀ - x) :=
      funext fun lam ↦ by
        simpa [show 2 * x₀ - (2 * x₀ - x) = x by ring] using
          (phiSol_reflect hV x₀ lam (2 * x₀ - x)).2.symm
    rw [href]
    exact (differentiable_propTraj_of_le (locallyIntegrable_reflect hV x₀)
      (by linarith : x₀ ≤ 2 * x₀ - x) (0, 1)).2

end Entireness

/-! ### 5. Order-$1/2$ Exponential Growth Bounds in $\lambda$ -/

section GrowthBounds
variable {V : ℝ → ℝ}

private noncomputable def scaleCLM (c : ℝ) : (ℂ × ℂ) →L[ℝ] (ℂ × ℂ) :=
  (ContinuousLinearMap.fst ℝ ℂ ℂ).prod (c • ContinuousLinearMap.snd ℝ ℂ ℂ)

private lemma scaleCLM_apply (c : ℝ) (z : ℂ × ℂ) : scaleCLM c z = (z.1, c • z.2) := rfl

private lemma norm_scaled_propagator_le (hV : LocallyIntegrable V volume) (x₀ : ℝ) (lam : ℂ)
    (x : ℝ) (w₀ : ℂ × ℂ) :
    let R : ℝ := Real.sqrt (‖lam‖ + 1)
    max ‖(propTraj V x₀ lam w₀ x).1‖ (‖(propTraj V x₀ lam w₀ x).2‖ / R) ≤
      Real.exp (|x - x₀| * R + ∫ τ in uIcc x₀ x, |V τ|) * max ‖w₀.1‖ (‖w₀.2‖ / R) := by
  intro R
  have hR_ge_one : 1 ≤ R := Real.one_le_sqrt.mpr (by linarith [norm_nonneg lam])
  have hR_pos : 0 < R := zero_lt_one.trans_le hR_ge_one
  have hR_sq : R * R = ‖lam‖ + 1 := Real.mul_self_sqrt (by positivity)
  let A_R : ℝ → (ℂ × ℂ) →L[ℝ] (ℂ × ℂ) :=
    fun t ↦ scaleCLM R⁻¹ ∘L schrodingerGenerator V lam t ∘L scaleCLM R
  have hA_R_norm : ∀ t : ℝ, ‖A_R t‖ ≤ R + |V t| := fun t ↦ by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_
    have happ : A_R t w = (R • w.2, R⁻¹ • (((V t : ℂ) - lam) * w.1)) := by
      simp [A_R, scaleCLM_apply]
    rw [happ, Prod.norm_def, max_le_iff]
    refine ⟨?_, ?_⟩
    · rw [norm_smul, Real.norm_of_nonneg hR_pos.le]
      exact mul_le_mul (by linarith [abs_nonneg (V t)]) (norm_snd_le w) (norm_nonneg _)
        (by positivity)
    · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR_pos.le), norm_mul, ← mul_assoc]
      have hVlam : ‖(V t : ℂ) - lam‖ ≤ |V t| + ‖lam‖ :=
        (norm_sub_le _ _).trans_eq (by rw [Complex.norm_real, Real.norm_eq_abs])
      have hcoef : R⁻¹ * ‖(V t : ℂ) - lam‖ ≤ R + |V t| := by
        have h1 : R⁻¹ * ‖(V t : ℂ) - lam‖ ≤ (|V t| + (R * R - 1)) / R := by
          rw [div_eq_inv_mul]; gcongr; linarith
        exact h1.trans ((div_le_iff₀ hR_pos).mpr (by nlinarith [abs_nonneg (V t)]))
      exact (mul_le_mul_of_nonneg_right hcoef (norm_nonneg w.1)).trans
        (mul_le_mul_of_nonneg_left (norm_fst_le w) (by positivity))
  obtain ⟨hA_m, _⟩ := schrodingerGenerator_Icc hV lam (min x₀ x) (max x₀ x)
  have hA_R_meas : AEStronglyMeasurable A_R (volume.restrict (uIcc x₀ x)) := by
    let conjL : ((ℂ × ℂ) →L[ℝ] (ℂ × ℂ)) →L[ℝ] ((ℂ × ℂ) →L[ℝ] (ℂ × ℂ)) :=
      (ContinuousLinearMap.compL ℝ (ℂ × ℂ) (ℂ × ℂ) (ℂ × ℂ) (scaleCLM R⁻¹)).comp
        ((ContinuousLinearMap.compL ℝ (ℂ × ℂ) (ℂ × ℂ) (ℂ × ℂ)).flip (scaleCLM R))
    exact conjL.continuous.comp_aestronglyMeasurable hA_m
  have hVu : IntegrableOn (fun τ ↦ |V τ|) (uIcc x₀ x) :=
    (hV.integrableOn_isCompact isCompact_uIcc).abs
  have hRu : IntegrableOn (fun _ : ℝ ↦ R) (uIcc x₀ x) :=
    integrableOn_const (hs := measure_Icc_lt_top.ne)
  have hdom : IntegrableOn (fun τ : ℝ ↦ R + |V τ|) (uIcc x₀ x) := hRu.add hVu
  have hA_R_int : IntegrableOn (fun τ ↦ ‖A_R τ‖) (uIcc x₀ x) := by
    refine hdom.mono' hA_R_meas.norm ?_
    filter_upwards [ae_restrict_mem measurableSet_uIcc] with τ _
    rw [Real.norm_eq_abs, abs_norm]; exact hA_R_norm τ
  obtain ⟨hz_cont, hz_int⟩ := propTraj_eq_add_integral hV x₀ lam w₀
  have hw_eq : scaleCLM R⁻¹ (propTraj V x₀ lam w₀ x) =
      ODE.l1LinearPropagator A_R x x₀ (scaleCLM R⁻¹ w₀) := by
    refine (ODE.eq_l1LinearPropagator_apply (z := fun r ↦ scaleCLM R⁻¹ (propTraj V x₀ lam w₀ r))
      hA_R_meas hA_R_int ((scaleCLM R⁻¹).continuous.comp hz_cont).continuousOn fun r _ ↦ ?_).trans
      (by rw [propTraj_self])
    have h1 := congrArg (scaleCLM R⁻¹) (hz_int r)
    rw [map_add, ← (scaleCLM R⁻¹).intervalIntegral_comp_comm
      (intervalIntegrable_gen_apply hV lam hz_cont x₀ r)] at h1
    rw [propTraj_self]
    refine h1.trans (congrArg (scaleCLM R⁻¹ w₀ + ·) (intervalIntegral.integral_congr fun τ _ ↦ ?_))
    have hinv : scaleCLM R (scaleCLM R⁻¹ (propTraj V x₀ lam w₀ τ)) = propTraj V x₀ lam w₀ τ :=
      Prod.ext rfl (by
        simp only [scaleCLM_apply, Complex.real_smul, Complex.ofReal_inv]
        rw [← mul_assoc, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hR_pos.ne'), one_mul])
    simp [A_R, hinv]
  have hint_le : (∫ τ in uIcc x₀ x, ‖A_R τ‖) ≤ |x - x₀| * R + ∫ τ in uIcc x₀ x, |V τ| := by
    have hmono := setIntegral_mono_on hA_R_int hdom measurableSet_uIcc fun τ _ ↦ hA_R_norm τ
    have hadd := integral_add hRu hVu
    have hconst : (∫ _ in uIcc x₀ x, R) = |x - x₀| * R := by
      rw [setIntegral_const, smul_eq_mul]; congr 1
      rcases le_total x₀ x with hle | hge
      · rw [uIcc_of_le hle, Real.volume_real_Icc_of_le hle, abs_of_nonneg (sub_nonneg.mpr hle)]
      · rw [uIcc_of_ge hge, Real.volume_real_Icc_of_le hge, abs_sub_comm,
          abs_of_nonneg (sub_nonneg.mpr hge)]
    linarith
  have hnorm_scale : ∀ v : ℂ × ℂ, ‖scaleCLM R⁻¹ v‖ = max ‖v.1‖ (‖v.2‖ / R) := fun v ↦ by
    rw [scaleCLM_apply, Prod.norm_def, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR_pos.le),
      div_eq_inv_mul]
  rw [← hnorm_scale (propTraj V x₀ lam w₀ x), ← hnorm_scale w₀, hw_eq]
  exact ((ODE.l1LinearPropagator A_R x x₀).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right
      ((ODE.norm_l1LinearPropagator_le_exp_integral_norm hA_R_meas hA_R_int).trans
        (Real.exp_le_exp.mpr hint_le)) (norm_nonneg _))

private lemma sqrt_norm_add_one_le_rpow_half_add_one (lam : ℂ) :
    Real.sqrt (‖lam‖ + 1) ≤ ‖lam‖ ^ (1 / 2 : ℝ) + 1 := by
  rw [← Real.sqrt_eq_rpow, ← Real.sqrt_sq (by positivity : 0 ≤ Real.sqrt ‖lam‖ + 1)]
  refine Real.sqrt_le_sqrt ?_
  have hsq : (Real.sqrt ‖lam‖) ^ 2 = ‖lam‖ := Real.sq_sqrt (norm_nonneg lam)
  nlinarith [Real.sqrt_nonneg ‖lam‖]

private lemma exp_sqrt_le_exp_rpow_half (x₀ : ℝ) (lam : ℂ) (x I : ℝ) :
    Real.exp (|x - x₀| * Real.sqrt (‖lam‖ + 1) + I) ≤
      Real.exp (|x - x₀| * ‖lam‖ ^ (1 / 2 : ℝ) + (|x - x₀| + I)) := by
  refine Real.exp_le_exp.mpr ?_
  have hm := mul_le_mul_of_nonneg_left (sqrt_norm_add_one_le_rpow_half_add_one lam)
    (abs_nonneg (x - x₀))
  linarith

/-- **Sharp `√(‖lam‖ + 1)` exponential bound on `thetaSol`**. -/
theorem norm_thetaSol_le_exp_sqrt (hV : LocallyIntegrable V volume) (x₀ : ℝ) (lam : ℂ) (x : ℝ) :
    ‖thetaSol V x₀ lam x‖ ≤
      Real.exp (|x - x₀| * Real.sqrt (‖lam‖ + 1) + ∫ τ in uIcc x₀ x, |V τ|) := by
  have h := norm_scaled_propagator_le hV x₀ lam x (1, 0)
  simp only [norm_one, norm_zero, zero_div, max_eq_left zero_le_one, mul_one] at h
  exact (le_max_left _ _).trans h

/-- **Sharp `√(‖lam‖ + 1)` exponential bound on `thetaDeriv`**. -/
theorem norm_thetaDeriv_le_sqrt_mul_exp_sqrt (hV : LocallyIntegrable V volume) (x₀ : ℝ) (lam : ℂ)
    (x : ℝ) :
    ‖thetaDeriv V x₀ lam x‖ ≤ Real.sqrt (‖lam‖ + 1) *
      Real.exp (|x - x₀| * Real.sqrt (‖lam‖ + 1) + ∫ τ in uIcc x₀ x, |V τ|) := by
  have hR_pos : 0 < Real.sqrt (‖lam‖ + 1) := Real.sqrt_pos.mpr (by positivity)
  have h := (le_max_right _ _).trans (norm_scaled_propagator_le hV x₀ lam x (1, 0))
  simp only [norm_one, norm_zero, zero_div, max_eq_left zero_le_one, mul_one] at h
  exact ((div_le_iff₀ hR_pos).mp h).trans_eq (mul_comm _ _)

/-- **Sharp `(‖lam‖ + 1)^(-1/2)` exponential bound on `phiSol`**. -/
theorem norm_phiSol_le_inv_sqrt_mul_exp_sqrt (hV : LocallyIntegrable V volume) (x₀ : ℝ) (lam : ℂ)
    (x : ℝ) :
    ‖phiSol V x₀ lam x‖ ≤ (Real.sqrt (‖lam‖ + 1))⁻¹ *
      Real.exp (|x - x₀| * Real.sqrt (‖lam‖ + 1) + ∫ τ in uIcc x₀ x, |V τ|) := by
  have hR_pos : 0 < Real.sqrt (‖lam‖ + 1) := Real.sqrt_pos.mpr (by positivity)
  have h := (le_max_left _ _).trans (norm_scaled_propagator_le hV x₀ lam x (0, 1))
  simp only [norm_zero, norm_one, one_div, max_eq_right (inv_nonneg.mpr hR_pos.le)] at h
  exact h.trans_eq (mul_comm _ _)

/-- **Sharp `√(‖lam‖ + 1)` exponential bound on `phiDeriv`**. -/
theorem norm_phiDeriv_le_exp_sqrt (hV : LocallyIntegrable V volume) (x₀ : ℝ) (lam : ℂ) (x : ℝ) :
    ‖phiDeriv V x₀ lam x‖ ≤
      Real.exp (|x - x₀| * Real.sqrt (‖lam‖ + 1) + ∫ τ in uIcc x₀ x, |V τ|) := by
  have hR_pos : 0 < Real.sqrt (‖lam‖ + 1) := Real.sqrt_pos.mpr (by positivity)
  have h := (le_max_right _ _).trans (norm_scaled_propagator_le hV x₀ lam x (0, 1))
  simp only [norm_zero, norm_one, one_div, max_eq_right (inv_nonneg.mpr hR_pos.le)] at h
  exact ((div_le_iff₀ hR_pos).mp h).trans_eq (by field_simp [hR_pos.ne'])

/-- **Order-`1/2` exponential growth bound on `thetaSol`** in `‖lam‖ ^ (1 / 2 : ℝ)`. -/
theorem norm_thetaSol_le_exp_rpow_half (hV : LocallyIntegrable V volume) (x₀ : ℝ) (lam : ℂ)
    (x : ℝ) :
    ‖thetaSol V x₀ lam x‖ ≤
      Real.exp (|x - x₀| * ‖lam‖ ^ (1 / 2 : ℝ) + (|x - x₀| + ∫ τ in uIcc x₀ x, |V τ|)) :=
  (norm_thetaSol_le_exp_sqrt hV x₀ lam x).trans (exp_sqrt_le_exp_rpow_half x₀ lam x _)

/-- **Order-`1/2` exponential growth bound on `thetaDeriv`** in `‖lam‖ ^ (1 / 2 : ℝ)`. -/
theorem norm_thetaDeriv_le_exp_rpow_half (hV : LocallyIntegrable V volume) (x₀ : ℝ) (lam : ℂ)
    (x : ℝ) :
    ‖thetaDeriv V x₀ lam x‖ ≤
      Real.exp ((|x - x₀| + 1) * ‖lam‖ ^ (1 / 2 : ℝ) + (|x - x₀| + ∫ τ in uIcc x₀ x, |V τ|)) := by
  have hR_exp : Real.sqrt (‖lam‖ + 1) ≤ Real.exp (‖lam‖ ^ (1 / 2 : ℝ)) :=
    (sqrt_norm_add_one_le_rpow_half_add_one lam).trans (Real.add_one_le_exp _)
  have hm := mul_le_mul_of_nonneg_left (sqrt_norm_add_one_le_rpow_half_add_one lam)
    (abs_nonneg (x - x₀))
  calc ‖thetaDeriv V x₀ lam x‖
      ≤ Real.exp (‖lam‖ ^ (1 / 2 : ℝ)) *
          Real.exp (|x - x₀| * Real.sqrt (‖lam‖ + 1) + ∫ τ in uIcc x₀ x, |V τ|) :=
        (norm_thetaDeriv_le_sqrt_mul_exp_sqrt hV x₀ lam x).trans
          (mul_le_mul_of_nonneg_right hR_exp (Real.exp_nonneg _))
    _ = Real.exp (‖lam‖ ^ (1 / 2 : ℝ) +
          (|x - x₀| * Real.sqrt (‖lam‖ + 1) + ∫ τ in uIcc x₀ x, |V τ|)) := (Real.exp_add _ _).symm
    _ ≤ Real.exp ((|x - x₀| + 1) * ‖lam‖ ^ (1 / 2 : ℝ) +
          (|x - x₀| + ∫ τ in uIcc x₀ x, |V τ|)) := Real.exp_le_exp.mpr (by linarith)

/-- **Order-`1/2` exponential growth bound on `phiSol`** in `‖lam‖ ^ (1 / 2 : ℝ)`. -/
theorem norm_phiSol_le_exp_rpow_half (hV : LocallyIntegrable V volume) (x₀ : ℝ) (lam : ℂ)
    (x : ℝ) :
    ‖phiSol V x₀ lam x‖ ≤
      Real.exp (|x - x₀| * ‖lam‖ ^ (1 / 2 : ℝ) + (|x - x₀| + ∫ τ in uIcc x₀ x, |V τ|)) := by
  have hinv_le : (Real.sqrt (‖lam‖ + 1))⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr (by linarith [norm_nonneg lam]))
  exact (norm_phiSol_le_inv_sqrt_mul_exp_sqrt hV x₀ lam x).trans <|
    (mul_le_mul_of_nonneg_right hinv_le (Real.exp_nonneg _)).trans
      ((one_mul _).trans_le (exp_sqrt_le_exp_rpow_half x₀ lam x _))

/-- **Order-`1/2` exponential growth bound on `phiDeriv`** in `‖lam‖ ^ (1 / 2 : ℝ)`. -/
theorem norm_phiDeriv_le_exp_rpow_half (hV : LocallyIntegrable V volume) (x₀ : ℝ) (lam : ℂ)
    (x : ℝ) :
    ‖phiDeriv V x₀ lam x‖ ≤
      Real.exp (|x - x₀| * ‖lam‖ ^ (1 / 2 : ℝ) + (|x - x₀| + ∫ τ in uIcc x₀ x, |V τ|)) :=
  (norm_phiDeriv_le_exp_sqrt hV x₀ lam x).trans (exp_sqrt_le_exp_rpow_half x₀ lam x _)

end GrowthBounds

/-! ### 6. Free-Particle ($V = 0$) Closed-Form Witnesses -/

section FreeParticle

private lemma hasDerivAt_ofReal_sub (x₀ x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (t : ℂ) - x₀) 1 x := by
  simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).sub_const (x₀ : ℂ)

private lemma free_sol_eq {lam : ℂ} {u u' : ℝ → ℂ} (x₀ x : ℝ)
    (hu : ∀ t, HasDerivAt u (u' t) t) (hu' : ∀ t, HasDerivAt u' (-lam * u t) t) :
    u x = u x₀ * thetaSol 0 x₀ lam x + u' x₀ * phiSol 0 x₀ lam x ∧
      u' x = u x₀ * thetaDeriv 0 x₀ lam x + u' x₀ * phiDeriv 0 x₀ lam x :=
  eq_linear_comb_theta_phi (locallyIntegrable_const 0)
    (IsSchrodingerSolOn.of_hasDerivAt (V := (0 : ℝ → ℝ)) continuous_const hu
      fun t ↦ (hu' t).congr_deriv (by simp))
    (subset_univ (uIcc x₀ x))

private lemma phiSol_zero_zero_and_deriv (x₀ x : ℝ) :
    phiSol 0 x₀ 0 x = (x : ℂ) - x₀ ∧ phiDeriv 0 x₀ 0 x = 1 := by
  have h := free_sol_eq (lam := 0) (u := fun t : ℝ ↦ (t : ℂ) - x₀) (u' := fun _ ↦ 1) x₀ x
    (hasDerivAt_ofReal_sub x₀) (fun t ↦ by simpa using hasDerivAt_const t (1 : ℂ))
  exact ⟨by simpa using h.1.symm, by simpa using h.2.symm⟩

private lemma phiSol_zero_sq_and_deriv {k : ℂ} (hk : k ≠ 0) (x₀ x : ℝ) :
    phiSol 0 x₀ (k ^ 2) x = Complex.sin (k * ((x : ℂ) - x₀)) / k ∧
      phiDeriv 0 x₀ (k ^ 2) x = Complex.cos (k * ((x : ℂ) - x₀)) := by
  have harg : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ k * ((s : ℂ) - x₀)) k t := fun t ↦ by
    simpa only [mul_one] using (hasDerivAt_ofReal_sub x₀ t).const_mul k
  have h := free_sol_eq (lam := k ^ 2)
    (u := fun t : ℝ ↦ Complex.sin (k * ((t : ℂ) - x₀)) / k)
    (u' := fun t : ℝ ↦ Complex.cos (k * ((t : ℂ) - x₀))) x₀ x
    (fun t ↦ (((Complex.hasDerivAt_sin _).scomp t (harg t)).div_const k).congr_deriv
      (by simp; field_simp [hk]))
    (fun t ↦ ((Complex.hasDerivAt_cos _).scomp t (harg t)).congr_deriv
      (by simp; field_simp [hk]))
  exact ⟨by simpa using h.1.symm, by simpa using h.2.symm⟩

/-- Closed-form free-particle evaluation `thetaSol 0 x₀ (k ^ 2) x = cos (k * (x - x₀))` and
`thetaDeriv 0 x₀ (k ^ 2) x = -k * sin (k * (x - x₀))` for all `k : ℂ`. -/
theorem thetaSol_zero_sq (x₀ : ℝ) (k : ℂ) (x : ℝ) :
    thetaSol 0 x₀ (k ^ 2) x = Complex.cos (k * ((x : ℂ) - x₀)) ∧
      thetaDeriv 0 x₀ (k ^ 2) x = -k * Complex.sin (k * ((x : ℂ) - x₀)) := by
  have harg : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ k * ((s : ℂ) - x₀)) k t := fun t ↦ by
    simpa only [mul_one] using (hasDerivAt_ofReal_sub x₀ t).const_mul k
  have h := free_sol_eq (lam := k ^ 2)
    (u := fun t : ℝ ↦ Complex.cos (k * ((t : ℂ) - x₀)))
    (u' := fun t : ℝ ↦ -k * Complex.sin (k * ((t : ℂ) - x₀))) x₀ x
    (fun t ↦ ((Complex.hasDerivAt_cos _).scomp t (harg t)).congr_deriv (by simp))
    (fun t ↦ (((Complex.hasDerivAt_sin _).scomp t (harg t)).const_mul (-k)).congr_deriv
      (by simp; ring))
  exact ⟨by simpa using h.1.symm, by simpa using h.2.symm⟩

/-- Closed-form free-particle evaluation `phiSol 0 x₀ (k ^ 2) x = sin (k * (x - x₀)) / k` (`k ≠ 0`).
-/
theorem phiSol_zero_sq {k : ℂ} (hk : k ≠ 0) (x₀ x : ℝ) :
    phiSol 0 x₀ (k ^ 2) x = Complex.sin (k * ((x : ℂ) - x₀)) / k :=
  (phiSol_zero_sq_and_deriv hk x₀ x).1

/-- Closed-form free-particle evaluation `phiDeriv 0 x₀ (k ^ 2) x = cos (k * (x - x₀))`. -/
theorem phiDeriv_zero_sq (x₀ : ℝ) (k : ℂ) (x : ℝ) :
    phiDeriv 0 x₀ (k ^ 2) x = Complex.cos (k * ((x : ℂ) - x₀)) := by
  rcases eq_or_ne k 0 with rfl | hk
  · simpa using (phiSol_zero_zero_and_deriv x₀ x).2
  · exact (phiSol_zero_sq_and_deriv hk x₀ x).2

@[simp]
theorem thetaSol_zero_zero (x₀ x : ℝ) : thetaSol 0 x₀ 0 x = 1 := by
  simpa using (thetaSol_zero_sq x₀ 0 x).1

@[simp]
theorem thetaDeriv_zero_zero (x₀ x : ℝ) : thetaDeriv 0 x₀ 0 x = 0 := by
  simpa using (thetaSol_zero_sq x₀ 0 x).2

@[simp]
theorem phiSol_zero_zero (x₀ x : ℝ) : phiSol 0 x₀ 0 x = (x : ℂ) - x₀ :=
  (phiSol_zero_zero_and_deriv x₀ x).1

@[simp]
theorem phiDeriv_zero_zero (x₀ x : ℝ) : phiDeriv 0 x₀ 0 x = 1 :=
  (phiSol_zero_zero_and_deriv x₀ x).2

/-- **Free-particle exponential Weyl solution identity** at `lam = -κ ^ 2`. -/
theorem thetaSol_sub_mul_phiSol_zero_neg_sq (x₀ : ℝ) (κ : ℂ) (x : ℝ) :
    thetaSol 0 x₀ (-κ ^ 2) x - κ * phiSol 0 x₀ (-κ ^ 2) x =
      Complex.exp (-κ * ((x : ℂ) - x₀)) ∧
    thetaDeriv 0 x₀ (-κ ^ 2) x - κ * phiDeriv 0 x₀ (-κ ^ 2) x =
      -κ * Complex.exp (-κ * ((x : ℂ) - x₀)) := by
  have harg : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ -κ * ((s : ℂ) - x₀)) (-κ) t := fun t ↦ by
    simpa only [mul_one] using (hasDerivAt_ofReal_sub x₀ t).const_mul (-κ)
  have h := free_sol_eq (lam := -κ ^ 2)
    (u := fun t : ℝ ↦ Complex.exp (-κ * ((t : ℂ) - x₀)))
    (u' := fun t : ℝ ↦ -κ * Complex.exp (-κ * ((t : ℂ) - x₀))) x₀ x
    (fun t ↦ ((Complex.hasDerivAt_exp _).scomp t (harg t)).congr_deriv (by simp))
    (fun t ↦ (((Complex.hasDerivAt_exp _).scomp t (harg t)).const_mul (-κ)).congr_deriv
      (by simp; ring))
  simp only [sub_self, mul_zero, Complex.exp_zero, mul_one, one_mul] at h
  exact ⟨by linear_combination -h.1, by linear_combination -h.2⟩

end FreeParticle

end TitchmarshWeyl
