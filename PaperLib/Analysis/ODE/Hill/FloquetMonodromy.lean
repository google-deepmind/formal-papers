/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.ODE.Wronskian

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.ODE.DysonSeries
import TauCeti.Analysis.ODE.SecondOrder

/-!
# Floquet Monodromy, Sturm Separation, and Picone Rigidity for Hill's Equation

This module develops classical second-order ordinary differential equation theory for the linear
Hill equation `-u'' + Q u = 0` on `ℝ` with continuous potential `Q : ℝ → ℝ`:

1. **Classical solutions and Picard--Lindelöf well-posedness**: `HillOperator.IsHillSol`
   characterizes `C²` solutions of `-u'' + Q u = 0` on `ℝ`, together with linearity, period
   translation, reflection symmetry, Grönwall uniqueness (`HillOperator.IsHillSol.eq_of_init_eq`),
   and global existence and uniqueness (`HillOperator.existsUnique_isHillSol`).
2. **Wronskian constancy and linear independence**: `HillOperator.hillWronskian` is constant along
   any pair of solutions (`HillOperator.hillWronskian_eq_const`) and is nonvanishing if and only
   if the second solution is not a scalar multiple of the first
   (`HillOperator.hillWronskian_ne_zero_iff`).
3. **Floquet monodromy shift and normalized companion solution**: for a nontrivial `L`-periodic
   solution `p` of an `L`-periodic potential `Q`, any linearly independent solution `y` acquires
   a unique monodromy shift `θ` (`HillOperator.floquetShift`) such that `y(x + L) = y(x) + θ p(x)`.
   When `p(0) = 0`, `HillOperator.normalizedFloquetSol` constructs the canonical solution `ȳ` with
   `ȳ(0) = -p'(0)⁻¹` and `ȳ'(0) = 0`, satisfying `W(p, ȳ) ≡ 1`, `ȳ(L) = ȳ(0)`, and
   `θ = ȳ'(L) / p'(0)` (`HillOperator.normalizedFloquetSol_period_eq`).
4. **Sturm separation on `[0, L]`**: when `p` has `p(0) = 0`, `p'(0) > 0`, and exactly two zeros
   `{0, a}` in `[0, L)`, `HillOperator.sturm_separation_two_zeros` determines the signs of `p`
   and `p'`, locates the unique interlacing zeros `z₁ ∈ (0, a)` and `z₂ ∈ (a, L)` of `ȳ`, and
   relates the sign of the monodromy shift `θ` to the behavior of `ȳ` on `(L, z₁ + L]`.
5. **Picone's identity and Dirichlet nodal rigidity**: `HillOperator.picone_nonneg_and_rigidity`
   establishes nonnegativity of the quadratic energy `∫_a^b (u'^2 + q u^2)` against a solution
   `v` of `-v'' + q v = 0` nonvanishing on `(a, b)` for `u ∈ C¹` with `u(a) = u(b) = 0`, and
   characterizes equality by `u = c v` on `[a, b]`.

## Main declarations

* `HillOperator.IsHillSol`, `HillOperator.isHillSol_def`, `HillOperator.isHillSol_iff`
* `HillOperator.IsHillSol.eq_zero_of_init_zero`, `HillOperator.IsHillSol.eq_of_init_eq`,
  `HillOperator.existsUnique_isHillSol`
* `HillOperator.hillWronskian`, `HillOperator.hillWronskian_eq_const`,
  `HillOperator.hillWronskian_ne_zero_iff`
* `HillOperator.existsUnique_floquetShift`, `HillOperator.floquetShift`,
  `HillOperator.floquetShift_eq_zero_iff_periodic`
* `HillOperator.normalizedFloquetSol`, `HillOperator.hillWronskian_normalizedFloquetSol`,
  `HillOperator.normalizedFloquetSol_period_eq`
* `HillOperator.sturm_separation_two_zeros`
* `HillOperator.picone_nonneg_and_rigidity`

## References

* Giovana Alves, Fábio Natali, *Monotonicity of the period map for the equation
  $-\varphi''+\varphi-\varphi^{k}=0$*, arXiv:2212.07561 (2022) (source licensed under CC BY
  4.0).
-/

public section

open Filter MeasureTheory Set Topology
open scoped Topology

namespace HillOperator

/-! ### 1. Classical solutions of Hill's equation and Picard--Lindelöf well-posedness -/

/-- A twice continuously differentiable real function `u : ℝ → ℝ` is a classical solution of the
linear Hill equation `-u'' + Q u = 0` on `ℝ`. -/
def IsHillSol (Q u : ℝ → ℝ) : Prop :=
  ContDiff ℝ 2 u ∧ ∀ x : ℝ, -iteratedDeriv 2 u x + Q x * u x = 0

/-- Functional unfolding characterization of `HillOperator.IsHillSol`. -/
theorem isHillSol_def (Q : ℝ → ℝ) :
    IsHillSol Q = fun u ↦ ContDiff ℝ 2 u ∧ ∀ x : ℝ, -iteratedDeriv 2 u x + Q x * u x = 0 := by
  unfold IsHillSol
  rfl

/-- Simplification characterization of `HillOperator.IsHillSol`. -/
@[simp, grind =]
theorem isHillSol_iff (Q u : ℝ → ℝ) :
    IsHillSol Q u ↔ ContDiff ℝ 2 u ∧ ∀ x : ℝ, -iteratedDeriv 2 u x + Q x * u x = 0 := by
  unfold IsHillSol
  rfl

private theorem iteratedDeriv_two_eq_deriv_deriv {u : ℝ → ℝ} (x : ℝ) :
    iteratedDeriv 2 u x = deriv (deriv u) x := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]

private theorem contDiff_two_iff_deriv {u : ℝ → ℝ} :
    ContDiff ℝ 2 u ↔ Differentiable ℝ u ∧ ContDiff ℝ 1 (deriv u) := by
  have h := contDiff_succ_iff_deriv (𝕜 := ℝ) (n := 1) (f := u)
  norm_num at h
  exact h

private theorem IsHillSol.differentiable {Q u : ℝ → ℝ} (hu : IsHillSol Q u) :
    Differentiable ℝ u :=
  (contDiff_two_iff_deriv.mp hu.1).1

private theorem IsHillSol.contDiff_deriv {Q u : ℝ → ℝ} (hu : IsHillSol Q u) :
    ContDiff ℝ 1 (deriv u) :=
  (contDiff_two_iff_deriv.mp hu.1).2

private theorem IsHillSol.differentiable_deriv {Q u : ℝ → ℝ} (hu : IsHillSol Q u) :
    Differentiable ℝ (deriv u) :=
  hu.contDiff_deriv.differentiable (by norm_num)

private theorem IsHillSol.hasDerivAt_self {Q u : ℝ → ℝ} (hu : IsHillSol Q u) (x : ℝ) :
    HasDerivAt u (deriv u x) x :=
  (hu.differentiable x).hasDerivAt

private theorem IsHillSol.iteratedDeriv_two_eq {Q u : ℝ → ℝ} (hu : IsHillSol Q u) (x : ℝ) :
    iteratedDeriv 2 u x = Q x * u x := by
  linarith [hu.2 x]

private theorem IsHillSol.hasDerivAt_deriv {Q u : ℝ → ℝ} (hu : IsHillSol Q u) (x : ℝ) :
    HasDerivAt (deriv u) (Q x * u x) x := by
  rw [← hu.iteratedDeriv_two_eq x, iteratedDeriv_two_eq_deriv_deriv]
  exact (hu.differentiable_deriv x).hasDerivAt

/-- The zero function solves `-u'' + Q u = 0` for every potential `Q`. -/
theorem IsHillSol.zero (Q : ℝ → ℝ) : IsHillSol Q 0 := by
  refine ⟨contDiff_const, fun x ↦ ?_⟩
  simp

/-- The sum of two solutions of `-u'' + Q u = 0` is again a solution. -/
theorem IsHillSol.add {Q u v : ℝ → ℝ} (hu : IsHillSol Q u) (hv : IsHillSol Q v) :
    IsHillSol Q (u + v) := by
  refine ⟨hu.1.add hv.1, fun x ↦ ?_⟩
  have h1 : iteratedDeriv 2 (u + v) x = iteratedDeriv 2 u x + iteratedDeriv 2 v x := by
    rw [iteratedDeriv_add (hu.1.contDiffAt.of_le (by norm_num))
      (hv.1.contDiffAt.of_le (by norm_num))]
  rw [h1, Pi.add_apply]
  linarith [hu.2 x, hv.2 x]

/-- The negation of a solution of `-u'' + Q u = 0` is again a solution. -/
theorem IsHillSol.neg {Q u : ℝ → ℝ} (hu : IsHillSol Q u) : IsHillSol Q (-u) := by
  refine ⟨hu.1.neg, fun x ↦ ?_⟩
  have h1 : iteratedDeriv 2 (-u) x = -iteratedDeriv 2 u x := by
    rw [iteratedDeriv_neg]
  rw [h1, Pi.neg_apply]
  linarith [hu.2 x]

/-- The difference of two solutions of `-u'' + Q u = 0` is again a solution. -/
theorem IsHillSol.sub {Q u v : ℝ → ℝ} (hu : IsHillSol Q u) (hv : IsHillSol Q v) :
    IsHillSol Q (u - v) := by
  rw [sub_eq_add_neg]
  exact hu.add hv.neg

/-- Any constant scalar multiple of a solution of `-u'' + Q u = 0` is again a solution. -/
theorem IsHillSol.smul (c : ℝ) {Q u : ℝ → ℝ} (hu : IsHillSol Q u) :
    IsHillSol Q (c • u) := by
  refine ⟨hu.1.const_smul c, fun x ↦ ?_⟩
  have h1 : iteratedDeriv 2 (c • u) x = c * iteratedDeriv 2 u x := by
    rw [iteratedDeriv_const_smul (hu.1.contDiffAt.of_le (by norm_num)), smul_eq_mul]
  rw [h1, Pi.smul_apply, smul_eq_mul]
  have hx := hu.2 x
  calc
    -(c * iteratedDeriv 2 u x) + Q x * (c * u x)
        = c * (-iteratedDeriv 2 u x + Q x * u x) := by ring
    _ = 0 := by rw [hx, mul_zero]

private theorem iteratedDeriv_two_comp_add_const (u : ℝ → ℝ) (L x : ℝ) :
    iteratedDeriv 2 (fun t ↦ u (t + L)) x = iteratedDeriv 2 u (x + L) := by
  rw [iteratedDeriv_two_eq_deriv_deriv, iteratedDeriv_two_eq_deriv_deriv]
  have hd : deriv (fun t ↦ u (t + L)) = fun t ↦ deriv u (t + L) := by
    ext t
    exact deriv_comp_add_const u L t
  rw [hd]
  exact deriv_comp_add_const (deriv u) L x

/-- If `Q` is `L`-periodic and `u` solves `-u'' + Q u = 0`, then `x ↦ u (x + L)` is also a
solution. -/
theorem IsHillSol.add_const {L : ℝ} {Q u : ℝ → ℝ}
    (hper : Function.Periodic Q L) (hu : IsHillSol Q u) :
    IsHillSol Q (fun x ↦ u (x + L)) := by
  refine ⟨hu.1.comp (contDiff_id.add contDiff_const), fun x ↦ ?_⟩
  rw [iteratedDeriv_two_comp_add_const, ← hper x]
  exact hu.2 (x + L)

private theorem iteratedDeriv_two_comp_neg {u : ℝ → ℝ} (hu : Differentiable ℝ u)
    (hdu : Differentiable ℝ (deriv u)) (x : ℝ) :
    iteratedDeriv 2 (fun t ↦ u (-t)) x = iteratedDeriv 2 u (-x) := by
  rw [iteratedDeriv_two_eq_deriv_deriv, iteratedDeriv_two_eq_deriv_deriv]
  have hd : deriv (fun t ↦ u (-t)) = fun t ↦ -deriv u (-t) := by
    ext t
    have h := (hu (-t)).hasDerivAt.comp t (hasDerivAt_neg t)
    exact h.deriv.trans (by simp)
  rw [hd]
  have hcomp := (hdu (-x)).hasDerivAt.comp x (hasDerivAt_neg x)
  have h2 : HasDerivAt (fun t ↦ -deriv u (-t)) (-(deriv (deriv u) (-x) * -1)) x :=
    hcomp.neg
  exact h2.deriv.trans (by ring)

/-- If `Q` is even (`∀ x, Q (-x) = Q x`) and `u` solves `-u'' + Q u = 0`, then `x ↦ u (-x)` is
also a solution. -/
theorem IsHillSol.neg_arg {Q u : ℝ → ℝ}
    (heven : ∀ x : ℝ, Q (-x) = Q x) (hu : IsHillSol Q u) :
    IsHillSol Q (fun x ↦ u (-x)) := by
  refine ⟨hu.1.comp contDiff_neg, fun x ↦ ?_⟩
  rw [iteratedDeriv_two_comp_neg hu.differentiable hu.differentiable_deriv, ← heven x]
  exact hu.2 (-x)

private theorem isHillSol_neg_arg_pot {Q u : ℝ → ℝ} (hu : IsHillSol Q u) :
    IsHillSol (fun x ↦ Q (-x)) (fun x ↦ u (-x)) := by
  refine ⟨hu.1.comp contDiff_neg, fun x ↦ ?_⟩
  rw [iteratedDeriv_two_comp_neg hu.differentiable hu.differentiable_deriv]
  exact hu.2 (-x)

private theorem eq_zero_of_init_zero_of_le {Q u : ℝ → ℝ} (hQ : Continuous Q)
    (hu : IsHillSol Q u) {x₀ x : ℝ} (hle : x₀ ≤ x) (hu0 : u x₀ = 0) (hdu0 : deriv u x₀ = 0) :
    u x = 0 := by
  obtain ⟨C, hC⟩ := isCompact_Icc.bddAbove_image (hQ.norm.continuousOn (s := Icc x₀ x))
  have hbound : ∀ s ∈ Icc x₀ x, ‖Q s * u s‖ ≤ C * ‖u s‖ := by
    intro s hs
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hC ⟨s, hs, rfl⟩) (norm_nonneg _)
  have hgron := TauCeti.max_norm_le_exp_of_second_order
    (fun s _ ↦ (hu.hasDerivAt_self s).hasDerivWithinAt)
    (fun s _ ↦ (hu.hasDerivAt_deriv s).hasDerivWithinAt)
    hbound ⟨hle, le_rfl⟩
  rw [hu0, hdu0, norm_zero, max_self, zero_mul] at hgron
  exact norm_le_zero_iff.mp ((le_max_left _ _).trans hgron)

/-- **Forward and backward Grönwall uniqueness.** A classical solution of `-u'' + Q u = 0` with
continuous potential `Q` that vanishes together with its first derivative at a single point `x₀`
vanishes identically on `ℝ`. -/
theorem IsHillSol.eq_zero_of_init_zero {Q u : ℝ → ℝ} (hQ : Continuous Q)
    (hu : IsHillSol Q u) {x₀ : ℝ} (hu0 : u x₀ = 0) (hdu0 : deriv u x₀ = 0) (x : ℝ) :
    u x = 0 := by
  rcases le_total x₀ x with hle | hle
  · exact eq_zero_of_init_zero_of_le hQ hu hle hu0 hdu0
  · have hneg : IsHillSol (fun t ↦ Q (-t)) (fun t ↦ u (-t)) := isHillSol_neg_arg_pot hu
    have hderiv0 : deriv (fun t ↦ u (-t)) (-x₀) = 0 := by
      have h := (hu.hasDerivAt_self (-(-x₀))).comp (-x₀) (hasDerivAt_neg (-x₀))
      rw [neg_neg] at h
      have hd : deriv (fun t ↦ u (-t)) (-x₀) = -deriv u x₀ := h.deriv.trans (by simp)
      rw [hd, hdu0, neg_zero]
    have hres := eq_zero_of_init_zero_of_le (hQ.comp continuous_neg) hneg
      (neg_le_neg hle) (by simp [hu0]) hderiv0
    simpa using hres

/-- **Uniqueness of the initial value problem.** Two classical solutions of `-u'' + Q u = 0` with
continuous potential `Q` that agree in value and first derivative at `x₀` are equal on `ℝ`. -/
theorem IsHillSol.eq_of_init_eq {Q u v : ℝ → ℝ} (hQ : Continuous Q)
    (hu : IsHillSol Q u) (hv : IsHillSol Q v) {x₀ : ℝ}
    (h0 : u x₀ = v x₀) (h1 : deriv u x₀ = deriv v x₀) :
    u = v := by
  ext x
  have hsub0 : (u - v) x₀ = 0 := by simp [h0]
  have hdsub0 : deriv (u - v) x₀ = 0 :=
    (deriv_sub (hu.differentiable x₀) (hv.differentiable x₀)).trans (sub_eq_zero.mpr h1)
  have hz := (hu.sub hv).eq_zero_of_init_zero hQ hsub0 hdsub0 x
  simpa [sub_eq_zero] using hz

private noncomputable def hillCompanionOp (Q : ℝ → ℝ) (x₀ s : ℝ) :
    (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).prod (Q (s + x₀) • ContinuousLinearMap.fst ℝ ℝ ℝ)

private theorem continuous_hillCompanionOp {Q : ℝ → ℝ} (hQ : Continuous Q) (x₀ : ℝ) :
    Continuous (hillCompanionOp Q x₀) := by
  unfold hillCompanionOp
  have h1 : Continuous fun _ : ℝ ↦ ContinuousLinearMap.snd ℝ ℝ ℝ := continuous_const
  have h2 : Continuous fun s : ℝ ↦ Q (s + x₀) • ContinuousLinearMap.fst ℝ ℝ ℝ :=
    (hQ.comp (continuous_id.add continuous_const)).smul continuous_const
  exact ContinuousLinearMap.prodL ℝ |>.continuous.comp (h1.prodMk h2)

/-- **Global Picard--Lindelöf existence and uniqueness.** For any continuous potential `Q : ℝ → ℝ`,
point `x₀ ∈ ℝ`, and Cauchy data `(y₀, y₁) ∈ ℝ²`, there exists a unique classical solution `u` of
`-u'' + Q u = 0` on `ℝ` satisfying `u(x₀) = y₀` and `u'(x₀) = y₁`. -/
theorem existsUnique_isHillSol {Q : ℝ → ℝ} (hQ : Continuous Q) (x₀ y₀ y₁ : ℝ) :
    ∃! u : ℝ → ℝ, IsHillSol Q u ∧ u x₀ = y₀ ∧ deriv u x₀ = y₁ := by
  let M := hillCompanionOp Q x₀
  have hM : Continuous M := continuous_hillCompanionOp hQ x₀
  let w : ℝ → ℝ × ℝ := fun s ↦ TauCeti.dysonSeriesLeft M s (y₀, y₁)
  have hw : ∀ s, HasDerivAt w (M s (w s)) s :=
    TauCeti.hasDerivAt_dysonSeriesLeft_apply hM (y₀, y₁)
  let u : ℝ → ℝ := fun x ↦ (w (x - x₀)).1
  have hu_deriv : ∀ x, HasDerivAt u (w (x - x₀)).2 x := by
    intro x
    have hcomp := (hw (x - x₀)).scomp x ((hasDerivAt_id' x).sub_const x₀)
    have h1 := hasFDerivAt_fst.comp_hasDerivAt x hcomp
    simpa [u, M, hillCompanionOp, Function.comp_def] using h1
  have hdu_eq : deriv u = fun x ↦ (w (x - x₀)).2 := by
    ext x
    exact (hu_deriv x).deriv
  have hdu_deriv : ∀ x, HasDerivAt (deriv u) (Q x * u x) x := by
    intro x
    rw [hdu_eq]
    have hcomp := (hw (x - x₀)).scomp x ((hasDerivAt_id' x).sub_const x₀)
    have h1 := hasFDerivAt_snd.comp_hasDerivAt x hcomp
    have hsub : x - x₀ + x₀ = x := sub_add_cancel x x₀
    simpa [u, M, hillCompanionOp, hsub, Function.comp_def] using h1
  have hu_cont : Continuous u :=
    continuous_iff_continuousAt.mpr fun x ↦ (hu_deriv x).differentiableAt.continuousAt
  have hu_c2 : ContDiff ℝ 2 u := by
    rw [contDiff_two_iff_deriv]
    refine ⟨fun x ↦ (hu_deriv x).differentiableAt, ?_⟩
    rw [contDiff_one_iff_deriv]
    refine ⟨fun x ↦ (hdu_deriv x).differentiableAt, ?_⟩
    have hd2 : deriv (deriv u) = fun x ↦ Q x * u x := by
      ext x
      exact (hdu_deriv x).deriv
    rw [hd2]
    exact hQ.mul hu_cont
  have husol : IsHillSol Q u := by
    refine ⟨hu_c2, fun x ↦ ?_⟩
    rw [iteratedDeriv_two_eq_deriv_deriv, (hdu_deriv x).deriv]
    ring
  have hu0 : u x₀ = y₀ := by
    simp [u, w, TauCeti.dysonSeriesLeft_zero]
  have hdu0 : deriv u x₀ = y₁ := by
    simp [hdu_eq, w, TauCeti.dysonSeriesLeft_zero]
  refine ⟨u, ⟨husol, hu0, hdu0⟩, ?_⟩
  rintro v ⟨hvsol, hv0, hdv0⟩
  exact hvsol.eq_of_init_eq hQ husol (hv0.trans hu0.symm) (hdv0.trans hdu0.symm)

/-! ### 2. Wronskian constancy and linear independence -/

/-- The Wronskian `W(p, y)(x) = p(x) y'(x) - p'(x) y(x)` of two real functions on `ℝ`. -/
noncomputable def hillWronskian (p y : ℝ → ℝ) (x : ℝ) : ℝ :=
  p x * deriv y x - deriv p x * y x

/-- Function-level definition of `HillOperator.hillWronskian`. -/
theorem hillWronskian_def (p y : ℝ → ℝ) :
    hillWronskian p y = fun x ↦ p x * deriv y x - deriv p x * y x := by
  unfold hillWronskian
  rfl

/-- Pointwise evaluation of `HillOperator.hillWronskian`. -/
@[simp, grind =]
theorem hillWronskian_apply (p y : ℝ → ℝ) (x : ℝ) :
    hillWronskian p y x = p x * deriv y x - deriv p x * y x := by
  unfold hillWronskian
  rfl

/-- **Constancy of the Wronskian.** For any two classical solutions `p` and `y` of `-u'' + Q u = 0`,
their Wronskian `W(p, y)(x)` is independent of `x ∈ ℝ`. -/
theorem hillWronskian_eq_const {Q p y : ℝ → ℝ}
    (hp : IsHillSol Q p) (hy : IsHillSol Q y) (x x₀ : ℝ) :
    hillWronskian p y x = hillWronskian p y x₀ := by
  have h := TauCeti.wronskian_eq_of_hasDerivAt isOpen_univ isPreconnected_univ
    (fun t _ ↦ hy.hasDerivAt_self t) (fun t _ ↦ hy.hasDerivAt_deriv t)
    (fun t _ ↦ hp.hasDerivAt_self t) (fun t _ ↦ hp.hasDerivAt_deriv t)
    (mem_univ x) (mem_univ x₀)
  simpa only [hillWronskian_apply, mul_comm] using h

/-- **Wronskian criterion for linear independence.** If `p` is a nontrivial solution of
`-u'' + Q u = 0` with continuous potential `Q`, then another solution `y` has `W(p, y)(0) ≠ 0` if
and only if `y` is not a constant scalar multiple of `p`. -/
theorem hillWronskian_ne_zero_iff {Q p y : ℝ → ℝ}
    (hQ : Continuous Q) (hp : IsHillSol Q p) (hy : IsHillSol Q y) (hp_ne : p ≠ 0) :
    hillWronskian p y 0 ≠ 0 ↔ ∀ c : ℝ, y ≠ fun x ↦ c * p x := by
  constructor
  · intro hW c hcyc
    have h0 : y 0 = c * p 0 := congrFun hcyc 0
    have hd0 : deriv y 0 = c * deriv p 0 := by
      have hdeq : deriv y = deriv (fun x ↦ c * p x) := congrArg deriv hcyc
      have hdeq0 := congrFun hdeq 0
      simpa [deriv_const_mul _ (hp.differentiable 0)] using hdeq0
    apply hW
    simp only [hillWronskian_apply, h0, hd0]
    ring
  · intro hnotmul
    by_contra hW0
    rw [hillWronskian_apply] at hW0
    have hW_eq : p 0 * deriv y 0 = deriv p 0 * y 0 := sub_eq_zero.mp hW0
    by_cases hp0 : p 0 = 0
    · have hdp0 : deriv p 0 ≠ 0 := by
        intro hdp0
        apply hp_ne
        ext x
        exact hp.eq_zero_of_init_zero hQ hp0 hdp0 x
      have hy0 : y 0 = 0 := by
        rw [hp0, zero_mul] at hW_eq
        exact (mul_eq_zero.mp hW_eq.symm).resolve_left hdp0
      let c := deriv y 0 / deriv p 0
      apply hnotmul c
      have hc_sol : IsHillSol Q (c • p) := hp.smul c
      have hc0 : (c • p) 0 = y 0 := by simp [hp0, hy0]
      have hdc0 : deriv (c • p) 0 = deriv y 0 := by
        have hsmul_eq : (c • p) = fun t ↦ c * p t := rfl
        rw [hsmul_eq, deriv_const_mul _ (hp.differentiable 0)]
        exact div_mul_cancel₀ _ hdp0
      exact hy.eq_of_init_eq hQ hc_sol hc0.symm hdc0.symm
    · let c := y 0 / p 0
      apply hnotmul c
      have hc_sol : IsHillSol Q (c • p) := hp.smul c
      have hc0 : (c • p) 0 = y 0 := by
        simp only [Pi.smul_apply, smul_eq_mul, c]
        exact div_mul_cancel₀ _ hp0
      have hdc0 : deriv (c • p) 0 = deriv y 0 := by
        have hsmul_eq : (c • p) = fun t ↦ c * p t := rfl
        rw [hsmul_eq, deriv_const_mul _ (hp.differentiable 0)]
        calc
          c * deriv p 0 = (y 0 * deriv p 0) / p 0 := div_mul_eq_mul_div _ _ _
          _ = (p 0 * deriv y 0) / p 0 := by rw [mul_comm (y 0), ← hW_eq]
          _ = deriv y 0 := mul_div_cancel_left₀ _ hp0
      exact hy.eq_of_init_eq hQ hc_sol hc0.symm hdc0.symm

/-! ### 3. Floquet monodromy shift and normalized companion solution -/

/-- **Existence and uniqueness of the Floquet monodromy shift.** Let `Q` be a continuous
`L`-periodic potential (`L > 0`) and `p` a nontrivial `L`-periodic solution of `-u'' + Q u = 0`.
For any solution `y` linearly independent from `p` (`W(p, y)(0) ≠ 0`), there exists a unique real
number `θ` such that `y(x + L) = y(x) + θ p(x)` for all `x ∈ ℝ`. -/
theorem existsUnique_floquetShift {L : ℝ} {Q p y : ℝ → ℝ}
    (hL : 0 < L) (hQ : Continuous Q) (hperQ : Function.Periodic Q L)
    (hp : IsHillSol Q p) (hperp : Function.Periodic p L) (hp_ne : p ≠ 0)
    (hy : IsHillSol Q y) (hW : hillWronskian p y 0 ≠ 0) :
    ∃! θ : ℝ, ∀ x : ℝ, y (x + L) = y x + θ * p x := by
  let yL : ℝ → ℝ := fun x ↦ y (x + L)
  have hyL : IsHillSol Q yL := hy.add_const hperQ
  let z : ℝ → ℝ := yL - y
  have hz : IsHillSol Q z := hyL.sub hy
  have hpL : p L = p 0 := by simpa using hperp 0
  have hdpL : deriv p L = deriv p 0 := by
    have hpeq : (fun x ↦ p (x + L)) = p := funext hperp
    have hd := congrFun (congrArg deriv hpeq) 0
    rw [deriv_comp_add_const, zero_add] at hd
    exact hd
  have hdyL0 : deriv yL 0 = deriv y L := by
    simpa [yL] using deriv_comp_add_const y L 0
  have hWyL : hillWronskian p yL 0 = hillWronskian p y 0 := by
    calc
      hillWronskian p yL 0 = p 0 * deriv yL 0 - deriv p 0 * yL 0 := hillWronskian_apply _ _ _
      _ = p L * deriv y L - deriv p L * y L := by simp [hpL, hdpL, hdyL0, yL]
      _ = hillWronskian p y L := (hillWronskian_apply _ _ _).symm
      _ = hillWronskian p y 0 := hillWronskian_eq_const hp hy L 0
  have hWz : hillWronskian p z 0 = 0 := by
    have hdz0 : deriv z 0 = deriv yL 0 - deriv y 0 :=
      deriv_sub (hyL.differentiable 0) (hy.differentiable 0)
    have hratio : hillWronskian p yL 0 / hillWronskian p y 0 = 1 := by
      rw [hWyL, div_self hW]
    simp only [hillWronskian_apply, z, Pi.sub_apply, hdz0]
    have h1 : p 0 * deriv yL 0 - deriv p 0 * yL 0 = p 0 * deriv y 0 - deriv p 0 * y 0 := by
      simpa only [hillWronskian_apply] using hWyL
    linarith
  have hnot_indep : ¬ ∀ c : ℝ, z ≠ fun x ↦ c * p x := by
    rw [← hillWronskian_ne_zero_iff hQ hp hz hp_ne]
    exact not_not.mpr hWz
  push Not at hnot_indep
  obtain ⟨θ, hθ⟩ := hnot_indep
  refine ⟨θ, fun x ↦ ?_, fun θ' hθ' ↦ ?_⟩
  · have hx := congrFun hθ x
    simp only [z, yL, Pi.sub_apply] at hx
    linarith
  · obtain ⟨x₁, hx₁⟩ := Function.ne_iff.mp hp_ne
    let k : ℤ := ⌊x₁ / L⌋
    let x₀ : ℝ := x₁ - k * L
    have hx₀ : p x₀ ≠ 0 := by
      have hper_int : p (x₀ + k * L) = p x₀ := hperp.int_mul k x₀
      have hsum : x₀ + k * L = x₁ := sub_add_cancel x₁ _
      rw [← hper_int, hsum]
      exact hx₁
    have h0L : x₀ < x₀ + L := lt_add_of_pos_right x₀ hL
    have h1 : y (x₀ + L) = y x₀ + θ * p x₀ := by
      have hx := congrFun hθ x₀
      simp only [z, yL, Pi.sub_apply] at hx
      linarith
    have h2 : y (x₀ + L) = y x₀ + θ' * p x₀ := hθ' x₀
    have hmul : (θ' - θ) * p x₀ = 0 := by linarith [h0L]
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hx₀)

/-- The Floquet monodromy shift `θ` of a solution `y` relative to a nontrivial `L`-periodic
solution `p`, characterized by `y(x + L) = y(x) + θ p(x)` for all `x ∈ ℝ`. -/
noncomputable def floquetShift {L : ℝ} {Q p y : ℝ → ℝ}
    (hL : 0 < L) (hQ : Continuous Q) (hperQ : Function.Periodic Q L)
    (hp : IsHillSol Q p) (hperp : Function.Periodic p L) (hp_ne : p ≠ 0)
    (hy : IsHillSol Q y) (hW : hillWronskian p y 0 ≠ 0) : ℝ :=
  Classical.choose (existsUnique_floquetShift hL hQ hperQ hp hperp hp_ne hy hW)

/-- Defining translation identity `y(x + L) = y(x) + θ p(x)` for `HillOperator.floquetShift`. -/
theorem floquetShift_spec {L : ℝ} {Q p y : ℝ → ℝ}
    (hL : 0 < L) (hQ : Continuous Q) (hperQ : Function.Periodic Q L)
    (hp : IsHillSol Q p) (hperp : Function.Periodic p L) (hp_ne : p ≠ 0)
    (hy : IsHillSol Q y) (hW : hillWronskian p y 0 ≠ 0) (x : ℝ) :
    y (x + L) = y x + floquetShift hL hQ hperQ hp hperp hp_ne hy hW * p x :=
  (Classical.choose_spec (existsUnique_floquetShift hL hQ hperQ hp hperp hp_ne hy hW)).1 x

/-- Uniqueness characterization of `HillOperator.floquetShift`. -/
theorem floquetShift_unique {L : ℝ} {Q p y : ℝ → ℝ}
    (hL : 0 < L) (hQ : Continuous Q) (hperQ : Function.Periodic Q L)
    (hp : IsHillSol Q p) (hperp : Function.Periodic p L) (hp_ne : p ≠ 0)
    (hy : IsHillSol Q y) (hW : hillWronskian p y 0 ≠ 0)
    {θ : ℝ} (hθ : ∀ x : ℝ, y (x + L) = y x + θ * p x) :
    floquetShift hL hQ hperQ hp hperp hp_ne hy hW = θ :=
  ((Classical.choose_spec (existsUnique_floquetShift hL hQ hperQ hp hperp hp_ne hy hW)).2 θ hθ).symm

/-- A linearly independent solution `y` is `L`-periodic if and only if its Floquet monodromy shift
vanishes. -/
theorem floquetShift_eq_zero_iff_periodic {L : ℝ} {Q p y : ℝ → ℝ}
    (hL : 0 < L) (hQ : Continuous Q) (hperQ : Function.Periodic Q L)
    (hp : IsHillSol Q p) (hperp : Function.Periodic p L) (hp_ne : p ≠ 0)
    (hy : IsHillSol Q y) (hW : hillWronskian p y 0 ≠ 0) :
    floquetShift hL hQ hperQ hp hperp hp_ne hy hW = 0 ↔ Function.Periodic y L := by
  refine ⟨fun h0 x ↦ ?_, fun hpery ↦ ?_⟩
  · rw [floquetShift_spec hL hQ hperQ hp hperp hp_ne hy hW x, h0, zero_mul, add_zero]
  · exact floquetShift_unique hL hQ hperQ hp hperp hp_ne hy hW fun x ↦ by
      rw [hpery x, zero_mul, add_zero]

/-- If a nontrivial classical solution `p` of `-u'' + Q u = 0` vanishes at `0`, then `p'(0) ≠ 0`. -/
theorem deriv_zero_ne_zero_of_isHillSol {Q p : ℝ → ℝ}
    (hQ : Continuous Q) (hp : IsHillSol Q p) (hp_ne : p ≠ 0) (hp0 : p 0 = 0) :
    deriv p 0 ≠ 0 := by
  intro hdp0
  apply hp_ne
  ext x
  exact hp.eq_zero_of_init_zero hQ hp0 hdp0 x

/-- Given a nontrivial classical solution `p` of `-u'' + Q u = 0` with `p(0) = 0`, the normalized
companion solution `ȳ` is the unique classical solution of `-u'' + Q u = 0` satisfying
`ȳ(0) = -p'(0)⁻¹` and `ȳ'(0) = 0`. -/
noncomputable def normalizedFloquetSol {Q p : ℝ → ℝ}
    (hQ : Continuous Q) (_hp : IsHillSol Q p) (_hp_ne : p ≠ 0) (_hp0 : p 0 = 0) : ℝ → ℝ :=
  Classical.choose (existsUnique_isHillSol hQ 0 (-(deriv p 0)⁻¹) 0)

/-- The normalized companion solution `HillOperator.normalizedFloquetSol` is a classical solution
of `-u'' + Q u = 0`. -/
theorem normalizedFloquetSol_isHillSol {Q p : ℝ → ℝ}
    (hQ : Continuous Q) (hp : IsHillSol Q p) (hp_ne : p ≠ 0) (hp0 : p 0 = 0) :
    IsHillSol Q (normalizedFloquetSol hQ hp hp_ne hp0) :=
  (Classical.choose_spec (existsUnique_isHillSol hQ 0 (-(deriv p 0)⁻¹) 0)).1.1

private theorem normalizedFloquetSol_zero {Q p : ℝ → ℝ}
    (hQ : Continuous Q) (hp : IsHillSol Q p) (hp_ne : p ≠ 0) (hp0 : p 0 = 0) :
    normalizedFloquetSol hQ hp hp_ne hp0 0 = -(deriv p 0)⁻¹ :=
  (Classical.choose_spec (existsUnique_isHillSol hQ 0 (-(deriv p 0)⁻¹) 0)).1.2.1

private theorem deriv_normalizedFloquetSol_zero {Q p : ℝ → ℝ}
    (hQ : Continuous Q) (hp : IsHillSol Q p) (hp_ne : p ≠ 0) (hp0 : p 0 = 0) :
    deriv (normalizedFloquetSol hQ hp hp_ne hp0) 0 = 0 :=
  (Classical.choose_spec (existsUnique_isHillSol hQ 0 (-(deriv p 0)⁻¹) 0)).1.2.2

/-- The Wronskian of `p` and `normalizedFloquetSol` is identically equal to `1` on `ℝ`. -/
theorem hillWronskian_normalizedFloquetSol {Q p : ℝ → ℝ}
    (hQ : Continuous Q) (hp : IsHillSol Q p) (hp_ne : p ≠ 0) (hp0 : p 0 = 0) (x : ℝ) :
    hillWronskian p (normalizedFloquetSol hQ hp hp_ne hp0) x = 1 := by
  have hy := normalizedFloquetSol_isHillSol hQ hp hp_ne hp0
  rw [hillWronskian_eq_const hp hy x 0, hillWronskian_apply, hp0,
    deriv_normalizedFloquetSol_zero hQ hp hp_ne hp0, normalizedFloquetSol_zero hQ hp hp_ne hp0]
  have hdp0 := deriv_zero_ne_zero_of_isHillSol hQ hp hp_ne hp0
  simp [mul_inv_cancel₀ hdp0]

/-- For an `L`-periodic potential `Q` and a nontrivial `L`-periodic solution `p` with `p(0) = 0`,
the normalized companion solution `ȳ` satisfies `ȳ(L) = ȳ(0)` and its Floquet monodromy shift
equals `ȳ'(L) / p'(0)`. -/
theorem normalizedFloquetSol_period_eq {L : ℝ} {Q p : ℝ → ℝ}
    (hL : 0 < L) (hQ : Continuous Q) (hperQ : Function.Periodic Q L)
    (hp : IsHillSol Q p) (hperp : Function.Periodic p L)
    (hp_ne : p ≠ 0) (hp0 : p 0 = 0) :
    let yBar := normalizedFloquetSol hQ hp hp_ne hp0;
    yBar L = yBar 0 ∧
      floquetShift hL hQ hperQ hp hperp hp_ne
        (normalizedFloquetSol_isHillSol hQ hp hp_ne hp0)
        (by rw [hillWronskian_normalizedFloquetSol]; exact one_ne_zero) =
      deriv yBar L / deriv p 0 := by
  intro yBar
  let hyBar := normalizedFloquetSol_isHillSol hQ hp hp_ne hp0
  have hW : hillWronskian p yBar 0 ≠ 0 := by
    rw [hillWronskian_normalizedFloquetSol]
    exact one_ne_zero
  let θ := floquetShift hL hQ hperQ hp hperp hp_ne hyBar hW
  have hspec : ∀ x, yBar (x + L) = yBar x + θ * p x :=
    floquetShift_spec hL hQ hperQ hp hperp hp_ne hyBar hW
  have hyL : yBar L = yBar 0 := by
    have h0 := hspec 0
    simpa [hp0] using h0
  have hdp0 : deriv p 0 ≠ 0 := deriv_zero_ne_zero_of_isHillSol hQ hp hp_ne hp0
  have hdyL : deriv yBar L = θ * deriv p 0 := by
    have hfn : (fun x ↦ yBar (x + L)) = fun x ↦ yBar x + θ * p x := funext hspec
    have hd := congrFun (congrArg deriv hfn) 0
    have hd0 : deriv (fun x ↦ yBar x + θ * p x) 0 = deriv yBar 0 + θ * deriv p 0 :=
      ((hyBar.differentiable 0).hasDerivAt.add ((hp.differentiable 0).hasDerivAt.const_mul θ)).deriv
    rw [deriv_comp_add_const, zero_add, hd0,
      deriv_normalizedFloquetSol_zero hQ hp hp_ne hp0] at hd
    simpa using hd
  refine ⟨hyL, ?_⟩
  rw [hdyL, mul_div_cancel_right₀ _ hdp0]

/-! ### 4. Sturm separation on `[0, L]` for a two-zero periodic kernel element -/

private theorem pos_of_hasDerivAt_pos_of_ne_zero {f : ℝ → ℝ} {α β : ℝ} (hαβ : α < β)
    (hf : Continuous f) (hfa : f α = 0) (hdfα : 0 < deriv f α)
    (hdiffα : DifferentiableAt ℝ f α) (hne : ∀ x ∈ Ioo α β, f x ≠ 0) :
    ∀ x ∈ Ioo α β, 0 < f x := by
  have hlim : Tendsto (fun t ↦ (t - α)⁻¹ • (f t - f α)) (𝓝[≠] α) (𝓝 (deriv f α)) :=
    hasDerivAt_iff_tendsto_slope.mp hdiffα.hasDerivAt
  have hev_pos : ∀ᶠ t in 𝓝[≠] α, 0 < (t - α)⁻¹ • (f t - f α) :=
    hlim.eventually (Ioi_mem_nhds hdfα)
  have hev_pos_gt : ∀ᶠ t in 𝓝[>] α, 0 < (t - α)⁻¹ • (f t - f α) :=
    hev_pos.filter_mono (nhdsWithin_mono α fun _ h ↦ ne_of_gt h)
  have hev_both := hev_pos_gt.and (Ioo_mem_nhdsGT hαβ)
  obtain ⟨δ, hδ_slope, hδ_mem⟩ := hev_both.exists
  rw [hfa, sub_zero, smul_eq_mul] at hδ_slope
  have hfδ : 0 < f δ :=
    pos_of_mul_pos_right hδ_slope (inv_nonneg.mpr (sub_nonneg.mpr hδ_mem.1.le))
  intro x hx
  by_contra hxle
  push Not at hxle
  have hxlt : f x < 0 := lt_of_le_of_ne hxle (hne x hx)
  rcases le_total δ x with hδx | hxδ
  · obtain ⟨c, hc_mem, hfc⟩ := intermediate_value_Icc' hδx hf.continuousOn ⟨hxlt.le, hfδ.le⟩
    exact hne c ⟨hδ_mem.1.trans_le hc_mem.1, hc_mem.2.trans_lt hx.2⟩ hfc
  · obtain ⟨c, hc_mem, hfc⟩ := intermediate_value_Icc hxδ hf.continuousOn ⟨hxlt.le, hfδ.le⟩
    exact hne c ⟨hx.1.trans_le hc_mem.1, hc_mem.2.trans_lt hδ_mem.2⟩ hfc

private theorem neg_of_hasDerivAt_neg_of_ne_zero {f : ℝ → ℝ} {α β : ℝ} (hαβ : α < β)
    (hf : Continuous f) (hfa : f α = 0) (hdfα : deriv f α < 0)
    (hdiffα : DifferentiableAt ℝ f α) (hne : ∀ x ∈ Ioo α β, f x ≠ 0) :
    ∀ x ∈ Ioo α β, f x < 0 := by
  have h := pos_of_hasDerivAt_pos_of_ne_zero (f := -f) hαβ hf.neg (by simp [hfa])
    (by simp [hdfα]) hdiffα.neg (fun x hx ↦ neg_ne_zero.mpr (hne x hx))
  intro x hx
  simpa using h x hx

private theorem strictMonoOn_div_of_wronskian_one {p y : ℝ → ℝ} {α β : ℝ}
    (hp : Differentiable ℝ p) (hy : Differentiable ℝ y)
    (hp_ne : ∀ x ∈ Ioo α β, p x ≠ 0)
    (hW : ∀ x, hillWronskian p y x = 1) :
    StrictMonoOn (fun x ↦ y x / p x) (Ioo α β) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioo α β) ?_ ?_
  · intro x hx
    exact (hy.continuous.continuousAt.div hp.continuous.continuousAt
      (hp_ne x hx)).continuousWithinAt
  · intro x hx
    rw [interior_Ioo] at hx
    have hpx : p x ≠ 0 := hp_ne x hx
    have hd : HasDerivAt (fun t ↦ y t / p t)
        ((deriv y x * p x - y x * deriv p x) / p x ^ 2) x :=
      (hy x).hasDerivAt.div (hp x).hasDerivAt hpx
    rw [hd.deriv]
    have hnum : deriv y x * p x - y x * deriv p x = 1 := by
      have hw := hW x
      simp only [hillWronskian_apply] at hw
      linarith
    rw [hnum]
    exact div_pos zero_lt_one (sq_pos_of_ne_zero hpx)

private theorem exists_zero_of_sign_change {y : ℝ → ℝ} {α β : ℝ} (hαβ : α < β)
    (hy : Continuous y) (hα : y α < 0) (hβ : 0 < y β) :
    ∃ z ∈ Ioo α β, y z = 0 := by
  have hev1 : ∀ᶠ x in 𝓝[>] α, y x < 0 ∧ x ∈ Ioo α β :=
    ((hy.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually
      (Iio_mem_nhds hα)).and (Ioo_mem_nhdsGT hαβ)
  obtain ⟨x₁, hx₁_lt, hx₁_mem⟩ := hev1.exists
  have hev2 : ∀ᶠ x in 𝓝[<] β, 0 < y x ∧ x ∈ Ioo x₁ β :=
    ((hy.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually
      (Ioi_mem_nhds hβ)).and (Ioo_mem_nhdsLT hx₁_mem.2)
  obtain ⟨x₂, hx₂_gt, hx₂_mem⟩ := hev2.exists
  obtain ⟨z, hz_mem, hyz⟩ :=
    intermediate_value_Icc hx₂_mem.1.le hy.continuousOn ⟨hx₁_lt.le, hx₂_gt.le⟩
  exact ⟨z, ⟨hx₁_mem.1.trans_le hz_mem.1, hz_mem.2.trans_lt hx₂_mem.2⟩, hyz⟩

private theorem exists_zero_of_sign_change_rev {y : ℝ → ℝ} {α β : ℝ} (hαβ : α < β)
    (hy : Continuous y) (hα : 0 < y α) (hβ : y β < 0) :
    ∃ z ∈ Ioo α β, y z = 0 := by
  obtain ⟨z, hz, hyz⟩ :=
    exists_zero_of_sign_change (y := -y) hαβ hy.neg (by simp [hα]) (by simp [hβ])
  exact ⟨z, hz, neg_eq_zero.mp hyz⟩

/-- **Sturm separation on `[0, L]` for a two-zero periodic kernel element.** Suppose `Q` is
continuous and `L`-periodic (`L > 0`), and `p` is an `L`-periodic solution of `-u'' + Q u = 0`
with `p(0) = 0`, `p'(0) > 0`, and zero set `{0, a}` in `[0, L)` (`0 < a < L`). Then `p > 0` on
`(0, a)`, `p'(a) < 0`, `p < 0` on `(a, L)`, `p(L) = 0`, `p'(L) > 0`, and `p > 0` on
`(L, a + L)`. Moreover, the normalized companion solution `ȳ = normalizedFloquetSol ...` has
unique zeros `z₁ ∈ (0, a)` and `z₂ ∈ (a, L)` with `ȳ < 0` on `[0, z₁)`, `ȳ > 0` on `(z₁, z₂)`,
`ȳ < 0` on `(z₂, L]`, `ȳ'(z₂) < 0`, `ȳ(z₁ + L) = θ p(z₁)`, and `p(z₁) > 0`; if `θ > 0` then
`ȳ` has a third zero `z₃ ∈ (L, z₁ + L)`, whereas if `θ < 0` then `ȳ < 0` on `(z₂, z₁ + L]`. -/
theorem sturm_separation_two_zeros {L a : ℝ} {Q p : ℝ → ℝ}
    (hL : 0 < L) (hQ : Continuous Q) (hperQ : Function.Periodic Q L)
    (hp : IsHillSol Q p) (hperp : Function.Periodic p L)
    (hp0 : p 0 = 0) (hdp0 : 0 < deriv p 0) (ha0 : 0 < a) (haL : a < L)
    (hzeros : {x ∈ Set.Ico 0 L | p x = 0} = {0, a}) :
    (∀ x ∈ Set.Ioo 0 a, 0 < p x) ∧
    deriv p a < 0 ∧
    (∀ x ∈ Set.Ioo a L, p x < 0) ∧
    p L = 0 ∧
    0 < deriv p L ∧
    (∀ x ∈ Set.Ioo L (a + L), 0 < p x) ∧
    let hp_ne : p ≠ 0 := fun h ↦ by simp [h] at hdp0;
    let yBar := normalizedFloquetSol hQ hp hp_ne hp0;
    let θ := floquetShift hL hQ hperQ hp hperp hp_ne
      (normalizedFloquetSol_isHillSol hQ hp hp_ne hp0)
      (by rw [hillWronskian_normalizedFloquetSol]; exact one_ne_zero);
    ∃ z₁ ∈ Set.Ioo 0 a, ∃ z₂ ∈ Set.Ioo a L,
      yBar z₁ = 0 ∧ yBar z₂ = 0 ∧
      (∀ x ∈ Set.Ico 0 z₁, yBar x < 0) ∧
      (∀ x ∈ Set.Ioo z₁ z₂, 0 < yBar x) ∧
      (∀ x ∈ Set.Ioc z₂ L, yBar x < 0) ∧
      deriv yBar z₂ < 0 ∧
      yBar (z₁ + L) = θ * p z₁ ∧
      0 < p z₁ ∧
      (0 < θ → ∃ z₃ ∈ Set.Ioo L (z₁ + L), yBar z₃ = 0) ∧
      (θ < 0 → ∀ x ∈ Set.Ioc z₂ (z₁ + L), yBar x < 0) := by
  have hp_ne_0a : ∀ x ∈ Ioo 0 a, p x ≠ 0 := by
    intro x hx hpx
    have hmem : x ∈ {t ∈ Ico 0 L | p t = 0} := ⟨⟨hx.1.le, hx.2.trans haL⟩, hpx⟩
    rw [hzeros] at hmem
    rcases hmem with h0 | ha
    · rw [h0] at hx
      exact lt_irrefl 0 hx.1
    · rw [ha] at hx
      exact lt_irrefl a hx.2
  have hp_pos_0a : ∀ x ∈ Ioo 0 a, 0 < p x :=
    pos_of_hasDerivAt_pos_of_ne_zero ha0 hp.1.continuous hp0 hdp0 (hp.differentiable 0) hp_ne_0a
  have hpa : p a = 0 := by
    have hmem : a ∈ ({0, a} : Set ℝ) := Or.inr rfl
    rw [← hzeros] at hmem
    exact hmem.2
  have hdpa : deriv p a < 0 := by
    have hle : deriv p a ≤ 0 := by
      have hlim : Tendsto (fun t ↦ (t - a)⁻¹ • (p t - p a)) (𝓝[<] a) (𝓝 (deriv p a)) :=
        (hasDerivAt_iff_tendsto_slope.mp (hp.differentiable a).hasDerivAt).mono_left
          (nhdsWithin_mono a fun _ h ↦ ne_of_lt h)
      have hev : ∀ᶠ t in 𝓝[<] a, (t - a)⁻¹ • (p t - p a) ≤ 0 := by
        filter_upwards [Ioo_mem_nhdsLT ha0] with t ht
        rw [hpa, sub_zero, smul_eq_mul]
        exact mul_nonpos_of_nonpos_of_nonneg
          (inv_nonpos.mpr (sub_nonpos.mpr ht.2.le)) (hp_pos_0a t ht).le
      exact le_of_tendsto hlim hev
    refine lt_of_le_of_ne hle fun hdpa0 ↦ ?_
    have hp0_eq : p 0 = 0 := hp.eq_zero_of_init_zero hQ hpa hdpa0 0
    have hp_zero : p = fun _ ↦ 0 := funext fun x ↦ hp.eq_zero_of_init_zero hQ hpa hdpa0 x
    have hdp0_zero : deriv p 0 = 0 := by simp [hp_zero]
    linarith [hp0_eq]
  have hp_ne_aL : ∀ x ∈ Ioo a L, p x ≠ 0 := by
    intro x hx hpx
    have hmem : x ∈ {t ∈ Ico 0 L | p t = 0} := ⟨⟨ha0.le.trans hx.1.le, hx.2⟩, hpx⟩
    rw [hzeros] at hmem
    rcases hmem with h0 | ha
    · rw [h0] at hx
      linarith [hx.1]
    · rw [ha] at hx
      exact lt_irrefl a hx.1
  have hp_neg_aL : ∀ x ∈ Ioo a L, p x < 0 :=
    neg_of_hasDerivAt_neg_of_ne_zero haL hp.1.continuous hpa hdpa (hp.differentiable a) hp_ne_aL
  have hpL : p L = 0 := by
    simpa [hp0] using hperp 0
  have hdpL : 0 < deriv p L := by
    have hpeq : (fun x ↦ p (x + L)) = p := funext hperp
    have hd := congrFun (congrArg deriv hpeq) 0
    rw [deriv_comp_add_const, zero_add] at hd
    linarith
  have hp_pos_LaL : ∀ x ∈ Ioo L (a + L), 0 < p x := by
    intro x hx
    have hxL : x - L ∈ Ioo 0 a := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hpx : p x = p (x - L) := by
      have hp1 := hperp (x - L)
      simpa [sub_add_cancel] using hp1
    rw [hpx]
    exact hp_pos_0a (x - L) hxL
  refine ⟨hp_pos_0a, hdpa, hp_neg_aL, hpL, hdpL, hp_pos_LaL, ?_⟩
  intro hp_ne yBar θ
  have hyBar : IsHillSol Q yBar := normalizedFloquetSol_isHillSol hQ hp hp_ne hp0
  have hW_all : ∀ x, hillWronskian p yBar x = 1 :=
    hillWronskian_normalizedFloquetSol hQ hp hp_ne hp0
  have hyBar0_neg : yBar 0 < 0 := by
    dsimp [yBar]
    rw [normalizedFloquetSol_zero]
    exact neg_lt_zero.mpr (inv_pos.mpr hdp0)
  have hyBara_pos : 0 < yBar a := by
    have hWa := hW_all a
    rw [hillWronskian_apply, hpa, zero_mul, zero_sub] at hWa
    have hprod : (-deriv p a) * yBar a = 1 := by linarith
    exact pos_of_mul_pos_right (hprod ▸ zero_lt_one) (by linarith)
  have hyBarL_eq : yBar L = yBar 0 :=
    (normalizedFloquetSol_period_eq hL hQ hperQ hp hperp hp_ne hp0).1
  have hyBarL_neg : yBar L < 0 := hyBarL_eq ▸ hyBar0_neg
  obtain ⟨z₁, hz₁, hyBarz₁⟩ :=
    exists_zero_of_sign_change ha0 hyBar.1.continuous hyBar0_neg hyBara_pos
  obtain ⟨z₂, hz₂, hyBarz₂⟩ :=
    exists_zero_of_sign_change_rev haL hyBar.1.continuous hyBara_pos hyBarL_neg
  have hmono1 : StrictMonoOn (fun x ↦ yBar x / p x) (Ioo 0 a) :=
    strictMonoOn_div_of_wronskian_one hp.differentiable hyBar.differentiable hp_ne_0a hW_all
  have hmono2 : StrictMonoOn (fun x ↦ yBar x / p x) (Ioo a L) :=
    strictMonoOn_div_of_wronskian_one hp.differentiable hyBar.differentiable hp_ne_aL hW_all
  have hyBar_neg_0z₁ : ∀ x ∈ Ico 0 z₁, yBar x < 0 := by
    rintro x ⟨hx0, hxz₁⟩
    rcases eq_or_lt_of_le hx0 with rfl | hxpos
    · exact hyBar0_neg
    · have hx0a : x ∈ Ioo 0 a := ⟨hxpos, hxz₁.trans hz₁.2⟩
      have hdiv : yBar x / p x < 0 := by
        simpa [hyBarz₁] using hmono1 hx0a hz₁ hxz₁
      exact (div_neg_iff.mp hdiv).resolve_left
        (fun h ↦ not_lt.mpr h.2.le (hp_pos_0a x hx0a)) |>.1
  have hyBar_pos_z₁z₂ : ∀ x ∈ Ioo z₁ z₂, 0 < yBar x := by
    rintro x ⟨hz₁x, hxz₂⟩
    rcases lt_trichotomy x a with hxa | rfl | hax
    · have hx0a : x ∈ Ioo 0 a := ⟨hz₁.1.trans hz₁x, hxa⟩
      have hdiv : 0 < yBar x / p x := by
        simpa [hyBarz₁] using hmono1 hz₁ hx0a hz₁x
      exact (div_pos_iff.mp hdiv).resolve_right
        (fun h ↦ not_lt.mpr h.2.le (hp_pos_0a x hx0a)) |>.1
    · exact hyBara_pos
    · have hxaL : x ∈ Ioo a L := ⟨hax, hxz₂.trans hz₂.2⟩
      have hdiv : yBar x / p x < 0 := by
        simpa [hyBarz₂] using hmono2 hxaL hz₂ hxz₂
      exact (div_neg_iff.mp hdiv).resolve_right
        (fun h ↦ not_lt.mpr h.2.le (hp_neg_aL x hxaL)) |>.1
  have hyBar_neg_z₂L : ∀ x ∈ Ioc z₂ L, yBar x < 0 := by
    rintro x ⟨hz₂x, hxL⟩
    rcases eq_or_lt_of_le hxL with rfl | hxltL
    · exact hyBarL_neg
    · have hxaL : x ∈ Ioo a L := ⟨hz₂.1.trans hz₂x, hxltL⟩
      have hdiv : 0 < yBar x / p x := by
        simpa [hyBarz₂] using hmono2 hz₂ hxaL hz₂x
      exact (div_pos_iff.mp hdiv).resolve_left
        (fun h ↦ not_lt.mpr h.2.le (hp_neg_aL x hxaL)) |>.1
  have hdyBarz₂ : deriv yBar z₂ < 0 := by
    have hWz₂ := hW_all z₂
    rw [hillWronskian_apply, hyBarz₂, mul_zero, sub_zero] at hWz₂
    by_contra hge
    push Not at hge
    have hle : p z₂ * deriv yBar z₂ ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (hp_neg_aL z₂ hz₂).le hge
    linarith
  have hspec : ∀ x, yBar (x + L) = yBar x + θ * p x :=
    floquetShift_spec hL hQ hperQ hp hperp hp_ne hyBar
      (by rw [hillWronskian_normalizedFloquetSol]; exact one_ne_zero)
  have hyBar_z₁L : yBar (z₁ + L) = θ * p z₁ := by
    rw [hspec z₁, hyBarz₁, zero_add]
  have hpz₁ : 0 < p z₁ := hp_pos_0a z₁ hz₁
  refine ⟨z₁, hz₁, z₂, hz₂, hyBarz₁, hyBarz₂, hyBar_neg_0z₁, hyBar_pos_z₁z₂, hyBar_neg_z₂L,
    hdyBarz₂, hyBar_z₁L, hpz₁, ?_, ?_⟩
  · intro hθ_pos
    have hyBar_z₁L_pos : 0 < yBar (z₁ + L) := by
      rw [hyBar_z₁L]
      exact mul_pos hθ_pos hpz₁
    exact exists_zero_of_sign_change (by linarith [hz₁.1]) hyBar.1.continuous
      hyBarL_neg hyBar_z₁L_pos
  · intro hθ_neg x hx
    rcases le_or_gt x L with hxL | hLx
    · exact hyBar_neg_z₂L x ⟨hx.1, hxL⟩
    · rcases eq_or_lt_of_le hx.2 with rfl | hxz₁L
      · rw [hyBar_z₁L]
        exact mul_neg_of_neg_of_pos hθ_neg hpz₁
      · have ht_ico : x - L ∈ Ico 0 z₁ := ⟨by linarith, by linarith⟩
        have ht_0a : x - L ∈ Ioo 0 a := ⟨by linarith, (by linarith : x - L < z₁).trans hz₁.2⟩
        have hyBart : yBar (x - L) < 0 := hyBar_neg_0z₁ (x - L) ht_ico
        have hpt : 0 < p (x - L) := hp_pos_0a (x - L) ht_0a
        have hxt : yBar x = yBar (x - L) + θ * p (x - L) := by
          simpa [sub_add_cancel] using hspec (x - L)
        rw [hxt]
        nlinarith

/-! ### 5. Picone's identity and Dirichlet nodal rigidity -/

private theorem nhdsWithin_Ioo_neBot_left {a b : ℝ} (hab : a < b) : (𝓝[Ioo a b] a).NeBot := by
  have heq : 𝓝[Ioo a b] a = 𝓝[Ioi a] a := by
    rw [← Ioi_inter_Iio, inter_comm,
      nhdsWithin_inter_of_mem (nhdsWithin_le_nhds (Iio_mem_nhds hab))]
  rw [heq]
  infer_instance

private theorem nhdsWithin_Ioo_neBot_right {a b : ℝ} (hab : a < b) : (𝓝[Ioo a b] b).NeBot := by
  have heq : 𝓝[Ioo a b] b = 𝓝[Iio b] b := by
    rw [← Ioi_inter_Iio, nhdsWithin_inter_of_mem (nhdsWithin_le_nhds (Ioi_mem_nhds hab))]
  rw [heq]
  infer_instance

private theorem picone_eq_on_Icc {a b : ℝ} {q v : ℝ → ℝ} (hab : a < b)
    (hq : ContinuousOn q (Icc a b)) (hv : ContDiff ℝ 2 v)
    (hveq : ∀ x ∈ Ioo a b, -iteratedDeriv 2 v x + q x * v x = 0) :
    ∀ x ∈ Icc a b, -iteratedDeriv 2 v x + q x * v x = 0 := by
  have hcont_d2 : Continuous (iteratedDeriv 2 v) :=
    hv.continuous_iteratedDeriv 2 le_rfl
  have hcont : ContinuousOn (fun x ↦ -iteratedDeriv 2 v x + q x * v x) (Icc a b) :=
    (hcont_d2.neg.continuousOn).add (hq.mul hv.continuous.continuousOn)
  intro x hx
  rcases eq_or_lt_of_le hx.1 with rfl | hxa
  · have hlim' : Tendsto (fun t ↦ -iteratedDeriv 2 v t + q t * v t) (𝓝[Ioo a b] a)
        (𝓝 (-iteratedDeriv 2 v a + q a * v a)) :=
      (hcont a hx).mono_left (nhdsWithin_mono a Ioo_subset_Icc_self)
    have hev : ∀ᶠ t in 𝓝[Ioo a b] a, -iteratedDeriv 2 v t + q t * v t = 0 :=
      eventually_mem_nhdsWithin.mono fun t ht ↦ hveq t ht
    have : (𝓝[Ioo a b] a).NeBot := nhdsWithin_Ioo_neBot_left hab
    exact tendsto_nhds_unique hlim' (tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm))
  · rcases eq_or_lt_of_le hx.2 with rfl | hxb
    · have hlim' : Tendsto (fun t ↦ -iteratedDeriv 2 v t + q t * v t) (𝓝[Ioo a x] x)
          (𝓝 (-iteratedDeriv 2 v x + q x * v x)) :=
        (hcont x hx).mono_left (nhdsWithin_mono x Ioo_subset_Icc_self)
      have hev : ∀ᶠ t in 𝓝[Ioo a x] x, -iteratedDeriv 2 v t + q t * v t = 0 :=
        eventually_mem_nhdsWithin.mono fun t ht ↦ hveq t ht
      have : (𝓝[Ioo a x] x).NeBot := nhdsWithin_Ioo_neBot_right hxa
      exact tendsto_nhds_unique hlim' (tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm))
    · exact hveq x ⟨hxa, hxb⟩

private theorem picone_deriv_ne_zero_left {a b : ℝ} {q v : ℝ → ℝ} (hab : a < b)
    (hq : ContinuousOn q (Icc a b)) (hv : ContDiff ℝ 2 v)
    (hveq : ∀ x ∈ Icc a b, -iteratedDeriv 2 v x + q x * v x = 0)
    (hvne : ∀ x ∈ Ioo a b, v x ≠ 0) (hva : v a = 0) :
    deriv v a ≠ 0 := by
  intro hdva
  obtain ⟨C, hC⟩ := isCompact_Icc.bddAbove_image (hq.norm (s := Icc a b))
  have hv_diff : Differentiable ℝ v := (contDiff_two_iff_deriv.mp hv).1
  have hdv_diff : Differentiable ℝ (deriv v) :=
    (contDiff_two_iff_deriv.mp hv).2.differentiable (by norm_num)
  have hbound : ∀ s ∈ Icc a b, ‖deriv (deriv v) s‖ ≤ C * ‖v s‖ := by
    intro s hs
    have heq : deriv (deriv v) s = q s * v s := by
      rw [← iteratedDeriv_two_eq_deriv_deriv]
      linarith [hveq s hs]
    rw [heq, norm_mul]
    exact mul_le_mul_of_nonneg_right (hC ⟨s, hs, rfl⟩) (norm_nonneg _)
  let m := (a + b) / 2
  have hm : m ∈ Ioo a b := by
    dsimp [m]
    exact ⟨by linarith, by linarith⟩
  have hgron := TauCeti.max_norm_le_exp_of_second_order
    (fun s _ ↦ (hv_diff s).hasDerivAt.hasDerivWithinAt)
    (fun s _ ↦ (hdv_diff s).hasDerivAt.hasDerivWithinAt)
    hbound ⟨hm.1.le, hm.2.le⟩
  rw [hva, hdva, norm_zero, max_self, zero_mul] at hgron
  have hvm : v m = 0 := norm_le_zero_iff.mp ((le_max_left _ _).trans hgron)
  exact hvne m hm hvm

private theorem picone_deriv_ne_zero_right {a b : ℝ} {q v : ℝ → ℝ} (hab : a < b)
    (hq : ContinuousOn q (Icc a b)) (hv : ContDiff ℝ 2 v)
    (hveq : ∀ x ∈ Icc a b, -iteratedDeriv 2 v x + q x * v x = 0)
    (hvne : ∀ x ∈ Ioo a b, v x ≠ 0) (hvb : v b = 0) :
    deriv v b ≠ 0 := by
  let vR : ℝ → ℝ := fun t ↦ v (a + b - t)
  let qR : ℝ → ℝ := fun t ↦ q (a + b - t)
  have hvR : ContDiff ℝ 2 vR :=
    hv.comp ((contDiff_const.add contDiff_const).sub contDiff_id)
  have hqR : ContinuousOn qR (Icc a b) := by
    refine hq.comp ((continuous_const.sub continuous_id).continuousOn) fun t ht ↦ ?_
    exact ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hv_diff : Differentiable ℝ v := (contDiff_two_iff_deriv.mp hv).1
  have hdv_diff : Differentiable ℝ (deriv v) :=
    (contDiff_two_iff_deriv.mp hv).2.differentiable (by norm_num)
  have hdvR_eq : deriv vR = fun t ↦ -deriv v (a + b - t) := by
    ext t
    have h1 : HasDerivAt (fun s : ℝ ↦ a + b - s) (-1) t := by
      simpa using ((hasDerivAt_id t).const_sub (a + b))
    have h2 := (hv_diff (a + b - t)).hasDerivAt.comp t h1
    exact h2.deriv.trans (by ring)
  have hvReq : ∀ t ∈ Icc a b, -iteratedDeriv 2 vR t + qR t * vR t = 0 := by
    intro t ht
    rw [iteratedDeriv_two_eq_deriv_deriv, hdvR_eq]
    have h1 : HasDerivAt (fun s : ℝ ↦ a + b - s) (-1) t := by
      simpa using ((hasDerivAt_id t).const_sub (a + b))
    have h2 := ((hdv_diff (a + b - t)).hasDerivAt.comp t h1).neg
    have h3 : deriv (fun s ↦ -deriv v (a + b - s)) t = deriv (deriv v) (a + b - t) :=
      h2.deriv.trans (by ring)
    rw [h3, ← iteratedDeriv_two_eq_deriv_deriv]
    have hmem : a + b - t ∈ Icc a b := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    exact hveq (a + b - t) hmem
  have hvRne : ∀ t ∈ Ioo a b, vR t ≠ 0 := by
    intro t ht
    exact hvne (a + b - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hvRa : vR a = 0 := by
    simp [vR, hvb]
  have hdvRa := picone_deriv_ne_zero_left hab hqR hvR hvReq hvRne hvRa
  rw [hdvR_eq] at hdvRa
  simpa [vR] using hdvRa

private theorem picone_boundary_tendsto_left {a b : ℝ} {q u v : ℝ → ℝ} (hab : a < b)
    (hq : ContinuousOn q (Icc a b)) (hv : ContDiff ℝ 2 v)
    (hveq : ∀ x ∈ Icc a b, -iteratedDeriv 2 v x + q x * v x = 0)
    (hvne : ∀ x ∈ Ioo a b, v x ≠ 0) (hu : ContDiff ℝ 1 u) (hua : u a = 0) :
    Tendsto (fun x ↦ u x ^ 2 * deriv v x / v x) (𝓝[>] a) (𝓝 0) := by
  have hu_diff : Differentiable ℝ u := hu.differentiable (by norm_num)
  have hv_diff : Differentiable ℝ v := (contDiff_two_iff_deriv.mp hv).1
  have hdv_cont : Continuous (deriv v) := (contDiff_two_iff_deriv.mp hv).2.continuous
  have hlim_u : Tendsto u (𝓝[>] a) (𝓝 0) := by
    rw [← hua]
    exact hu.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hlim_dv : Tendsto (deriv v) (𝓝[>] a) (𝓝 (deriv v a)) :=
    hdv_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hlim_div : ∃ L : ℝ, Tendsto (fun x ↦ u x / v x) (𝓝[>] a) (𝓝 L) := by
    by_cases hva : v a = 0
    · have hdva : deriv v a ≠ 0 := picone_deriv_ne_zero_left hab hq hv hveq hvne hva
      refine ⟨deriv u a / deriv v a, ?_⟩
      have hlu : Tendsto (fun x ↦ (x - a)⁻¹ • (u x - u a)) (𝓝[>] a) (𝓝 (deriv u a)) :=
        (hasDerivAt_iff_tendsto_slope.mp (hu_diff a).hasDerivAt).mono_left
          (nhdsWithin_mono a fun _ h ↦ ne_of_gt h)
      have hlv : Tendsto (fun x ↦ (x - a)⁻¹ • (v x - v a)) (𝓝[>] a) (𝓝 (deriv v a)) :=
        (hasDerivAt_iff_tendsto_slope.mp (hv_diff a).hasDerivAt).mono_left
          (nhdsWithin_mono a fun _ h ↦ ne_of_gt h)
      refine (hlu.div hlv hdva).congr' ?_
      filter_upwards [Ioo_mem_nhdsGT hab] with x hx
      have hxa : x - a ≠ 0 := sub_ne_zero.mpr hx.1.ne'
      simp only [Pi.div_apply, hua, hva, sub_zero, smul_eq_mul]
      field_simp
    · refine ⟨0, ?_⟩
      have hdiv0 := hlim_u.div
        (hv.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) hva
      rw [zero_div] at hdiv0
      exact hdiv0
  obtain ⟨L, hL⟩ := hlim_div
  have hprod : Tendsto (fun x ↦ u x * (u x / v x) * deriv v x) (𝓝[>] a) (𝓝 (0 * L * deriv v a)) :=
    (hlim_u.mul hL).mul hlim_dv
  rw [zero_mul, zero_mul] at hprod
  refine hprod.congr fun x ↦ ?_
  ring

private theorem picone_boundary_tendsto_right {a b : ℝ} {q u v : ℝ → ℝ} (hab : a < b)
    (hq : ContinuousOn q (Icc a b)) (hv : ContDiff ℝ 2 v)
    (hveq : ∀ x ∈ Icc a b, -iteratedDeriv 2 v x + q x * v x = 0)
    (hvne : ∀ x ∈ Ioo a b, v x ≠ 0) (hu : ContDiff ℝ 1 u) (hub : u b = 0) :
    Tendsto (fun x ↦ u x ^ 2 * deriv v x / v x) (𝓝[<] b) (𝓝 0) := by
  have hu_diff : Differentiable ℝ u := hu.differentiable (by norm_num)
  have hv_diff : Differentiable ℝ v := (contDiff_two_iff_deriv.mp hv).1
  have hdv_cont : Continuous (deriv v) := (contDiff_two_iff_deriv.mp hv).2.continuous
  have hlim_u : Tendsto u (𝓝[<] b) (𝓝 0) := by
    rw [← hub]
    exact hu.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hlim_dv : Tendsto (deriv v) (𝓝[<] b) (𝓝 (deriv v b)) :=
    hdv_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hlim_div : ∃ L : ℝ, Tendsto (fun x ↦ u x / v x) (𝓝[<] b) (𝓝 L) := by
    by_cases hvb : v b = 0
    · have hdvb : deriv v b ≠ 0 := picone_deriv_ne_zero_right hab hq hv hveq hvne hvb
      refine ⟨deriv u b / deriv v b, ?_⟩
      have hlu : Tendsto (fun x ↦ (x - b)⁻¹ • (u x - u b)) (𝓝[<] b) (𝓝 (deriv u b)) :=
        (hasDerivAt_iff_tendsto_slope.mp (hu_diff b).hasDerivAt).mono_left
          (nhdsWithin_mono b fun _ h ↦ ne_of_lt h)
      have hlv : Tendsto (fun x ↦ (x - b)⁻¹ • (v x - v b)) (𝓝[<] b) (𝓝 (deriv v b)) :=
        (hasDerivAt_iff_tendsto_slope.mp (hv_diff b).hasDerivAt).mono_left
          (nhdsWithin_mono b fun _ h ↦ ne_of_lt h)
      refine (hlu.div hlv hdvb).congr' ?_
      filter_upwards [Ioo_mem_nhdsLT hab] with x hx
      have hxb : x - b ≠ 0 := sub_ne_zero.mpr hx.2.ne
      simp only [Pi.div_apply, hub, hvb, sub_zero, smul_eq_mul]
      field_simp
    · refine ⟨0, ?_⟩
      have hdiv0 := hlim_u.div
        (hv.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) hvb
      rw [zero_div] at hdiv0
      exact hdiv0
  obtain ⟨L, hL⟩ := hlim_div
  have hprod : Tendsto (fun x ↦ u x * (u x / v x) * deriv v x) (𝓝[<] b) (𝓝 (0 * L * deriv v b)) :=
    (hlim_u.mul hL).mul hlim_dv
  rw [zero_mul, zero_mul] at hprod
  refine hprod.congr fun x ↦ ?_
  ring

private theorem picone_subinterval_identity {a b α β : ℝ} {q u v : ℝ → ℝ}
    (hq : ContinuousOn q (Icc a b)) (hv : ContDiff ℝ 2 v)
    (hveq : ∀ x ∈ Ioo a b, -iteratedDeriv 2 v x + q x * v x = 0)
    (hvne : ∀ x ∈ Ioo a b, v x ≠ 0) (hu : ContDiff ℝ 1 u)
    (haα : a < α) (hαβ : α ≤ β) (hβb : β < b) :
    (∫ x in α..β, (deriv u x ^ 2 + q x * u x ^ 2)) =
      (∫ x in α..β, (deriv u x - u x * deriv v x / v x) ^ 2) +
        (u β ^ 2 * deriv v β / v β - u α ^ 2 * deriv v α / v α) := by
  have hu_diff : Differentiable ℝ u := hu.differentiable (by norm_num)
  have hdu_cont : Continuous (deriv u) := hu.continuous_deriv (by norm_num)
  have hv_diff : Differentiable ℝ v := (contDiff_two_iff_deriv.mp hv).1
  have hdv_diff : Differentiable ℝ (deriv v) :=
    (contDiff_two_iff_deriv.mp hv).2.differentiable (by norm_num)
  have hdv_cont : Continuous (deriv v) := (contDiff_two_iff_deriv.mp hv).2.continuous
  have hsub : Icc α β ⊆ Ioo a b := fun x hx ↦ ⟨haα.trans_le hx.1, hx.2.trans_lt hβb⟩
  have hsub_icc : Icc α β ⊆ Icc a b := fun x hx ↦ Ioo_subset_Icc_self (hsub hx)
  have huIcc : uIcc α β = Icc α β := uIcc_of_le hαβ
  have hderiv : ∀ x ∈ Icc α β,
      HasDerivAt (fun t ↦ u t ^ 2 * deriv v t / v t)
        ((deriv u x ^ 2 + q x * u x ^ 2) - (deriv u x - u x * deriv v x / v x) ^ 2) x := by
    intro x hx
    have hxoo : x ∈ Ioo a b := hsub hx
    have hvx : v x ≠ 0 := hvne x hxoo
    have hd2v : deriv (deriv v) x = q x * v x := by
      rw [← iteratedDeriv_two_eq_deriv_deriv]
      linarith [hveq x hxoo]
    have hd_num : HasDerivAt (fun t ↦ u t ^ 2 * deriv v t)
        (2 * u x * deriv u x * deriv v x + u x ^ 2 * (q x * v x)) x := by
      have h1 := ((hu_diff x).hasDerivAt.pow 2).mul (hdv_diff x).hasDerivAt
      rw [hd2v] at h1
      convert h1 using 1
      simp only [Nat.add_one_sub_one, pow_one, Pi.pow_apply]
      ring
    have hd_quot := hd_num.div (hv_diff x).hasDerivAt hvx
    convert hd_quot using 1
    field_simp
    ring
  have hf_int : IntervalIntegrable (fun x ↦ deriv u x ^ 2 + q x * u x ^ 2) volume α β := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [huIcc]
    exact ((hdu_cont.pow 2).continuousOn).add
      ((hq.mono hsub_icc).mul ((hu.continuous.pow 2).continuousOn))
  have hg_int :
      IntervalIntegrable (fun x ↦ (deriv u x - u x * deriv v x / v x) ^ 2) volume α β := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [huIcc]
    have hdiv_cont : ContinuousOn (fun x ↦ u x * deriv v x / v x) (Icc α β) :=
      ((hu.continuous.mul hdv_cont).continuousOn).div hv.continuous.continuousOn
        fun x hx ↦ hvne x (hsub hx)
    exact ((hdu_cont.continuousOn).sub hdiv_cont).pow 2
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x hx ↦ hderiv x (huIcc ▸ hx)) (hf_int.sub hg_int)
  rw [intervalIntegral.integral_sub hf_int hg_int] at hftc
  linarith

/-- **Picone's inequality and Dirichlet nodal rigidity.** Let `v` be a `C²` solution of
`-v'' + q v = 0` on `(a, b)` that does not vanish on `(a, b)`. For every `C¹` function `u`
vanishing at both endpoints `a` and `b`, the quadratic form `∫ x in a..b, (u'(x)² + q(x) u(x)²)`
is nonnegative, and vanishes only if `u` is a constant multiple of `v` on `[a, b]`. -/
theorem picone_nonneg_and_rigidity {a b : ℝ} {q u v : ℝ → ℝ}
    (hab : a < b) (hq : ContinuousOn q (Set.Icc a b))
    (hv : ContDiff ℝ 2 v)
    (hveq : ∀ x ∈ Set.Ioo a b, -iteratedDeriv 2 v x + q x * v x = 0)
    (hvne : ∀ x ∈ Set.Ioo a b, v x ≠ 0)
    (hu : ContDiff ℝ 1 u) (hua : u a = 0) (hub : u b = 0) :
    (0 ≤ ∫ x in a..b, (deriv u x ^ 2 + q x * u x ^ 2)) ∧
      ((∫ x in a..b, (deriv u x ^ 2 + q x * u x ^ 2) ≤ 0) →
        ∃ c : ℝ, ∀ x ∈ Set.Icc a b, u x = c * v x) := by
  have hveq_icc : ∀ x ∈ Icc a b, -iteratedDeriv 2 v x + q x * v x = 0 :=
    picone_eq_on_Icc hab hq hv hveq
  have hlim_a := picone_boundary_tendsto_left hab hq hv hveq_icc hvne hu hua
  have hlim_b := picone_boundary_tendsto_right hab hq hv hveq_icc hvne hu hub
  let δ : ℕ → ℝ := fun n ↦ (b - a) / (2 * ((n : ℝ) + 2))
  let α : ℕ → ℝ := fun n ↦ a + δ n
  let β : ℕ → ℝ := fun n ↦ b - δ n
  have hδ_pos : ∀ n : ℕ, 0 < δ n := fun n ↦ by
    dsimp [δ]
    positivity
  have hαβ_lt : ∀ n : ℕ, α n < β n := by
    intro n
    dsimp [α, β, δ]
    have hn : (4 : ℝ) ≤ 2 * ((n : ℝ) + 2) := by
      have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      linarith
    have hdiv : (b - a) / (2 * ((n : ℝ) + 2)) ≤ (b - a) / 4 :=
      div_le_div_of_nonneg_left (sub_nonneg.mpr hab.le) (by norm_num) hn
    linarith
  have hδ_tendsto : Tendsto δ atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ (n : ℝ) + 2) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    have h2 : Tendsto (fun n : ℕ ↦ 2 * ((n : ℝ) + 2)) atTop atTop :=
      h1.const_mul_atTop (by norm_num)
    simpa [δ] using tendsto_const_nhds.div_atTop h2
  have hα_gt : Tendsto α atTop (𝓝[>] a) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Eventually.of_forall fun n ↦ ?_⟩
    · simpa [α] using tendsto_const_nhds.add hδ_tendsto
    · change a < α n
      dsimp [α]
      linarith [hδ_pos n]
  have hβ_lt : Tendsto β atTop (𝓝[<] b) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Eventually.of_forall fun n ↦ ?_⟩
    · simpa [β] using tendsto_const_nhds.sub hδ_tendsto
    · change β n < b
      dsimp [β]
      linarith [hδ_pos n]
  let f : ℝ → ℝ := fun x ↦ deriv u x ^ 2 + q x * u x ^ 2
  have hdu_cont : Continuous (deriv u) := hu.continuous_deriv (by norm_num)
  have hf_cont : ContinuousOn f (Icc a b) :=
    ((hdu_cont.pow 2).continuousOn).add (hq.mul ((hu.continuous.pow 2).continuousOn))
  have hf_int_sub : ∀ {s t : ℝ}, s ∈ Icc a b → t ∈ Icc a b → IntervalIntegrable f volume s t :=
    fun hs ht ↦ (hf_cont.mono (uIcc_subset_Icc hs ht)).intervalIntegrable
  have hf_prim : ContinuousOn (fun t ↦ ∫ x in a..t, f x) (Icc a b) := by
    rw [continuousOn_iff_continuous_domRestrict]
    rw [continuous_iff_continuousAt]
    rintro ⟨t, ht⟩
    rw [Metric.continuousAt_iff]
    obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image (hf_cont.norm (s := Icc a b))
    have hMnn : 0 ≤ M := (norm_nonneg (f a)).trans (hM ⟨a, ⟨le_rfl, hab.le⟩, rfl⟩)
    intro ε hε
    refine ⟨ε / (M + 1), div_pos hε (by linarith), ?_⟩
    rintro ⟨s, hs⟩ hdist
    rw [Subtype.dist_eq, Real.dist_eq] at hdist
    have hdiff_int : (∫ x in a..s, f x) - (∫ x in a..t, f x) = ∫ x in t..s, f x := by
      have hadj := intervalIntegral.integral_add_adjacent_intervals
        (hf_int_sub ⟨le_rfl, hab.le⟩ ht) (hf_int_sub ht hs)
      linarith
    rw [Set.domRestrict_apply, Set.domRestrict_apply, Real.dist_eq, hdiff_int]
    have hbound : ‖∫ x in t..s, f x‖ ≤ M * |s - t| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun x hx ↦ ?_
      exact hM ⟨x, uIcc_subset_Icc ht hs (uIoc_subset_uIcc hx), rfl⟩
    calc
      ‖∫ x in t..s, f x‖ ≤ M * |s - t| := hbound
      _ < (M + 1) * (ε / (M + 1)) := by
        nlinarith [abs_nonneg (s - t)]
      _ = ε := mul_div_cancel₀ _ (by linarith)
  have hf_lim : Tendsto (fun n ↦ ∫ x in α n..β n, f x) atTop (𝓝 (∫ x in a..b, f x)) := by
    have hα_icc : ∀ n, α n ∈ Icc a b := fun n ↦
      ⟨show a ≤ α n from by dsimp [α]; linarith [hδ_pos n],
        (hαβ_lt n).le.trans (show β n ≤ b from by dsimp [β]; linarith [hδ_pos n])⟩
    have hβ_icc : ∀ n, β n ∈ Icc a b := fun n ↦
      ⟨(show a ≤ α n from by dsimp [α]; linarith [hδ_pos n]).trans (hαβ_lt n).le,
        show β n ≤ b from by dsimp [β]; linarith [hδ_pos n]⟩
    have hsplit : ∀ n, (∫ x in α n..β n, f x) = (∫ x in a..β n, f x) - (∫ x in a..α n, f x) := by
      intro n
      have hadj := intervalIntegral.integral_add_adjacent_intervals
        (hf_int_sub ⟨le_rfl, hab.le⟩ (hα_icc n)) (hf_int_sub (hα_icc n) (hβ_icc n))
      linarith
    simp_rw [hsplit]
    have hβ_tend : Tendsto (fun n ↦ ∫ x in a..β n, f x) atTop (𝓝 (∫ x in a..b, f x)) :=
      (hf_prim b ⟨hab.le, le_rfl⟩).tendsto.comp
        (tendsto_nhdsWithin_iff.mpr
          ⟨hβ_lt.mono_right nhdsWithin_le_nhds, Eventually.of_forall hβ_icc⟩)
    have hα_tend : Tendsto (fun n ↦ ∫ x in a..α n, f x) atTop (𝓝 (∫ x in a..a, f x)) :=
      (hf_prim a ⟨le_rfl, hab.le⟩).tendsto.comp
        (tendsto_nhdsWithin_iff.mpr
          ⟨hα_gt.mono_right nhdsWithin_le_nhds, Eventually.of_forall hα_icc⟩)
    simpa using hβ_tend.sub hα_tend
  let g : ℝ → ℝ := fun x ↦ (deriv u x - u x * deriv v x / v x) ^ 2
  have hident : ∀ n, (∫ x in α n..β n, f x) =
      (∫ x in α n..β n, g x) + (u (β n) ^ 2 * deriv v (β n) / v (β n) -
        u (α n) ^ 2 * deriv v (α n) / v (α n)) := fun n ↦
    picone_subinterval_identity hq hv hveq hvne hu
      (show a < α n from by dsimp [α]; linarith [hδ_pos n])
      (hαβ_lt n).le
      (show β n < b from by dsimp [β]; linarith [hδ_pos n])
  have hbdry_tend : Tendsto (fun n ↦ u (β n) ^ 2 * deriv v (β n) / v (β n) -
      u (α n) ^ 2 * deriv v (α n) / v (α n)) atTop (𝓝 0) := by
    simpa using (hlim_b.comp hβ_lt).sub (hlim_a.comp hα_gt)
  have hg_lim : Tendsto (fun n ↦ ∫ x in α n..β n, g x) atTop (𝓝 (∫ x in a..b, f x)) := by
    have hsub_eq : (fun n ↦ ∫ x in α n..β n, g x) =
        fun n ↦ (∫ x in α n..β n, f x) - (u (β n) ^ 2 * deriv v (β n) / v (β n) -
          u (α n) ^ 2 * deriv v (α n) / v (α n)) := by
      ext n
      linarith [hident n]
    rw [hsub_eq]
    simpa using hf_lim.sub hbdry_tend
  refine ⟨?_, ?_⟩
  · refine ge_of_tendsto' hg_lim fun n ↦ ?_
    exact intervalIntegral.integral_nonneg (hαβ_lt n).le fun _ _ ↦ sq_nonneg _
  · intro hnonpos
    have hg_zero_on : ∀ x ∈ Ioo a b, g x = 0 := by
      intro x hx
      have hα_ev : ∀ᶠ n in atTop, α n < x :=
        (hα_gt.mono_right nhdsWithin_le_nhds).eventually (Iio_mem_nhds hx.1)
      have hle_ev : ∀ᶠ n in atTop, (0 : ℝ) ≤ ∫ t in α n..β n, g t :=
        Eventually.of_forall fun n ↦
          intervalIntegral.integral_nonneg (hαβ_lt n).le fun _ _ ↦ sq_nonneg _
      have hlim0 : ∫ x in a..b, f x = 0 :=
        le_antisymm hnonpos (ge_of_tendsto hg_lim hle_ev)
      let m := (x + b) / 2
      have hxm : x < m := by
        dsimp [m]
        linarith [hx.2]
      have hmb : m < b := by
        dsimp [m]
        linarith [hx.2]
      have hm_ev : ∀ᶠ n in atTop, m < β n :=
        (hβ_lt.mono_right nhdsWithin_le_nhds).eventually (Ioi_mem_nhds hmb)
      have hmono_ev : ∀ᶠ n in atTop, (∫ t in x..m, g t) ≤ ∫ t in α n..β n, g t := by
        filter_upwards [hα_ev, hm_ev] with n hαn hβn
        have hg_cont_n : ContinuousOn g (Icc (α n) (β n)) := by
          have hsub_n : Icc (α n) (β n) ⊆ Ioo a b := fun t ht ↦
            ⟨(show a < α n from by dsimp [α]; linarith [hδ_pos n]).trans_le ht.1,
              ht.2.trans_lt (show β n < b from by dsimp [β]; linarith [hδ_pos n])⟩
          have hdv_cont : Continuous (deriv v) := (contDiff_two_iff_deriv.mp hv).2.continuous
          exact ((hdu_cont.continuousOn).sub (((hu.continuous.mul hdv_cont).continuousOn).div
            hv.continuous.continuousOn fun t ht ↦ hvne t (hsub_n ht))).pow 2
        have hint1 : IntervalIntegrable g volume (α n) x :=
          (hg_cont_n.mono (uIcc_subset_Icc ⟨le_rfl, (hαβ_lt n).le⟩
            ⟨hαn.le, (hxm.trans hβn).le⟩)).intervalIntegrable
        have hint2 : IntervalIntegrable g volume x m :=
          (hg_cont_n.mono (uIcc_subset_Icc ⟨hαn.le, (hxm.trans hβn).le⟩
            ⟨(hαn.trans hxm).le, hβn.le⟩)).intervalIntegrable
        have hint3 : IntervalIntegrable g volume m (β n) :=
          (hg_cont_n.mono (uIcc_subset_Icc ⟨(hαn.trans hxm).le, hβn.le⟩
            ⟨(hαβ_lt n).le, le_rfl⟩)).intervalIntegrable
        have h1 := intervalIntegral.integral_add_adjacent_intervals hint1 hint2
        have h2 := intervalIntegral.integral_add_adjacent_intervals (hint1.trans hint2) hint3
        have hn1 : 0 ≤ ∫ t in α n..x, g t :=
          intervalIntegral.integral_nonneg hαn.le fun _ _ ↦ sq_nonneg _
        have hn3 : 0 ≤ ∫ t in m..β n, g t :=
          intervalIntegral.integral_nonneg hβn.le fun _ _ ↦ sq_nonneg _
        linarith
      have hxm_le0 : (∫ t in x..m, g t) ≤ 0 :=
        hlim0 ▸ le_of_tendsto_of_tendsto tendsto_const_nhds hg_lim hmono_ev
      have hxm_ge0 : 0 ≤ ∫ t in x..m, g t :=
        intervalIntegral.integral_nonneg hxm.le fun _ _ ↦ sq_nonneg _
      have hxm_eq0 : (∫ t in x..m, g t) = 0 := le_antisymm hxm_le0 hxm_ge0
      have hg_cont_xm : ContinuousOn g (Icc x m) := by
        have hsub_xm : Icc x m ⊆ Ioo a b := fun t ht ↦
          ⟨hx.1.trans_le ht.1, ht.2.trans_lt hmb⟩
        have hdv_cont : Continuous (deriv v) := (contDiff_two_iff_deriv.mp hv).2.continuous
        exact ((hdu_cont.continuousOn).sub (((hu.continuous.mul hdv_cont).continuousOn).div
          hv.continuous.continuousOn fun t ht ↦ hvne t (hsub_xm ht))).pow 2
      rw [intervalIntegral.integral_of_le hxm.le, ← integral_Icc_eq_integral_Ioc] at hxm_eq0
      have hae := (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _)
        hg_cont_xm.integrableOn_Icc).mp hxm_eq0
      by_contra hgx_ne
      have hgx_pos : 0 < g x := lt_of_le_of_ne (sq_nonneg _) (Ne.symm hgx_ne)
      have hev_pos : {t | 0 < g t} ∈ 𝓝[Icc x m] x :=
        (hg_cont_xm x ⟨le_rfl, hxm.le⟩).eventually (Ioi_mem_nhds hgx_pos)
      rw [Metric.mem_nhdsWithin_iff] at hev_pos
      obtain ⟨δ, hδ_pos, hδ_sub⟩ := hev_pos
      let r := min m (x + δ / 2)
      have hxr : x < r := lt_min hxm (by linarith)
      have hsub_null : Ioo x r ⊆ {t | g t ≠ 0} ∩ Icc x m := by
        intro t ht
        have ht_icc : t ∈ Icc x m := ⟨ht.1.le, ht.2.le.trans (min_le_left _ _)⟩
        have ht_dist : dist t x < δ := by
          rw [Real.dist_eq, abs_of_pos (sub_pos.mpr ht.1)]
          have htr : t < x + δ / 2 := ht.2.trans_le (min_le_right _ _)
          linarith
        exact ⟨ne_of_gt (hδ_sub ⟨ht_dist, ht_icc⟩), ht_icc⟩
      have hnull : volume ({t | g t ≠ 0} ∩ Icc x m) = 0 := by
        have h0 := ae_iff.mp hae
        rwa [Measure.restrict_apply' measurableSet_Icc] at h0
      have hvol0 : volume (Ioo x r) = 0 := measure_mono_null hsub_null hnull
      rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at hvol0
      linarith
    have hu_diff : Differentiable ℝ u := hu.differentiable (by norm_num)
    have hv_diff : Differentiable ℝ v := (contDiff_two_iff_deriv.mp hv).1
    have hconst_ioo : ∃ c : ℝ, ∀ x ∈ Ioo a b, u x / v x = c := by
      have hzero_deriv : ∀ x ∈ Ioo a b, deriv (fun t ↦ u t / v t) x = 0 := by
        intro x hx
        have hvx : v x ≠ 0 := hvne x hx
        have hd : HasDerivAt (fun t ↦ u t / v t)
            ((deriv u x * v x - u x * deriv v x) / v x ^ 2) x :=
          (hu_diff x).hasDerivAt.div (hv_diff x).hasDerivAt hvx
        rw [hd.deriv]
        have hgx : deriv u x - u x * deriv v x / v x = 0 := sq_eq_zero_iff.mp (hg_zero_on x hx)
        have hnum : deriv u x * v x - u x * deriv v x = 0 := by
          have h1 := congrArg (fun r ↦ r * v x) hgx
          simp only [sub_mul, div_mul_cancel₀ _ hvx, zero_mul] at h1
          exact h1
        rw [hnum, zero_div]
      have hdiff_ioo : DifferentiableOn ℝ (fun t ↦ u t / v t) (Ioo a b) := fun x hx ↦
        ((hu_diff x).div (hv_diff x) (hvne x hx)).differentiableWithinAt
      obtain ⟨m, hm⟩ : (Ioo a b).Nonempty := ⟨(a + b) / 2, ⟨by linarith, by linarith⟩⟩
      refine ⟨u m / v m, fun x hx ↦ ?_⟩
      exact (convex_Ioo a b).is_const_of_fderivWithin_eq_zero hdiff_ioo (fun y hy ↦ by
        have hwithin : derivWithin (fun t ↦ u t / v t) (Ioo a b) y = 0 := by
          rw [derivWithin_of_mem_nhds (Ioo_mem_nhds hy.1 hy.2)]
          exact hzero_deriv y hy
        ext
        simp [fderivWithin_derivWithin, hwithin]) hx hm
    obtain ⟨c, hc⟩ := hconst_ioo
    refine ⟨c, ?_⟩
    have heq_ioo : EqOn u (fun x ↦ c * v x) (Ioo a b) := by
      intro x hx
      exact (div_eq_iff (hvne x hx)).mp (hc x hx)
    have hcl : Icc a b ⊆ closure (Ioo a b) := by
      rw [closure_Ioo hab.ne]
    exact (heq_ioo.closure hu.continuous (continuous_const.mul hv.continuous)).mono hcl

end HillOperator
