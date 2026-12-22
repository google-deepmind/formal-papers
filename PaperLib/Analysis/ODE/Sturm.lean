module

public import PaperLib.Analysis.ODE.Wronskian

import Mathlib.Analysis.Calculus.Monotone
import TauCeti.Analysis.ODE.Gronwall

/-!
# Sturm–Liouville Quasi-Derivative Systems, Picone's Identity, and Prüfer Phase Theory

This module develops the oscillation and comparison theory of second-order self-adjoint linear
ordinary differential equations in first-order quasi-derivative form `(u, u₁)` (modeling
`(p u')' + q u = 0` with `u₁ = p u'` without requiring differentiability of `p > 0`), together with
Prüfer's polar phase-amplitude reduction:

1. **Sturm–Liouville and Prüfer systems**: `ODE.IsSturmLiouvilleSolOn` and `ODE.IsPruferSolOn`,
   subset monotonicity, linear closure, continuity, quasi-Wronskian constancy via
   `TauCeti.scalarWronskian_eq_of_sturmLiouville`, amplitude scaling, and `π`-lattice phase shifts.
2. **Zero simplicity and Picone's pointwise identity**: Cauchy uniqueness on compact intervals
   `ODE.eq_zero_on_Icc_of_isSturmLiouvilleSolOn`, zero simplicity
   `ODE.quasiDeriv_ne_zero_of_eq_zero`, the pointwise derivative of `ODE.piconeQuotient`
   (`ODE.hasDerivWithinAt_piconeQuotient`), sum-of-squares nonnegativity
   (`ODE.IsSturmLiouvilleSolOn.piconeDeriv_nonneg`), and monotonicity on convex domains
   (`ODE.monotoneOn_piconeQuotient`).
3. **Sturm–Picone comparison and Sturm separation**: full Sturm–Picone comparison with proportional
   rigidity (`ODE.sturm_picone_comparison`), strict-potential and nonzero-endpoint corollaries
   (`ODE.exists_mem_Ioo_eq_zero_of_lt_q`, `ODE.exists_mem_Ioo_eq_zero_of_ne_zero_endpoint`), and
   unique-zero Sturm separation (`ODE.sturm_separation_existsUnique`).
4. **Prüfer correspondence, zero transversality, and phase comparison**: polar reconstruction
   (`ODE.IsPruferSolOn.isSturmLiouvilleSolOn`), strict upward crossing `(p t₀)⁻¹ > 0` at zeros
   (`ODE.IsPruferSolOn.hasDerivWithinAt_phase_of_sin_eq_zero`), right-derivative Prüfer phase
   comparison (`ODE.prufer_phase_le`, `ODE.IsPruferSolOn.phase_le`), and `[Nontrivial]` concrete
   witnesses on `ℝ`.

## Main declarations

* `ODE.IsSturmLiouvilleSolOn`, `ODE.isSturmLiouvilleSolOn_def`, `ODE.isSturmLiouvilleSolOn_iff`,
  `ODE.IsSturmLiouvilleSolOn.mono`, `ODE.IsSturmLiouvilleSolOn.const_mul`,
  `ODE.IsSturmLiouvilleSolOn.add`, `ODE.IsSturmLiouvilleSolOn.sub`,
  `ODE.IsSturmLiouvilleSolOn.continuousOn_left`, `ODE.IsSturmLiouvilleSolOn.continuousOn_right`,
  `ODE.IsSturmLiouvilleSolOn.scalarWronskian_eq`.
* `ODE.IsPruferSolOn`, `ODE.isPruferSolOn_def`, `ODE.isPruferSolOn_iff`, `ODE.IsPruferSolOn.mono`,
  `ODE.IsPruferSolOn.const_mul_radius`, `ODE.IsPruferSolOn.add_int_mul_pi`.
* `ODE.eq_zero_on_Icc_of_isSturmLiouvilleSolOn`, `ODE.eq_on_Icc_of_isSturmLiouvilleSolOn`,
  `ODE.quasiDeriv_ne_zero_of_eq_zero`.
* `ODE.piconeQuotient`, `ODE.piconeQuotient_def`, `ODE.piconeQuotient_apply`,
  `ODE.piconeQuotient_eq_neg_div_mul_scalarWronskian`,
  `ODE.hasDerivWithinAt_piconeQuotient`, `ODE.IsSturmLiouvilleSolOn.piconeDeriv_nonneg`,
  `ODE.monotoneOn_piconeQuotient`.
* `ODE.sturm_picone_comparison`, `ODE.exists_mem_Ioo_eq_zero_of_lt_q`,
  `ODE.exists_mem_Ioo_eq_zero_of_ne_zero_endpoint`, `ODE.sturm_separation_existsUnique`.
* `ODE.IsPruferSolOn.isSturmLiouvilleSolOn`, `ODE.IsPruferSolOn.sq_add_sq_eq_and_pos`,
  `ODE.IsPruferSolOn.mul_sin_eq_zero_iff`,
  `ODE.IsPruferSolOn.mul_sin_eq_zero_iff_exists_int_mul_pi`,
  `ODE.IsPruferSolOn.hasDerivWithinAt_phase_of_sin_eq_zero`, `ODE.prufer_phase_le`,
  `ODE.IsPruferSolOn.phase_le`.
* `ODE.isSturmLiouvilleSolOn_sin_cos`, `ODE.isSturmLiouvilleSolOn_sin_two_mul`,
  `ODE.isSturmLiouvilleSolOn_exp`, `ODE.isPruferSolOn_const_one_id`,
  `ODE.not_isSturmLiouvilleSolOn_const_one`, `ODE.not_isPruferSolOn_const_zero_phase`,
  `ODE.exists_sturmLiouville_and_prufer_witnesses`.

## References

* Zuzana Došlá, Serena Matucci, Pavel Řehák, *Decaying positive global solutions of second order
  difference equations with mean curvature operator*, arXiv:2011.12048 (2020) (source licensed
  under CC BY 4.0).
-/

public section

open Set Filter
open scoped Topology

namespace ODE

/-! ### Sturm–Liouville Quasi-Derivative System and Prüfer Polar System -/

section SturmLiouvilleDefs

/-- First-order quasi-derivative formulation of the self-adjoint Sturm–Liouville equation
`(p u')' + q u = 0` on `S : Set ℝ`: at every `t ∈ S`, `0 < p t`, `u` has derivative `u₁ t / p t`
within `S` at `t`, and `u₁` has derivative `-(q t * u t)` within `S` at `t`. -/
def IsSturmLiouvilleSolOn (p q u u₁ : ℝ → ℝ) (S : Set ℝ) : Prop :=
  ∀ t ∈ S, 0 < p t ∧ HasDerivWithinAt u (u₁ t / p t) S t ∧
    HasDerivWithinAt u₁ (-(q t * u t)) S t

/-- Definitional unfolding of `ODE.IsSturmLiouvilleSolOn`. -/
theorem isSturmLiouvilleSolOn_def (p q u u₁ : ℝ → ℝ) (S : Set ℝ) :
    IsSturmLiouvilleSolOn p q u u₁ S =
      (∀ t ∈ S, 0 < p t ∧ HasDerivWithinAt u (u₁ t / p t) S t ∧
        HasDerivWithinAt u₁ (-(q t * u t)) S t) := by rfl

/-- Characterization of `ODE.IsSturmLiouvilleSolOn` by pointwise positivity of `p` and the
first-order quasi-derivative system on `S`. -/
@[grind =]
theorem isSturmLiouvilleSolOn_iff {p q u u₁ : ℝ → ℝ} {S : Set ℝ} :
    IsSturmLiouvilleSolOn p q u u₁ S ↔
      ∀ t ∈ S, 0 < p t ∧ HasDerivWithinAt u (u₁ t / p t) S t ∧
        HasDerivWithinAt u₁ (-(q t * u t)) S t := by rfl

variable {p q u u₁ v v₁ : ℝ → ℝ} {S T : Set ℝ}

/-- Strict positivity of `p t` at `t ∈ S` from `ODE.IsSturmLiouvilleSolOn`. -/
theorem IsSturmLiouvilleSolOn.pos_weight (h : IsSturmLiouvilleSolOn p q u u₁ S) {t : ℝ}
    (ht : t ∈ S) : 0 < p t := (h t ht).1

/-- Nonvanishing of `p t` at `t ∈ S` from `ODE.IsSturmLiouvilleSolOn`. -/
theorem IsSturmLiouvilleSolOn.ne_zero_weight (h : IsSturmLiouvilleSolOn p q u u₁ S) {t : ℝ}
    (ht : t ∈ S) : p t ≠ 0 := (h.pos_weight ht).ne'

/-- First quasi-derivative equation `u' = u₁ / p` within `S` at `t ∈ S`. -/
theorem IsSturmLiouvilleSolOn.hasDerivWithinAt_left (h : IsSturmLiouvilleSolOn p q u u₁ S) {t : ℝ}
    (ht : t ∈ S) : HasDerivWithinAt u (u₁ t / p t) S t := (h t ht).2.1

/-- Second quasi-derivative equation `u₁' = -(q u)` within `S` at `t ∈ S`. -/
theorem IsSturmLiouvilleSolOn.hasDerivWithinAt_right (h : IsSturmLiouvilleSolOn p q u u₁ S) {t : ℝ}
    (ht : t ∈ S) : HasDerivWithinAt u₁ (-(q t * u t)) S t := (h t ht).2.2

/-- Restricting a Sturm–Liouville solution from `S` to `T ⊆ S`. -/
theorem IsSturmLiouvilleSolOn.mono (h : IsSturmLiouvilleSolOn p q u u₁ S) (hTS : T ⊆ S) :
    IsSturmLiouvilleSolOn p q u u₁ T :=
  fun _ ht ↦ ⟨h.pos_weight (hTS ht), (h.hasDerivWithinAt_left (hTS ht)).mono hTS,
    (h.hasDerivWithinAt_right (hTS ht)).mono hTS⟩

/-- The zero pair `(0, 0)` solves the Sturm–Liouville system on `S` whenever `p > 0` on `S`. -/
theorem isSturmLiouvilleSolOn_zero (hp : ∀ t ∈ S, 0 < p t) :
    IsSturmLiouvilleSolOn p q (fun _ ↦ 0) (fun _ ↦ 0) S := fun t ht ↦
  ⟨hp t ht, by simpa only [zero_div] using hasDerivWithinAt_const t S (0 : ℝ),
    by simpa only [mul_zero, neg_zero] using hasDerivWithinAt_const t S (0 : ℝ)⟩

/-- Scalar multiplication of a Sturm–Liouville solution `(u, u₁)` by `c : ℝ`. -/
theorem IsSturmLiouvilleSolOn.const_mul (h : IsSturmLiouvilleSolOn p q u u₁ S) (c : ℝ) :
    IsSturmLiouvilleSolOn p q (fun t ↦ c * u t) (fun t ↦ c * u₁ t) S :=
  fun t ht ↦ ⟨h.pos_weight ht,
    ((h.hasDerivWithinAt_left ht).const_mul c).congr_deriv (mul_div_assoc c (u₁ t) (p t)).symm,
    ((h.hasDerivWithinAt_right ht).const_mul c).congr_deriv (by ring)⟩

/-- Negation of a Sturm–Liouville solution `(u, u₁)` on `S`. -/
theorem IsSturmLiouvilleSolOn.neg (h : IsSturmLiouvilleSolOn p q u u₁ S) :
    IsSturmLiouvilleSolOn p q (fun t ↦ -u t) (fun t ↦ -u₁ t) S := by
  simpa only [neg_one_mul] using h.const_mul (-1)

/-- Pointwise sum of two Sturm–Liouville solutions `(u, u₁)` and `(v, v₁)` for `(p, q)` on `S`. -/
theorem IsSturmLiouvilleSolOn.add (hu : IsSturmLiouvilleSolOn p q u u₁ S)
    (hv : IsSturmLiouvilleSolOn p q v v₁ S) :
    IsSturmLiouvilleSolOn p q (fun t ↦ u t + v t) (fun t ↦ u₁ t + v₁ t) S :=
  fun t ht ↦ ⟨hu.pos_weight ht,
    ((hu.hasDerivWithinAt_left ht).add (hv.hasDerivWithinAt_left ht)).congr_deriv
      (add_div (u₁ t) (v₁ t) (p t)).symm,
    ((hu.hasDerivWithinAt_right ht).add (hv.hasDerivWithinAt_right ht)).congr_deriv (by ring)⟩

/-- Pointwise difference of two Sturm–Liouville solutions `(u, u₁)` and `(v, v₁)` on `S`. -/
theorem IsSturmLiouvilleSolOn.sub (hu : IsSturmLiouvilleSolOn p q u u₁ S)
    (hv : IsSturmLiouvilleSolOn p q v v₁ S) :
    IsSturmLiouvilleSolOn p q (fun t ↦ u t - v t) (fun t ↦ u₁ t - v₁ t) S := by
  simpa only [sub_eq_add_neg] using hu.add hv.neg

/-- Continuity of `u` on `S` for any Sturm–Liouville solution `(u, u₁)`. -/
theorem IsSturmLiouvilleSolOn.continuousOn_left (h : IsSturmLiouvilleSolOn p q u u₁ S) :
    ContinuousOn u S := fun _ ht ↦ (h.hasDerivWithinAt_left ht).continuousWithinAt

/-- Continuity of `u₁` on `S` for any Sturm–Liouville solution `(u, u₁)`. -/
theorem IsSturmLiouvilleSolOn.continuousOn_right (h : IsSturmLiouvilleSolOn p q u u₁ S) :
    ContinuousOn u₁ S := fun _ ht ↦ (h.hasDerivWithinAt_right ht).continuousWithinAt

/-- **Constancy of the quasi-Wronskian on order-connected intervals.** Any two Sturm–Liouville
solutions `(u, u₁)` and `(v, v₁)` for `(p, q)` on an order-connected interval `J ⊆ ℝ` have constant
scalar quasi-Wronskian `TauCeti.scalarWronskian u u₁ v v₁` across `J`, without any continuity
hypothesis on `p` or `q`. -/
theorem IsSturmLiouvilleSolOn.scalarWronskian_eq {J : Set ℝ}
    (hu : IsSturmLiouvilleSolOn p q u u₁ J) (hv : IsSturmLiouvilleSolOn p q v v₁ J)
    (hJ : J.OrdConnected) {t₀ t : ℝ} (ht₀ : t₀ ∈ J) (ht : t ∈ J) :
    TauCeti.scalarWronskian u u₁ v v₁ t = TauCeti.scalarWronskian u u₁ v v₁ t₀ :=
  TauCeti.scalarWronskian_eq_of_sturmLiouville hJ (fun _ hs ↦ hu.ne_zero_weight hs)
    (fun _ hs ↦ hu.hasDerivWithinAt_left hs)
    (fun _ hs ↦ by simpa only [neg_mul] using hu.hasDerivWithinAt_right hs)
    (fun _ hs ↦ hv.hasDerivWithinAt_left hs)
    (fun _ hs ↦ by simpa only [neg_mul] using hv.hasDerivWithinAt_right hs) ht₀ ht

end SturmLiouvilleDefs

section PruferDefs

/-- Prüfer polar phase-amplitude system on `S : Set ℝ` associated with `(p, q)`: at every `t ∈ S`,
`0 < p t`, `0 < r t`, `θ` has derivative `cos(θ t)^2 / p t + q t * sin(θ t)^2` within `S` at `t`,
and `r` has derivative `r t * ((p t)⁻¹ - q t) * sin(θ t) * cos(θ t)` within `S` at `t`. -/
def IsPruferSolOn (p q r θ : ℝ → ℝ) (S : Set ℝ) : Prop :=
  ∀ t ∈ S, 0 < p t ∧ 0 < r t ∧
    HasDerivWithinAt θ (Real.cos (θ t) ^ 2 / p t + q t * Real.sin (θ t) ^ 2) S t ∧
    HasDerivWithinAt r (r t * ((p t)⁻¹ - q t) * Real.sin (θ t) * Real.cos (θ t)) S t

/-- Definitional unfolding of `ODE.IsPruferSolOn`. -/
theorem isPruferSolOn_def (p q r θ : ℝ → ℝ) (S : Set ℝ) :
    IsPruferSolOn p q r θ S =
      (∀ t ∈ S, 0 < p t ∧ 0 < r t ∧
        HasDerivWithinAt θ (Real.cos (θ t) ^ 2 / p t + q t * Real.sin (θ t) ^ 2) S t ∧
        HasDerivWithinAt r (r t * ((p t)⁻¹ - q t) * Real.sin (θ t) * Real.cos (θ t)) S t) := by rfl

/-- Characterization of `ODE.IsPruferSolOn` by pointwise positivity of `p` and `r` and the
coupled Prüfer phase-amplitude differential equations on `S`. -/
@[grind =]
theorem isPruferSolOn_iff {p q r θ : ℝ → ℝ} {S : Set ℝ} :
    IsPruferSolOn p q r θ S ↔
      ∀ t ∈ S, 0 < p t ∧ 0 < r t ∧
        HasDerivWithinAt θ (Real.cos (θ t) ^ 2 / p t + q t * Real.sin (θ t) ^ 2) S t ∧
        HasDerivWithinAt r (r t * ((p t)⁻¹ - q t) * Real.sin (θ t) * Real.cos (θ t)) S t := by rfl

variable {p q r θ : ℝ → ℝ} {S T : Set ℝ}

/-- Strict positivity of `p t` at `t ∈ S` from `ODE.IsPruferSolOn`. -/
theorem IsPruferSolOn.pos_weight (h : IsPruferSolOn p q r θ S) {t : ℝ} (ht : t ∈ S) : 0 < p t :=
  (h t ht).1

/-- Nonvanishing of `p t` at `t ∈ S` from `ODE.IsPruferSolOn`. -/
theorem IsPruferSolOn.ne_zero_weight (h : IsPruferSolOn p q r θ S) {t : ℝ} (ht : t ∈ S) :
    p t ≠ 0 := (h.pos_weight ht).ne'

/-- Strict positivity of the Prüfer amplitude `r t` at `t ∈ S`. -/
theorem IsPruferSolOn.pos_radius (h : IsPruferSolOn p q r θ S) {t : ℝ} (ht : t ∈ S) : 0 < r t :=
  (h t ht).2.1

/-- Nonvanishing of the Prüfer amplitude `r t` at `t ∈ S`. -/
theorem IsPruferSolOn.ne_zero_radius (h : IsPruferSolOn p q r θ S) {t : ℝ} (ht : t ∈ S) :
    r t ≠ 0 := (h.pos_radius ht).ne'

/-- Phase differential equation of `ODE.IsPruferSolOn` within `S` at `t ∈ S`. -/
theorem IsPruferSolOn.hasDerivWithinAt_phase (h : IsPruferSolOn p q r θ S) {t : ℝ} (ht : t ∈ S) :
    HasDerivWithinAt θ (Real.cos (θ t) ^ 2 / p t + q t * Real.sin (θ t) ^ 2) S t :=
  (h t ht).2.2.1

/-- Amplitude differential equation of `ODE.IsPruferSolOn` within `S` at `t ∈ S`. -/
theorem IsPruferSolOn.hasDerivWithinAt_radius (h : IsPruferSolOn p q r θ S) {t : ℝ} (ht : t ∈ S) :
    HasDerivWithinAt r (r t * ((p t)⁻¹ - q t) * Real.sin (θ t) * Real.cos (θ t)) S t :=
  (h t ht).2.2.2

/-- Continuity of the Prüfer phase `θ` on `S`. -/
theorem IsPruferSolOn.continuousOn_phase (h : IsPruferSolOn p q r θ S) : ContinuousOn θ S :=
  fun _ ht ↦ (h.hasDerivWithinAt_phase ht).continuousWithinAt

/-- Continuity of the Prüfer amplitude `r` on `S`. -/
theorem IsPruferSolOn.continuousOn_radius (h : IsPruferSolOn p q r θ S) : ContinuousOn r S :=
  fun _ ht ↦ (h.hasDerivWithinAt_radius ht).continuousWithinAt

/-- Restricting a Prüfer polar solution from `S` to `T ⊆ S`. -/
theorem IsPruferSolOn.mono (h : IsPruferSolOn p q r θ S) (hTS : T ⊆ S) : IsPruferSolOn p q r θ T :=
  fun _ ht ↦ ⟨h.pos_weight (hTS ht), h.pos_radius (hTS ht),
    (h.hasDerivWithinAt_phase (hTS ht)).mono hTS,
    (h.hasDerivWithinAt_radius (hTS ht)).mono hTS⟩

/-- Positive homothety invariance of the Prüfer amplitude: scaling `r` by `c > 0` preserves
`ODE.IsPruferSolOn` with the same phase `θ`. -/
theorem IsPruferSolOn.const_mul_radius (h : IsPruferSolOn p q r θ S) {c : ℝ} (hc : 0 < c) :
    IsPruferSolOn p q (fun t ↦ c * r t) θ S :=
  fun t ht ↦ ⟨h.pos_weight ht, mul_pos hc (h.pos_radius ht), h.hasDerivWithinAt_phase ht,
    ((h.hasDerivWithinAt_radius ht).const_mul c).congr_deriv (by ring)⟩

/-- Integer-`π` phase-shift symmetry: translating `θ` by `k * π` (`k : ℤ`) preserves
`ODE.IsPruferSolOn`. -/
theorem IsPruferSolOn.add_int_mul_pi (h : IsPruferSolOn p q r θ S) (k : ℤ) :
    IsPruferSolOn p q r (fun t ↦ θ t + k * Real.pi) S := by
  intro t ht
  have hsq : ((-1 : ℝ) ^ k) ^ 2 = 1 := by
    rw [← zpow_natCast, ← zpow_mul, mul_comm k, zpow_mul]; norm_num
  have hsin_sq : Real.sin (θ t + k * Real.pi) ^ 2 = Real.sin (θ t) ^ 2 := by
    rw [Real.sin_add_int_mul_pi, mul_pow, hsq, one_mul]
  have hcos_sq : Real.cos (θ t + k * Real.pi) ^ 2 = Real.cos (θ t) ^ 2 := by
    rw [Real.cos_add_int_mul_pi, mul_pow, hsq, one_mul]
  have hprod : Real.sin (θ t + k * Real.pi) * Real.cos (θ t + k * Real.pi) =
      Real.sin (θ t) * Real.cos (θ t) := by
    calc Real.sin (θ t + k * Real.pi) * Real.cos (θ t + k * Real.pi)
        = Real.sin (θ t) * Real.cos (θ t) * ((-1 : ℝ) ^ k) ^ 2 := by
            rw [Real.sin_add_int_mul_pi, Real.cos_add_int_mul_pi]; ring
      _ = Real.sin (θ t) * Real.cos (θ t) := by rw [hsq, mul_one]
  refine ⟨h.pos_weight ht, h.pos_radius ht, ?_, ?_⟩
  · dsimp only; rw [hcos_sq, hsin_sq]; exact (h.hasDerivWithinAt_phase ht).add_const (k * Real.pi)
  · dsimp only; exact (h.hasDerivWithinAt_radius ht).congr_deriv
      (by linear_combination -r t * ((p t)⁻¹ - q t) * hprod)

end PruferDefs

/-! ### Zero Simplicity and Pointwise Picone Identity -/

section ZeroSimplicityAndPicone

/-- **Two-sided Cauchy uniqueness for the zero Sturm–Liouville trajectory on `[a, b]`.** If `p` and
`q` are continuous on `Icc a b` and `(u, u₁)` solves the Sturm–Liouville system on `Icc a b` with
`u t₀ = 0` and `u₁ t₀ = 0` at some `t₀ ∈ Icc a b`, then `u t = 0` and `u₁ t = 0` on `Icc a b`. -/
theorem eq_zero_on_Icc_of_isSturmLiouvilleSolOn {p q u u₁ : ℝ → ℝ} {a b t₀ : ℝ}
    (hp : ContinuousOn p (Icc a b)) (hq : ContinuousOn q (Icc a b))
    (hu : IsSturmLiouvilleSolOn p q u u₁ (Icc a b))
    (ht₀ : t₀ ∈ Icc a b) (hu₀ : u t₀ = 0) (hu₁₀ : u₁ t₀ = 0) :
    ∀ t ∈ Icc a b, u t = 0 ∧ u₁ t = 0 := by
  have hpinv : ContinuousOn (fun s ↦ (p s)⁻¹) (Icc a b) :=
    hp.inv₀ fun _ hs ↦ hu.ne_zero_weight hs
  have hrate_cont : ContinuousOn (fun s ↦ max |(p s)⁻¹| |q s|) (Icc a b) :=
    continuous_max.comp_continuousOn
      ((continuous_abs.comp_continuousOn hpinv).prodMk (continuous_abs.comp_continuousOn hq))
  obtain ⟨s₀, _, hs₀_max⟩ := isCompact_Icc.exists_isMaxOn ⟨t₀, ht₀⟩ hrate_cont
  set K : ℝ := max |(p s₀)⁻¹| |q s₀|
  have hK_nonneg : 0 ≤ K := le_max_of_le_left (abs_nonneg _)
  let F : ℝ → ℝ × ℝ := fun s ↦ (u s, u₁ s)
  let F' : ℝ → ℝ × ℝ := fun s ↦ (u₁ s / p s, -(q s * u s))
  have hF_deriv : ∀ s ∈ Icc a b, HasDerivWithinAt F (F' s) (Icc a b) s :=
    fun _ hs ↦ (hu.hasDerivWithinAt_left hs).prodMk (hu.hasDerivWithinAt_right hs)
  have hF_bound : ∀ s ∈ Icc a b, ‖F' s‖ ≤ K * ‖F s‖ := by
    intro s hs
    have hp_le : |(p s)⁻¹| ≤ K := (le_max_left _ _).trans (hs₀_max hs)
    have hq_le : |q s| ≤ K := (le_max_right _ _).trans (hs₀_max hs)
    simp only [F, F', Prod.norm_def, Real.norm_eq_abs]
    refine max_le ?_ ?_
    · calc |u₁ s / p s| = |(p s)⁻¹| * |u₁ s| := by rw [div_eq_inv_mul, abs_mul]
        _ ≤ K * |u₁ s| := mul_le_mul_of_nonneg_right hp_le (abs_nonneg _)
        _ ≤ K * max |u s| |u₁ s| := mul_le_mul_of_nonneg_left (le_max_right _ _) hK_nonneg
    · calc |-(q s * u s)| = |q s| * |u s| := by rw [abs_neg, abs_mul]
        _ ≤ K * |u s| := mul_le_mul_of_nonneg_right hq_le (abs_nonneg _)
        _ ≤ K * max |u s| |u₁ s| := mul_le_mul_of_nonneg_left (le_max_left _ _) hK_nonneg
  intro t ht
  have hFt := TauCeti.eq_zero_of_norm_deriv_le_mul_norm_self_of_mem_Icc
    hF_deriv hF_bound ht₀ (Prod.ext hu₀ hu₁₀) t ht
  exact ⟨congrArg Prod.fst hFt, congrArg Prod.snd hFt⟩

/-- **Cauchy uniqueness for Sturm–Liouville solutions on `[a, b]`.** Two solutions `(u, u₁)` and
`(v, v₁)` for continuous `(p, q)` on `Icc a b` agreeing at `t₀ ∈ Icc a b` agree on `Icc a b`. -/
theorem eq_on_Icc_of_isSturmLiouvilleSolOn {p q u u₁ v v₁ : ℝ → ℝ} {a b t₀ : ℝ}
    (hp : ContinuousOn p (Icc a b)) (hq : ContinuousOn q (Icc a b))
    (hu : IsSturmLiouvilleSolOn p q u u₁ (Icc a b))
    (hv : IsSturmLiouvilleSolOn p q v v₁ (Icc a b))
    (ht₀ : t₀ ∈ Icc a b) (hu₀ : u t₀ = v t₀) (hu₁₀ : u₁ t₀ = v₁ t₀) :
    ∀ t ∈ Icc a b, u t = v t ∧ u₁ t = v₁ t := fun t ht ↦ by
  obtain ⟨hd, hd₁⟩ := eq_zero_on_Icc_of_isSturmLiouvilleSolOn hp hq (hu.sub hv) ht₀
    (sub_eq_zero.2 hu₀) (sub_eq_zero.2 hu₁₀) t ht
  exact ⟨sub_eq_zero.1 hd, sub_eq_zero.1 hd₁⟩

/-- **Simplicity of zeros of nontrivial Sturm–Liouville solutions.** If `p, q` are continuous on
`Icc a b` and `(u, u₁)` solves the Sturm–Liouville system on `Icc a b` with `u` not identically
zero, then at every zero `u t₀ = 0` (`t₀ ∈ Icc a b`) one has `u₁ t₀ ≠ 0`. -/
theorem quasiDeriv_ne_zero_of_eq_zero {p q u u₁ : ℝ → ℝ} {a b t₀ : ℝ}
    (hp : ContinuousOn p (Icc a b)) (hq : ContinuousOn q (Icc a b))
    (hu : IsSturmLiouvilleSolOn p q u u₁ (Icc a b))
    (hne : ∃ t ∈ Icc a b, u t ≠ 0) (ht₀ : t₀ ∈ Icc a b) (hu₀ : u t₀ = 0) :
    u₁ t₀ ≠ 0 := fun hu₁₀ ↦ by
  obtain ⟨t, ht, hut⟩ := hne
  exact hut (eq_zero_on_Icc_of_isSturmLiouvilleSolOn hp hq hu ht₀ hu₀ hu₁₀ t ht).1

/-- **Picone quotient** `u t * u₁ t - u t ^ 2 * v₁ t / v t` of two quasi-derivative profile pairs
`(u, u₁)` and `(v, v₁)`. When `v t ≠ 0`, this equals
`-(u t / v t) * TauCeti.scalarWronskian u u₁ v v₁ t`. -/
noncomputable def piconeQuotient (u u₁ v v₁ : ℝ → ℝ) (t : ℝ) : ℝ :=
  u t * u₁ t - u t ^ 2 * v₁ t / v t

/-- Function-level unfolding of `ODE.piconeQuotient`. -/
theorem piconeQuotient_def (u u₁ v v₁ : ℝ → ℝ) :
    piconeQuotient u u₁ v v₁ = fun t ↦ u t * u₁ t - u t ^ 2 * v₁ t / v t := by rfl

/-- Pointwise evaluation of `ODE.piconeQuotient`. -/
@[simp, grind =]
theorem piconeQuotient_apply (u u₁ v v₁ : ℝ → ℝ) (t : ℝ) :
    piconeQuotient u u₁ v v₁ t = u t * u₁ t - u t ^ 2 * v₁ t / v t := by rfl

/-- Factorization of `ODE.piconeQuotient` via `TauCeti.scalarWronskian` where `v t ≠ 0`. -/
theorem piconeQuotient_eq_neg_div_mul_scalarWronskian {u u₁ v v₁ : ℝ → ℝ} {t : ℝ}
    (hvt : v t ≠ 0) :
    piconeQuotient u u₁ v v₁ t = -(u t / v t) * TauCeti.scalarWronskian u u₁ v v₁ t := by
  rw [piconeQuotient_apply, TauCeti.scalarWronskian_apply]; field_simp [hvt]; ring

/-- **Pointwise Picone differential identity.** For Sturm–Liouville solutions `(u, u₁)` of
`(p₁, q₁)` and `(v, v₁)` of `(p₂, q₂)` on `S`, at every `t ∈ S` where `v t ≠ 0`,
`ODE.piconeQuotient u u₁ v v₁` has derivative within `S` at `t` equal to
`(p₁ t - p₂ t) * (u₁ t / p₁ t) ^ 2 + (q₂ t - q₁ t) * u t ^ 2 +
p₂ t * (u₁ t / p₁ t - u t * v₁ t / (p₂ t * v t)) ^ 2`. -/
theorem hasDerivWithinAt_piconeQuotient {p₁ q₁ p₂ q₂ u u₁ v v₁ : ℝ → ℝ} {S : Set ℝ} {t : ℝ}
    (hu : IsSturmLiouvilleSolOn p₁ q₁ u u₁ S) (hv : IsSturmLiouvilleSolOn p₂ q₂ v v₁ S)
    (ht : t ∈ S) (hvt : v t ≠ 0) :
    HasDerivWithinAt (piconeQuotient u u₁ v v₁)
      ((p₁ t - p₂ t) * (u₁ t / p₁ t) ^ 2 + (q₂ t - q₁ t) * u t ^ 2 +
        p₂ t * (u₁ t / p₁ t - u t * v₁ t / (p₂ t * v t)) ^ 2) S t := by
  have hp₁ : p₁ t ≠ 0 := hu.ne_zero_weight ht
  have hp₂ : p₂ t ≠ 0 := hv.ne_zero_weight ht
  have hterm₁ := (hu.hasDerivWithinAt_left ht).mul (hu.hasDerivWithinAt_right ht)
  have hu_sq : HasDerivWithinAt (fun s ↦ u s ^ 2) (2 * u t * (u₁ t / p₁ t)) S t := by
    simpa only [Pi.pow_def, Nat.add_one_sub_one, pow_one, Nat.cast_ofNat] using
      (hu.hasDerivWithinAt_left ht).pow 2
  have hterm₂ := (hu_sq.mul (hv.hasDerivWithinAt_right ht)).div (hv.hasDerivWithinAt_left ht) hvt
  rw [piconeQuotient_def]
  change HasDerivWithinAt ((fun s ↦ u s * u₁ s) - ((fun s ↦ u s ^ 2 * v₁ s) / v)) _ S t
  refine (hterm₁.sub hterm₂).congr_deriv ?_
  simp only [Pi.mul_apply]; field_simp [hp₁, hp₂, hvt]; ring

/-- **Nonnegativity of the Picone derivative** at `t ∈ S` for a Sturm–Liouville solution `(v, v₁)`
of `(p₂, q₂)` when `p₂ t ≤ p₁ t` and `q₁ t ≤ q₂ t`. -/
theorem IsSturmLiouvilleSolOn.piconeDeriv_nonneg {p₁ q₁ p₂ q₂ u u₁ v v₁ : ℝ → ℝ} {S : Set ℝ}
    {t : ℝ} (hv : IsSturmLiouvilleSolOn p₂ q₂ v v₁ S) (ht : t ∈ S)
    (hp : p₂ t ≤ p₁ t) (hq : q₁ t ≤ q₂ t) :
    0 ≤ (p₁ t - p₂ t) * (u₁ t / p₁ t) ^ 2 + (q₂ t - q₁ t) * u t ^ 2 +
      p₂ t * (u₁ t / p₁ t - u t * v₁ t / (p₂ t * v t)) ^ 2 :=
  add_nonneg (add_nonneg (mul_nonneg (sub_nonneg.2 hp) (sq_nonneg _))
    (mul_nonneg (sub_nonneg.2 hq) (sq_nonneg _))) (mul_nonneg (hv.pos_weight ht).le (sq_nonneg _))

/-- **Monotonicity of `ODE.piconeQuotient` on convex nonvanishing domains.** On any convex `J ⊆ ℝ`
where `p₂ ≤ p₁`, `q₁ ≤ q₂`, and `v` is nonvanishing, `ODE.piconeQuotient u u₁ v v₁` is monotone. -/
theorem monotoneOn_piconeQuotient {p₁ q₁ p₂ q₂ u u₁ v v₁ : ℝ → ℝ} {J : Set ℝ}
    (hJ : Convex ℝ J) (hp : ∀ t ∈ J, p₂ t ≤ p₁ t) (hq : ∀ t ∈ J, q₁ t ≤ q₂ t)
    (hu : IsSturmLiouvilleSolOn p₁ q₁ u u₁ J) (hv : IsSturmLiouvilleSolOn p₂ q₂ v v₁ J)
    (hv_ne : ∀ t ∈ J, v t ≠ 0) :
    MonotoneOn (piconeQuotient u u₁ v v₁) J := by
  have hderiv := fun t ht ↦ hasDerivWithinAt_piconeQuotient hu hv ht (hv_ne t ht)
  exact monotoneOn_of_hasDerivWithinAt_nonneg hJ
    (fun t ht ↦ (hderiv t ht).continuousWithinAt)
    (fun t ht ↦ (hderiv t (interior_subset ht)).mono interior_subset)
    (fun t ht ↦ hv.piconeDeriv_nonneg (interior_subset ht)
      (hp t (interior_subset ht)) (hq t (interior_subset ht)))

private theorem piconeDeriv_eq_zero_imp {p₁ q₁ p₂ q₂ u u₁ v v₁ : ℝ}
    (hp₁_pos : 0 < p₁) (hp₂_pos : 0 < p₂) (hp : p₂ ≤ p₁) (hq : q₁ ≤ q₂)
    (hzero : (p₁ - p₂) * (u₁ / p₁) ^ 2 + (q₂ - q₁) * u ^ 2 +
      p₂ * (u₁ / p₁ - u * v₁ / (p₂ * v)) ^ 2 = 0) :
    (p₁ - p₂) * u₁ ^ 2 = 0 ∧ (q₂ - q₁) * u ^ 2 = 0 ∧
      u₁ / p₁ - u * v₁ / (p₂ * v) = 0 := by
  have ht₁ : 0 ≤ (p₁ - p₂) * (u₁ / p₁) ^ 2 := mul_nonneg (sub_nonneg.2 hp) (sq_nonneg _)
  have ht₂ : 0 ≤ (q₂ - q₁) * u ^ 2 := mul_nonneg (sub_nonneg.2 hq) (sq_nonneg _)
  have ht₃ : 0 ≤ p₂ * (u₁ / p₁ - u * v₁ / (p₂ * v)) ^ 2 := mul_nonneg hp₂_pos.le (sq_nonneg _)
  have hz₁ : (p₁ - p₂) * (u₁ / p₁) ^ 2 = 0 := by linarith
  have hz₂ : (q₂ - q₁) * u ^ 2 = 0 := by linarith
  have hz₃ : p₂ * (u₁ / p₁ - u * v₁ / (p₂ * v)) ^ 2 = 0 := by linarith
  have hp₁_ne : p₁ ≠ 0 := hp₁_pos.ne'
  refine ⟨?_, hz₂, sq_eq_zero_iff.1 ((mul_eq_zero.1 hz₃).resolve_left hp₂_pos.ne')⟩
  calc (p₁ - p₂) * u₁ ^ 2 = (p₁ - p₂) * (u₁ / p₁) ^ 2 * p₁ ^ 2 := by field_simp [hp₁_ne]
    _ = 0 := by rw [hz₁, zero_mul]

end ZeroSimplicityAndPicone

/-! ### Sturm–Picone Comparison and Sturm Separation Theorems -/

section ComparisonAndSeparation

private theorem tendsto_piconeQuotient_nhdsWithin_Ioo_zero
    {p₁ q₁ p₂ q₂ u u₁ v v₁ : ℝ → ℝ} {a b x₀ : ℝ}
    (hp₂ : ContinuousOn p₂ (Icc a b)) (hq₂ : ContinuousOn q₂ (Icc a b))
    (hu : IsSturmLiouvilleSolOn p₁ q₁ u u₁ (Icc a b))
    (hv : IsSturmLiouvilleSolOn p₂ q₂ v v₁ (Icc a b))
    (hv_nontriv : ∃ t ∈ Icc a b, v t ≠ 0) (hv_ioo : ∀ t ∈ Ioo a b, v t ≠ 0)
    (hx₀ : x₀ ∈ Icc a b) (hx₀_not : x₀ ∉ Ioo a b) (hux₀ : u x₀ = 0) :
    Tendsto (piconeQuotient u u₁ v v₁) (𝓝[Ioo a b] x₀) (𝓝 0) := by
  have hu_lim : Tendsto u (𝓝[Ioo a b] x₀) (𝓝 0) := by
    simpa only [hux₀] using ((hu.continuousOn_left x₀ hx₀).mono Ioo_subset_Icc_self).tendsto
  have hu₁_lim := ((hu.continuousOn_right x₀ hx₀).mono Ioo_subset_Icc_self).tendsto
  have hv_lim := ((hv.continuousOn_left x₀ hx₀).mono Ioo_subset_Icc_self).tendsto
  have hv₁_lim := ((hv.continuousOn_right x₀ hx₀).mono Ioo_subset_Icc_self).tendsto
  have hprod₁ : Tendsto (fun t ↦ u t * u₁ t) (𝓝[Ioo a b] x₀) (𝓝 0) := by
    simpa only [zero_mul] using hu_lim.mul hu₁_lim
  rw [piconeQuotient_def]
  by_cases hvx₀ : v x₀ = 0
  · have hv₁_ne : v₁ x₀ ≠ 0 := quasiDeriv_ne_zero_of_eq_zero hp₂ hq₂ hv hv_nontriv hx₀ hvx₀
    have hv'_ne : v₁ x₀ / p₂ x₀ ≠ 0 := div_ne_zero hv₁_ne (hv.ne_zero_weight hx₀)
    have hslope_u := (hasDerivWithinAt_iff_tendsto_slope' hx₀_not).1
      ((hu.hasDerivWithinAt_left hx₀).mono Ioo_subset_Icc_self)
    have hslope_v := (hasDerivWithinAt_iff_tendsto_slope' hx₀_not).1
      ((hv.hasDerivWithinAt_left hx₀).mono Ioo_subset_Icc_self)
    have hfac_lim :
        Tendsto (fun t ↦ u t * slope u x₀ t * (slope v x₀ t)⁻¹ * v₁ t)
          (𝓝[Ioo a b] x₀) (𝓝 0) := by
      simpa only [zero_mul] using
        ((hu_lim.mul hslope_u).mul (hslope_v.inv₀ hv'_ne)).mul hv₁_lim
    have hcongr :
        (fun t ↦ u t * slope u x₀ t * (slope v x₀ t)⁻¹ * v₁ t) =ᶠ[𝓝[Ioo a b] x₀]
          fun t ↦ u t ^ 2 * v₁ t / v t := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      have hne_x₀ : t - x₀ ≠ 0 := sub_ne_zero.2 fun hEq ↦ hx₀_not (hEq ▸ ht)
      have hvt : v t ≠ 0 := hv_ioo t ht
      simp only [slope_def_field, hux₀, hvx₀, sub_zero]; field_simp [hne_x₀, hvt]
    simpa only [sub_zero] using hprod₁.sub (hfac_lim.congr' hcongr)
  · have hquot_lim : Tendsto (fun t ↦ u t ^ 2 * v₁ t / v t) (𝓝[Ioo a b] x₀) (𝓝 0) := by
      have hdiv := ((hu_lim.pow 2).mul hv₁_lim).div hv_lim hvx₀
      rwa [zero_pow two_ne_zero, zero_mul, zero_div] at hdiv
    simpa only [sub_zero] using hprod₁.sub hquot_lim

/-- **Sturm–Picone comparison theorem.** Let `a < b`, let `p₁, q₁, p₂, q₂` be continuous on
`Icc a b` with `p₂ t ≤ p₁ t` and `q₁ t ≤ q₂ t` for all `t ∈ Icc a b`, and let `(u, u₁)` and
`(v, v₁)` be Sturm–Liouville solutions on `Icc a b` for `(p₁, q₁)` and `(p₂, q₂)` respectively. If
`u a = 0`, `u b = 0`, and `u` is not identically zero on `Icc a b`, then either `v` vanishes at
some point of `Ioo a b`, or else `v a = 0`, `v b = 0`, and there exists `c ≠ 0` such that
`v t = c * u t`, `(q₂ t - q₁ t) * u t ^ 2 = 0`, and `(p₁ t - p₂ t) * u₁ t ^ 2 = 0` for all
`t ∈ Icc a b`. -/
theorem sturm_picone_comparison {p₁ q₁ p₂ q₂ u u₁ v v₁ : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hp₁ : ContinuousOn p₁ (Icc a b)) (hq₁ : ContinuousOn q₁ (Icc a b))
    (hp₂ : ContinuousOn p₂ (Icc a b)) (hq₂ : ContinuousOn q₂ (Icc a b))
    (hp : ∀ t ∈ Icc a b, p₂ t ≤ p₁ t) (hq : ∀ t ∈ Icc a b, q₁ t ≤ q₂ t)
    (hu : IsSturmLiouvilleSolOn p₁ q₁ u u₁ (Icc a b))
    (hv : IsSturmLiouvilleSolOn p₂ q₂ v v₁ (Icc a b))
    (hua : u a = 0) (hub : u b = 0) (hune : ∃ t ∈ Icc a b, u t ≠ 0) :
    (∃ t ∈ Ioo a b, v t = 0) ∨
      (v a = 0 ∧ v b = 0 ∧ ∃ c : ℝ, c ≠ 0 ∧ (∀ t ∈ Icc a b, v t = c * u t) ∧
        ∀ t ∈ Icc a b, (q₂ t - q₁ t) * u t ^ 2 = 0 ∧ (p₁ t - p₂ t) * u₁ t ^ 2 = 0) := by
  by_cases hzero : ∃ t ∈ Ioo a b, v t = 0
  · exact Or.inl hzero
  push Not at hzero
  right
  have hmid_mem : (a + b) / 2 ∈ Ioo a b := ⟨by linarith, by linarith⟩
  have hv_nontriv : ∃ t ∈ Icc a b, v t ≠ 0 :=
    ⟨(a + b) / 2, Ioo_subset_Icc_self hmid_mem, hzero _ hmid_mem⟩
  have hu_ioo := hu.mono Ioo_subset_Icc_self
  have hv_ioo := hv.mono Ioo_subset_Icc_self
  have hP_deriv := fun t ht ↦ hasDerivWithinAt_piconeQuotient hu_ioo hv_ioo ht (hzero t ht)
  have hP_mono := monotoneOn_piconeQuotient (convex_Ioo a b)
    (fun t ht ↦ hp t (Ioo_subset_Icc_self ht)) (fun t ht ↦ hq t (Ioo_subset_Icc_self ht))
    hu_ioo hv_ioo hzero
  have hlim_a := tendsto_piconeQuotient_nhdsWithin_Ioo_zero hp₂ hq₂ hu hv hv_nontriv hzero
    (left_mem_Icc.2 hab.le) (fun ha ↦ lt_irrefl a ha.1) hua
  have hlim_b := tendsto_piconeQuotient_nhdsWithin_Ioo_zero hp₂ hq₂ hu hv hv_nontriv hzero
    (right_mem_Icc.2 hab.le) (fun hb ↦ lt_irrefl b hb.2) hub
  have hP_zero : ∀ t ∈ Ioo a b, piconeQuotient u u₁ v v₁ t = 0 := by
    intro t ht
    have ha_neBot : (𝓝[Ioo a t] a).NeBot := mem_closure_iff_nhdsWithin_neBot.1 <| by
      rw [closure_Ioo ht.1.ne]; exact left_mem_Icc.2 ht.1.le
    have hge : 0 ≤ piconeQuotient u u₁ v v₁ t :=
      le_of_tendsto (hlim_a.mono_left (nhdsWithin_mono a (Ioo_subset_Ioo_right ht.2.le))) <|
        eventually_nhdsWithin_of_forall fun s hs ↦
          hP_mono (Ioo_subset_Ioo_right ht.2.le hs) ht hs.2.le
    have hb_neBot : (𝓝[Ioo t b] b).NeBot := mem_closure_iff_nhdsWithin_neBot.1 <| by
      rw [closure_Ioo ht.2.ne]; exact right_mem_Icc.2 ht.2.le
    have hle : piconeQuotient u u₁ v v₁ t ≤ 0 :=
      ge_of_tendsto (hlim_b.mono_left (nhdsWithin_mono b (Ioo_subset_Ioo_left ht.1.le))) <|
        eventually_nhdsWithin_of_forall fun s hs ↦
          hP_mono ht (Ioo_subset_Ioo_left ht.1.le hs) hs.1.le
    exact le_antisymm hle hge
  have hsplit_ioo : ∀ t ∈ Ioo a b, (p₁ t - p₂ t) * u₁ t ^ 2 = 0 ∧
      (q₂ t - q₁ t) * u t ^ 2 = 0 ∧ u₁ t / p₁ t - u t * v₁ t / (p₂ t * v t) = 0 := fun t ht ↦ by
    have hd₁ := (hP_deriv t ht).hasDerivAt (isOpen_Ioo.mem_nhds ht)
    have hev : piconeQuotient u u₁ v v₁ =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) :=
      Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds ht) hP_zero
    exact piconeDeriv_eq_zero_imp (hu.pos_weight (Ioo_subset_Icc_self ht))
      (hv.pos_weight (Ioo_subset_Icc_self ht)) (hp t (Ioo_subset_Icc_self ht))
      (hq t (Ioo_subset_Icc_self ht))
      (hd₁.unique ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev))
  have hquot_deriv : ∀ t ∈ Ioo a b, HasDerivWithinAt (fun s ↦ u s / v s) 0 (Ioo a b) t := by
    intro t ht
    have hvt : v t ≠ 0 := hzero t ht
    have hp₁t : p₁ t ≠ 0 := hu_ioo.ne_zero_weight ht
    have hp₂t : p₂ t ≠ 0 := hv_ioo.ne_zero_weight ht
    refine ((hu_ioo.hasDerivWithinAt_left ht).div
      (hv_ioo.hasDerivWithinAt_left ht) hvt).congr_deriv ?_
    calc ((u₁ t / p₁ t) * v t - u t * (v₁ t / p₂ t)) / v t ^ 2
        = (u₁ t / p₁ t - u t * v₁ t / (p₂ t * v t)) / v t := by field_simp [hvt, hp₁t, hp₂t]
      _ = 0 := by rw [(hsplit_ioo t ht).2.2, zero_div]
  set k : ℝ := u ((a + b) / 2) / v ((a + b) / 2)
  have hu_eq_kv_ioo : EqOn u (fun t ↦ k * v t) (Ioo a b) := fun t ht ↦ by
    have hconst : u t / v t = k := by
      have h := (convex_Ioo a b).norm_image_sub_le_of_norm_hasDerivWithin_le hquot_deriv
        (C := 0) (fun _ _ ↦ norm_zero.le) hmid_mem ht
      rwa [zero_mul, norm_le_zero_iff, sub_eq_zero] at h
    rwa [div_eq_iff (hzero t ht)] at hconst
  have hcl : Icc a b ⊆ closure (Ioo a b) := (closure_Ioo hab.ne).ge
  have hu_eq_kv : EqOn u (fun t ↦ k * v t) (Icc a b) :=
    hu_eq_kv_ioo.of_subset_closure hu.continuousOn_left
      (continuousOn_const.mul hv.continuousOn_left) Ioo_subset_Icc_self hcl
  have hk_ne : k ≠ 0 := fun hk0 ↦ by
    obtain ⟨t, ht, hut⟩ := hune
    exact hut (by simpa only [hk0, zero_mul] using hu_eq_kv ht)
  have hv_eq_cu : ∀ t ∈ Icc a b, v t = k⁻¹ * u t := fun t ht ↦ by
    rw [hu_eq_kv ht, inv_mul_cancel_left₀ hk_ne]
  have hva : v a = 0 := by rw [hv_eq_cu a (left_mem_Icc.2 hab.le), hua, mul_zero]
  have hvb : v b = 0 := by rw [hv_eq_cu b (right_mem_Icc.2 hab.le), hub, mul_zero]
  have hq_eq_icc : EqOn (fun t ↦ (q₂ t - q₁ t) * u t ^ 2) (fun _ ↦ 0) (Icc a b) :=
    EqOn.of_subset_closure (fun t ht ↦ (hsplit_ioo t ht).2.1)
      ((hq₂.sub hq₁).mul (hu.continuousOn_left.pow 2)) continuousOn_const Ioo_subset_Icc_self hcl
  have hp_eq_icc : EqOn (fun t ↦ (p₁ t - p₂ t) * u₁ t ^ 2) (fun _ ↦ 0) (Icc a b) :=
    EqOn.of_subset_closure (fun t ht ↦ (hsplit_ioo t ht).1)
      ((hp₁.sub hp₂).mul (hu.continuousOn_right.pow 2)) continuousOn_const Ioo_subset_Icc_self hcl
  exact ⟨hva, hvb, k⁻¹, inv_ne_zero hk_ne, hv_eq_cu, fun t ht ↦ ⟨hq_eq_icc ht, hp_eq_icc ht⟩⟩

/-- **Strict-potential Sturm–Picone oscillation corollary.** Under the Sturm–Picone hypotheses, if
`q₁ t₀ < q₂ t₀` at some `t₀ ∈ Icc a b` where `u t₀ ≠ 0`, then `v` vanishes at least once in
`Ioo a b`. -/
theorem exists_mem_Ioo_eq_zero_of_lt_q {p₁ q₁ p₂ q₂ u u₁ v v₁ : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hp₁ : ContinuousOn p₁ (Icc a b)) (hq₁ : ContinuousOn q₁ (Icc a b))
    (hp₂ : ContinuousOn p₂ (Icc a b)) (hq₂ : ContinuousOn q₂ (Icc a b))
    (hp : ∀ t ∈ Icc a b, p₂ t ≤ p₁ t) (hq : ∀ t ∈ Icc a b, q₁ t ≤ q₂ t)
    (hu : IsSturmLiouvilleSolOn p₁ q₁ u u₁ (Icc a b))
    (hv : IsSturmLiouvilleSolOn p₂ q₂ v v₁ (Icc a b))
    (hua : u a = 0) (hub : u b = 0) (hlt : ∃ t₀ ∈ Icc a b, q₁ t₀ < q₂ t₀ ∧ u t₀ ≠ 0) :
    ∃ t ∈ Ioo a b, v t = 0 := by
  obtain ⟨t₀, ht₀, hqt₀, hut₀⟩ := hlt
  rcases sturm_picone_comparison hab hp₁ hq₁ hp₂ hq₂ hp hq hu hv hua hub ⟨t₀, ht₀, hut₀⟩ with
    hzero | ⟨_, _, _, _, _, hvan⟩
  · exact hzero
  · exact ((mul_pos (sub_pos.2 hqt₀) (sq_pos_of_ne_zero hut₀)).ne' (hvan t₀ ht₀).1).elim

/-- **Nonzero-endpoint Sturm–Picone oscillation corollary.** Under the Sturm–Picone hypotheses, if
`v a ≠ 0` or `v b ≠ 0`, then `v` vanishes at least once in `Ioo a b`. -/
theorem exists_mem_Ioo_eq_zero_of_ne_zero_endpoint {p₁ q₁ p₂ q₂ u u₁ v v₁ : ℝ → ℝ} {a b : ℝ}
    (hab : a < b) (hp₁ : ContinuousOn p₁ (Icc a b)) (hq₁ : ContinuousOn q₁ (Icc a b))
    (hp₂ : ContinuousOn p₂ (Icc a b)) (hq₂ : ContinuousOn q₂ (Icc a b))
    (hp : ∀ t ∈ Icc a b, p₂ t ≤ p₁ t) (hq : ∀ t ∈ Icc a b, q₁ t ≤ q₂ t)
    (hu : IsSturmLiouvilleSolOn p₁ q₁ u u₁ (Icc a b))
    (hv : IsSturmLiouvilleSolOn p₂ q₂ v v₁ (Icc a b))
    (hua : u a = 0) (hub : u b = 0) (hune : ∃ t ∈ Icc a b, u t ≠ 0)
    (hvend : v a ≠ 0 ∨ v b ≠ 0) :
    ∃ t ∈ Ioo a b, v t = 0 := by
  rcases sturm_picone_comparison hab hp₁ hq₁ hp₂ hq₂ hp hq hu hv hua hub hune with
    hzero | ⟨hva, hvb, _⟩
  · exact hzero
  · exact hvend.elim (fun h ↦ (h hva).elim) (fun h ↦ (h hvb).elim)

/-- **Sturm separation theorem.** Let `a < b`, let `p, q` be continuous on `Icc a b`, and let
`(u, u₁)` and `(v, v₁)` be Sturm–Liouville solutions for `(p, q)` on `Icc a b` whose scalar
quasi-Wronskian `TauCeti.scalarWronskian u u₁ v v₁ a` is nonzero. If `u a = 0`, `u b = 0`, and
`u t ≠ 0` for every `t ∈ Ioo a b`, then `v` has **a unique** zero in `Ioo a b`. -/
theorem sturm_separation_existsUnique {p q u u₁ v v₁ : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hp : ContinuousOn p (Icc a b)) (hq : ContinuousOn q (Icc a b))
    (hu : IsSturmLiouvilleSolOn p q u u₁ (Icc a b))
    (hv : IsSturmLiouvilleSolOn p q v v₁ (Icc a b))
    (hW : TauCeti.scalarWronskian u u₁ v v₁ a ≠ 0)
    (hua : u a = 0) (hub : u b = 0) (hu_ioo : ∀ t ∈ Ioo a b, u t ≠ 0) :
    ∃! t : ℝ, t ∈ Ioo a b ∧ v t = 0 := by
  have ha_mem : a ∈ Icc a b := left_mem_Icc.2 hab.le
  have hva : v a ≠ 0 := fun hva0 ↦ hW (by simp [TauCeti.scalarWronskian_apply, hua, hva0])
  have hmid : (a + b) / 2 ∈ Ioo a b := ⟨by linarith, by linarith⟩
  obtain ⟨t₀, ht₀, hvt₀⟩ := exists_mem_Ioo_eq_zero_of_ne_zero_endpoint hab hp hq hp hq
    (fun _ _ ↦ le_rfl) (fun _ _ ↦ le_rfl) hu hv hua hub
    ⟨(a + b) / 2, Ioo_subset_Icc_self hmid, hu_ioo _ hmid⟩ (Or.inl hva)
  set W₀ : ℝ := TauCeti.scalarWronskian u u₁ v v₁ a
  have hu_open := hu.mono Ioo_subset_Icc_self
  have hv_open := hv.mono Ioo_subset_Icc_self
  have hg_deriv : ∀ t ∈ Ioo a b,
      HasDerivWithinAt (fun s ↦ v s / u s) (W₀ / (p t * u t ^ 2)) (Ioo a b) t := by
    intro t ht
    have hut : u t ≠ 0 := hu_ioo t ht
    have hpt : p t ≠ 0 := hu_open.ne_zero_weight ht
    have hWt : u t * v₁ t - u₁ t * v t = W₀ := by
      rw [← TauCeti.scalarWronskian_apply]
      exact hu.scalarWronskian_eq hv ordConnected_Icc ha_mem (Ioo_subset_Icc_self ht)
    refine ((hv_open.hasDerivWithinAt_left ht).div
      (hu_open.hasDerivWithinAt_left ht) hut).congr_deriv ?_
    calc ((v₁ t / p t) * u t - v t * (u₁ t / p t)) / u t ^ 2
        = (u t * v₁ t - u₁ t * v t) / (p t * u t ^ 2) := by field_simp [hpt, hut]
      _ = W₀ / (p t * u t ^ 2) := by rw [hWt]
  refine ⟨t₀, ⟨ht₀, hvt₀⟩, ?_⟩
  rintro t₁ ⟨ht₁, hvt₁⟩
  have hg_eq : v t₁ / u t₁ = v t₀ / u t₀ := by simp [hvt₁, hvt₀]
  rcases lt_trichotomy W₀ 0 with hW_neg | hW_zero | hW_pos
  · have hanti : StrictAntiOn (fun s ↦ v s / u s) (Ioo a b) :=
      strictAntiOn_of_hasDerivWithinAt_neg (convex_Ioo a b)
        (fun t ht ↦ (hg_deriv t ht).continuousWithinAt)
        (by simpa only [interior_Ioo] using hg_deriv)
        (by
          rw [interior_Ioo]; intro t ht
          exact div_neg_of_neg_of_pos hW_neg
            (mul_pos (hu_open.pos_weight ht) (sq_pos_of_ne_zero (hu_ioo t ht))))
    exact hanti.injOn ht₁ ht₀ hg_eq
  · exact (hW hW_zero).elim
  · have hmono : StrictMonoOn (fun s ↦ v s / u s) (Ioo a b) :=
      strictMonoOn_of_hasDerivWithinAt_pos (convex_Ioo a b)
        (fun t ht ↦ (hg_deriv t ht).continuousWithinAt)
        (by simpa only [interior_Ioo] using hg_deriv)
        (by
          rw [interior_Ioo]; intro t ht
          exact div_pos hW_pos
            (mul_pos (hu_open.pos_weight ht) (sq_pos_of_ne_zero (hu_ioo t ht))))
    exact hmono.injOn ht₁ ht₀ hg_eq

end ComparisonAndSeparation

/-! ### Prüfer Polar Correspondence, Phase Transversality, and Phase Comparison -/

section PruferTheory

/-- **Prüfer polar reconstruction.** Every Prüfer phase-amplitude solution `(r, θ)` for `(p, q)` on
`S` reconstructs a Sturm–Liouville solution `u t = r t * sin (θ t)`, `u₁ t = r t * cos (θ t)` on
`S`. -/
theorem IsPruferSolOn.isSturmLiouvilleSolOn {p q r θ : ℝ → ℝ} {S : Set ℝ}
    (h : IsPruferSolOn p q r θ S) :
    IsSturmLiouvilleSolOn p q (fun t ↦ r t * Real.sin (θ t))
      (fun t ↦ r t * Real.cos (θ t)) S := by
  intro t ht
  have hp_ne : p t ≠ 0 := h.ne_zero_weight ht
  have hc_sq : Real.cos (θ t) ^ 2 = 1 - Real.sin (θ t) ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq (θ t)]
  have hsin := (Real.hasDerivAt_sin (θ t)).comp_hasDerivWithinAt t (h.hasDerivWithinAt_phase ht)
  have hcos := (Real.hasDerivAt_cos (θ t)).comp_hasDerivWithinAt t (h.hasDerivWithinAt_phase ht)
  refine ⟨h.pos_weight ht, ?_, ?_⟩
  · refine ((h.hasDerivWithinAt_radius ht).mul hsin).congr_deriv ?_
    calc r t * ((p t)⁻¹ - q t) * Real.sin (θ t) * Real.cos (θ t) * Real.sin (θ t) +
          r t * (Real.cos (θ t) * (Real.cos (θ t) ^ 2 / p t + q t * Real.sin (θ t) ^ 2))
        = r t * Real.cos (θ t) *
            (((p t)⁻¹ - q t) * Real.sin (θ t) ^ 2 + Real.cos (θ t) ^ 2 / p t +
              q t * Real.sin (θ t) ^ 2) := by ring
      _ = r t * Real.cos (θ t) / p t := by rw [hc_sq, inv_eq_one_div]; field_simp [hp_ne]; ring
  · refine ((h.hasDerivWithinAt_radius ht).mul hcos).congr_deriv ?_
    calc r t * ((p t)⁻¹ - q t) * Real.sin (θ t) * Real.cos (θ t) * Real.cos (θ t) +
          r t * (-Real.sin (θ t) * (Real.cos (θ t) ^ 2 / p t + q t * Real.sin (θ t) ^ 2))
        = r t * Real.sin (θ t) *
            (((p t)⁻¹ - q t) * Real.cos (θ t) ^ 2 - Real.cos (θ t) ^ 2 / p t -
              q t * Real.sin (θ t) ^ 2) := by ring
      _ = -(q t * (r t * Real.sin (θ t))) := by rw [hc_sq, inv_eq_one_div]; field_simp [hp_ne]; ring

/-- **Pythagorean phase-plane identity and strict positivity**
`(r t * sin (θ t)) ^ 2 + (r t * cos (θ t)) ^ 2 = r t ^ 2 > 0` on `S` for the Sturm–Liouville
trajectory reconstructed from a Prüfer polar solution. -/
theorem IsPruferSolOn.sq_add_sq_eq_and_pos {p q r θ : ℝ → ℝ} {S : Set ℝ}
    (h : IsPruferSolOn p q r θ S) {t : ℝ} (ht : t ∈ S) :
    (r t * Real.sin (θ t)) ^ 2 + (r t * Real.cos (θ t)) ^ 2 = r t ^ 2 ∧ 0 < r t ^ 2 := by
  refine ⟨?_, sq_pos_of_pos (h.pos_radius ht)⟩
  calc (r t * Real.sin (θ t)) ^ 2 + (r t * Real.cos (θ t)) ^ 2
      = r t ^ 2 * (Real.sin (θ t) ^ 2 + Real.cos (θ t) ^ 2) := by ring
    _ = r t ^ 2 := by rw [Real.sin_sq_add_cos_sq, mul_one]

/-- For a Prüfer solution `(r, θ)` on `S`, `r t * sin (θ t) = 0 ↔ sin (θ t) = 0` at `t ∈ S`. -/
theorem IsPruferSolOn.mul_sin_eq_zero_iff {p q r θ : ℝ → ℝ} {S : Set ℝ}
    (h : IsPruferSolOn p q r θ S) {t : ℝ} (ht : t ∈ S) :
    r t * Real.sin (θ t) = 0 ↔ Real.sin (θ t) = 0 :=
  mul_eq_zero_iff_left (h.ne_zero_radius ht)

/-- **Lattice zero characterization for Prüfer solutions.** At `t ∈ S`, `r t * sin (θ t) = 0` holds
if and only if `θ t = k * π` for some `k : ℤ`. -/
theorem IsPruferSolOn.mul_sin_eq_zero_iff_exists_int_mul_pi {p q r θ : ℝ → ℝ} {S : Set ℝ}
    (h : IsPruferSolOn p q r θ S) {t : ℝ} (ht : t ∈ S) :
    r t * Real.sin (θ t) = 0 ↔ ∃ k : ℤ, θ t = k * Real.pi := by
  rw [h.mul_sin_eq_zero_iff ht, Real.sin_eq_zero_iff]; simp_rw [eq_comm]

/-- **Strict upward phase crossing at zeros.** At any `t₀ ∈ S` where `sin (θ t₀) = 0`, a Prüfer
solution `(r, θ)` has phase derivative within `S` equal to `(p t₀)⁻¹ > 0`. -/
theorem IsPruferSolOn.hasDerivWithinAt_phase_of_sin_eq_zero {p q r θ : ℝ → ℝ} {S : Set ℝ}
    (h : IsPruferSolOn p q r θ S) {t₀ : ℝ} (ht₀ : t₀ ∈ S) (hsin : Real.sin (θ t₀) = 0) :
    HasDerivWithinAt θ (p t₀)⁻¹ S t₀ ∧ 0 < (p t₀)⁻¹ := by
  have hcos_sq : Real.cos (θ t₀) ^ 2 = 1 := by
    have htrig := Real.sin_sq_add_cos_sq (θ t₀); rw [hsin] at htrig; linarith
  refine ⟨(h.hasDerivWithinAt_phase ht₀).congr_deriv ?_, inv_pos.2 (h.pos_weight ht₀)⟩
  rw [hcos_sq, hsin]; ring

/-- **Prüfer phase comparison theorem (right-derivative form).** Let `p₂, q₂` be continuous on
`Icc a b` with `0 < p₂ t ≤ p₁ t` and `q₁ t ≤ q₂ t` for all `t ∈ Icc a b`. Let `θ₁, θ₂` be
continuous on `Icc a b` and satisfy the Prüfer phase differential equations from the right on
`Ico a b`. If `θ₁ a ≤ θ₂ a`, then `θ₁ t ≤ θ₂ t` for every `t ∈ Icc a b`. -/
theorem prufer_phase_le {p₁ q₁ p₂ q₂ θ₁ θ₂ : ℝ → ℝ} {a b : ℝ}
    (hp₂ : ContinuousOn p₂ (Icc a b)) (hq₂ : ContinuousOn q₂ (Icc a b))
    (hp₂_pos : ∀ t ∈ Icc a b, 0 < p₂ t)
    (hp : ∀ t ∈ Icc a b, p₂ t ≤ p₁ t) (hq : ∀ t ∈ Icc a b, q₁ t ≤ q₂ t)
    (hθ₁ : ContinuousOn θ₁ (Icc a b)) (hθ₂ : ContinuousOn θ₂ (Icc a b))
    (hθ₁' : ∀ t ∈ Ico a b,
      HasDerivWithinAt θ₁ (Real.cos (θ₁ t) ^ 2 / p₁ t + q₁ t * Real.sin (θ₁ t) ^ 2) (Ici t) t)
    (hθ₂' : ∀ t ∈ Ico a b,
      HasDerivWithinAt θ₂ (Real.cos (θ₂ t) ^ 2 / p₂ t + q₂ t * Real.sin (θ₂ t) ^ 2) (Ici t) t)
    (hinit : θ₁ a ≤ θ₂ a) :
    ∀ t ∈ Icc a b, θ₁ t ≤ θ₂ t := by
  intro t ht
  have hp₂_inv : ContinuousOn (fun s ↦ (p₂ s)⁻¹) (Icc a b) :=
    hp₂.inv₀ fun s hs ↦ (hp₂_pos s hs).ne'
  have hg_cont : ContinuousOn (fun s ↦ (p₂ s)⁻¹ + |q₂ s|) (Icc a b) :=
    hp₂_inv.add (continuous_abs.comp_continuousOn hq₂)
  obtain ⟨s₀, hs₀, hs₀_max⟩ := isCompact_Icc.exists_isMaxOn ⟨t, ht⟩ hg_cont
  set K : ℝ := 2 * ((p₂ s₀)⁻¹ + |q₂ s₀|)
  have hK_nonneg : 0 ≤ K :=
    mul_nonneg zero_le_two (add_nonneg (inv_nonneg.2 (hp₂_pos s₀ hs₀).le) (abs_nonneg _))
  let d : ℝ → ℝ := fun s ↦ θ₁ s - θ₂ s
  let f : ℝ → ℝ := fun s ↦ max (d s) 0
  have hd_cont : ContinuousOn d (Icc a b) := hθ₁.sub hθ₂
  have hf_cont : ContinuousOn f (Icc a b) :=
    continuous_max.comp_continuousOn (hd_cont.prodMk continuousOn_const)
  have hf_a : f a ≤ 0 := max_le (sub_nonpos.2 hinit) le_rfl
  have hd_slope : ∀ x ∈ Ico a b, ∀ r : ℝ, K * f x < r →
      ∃ᶠ z in 𝓝[>] x, (z - x)⁻¹ * (f z - f x) < r := by
    intro x hx r hr
    have hx_icc : x ∈ Icc a b := Ico_subset_Icc_self hx
    have hf_nonneg : 0 ≤ f x := le_max_right _ _
    have hr_pos : 0 < r := (mul_nonneg hK_nonneg hf_nonneg).trans_lt hr
    rcases lt_or_ge (d x) 0 with hdx_neg | hdx_nonneg
    · have hd_nhds := (hd_cont x hx_icc).mono_of_mem_nhdsWithin (Icc_mem_nhdsGT_of_mem hx)
      refine ((hd_nhds.eventually (isOpen_Iio.mem_nhds hdx_neg)).mono fun z hz ↦ ?_).frequently
      simpa only [f, max_eq_right hz.le, max_eq_right hdx_neg.le, sub_zero, mul_zero] using hr_pos
    · have hfx : f x = d x := max_eq_left hdx_nonneg
      let d' : ℝ := (Real.cos (θ₁ x) ^ 2 / p₁ x + q₁ x * Real.sin (θ₁ x) ^ 2) -
        (Real.cos (θ₂ x) ^ 2 / p₂ x + q₂ x * Real.sin (θ₂ x) ^ 2)
      have hd_deriv : HasDerivWithinAt d d' (Ici x) x := (hθ₁' x hx).sub (hθ₂' x hx)
      have hcos_le : Real.cos (θ₁ x) ^ 2 / p₁ x ≤ Real.cos (θ₁ x) ^ 2 / p₂ x := by
        simpa only [div_eq_mul_inv] using mul_le_mul_of_nonneg_left
          (inv_anti₀ (hp₂_pos x hx_icc) (hp x hx_icc)) (sq_nonneg (Real.cos (θ₁ x)))
      have hsin_le : q₁ x * Real.sin (θ₁ x) ^ 2 ≤ q₂ x * Real.sin (θ₁ x) ^ 2 :=
        mul_le_mul_of_nonneg_right (hq x hx_icc) (sq_nonneg (Real.sin (θ₁ x)))
      have hc₁ : Real.cos (θ₁ x) ^ 2 = 1 - Real.sin (θ₁ x) ^ 2 := by
        linarith [Real.sin_sq_add_cos_sq (θ₁ x)]
      have hc₂ : Real.cos (θ₂ x) ^ 2 = 1 - Real.sin (θ₂ x) ^ 2 := by
        linarith [Real.sin_sq_add_cos_sq (θ₂ x)]
      have hstep₁ : d' ≤ (q₂ x - (p₂ x)⁻¹) * (Real.sin (θ₁ x) ^ 2 - Real.sin (θ₂ x) ^ 2) := by
        refine (show d' ≤ (Real.cos (θ₁ x) ^ 2 / p₂ x + q₂ x * Real.sin (θ₁ x) ^ 2) -
            (Real.cos (θ₂ x) ^ 2 / p₂ x + q₂ x * Real.sin (θ₂ x) ^ 2) by dsimp [d']; linarith
          ).trans_eq ?_
        rw [hc₁, hc₂, div_eq_mul_inv, div_eq_mul_inv]; ring
      have hsin_lip : |Real.sin (θ₁ x) ^ 2 - Real.sin (θ₂ x) ^ 2| ≤ 2 * |d x| := by
        calc |Real.sin (θ₁ x) ^ 2 - Real.sin (θ₂ x) ^ 2|
            = |Real.sin (θ₁ x) + Real.sin (θ₂ x)| * |Real.sin (θ₁ x) - Real.sin (θ₂ x)| := by
                rw [← abs_mul]; ring_nf
          _ ≤ (|Real.sin (θ₁ x)| + |Real.sin (θ₂ x)|) * |θ₁ x - θ₂ x| :=
                mul_le_mul (abs_add_le _ _) (Real.abs_sin_sub_sin_le _ _)
                  (abs_nonneg _) (add_nonneg (abs_nonneg _) (abs_nonneg _))
          _ ≤ (1 + 1) * |d x| := mul_le_mul_of_nonneg_right
                (add_le_add (Real.abs_sin_le_one _) (Real.abs_sin_le_one _)) (abs_nonneg _)
          _ = 2 * |d x| := by ring
      have hcoeff_le : |q₂ x - (p₂ x)⁻¹| ≤ (p₂ s₀)⁻¹ + |q₂ s₀| := by
        calc |q₂ x - (p₂ x)⁻¹| ≤ |q₂ x| + |(p₂ x)⁻¹| := abs_sub _ _
          _ = (p₂ x)⁻¹ + |q₂ x| := by rw [add_comm, abs_of_pos (inv_pos.2 (hp₂_pos x hx_icc))]
          _ ≤ (p₂ s₀)⁻¹ + |q₂ s₀| := hs₀_max hx_icc
      have hd'_le : d' ≤ K * f x := by
        calc d' ≤ (q₂ x - (p₂ x)⁻¹) * (Real.sin (θ₁ x) ^ 2 - Real.sin (θ₂ x) ^ 2) := hstep₁
          _ ≤ |(q₂ x - (p₂ x)⁻¹) * (Real.sin (θ₁ x) ^ 2 - Real.sin (θ₂ x) ^ 2)| := le_abs_self _
          _ = |q₂ x - (p₂ x)⁻¹| * |Real.sin (θ₁ x) ^ 2 - Real.sin (θ₂ x) ^ 2| := abs_mul _ _
          _ ≤ ((p₂ s₀)⁻¹ + |q₂ s₀|) * (2 * |d x|) :=
                mul_le_mul hcoeff_le hsin_lip (abs_nonneg _)
                  (add_nonneg (inv_nonneg.2 (hp₂_pos s₀ hs₀).le) (abs_nonneg _))
          _ = K * f x := by rw [hfx, abs_of_nonneg hdx_nonneg]; ring
      refine ((hd_deriv.liminf_right_slope_le (hd'_le.trans_lt hr)).and_eventually
        self_mem_nhdsWithin).mono fun z ⟨hz_slope, hxz⟩ ↦ ?_
      rcases le_or_gt 0 (d z) with hdz_nonneg | hdz_neg
      · simpa only [slope_def_module, smul_eq_mul, f, max_eq_left hdz_nonneg, hfx] using hz_slope
      · have hzx_pos : 0 < (z - x)⁻¹ := inv_pos.2 (sub_pos.2 hxz)
        have hfz : f z = 0 := max_eq_right hdz_neg.le
        exact (mul_nonpos_of_nonneg_of_nonpos hzx_pos.le (by linarith [hf_nonneg])).trans_lt hr_pos
  have hgr := le_gronwallBound_of_liminf_deriv_right_le (f := f) (f' := fun x ↦ K * f x)
    (δ := 0) (K := K) (ε := 0) hf_cont hd_slope hf_a (fun _ _ ↦ (add_zero _).ge) t ht
  rw [gronwallBound_ε0_δ0] at hgr
  exact sub_nonpos.1 ((le_max_left (d t) 0).trans hgr)

/-- **Prüfer phase comparison for `ODE.IsPruferSolOn` pairs on `[a, b]`.** If `(r₁, θ₁)` and
`(r₂, θ₂)` solve the Prüfer polar systems for `(p₁, q₁)` and `(p₂, q₂)` on `Icc a b` with
`p₂, q₂` continuous on `Icc a b`, `p₂ t ≤ p₁ t`, `q₁ t ≤ q₂ t`, and `θ₁ a ≤ θ₂ a`, then
`θ₁ t ≤ θ₂ t` for every `t ∈ Icc a b`. -/
theorem IsPruferSolOn.phase_le {p₁ q₁ p₂ q₂ r₁ θ₁ r₂ θ₂ : ℝ → ℝ} {a b : ℝ}
    (hp₂ : ContinuousOn p₂ (Icc a b)) (hq₂ : ContinuousOn q₂ (Icc a b))
    (hp : ∀ t ∈ Icc a b, p₂ t ≤ p₁ t) (hq : ∀ t ∈ Icc a b, q₁ t ≤ q₂ t)
    (h₁ : IsPruferSolOn p₁ q₁ r₁ θ₁ (Icc a b))
    (h₂ : IsPruferSolOn p₂ q₂ r₂ θ₂ (Icc a b)) (hinit : θ₁ a ≤ θ₂ a) :
    ∀ t ∈ Icc a b, θ₁ t ≤ θ₂ t :=
  prufer_phase_le hp₂ hq₂ (fun _ ht ↦ h₂.pos_weight ht) hp hq
    h₁.continuousOn_phase h₂.continuousOn_phase
    (fun _ hs ↦ (h₁.hasDerivWithinAt_phase (Ico_subset_Icc_self hs)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem hs))
    (fun _ hs ↦ (h₂.hasDerivWithinAt_phase (Ico_subset_Icc_self hs)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem hs))
    hinit

end PruferTheory

/-! ### Concrete `[Nontrivial]` Witnesses on `ℝ` -/

section Witnesses

/-- Unit-frequency harmonic oscillator `(sin, cos)` solves `ODE.IsSturmLiouvilleSolOn` with
`p = 1` and `q = 1` on every `S : Set ℝ`. -/
theorem isSturmLiouvilleSolOn_sin_cos (S : Set ℝ) :
    IsSturmLiouvilleSolOn (fun _ ↦ 1) (fun _ ↦ 1) Real.sin Real.cos S := fun t _ ↦
  ⟨zero_lt_one, by simpa only [div_one] using (Real.hasDerivAt_sin t).hasDerivWithinAt,
    by simpa only [one_mul] using (Real.hasDerivAt_cos t).hasDerivWithinAt⟩

/-- Double-frequency harmonic oscillator `(t ↦ sin (2 * t), t ↦ 2 * cos (2 * t))` solves
`ODE.IsSturmLiouvilleSolOn` with `p = 1` and `q = 4` on every `S : Set ℝ`, witnessing Sturm–Picone
comparison against `(sin, cos)` on `[0, π]` via its interior zero at `π / 2 ∈ (0, π)`. -/
theorem isSturmLiouvilleSolOn_sin_two_mul (S : Set ℝ) :
    IsSturmLiouvilleSolOn (fun _ ↦ 1) (fun _ ↦ 4)
      (fun t ↦ Real.sin (2 * t)) (fun t ↦ 2 * Real.cos (2 * t)) S := by
  intro t _
  have hlin : HasDerivAt (fun s : ℝ ↦ 2 * s) 2 t := by
    simpa only [mul_one] using (hasDerivAt_id' t).const_mul (2 : ℝ)
  exact ⟨zero_lt_one,
    (((Real.hasDerivAt_sin (2 * t)).scomp t hlin).hasDerivWithinAt).congr_deriv (by ring),
    ((((Real.hasDerivAt_cos (2 * t)).scomp t hlin).const_mul 2).hasDerivWithinAt).congr_deriv
      (by ring)⟩

/-- Hyperbolic exponential `(exp, exp)` solves `ODE.IsSturmLiouvilleSolOn` with `p = 1` and
`q = -1` on every `S : Set ℝ` while remaining strictly positive everywhere on `ℝ`. -/
theorem isSturmLiouvilleSolOn_exp (S : Set ℝ) :
    IsSturmLiouvilleSolOn (fun _ ↦ 1) (fun _ ↦ -1) Real.exp Real.exp S := fun t _ ↦
  ⟨zero_lt_one, by simpa only [div_one] using (Real.hasDerivAt_exp t).hasDerivWithinAt,
    by simpa only [neg_one_mul, neg_neg] using (Real.hasDerivAt_exp t).hasDerivWithinAt⟩

/-- Unit-amplitude linear-phase pair `(r, θ) = (1, id)` solves `ODE.IsPruferSolOn` with `p = 1` and
`q = 1` on every `S : Set ℝ`. -/
theorem isPruferSolOn_const_one_id (S : Set ℝ) :
    IsPruferSolOn (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) id S := by
  intro t _
  have htrig : Real.cos t ^ 2 / 1 + 1 * Real.sin t ^ 2 = 1 := by
    rw [div_one, one_mul, add_comm]; exact Real.sin_sq_add_cos_sq t
  exact ⟨zero_lt_one, zero_lt_one,
    by simpa only [id_eq, htrig] using (hasDerivAt_id t).hasDerivWithinAt,
    by simpa only [inv_one, sub_self, mul_zero, zero_mul] using
      hasDerivWithinAt_const t S (1 : ℝ)⟩

/-- Negative witness for `ODE.IsSturmLiouvilleSolOn`: `(1, 0)` does not solve `(p, q) = (1, 1)` on
`[0, π]`. -/
theorem not_isSturmLiouvilleSolOn_const_one :
    ¬ IsSturmLiouvilleSolOn (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 0)
        (Icc 0 Real.pi) := by
  intro h
  have hpi : 0 < Real.pi := Real.pi_pos
  have hmid : Real.pi / 2 ∈ Ioo 0 Real.pi := ⟨by linarith, by linarith⟩
  have hd₁ := (h.hasDerivWithinAt_right (Ioo_subset_Icc_self hmid)).hasDerivAt
    (Icc_mem_nhds hmid.1 hmid.2)
  have heq := hd₁.unique (hasDerivAt_const (Real.pi / 2) (0 : ℝ))
  norm_num at heq

/-- Negative witness for `ODE.IsPruferSolOn`: `(r, θ) = (1, 0)` does not solve `(p, q) = (1, 1)` on
`[0, π]`. -/
theorem not_isPruferSolOn_const_zero_phase :
    ¬ IsPruferSolOn (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 0) (Icc 0 Real.pi) := by
  intro h
  have hpi : 0 < Real.pi := Real.pi_pos
  have hmid : Real.pi / 2 ∈ Ioo 0 Real.pi := ⟨by linarith, by linarith⟩
  have hd₁ := (h.hasDerivWithinAt_phase (Ioo_subset_Icc_self hmid)).hasDerivAt
    (Icc_mem_nhds hmid.1 hmid.2)
  have heq := hd₁.unique (hasDerivAt_const (Real.pi / 2) (0 : ℝ))
  simp only [Real.cos_zero, Real.sin_zero] at heq
  norm_num at heq

/-- Combined `[Nontrivial]` dichotomy witness on `[0, π]`: exhibits Sturm–Picone interior zero
forcing (`sin (2 * t)` vanishing at `π / 2 ∈ (0, π)` between consecutive zeros of `sin`),
non-oscillatory positivity (`exp t > 0` for `q = -1`), and both positive and negative instances of
`ODE.IsSturmLiouvilleSolOn` and `ODE.IsPruferSolOn`. -/
theorem exists_sturmLiouville_and_prufer_witnesses :
    (∃ u u₁ v v₁ : ℝ → ℝ,
      IsSturmLiouvilleSolOn (fun _ ↦ 1) (fun _ ↦ 1) u u₁ (Icc 0 Real.pi) ∧
      IsSturmLiouvilleSolOn (fun _ ↦ 1) (fun _ ↦ 4) v v₁ (Icc 0 Real.pi) ∧
      u 0 = 0 ∧ u Real.pi = 0 ∧ (∃ t ∈ Ioo 0 Real.pi, v t = 0)) ∧
    (∃ w w₁ : ℝ → ℝ,
      IsSturmLiouvilleSolOn (fun _ ↦ 1) (fun _ ↦ -1) w w₁ (Icc 0 Real.pi) ∧
      ∀ t ∈ Icc 0 Real.pi, w t ≠ 0) ∧
    (∃ u u₁ : ℝ → ℝ,
      ¬ IsSturmLiouvilleSolOn (fun _ ↦ 1) (fun _ ↦ 1) u u₁ (Icc 0 Real.pi)) ∧
    (∃ r θ : ℝ → ℝ, IsPruferSolOn (fun _ ↦ 1) (fun _ ↦ 1) r θ (Icc 0 Real.pi)) ∧
    (∃ r θ : ℝ → ℝ, ¬ IsPruferSolOn (fun _ ↦ 1) (fun _ ↦ 1) r θ (Icc 0 Real.pi)) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  refine ⟨⟨Real.sin, Real.cos, fun t ↦ Real.sin (2 * t), fun t ↦ 2 * Real.cos (2 * t),
      isSturmLiouvilleSolOn_sin_cos _, isSturmLiouvilleSolOn_sin_two_mul _,
      Real.sin_zero, Real.sin_pi, ⟨Real.pi / 2, ⟨by linarith, by linarith⟩, ?_⟩⟩,
    ⟨Real.exp, Real.exp, isSturmLiouvilleSolOn_exp _, fun t _ ↦ (Real.exp_pos t).ne'⟩,
    ⟨fun _ ↦ 1, fun _ ↦ 0, not_isSturmLiouvilleSolOn_const_one⟩,
    ⟨fun _ ↦ 1, id, isPruferSolOn_const_one_id _⟩,
    ⟨fun _ ↦ 1, fun _ ↦ 0, not_isPruferSolOn_const_zero_phase⟩⟩
  dsimp only; rw [mul_div_cancel₀ _ two_ne_zero]; exact Real.sin_pi

end Witnesses

end ODE

end
