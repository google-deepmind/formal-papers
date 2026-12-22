module

public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import PaperLib.Analysis.ODE.Floquet
import PaperLib.Analysis.ODE.Wronskian

/-!
# Ermakov–Pinney Equation, Lewis–Ermakov Invariant, and Pinney Superposition

Classical theory of the nonlinear Ermakov–Pinney equation $w''(t) + f(t) w(t) = c / w(t)^3$
paired with the linear auxiliary equation $z''(t) + f(t) z(t) = 0$ (Ermakov 1880, Pinney 1950,
Lewis 1967):

1. **Solution predicates**: local `ODE.IsErmakovPinneySolOn` and global `ODE.IsErmakovPinneySol`
   (`C²`, `0 < w t`, `w''(t) + f(t) w(t) = c / w(t)^3`), with `_def`, `_iff`, and accessors.
2. **Lewis–Ermakov conservation**: `ODE.lewisErmakovInvariant`, vanishing derivative
   (`ODE.hasDerivAt_lewisErmakovInvariant`), interval constancy
   (`ODE.lewisErmakovInvariant_eq_on_Icc`), and global constancy (`ODE.lewisErmakovInvariant_eq`).
3. **Pinney superposition and global existence**: `ODE.isErmakovPinneySol_sqrt_sq_add_mul_sq` and
   `ODE.exists_isErmakovPinneySol` for continuous `f`, `0 < c`, `0 < w₀`, `w₁ ∈ ℝ`.
4. **Periodicity**: `ODE.periodic_of_periodic_sq_isErmakovPinneySol`,
   `ODE.periodic_lewisErmakovInvariant_coeffs`, and `ODE.periodic_lewisErmakovInvariant`.
5. **Witnesses**: `ODE.const_isErmakovPinneySol`, `ODE.harmonic_nonaut_lewisErmakov_witness`, and
   `ODE.not_isErmakovPinneySol_const_one_two`.

## Main declarations

* `ODE.IsErmakovPinneySolOn`, `ODE.isErmakovPinneySolOn_def`, `ODE.isErmakovPinneySolOn_iff`,
  `ODE.IsErmakovPinneySolOn.mono`, `ODE.IsErmakovPinneySol`, `ODE.isErmakovPinneySol_def`,
  `ODE.isErmakovPinneySol_iff`, `ODE.isErmakovPinneySolOn_univ_iff`,
  `ODE.IsErmakovPinneySol.on`.
* `ODE.lewisErmakovInvariant`, `ODE.lewisErmakovInvariant_def`,
  `ODE.lewisErmakovInvariant_apply`, `ODE.lewisErmakovInvariant_nonneg`,
  `ODE.hasDerivAt_lewisErmakovInvariant`,
  `ODE.IsErmakovPinneySolOn.hasDerivAt_lewisErmakovInvariant`,
  `ODE.lewisErmakovInvariant_eq_on_Icc`, `ODE.lewisErmakovInvariant_eq`.
* `ODE.isErmakovPinneySol_sqrt_sq_add_mul_sq`, `ODE.exists_isErmakovPinneySol`.
* `ODE.periodic_of_periodic_sq_isErmakovPinneySol`,
  `ODE.periodic_lewisErmakovInvariant_coeffs`, `ODE.periodic_lewisErmakovInvariant`.
* `ODE.const_isErmakovPinneySol`, `ODE.harmonic_nonaut_lewisErmakov_witness`,
  `ODE.not_isErmakovPinneySol_const_one_two`.

## References

* Johannes Hagel, *Tube Integrability in a Time-Dependent Nonlinear Oscillator*,
  arXiv:2511.13740 (2025) (source licensed under CC BY 4.0).
-/

public section

open Filter Function Set

namespace ODE

/-! ### 1. Solution Predicates and Basic API -/

section Predicates

/-- A function `w : ℝ → ℝ` is a **local Ermakov–Pinney solution** on `U ⊆ ℝ` for frequency
coefficient `f` and coupling parameter `c` if at every `t ∈ U`, `w` is `C²` around `t`,
strictly positive (`0 < w t`), and satisfies `w''(t) + f(t) * w(t) = c / w(t)^3`. -/
def IsErmakovPinneySolOn (U : Set ℝ) (f : ℝ → ℝ) (c : ℝ) (w : ℝ → ℝ) : Prop :=
  ∀ t ∈ U, ContDiffAt ℝ 2 w t ∧ 0 < w t ∧ deriv (deriv w) t + f t * w t = c / (w t) ^ 3

/-- Defining equation for `ODE.IsErmakovPinneySolOn`. -/
theorem isErmakovPinneySolOn_def (U : Set ℝ) (f : ℝ → ℝ) (c : ℝ) (w : ℝ → ℝ) :
    IsErmakovPinneySolOn U f c w =
      (∀ t ∈ U, ContDiffAt ℝ 2 w t ∧ 0 < w t ∧ deriv (deriv w) t + f t * w t = c / (w t) ^ 3) :=
  by rfl

@[simp, grind =]
theorem isErmakovPinneySolOn_iff {U : Set ℝ} {f : ℝ → ℝ} {c : ℝ} {w : ℝ → ℝ} :
    IsErmakovPinneySolOn U f c w ↔
      ∀ t ∈ U, ContDiffAt ℝ 2 w t ∧ 0 < w t ∧ deriv (deriv w) t + f t * w t = c / (w t) ^ 3 :=
  by exact Iff.rfl

private lemma hasDerivAt_of_contDiffAt_two {g : ℝ → ℝ} {t : ℝ} (hg : ContDiffAt ℝ 2 g t) :
    HasDerivAt g (deriv g t) t :=
  (hg.differentiableAt (by simp)).hasDerivAt

private lemma hasDerivAt_deriv_of_contDiffAt_two {g : ℝ → ℝ} {t : ℝ} (hg : ContDiffAt ℝ 2 g t) :
    HasDerivAt (deriv g) (deriv (deriv g) t) t :=
  ((hg.derivWithin (m := 1) le_rfl).differentiableAt (by simp)).hasDerivAt

namespace IsErmakovPinneySolOn

variable {U V : Set ℝ} {f : ℝ → ℝ} {c : ℝ} {w : ℝ → ℝ}

/-- Restriction of a local Ermakov–Pinney solution to a subset `U ⊆ V`. -/
theorem mono (hw : IsErmakovPinneySolOn V f c w) (hUV : U ⊆ V) :
    IsErmakovPinneySolOn U f c w := fun t ht ↦ hw t (hUV ht)

/-- Pointwise `C²` regularity of a local Ermakov–Pinney solution at `t ∈ U`. -/
theorem contDiffAt (hw : IsErmakovPinneySolOn U f c w) {t : ℝ} (ht : t ∈ U) :
    ContDiffAt ℝ 2 w t := (hw t ht).1

/-- Strict positivity of a local Ermakov–Pinney solution at `t ∈ U`. -/
theorem pos (hw : IsErmakovPinneySolOn U f c w) {t : ℝ} (ht : t ∈ U) : 0 < w t := (hw t ht).2.1

/-- Nonvanishing of a local Ermakov–Pinney solution at `t ∈ U`. -/
theorem ne_zero (hw : IsErmakovPinneySolOn U f c w) {t : ℝ} (ht : t ∈ U) :
    w t ≠ 0 := (hw.pos ht).ne'

/-- Pointwise Ermakov–Pinney differential equation at `t ∈ U`. -/
theorem ode (hw : IsErmakovPinneySolOn U f c w) {t : ℝ} (ht : t ∈ U) :
    deriv (deriv w) t + f t * w t = c / (w t) ^ 3 := (hw t ht).2.2

/-- First derivative relation for a local Ermakov–Pinney solution at `t ∈ U`. -/
theorem hasDerivAt (hw : IsErmakovPinneySolOn U f c w) {t : ℝ} (ht : t ∈ U) :
    HasDerivAt w (deriv w t) t := hasDerivAt_of_contDiffAt_two (hw.contDiffAt ht)

/-- Second derivative relation for a local Ermakov–Pinney solution at `t ∈ U`. -/
theorem hasDerivAt_deriv (hw : IsErmakovPinneySolOn U f c w) {t : ℝ} (ht : t ∈ U) :
    HasDerivAt (deriv w) (deriv (deriv w) t) t :=
  hasDerivAt_deriv_of_contDiffAt_two (hw.contDiffAt ht)

/-- Continuity on `U` of a local Ermakov–Pinney solution. -/
theorem continuousOn (hw : IsErmakovPinneySolOn U f c w) : ContinuousOn w U :=
  fun _ ht ↦ (hw.contDiffAt ht).continuousAt.continuousWithinAt

end IsErmakovPinneySolOn

/-- A function `w : ℝ → ℝ` is a **global Ermakov–Pinney solution** on `ℝ` for frequency
coefficient `f` and coupling parameter `c` if `w ∈ C²(ℝ)`, `0 < w t` for all `t : ℝ`, and
`w''(t) + f(t) * w(t) = c / w(t)^3` everywhere on `ℝ`. -/
def IsErmakovPinneySol (f : ℝ → ℝ) (c : ℝ) (w : ℝ → ℝ) : Prop :=
  ContDiff ℝ 2 w ∧ ∀ t : ℝ, 0 < w t ∧ deriv (deriv w) t + f t * w t = c / (w t) ^ 3

/-- Defining equation for `ODE.IsErmakovPinneySol`. -/
theorem isErmakovPinneySol_def (f : ℝ → ℝ) (c : ℝ) (w : ℝ → ℝ) :
    IsErmakovPinneySol f c w =
      (ContDiff ℝ 2 w ∧ ∀ t : ℝ, 0 < w t ∧ deriv (deriv w) t + f t * w t = c / (w t) ^ 3) :=
  by rfl

@[simp, grind =]
theorem isErmakovPinneySol_iff {f : ℝ → ℝ} {c : ℝ} {w : ℝ → ℝ} :
    IsErmakovPinneySol f c w ↔
      ContDiff ℝ 2 w ∧ ∀ t : ℝ, 0 < w t ∧ deriv (deriv w) t + f t * w t = c / (w t) ^ 3 :=
  by exact Iff.rfl

/-- Equivalence between global Ermakov–Pinney solutions and local solutions on `Set.univ`. -/
theorem isErmakovPinneySolOn_univ_iff {f : ℝ → ℝ} {c : ℝ} {w : ℝ → ℝ} :
    IsErmakovPinneySolOn Set.univ f c w ↔ IsErmakovPinneySol f c w := by
  rw [isErmakovPinneySolOn_iff, isErmakovPinneySol_iff, contDiff_iff_contDiffAt]
  exact ⟨fun h ↦ ⟨fun t ↦ (h t (mem_univ t)).1, fun t ↦ (h t (mem_univ t)).2⟩,
    fun h t _ ↦ ⟨h.1 t, h.2 t⟩⟩

namespace IsErmakovPinneySol

variable {f : ℝ → ℝ} {c : ℝ} {w : ℝ → ℝ}

/-- Restriction of a global Ermakov–Pinney solution to an arbitrary set `U ⊆ ℝ`. -/
theorem «on» (hw : IsErmakovPinneySol f c w) (U : Set ℝ) : IsErmakovPinneySolOn U f c w :=
  (isErmakovPinneySolOn_univ_iff.mpr hw).mono (subset_univ U)

/-- Global `C²` regularity of a global Ermakov–Pinney solution. -/
theorem contDiff (hw : IsErmakovPinneySol f c w) : ContDiff ℝ 2 w := hw.1

/-- Pointwise `C²` regularity of a global Ermakov–Pinney solution at `t`. -/
theorem contDiffAt (hw : IsErmakovPinneySol f c w) (t : ℝ) : ContDiffAt ℝ 2 w t :=
  hw.contDiff.contDiffAt

/-- Strict positivity of a global Ermakov–Pinney solution at `t`. -/
theorem pos (hw : IsErmakovPinneySol f c w) (t : ℝ) : 0 < w t := (hw.2 t).1

/-- Nonvanishing of a global Ermakov–Pinney solution at `t`. -/
theorem ne_zero (hw : IsErmakovPinneySol f c w) (t : ℝ) : w t ≠ 0 := (hw.pos t).ne'

/-- Pointwise Ermakov–Pinney differential equation at `t`. -/
theorem ode (hw : IsErmakovPinneySol f c w) (t : ℝ) :
    deriv (deriv w) t + f t * w t = c / (w t) ^ 3 := (hw.2 t).2

/-- First derivative relation for a global Ermakov–Pinney solution at `t`. -/
theorem hasDerivAt (hw : IsErmakovPinneySol f c w) (t : ℝ) :
    HasDerivAt w (deriv w t) t := hasDerivAt_of_contDiffAt_two (hw.contDiffAt t)

/-- Second derivative relation for a global Ermakov–Pinney solution at `t`. -/
theorem hasDerivAt_deriv (hw : IsErmakovPinneySol f c w) (t : ℝ) :
    HasDerivAt (deriv w) (deriv (deriv w) t) t :=
  hasDerivAt_deriv_of_contDiffAt_two (hw.contDiffAt t)

/-- Global continuity of a global Ermakov–Pinney solution. -/
theorem continuous (hw : IsErmakovPinneySol f c w) : Continuous w := hw.contDiff.continuous

/-- Global continuity of the first derivative of a global Ermakov–Pinney solution. -/
theorem continuous_deriv (hw : IsErmakovPinneySol f c w) : Continuous (deriv w) :=
  hw.contDiff.continuous_deriv (by decide)

end IsErmakovPinneySol

end Predicates

/-! ### 2. Lewis–Ermakov Invariant and Conservation Theory -/

section Conservation

/-- The **Lewis–Ermakov invariant** pairing a positive auxiliary function `w : ℝ → ℝ` and coupling
constant `c : ℝ` with state `(z, p)` at time `t`, given by
`(1 / 2) * (c * (z / w t)^2 + (w t * p - w'(t) * z)^2)`. -/
noncomputable def lewisErmakovInvariant (c : ℝ) (w : ℝ → ℝ) (z p t : ℝ) : ℝ :=
  1 / 2 * (c * (z / w t) ^ 2 + (w t * p - deriv w t * z) ^ 2)

/-- Function-level defining equation for `ODE.lewisErmakovInvariant`. -/
theorem lewisErmakovInvariant_def (c : ℝ) (w : ℝ → ℝ) :
    lewisErmakovInvariant c w =
      fun z p t ↦ 1 / 2 * (c * (z / w t) ^ 2 + (w t * p - deriv w t * z) ^ 2) :=
  by rfl

/-- Pointwise evaluation formula for `ODE.lewisErmakovInvariant`. -/
@[simp, grind =]
theorem lewisErmakovInvariant_apply (c : ℝ) (w : ℝ → ℝ) (z p t : ℝ) :
    lewisErmakovInvariant c w z p t =
      1 / 2 * (c * (z / w t) ^ 2 + (w t * p - deriv w t * z) ^ 2) :=
  by rfl

/-- Nonnegativity of the Lewis–Ermakov invariant whenever `0 ≤ c`. -/
theorem lewisErmakovInvariant_nonneg {c : ℝ} (hc : 0 ≤ c) (w : ℝ → ℝ) (z p t : ℝ) :
    0 ≤ lewisErmakovInvariant c w z p t := by
  rw [lewisErmakovInvariant_apply]
  positivity

/-- **Pointwise Lewis–Ermakov conservation law.** If at time `t`, `w` is `C²` with `0 < w t` and
solves `w''(t) + f(t) w(t) = c / w(t)^3`, while `z` is `C²` and solves `z''(t) + f(t) z(t) = 0`,
then `s ↦ lewisErmakovInvariant c w (z s) (deriv z s) s` has derivative `0` at `t`. -/
theorem hasDerivAt_lewisErmakovInvariant {f : ℝ → ℝ} {c : ℝ} {w z : ℝ → ℝ} {t : ℝ}
    (hw : ContDiffAt ℝ 2 w t) (hwpos : 0 < w t)
    (hweq : deriv (deriv w) t + f t * w t = c / (w t) ^ 3)
    (hz : ContDiffAt ℝ 2 z t) (hzeq : deriv (deriv z) t + f t * z t = 0) :
    HasDerivAt (fun s ↦ lewisErmakovInvariant c w (z s) (deriv z s) s) 0 t := by
  have hdw : HasDerivAt w (deriv w t) t := hasDerivAt_of_contDiffAt_two hw
  have hd2w : HasDerivAt (deriv w) (deriv (deriv w) t) t := hasDerivAt_deriv_of_contDiffAt_two hw
  have hdz : HasDerivAt z (deriv z t) t := hasDerivAt_of_contDiffAt_two hz
  have hd2z : HasDerivAt (deriv z) (deriv (deriv z) t) t := hasDerivAt_deriv_of_contDiffAt_two hz
  have hw0 : w t ≠ 0 := hwpos.ne'
  have hq : HasDerivAt (fun s ↦ z s / w s)
      ((deriv z t * w t - z t * deriv w t) / (w t) ^ 2) t :=
    hdz.div hdw hw0
  have hq2 : HasDerivAt (fun s ↦ c * (z s / w s) ^ 2)
      (c * (2 * (z t / w t) ^ 1 * ((deriv z t * w t - z t * deriv w t) / (w t) ^ 2))) t :=
    (hq.pow 2).const_mul c
  have hW : HasDerivAt (fun s ↦ w s * deriv z s - deriv w s * z s)
      ((deriv w t * deriv z t + w t * deriv (deriv z) t) -
        (deriv (deriv w) t * z t + deriv w t * deriv z t)) t :=
    (hdw.mul hd2z).sub (hd2w.mul hdz)
  have hW2 : HasDerivAt (fun s ↦ (w s * deriv z s - deriv w s * z s) ^ 2)
      (2 * (w t * deriv z t - deriv w t * z t) ^ 1 *
        ((deriv w t * deriv z t + w t * deriv (deriv z) t) -
          (deriv (deriv w) t * z t + deriv w t * deriv z t))) t :=
    hW.pow 2
  have hsum : HasDerivAt
      (fun s ↦ 1 / 2 * (c * (z s / w s) ^ 2 + (w s * deriv z s - deriv w s * z s) ^ 2)) 0 t := by
    refine ((hq2.add hW2).const_mul (1 / 2)).congr_deriv ?_
    have hd2w' : deriv (deriv w) t = c / (w t) ^ 3 - f t * w t := by linarith
    have hd2z' : deriv (deriv z) t = -f t * z t := by linarith
    rw [hd2w', hd2z']
    field_simp [hw0]
    ring
  simpa only [lewisErmakovInvariant_apply] using hsum

/-- Local-solution form of `ODE.hasDerivAt_lewisErmakovInvariant` at any `t ∈ U`. -/
theorem IsErmakovPinneySolOn.hasDerivAt_lewisErmakovInvariant {U : Set ℝ} {f : ℝ → ℝ} {c : ℝ}
    {w z : ℝ → ℝ} {t : ℝ} (hw : IsErmakovPinneySolOn U f c w) (ht : t ∈ U)
    (hz : ContDiffAt ℝ 2 z t) (hzeq : deriv (deriv z) t + f t * z t = 0) :
    HasDerivAt (fun s ↦ lewisErmakovInvariant c w (z s) (deriv z s) s) 0 t :=
  ODE.hasDerivAt_lewisErmakovInvariant (hw.contDiffAt ht) (hw.pos ht) (hw.ode ht) hz hzeq

/-- **Interval conservation of the Lewis–Ermakov invariant.** If `w` solves the Ermakov–Pinney
equation on `U`, `[a, b] ⊆ U`, and `z` is a `C²` solution of `z'' + f z = 0` on `[a, b]`, then the
Lewis–Ermakov invariant takes the same value at any two points `x, y ∈ [a, b]`. -/
theorem lewisErmakovInvariant_eq_on_Icc {U : Set ℝ} {f : ℝ → ℝ} {c : ℝ} {w z : ℝ → ℝ}
    {a b : ℝ} (hw : IsErmakovPinneySolOn U f c w) (hU : Icc a b ⊆ U)
    (hz : ∀ t ∈ Icc a b, ContDiffAt ℝ 2 z t ∧ deriv (deriv z) t + f t * z t = 0)
    {x y : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    lewisErmakovInvariant c w (z x) (deriv z x) x =
      lewisErmakovInvariant c w (z y) (deriv z y) y := by
  let I : ℝ → ℝ := fun s ↦ lewisErmakovInvariant c w (z s) (deriv z s) s
  have hder : ∀ t ∈ Icc a b, HasDerivAt I 0 t := fun t ht ↦
    hw.hasDerivAt_lewisErmakovInvariant (hU ht) (hz t ht).1 (hz t ht).2
  have hconst : ∀ t ∈ Icc a b, I t = I a :=
    constant_of_has_deriv_right_zero
      (fun t ht ↦ (hder t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hder t (mem_Icc_of_Ico ht)).hasDerivWithinAt)
  exact (hconst x hx).trans (hconst y hy).symm

/-- **Global conservation of the Lewis–Ermakov invariant.** If `w` is a global Ermakov–Pinney
solution and `z ∈ C²(ℝ)` solves `z'' + f z = 0` on `ℝ`, then
`t ↦ lewisErmakovInvariant c w (z t) (deriv z t) t` is constant on `ℝ`. -/
theorem lewisErmakovInvariant_eq {f : ℝ → ℝ} {c : ℝ} {w z : ℝ → ℝ}
    (hw : IsErmakovPinneySol f c w) (hz : ContDiff ℝ 2 z)
    (hzeq : ∀ t : ℝ, deriv (deriv z) t + f t * z t = 0) (t s : ℝ) :
    lewisErmakovInvariant c w (z t) (deriv z t) t =
      lewisErmakovInvariant c w (z s) (deriv z s) s := by
  let I : ℝ → ℝ := fun τ ↦ lewisErmakovInvariant c w (z τ) (deriv z τ) τ
  have hder : ∀ τ : ℝ, HasDerivAt I 0 τ := fun τ ↦
    hasDerivAt_lewisErmakovInvariant (hw.contDiffAt τ) (hw.pos τ) (hw.ode τ)
      hz.contDiffAt (hzeq τ)
  exact is_const_of_deriv_eq_zero (fun τ ↦ (hder τ).differentiableAt)
    (fun τ ↦ (hder τ).deriv) t s

end Conservation

/-! ### 3. Pinney's Nonlinear Superposition and Global Existence Theorem -/

section PinneyExistence

open scoped Matrix Matrix.Norms.Operator

private lemma contDiff_two_of_secondOrder_linear {f u u' : ℝ → ℝ} (hf : Continuous f)
    (hu : ∀ t, HasDerivAt u (u' t) t) (hu' : ∀ t, HasDerivAt u' (-f t * u t) t) :
    ContDiff ℝ 2 u := by
  have hu_diff : Differentiable ℝ u := fun t ↦ (hu t).differentiableAt
  have hu'_diff : Differentiable ℝ u' := fun t ↦ (hu' t).differentiableAt
  have hdu : deriv u = u' := funext fun t ↦ (hu t).deriv
  have hdu' : deriv u' = fun t ↦ -f t * u t := funext fun t ↦ (hu' t).deriv
  have hcd1 : ContDiff ℝ 1 u' := by
    rw [contDiff_one_iff_deriv]
    refine ⟨hu'_diff, ?_⟩
    rw [hdu']
    exact hf.neg.mul hu_diff.continuous
  rw [show (2 : WithTop ℕ∞) = ((1 : ℕ∞) : WithTop ℕ∞) + 1 from rfl, contDiff_succ_iff_deriv]
  exact ⟨hu_diff, fun h ↦ absurd h (by simp), hdu ▸ hcd1⟩

/-- **Pinney's nonlinear superposition formula (Pinney 1950).** Given a continuous coefficient
`f : ℝ → ℝ`, coupling parameter `c > 0`, and two global solutions `(u, u')`, `(v, v')` of
`y'' + f y = 0` satisfying `u(0) v'(0) - u'(0) v(0) = 1`, the function
`w(t) = √(u(t)^2 + c * v(t)^2)` is a global Ermakov–Pinney solution on `ℝ` with derivative
`w'(t) = (u(t) u'(t) + c v(t) v'(t)) / w(t)`. -/
theorem isErmakovPinneySol_sqrt_sq_add_mul_sq {f : ℝ → ℝ} (hf : Continuous f) {c : ℝ}
    (hc : 0 < c) {u u' v v' : ℝ → ℝ}
    (hu : ∀ t, HasDerivAt u (u' t) t) (hu' : ∀ t, HasDerivAt u' (-f t * u t) t)
    (hv : ∀ t, HasDerivAt v (v' t) t) (hv' : ∀ t, HasDerivAt v' (-f t * v t) t)
    (hW : u 0 * v' 0 - u' 0 * v 0 = 1) :
    IsErmakovPinneySol f c (fun t ↦ Real.sqrt (u t ^ 2 + c * v t ^ 2)) ∧
      ∀ t : ℝ, deriv (fun s ↦ Real.sqrt (u s ^ 2 + c * v s ^ 2)) t =
        (u t * u' t + c * v t * v' t) / Real.sqrt (u t ^ 2 + c * v t ^ 2) := by
  let p : ℝ → ℝ := fun t ↦ u t ^ 2 + c * v t ^ 2
  let q : ℝ → ℝ := fun t ↦ u t * u' t + c * v t * v' t
  let w : ℝ → ℝ := fun t ↦ Real.sqrt (p t)
  have hW_const : ∀ t : ℝ, u t * v' t - u' t * v t = 1 := by
    intro t
    have h := TauCeti.scalarWronskian_eq_of_hasDerivAt (q := fun s ↦ -f s) hu hu' hv hv' t 0
    simp only [TauCeti.scalarWronskian_apply] at h
    linarith [h, hW]
  have hp_pos : ∀ t : ℝ, 0 < p t := by
    intro t
    have hnonneg : 0 ≤ p t := by positivity
    refine lt_of_le_of_ne hnonneg ?_
    intro h0
    have h0' : u t ^ 2 + c * v t ^ 2 = 0 := h0.symm
    have hsq1 : u t ^ 2 = 0 := by nlinarith [sq_nonneg (u t), sq_nonneg (v t)]
    have hsq2 : c * v t ^ 2 = 0 := by nlinarith [sq_nonneg (u t), sq_nonneg (v t)]
    have hu0 : u t = 0 := sq_eq_zero_iff.mp hsq1
    have hv0 : v t = 0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp hsq2).resolve_left hc.ne')
    have h1 := hW_const t
    rw [hu0, hv0, zero_mul, mul_zero, sub_zero] at h1
    exact zero_ne_one h1
  have hw_pos : ∀ t : ℝ, 0 < w t := fun t ↦ Real.sqrt_pos.mpr (hp_pos t)
  have hp_cd : ContDiff ℝ 2 p := by
    have hu_cd : ContDiff ℝ 2 u := contDiff_two_of_secondOrder_linear hf hu hu'
    have hv_cd : ContDiff ℝ 2 v := contDiff_two_of_secondOrder_linear hf hv hv'
    exact (hu_cd.pow 2).add (contDiff_const.mul (hv_cd.pow 2))
  have hw_cd : ContDiff ℝ 2 w :=
    contDiff_iff_contDiffAt.mpr fun t ↦
      (Real.contDiffAt_sqrt (hp_pos t).ne').comp t hp_cd.contDiffAt
  have hp_deriv : ∀ t : ℝ, HasDerivAt p (2 * q t) t := fun t ↦ by
    have h1 : HasDerivAt (fun s ↦ u s ^ 2) (2 * u t ^ 1 * u' t) t := (hu t).pow 2
    have h2 : HasDerivAt (fun s ↦ c * v s ^ 2) (c * (2 * v t ^ 1 * v' t)) t :=
      ((hv t).pow 2).const_mul c
    exact (h1.add h2).congr_deriv (by simp only [pow_one, q]; ring)
  have hw_deriv : ∀ t : ℝ, HasDerivAt w (q t / w t) t := fun t ↦ by
    refine ((hp_deriv t).sqrt (hp_pos t).ne').congr_deriv ?_
    have hw0 : w t ≠ 0 := (hw_pos t).ne'
    simp only [w]
    field_simp [hw0]
  have hdw_eq : deriv w = fun t ↦ q t / w t := funext fun t ↦ (hw_deriv t).deriv
  have hq_deriv : ∀ t : ℝ, HasDerivAt q (u' t ^ 2 + c * v' t ^ 2 - f t * p t) t := fun t ↦ by
    have h1 : HasDerivAt (fun s ↦ u s * u' s) (u' t * u' t + u t * (-f t * u t)) t :=
      (hu t).mul (hu' t)
    have h2 : HasDerivAt (fun s ↦ c * v s * v' s)
        ((c * v' t) * v' t + (c * v t) * (-f t * v t)) t :=
      ((hv t).const_mul c).mul (hv' t)
    exact (h1.add h2).congr_deriv (by simp only [p]; ring)
  have hdw_deriv : ∀ t : ℝ, HasDerivAt (deriv w)
      (((u' t ^ 2 + c * v' t ^ 2 - f t * p t) * w t - q t * (q t / w t)) / (w t) ^ 2) t := by
    intro t
    rw [hdw_eq]
    exact (hq_deriv t).div (hw_deriv t) (hw_pos t).ne'
  refine ⟨isErmakovPinneySol_iff.mpr ⟨hw_cd, fun t ↦ ⟨hw_pos t, ?_⟩⟩, ?_⟩
  · change deriv (deriv w) t + f t * w t = c / w t ^ 3
    rw [(hdw_deriv t).deriv]
    have hw0 : w t ≠ 0 := (hw_pos t).ne'
    have hwsq : w t ^ 2 = p t := Real.sq_sqrt (hp_pos t).le
    have hWsq : (u t * v' t - u' t * v t) ^ 2 = 1 := by rw [hW_const t, one_pow]
    field_simp [hw0]
    have hlag : (u' t ^ 2 + c * v' t ^ 2) * (u t ^ 2 + c * v t ^ 2) -
        (u t * u' t + c * v t * v' t) ^ 2 = c * (u t * v' t - u' t * v t) ^ 2 := by ring
    calc
      (u' t ^ 2 + c * v' t ^ 2 - f t * p t) * w t ^ 2 - q t ^ 2 + f t * w t ^ 4
        = (u' t ^ 2 + c * v' t ^ 2) * w t ^ 2 - q t ^ 2 +
            f t * (w t ^ 4 - p t * w t ^ 2) := by ring
      _ = (u' t ^ 2 + c * v' t ^ 2) * p t - q t ^ 2 +
            f t * (p t ^ 2 - p t * p t) := by rw [show w t ^ 4 = (w t ^ 2) ^ 2 by ring, hwsq]
      _ = c * (u t * v' t - u' t * v t) ^ 2 := by simp only [p, q]; linarith [hlag]
      _ = c := by rw [hWsq, mul_one]
  · intro t
    exact (hw_deriv t).deriv

private lemma hillCompanion_hasDerivAt {f : ℝ → ℝ} (hf : Continuous f) (vec : Fin 2 → ℝ) :
    let X : ℝ → Matrix (Fin 2) (Fin 2) ℝ :=
      fun t ↦ TauCeti.dysonSeriesLeft (Matrix.hillCompanionMatrix f) t
    (∀ t : ℝ, HasDerivAt (fun s ↦ (X s *ᵥ vec) 0) ((X t *ᵥ vec) 1) t) ∧
      (∀ t : ℝ, HasDerivAt (fun s ↦ (X s *ᵥ vec) 1) (-f t * (X t *ᵥ vec) 0) t) := by
  intro X
  have hA : Continuous (Matrix.hillCompanionMatrix f) := Matrix.continuous_hillCompanionMatrix hf
  have hcomp : ∀ (i : Fin 2) (t : ℝ),
      HasDerivAt (fun s ↦ (X s *ᵥ vec) i)
        ((Matrix.hillCompanionMatrix f t *ᵥ (X t *ᵥ vec)) i) t := fun i t ↦
    (Iff.mp hasDerivAt_pi (TauCeti.hasDerivAt_dysonSeriesLeft_mulVec hA vec t)) i
  refine ⟨fun t ↦ (hcomp 0 t).congr_deriv ?_, fun t ↦ (hcomp 1 t).congr_deriv ?_⟩
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.hillCompanionMatrix_apply]
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.hillCompanionMatrix_apply]

/-- **Pinney's global existence theorem (Pinney 1950).** For every continuous coefficient
`f : ℝ → ℝ`, positive coupling constant `c > 0`, positive initial value `w₀ > 0`, and initial
slope `w₁ : ℝ`, there exists a global Ermakov–Pinney solution `w` on `ℝ` satisfying `w 0 = w₀`
and `deriv w 0 = w₁`. -/
theorem exists_isErmakovPinneySol {f : ℝ → ℝ} (hf : Continuous f) {c : ℝ} (hc : 0 < c)
    {w₀ : ℝ} (hw₀ : 0 < w₀) (w₁ : ℝ) :
    ∃ w : ℝ → ℝ, IsErmakovPinneySol f c w ∧ w 0 = w₀ ∧ deriv w 0 = w₁ := by
  let X : ℝ → Matrix (Fin 2) (Fin 2) ℝ :=
    fun t ↦ TauCeti.dysonSeriesLeft (Matrix.hillCompanionMatrix f) t
  let v₀ : Fin 2 → ℝ := ![w₀, w₁]
  let v₁ : Fin 2 → ℝ := ![0, 1 / w₀]
  let u : ℝ → ℝ := fun t ↦ (X t *ᵥ v₀) 0
  let u' : ℝ → ℝ := fun t ↦ (X t *ᵥ v₀) 1
  let v : ℝ → ℝ := fun t ↦ (X t *ᵥ v₁) 0
  let v' : ℝ → ℝ := fun t ↦ (X t *ᵥ v₁) 1
  have hu := hillCompanion_hasDerivAt hf v₀
  have hv := hillCompanion_hasDerivAt hf v₁
  have hX0 : X 0 = 1 := TauCeti.dysonSeriesLeft_zero _
  have hu0 : u 0 = w₀ := by simp [u, hX0, v₀]
  have hu'0 : u' 0 = w₁ := by simp [u', hX0, v₀]
  have hv0 : v 0 = 0 := by simp [v, hX0, v₁]
  have hv'0 : v' 0 = 1 / w₀ := by simp [v', hX0, v₁]
  have hW : u 0 * v' 0 - u' 0 * v 0 = 1 := by
    rw [hu0, hu'0, hv0, hv'0]
    field_simp [hw₀.ne']
    ring
  obtain ⟨hsol, hderiv⟩ :=
    isErmakovPinneySol_sqrt_sq_add_mul_sq hf hc hu.1 hu.2 hv.1 hv.2 hW
  refine ⟨fun t ↦ Real.sqrt (u t ^ 2 + c * v t ^ 2), hsol, ?_, ?_⟩
  · simp [hu0, hv0, Real.sqrt_sq hw₀.le]
  · rw [hderiv 0]
    change (u 0 * u' 0 + c * v 0 * v' 0) / Real.sqrt (u 0 ^ 2 + c * v 0 ^ 2) = w₁
    rw [hu0, hu'0, hv0, hv'0]
    simp only [mul_zero, zero_mul, add_zero, zero_pow (by decide : 2 ≠ 0), Real.sqrt_sq hw₀.le]
    field_simp [hw₀.ne']

end PinneyExistence

/-! ### 4. Periodicity Characterization -/

section Periodicity

private lemma periodic_deriv_of_periodic {g : ℝ → ℝ} {T : ℝ} (hg : Function.Periodic g T) :
    Function.Periodic (deriv g) T := by
  intro t
  have hshift : (fun s ↦ g (s + T)) = g := funext hg
  calc
    deriv g (t + T) = deriv (fun s ↦ g (s + T)) t := (deriv_comp_add_const g T t).symm
    _ = deriv g t := by rw [hshift]

/-- **Periodicity characterization of Ermakov–Pinney solutions.** If `w` is a global
Ermakov–Pinney solution for `f` and `c` such that `w ^ 2` is `T`-periodic (for any `T : ℝ`), then
both `w` and the frequency coefficient `f` are `T`-periodic. -/
theorem periodic_of_periodic_sq_isErmakovPinneySol {f : ℝ → ℝ} {c : ℝ} {w : ℝ → ℝ} {T : ℝ}
    (hw : IsErmakovPinneySol f c w) (hsq : Function.Periodic (fun t ↦ (w t) ^ 2) T) :
    Function.Periodic w T ∧ Function.Periodic f T := by
  have hw_per : Function.Periodic w T := by
    intro t
    have h1 := congrArg Real.sqrt (hsq t)
    simpa only [Real.sqrt_sq (hw.pos (t + T)).le, Real.sqrt_sq (hw.pos t).le] using h1
  have hdw_per : Function.Periodic (deriv w) T := periodic_deriv_of_periodic hw_per
  have hd2w_per : Function.Periodic (deriv (deriv w)) T := periodic_deriv_of_periodic hdw_per
  refine ⟨hw_per, fun t ↦ ?_⟩
  have hT := hw.ode (t + T)
  have ht := hw.ode t
  rw [hd2w_per t, hw_per t] at hT
  have hmul : f (t + T) * w t = f t * w t := by linarith
  exact mul_right_cancel₀ (hw.pos t).ne' hmul

/-- If `w : ℝ → ℝ` is `T`-periodic, then all four quadratic coefficients appearing in the
Lewis–Ermakov invariant—`w(t)^(-2)`, `w(t)^2`, `w(t) * w'(t)`, and `w'(t)^2`—are `T`-periodic. -/
theorem periodic_lewisErmakovInvariant_coeffs {w : ℝ → ℝ} {T : ℝ} (hw : Function.Periodic w T) :
    Function.Periodic (fun t ↦ (w t) ^ (-2 : ℤ)) T ∧
      Function.Periodic (fun t ↦ (w t) ^ 2) T ∧
      Function.Periodic (fun t ↦ w t * deriv w t) T ∧
      Function.Periodic (fun t ↦ (deriv w t) ^ 2) T := by
  have hdw : Function.Periodic (deriv w) T := periodic_deriv_of_periodic hw
  exact ⟨fun t ↦ by simp [hw t], fun t ↦ by simp [hw t], fun t ↦ by simp [hw t, hdw t],
    fun t ↦ by simp [hdw t]⟩

/-- For fixed `(z, p)`, `T`-periodicity of `w` makes `t ↦ lewisErmakovInvariant c w z p t`
`T`-periodic. -/
theorem periodic_lewisErmakovInvariant {c : ℝ} {w : ℝ → ℝ} {T : ℝ}
    (hw : Function.Periodic w T) (z p : ℝ) :
    Function.Periodic (fun t ↦ lewisErmakovInvariant c w z p t) T := by
  have hdw : Function.Periodic (deriv w) T := periodic_deriv_of_periodic hw
  intro t
  simp only [lewisErmakovInvariant_apply, hw t, hdw t]

end Periodicity

/-! ### 5. Positive and Negative Witnesses -/

section Witnesses

private lemma deriv_deriv_const (a t : ℝ) : deriv (deriv (fun _ : ℝ ↦ a)) t = 0 := by
  rw [show deriv (fun _ : ℝ ↦ a) = fun _ ↦ (0 : ℝ) from funext fun _ ↦ deriv_const _ _]
  exact deriv_const t 0

/-- **Constant harmonic equilibrium witness.** For every `ω > 0`, the constant function
`w ≡ ω^(-1/2)` (represented as `(Real.sqrt ω)⁻¹`) is a global Ermakov–Pinney solution for
`f ≡ ω^2` and `c = 1`. -/
theorem const_isErmakovPinneySol {ω : ℝ} (hω : 0 < ω) :
    IsErmakovPinneySol (fun _ ↦ ω ^ 2) 1 (fun _ ↦ (Real.sqrt ω)⁻¹) := by
  rw [isErmakovPinneySol_iff]
  refine ⟨contDiff_const, fun t ↦ ⟨inv_pos.mpr (Real.sqrt_pos.mpr hω), ?_⟩⟩
  have hsq : Real.sqrt ω ^ 2 = ω := Real.sq_sqrt hω.le
  have hs0 : Real.sqrt ω ≠ 0 := (Real.sqrt_pos.mpr hω).ne'
  rw [deriv_deriv_const, zero_add]
  calc
    ω ^ 2 * (Real.sqrt ω)⁻¹ = (Real.sqrt ω ^ 2) ^ 2 * (Real.sqrt ω)⁻¹ := by rw [hsq]
    _ = Real.sqrt ω ^ 3 := by field_simp [hs0]
    _ = 1 / ((Real.sqrt ω)⁻¹) ^ 3 := by field_simp [hs0]

/-- **Harmonic invariant witness.** On `f ≡ 1`, `c = 1`, `w ≡ 1`, and `z = Real.cos`, `w` is a
global Ermakov–Pinney solution, `z` solves `z'' + z = 0`, and the Lewis–Ermakov invariant equals
`1 / 2` identically on `ℝ`. -/
theorem harmonic_nonaut_lewisErmakov_witness :
    IsErmakovPinneySol (fun _ ↦ (1 : ℝ)) 1 (fun _ ↦ 1) ∧
      (∀ t : ℝ, ContDiffAt ℝ 2 Real.cos t ∧ deriv (deriv Real.cos) t + 1 * Real.cos t = 0) ∧
      ∀ t : ℝ, lewisErmakovInvariant 1 (fun _ ↦ 1) (Real.cos t) (deriv Real.cos t) t = 1 / 2 := by
  have hw : IsErmakovPinneySol (fun _ ↦ (1 : ℝ)) 1 (fun _ ↦ 1) := by
    simpa only [one_pow, Real.sqrt_one, inv_one] using const_isErmakovPinneySol zero_lt_one
  have hdcos : deriv Real.cos = fun t ↦ -Real.sin t := Real.deriv_cos'
  have hd2cos : ∀ t : ℝ, deriv (deriv Real.cos) t = -Real.cos t := fun t ↦ by
    rw [hdcos, show (fun s ↦ -Real.sin s) = -Real.sin from rfl, deriv.neg, Real.deriv_sin]
  refine ⟨hw, fun t ↦ ⟨Real.contDiff_cos.contDiffAt, by rw [hd2cos t]; ring⟩, fun t ↦ ?_⟩
  rw [lewisErmakovInvariant_apply, deriv_const t 1, hdcos]
  simp only [div_one, one_mul, zero_mul, sub_zero, neg_sq]
  rw [Real.cos_sq_add_sin_sq t]
  ring

/-- **Negative non-solution witnesses.** Neither the unit constant `w ≡ 1` with `f ≡ 2, c = 1`
nor the zero function `w ≡ 0` with `f ≡ 1, c = 1` is a global Ermakov–Pinney solution. -/
theorem not_isErmakovPinneySol_const_one_two :
    ¬ IsErmakovPinneySol (fun _ ↦ 2) 1 (fun _ ↦ 1) ∧
      ¬ IsErmakovPinneySol (fun _ ↦ 1) 1 (fun _ ↦ 0) :=
  ⟨fun h ↦ by have h0 := h.ode 0; rw [deriv_deriv_const] at h0; norm_num at h0,
    fun h ↦ lt_irrefl (0 : ℝ) (h.pos 0)⟩

end Witnesses

end ODE
