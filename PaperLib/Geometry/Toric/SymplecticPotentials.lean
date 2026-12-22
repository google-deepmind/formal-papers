module

public import PaperLib.Geometry.Complex.ToricKahlerReduction
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Geometry.Toric.Delzant.Interval

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# One-Dimensional Guillemin–Abreu–Mabuchi Toric Symplectic Potentials

General one-dimensional Guillemin–Abreu–Mabuchi toric Kähler potential theory in moment-polytope
coordinates on open intervals and rays of `ℝ`: Guillemin facet entropy potentials and two-facet
interval potentials, Legendre–Kähler duality (`toricLogRadius`, `toricKahlerConjugate`) with
inverse-coordinate chain rules and affine gauge invariance, `Fin 1` action-angle `2 × 2` block
metric instantiation (`toricHessianMat1D`), Mabuchi imaginary-time convex deformations with
quadratic coherent-state square completion, 1D Abreu inverse metric and scalar curvature with
twice-integrated-by-parts boundary pairing and endpoint Dirac concentration on `[a, b]` and
`[a, ∞)`, and the `TauCeti.Toric.IsDelzant` shifted-interval equivalence and curvature witnesses.

## Main declarations

- `ToricSymplectic.toricFacetPotential`, `ToricSymplectic.guilleminIntervalPotential`,
  `ToricSymplectic.guilleminRayPotential`, `ToricSymplectic.toricLogRadius`,
  `ToricSymplectic.toricKahlerConjugate`, `ToricSymplectic.toricHessianMat1D`,
  `ToricSymplectic.mabuchiDeformedPotential`, `ToricSymplectic.rotationalHamiltonian1D`,
  `ToricSymplectic.abreuInverseMetric`, `ToricSymplectic.abreuScalarCurvature1D`.
- `ToricSymplectic.hasDerivAt_toricKahlerConjugate_comp_inv`,
  `ToricSymplectic.hasDerivAt_deriv_toricKahlerConjugate_comp_inv`,
  `ToricSymplectic.coherentStateExponent_complete_sq`,
  `ToricSymplectic.mabuchi_rotational_exponent_eq`,
  `ToricSymplectic.intervalIntegral_neg_second_deriv_mul`,
  `ToricSymplectic.tendsto_intervalIntegral_neg_second_deriv_mul`,
  `ToricSymplectic.tendsto_integral_Ici_neg_second_deriv_mul`,
  `ToricSymplectic.isDelzant_shifted_interval_iff`,
  `ToricSymplectic.abreuScalarCurvature1D_guillemin_unit_interval`,
  `ToricSymplectic.abreuScalarCurvature1D_rotationalHamiltonian1D`.

## References

* Gabriel Matos, Bruno Mera, José M. Mourão, Paulo D. Mourão, João P. Nunes, *Laughlin States
  Change Under Large Geometry Deformations and Imaginary Time Hamiltonian Dynamics*,
  arXiv:2107.11360 (2021) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Matrix MeasureTheory Set
open scoped Topology Interval

namespace ToricSymplectic

open TauCeti
open PaperLib.Geometry.Complex

section FacetPotential

/-- The single-facet Guillemin symplectic potential term `(1 / 2) * l * log l` on `ℝ`. -/
def toricFacetPotential (l : ℝ) : ℝ := (1 / 2) * l * Real.log l

/-- Unfolding identity for `toricFacetPotential`. -/
theorem toricFacetPotential_def (l : ℝ) :
    toricFacetPotential l = (1 / 2) * l * Real.log l := (rfl)

@[simp, grind =] theorem toricFacetPotential_zero : toricFacetPotential 0 = 0 := by
  simp [toricFacetPotential_def]

@[simp, grind =] theorem toricFacetPotential_one : toricFacetPotential 1 = 0 := by
  simp [toricFacetPotential_def]

/-- The Guillemin facet potential `(1 / 2) * l * log l` is continuous on all of `ℝ`. -/
theorem continuous_toricFacetPotential : Continuous toricFacetPotential := by
  have heq : toricFacetPotential = fun l ↦ (1 / 2) * (l * Real.log l) := by
    funext l; rw [toricFacetPotential_def, mul_assoc]
  rw [heq]; exact continuous_const.mul Real.continuous_mul_log

/-- For `0 < l`, `toricFacetPotential` has derivative `(1 / 2) * (log l + 1)` at `l`. -/
theorem hasDerivAt_toricFacetPotential {l : ℝ} (hl : 0 < l) :
    HasDerivAt toricFacetPotential ((1 / 2) * (Real.log l + 1)) l := by
  have hmul : HasDerivAt (fun t ↦ t * Real.log t) (1 * Real.log l + l * l⁻¹) l :=
    (hasDerivAt_id' l).fun_mul (Real.hasDerivAt_log hl.ne')
  refine (hmul.const_mul (1 / 2 : ℝ)).congr_of_eventuallyEq
      (Eventually.of_forall fun t ↦ ?_) |>.congr_deriv ?_
  · rw [toricFacetPotential_def, mul_assoc]
  · rw [one_mul, mul_inv_cancel₀ hl.ne']

/-- First derivative of `toricFacetPotential` on `(0, ∞)`. -/
theorem deriv_toricFacetPotential {l : ℝ} (hl : 0 < l) :
    deriv toricFacetPotential l = (1 / 2) * (Real.log l + 1) :=
  (hasDerivAt_toricFacetPotential hl).deriv

/-- For `0 < l`, `deriv toricFacetPotential` has derivative `1 / (2 * l)` at `l`. -/
theorem hasDerivAt_deriv_toricFacetPotential {l : ℝ} (hl : 0 < l) :
    HasDerivAt (deriv toricFacetPotential) (1 / (2 * l)) l := by
  have hev : deriv toricFacetPotential =ᶠ[𝓝 l] fun t ↦ (1 / 2) * (Real.log t + 1) :=
    Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hl) fun _ ht ↦ deriv_toricFacetPotential ht
  have hd := ((Real.hasDerivAt_log hl.ne').add_const 1).const_mul (1 / 2)
  refine (hd.congr_of_eventuallyEq hev).congr_deriv ?_
  field_simp [hl.ne']

/-- Second derivative of `toricFacetPotential` on `(0, ∞)`. -/
theorem deriv_deriv_toricFacetPotential {l : ℝ} (hl : 0 < l) :
    deriv (deriv toricFacetPotential) l = 1 / (2 * l) :=
  (hasDerivAt_deriv_toricFacetPotential hl).deriv

/-- Strict convexity (`g''(l) > 0`) of `toricFacetPotential` on `(0, ∞)`. -/
theorem deriv_deriv_toricFacetPotential_pos {l : ℝ} (hl : 0 < l) :
    0 < deriv (deriv toricFacetPotential) l := by
  rw [deriv_deriv_toricFacetPotential hl]; positivity

/-- The canonical two-facet Guillemin symplectic potential on `[a, b]`. -/
def guilleminIntervalPotential (a b x : ℝ) : ℝ :=
  toricFacetPotential (x - a) + toricFacetPotential (b - x)

/-- Unfolding identity for `guilleminIntervalPotential`. -/
theorem guilleminIntervalPotential_def (a b x : ℝ) :
    guilleminIntervalPotential a b x =
      toricFacetPotential (x - a) + toricFacetPotential (b - x) := (rfl)

@[simp, grind =] theorem guilleminIntervalPotential_left (a b : ℝ) :
    guilleminIntervalPotential a b a = toricFacetPotential (b - a) := by
  simp [guilleminIntervalPotential_def]

@[simp, grind =] theorem guilleminIntervalPotential_right (a b : ℝ) :
    guilleminIntervalPotential a b b = toricFacetPotential (b - a) := by
  simp [guilleminIntervalPotential_def]

/-- The canonical single-facet Guillemin symplectic potential on `[a, ∞)`. -/
def guilleminRayPotential (a x : ℝ) : ℝ := toricFacetPotential (x - a)

/-- Unfolding identity for `guilleminRayPotential`. -/
theorem guilleminRayPotential_def (a x : ℝ) :
    guilleminRayPotential a x = toricFacetPotential (x - a) := (rfl)

@[simp, grind =] theorem guilleminRayPotential_endpoint (a : ℝ) :
    guilleminRayPotential a a = 0 := by simp [guilleminRayPotential_def]

/-- On the open interval `(a, b)`, `guilleminIntervalPotential a b` has derivative
`(1 / 2) * (log (x - a) - log (b - x))`. -/
theorem hasDerivAt_guilleminIntervalPotential {a b x : ℝ} (hx : x ∈ Ioo a b) :
    HasDerivAt (guilleminIntervalPotential a b)
      ((1 / 2) * (Real.log (x - a) - Real.log (b - x))) x := by
  have hxa : 0 < x - a := sub_pos.mpr hx.1
  have hbx : 0 < b - x := sub_pos.mpr hx.2
  have hd₁ : HasDerivAt (fun t ↦ toricFacetPotential (t - a))
      ((1 / 2) * (Real.log (x - a) + 1) * 1) x :=
    HasDerivAt.comp x (hasDerivAt_toricFacetPotential hxa) ((hasDerivAt_id' x).sub_const a)
  have hd₂ : HasDerivAt (fun t ↦ toricFacetPotential (b - t))
      ((1 / 2) * (Real.log (b - x) + 1) * (0 - 1)) x :=
    HasDerivAt.comp x (hasDerivAt_toricFacetPotential hbx)
      ((hasDerivAt_const x b).fun_sub (hasDerivAt_id' x))
  refine (hd₁.fun_add hd₂).congr_deriv ?_
  ring

/-- Log-ratio formula for the first derivative of `guilleminIntervalPotential a b` on `(a, b)`. -/
theorem deriv_guilleminIntervalPotential {a b x : ℝ} (hx : x ∈ Ioo a b) :
    deriv (guilleminIntervalPotential a b) x = (1 / 2) * Real.log ((x - a) / (b - x)) := by
  rw [(hasDerivAt_guilleminIntervalPotential hx).deriv,
    Real.log_div (sub_pos.mpr hx.1).ne' (sub_pos.mpr hx.2).ne']

/-- For `x ∈ (a, b)`, `deriv (guilleminIntervalPotential a b)` has derivative
`(b - a) / (2 * (x - a) * (b - x))` at `x`. -/
theorem hasDerivAt_deriv_guilleminIntervalPotential {a b x : ℝ} (hx : x ∈ Ioo a b) :
    HasDerivAt (deriv (guilleminIntervalPotential a b))
      ((b - a) / (2 * (x - a) * (b - x))) x := by
  have hxa : 0 < x - a := sub_pos.mpr hx.1
  have hbx : 0 < b - x := sub_pos.mpr hx.2
  have hev : deriv (guilleminIntervalPotential a b) =ᶠ[𝓝 x]
      fun t ↦ (1 / 2) * (Real.log (t - a) - Real.log (b - t)) :=
    Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hx) fun t ht ↦
      (hasDerivAt_guilleminIntervalPotential ht).deriv
  have hd₁ : HasDerivAt (fun t ↦ Real.log (t - a)) ((x - a)⁻¹ * 1) x :=
    HasDerivAt.comp x (Real.hasDerivAt_log hxa.ne') ((hasDerivAt_id' x).sub_const a)
  have hd₂ : HasDerivAt (fun t ↦ Real.log (b - t)) ((b - x)⁻¹ * (0 - 1)) x :=
    HasDerivAt.comp x (Real.hasDerivAt_log hbx.ne')
      ((hasDerivAt_const x b).fun_sub (hasDerivAt_id' x))
  refine (((hd₁.fun_sub hd₂).const_mul (1 / 2)).congr_of_eventuallyEq hev).congr_deriv ?_
  field_simp [hxa.ne', hbx.ne']
  ring

/-- Explicit Hessian `(b - a) / (2 * (x - a) * (b - x))` of `guilleminIntervalPotential a b`
on `(a, b)`. -/
theorem deriv_deriv_guilleminIntervalPotential {a b x : ℝ} (hx : x ∈ Ioo a b) :
    deriv (deriv (guilleminIntervalPotential a b)) x =
      (b - a) / (2 * (x - a) * (b - x)) :=
  (hasDerivAt_deriv_guilleminIntervalPotential hx).deriv

/-- Exact linear-logarithmic identity for the coherent-state Legendre residual
`-g'(x) * (x - m) + g(x)` of `guilleminIntervalPotential a b` on `(a, b)`. -/
theorem guilleminIntervalPotential_legendre_exponent {a b x : ℝ} (hx : x ∈ Ioo a b) (m : ℝ) :
    -deriv (guilleminIntervalPotential a b) x * (x - m) + guilleminIntervalPotential a b x =
      (1 / 2) * (m - a) * Real.log (x - a) + (1 / 2) * (b - m) * Real.log (b - x) := by
  rw [(hasDerivAt_guilleminIntervalPotential hx).deriv, guilleminIntervalPotential_def,
    toricFacetPotential_def, toricFacetPotential_def]
  ring

/-- On `(a, ∞)`, `guilleminRayPotential a` has first derivative `(1 / 2) * (log (x - a) + 1)`
and second derivative `1 / (2 * (x - a))`. -/
theorem deriv_deriv_guilleminRayPotential {a x : ℝ} (hx : a < x) :
    deriv (guilleminRayPotential a) x = (1 / 2) * (Real.log (x - a) + 1) ∧
      deriv (deriv (guilleminRayPotential a)) x = 1 / (2 * (x - a)) := by
  have hd₁ : ∀ t, a < t →
      HasDerivAt (guilleminRayPotential a) ((1 / 2) * (Real.log (t - a) + 1)) t := fun t ht ↦ by
    have hin : HasDerivAt (fun s ↦ s - a) 1 t := (hasDerivAt_id' t).sub_const a
    have hcomp := (hasDerivAt_toricFacetPotential (sub_pos.mpr ht)).comp t hin
    exact (hcomp.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (mul_one _)
  refine ⟨(hd₁ x hx).deriv, ?_⟩
  have hev : deriv (guilleminRayPotential a) =ᶠ[𝓝 x]
      fun t ↦ (1 / 2) * (Real.log (t - a) + 1) :=
    Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hx) fun t ht ↦ (hd₁ t ht).deriv
  have hxa : 0 < x - a := sub_pos.mpr hx
  have hdlog : HasDerivAt (fun t ↦ Real.log (t - a)) ((x - a)⁻¹ * 1) x :=
    HasDerivAt.comp x (Real.hasDerivAt_log hxa.ne') ((hasDerivAt_id' x).sub_const a)
  have hd₂ : HasDerivAt (fun t ↦ (1 / 2) * (Real.log (t - a) + 1))
      ((1 / 2) * ((x - a)⁻¹ * 1)) x :=
    (hdlog.add_const 1).const_mul (1 / 2)
  rw [(hd₂.congr_of_eventuallyEq hev).deriv]
  field_simp [hxa.ne']

end FacetPotential

/-! ### Section 2: 1D Legendre–Kähler Conjugate and Complex Log-Radius -/

section LegendreKahlerDuality

/-- The complex logarithmic radial coordinate `y(x) = g'(x)` of a 1D potential `g : ℝ → ℝ`. -/
def toricLogRadius (g : ℝ → ℝ) (x : ℝ) : ℝ := deriv g x

/-- Unfolding identity for `toricLogRadius`. -/
theorem toricLogRadius_def (g : ℝ → ℝ) (x : ℝ) : toricLogRadius g x = deriv g x := (rfl)

@[simp] theorem toricLogRadius_const (c x : ℝ) : toricLogRadius (fun _ ↦ c) x = 0 := by
  simp [toricLogRadius_def]

@[simp, grind =] theorem toricLogRadius_id (x : ℝ) : toricLogRadius (fun t ↦ t) x = 1 := by
  simp [toricLogRadius_def]

/-- The 1D Legendre–Kähler conjugate `κ(x) = x * g'(x) - g(x)` in moment-polytope coordinates. -/
def toricKahlerConjugate (g : ℝ → ℝ) (x : ℝ) : ℝ := x * deriv g x - g x

/-- Unfolding identity for `toricKahlerConjugate`. -/
theorem toricKahlerConjugate_def (g : ℝ → ℝ) (x : ℝ) :
    toricKahlerConjugate g x = x * deriv g x - g x := (rfl)

@[simp] theorem toricKahlerConjugate_const (c x : ℝ) :
    toricKahlerConjugate (fun _ ↦ c) x = -c := by simp [toricKahlerConjugate_def]

@[simp, grind =] theorem toricKahlerConjugate_at_zero (g : ℝ → ℝ) :
    toricKahlerConjugate g 0 = -g 0 := by simp [toricKahlerConjugate_def]

@[simp] theorem toricKahlerConjugate_affine (c d x : ℝ) :
    toricKahlerConjugate (fun t ↦ c * t + d) x = -d := by
  have hd : deriv (fun t : ℝ ↦ c * t + d) x = c := by
    have hlin : HasDerivAt (fun t : ℝ ↦ c * t + d) (c * 1) x :=
      ((hasDerivAt_id' x).const_mul c).add_const d
    rw [hlin.deriv, mul_one]
  rw [toricKahlerConjugate_def, hd]; ring

/-- First-order Legendre differential relation: if `g` is differentiable at `x` and `deriv g` has
derivative `g₂` at `x`, then `toricKahlerConjugate g` has derivative `x * g₂` at `x`. -/
theorem hasDerivAt_toricKahlerConjugate {g : ℝ → ℝ} {x g₂ : ℝ}
    (hg : DifferentiableAt ℝ g x) (hg₂ : HasDerivAt (deriv g) g₂ x) :
    HasDerivAt (toricKahlerConjugate g) (x * g₂) x := by
  have hprod : HasDerivAt (fun t ↦ t * deriv g t) (1 * deriv g x + x * g₂) x :=
    (hasDerivAt_id' x).fun_mul hg₂
  refine (hprod.fun_sub hg.hasDerivAt).congr_deriv ?_
  ring

/-- Pointwise formula `(toricKahlerConjugate g)'(x) = x * g''(x)` when `g` and `deriv g` are
differentiable at `x`. -/
theorem deriv_toricKahlerConjugate {g : ℝ → ℝ} {x : ℝ}
    (hg : DifferentiableAt ℝ g x) (hg₂ : DifferentiableAt ℝ (deriv g) x) :
    deriv (toricKahlerConjugate g) x = x * deriv (deriv g) x :=
  (hasDerivAt_toricKahlerConjugate hg hg₂.hasDerivAt).deriv

/-- Inverse-coordinate derivative law: if `ψ` is continuous at `y` and locally a right inverse of
`toricLogRadius g` near `y`, and `deriv g` has nonzero derivative `g₂` at `ψ y`, then `ψ` has
derivative `g₂⁻¹` at `y`. -/
theorem hasDerivAt_inv_toricLogRadius {g ψ : ℝ → ℝ} {y g₂ : ℝ}
    (hψ : ContinuousAt ψ y) (hg₂ : HasDerivAt (deriv g) g₂ (ψ y)) (hne : g₂ ≠ 0)
    (hinv : ∀ᶠ w in 𝓝 y, toricLogRadius g (ψ w) = w) :
    HasDerivAt ψ g₂⁻¹ y :=
  hg₂.of_local_left_inverse hψ hne hinv

/-- First-order Legendre–Kähler chain rule `(κ ∘ ψ)'(y) = ψ(y)` for a continuous local inverse `ψ`
of `toricLogRadius g` at `y`. -/
theorem hasDerivAt_toricKahlerConjugate_comp_inv {g ψ : ℝ → ℝ} {y g₂ : ℝ}
    (hψ : ContinuousAt ψ y) (hg : DifferentiableAt ℝ g (ψ y))
    (hg₂ : HasDerivAt (deriv g) g₂ (ψ y)) (hne : g₂ ≠ 0)
    (hinv : ∀ᶠ w in 𝓝 y, toricLogRadius g (ψ w) = w) :
    HasDerivAt (toricKahlerConjugate g ∘ ψ) (ψ y) y := by
  have hκ := hasDerivAt_toricKahlerConjugate hg hg₂
  have hψ' := hasDerivAt_inv_toricLogRadius hψ hg₂ hne hinv
  refine (hκ.comp y hψ').congr_deriv ?_
  exact mul_inv_cancel_right₀ hne (ψ y)

/-- Second-order Legendre–Kähler chain rule `(κ ∘ ψ)''(y) = (g''(ψ y))⁻¹`: when `ψ` is a local
inverse of `toricLogRadius g` on a neighborhood of `y` where `g` and `deriv g` are differentiable
with nonvanishing `deriv (deriv g)`, the second derivative of `toricKahlerConjugate g ∘ ψ` at `y`
equals `(deriv (deriv g) (ψ y))⁻¹`. -/
theorem hasDerivAt_deriv_toricKahlerConjugate_comp_inv {g ψ : ℝ → ℝ} {y : ℝ}
    (hloc : ∀ᶠ w in 𝓝 y, ContinuousAt ψ w ∧ DifferentiableAt ℝ g (ψ w) ∧
      DifferentiableAt ℝ (deriv g) (ψ w) ∧ deriv (deriv g) (ψ w) ≠ 0 ∧
      toricLogRadius g (ψ w) = w) :
    HasDerivAt (deriv (toricKahlerConjugate g ∘ ψ)) (deriv (deriv g) (ψ y))⁻¹ y := by
  obtain ⟨hψy, _, hg₂y, hney, _⟩ := hloc.self_of_nhds
  have hinv_ev : ∀ᶠ w in 𝓝 y, toricLogRadius g (ψ w) = w := hloc.mono fun _ h ↦ h.2.2.2.2
  have hψ_deriv : HasDerivAt ψ (deriv (deriv g) (ψ y))⁻¹ y :=
    hasDerivAt_inv_toricLogRadius hψy hg₂y.hasDerivAt hney hinv_ev
  have hev : deriv (toricKahlerConjugate g ∘ ψ) =ᶠ[𝓝 y] ψ := by
    refine hloc.eventually_nhds.mono fun w hw ↦ ?_
    obtain ⟨hψw, hgw, hg₂w, hnew, _⟩ := hw.self_of_nhds
    exact (hasDerivAt_toricKahlerConjugate_comp_inv hψw hgw hg₂w.hasDerivAt hnew
      (hw.mono fun _ h ↦ h.2.2.2.2)).deriv
  exact hψ_deriv.congr_of_eventuallyEq hev

/-- Under an affine modification `g₁ t = g t + c * t + d`, `toricLogRadius` shifts by `+c`. -/
theorem toricLogRadius_add_affine {g : ℝ → ℝ} {x : ℝ} (hg : DifferentiableAt ℝ g x) (c d : ℝ) :
    toricLogRadius (fun t ↦ g t + c * t + d) x = toricLogRadius g x + c := by
  have hd : HasDerivAt (fun t ↦ g t + c * t + d) (deriv g x + c * 1) x :=
    (hg.hasDerivAt.fun_add ((hasDerivAt_id' x).const_mul c)).add_const d
  rw [toricLogRadius_def, toricLogRadius_def, hd.deriv, mul_one]

/-- Under an affine modification `g₁ t = g t + c * t + d`, `toricKahlerConjugate` shifts by `-d`
(independent of the linear slope `c`). -/
theorem toricKahlerConjugate_add_affine {g : ℝ → ℝ} {x : ℝ}
    (hg : DifferentiableAt ℝ g x) (c d : ℝ) :
    toricKahlerConjugate (fun t ↦ g t + c * t + d) x = toricKahlerConjugate g x - d := by
  have hd : deriv (fun t ↦ g t + c * t + d) x = deriv g x + c :=
    toricLogRadius_add_affine hg c d
  rw [toricKahlerConjugate_def, toricKahlerConjugate_def, hd]
  ring

/-- Neighborhood invariance of the second derivative under an affine modification
`g₁ t = g t + c * t + d`. -/
theorem deriv_deriv_add_affine_of_eventually {g : ℝ → ℝ} {x : ℝ}
    (hg : ∀ᶠ t in 𝓝 x, DifferentiableAt ℝ g t) (c d : ℝ) :
    deriv (deriv fun t ↦ g t + c * t + d) x = deriv (deriv g) x := by
  have hev : (deriv fun t ↦ g t + c * t + d) =ᶠ[𝓝 x] fun t ↦ deriv g t + c :=
    hg.mono fun t ht ↦ toricLogRadius_add_affine ht c d
  rw [hev.deriv_eq, deriv_add_const]

/-- On any open set `U` where `g` is differentiable, adding `c * t + d` leaves `deriv (deriv g)`
unchanged on `U`. -/
theorem deriv_deriv_add_affine_of_isOpen {g : ℝ → ℝ} {U : Set ℝ}
    (hU : IsOpen U) (hg : DifferentiableOn ℝ g U) (c d : ℝ) :
    EqOn (deriv (deriv fun t ↦ g t + c * t + d)) (deriv (deriv g)) U := fun _ hx ↦
  deriv_deriv_add_affine_of_eventually
    (Filter.eventually_of_mem (hU.mem_nhds hx) fun _ ht ↦ hg.differentiableAt (hU.mem_nhds ht))
    c d

end LegendreKahlerDuality

section ActionAngleFinOne

/-- The `1 × 1` Hessian matrix `[g''(x)]` on `Fin 1` associated to a 1D potential `g : ℝ → ℝ`. -/
def toricHessianMat1D (g : ℝ → ℝ) (x : ℝ) : Matrix (Fin 1) (Fin 1) ℝ :=
  Matrix.of fun _ _ ↦ deriv (deriv g) x

/-- Unfolding identity for `toricHessianMat1D`. -/
theorem toricHessianMat1D_def (g : ℝ → ℝ) (x : ℝ) :
    toricHessianMat1D g x = Matrix.of fun _ _ ↦ deriv (deriv g) x := (rfl)

@[simp, grind =] theorem toricHessianMat1D_apply (g : ℝ → ℝ) (x : ℝ) (i j : Fin 1) :
    toricHessianMat1D g x i j = deriv (deriv g) x := (rfl)

@[grind =] theorem toricHessianMat1D_det (g : ℝ → ℝ) (x : ℝ) :
    (toricHessianMat1D g x).det = deriv (deriv g) x := by
  rw [Matrix.det_fin_one, toricHessianMat1D_apply]

@[simp, grind =] theorem toricHessianMat1D_inv_apply (g : ℝ → ℝ) (x : ℝ) (i j : Fin 1) :
    (toricHessianMat1D g x)⁻¹ i j = (deriv (deriv g) x)⁻¹ := by
  fin_cases i; fin_cases j
  rw [Matrix.inv_def, Matrix.smul_apply, Matrix.adjugate_fin_one, Matrix.one_apply_eq,
    toricHessianMat1D_det, Ring.inverse_eq_inv', smul_eq_mul, mul_one]

/-- When `0 < deriv (deriv g) x`, `toricHessianMat1D g x` is positive definite. -/
theorem toricHessianMat1D_posDef {g : ℝ → ℝ} {x : ℝ} (hpos : 0 < deriv (deriv g) x) :
    (toricHessianMat1D g x).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨by ext i j; simp, fun v hv ↦ ?_⟩
  have hv0 : v 0 ≠ 0 := fun h0 ↦ hv (by ext i; fin_cases i; exact h0)
  simp only [star_trivial, dotProduct, mulVec, Fin.sum_univ_one, toricHessianMat1D_apply]
  linarith [mul_pos hpos (sq_pos_of_ne_zero hv0)]

/-- Explicit diagonal entries `g''(x)` and `(g''(x))⁻¹` and off-diagonal zeros of
`toricBlockMetric (toricHessianMat1D g x)` on `Fin 1 ⊕ Fin 1`. -/
theorem toricBlockMetric_toricHessianMat1D_entries (g : ℝ → ℝ) (x : ℝ) (i j : Fin 1) :
    toricBlockMetric (toricHessianMat1D g x) (Sum.inl i) (Sum.inl j) = deriv (deriv g) x ∧
      toricBlockMetric (toricHessianMat1D g x) (Sum.inr i) (Sum.inr j) = (deriv (deriv g) x)⁻¹ ∧
      toricBlockMetric (toricHessianMat1D g x) (Sum.inl i) (Sum.inr j) = 0 ∧
      toricBlockMetric (toricHessianMat1D g x) (Sum.inr i) (Sum.inl j) = 0 := by simp

/-- Positive definiteness of the 1D action-angle `2 × 2` block metric whenever `0 < g''(x)`. -/
theorem toricBlockMetric_toricHessianMat1D_posDef {g : ℝ → ℝ} {x : ℝ}
    (hpos : 0 < deriv (deriv g) x) :
    (toricBlockMetric (toricHessianMat1D g x)).PosDef :=
  toricBlockMetric_posDef (toricHessianMat1D_posDef hpos)

/-- Unit determinant of the 1D action-angle `2 × 2` block metric whenever `0 < g''(x)`. -/
theorem toricBlockMetric_toricHessianMat1D_det {g : ℝ → ℝ} {x : ℝ}
    (hpos : 0 < deriv (deriv g) x) :
    (toricBlockMetric (toricHessianMat1D g x)).det = 1 :=
  toricBlockMetric_det (isUnit_iff_ne_zero.mpr (toricHessianMat1D_posDef hpos).det_pos.ne')

/-- Almost-complex involution `J² = -1` for the 1D action-angle block when `0 < g''(x)`. -/
theorem toricBlockAlmostComplex_toricHessianMat1D_sq {g : ℝ → ℝ} {x : ℝ}
    (hpos : 0 < deriv (deriv g) x) :
    toricBlockAlmostComplex (toricHessianMat1D g x) ^ 2 = -1 :=
  toricBlockAlmostComplex_sq (isUnit_iff_ne_zero.mpr (toricHessianMat1D_posDef hpos).det_pos.ne')

/-- Metric orthogonality `Jᵀ g₂ J = g₂` of the 1D action-angle block when `0 < g''(x)`. -/
theorem toricBlockAlmostComplex_toricHessianMat1D_orthogonal {g : ℝ → ℝ} {x : ℝ}
    (hpos : 0 < deriv (deriv g) x) :
    (toricBlockAlmostComplex (toricHessianMat1D g x))ᵀ *
        toricBlockMetric (toricHessianMat1D g x) *
        toricBlockAlmostComplex (toricHessianMat1D g x) =
      toricBlockMetric (toricHessianMat1D g x) :=
  toricBlockAlmostComplex_orthogonal (toricHessianMat1D_posDef hpos)

/-- Kähler compatibility `g₂ * J = ω₀` of the 1D action-angle blocks whenever `0 < g''(x)`. -/
theorem toricBlockMetric_toricHessianMat1D_mul_almostComplex {g : ℝ → ℝ} {x : ℝ}
    (hpos : 0 < deriv (deriv g) x) :
    toricBlockMetric (toricHessianMat1D g x) *
        toricBlockAlmostComplex (toricHessianMat1D g x) = toricBlockSymplectic :=
  toricBlockMetric_mul_almostComplex
    (isUnit_iff_ne_zero.mpr (toricHessianMat1D_posDef hpos).det_pos.ne')

end ActionAngleFinOne

section MabuchiDeformation

/-- The Mabuchi imaginary-time deformed symplectic potential `g_s(x) = g(x) + s * H(x)`. -/
def mabuchiDeformedPotential (g H : ℝ → ℝ) (s x : ℝ) : ℝ := g x + s * H x

/-- Unfolding identity for `mabuchiDeformedPotential`. -/
theorem mabuchiDeformedPotential_def (g H : ℝ → ℝ) (s x : ℝ) :
    mabuchiDeformedPotential g H s x = g x + s * H x := (rfl)

@[simp, grind =] theorem mabuchiDeformedPotential_zero_param (g H : ℝ → ℝ) (x : ℝ) :
    mabuchiDeformedPotential g H 0 x = g x := by simp [mabuchiDeformedPotential_def]

@[simp, grind =] theorem mabuchiDeformedPotential_zero_ham (g : ℝ → ℝ) (s x : ℝ) :
    mabuchiDeformedPotential g (fun _ ↦ 0) s x = g x := by simp [mabuchiDeformedPotential_def]

/-- First derivative of `mabuchiDeformedPotential g H s`. -/
theorem hasDerivAt_mabuchiDeformedPotential {g H : ℝ → ℝ} {x g' H' : ℝ}
    (hg : HasDerivAt g g' x) (hH : HasDerivAt H H' x) (s : ℝ) :
    HasDerivAt (mabuchiDeformedPotential g H s) (g' + s * H') x :=
  hg.fun_add (hH.const_mul s)

/-- Complex log-radius of the Mabuchi deformed potential: `y_s(x) = y(x) + s * H'(x)`. -/
theorem toricLogRadius_mabuchiDeformedPotential {g H : ℝ → ℝ} {x : ℝ}
    (hg : DifferentiableAt ℝ g x) (hH : DifferentiableAt ℝ H x) (s : ℝ) :
    toricLogRadius (mabuchiDeformedPotential g H s) x =
      toricLogRadius g x + s * deriv H x := by
  rw [toricLogRadius_def, toricLogRadius_def,
    (hasDerivAt_mabuchiDeformedPotential hg.hasDerivAt hH.hasDerivAt s).deriv]

/-- Legendre–Kähler conjugate of the Mabuchi deformed potential:
`κ_s(x) = κ(x) + s * (x * H'(x) - H(x))`. -/
theorem toricKahlerConjugate_mabuchiDeformedPotential {g H : ℝ → ℝ} {x : ℝ}
    (hg : DifferentiableAt ℝ g x) (hH : DifferentiableAt ℝ H x) (s : ℝ) :
    toricKahlerConjugate (mabuchiDeformedPotential g H s) x =
      toricKahlerConjugate g x + s * (x * deriv H x - H x) := by
  have hd : deriv (mabuchiDeformedPotential g H s) x = deriv g x + s * deriv H x :=
    toricLogRadius_mabuchiDeformedPotential hg hH s
  rw [toricKahlerConjugate_def, toricKahlerConjugate_def, mabuchiDeformedPotential_def, hd]
  ring

/-- Second derivative `g_s''(x) = g''(x) + s * H''(x)` of `mabuchiDeformedPotential g H s`. -/
theorem deriv_deriv_mabuchiDeformedPotential {g H : ℝ → ℝ} {x : ℝ}
    (hg_ev : ∀ᶠ t in 𝓝 x, DifferentiableAt ℝ g t)
    (hH_ev : ∀ᶠ t in 𝓝 x, DifferentiableAt ℝ H t)
    (hg₂ : DifferentiableAt ℝ (deriv g) x) (hH₂ : DifferentiableAt ℝ (deriv H) x) (s : ℝ) :
    deriv (deriv (mabuchiDeformedPotential g H s)) x =
      deriv (deriv g) x + s * deriv (deriv H) x := by
  have hev : deriv (mabuchiDeformedPotential g H s) =ᶠ[𝓝 x]
      fun t ↦ deriv g t + s * deriv H t :=
    (hg_ev.and hH_ev).mono fun t ⟨hgt, hHt⟩ ↦
      toricLogRadius_mabuchiDeformedPotential hgt hHt s
  rw [hev.deriv_eq, (hg₂.hasDerivAt.fun_add (hH₂.hasDerivAt.const_mul s)).deriv]

/-- Strict convexity preservation along a convex Mabuchi ray: for `0 ≤ s`, `0 < g''(x)`, and
`0 ≤ H''(x)`, we have `0 < g_s''(x)`. -/
theorem deriv_deriv_mabuchiDeformedPotential_pos {g H : ℝ → ℝ} {s x : ℝ}
    (hg_ev : ∀ᶠ t in 𝓝 x, DifferentiableAt ℝ g t)
    (hH_ev : ∀ᶠ t in 𝓝 x, DifferentiableAt ℝ H t)
    (hg₂ : DifferentiableAt ℝ (deriv g) x) (hH₂ : DifferentiableAt ℝ (deriv H) x)
    (hs : 0 ≤ s) (hg_pos : 0 < deriv (deriv g) x) (hH_nonneg : 0 ≤ deriv (deriv H) x) :
    0 < deriv (deriv (mabuchiDeformedPotential g H s)) x := by
  rw [deriv_deriv_mabuchiDeformedPotential hg_ev hH_ev hg₂ hH₂ s]
  exact add_pos_of_pos_of_nonneg hg_pos (mul_nonneg hs hH_nonneg)

/-- The standard quadratic rotational Hamiltonian `H(x) = (1 / 2) * x ^ 2` on `ℝ`. -/
def rotationalHamiltonian1D (x : ℝ) : ℝ := (1 / 2) * x ^ 2

/-- Unfolding identity for `rotationalHamiltonian1D`. -/
theorem rotationalHamiltonian1D_def (x : ℝ) :
    rotationalHamiltonian1D x = (1 / 2) * x ^ 2 := (rfl)

@[simp, grind =] theorem rotationalHamiltonian1D_zero : rotationalHamiltonian1D 0 = 0 := by
  simp [rotationalHamiltonian1D_def]

@[simp, grind =] theorem deriv_rotationalHamiltonian1D (x : ℝ) :
    deriv rotationalHamiltonian1D x = x := by
  have hd := ((hasDerivAt_pow 2 x).const_mul (1 / 2 : ℝ)).congr_of_eventuallyEq
    (Eventually.of_forall fun y ↦ rotationalHamiltonian1D_def y)
  rw [hd.deriv]; ring

@[simp, grind =] theorem deriv_deriv_rotationalHamiltonian1D (x : ℝ) :
    deriv (deriv rotationalHamiltonian1D) x = 1 := by
  rw [funext deriv_rotationalHamiltonian1D]; simp

@[simp, grind =] theorem toricKahlerConjugate_rotationalHamiltonian1D (x : ℝ) :
    toricKahlerConjugate rotationalHamiltonian1D x = (1 / 2) * x ^ 2 := by
  rw [toricKahlerConjugate_def, deriv_rotationalHamiltonian1D, rotationalHamiltonian1D_def]; ring

/-- Log-radius under the quadratic Mabuchi deformation `g(x) + s * ((1 / 2) * x ^ 2)`. -/
theorem toricLogRadius_mabuchi_rotational {g : ℝ → ℝ} {x : ℝ}
    (hg : DifferentiableAt ℝ g x) (s : ℝ) :
    toricLogRadius (mabuchiDeformedPotential g rotationalHamiltonian1D s) x =
      toricLogRadius g x + s * x := by
  have hH : DifferentiableAt ℝ rotationalHamiltonian1D x :=
    ((differentiableAt_pow 2).const_mul (1 / 2 : ℝ))
  rw [toricLogRadius_mabuchiDeformedPotential hg hH s, deriv_rotationalHamiltonian1D]

/-- Kähler conjugate under the quadratic Mabuchi deformation `g(x) + s * ((1 / 2) * x ^ 2)`:
`κ_s(x) = κ_0(x) + (s / 2) * x ^ 2`. -/
theorem toricKahlerConjugate_mabuchi_rotational {g : ℝ → ℝ} {x : ℝ}
    (hg : DifferentiableAt ℝ g x) (s : ℝ) :
    toricKahlerConjugate (mabuchiDeformedPotential g rotationalHamiltonian1D s) x =
      toricKahlerConjugate g x + (s / 2) * x ^ 2 := by
  have hH : DifferentiableAt ℝ rotationalHamiltonian1D x :=
    ((differentiableAt_pow 2).const_mul (1 / 2 : ℝ))
  rw [toricKahlerConjugate_mabuchiDeformedPotential hg hH s, deriv_rotationalHamiltonian1D,
    rotationalHamiltonian1D_def]
  ring

/-- Second derivative `g''(x) + s` under the quadratic Mabuchi deformation. -/
theorem deriv_deriv_mabuchi_rotational {g : ℝ → ℝ} {x : ℝ}
    (hg_ev : ∀ᶠ t in 𝓝 x, DifferentiableAt ℝ g t)
    (hg₂ : DifferentiableAt ℝ (deriv g) x) (s : ℝ) :
    deriv (deriv (mabuchiDeformedPotential g rotationalHamiltonian1D s)) x =
      deriv (deriv g) x + s := by
  have hH_ev : ∀ᶠ t in 𝓝 x, DifferentiableAt ℝ rotationalHamiltonian1D t :=
    Eventually.of_forall fun _ ↦ (differentiableAt_pow 2).const_mul (1 / 2 : ℝ)
  have hH₂ : DifferentiableAt ℝ (deriv rotationalHamiltonian1D) x := by
    rw [funext deriv_rotationalHamiltonian1D]
    exact differentiableAt_id
  rw [deriv_deriv_mabuchiDeformedPotential hg_ev hH_ev hg₂ hH₂ s,
    deriv_deriv_rotationalHamiltonian1D, mul_one]

/-- Universal square-completion identity for coherent-state / Bargmann exponents under quadratic
imaginary-time evolution. -/
theorem coherentStateExponent_complete_sq (s x m y κ₀ : ℝ) :
    -(s / 2) * m ^ 2 + m * (y + s * x) - (κ₀ + (s / 2) * x ^ 2) =
      -(s / 2) * (x - m) ^ 2 - y * (x - m) + (x * y - κ₀) := by
  ring

/-- Coherent-state exponent identity for `mabuchiDeformedPotential g rotationalHamiltonian1D s`:
`-(s / 2) * m² + m * y_s(x) - κ_s(x) = -(s / 2) * (x - m)² - g'(x) * (x - m) + g(x)`. -/
theorem mabuchi_rotational_exponent_eq {g : ℝ → ℝ} {x : ℝ}
    (hg : DifferentiableAt ℝ g x) (s m : ℝ) :
    -(s / 2) * m ^ 2 +
        m * toricLogRadius (mabuchiDeformedPotential g rotationalHamiltonian1D s) x -
        toricKahlerConjugate (mabuchiDeformedPotential g rotationalHamiltonian1D s) x =
      -(s / 2) * (x - m) ^ 2 - deriv g x * (x - m) + g x := by
  rw [toricLogRadius_mabuchi_rotational hg s, toricKahlerConjugate_mabuchi_rotational hg s,
    coherentStateExponent_complete_sq, toricLogRadius_def, toricKahlerConjugate_def]
  ring

end MabuchiDeformation

/-! ### Section 5: 1D Abreu Scalar Curvature and Integration-by-Parts Boundary Formula -/

section AbreuCurvature

/-- The 1D Abreu inverse metric (reciprocal Hessian) `u(x) = (g''(x))⁻¹` in moment coordinates. -/
def abreuInverseMetric (g : ℝ → ℝ) (x : ℝ) : ℝ := (deriv (deriv g) x)⁻¹

/-- Unfolding identity for `abreuInverseMetric`. -/
theorem abreuInverseMetric_def (g : ℝ → ℝ) (x : ℝ) :
    abreuInverseMetric g x = (deriv (deriv g) x)⁻¹ := (rfl)

@[simp] theorem abreuInverseMetric_const (c x : ℝ) :
    abreuInverseMetric (fun _ ↦ c) x = 0 := by simp [abreuInverseMetric_def]

/-- Positivity of `abreuInverseMetric g x` whenever `0 < g''(x)`. -/
theorem abreuInverseMetric_pos {g : ℝ → ℝ} {x : ℝ} (hpos : 0 < deriv (deriv g) x) :
    0 < abreuInverseMetric g x := inv_pos.mpr hpos

/-- Explicit polynomial reciprocal Hessian `2 * (x - a) * (b - x) / (b - a)` of
`guilleminIntervalPotential a b` on `(a, b)`. -/
theorem abreuInverseMetric_guilleminIntervalPotential {a b x : ℝ} (hx : x ∈ Ioo a b) :
    abreuInverseMetric (guilleminIntervalPotential a b) x =
      2 * (x - a) * (b - x) / (b - a) := by
  rw [abreuInverseMetric_def, deriv_deriv_guilleminIntervalPotential hx, inv_div]

/-- The 1D Abreu scalar curvature `S(g)(x) = -(g''(x)⁻¹)''` in moment coordinates. -/
def abreuScalarCurvature1D (g : ℝ → ℝ) (x : ℝ) : ℝ :=
  -deriv (deriv (abreuInverseMetric g)) x

/-- Unfolding identity for `abreuScalarCurvature1D`. -/
theorem abreuScalarCurvature1D_def (g : ℝ → ℝ) (x : ℝ) :
    abreuScalarCurvature1D g x = -deriv (deriv (abreuInverseMetric g)) x := (rfl)

@[simp] theorem abreuScalarCurvature1D_const (c x : ℝ) :
    abreuScalarCurvature1D (fun _ ↦ c) x = 0 := by
  have heq : abreuInverseMetric (fun _ : ℝ ↦ c) = fun _ ↦ 0 := funext (abreuInverseMetric_const c)
  simp [abreuScalarCurvature1D_def, heq]

/-- Affine-modification invariance of `abreuInverseMetric` for any function differentiable in a
neighborhood of `x`. -/
theorem abreuInverseMetric_add_affine {g : ℝ → ℝ} {x : ℝ}
    (hg : ∀ᶠ t in 𝓝 x, DifferentiableAt ℝ g t) (c d : ℝ) :
    abreuInverseMetric (fun t ↦ g t + c * t + d) x = abreuInverseMetric g x := by
  rw [abreuInverseMetric_def, abreuInverseMetric_def, deriv_deriv_add_affine_of_eventually hg c d]

/-- Affine-modification invariance of `abreuScalarCurvature1D` for any function differentiable in a
neighborhood of `x`. -/
theorem abreuScalarCurvature1D_add_affine {g : ℝ → ℝ} {x : ℝ}
    (hg : ∀ᶠ t in 𝓝 x, DifferentiableAt ℝ g t) (c d : ℝ) :
    abreuScalarCurvature1D (fun t ↦ g t + c * t + d) x = abreuScalarCurvature1D g x := by
  have hev : abreuInverseMetric (fun t ↦ g t + c * t + d) =ᶠ[𝓝 x] abreuInverseMetric g :=
    hg.eventually_nhds.mono fun y hy ↦ abreuInverseMetric_add_affine hy c d
  have hev' : deriv (abreuInverseMetric fun t ↦ g t + c * t + d) =ᶠ[𝓝 x]
      deriv (abreuInverseMetric g) :=
    hev.eventually_nhds.mono fun y hy ↦ Filter.EventuallyEq.deriv_eq hy
  rw [abreuScalarCurvature1D_def, abreuScalarCurvature1D_def, hev'.deriv_eq]

/-- **Twice-integrated-by-parts identity on compact intervals `[a, b]`**: for functions `u, φ`
continuous with their first derivatives on `[a, b]` (`a ≤ b`) and twice differentiable on `(a, b)`
with interval-integrable second derivatives,
`∫_a^b (-u'' x) φ x dx = (-u' b φ b + u' a φ a) + (u b φ' b - u a φ' a) - ∫_a^b u x φ'' x dx`. -/
theorem intervalIntegral_neg_second_deriv_mul {a b : ℝ} (hab : a ≤ b)
    {u u' u'' φ φ' φ'' : ℝ → ℝ}
    (hu : ContinuousOn u (Icc a b)) (hu' : ContinuousOn u' (Icc a b))
    (hφ : ContinuousOn φ (Icc a b)) (hφ' : ContinuousOn φ' (Icc a b))
    (hu_d : ∀ x ∈ Ioo a b, HasDerivAt u (u' x) x)
    (hu'_d : ∀ x ∈ Ioo a b, HasDerivAt u' (u'' x) x)
    (hφ_d : ∀ x ∈ Ioo a b, HasDerivAt φ (φ' x) x)
    (hφ'_d : ∀ x ∈ Ioo a b, HasDerivAt φ' (φ'' x) x)
    (hu''_int : IntervalIntegrable u'' volume a b)
    (hφ''_int : IntervalIntegrable φ'' volume a b) :
    (∫ x in a..b, -u'' x * φ x) =
      (-u' b * φ b + u' a * φ a) + (u b * φ' b - u a * φ' a) -
        ∫ x in a..b, u x * φ'' x := by
  have huIcc : uIcc a b = Icc a b := uIcc_of_le hab
  have hmin : min a b = a := min_eq_left hab
  have hmax : max a b = b := max_eq_right hab
  have hu'_int : IntervalIntegrable u' volume a b := (hu'.mono (by rw [huIcc])).intervalIntegrable
  have hφ'_int : IntervalIntegrable φ' volume a b := (hφ'.mono (by rw [huIcc])).intervalIntegrable
  have hibp₁ : (∫ x in a..b, φ x * u'' x) = φ b * u' b - φ a * u' a - ∫ x in a..b, φ' x * u' x :=
    intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt (by rwa [huIcc])
      (by rwa [huIcc]) (by rwa [hmin, hmax]) (by rwa [hmin, hmax]) hφ'_int hu''_int
  have hibp₂ : (∫ x in a..b, φ' x * u' x) = φ' b * u b - φ' a * u a - ∫ x in a..b, φ'' x * u x :=
    intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt (by rwa [huIcc])
      (by rwa [huIcc]) (by rwa [hmin, hmax]) (by rwa [hmin, hmax]) hφ''_int hu'_int
  have hcongr₁ : (∫ x in a..b, -u'' x * φ x) = -∫ x in a..b, φ x * u'' x := by
    rw [← intervalIntegral.integral_neg]; exact intervalIntegral.integral_congr fun x _ ↦ by ring
  have hcongr₂ : (∫ x in a..b, φ'' x * u x) = ∫ x in a..b, u x * φ'' x :=
    intervalIntegral.integral_congr fun x _ ↦ mul_comm _ _
  rw [hcongr₁, hibp₁, hibp₂, hcongr₂]; ring

/-- Guillemin boundary specialization on `[a, b]` (`a ≤ b`): for `C²` functions `u, φ` with
`u a = 0` and `u b = 0`, `∫_a^b (-u'' x) φ x dx = u' a φ a - u' b φ b - ∫_a^b u x φ'' x dx`. -/
theorem intervalIntegral_neg_second_deriv_mul_of_boundary_zero {a b : ℝ} (hab : a ≤ b)
    {u φ : ℝ → ℝ} (hu : ContDiff ℝ 2 u) (hφ : ContDiff ℝ 2 φ)
    (hua : u a = 0) (hub : u b = 0) :
    (∫ x in a..b, -deriv (deriv u) x * φ x) =
      deriv u a * φ a - deriv u b * φ b - ∫ x in a..b, u x * deriv (deriv φ) x := by
  rw [intervalIntegral_neg_second_deriv_mul hab hu.continuous.continuousOn
    (hu.continuous_deriv (by decide)).continuousOn hφ.continuous.continuousOn
    (hφ.continuous_deriv (by decide)).continuousOn
    (fun x _ ↦ (hu.differentiable (by decide) x).hasDerivAt)
    (fun x _ ↦ (hu.differentiable_deriv_two x).hasDerivAt)
    (fun x _ ↦ (hφ.differentiable (by decide) x).hasDerivAt)
    (fun x _ ↦ (hφ.differentiable_deriv_two x).hasDerivAt)
    (hu.deriv'.continuous_deriv_one.intervalIntegrable a b)
    (hφ.deriv'.continuous_deriv_one.intervalIntegrable a b), hua, hub]; ring

/-- Total curvature identity on `[a, b]` (`a ≤ b`) for a `C²` reciprocal Hessian `u`:
`∫_a^b (-u'' x) dx = u' a - u' b`. -/
theorem intervalIntegral_neg_second_deriv_eq_sub {a b : ℝ} (hab : a ≤ b)
    {u : ℝ → ℝ} (hu : ContDiff ℝ 2 u) :
    (∫ x in a..b, -deriv (deriv u) x) = deriv u a - deriv u b := by
  have h := intervalIntegral_neg_second_deriv_mul hab hu.continuous.continuousOn
    (hu.continuous_deriv (by decide)).continuousOn continuousOn_const continuousOn_const
    (fun x _ ↦ (hu.differentiable (by decide) x).hasDerivAt)
    (fun x _ ↦ (hu.differentiable_deriv_two x).hasDerivAt)
    (fun x _ ↦ hasDerivAt_const x 1) (fun x _ ↦ hasDerivAt_const x 0)
    (hu.deriv'.continuous_deriv_one.intervalIntegrable a b) IntervalIntegrable.zero
  simp only [mul_one, mul_zero, intervalIntegral.integral_zero, sub_zero] at h; linarith

/-- Direct bridge from `abreuScalarCurvature1D g` on `(a, b)` to a `C²` extension `u` of
`abreuInverseMetric g` on `[a, b]` satisfying `u a = 0` and `u b = 0`. -/
theorem intervalIntegral_abreuScalarCurvature1D_mul {a b : ℝ} (hab : a ≤ b)
    {g u φ : ℝ → ℝ} (hu : ContDiff ℝ 2 u) (hφ : ContDiff ℝ 2 φ)
    (heq : EqOn (abreuInverseMetric g) u (Ioo a b)) (hua : u a = 0) (hub : u b = 0) :
    (∫ x in a..b, abreuScalarCurvature1D g x * φ x) =
      deriv u a * φ a - deriv u b * φ b - ∫ x in a..b, u x * deriv (deriv φ) x := by
  have hcurv : EqOn (abreuScalarCurvature1D g) (fun x ↦ -deriv (deriv u) x) (Ioo a b) := by
    intro x hx
    have hev : abreuInverseMetric g =ᶠ[𝓝 x] u :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hx) fun y hy ↦ heq hy
    have hev' : deriv (abreuInverseMetric g) =ᶠ[𝓝 x] deriv u :=
      hev.eventually_nhds.mono fun y hy ↦ Filter.EventuallyEq.deriv_eq hy
    rw [abreuScalarCurvature1D_def, hev'.deriv_eq]
  have hae : ∀ᵐ x ∂volume, x ∈ uIoc a b →
      abreuScalarCurvature1D g x * φ x = -deriv (deriv u) x * φ x := by
    have hnot_b : ∀ᵐ x ∂volume, x ≠ b := ae_iff.mpr (by simp)
    filter_upwards [hnot_b] with x hxb hx_mem
    rw [uIoc_of_le hab] at hx_mem
    rw [hcurv ⟨hx_mem.1, lt_of_le_of_ne hx_mem.2 hxb⟩]
  rw [intervalIntegral.integral_congr_ae hae]
  exact intervalIntegral_neg_second_deriv_mul_of_boundary_zero hab hu hφ hua hub

/-- **Large-parameter boundary concentration on `[a, b]`**: if a family `u s` of `C²` functions on
`ℝ` satisfies `u s a = 0`, `u s b = 0`, `0 ≤ u s x` on `[a, b]`, `(u s)'(a) → c_a`,
`(u s)'(b) → -c_b`, and `∫_a^b u s x dx → 0` along a filter `l`, then for every `C²` test
function `φ`, `∫_a^b -(u s)''(x) φ(x) dx → c_a φ(a) + c_b φ(b)`. -/
theorem tendsto_intervalIntegral_neg_second_deriv_mul {ι : Type*} {l : Filter ι}
    {a b c_a c_b : ℝ} (hab : a ≤ b) {u : ι → ℝ → ℝ} {φ : ℝ → ℝ}
    (hu : ∀ᶠ s in l, ContDiff ℝ 2 (u s) ∧ u s a = 0 ∧ u s b = 0 ∧
      ∀ x ∈ Icc a b, 0 ≤ u s x)
    (hda : Tendsto (fun s ↦ deriv (u s) a) l (𝓝 c_a))
    (hdb : Tendsto (fun s ↦ deriv (u s) b) l (𝓝 (-c_b)))
    (hint : Tendsto (fun s ↦ ∫ x in a..b, u s x) l (𝓝 0))
    (hφ : ContDiff ℝ 2 φ) :
    Tendsto (fun s ↦ ∫ x in a..b, -deriv (deriv (u s)) x * φ x) l
      (𝓝 (c_a * φ a + c_b * φ b)) := by
  have hφ'' : Continuous (deriv (deriv φ)) := hφ.deriv'.continuous_deriv_one
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc a b) hφ''.continuousOn
  have hrem : Tendsto (fun s ↦ ∫ x in a..b, u s x * deriv (deriv φ) x) l (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
      (by simpa only [mul_zero] using hint.const_mul (max M 0))
    refine hu.mono fun s ⟨hus, _, _, hnn⟩ ↦ ?_
    rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab]
    calc
      ‖∫ x in Ioc a b, u s x * deriv (deriv φ) x‖
        ≤ ∫ x in Ioc a b, ‖u s x * deriv (deriv φ) x‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ x in Ioc a b, max M 0 * u s x := by
          refine setIntegral_mono_on
            ((hus.continuous.mul hφ'').norm.integrableOn_Ioc)
            ((hus.continuous.const_mul (max M 0)).integrableOn_Ioc) measurableSet_Ioc
            fun x hx ↦ ?_
          have hxIcc : x ∈ Icc a b := Ioc_subset_Icc_self hx
          rw [norm_mul, Real.norm_of_nonneg (hnn x hxIcc), mul_comm (u s x)]
          exact mul_le_mul_of_nonneg_right ((hM x hxIcc).trans (le_max_left M 0)) (hnn x hxIcc)
      _ = max M 0 * ∫ x in Ioc a b, u s x := integral_const_mul _ _
  have hlim : Tendsto (fun s ↦ deriv (u s) a * φ a - deriv (u s) b * φ b -
      ∫ x in a..b, u s x * deriv (deriv φ) x) l
      (𝓝 (c_a * φ a - (-c_b) * φ b - 0)) :=
    ((hda.mul_const (φ a)).sub (hdb.mul_const (φ b))).sub hrem
  have hgoal : c_a * φ a - -c_b * φ b - 0 = c_a * φ a + c_b * φ b := by ring
  rw [hgoal] at hlim
  refine hlim.congr' (hu.mono fun s ⟨hus, hua, hub, _⟩ ↦ ?_)
  exact (intervalIntegral_neg_second_deriv_mul_of_boundary_zero hab hus hφ hua hub).symm

/-- **Twice-integrated-by-parts identity on the half-line `[a, ∞)`** with vanishing endpoint value
`u a = 0` and decay `u'(x) φ(x) → 0`, `u(x) φ'(x) → 0` as `x → ∞`:
`∫_{x ∈ [a, ∞)} (-u'' x) φ x dx = u' a φ a - ∫_{x ∈ [a, ∞)} u x φ'' x dx`. -/
theorem integral_Ici_neg_second_deriv_mul_of_boundary_zero {a : ℝ}
    {u u' u'' φ φ' φ'' : ℝ → ℝ}
    (hu : ContinuousOn u (Ici a)) (hu' : ContinuousOn u' (Ici a))
    (hφ : ContinuousOn φ (Ici a)) (hφ' : ContinuousOn φ' (Ici a))
    (hu_d : ∀ x ∈ Ioi a, HasDerivAt u (u' x) x)
    (hu'_d : ∀ x ∈ Ioi a, HasDerivAt u' (u'' x) x)
    (hφ_d : ∀ x ∈ Ioi a, HasDerivAt φ (φ' x) x)
    (hφ'_d : ∀ x ∈ Ioi a, HasDerivAt φ' (φ'' x) x)
    (hua : u a = 0)
    (hdecay₁ : Tendsto (fun x ↦ φ x * u' x) atTop (𝓝 0))
    (hdecay₂ : Tendsto (fun x ↦ φ' x * u x) atTop (𝓝 0))
    (hint₁ : IntegrableOn (fun x ↦ φ x * u'' x) (Ici a))
    (hint₂ : IntegrableOn (fun x ↦ φ' x * u' x) (Ici a))
    (hint₃ : IntegrableOn (fun x ↦ φ'' x * u x) (Ici a)) :
    (∫ x in Ici a, -u'' x * φ x) = u' a * φ a - ∫ x in Ici a, u x * φ'' x := by
  have ht₁ : Tendsto (φ * u') (𝓝[>] a) (𝓝 (φ a * u' a)) :=
    ((hφ a self_mem_Ici).mono Ioi_subset_Ici_self).mul
      ((hu' a self_mem_Ici).mono Ioi_subset_Ici_self)
  have ht₂ : Tendsto (φ' * u) (𝓝[>] a) (𝓝 (φ' a * u a)) :=
    ((hφ' a self_mem_Ici).mono Ioi_subset_Ici_self).mul
      ((hu a self_mem_Ici).mono Ioi_subset_Ici_self)
  have hibp₁ : (∫ x in Ioi a, φ x * u'' x) =
      0 - φ a * u' a - ∫ x in Ioi a, φ' x * u' x :=
    integral_Ioi_mul_deriv_eq_deriv_mul hφ_d hu'_d
      (hint₁.mono_set Ioi_subset_Ici_self) (hint₂.mono_set Ioi_subset_Ici_self) ht₁ hdecay₁
  have hibp₂ : (∫ x in Ioi a, φ' x * u' x) =
      0 - φ' a * u a - ∫ x in Ioi a, φ'' x * u x :=
    integral_Ioi_mul_deriv_eq_deriv_mul hφ'_d hu_d
      (hint₂.mono_set Ioi_subset_Ici_self) (hint₃.mono_set Ioi_subset_Ici_self) ht₂ hdecay₂
  rw [integral_Ici_eq_integral_Ioi, integral_Ici_eq_integral_Ioi]
  have hcongr₁ : (∫ x in Ioi a, -u'' x * φ x) = -∫ x in Ioi a, φ x * u'' x := by
    rw [← integral_neg]
    exact setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ by ring
  have hcongr₂ : (∫ x in Ioi a, φ'' x * u x) = ∫ x in Ioi a, u x * φ'' x :=
    setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ mul_comm _ _
  rw [hcongr₁, hibp₁, hibp₂, hua, hcongr₂]
  ring

/-- **Large-parameter boundary concentration on `[a, ∞)`**: when `u s a = 0`, `(u s)'(a) → c_a`,
`u s` and `(u s)'` pair with `φ, φ'` to vanish at `+∞`, and `∫_{[a, ∞)} |u s x * φ'' x| dx → 0`,
we have `∫_{[a, ∞)} -(u s)''(x) φ(x) dx → c_a φ(a)`. -/
theorem tendsto_integral_Ici_neg_second_deriv_mul {ι : Type*} {l : Filter ι}
    {a c_a : ℝ} {u : ι → ℝ → ℝ} {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ)
    (hu : ∀ᶠ s in l, ContDiff ℝ 2 (u s) ∧ u s a = 0 ∧
      Tendsto (fun x ↦ φ x * deriv (u s) x) atTop (𝓝 0) ∧
      Tendsto (fun x ↦ deriv φ x * u s x) atTop (𝓝 0) ∧
      IntegrableOn (fun x ↦ φ x * deriv (deriv (u s)) x) (Ici a) ∧
      IntegrableOn (fun x ↦ deriv φ x * deriv (u s) x) (Ici a) ∧
      IntegrableOn (fun x ↦ deriv (deriv φ) x * u s x) (Ici a))
    (hda : Tendsto (fun s ↦ deriv (u s) a) l (𝓝 c_a))
    (hrem : Tendsto (fun s ↦ ∫ x in Ici a, |u s x * deriv (deriv φ) x|) l (𝓝 0)) :
    Tendsto (fun s ↦ ∫ x in Ici a, -deriv (deriv (u s)) x * φ x) l (𝓝 (c_a * φ a)) := by
  have hφ' : ContDiff ℝ 1 (deriv φ) := hφ.deriv'
  have hrem₀ : Tendsto (fun s ↦ ∫ x in Ici a, u s x * deriv (deriv φ) x) l (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (Eventually.of_forall fun s ↦ ?_) hrem
    simpa only [Real.norm_eq_abs] using
      (norm_integral_le_integral_norm (fun x ↦ u s x * deriv (deriv φ) x))
  have hlim : Tendsto (fun s ↦ deriv (u s) a * φ a -
      ∫ x in Ici a, u s x * deriv (deriv φ) x) l (𝓝 (c_a * φ a - 0)) :=
    (hda.mul_const (φ a)).sub hrem₀
  rw [sub_zero] at hlim
  refine hlim.congr' (hu.mono fun s ⟨hus, hua, hd₁, hd₂, hi₁, hi₂, hi₃⟩ ↦ ?_)
  have hus' : ContDiff ℝ 1 (deriv (u s)) := hus.deriv'
  exact (integral_Ici_neg_second_deriv_mul_of_boundary_zero hus.continuous.continuousOn
    hus'.continuous.continuousOn hφ.continuous.continuousOn hφ'.continuous.continuousOn
    (fun x _ ↦ (hus.differentiable (by decide) x).hasDerivAt)
    (fun x _ ↦ (hus.differentiable_deriv_two x).hasDerivAt)
    (fun x _ ↦ (hφ.differentiable (by decide) x).hasDerivAt)
    (fun x _ ↦ (hφ.differentiable_deriv_two x).hasDerivAt)
    hua hd₁ hd₂ hi₁ hi₂ hi₃).symm

end AbreuCurvature

/-! ### Section 6: Delzant Interval Bridge and `[Nontrivial]` Curvature Witnesses -/

section DelzantBridge

open TauCeti.Toric

/-- The polyhedron cut out by inward normals `1, -1` and support constants `a, -b` is the closed
interval `[a, b]` read at `1 : ℝ`. -/
theorem mem_facetPolyhedron_shifted_interval_iff {a b : ℝ} {x : StrongDual ℝ ℝ} :
    x ∈ facetPolyhedron (Int.castAddHom ℝ) ![1, -1] ![a, -b] ↔ x 1 ∈ Icc a b := by
  simp only [mem_facetPolyhedron, Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Int.coe_castAddHom, Int.cast_one, Int.cast_neg, map_neg, mem_Icc]
  exact ⟨fun ⟨h₁, h₂⟩ ↦ ⟨h₁, by linarith⟩, fun ⟨h₁, h₂⟩ ↦ ⟨h₁, by linarith⟩⟩

/-- Exact characterization: the interval facet presentation `![1, -1]`, `![a, -b]` over `ℤ ⊂ ℝ` is
Delzant if and only if `a < b`. -/
theorem isDelzant_shifted_interval_iff {a b : ℝ} :
    IsDelzant (Int.castAddHom ℝ) ![1, -1] ![a, -b] ↔ a < b := by
  constructor
  · intro h
    obtain ⟨x, hx, hx₀⟩ := h.irredundant 0
    obtain ⟨hxa, hxb⟩ := mem_facetPolyhedron_shifted_interval_iff.mp hx
    refine lt_of_le_of_ne (hxa.trans hxb) fun hab ↦ ?_
    have hmem1 : (1 : Fin 2) ∈ activeSet (facetPairing (Int.castAddHom ℝ) ![1, -1]) ![a, -b] x := by
      have hx_eq : x 1 = b := by linarith
      simp [hx_eq]
    rw [hx₀, mem_singleton_iff] at hmem1
    exact one_ne_zero hmem1
  · intro hab
    have hc : (![a, -b] : Fin 2 → ℝ) = fun j ↦
        ![0, -(b - a)] j + (a • ContinuousLinearMap.id ℝ ℝ) ((Int.castAddHom ℝ) (![1, -1] j)) := by
      ext j; fin_cases j
      · simp
      · simp; ring
    rw [hc, isDelzant_add_iff]
    exact isDelzant_interval (sub_pos.mpr hab)

/-- Every shifted interval `[a, a + N]` of strictly positive length `0 < N` is a Delzant polytope
with inward normals `1, -1` and support constants `a, -(a + N)`. -/
theorem isDelzant_interval_shift (a : ℝ) {N : ℝ} (hN : 0 < N) :
    IsDelzant (Int.castAddHom ℝ) ![1, -1] ![a, -(a + N)] :=
  isDelzant_shifted_interval_iff.mpr (lt_add_of_pos_right a hN)

end DelzantBridge

/-- Positive witness on `ℝ`: the Guillemin potential on `[-1 / 2, 1 / 2]` has reciprocal Hessian
`1 / 2 - 2 * x ^ 2`, constant Abreu scalar curvature `4` on `(-1 / 2, 1 / 2)`, and total integrated
curvature `4`. -/
theorem abreuScalarCurvature1D_guillemin_unit_interval :
    Toric.IsDelzant (Int.castAddHom ℝ) ![1, -1] ![-1 / 2, -(1 / 2)] ∧
      (∀ x ∈ Ioo (-1 / 2 : ℝ) (1 / 2),
        abreuInverseMetric (guilleminIntervalPotential (-1 / 2) (1 / 2)) x = 1 / 2 - 2 * x ^ 2) ∧
      (∀ x ∈ Ioo (-1 / 2 : ℝ) (1 / 2),
        abreuScalarCurvature1D (guilleminIntervalPotential (-1 / 2) (1 / 2)) x = 4) ∧
      (∫ x in (-1 / 2 : ℝ)..(1 / 2),
        abreuScalarCurvature1D (guilleminIntervalPotential (-1 / 2) (1 / 2)) x) = 4 := by
  have hdelz : Toric.IsDelzant (Int.castAddHom ℝ) ![1, -1] ![-1 / 2, -(1 / 2)] :=
    isDelzant_shifted_interval_iff.mpr (by norm_num)
  have hu_eq : EqOn (abreuInverseMetric (guilleminIntervalPotential (-1 / 2) (1 / 2)))
      (fun t : ℝ ↦ 1 / 2 - 2 * t ^ 2) (Ioo (-1 / 2) (1 / 2)) := fun x hx ↦ by
    rw [abreuInverseMetric_guilleminIntervalPotential hx]; ring
  have hu_smooth : ContDiff ℝ 2 (fun t : ℝ ↦ 1 / 2 - 2 * t ^ 2) :=
    contDiff_const.sub (contDiff_const.mul (contDiff_id.pow 2))
  have hdu : deriv (fun t : ℝ ↦ 1 / 2 - 2 * t ^ 2) = fun t ↦ -4 * t := by
    funext t
    have hd := (hasDerivAt_const t (1 / 2 : ℝ)).fun_sub ((hasDerivAt_pow 2 t).const_mul 2)
    rw [hd.deriv]; ring
  have hddu : deriv (deriv fun t : ℝ ↦ 1 / 2 - 2 * t ^ 2) = fun _ ↦ -4 := by
    rw [hdu]; funext t
    rw [((hasDerivAt_id' t).const_mul (-4 : ℝ)).deriv]; ring
  have hcurv : ∀ x ∈ Ioo (-1 / 2 : ℝ) (1 / 2),
      abreuScalarCurvature1D (guilleminIntervalPotential (-1 / 2) (1 / 2)) x = 4 := fun x hx ↦ by
    have hev : abreuInverseMetric (guilleminIntervalPotential (-1 / 2) (1 / 2)) =ᶠ[𝓝 x]
        fun t ↦ 1 / 2 - 2 * t ^ 2 :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hx) fun _ hy ↦ hu_eq hy
    have hev' : deriv (abreuInverseMetric (guilleminIntervalPotential (-1 / 2) (1 / 2))) =ᶠ[𝓝 x]
        deriv (fun t ↦ 1 / 2 - 2 * t ^ 2) :=
      hev.eventually_nhds.mono fun _ hy ↦ Filter.EventuallyEq.deriv_eq hy
    rw [abreuScalarCurvature1D_def, hev'.deriv_eq, hddu]; norm_num
  have hint : (∫ x in (-1 / 2 : ℝ)..(1 / 2),
      abreuScalarCurvature1D (guilleminIntervalPotential (-1 / 2) (1 / 2)) x) = 4 := by
    have hmul := intervalIntegral_abreuScalarCurvature1D_mul (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2)
      hu_smooth (contDiff_const (c := (1 : ℝ))) hu_eq (by norm_num) (by norm_num)
    simp only [mul_one, deriv_const', mul_zero, intervalIntegral.integral_zero, sub_zero, hdu]
      at hmul
    linarith
  exact ⟨hdelz, hu_eq, hcurv, hint⟩

/-- Negative witness on `ℝ`: `rotationalHamiltonian1D(x) = x² / 2` has unit reciprocal Hessian and
zero Abreu scalar curvature `0 ≠ 4`, and degenerate constants `![0, 1]` fail `IsDelzant`. -/
theorem abreuScalarCurvature1D_rotationalHamiltonian1D :
    (∀ x : ℝ, abreuInverseMetric rotationalHamiltonian1D x = 1) ∧
      (∀ x : ℝ, abreuScalarCurvature1D rotationalHamiltonian1D x = 0) ∧
      abreuScalarCurvature1D rotationalHamiltonian1D 0 ≠ 4 ∧
      ¬ Toric.IsDelzant (Int.castAddHom ℝ) ![1, -1] ![0, 1] := by
  have hinv : abreuInverseMetric rotationalHamiltonian1D = fun _ ↦ 1 := funext fun x ↦ by
    rw [abreuInverseMetric_def, deriv_deriv_rotationalHamiltonian1D, inv_one]
  have hcurv : ∀ x : ℝ, abreuScalarCurvature1D rotationalHamiltonian1D x = 0 := fun x ↦ by
    simp [abreuScalarCurvature1D_def, hinv]
  have hnot : ¬ Toric.IsDelzant (Int.castAddHom ℝ) ![1, -1] ![0, 1] := by
    rw [show (1 : ℝ) = -(-1 : ℝ) by norm_num, isDelzant_shifted_interval_iff]; norm_num
  exact ⟨congr_fun hinv, hcurv, by rw [hcurv 0]; norm_num, hnot⟩

end ToricSymplectic
