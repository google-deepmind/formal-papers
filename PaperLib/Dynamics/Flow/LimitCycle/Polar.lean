module

public import PaperLib.Dynamics.PhaseReduction.PeriodicAverage
public import Mathlib.Analysis.ODE.Basic

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Planar Polar ODE Kinematics, $\lambda\text{--}\omega$ Limit Cycles, and Harmonic Phase Averages

This module develops reusable planar polar coordinate kinematics, radial-angular
$\lambda\text{--}\omega$ limit-cycle vector fields, the supercritical Stuart--Landau normal form
with explicit forward radial attraction, and harmonic phase-averaging and fourth-harmonic symmetry
identities:

1. **Planar polar kinematics and ODE equivalence**: Cartesian polar map
   `PaperLib.Dynamics.polarCoord`, radial and angular velocity projections
   `PaperLib.Dynamics.polarRadialVel`, `PaperLib.Dynamics.polarAngularNum`, and
   `PaperLib.Dynamics.polarAngularVel`, orthogonal velocity reconstruction, polar chain rules, and
   the pointwise equivalence `PaperLib.Dynamics.hasDerivAt_polarCoord_iff` between planar and polar
   ODEs.
2. **Planar $\lambda\text{--}\omega$ systems and Stuart--Landau limit cycle**: planar vector field
   `PaperLib.Dynamics.lambdaOmegaField`, polar radial and angular reductions, orbital derivatives
   of $x^2 + y^2$ and $\sqrt{x^2 + y^2}$, circular limit cycles, and the supercritical
   Stuart--Landau field `PaperLib.Dynamics.stuartLandauField` with explicit forward trajectories
   `PaperLib.Dynamics.stuartLandauRadius` and `PaperLib.Dynamics.stuartLandauSol` converging to
   $\sqrt{\gamma}$.
3. **Harmonic phase averages and fourth-harmonic observables**: integer-harmonic phase averages of
   $\sin(k\theta)$, $\cos(k\theta)$, $\cos^2(k\theta)$, $\sin^2(k\theta)$,
   $\sin(k\theta)\cos(k\theta)$, and $\cos^2\theta \sin^2\theta$, together with quarter-turn
   antiphase symmetry, minimal period $\pi / 2$, and exact range extrema for the fourth-harmonic
   observable `PaperLib.Dynamics.quadHarmonic`.

## Main definitions

- `PaperLib.Dynamics.polarCoord`, `PaperLib.Dynamics.polarRadialVel`,
  `PaperLib.Dynamics.polarAngularNum`, `PaperLib.Dynamics.polarAngularVel`: planar polar
  coordinate map and radial/angular velocity projections.
- `PaperLib.Dynamics.lambdaOmegaField`, `PaperLib.Dynamics.stuartLandauField`,
  `PaperLib.Dynamics.stuartLandauRadius`, `PaperLib.Dynamics.stuartLandauSol`: planar
  $\lambda\text{--}\omega$ vector field, supercritical Stuart--Landau normal form, and explicit
  forward radial and planar trajectories.
- `PaperLib.Dynamics.quadHarmonic`: fourth-harmonic phase observable
  $c + a \sin(4\theta) + b \cos(4\theta)$.

## Main results

- `PaperLib.Dynamics.sq_polarRadialVel_add_sq_polarAngularNum`,
  `PaperLib.Dynamics.polarFrame_eq_iff`, `PaperLib.Dynamics.hasDerivAt_polarCoord`,
  `PaperLib.Dynamics.hasDerivWithinAt_polarCoord`,
  `PaperLib.Dynamics.hasDerivWithinAt_polarCoord_iff`,
  `PaperLib.Dynamics.hasDerivAt_polarCoord_iff_polarAngularNum`,
  `PaperLib.Dynamics.hasDerivAt_polarCoord_iff`: planar polar kinematics and ODE equivalence.
- `PaperLib.Dynamics.fst_mul_lambdaOmegaField_fst_add_snd_mul_lambdaOmegaField_snd`,
  `PaperLib.Dynamics.neg_snd_mul_lambdaOmegaField_fst_add_fst_mul_lambdaOmegaField_snd`,
  `PaperLib.Dynamics.polarRadialVel_lambdaOmegaField`,
  `PaperLib.Dynamics.polarAngularVel_lambdaOmegaField`,
  `PaperLib.Dynamics.hasDerivWithinAt_polarCoord_lambdaOmegaField_iff`,
  `PaperLib.Dynamics.hasDerivAt_polarCoord_lambdaOmegaField_iff`,
  `PaperLib.Dynamics.hasDerivAt_fst_sq_add_snd_sq_of_lambdaOmegaField`,
  `PaperLib.Dynamics.hasDerivAt_sqrt_fst_sq_add_snd_sq_of_lambdaOmegaField`,
  `PaperLib.Dynamics.isIntegralCurve_polarCoord_lambdaOmegaField`,
  `PaperLib.Dynamics.periodic_polarCoord_mul_add`,
  `PaperLib.Dynamics.polarCoord_mul_add_ne_const`: $\lambda\text{--}\omega$ vector fields, orbital
  radial calculus, and circular limit cycles.
- `PaperLib.Dynamics.sub_sq_mul_eq_zero_iff_eq_sqrt`,
  `PaperLib.Dynamics.existsUnique_pos_sub_sq_mul_eq_zero`,
  `PaperLib.Dynamics.stuartLandauDenom_pos`, `PaperLib.Dynamics.hasDerivAt_stuartLandauRadius`,
  `PaperLib.Dynamics.hasDerivAt_stuartLandauSol`,
  `PaperLib.Dynamics.tendsto_stuartLandauRadius_atTop`: Stuart--Landau normal form and global
  attraction.
- `PaperLib.Dynamics.phaseAverage_sin_int_mul`, `PaperLib.Dynamics.phaseAverage_cos_int_mul`,
  `PaperLib.Dynamics.phaseAverage_sq_cos_int_mul`, `PaperLib.Dynamics.phaseAverage_sq_sin_int_mul`,
  `PaperLib.Dynamics.phaseAverage_sin_mul_cos_int_mul`,
  `PaperLib.Dynamics.phaseAverage_sq_cos_mul_sq_sin`,
  `PaperLib.Dynamics.phaseAverage_quadHarmonic`, `PaperLib.Dynamics.periodic_quadHarmonic`,
  `PaperLib.Dynamics.not_periodic_quadHarmonic_of_lt`,
  `PaperLib.Dynamics.exists_quadHarmonic_eq_add_sqrt`,
  `PaperLib.Dynamics.exists_quadHarmonic_eq_sub_sqrt`, `PaperLib.Dynamics.sSup_range_quadHarmonic`,
  `PaperLib.Dynamics.sInf_range_quadHarmonic`,
  `PaperLib.Dynamics.sInf_range_quadHarmonic_eq_neg_sSup_iff`,
  `PaperLib.Dynamics.sq_cos_mul_sq_sin_eq_cos_four_mul`,
  `PaperLib.Dynamics.cos_pow_four_add_sin_pow_four`, `PaperLib.Dynamics.phaseAverage_cos_pow_four`,
  `PaperLib.Dynamics.phaseAverage_sin_pow_four`,
  `PaperLib.Dynamics.sSup_range_cos_pow_four_add_sin_pow_four`,
  `PaperLib.Dynamics.sInf_range_cos_pow_four_add_sin_pow_four`: harmonic phase averages and
  fourth-harmonic symmetry.

## References

- N. Kopell and L. N. Howard, *Plane Wave Solutions to Reaction-Diffusion Equations*, Studies in
  Applied Mathematics 52 (1973), 291–328, doi:10.1002/sapm1973524291.
- J. Guckenheimer and P. Holmes, *Nonlinear Oscillations, Dynamical Systems, and Bifurcations of
  Vector Fields*, Applied Mathematical Sciences 42, Springer, 1983, doi:10.1007/978-1-4612-1140-2.
- L. Perko, *Differential Equations and Dynamical Systems*, 3rd ed., Texts in Applied Mathematics
  7, Springer, 2001, doi:10.1007/978-1-4613-0003-8.
- Yu. A. Kuznetsov, *Elements of Applied Bifurcation Theory*, 3rd ed., Applied Mathematical
  Sciences 112, Springer, 2004, doi:10.1007/978-1-4757-3978-7.
* Souma Mazumdar, Premashis Kumar, Gautam Gangopadhyay, *Limit Cycle Analysis of 3-D Nonlinear
  systems*, arXiv:2106.06456 (2021) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace PaperLib.Dynamics

open _root_.Dynamics

/-! ### 1. Planar polar kinematics and ODE equivalence -/

/-- Planar Cartesian point `(r cos θ, r sin θ)` associated with polar coordinates `(r, θ)`. -/
@[expose] noncomputable def polarCoord (r θ : ℝ) : ℝ × ℝ := (r * Real.cos θ, r * Real.sin θ)

/-- Explicit equational unfolding of `PaperLib.Dynamics.polarCoord`. -/
theorem polarCoord_def (r θ : ℝ) : polarCoord r θ = (r * Real.cos θ, r * Real.sin θ) := rfl

@[simp, grind =] theorem polarCoord_fst (r θ : ℝ) : (polarCoord r θ).1 = r * Real.cos θ := rfl

@[simp, grind =] theorem polarCoord_snd (r θ : ℝ) : (polarCoord r θ).2 = r * Real.sin θ := rfl

/-- At radius `r = 0`, `PaperLib.Dynamics.polarCoord` evaluates to the origin for every angle
`θ`. -/
@[simp] theorem polarCoord_zero_left (θ : ℝ) : polarCoord 0 θ = 0 := by ext <;> simp

/-- At angle `θ = 0`, `PaperLib.Dynamics.polarCoord` lies on the horizontal axis at `(r, 0)`. -/
theorem polarCoord_zero_right (r : ℝ) : polarCoord r 0 = (r, 0) := by ext <;> simp

/-- Shifting the polar angle by `π` negates `PaperLib.Dynamics.polarCoord`. -/
theorem polarCoord_add_pi (r θ : ℝ) : polarCoord r (θ + Real.pi) = -polarCoord r θ := by
  ext <;> simp [Real.cos_add_pi, Real.sin_add_pi]

/-- `PaperLib.Dynamics.polarCoord` is `2π`-periodic in the angular argument `θ`. -/
theorem polarCoord_add_two_pi (r θ : ℝ) : polarCoord r (θ + 2 * Real.pi) = polarCoord r θ := by
  ext <;> simp [Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- Squared Euclidean distance of `polarCoord r θ` from the origin equals `r ^ 2`. -/
theorem fst_sq_add_snd_sq_polarCoord (r θ : ℝ) :
    (polarCoord r θ).1 ^ 2 + (polarCoord r θ).2 ^ 2 = r ^ 2 := by
  simp only [polarCoord_fst, polarCoord_snd]
  linear_combination r ^ 2 * Real.cos_sq_add_sin_sq θ

/-- For nonnegative radius `0 ≤ r`, the Euclidean radius of `polarCoord r θ` equals `r`. -/
theorem sqrt_fst_sq_add_snd_sq_polarCoord {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) :
    Real.sqrt ((polarCoord r θ).1 ^ 2 + (polarCoord r θ).2 ^ 2) = r := by
  rw [fst_sq_add_snd_sq_polarCoord, Real.sqrt_sq hr]

/-- `polarCoord r θ` vanishes if and only if `r = 0`. -/
@[simp]
theorem polarCoord_eq_zero_iff {r θ : ℝ} : polarCoord r θ = 0 ↔ r = 0 := by
  refine ⟨fun h ↦ ?_, fun hr ↦ by simp [hr]⟩
  have hsq : (polarCoord r θ).1 ^ 2 + (polarCoord r θ).2 ^ 2 = 0 := by simp [h]
  rw [fst_sq_add_snd_sq_polarCoord] at hsq
  exact sq_eq_zero_iff.mp hsq

/-- Radial projection `v₁ cos θ + v₂ sin θ` of a planar velocity vector `v` along the ray at angle
`θ`. -/
@[expose] noncomputable def polarRadialVel (θ : ℝ) (v : ℝ × ℝ) : ℝ :=
  v.1 * Real.cos θ + v.2 * Real.sin θ

/-- Explicit equational unfolding of `PaperLib.Dynamics.polarRadialVel`. -/
theorem polarRadialVel_def (θ : ℝ) (v : ℝ × ℝ) :
    polarRadialVel θ v = v.1 * Real.cos θ + v.2 * Real.sin θ := rfl

/-- Pointwise evaluation of `PaperLib.Dynamics.polarRadialVel`. -/
@[grind =]
theorem polarRadialVel_apply (θ : ℝ) (v : ℝ × ℝ) :
    polarRadialVel θ v = v.1 * Real.cos θ + v.2 * Real.sin θ := rfl

/-- Tangential projection `-v₁ sin θ + v₂ cos θ` (equal to `r θ'`) of a planar velocity vector `v`
at angle `θ`. -/
@[expose] noncomputable def polarAngularNum (θ : ℝ) (v : ℝ × ℝ) : ℝ :=
  -v.1 * Real.sin θ + v.2 * Real.cos θ

/-- Explicit equational unfolding of `PaperLib.Dynamics.polarAngularNum`. -/
theorem polarAngularNum_def (θ : ℝ) (v : ℝ × ℝ) :
    polarAngularNum θ v = -v.1 * Real.sin θ + v.2 * Real.cos θ := rfl

/-- Pointwise evaluation of `PaperLib.Dynamics.polarAngularNum`. -/
@[grind =]
theorem polarAngularNum_apply (θ : ℝ) (v : ℝ × ℝ) :
    polarAngularNum θ v = -v.1 * Real.sin θ + v.2 * Real.cos θ := rfl

/-- Angular velocity `(-v₁ sin θ + v₂ cos θ) / r` of a planar velocity vector `v` at polar
coordinates `(r, θ)` (totalized to `0` at `r = 0`). -/
@[expose] noncomputable def polarAngularVel (r θ : ℝ) (v : ℝ × ℝ) : ℝ :=
  (-v.1 * Real.sin θ + v.2 * Real.cos θ) / r

/-- Explicit equational unfolding of `PaperLib.Dynamics.polarAngularVel`. -/
theorem polarAngularVel_def (r θ : ℝ) (v : ℝ × ℝ) :
    polarAngularVel r θ v = (-v.1 * Real.sin θ + v.2 * Real.cos θ) / r := rfl

/-- Pointwise evaluation of `PaperLib.Dynamics.polarAngularVel`. -/
@[grind =]
theorem polarAngularVel_apply (r θ : ℝ) (v : ℝ × ℝ) :
    polarAngularVel r θ v = (-v.1 * Real.sin θ + v.2 * Real.cos θ) / r := rfl

/-- `PaperLib.Dynamics.polarAngularVel` is `PaperLib.Dynamics.polarAngularNum` divided by `r`. -/
theorem polarAngularVel_eq_polarAngularNum_div (r θ : ℝ) (v : ℝ × ℝ) :
    polarAngularVel r θ v = polarAngularNum θ v / r := rfl

/-- Orthogonal reconstruction of the horizontal velocity component `v.1` from radial and tangential
projections at angle `θ`. -/
theorem polarRadialVel_mul_cos_sub_polarAngularNum_mul_sin (θ : ℝ) (v : ℝ × ℝ) :
    polarRadialVel θ v * Real.cos θ - polarAngularNum θ v * Real.sin θ = v.1 := by
  simp only [polarRadialVel_apply, polarAngularNum_apply]
  linear_combination v.1 * Real.cos_sq_add_sin_sq θ

/-- Orthogonal reconstruction of the vertical velocity component `v.2` from radial and tangential
projections at angle `θ`. -/
theorem polarRadialVel_mul_sin_add_polarAngularNum_mul_cos (θ : ℝ) (v : ℝ × ℝ) :
    polarRadialVel θ v * Real.sin θ + polarAngularNum θ v * Real.cos θ = v.2 := by
  simp only [polarRadialVel_apply, polarAngularNum_apply]
  linear_combination v.2 * Real.cos_sq_add_sin_sq θ

/-- Parseval Euclidean norm preservation for radial and tangential velocity projections:
`polarRadialVel θ v ^ 2 + polarAngularNum θ v ^ 2 = v.1 ^ 2 + v.2 ^ 2`. -/
theorem sq_polarRadialVel_add_sq_polarAngularNum (θ : ℝ) (v : ℝ × ℝ) :
    polarRadialVel θ v ^ 2 + polarAngularNum θ v ^ 2 = v.1 ^ 2 + v.2 ^ 2 := by
  simp only [polarRadialVel_apply, polarAngularNum_apply]
  linear_combination (v.1 ^ 2 + v.2 ^ 2) * Real.cos_sq_add_sin_sq θ

/-- Algebraic polar-frame inversion away from the origin (`r ≠ 0`):
`(α cos θ - r β sin θ, α sin θ + r β cos θ) = v` holds if and only if
`α = polarRadialVel θ v` and `β = polarAngularVel r θ v`. -/
theorem polarFrame_eq_iff {r θ α β : ℝ} {v : ℝ × ℝ} (hr : r ≠ 0) :
    (α * Real.cos θ - r * β * Real.sin θ, α * Real.sin θ + r * β * Real.cos θ) = v ↔
      α = polarRadialVel θ v ∧ β = polarAngularVel r θ v := by
  constructor
  · intro heq
    have hfst : α * Real.cos θ - r * β * Real.sin θ = v.1 := congrArg Prod.fst heq
    have hsnd : α * Real.sin θ + r * β * Real.cos θ = v.2 := congrArg Prod.snd heq
    have hα : α = polarRadialVel θ v := by
      simp only [polarRadialVel_apply, ← hfst, ← hsnd]
      linear_combination -α * Real.cos_sq_add_sin_sq θ
    have hrβ : r * β = polarAngularNum θ v := by
      simp only [polarAngularNum_apply, ← hfst, ← hsnd]
      linear_combination -(r * β) * Real.cos_sq_add_sin_sq θ
    refine ⟨hα, ?_⟩
    rw [polarAngularVel_eq_polarAngularNum_div, ← hrβ, mul_div_cancel_left₀ _ hr]
  · rintro ⟨rfl, rfl⟩
    have hrβ : r * polarAngularVel r θ v = polarAngularNum θ v := by
      rw [polarAngularVel_eq_polarAngularNum_div, mul_div_cancel₀ _ hr]
    ext
    · rw [hrβ]
      exact polarRadialVel_mul_cos_sub_polarAngularNum_mul_sin θ v
    · rw [hrβ]
      exact polarRadialVel_mul_sin_add_polarAngularNum_mul_cos θ v

/-- Within-set chain rule for `s ↦ polarCoord (r s) (θ s)` along differentiable curves `r` and `θ`
within a domain `s ⊆ ℝ`. -/
theorem hasDerivWithinAt_polarCoord {r θ : ℝ → ℝ} {r' θ' : ℝ} {s : Set ℝ} {t : ℝ}
    (hr : HasDerivWithinAt r r' s t) (hθ : HasDerivWithinAt θ θ' s t) :
    HasDerivWithinAt (fun τ ↦ polarCoord (r τ) (θ τ))
      (r' * Real.cos (θ t) - r t * θ' * Real.sin (θ t),
        r' * Real.sin (θ t) + r t * θ' * Real.cos (θ t)) s t := by
  have hcos : HasDerivWithinAt (fun τ ↦ Real.cos (θ τ)) (-Real.sin (θ t) * θ') s t :=
    (Real.hasDerivAt_cos (θ t)).comp_hasDerivWithinAt t hθ
  have hsin : HasDerivWithinAt (fun τ ↦ Real.sin (θ τ)) (Real.cos (θ t) * θ') s t :=
    (Real.hasDerivAt_sin (θ t)).comp_hasDerivWithinAt t hθ
  have h1 : HasDerivWithinAt (fun τ ↦ r τ * Real.cos (θ τ))
      (r' * Real.cos (θ t) - r t * θ' * Real.sin (θ t)) s t := by
    convert hr.mul hcos using 1
    ring
  have h2 : HasDerivWithinAt (fun τ ↦ r τ * Real.sin (θ τ))
      (r' * Real.sin (θ t) + r t * θ' * Real.cos (θ t)) s t := by
    convert hr.mul hsin using 1
    ring
  exact h1.prodMk h2

/-- Pointwise chain rule for `s ↦ polarCoord (r s) (θ s)` along differentiable curves `r` and
`θ`. -/
theorem hasDerivAt_polarCoord {r θ : ℝ → ℝ} {r' θ' t : ℝ}
    (hr : HasDerivAt r r' t) (hθ : HasDerivAt θ θ' t) :
    HasDerivAt (fun s ↦ polarCoord (r s) (θ s))
      (r' * Real.cos (θ t) - r t * θ' * Real.sin (θ t),
        r' * Real.sin (θ t) + r t * θ' * Real.cos (θ t)) t := by
  rw [← hasDerivWithinAt_univ] at hr hθ ⊢
  exact hasDerivWithinAt_polarCoord hr hθ

/-- Division-free within-set ODE equivalence in polar coordinates on domains of unique
differentiability: when `UniqueDiffWithinAt ℝ s t`, `τ ↦ polarCoord (r τ) (θ τ)` has derivative `v`
within `s` at `t` if and only if `r' = polarRadialVel (θ t) v` and
`r t * θ' = polarAngularNum (θ t) v`. -/
theorem hasDerivWithinAt_polarCoord_iff_polarAngularNum {r θ : ℝ → ℝ} {r' θ' : ℝ}
    {s : Set ℝ} {t : ℝ} {v : ℝ × ℝ}
    (hs : UniqueDiffWithinAt ℝ s t) (hr' : HasDerivWithinAt r r' s t)
    (hθ' : HasDerivWithinAt θ θ' s t) :
    HasDerivWithinAt (fun τ ↦ polarCoord (r τ) (θ τ)) v s t ↔
      r' = polarRadialVel (θ t) v ∧ r t * θ' = polarAngularNum (θ t) v := by
  have hpol := hasDerivWithinAt_polarCoord hr' hθ'
  constructor
  · intro hv
    have heq := hs.eq_deriv s hpol hv
    have hfst : r' * Real.cos (θ t) - r t * θ' * Real.sin (θ t) = v.1 :=
      congrArg Prod.fst heq
    have hsnd : r' * Real.sin (θ t) + r t * θ' * Real.cos (θ t) = v.2 :=
      congrArg Prod.snd heq
    refine ⟨?_, ?_⟩
    · simp only [polarRadialVel_apply, ← hfst, ← hsnd]
      linear_combination -r' * Real.cos_sq_add_sin_sq (θ t)
    · simp only [polarAngularNum_apply, ← hfst, ← hsnd]
      linear_combination -(r t * θ') * Real.cos_sq_add_sin_sq (θ t)
  · rintro ⟨hr_eq, hθ_eq⟩
    have hv_eq :
        (r' * Real.cos (θ t) - r t * θ' * Real.sin (θ t),
          r' * Real.sin (θ t) + r t * θ' * Real.cos (θ t)) = v := by
      ext
      · rw [hr_eq, hθ_eq]
        exact polarRadialVel_mul_cos_sub_polarAngularNum_mul_sin (θ t) v
      · rw [hr_eq, hθ_eq]
        exact polarRadialVel_mul_sin_add_polarAngularNum_mul_cos (θ t) v
    rwa [hv_eq] at hpol

/-- Within-set ODE equivalence in polar coordinates away from the origin (`r t ≠ 0`) on domains of
unique differentiability: `τ ↦ polarCoord (r τ) (θ τ)` has derivative `v` within `s` at `t` if and
only if `r' = polarRadialVel (θ t) v` and `θ' = polarAngularVel (r t) (θ t) v`. -/
theorem hasDerivWithinAt_polarCoord_iff {r θ : ℝ → ℝ} {r' θ' : ℝ}
    {s : Set ℝ} {t : ℝ} {v : ℝ × ℝ}
    (hs : UniqueDiffWithinAt ℝ s t) (hr' : HasDerivWithinAt r r' s t)
    (hθ' : HasDerivWithinAt θ θ' s t) (hr0 : r t ≠ 0) :
    HasDerivWithinAt (fun τ ↦ polarCoord (r τ) (θ τ)) v s t ↔
      r' = polarRadialVel (θ t) v ∧ θ' = polarAngularVel (r t) (θ t) v := by
  rw [hasDerivWithinAt_polarCoord_iff_polarAngularNum hs hr' hθ',
    polarAngularVel_eq_polarAngularNum_div]
  refine and_congr_right' ?_
  rw [eq_div_iff hr0, mul_comm]

/-- Division-free pointwise ODE equivalence in polar coordinates: for curves `r` and `θ`
differentiable at `t`, the Cartesian curve `s ↦ polarCoord (r s) (θ s)` has derivative `v` at `t`
if and only if `r' = polarRadialVel (θ t) v` and `r t * θ' = polarAngularNum (θ t) v`. -/
theorem hasDerivAt_polarCoord_iff_polarAngularNum {r θ : ℝ → ℝ} {r' θ' t : ℝ} {v : ℝ × ℝ}
    (hr' : HasDerivAt r r' t) (hθ' : HasDerivAt θ θ' t) :
    HasDerivAt (fun s ↦ polarCoord (r s) (θ s)) v t ↔
      r' = polarRadialVel (θ t) v ∧ r t * θ' = polarAngularNum (θ t) v := by
  rw [← hasDerivWithinAt_univ] at hr' hθ' ⊢
  exact hasDerivWithinAt_polarCoord_iff_polarAngularNum uniqueDiffWithinAt_univ hr' hθ'

/-- Pointwise ODE equivalence in polar coordinates away from the origin: when `r t ≠ 0`, the
Cartesian curve `s ↦ polarCoord (r s) (θ s)` has derivative `v` at `t` if and only if
`r' = polarRadialVel (θ t) v` and `θ' = polarAngularVel (r t) (θ t) v`. -/
theorem hasDerivAt_polarCoord_iff {r θ : ℝ → ℝ} {r' θ' t : ℝ} {v : ℝ × ℝ}
    (hr' : HasDerivAt r r' t) (hθ' : HasDerivAt θ θ' t) (hr0 : r t ≠ 0) :
    HasDerivAt (fun s ↦ polarCoord (r s) (θ s)) v t ↔
      r' = polarRadialVel (θ t) v ∧ θ' = polarAngularVel (r t) (θ t) v := by
  rw [← hasDerivWithinAt_univ] at hr' hθ' ⊢
  exact hasDerivWithinAt_polarCoord_iff uniqueDiffWithinAt_univ hr' hθ' hr0

/-! ### 2. Planar $\lambda\text{--}\omega$ systems and Stuart--Landau normal form -/

/-- Planar $\lambda\text{--}\omega$ vector field
`p ↦ (λ(r) p₁ - ω(r) p₂, ω(r) p₁ + λ(r) p₂)` with `r = √(p₁² + p₂²)`. -/
@[expose] noncomputable def lambdaOmegaField (lam omg : ℝ → ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (lam (Real.sqrt (p.1 ^ 2 + p.2 ^ 2)) * p.1 - omg (Real.sqrt (p.1 ^ 2 + p.2 ^ 2)) * p.2,
    omg (Real.sqrt (p.1 ^ 2 + p.2 ^ 2)) * p.1 + lam (Real.sqrt (p.1 ^ 2 + p.2 ^ 2)) * p.2)

/-- Explicit equational unfolding of `PaperLib.Dynamics.lambdaOmegaField`. -/
theorem lambdaOmegaField_def (lam omg : ℝ → ℝ) (p : ℝ × ℝ) :
    lambdaOmegaField lam omg p =
      (lam (Real.sqrt (p.1 ^ 2 + p.2 ^ 2)) * p.1 - omg (Real.sqrt (p.1 ^ 2 + p.2 ^ 2)) * p.2,
        omg (Real.sqrt (p.1 ^ 2 + p.2 ^ 2)) * p.1 + lam (Real.sqrt (p.1 ^ 2 + p.2 ^ 2)) * p.2) :=
  rfl

@[simp, grind =]
theorem lambdaOmegaField_fst (lam omg : ℝ → ℝ) (p : ℝ × ℝ) :
    (lambdaOmegaField lam omg p).1 =
      lam (Real.sqrt (p.1 ^ 2 + p.2 ^ 2)) * p.1 - omg (Real.sqrt (p.1 ^ 2 + p.2 ^ 2)) * p.2 := rfl

@[simp, grind =]
theorem lambdaOmegaField_snd (lam omg : ℝ → ℝ) (p : ℝ × ℝ) :
    (lambdaOmegaField lam omg p).2 =
      omg (Real.sqrt (p.1 ^ 2 + p.2 ^ 2)) * p.1 + lam (Real.sqrt (p.1 ^ 2 + p.2 ^ 2)) * p.2 := rfl

/-- Every $\lambda\text{--}\omega$ vector field vanishes at the origin. -/
@[simp] theorem lambdaOmegaField_zero (lam omg : ℝ → ℝ) : lambdaOmegaField lam omg 0 = 0 := by
  ext <;> simp

/-- Evaluation of `PaperLib.Dynamics.lambdaOmegaField` at `polarCoord r θ` for `0 ≤ r`. -/
theorem lambdaOmegaField_polarCoord {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) (lam omg : ℝ → ℝ) :
    lambdaOmegaField lam omg (polarCoord r θ) =
      (lam r * (r * Real.cos θ) - omg r * (r * Real.sin θ),
        omg r * (r * Real.cos θ) + lam r * (r * Real.sin θ)) := by
  rw [lambdaOmegaField_def, sqrt_fst_sq_add_snd_sq_polarCoord hr, polarCoord_fst, polarCoord_snd]

/-- Euclidean inner product `p₁ F₁(p) + p₂ F₂(p)` for `F = lambdaOmegaField lam omg` cancels the
angular frequency `omg` and equals `lam(√(p₁² + p₂²)) (p₁² + p₂²)`. -/
theorem fst_mul_lambdaOmegaField_fst_add_snd_mul_lambdaOmegaField_snd
    (lam omg : ℝ → ℝ) (p : ℝ × ℝ) :
    p.1 * (lambdaOmegaField lam omg p).1 + p.2 * (lambdaOmegaField lam omg p).2 =
      lam (Real.sqrt (p.1 ^ 2 + p.2 ^ 2)) * (p.1 ^ 2 + p.2 ^ 2) := by
  simp only [lambdaOmegaField_fst, lambdaOmegaField_snd]; ring

/-- Transverse wedge combination `-p₂ F₁(p) + p₁ F₂(p)` for `F = lambdaOmegaField lam omg` cancels
the radial growth `lam` and equals `omg(√(p₁² + p₂²)) (p₁² + p₂²)`. -/
theorem neg_snd_mul_lambdaOmegaField_fst_add_fst_mul_lambdaOmegaField_snd
    (lam omg : ℝ → ℝ) (p : ℝ × ℝ) :
    -p.2 * (lambdaOmegaField lam omg p).1 + p.1 * (lambdaOmegaField lam omg p).2 =
      omg (Real.sqrt (p.1 ^ 2 + p.2 ^ 2)) * (p.1 ^ 2 + p.2 ^ 2) := by
  simp only [lambdaOmegaField_fst, lambdaOmegaField_snd]; ring

/-- Radial velocity of `PaperLib.Dynamics.lambdaOmegaField` at `polarCoord r θ` (`0 ≤ r`) equals
`lam r * r`. -/
theorem polarRadialVel_lambdaOmegaField {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) (lam omg : ℝ → ℝ) :
    polarRadialVel θ (lambdaOmegaField lam omg (polarCoord r θ)) = lam r * r := by
  simp only [polarRadialVel_apply, lambdaOmegaField_polarCoord hr]
  linear_combination lam r * r * Real.cos_sq_add_sin_sq θ

/-- Tangential velocity `r θ'` of `PaperLib.Dynamics.lambdaOmegaField` at `polarCoord r θ`
(`0 ≤ r`) equals `omg r * r`. -/
theorem polarAngularNum_lambdaOmegaField {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) (lam omg : ℝ → ℝ) :
    polarAngularNum θ (lambdaOmegaField lam omg (polarCoord r θ)) = omg r * r := by
  simp only [polarAngularNum_apply, lambdaOmegaField_polarCoord hr]
  linear_combination omg r * r * Real.cos_sq_add_sin_sq θ

/-- Angular velocity of `PaperLib.Dynamics.lambdaOmegaField` at `polarCoord r θ` (`0 < r`) equals
`omg r`. -/
theorem polarAngularVel_lambdaOmegaField {r : ℝ} (hr : 0 < r) (θ : ℝ) (lam omg : ℝ → ℝ) :
    polarAngularVel r θ (lambdaOmegaField lam omg (polarCoord r θ)) = omg r := by
  rw [polarAngularVel_eq_polarAngularNum_div, polarAngularNum_lambdaOmegaField hr.le,
    mul_div_cancel_right₀ _ hr.ne']

/-- Within-set polar decoupling equivalence for `lambdaOmegaField`: when `UniqueDiffWithinAt ℝ s t`
and `0 < r t`, `τ ↦ polarCoord (r τ) (θ τ)` has derivative
`lambdaOmegaField lam omg (polarCoord (r t) (θ t))` within `s` at `t` if and only if
`r' = lam (r t) * r t` and `θ' = omg (r t)`. -/
theorem hasDerivWithinAt_polarCoord_lambdaOmegaField_iff {lam omg r θ : ℝ → ℝ} {r' θ' : ℝ}
    {s : Set ℝ} {t : ℝ}
    (hs : UniqueDiffWithinAt ℝ s t) (hr : 0 < r t)
    (hr' : HasDerivWithinAt r r' s t) (hθ' : HasDerivWithinAt θ θ' s t) :
    HasDerivWithinAt (fun τ ↦ polarCoord (r τ) (θ τ))
        (lambdaOmegaField lam omg (polarCoord (r t) (θ t))) s t ↔
      r' = lam (r t) * r t ∧ θ' = omg (r t) := by
  rw [hasDerivWithinAt_polarCoord_iff hs hr' hθ' hr.ne',
    polarRadialVel_lambdaOmegaField hr.le, polarAngularVel_lambdaOmegaField hr]

/-- Pointwise polar decoupling equivalence for `lambdaOmegaField`: when `0 < r t`,
`τ ↦ polarCoord (r τ) (θ τ)` has derivative `lambdaOmegaField lam omg (polarCoord (r t) (θ t))` at
`t` if and only if `r' = lam (r t) * r t` and `θ' = omg (r t)`. -/
theorem hasDerivAt_polarCoord_lambdaOmegaField_iff {lam omg r θ : ℝ → ℝ} {r' θ' t : ℝ}
    (hr : 0 < r t) (hr' : HasDerivAt r r' t) (hθ' : HasDerivAt θ θ' t) :
    HasDerivAt (fun τ ↦ polarCoord (r τ) (θ τ))
        (lambdaOmegaField lam omg (polarCoord (r t) (θ t))) t ↔
      r' = lam (r t) * r t ∧ θ' = omg (r t) := by
  rw [← hasDerivWithinAt_univ] at hr' hθ' ⊢
  exact hasDerivWithinAt_polarCoord_lambdaOmegaField_iff uniqueDiffWithinAt_univ hr hr' hθ'

/-- Orbital derivative of the squared Euclidean norm `u₁(s)² + u₂(s)²` along a trajectory `u`
tangent to `lambdaOmegaField lam omg` at `t`. -/
theorem hasDerivAt_fst_sq_add_snd_sq_of_lambdaOmegaField
    {lam omg : ℝ → ℝ} {u : ℝ → ℝ × ℝ} {t : ℝ}
    (hu : HasDerivAt u (lambdaOmegaField lam omg (u t)) t) :
    HasDerivAt (fun s ↦ (u s).1 ^ 2 + (u s).2 ^ 2)
      (2 * lam (Real.sqrt ((u t).1 ^ 2 + (u t).2 ^ 2)) * ((u t).1 ^ 2 + (u t).2 ^ 2)) t := by
  have hu1 : HasDerivAt (fun s ↦ (u s).1) (lambdaOmegaField lam omg (u t)).1 t :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hu
  have hu2 : HasDerivAt (fun s ↦ (u s).2) (lambdaOmegaField lam omg (u t)).2 t :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hu
  have hsq1 : HasDerivAt (fun s ↦ (u s).1 ^ 2)
      (2 * (u t).1 * (lambdaOmegaField lam omg (u t)).1) t := by
    convert hu1.pow 2 using 1
    ring
  have hsq2 : HasDerivAt (fun s ↦ (u s).2 ^ 2)
      (2 * (u t).2 * (lambdaOmegaField lam omg (u t)).2) t := by
    convert hu2.pow 2 using 1
    ring
  convert hsq1.add hsq2 using 1
  linear_combination
    -2 * fst_mul_lambdaOmegaField_fst_add_snd_mul_lambdaOmegaField_snd lam omg (u t)

/-- Orbital derivative of the Euclidean radius `√(u₁(s)² + u₂(s)²)` along a trajectory `u` tangent
to `lambdaOmegaField lam omg` at `t` away from the origin (`u t ≠ 0`). -/
theorem hasDerivAt_sqrt_fst_sq_add_snd_sq_of_lambdaOmegaField
    {lam omg : ℝ → ℝ} {u : ℝ → ℝ × ℝ} {t : ℝ}
    (hu : HasDerivAt u (lambdaOmegaField lam omg (u t)) t) (hu0 : u t ≠ 0) :
    HasDerivAt (fun s ↦ Real.sqrt ((u s).1 ^ 2 + (u s).2 ^ 2))
      (lam (Real.sqrt ((u t).1 ^ 2 + (u t).2 ^ 2)) *
        Real.sqrt ((u t).1 ^ 2 + (u t).2 ^ 2)) t := by
  have hpos : 0 < (u t).1 ^ 2 + (u t).2 ^ 2 := by
    by_contra hle
    push Not at hle
    have h1 : (u t).1 = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (u t).1, sq_nonneg (u t).2])
    have h2 : (u t).2 = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (u t).1, sq_nonneg (u t).2])
    exact hu0 (Prod.ext h1 h2)
  have hsqrt_pos : 0 < Real.sqrt ((u t).1 ^ 2 + (u t).2 ^ 2) := Real.sqrt_pos.mpr hpos
  have hd := (hasDerivAt_fst_sq_add_snd_sq_of_lambdaOmegaField hu).sqrt hpos.ne'
  convert hd using 1
  set r := Real.sqrt ((u t).1 ^ 2 + (u t).2 ^ 2)
  have hr_sq : r ^ 2 = (u t).1 ^ 2 + (u t).2 ^ 2 := Real.sq_sqrt hpos.le
  rw [← hr_sq]
  field_simp [hsqrt_pos.ne']

/-- Every nonnegative zero `lam r₀ = 0` (`0 ≤ r₀`) generates a global circular integral curve
`t ↦ polarCoord r₀ (omg r₀ * t + θ₀)` of `lambdaOmegaField lam omg`. -/
theorem isIntegralCurve_polarCoord_lambdaOmegaField {lam omg : ℝ → ℝ} {r₀ : ℝ}
    (hr₀ : 0 ≤ r₀) (hlam : lam r₀ = 0) (θ₀ : ℝ) :
    IsIntegralCurve (fun t ↦ polarCoord r₀ (omg r₀ * t + θ₀))
      (fun _ ↦ lambdaOmegaField lam omg) := by
  intro t
  have hr' : HasDerivAt (fun _ : ℝ ↦ r₀) 0 t := hasDerivAt_const t r₀
  have hθ' : HasDerivAt (fun s : ℝ ↦ omg r₀ * s + θ₀) (omg r₀) t := by
    simpa only [mul_one] using ((hasDerivAt_id' t).const_mul (omg r₀)).add_const θ₀
  rw [hasDerivAt_polarCoord_iff_polarAngularNum hr' hθ']
  rw [polarRadialVel_lambdaOmegaField hr₀, polarAngularNum_lambdaOmegaField hr₀, hlam, zero_mul,
    mul_comm]
  exact ⟨rfl, rfl⟩

/-- For any nonzero angular frequency `ω₀ ≠ 0`, the uniform circular motion
`t ↦ polarCoord r₀ (ω₀ * t + θ₀)` is periodic of period `2 * π / |ω₀|`. -/
theorem periodic_polarCoord_mul_add (r₀ : ℝ) {ω₀ : ℝ} (hω₀ : ω₀ ≠ 0) (θ₀ : ℝ) :
    Function.Periodic (fun t ↦ polarCoord r₀ (ω₀ * t + θ₀)) (2 * Real.pi / |ω₀|) := by
  intro t
  dsimp only
  rcases lt_or_gt_of_ne hω₀ with hneg | hpos
  · have habs : |ω₀| = -ω₀ := abs_of_neg hneg
    have hshift : ω₀ * (t + 2 * Real.pi / |ω₀|) + θ₀ = (ω₀ * t + θ₀) - 2 * Real.pi := by
      rw [habs]
      field_simp [hω₀]
      ring
    rw [hshift, ← polarCoord_add_two_pi r₀ (ω₀ * t + θ₀ - 2 * Real.pi), sub_add_cancel]
  · have habs : |ω₀| = ω₀ := abs_of_pos hpos
    have hshift : ω₀ * (t + 2 * Real.pi / |ω₀|) + θ₀ = (ω₀ * t + θ₀) + 2 * Real.pi := by
      rw [habs]
      field_simp [hω₀]
      ring
    rw [hshift, polarCoord_add_two_pi]

/-- Half-period antiphase separation: when `r₀ ≠ 0` and `ω₀ ≠ 0`, the circular trajectory
`t ↦ polarCoord r₀ (ω₀ * t + θ₀)` takes distinct values at `t = π / ω₀` and `t = 0`. -/
theorem polarCoord_mul_div_pi_ne {r₀ ω₀ : ℝ} (hr₀ : r₀ ≠ 0) (hω₀ : ω₀ ≠ 0) (θ₀ : ℝ) :
    polarCoord r₀ (ω₀ * (Real.pi / ω₀) + θ₀) ≠ polarCoord r₀ (ω₀ * 0 + θ₀) := by
  have h1 : ω₀ * (Real.pi / ω₀) + θ₀ = θ₀ + Real.pi := by
    rw [mul_div_cancel₀ _ hω₀, add_comm]
  rw [h1, mul_zero, zero_add, polarCoord_add_pi]
  intro heq
  have hzero : polarCoord r₀ θ₀ = 0 := by
    ext
    · have hf := congrArg Prod.fst heq
      simp only [Prod.fst_neg, Prod.fst_zero] at hf ⊢
      linarith
    · have hs := congrArg Prod.snd heq
      simp only [Prod.snd_neg, Prod.snd_zero] at hs ⊢
      linarith
  exact hr₀ (polarCoord_eq_zero_iff.mp hzero)

/-- Non-constancy of a circular limit-cycle trajectory: when `r₀ ≠ 0` and `ω₀ ≠ 0`,
`t ↦ polarCoord r₀ (ω₀ * t + θ₀)` is not equal to any constant function. -/
theorem polarCoord_mul_add_ne_const {r₀ ω₀ : ℝ} (hr₀ : r₀ ≠ 0) (hω₀ : ω₀ ≠ 0)
    (θ₀ : ℝ) (c : ℝ × ℝ) :
    (fun t ↦ polarCoord r₀ (ω₀ * t + θ₀)) ≠ Function.const ℝ c := by
  intro hc
  have h0 := congrFun hc 0
  have hpi := congrFun hc (Real.pi / ω₀)
  exact polarCoord_mul_div_pi_ne hr₀ hω₀ θ₀ (hpi.trans h0.symm)

/-- Minimal-period property of uniform circular motion: when `r₀ ≠ 0` and `ω₀ ≠ 0`, no positive
number `p < 2 * π / |ω₀|` is a period of `t ↦ polarCoord r₀ (ω₀ * t + θ₀)`. -/
theorem not_periodic_polarCoord_mul_add_of_lt {r₀ ω₀ p : ℝ} (hr₀ : r₀ ≠ 0) (hω₀ : ω₀ ≠ 0)
    (θ₀ : ℝ) (hp0 : 0 < p) (hp : p < 2 * Real.pi / |ω₀|) :
    ¬ Function.Periodic (fun t ↦ polarCoord r₀ (ω₀ * t + θ₀)) p := by
  intro hper
  have habs_pos : 0 < |ω₀| := abs_pos.mpr hω₀
  have heval : polarCoord r₀ (ω₀ * (-θ₀ / ω₀ + p) + θ₀) =
      polarCoord r₀ (ω₀ * (-θ₀ / ω₀) + θ₀) := hper (-θ₀ / ω₀)
  have hbase : ω₀ * (-θ₀ / ω₀) + θ₀ = 0 := by
    field_simp [hω₀]
    ring
  have hstep : ω₀ * (-θ₀ / ω₀ + p) + θ₀ = ω₀ * p := by
    field_simp [hω₀]
    ring
  rw [hbase, hstep, polarCoord_zero_right] at heval
  have hcos1 : Real.cos (ω₀ * p) = 1 :=
    mul_left_cancel₀ hr₀ (by simpa only [polarCoord_fst, mul_one] using congrArg Prod.fst heval)
  have hcos_abs : Real.cos (|ω₀| * p) = 1 := by
    rw [← abs_of_pos hp0, ← abs_mul, Real.cos_abs, hcos1]
  have hhalf_pos : 0 < |ω₀| * p / 2 := by positivity
  have hhalf_lt : |ω₀| * p / 2 < Real.pi := by
    have hlt : |ω₀| * p < 2 * Real.pi := (lt_div_iff₀' habs_pos).mp hp
    linarith
  have hsin_pos : 0 < Real.sin (|ω₀| * p / 2) := Real.sin_pos_of_pos_of_lt_pi hhalf_pos hhalf_lt
  have htwo : Real.cos (|ω₀| * p) = 1 - 2 * Real.sin (|ω₀| * p / 2) ^ 2 := by
    have harg : |ω₀| * p = 2 * (|ω₀| * p / 2) := by ring
    nth_rw 1 [harg]
    rw [Real.cos_two_mul', Real.cos_sq']
    ring
  nlinarith [sq_pos_of_pos hsin_pos]

/-- Supercritical planar Stuart--Landau vector field `lambdaOmegaField (fun r ↦ γ - r ^ 2) 1`,
corresponding in Cartesian coordinates to
`x' = (γ - (x² + y²)) x - y`, `y' = x + (γ - (x² + y²)) y`. -/
@[expose] noncomputable def stuartLandauField (γ : ℝ) : ℝ × ℝ → ℝ × ℝ :=
  lambdaOmegaField (fun r ↦ γ - r ^ 2) (fun _ ↦ 1)

/-- Explicit equational unfolding of `PaperLib.Dynamics.stuartLandauField`. -/
theorem stuartLandauField_def (γ : ℝ) :
    stuartLandauField γ = lambdaOmegaField (fun r ↦ γ - r ^ 2) (fun _ ↦ 1) := rfl

@[simp, grind =]
theorem stuartLandauField_fst (γ : ℝ) (p : ℝ × ℝ) :
    (stuartLandauField γ p).1 = (γ - (p.1 ^ 2 + p.2 ^ 2)) * p.1 - p.2 := by
  simp [stuartLandauField, Real.sq_sqrt (by positivity : 0 ≤ p.1 ^ 2 + p.2 ^ 2)]

@[simp, grind =]
theorem stuartLandauField_snd (γ : ℝ) (p : ℝ × ℝ) :
    (stuartLandauField γ p).2 = p.1 + (γ - (p.1 ^ 2 + p.2 ^ 2)) * p.2 := by
  simp [stuartLandauField, Real.sq_sqrt (by positivity : 0 ≤ p.1 ^ 2 + p.2 ^ 2)]

/-- `PaperLib.Dynamics.stuartLandauField` vanishes at the origin. -/
@[simp] theorem stuartLandauField_zero (γ : ℝ) : stuartLandauField γ 0 = 0 := by
  simp [stuartLandauField]

/-- Polar radial velocity of `PaperLib.Dynamics.stuartLandauField` at `polarCoord r θ` (`0 ≤ r`)
equals `(γ - r ^ 2) * r`. -/
theorem polarRadialVel_stuartLandauField (γ : ℝ) {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) :
    polarRadialVel θ (stuartLandauField γ (polarCoord r θ)) = (γ - r ^ 2) * r :=
  polarRadialVel_lambdaOmegaField hr θ (fun s ↦ γ - s ^ 2) (fun _ ↦ 1)

/-- Polar angular velocity of `PaperLib.Dynamics.stuartLandauField` at `polarCoord r θ` (`0 < r`)
equals `1`. -/
theorem polarAngularVel_stuartLandauField (γ : ℝ) {r : ℝ} (hr : 0 < r) (θ : ℝ) :
    polarAngularVel r θ (stuartLandauField γ (polarCoord r θ)) = 1 :=
  polarAngularVel_lambdaOmegaField hr θ (fun s ↦ γ - s ^ 2) (fun _ ↦ 1)

/-- For `0 < γ` and `0 < r`, the Stuart--Landau radial growth rate `(γ - r ^ 2) * r` vanishes if
and only if `r = √γ`. -/
theorem sub_sq_mul_eq_zero_iff_eq_sqrt {γ r : ℝ} (hγ : 0 < γ) (hr : 0 < r) :
    (γ - r ^ 2) * r = 0 ↔ r = Real.sqrt γ := by
  rw [mul_eq_zero, or_iff_left hr.ne', sub_eq_zero]
  exact ⟨fun hsq ↦ by rw [hsq, Real.sqrt_sq hr.le], fun h ↦ by rw [h, Real.sq_sqrt hγ.le]⟩

/-- Away from the origin (`0 < r`), the radial velocity of `stuartLandauField γ` (`0 < γ`) vanishes
if and only if `r = √γ`. -/
theorem polarRadialVel_stuartLandauField_eq_zero_iff {γ r : ℝ} (hγ : 0 < γ) (hr : 0 < r) (θ : ℝ) :
    polarRadialVel θ (stuartLandauField γ (polarCoord r θ)) = 0 ↔ r = Real.sqrt γ := by
  rw [polarRadialVel_stuartLandauField γ hr.le θ]; exact sub_sq_mul_eq_zero_iff_eq_sqrt hγ hr

/-- For `0 < γ`, `r = √γ` is the unique positive root of `(γ - r ^ 2) * r = 0`. -/
theorem existsUnique_pos_sub_sq_mul_eq_zero {γ : ℝ} (hγ : 0 < γ) :
    ∃! r : ℝ, 0 < r ∧ (γ - r ^ 2) * r = 0 := by
  refine ⟨Real.sqrt γ, ⟨Real.sqrt_pos.mpr hγ, ?_⟩, fun r ⟨hr, hzero⟩ ↦
    (sub_sq_mul_eq_zero_iff_eq_sqrt hγ hr).mp hzero⟩
  rw [Real.sq_sqrt hγ.le, sub_self, zero_mul]

/-- For `0 ≤ γ`, the circle of radius `√γ` traversed at unit angular speed `t ↦ t + θ₀` is a
global integral curve of `stuartLandauField γ`. -/
theorem isIntegralCurve_polarCoord_stuartLandauField {γ : ℝ} (hγ : 0 ≤ γ) (θ₀ : ℝ) :
    IsIntegralCurve (fun t ↦ polarCoord (Real.sqrt γ) (t + θ₀))
      (fun _ ↦ stuartLandauField γ) := by
  rw [stuartLandauField_def]
  have hlam : (fun r ↦ γ - r ^ 2) (Real.sqrt γ) = 0 := by
    simp [Real.sq_sqrt hγ]
  simpa only [one_mul] using
    isIntegralCurve_polarCoord_lambdaOmegaField (lam := fun r ↦ γ - r ^ 2) (omg := fun _ ↦ 1)
      (Real.sqrt_nonneg γ) hlam θ₀

/-- Explicit forward radial solution
`r(t) = √(γ / (1 + ((γ - r₀²) / r₀²) exp(-2 γ t)))` of the Stuart--Landau radial Bernoullian ODE
`r' = (γ - r²) r`. -/
@[expose] noncomputable def stuartLandauRadius (γ r₀ t : ℝ) : ℝ :=
  Real.sqrt (γ / (1 + ((γ - r₀ ^ 2) / r₀ ^ 2) * Real.exp (-2 * γ * t)))

/-- Explicit equational unfolding of `PaperLib.Dynamics.stuartLandauRadius`. -/
theorem stuartLandauRadius_def (γ r₀ t : ℝ) :
    stuartLandauRadius γ r₀ t =
      Real.sqrt (γ / (1 + ((γ - r₀ ^ 2) / r₀ ^ 2) * Real.exp (-2 * γ * t))) := rfl

/-- Explicit forward planar trajectory `t ↦ polarCoord (stuartLandauRadius γ r₀ t) (t + θ₀)` of
the Stuart--Landau system starting at `polarCoord r₀ θ₀`. -/
@[expose] noncomputable def stuartLandauSol (γ r₀ θ₀ t : ℝ) : ℝ × ℝ :=
  polarCoord (stuartLandauRadius γ r₀ t) (t + θ₀)

/-- Explicit equational unfolding of `PaperLib.Dynamics.stuartLandauSol`. -/
theorem stuartLandauSol_def (γ r₀ θ₀ t : ℝ) :
    stuartLandauSol γ r₀ θ₀ t = polarCoord (stuartLandauRadius γ r₀ t) (t + θ₀) := rfl

/-- For `0 < γ`, `0 < r₀`, and forward time `0 ≤ t`, the Bernoulli denominator
`1 + ((γ - r₀²) / r₀²) exp(-2 γ t)` is strictly positive. -/
theorem stuartLandauDenom_pos {γ r₀ t : ℝ} (hγ : 0 < γ) (hr₀ : 0 < r₀) (ht : 0 ≤ t) :
    0 < 1 + ((γ - r₀ ^ 2) / r₀ ^ 2) * Real.exp (-2 * γ * t) := by
  have hr0_sq : 0 < r₀ ^ 2 := sq_pos_of_pos hr₀
  have hexp_pos : 0 < Real.exp (-2 * γ * t) := Real.exp_pos _
  have hexp_le : Real.exp (-2 * γ * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hrew : 1 + ((γ - r₀ ^ 2) / r₀ ^ 2) * Real.exp (-2 * γ * t) =
      ((1 - Real.exp (-2 * γ * t)) * r₀ ^ 2 + γ * Real.exp (-2 * γ * t)) / r₀ ^ 2 := by
    field_simp [hr0_sq.ne']; ring
  rw [hrew]
  refine div_pos ?_ hr0_sq
  have hnonneg : 0 ≤ (1 - Real.exp (-2 * γ * t)) * r₀ ^ 2 :=
    mul_nonneg (sub_nonneg.mpr hexp_le) hr0_sq.le
  linarith [mul_pos hγ hexp_pos]

/-- For `0 < γ`, `0 < r₀`, and `0 ≤ t`, `stuartLandauRadius γ r₀ t` is strictly positive. -/
theorem stuartLandauRadius_pos {γ r₀ t : ℝ} (hγ : 0 < γ) (hr₀ : 0 < r₀) (ht : 0 ≤ t) :
    0 < stuartLandauRadius γ r₀ t :=
  Real.sqrt_pos.mpr (div_pos hγ (stuartLandauDenom_pos hγ hr₀ ht))

/-- Squared Stuart--Landau radius for `0 < γ`, `0 < r₀`, and `0 ≤ t`. -/
theorem sq_stuartLandauRadius {γ r₀ t : ℝ} (hγ : 0 < γ) (hr₀ : 0 < r₀) (ht : 0 ≤ t) :
    stuartLandauRadius γ r₀ t ^ 2 =
      γ / (1 + ((γ - r₀ ^ 2) / r₀ ^ 2) * Real.exp (-2 * γ * t)) :=
  Real.sq_sqrt (div_pos hγ (stuartLandauDenom_pos hγ hr₀ ht)).le

/-- Initial value of `PaperLib.Dynamics.stuartLandauRadius`: at `t = 0`,
`stuartLandauRadius γ r₀ 0 = r₀` for `0 < γ` and `0 < r₀`. -/
theorem stuartLandauRadius_zero {γ r₀ : ℝ} (hγ : 0 < γ) (hr₀ : 0 < r₀) :
    stuartLandauRadius γ r₀ 0 = r₀ := by
  have hr0_sq : r₀ ^ 2 ≠ 0 := (sq_pos_of_pos hr₀).ne'
  rw [stuartLandauRadius_def, mul_zero, Real.exp_zero, mul_one]
  have hfrac : γ / (1 + (γ - r₀ ^ 2) / r₀ ^ 2) = r₀ ^ 2 := by
    field_simp [hγ.ne', hr0_sq]
    ring
  rw [hfrac, Real.sqrt_sq hr₀.le]

/-- Initial condition of `PaperLib.Dynamics.stuartLandauSol`: for `0 < γ` and `0 < r₀`,
`stuartLandauSol γ r₀ θ₀ 0 = polarCoord r₀ θ₀`. -/
theorem stuartLandauSol_zero {γ r₀ : ℝ} (hγ : 0 < γ) (hr₀ : 0 < r₀) (θ₀ : ℝ) :
    stuartLandauSol γ r₀ θ₀ 0 = polarCoord r₀ θ₀ := by
  rw [stuartLandauSol_def, stuartLandauRadius_zero hγ hr₀, zero_add]

/-- Forward radial ODE satisfaction: for `0 < γ`, `0 < r₀`, and `0 ≤ t`,
`r(s) = stuartLandauRadius γ r₀ s` satisfies `r'(t) = (γ - r(t) ^ 2) * r(t)`. -/
theorem hasDerivAt_stuartLandauRadius {γ r₀ t : ℝ}
    (hγ : 0 < γ) (hr₀ : 0 < r₀) (ht : 0 ≤ t) :
    HasDerivAt (stuartLandauRadius γ r₀)
      ((γ - stuartLandauRadius γ r₀ t ^ 2) * stuartLandauRadius γ r₀ t) t := by
  set c := (γ - r₀ ^ 2) / r₀ ^ 2
  set D : ℝ → ℝ := fun s ↦ 1 + c * Real.exp (-2 * γ * s)
  have hDt_pos : 0 < D t := stuartLandauDenom_pos hγ hr₀ ht
  have hexp : HasDerivAt (fun s ↦ Real.exp (-2 * γ * s))
      (Real.exp (-2 * γ * t) * (-2 * γ)) t := by
    have hlin : HasDerivAt (fun s : ℝ ↦ -2 * γ * s) (-2 * γ) t := by
      simpa only [mul_one] using (hasDerivAt_id' t).const_mul (-2 * γ)
    exact (Real.hasDerivAt_exp (-2 * γ * t)).comp t hlin
  have hD' : HasDerivAt D (-2 * γ * (D t - 1)) t := by
    have hmul : HasDerivAt (fun s ↦ c * Real.exp (-2 * γ * s))
        (c * (Real.exp (-2 * γ * t) * (-2 * γ))) t := hexp.const_mul c
    convert hmul.const_add 1 using 1
    simp only [D]
    ring
  have hquot : HasDerivAt (fun s ↦ γ / D s)
      ((0 * D t - γ * (-2 * γ * (D t - 1))) / D t ^ 2) t :=
    (hasDerivAt_const t γ).fun_div hD' hDt_pos.ne'
  have hquot_pos : 0 < γ / D t := div_pos hγ hDt_pos
  have hsqrt := hquot.sqrt hquot_pos.ne'
  change HasDerivAt (fun s ↦ Real.sqrt (γ / D s)) _ t
  convert hsqrt using 1
  have hr_pos : 0 < stuartLandauRadius γ r₀ t := stuartLandauRadius_pos hγ hr₀ ht
  have hr_sq : stuartLandauRadius γ r₀ t ^ 2 = γ / D t := sq_stuartLandauRadius hγ hr₀ ht
  have hsqrt_eq : Real.sqrt (γ / D t) = stuartLandauRadius γ r₀ t := rfl
  rw [hsqrt_eq]
  field_simp [hDt_pos.ne', hr_pos.ne']
  rw [hr_sq]
  field_simp [hDt_pos.ne']
  ring

/-- Forward planar ODE satisfaction: for `0 < γ`, `0 < r₀`, and `0 ≤ t`,
`stuartLandauSol γ r₀ θ₀` has derivative `stuartLandauField γ (stuartLandauSol γ r₀ θ₀ t)` at
`t`. -/
theorem hasDerivAt_stuartLandauSol {γ r₀ : ℝ} (hγ : 0 < γ) (hr₀ : 0 < r₀) (θ₀ : ℝ)
    {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (stuartLandauSol γ r₀ θ₀)
      (stuartLandauField γ (stuartLandauSol γ r₀ θ₀ t)) t := by
  have hr' := hasDerivAt_stuartLandauRadius hγ hr₀ ht
  have hθ' : HasDerivAt (fun s : ℝ ↦ s + θ₀) 1 t := (hasDerivAt_id t).add_const θ₀
  have hr_pos : 0 < stuartLandauRadius γ r₀ t := stuartLandauRadius_pos hγ hr₀ ht
  rw [stuartLandauSol_def]
  refine (hasDerivAt_polarCoord_iff hr' hθ' hr_pos.ne').mpr ?_
  exact ⟨(polarRadialVel_stuartLandauField γ hr_pos.le (t + θ₀)).symm,
    (polarAngularVel_stuartLandauField γ hr_pos (t + θ₀)).symm⟩

/-- For `0 < γ` and `0 < r₀`, `stuartLandauSol γ r₀ θ₀` is an integral curve of
`stuartLandauField γ` on `[0, ∞)`. -/
theorem isIntegralCurveOn_stuartLandauSol {γ r₀ : ℝ} (hγ : 0 < γ) (hr₀ : 0 < r₀) (θ₀ : ℝ) :
    IsIntegralCurveOn (stuartLandauSol γ r₀ θ₀) (fun _ ↦ stuartLandauField γ) (Ici 0) :=
  fun _ ht ↦ (hasDerivAt_stuartLandauSol hγ hr₀ θ₀ ht).hasDerivWithinAt

/-- Global forward radial attraction: for `0 < γ`, `stuartLandauRadius γ r₀ t` converges to `√γ`
as `t → +∞`. -/
theorem tendsto_stuartLandauRadius_atTop {γ : ℝ} (hγ : 0 < γ) (r₀ : ℝ) :
    Tendsto (stuartLandauRadius γ r₀) atTop (𝓝 (Real.sqrt γ)) := by
  have hneg : -2 * γ < 0 := by linarith
  have hlin : Tendsto (fun t : ℝ ↦ -2 * γ * t) atTop atBot :=
    Filter.tendsto_id.const_mul_atTop_of_neg hneg
  have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-2 * γ * t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp hlin
  have hmul :
      Tendsto (fun t : ℝ ↦ ((γ - r₀ ^ 2) / r₀ ^ 2) * Real.exp (-2 * γ * t)) atTop (𝓝 0) := by
    simpa only [mul_zero] using hexp.const_mul ((γ - r₀ ^ 2) / r₀ ^ 2)
  have hden :
      Tendsto (fun t : ℝ ↦ 1 + ((γ - r₀ ^ 2) / r₀ ^ 2) * Real.exp (-2 * γ * t)) atTop (𝓝 1) := by
    simpa only [add_zero] using hmul.const_add 1
  have hdiv :
      Tendsto (fun t : ℝ ↦ γ / (1 + ((γ - r₀ ^ 2) / r₀ ^ 2) * Real.exp (-2 * γ * t)))
        atTop (𝓝 γ) := by
    simpa only [Pi.div_def, div_one] using tendsto_const_nhds.div hden one_ne_zero
  exact Real.continuous_sqrt.continuousAt.tendsto.comp hdiv

/-! ### 3. Harmonic phase averages and fourth-harmonic symmetry -/

private lemma periodic_sin_int_mul (k : ℤ) :
    Function.Periodic (fun θ : ℝ ↦ Real.sin ((k : ℝ) * θ)) (2 * Real.pi) := by
  intro θ
  dsimp only
  have harg : (k : ℝ) * (θ + 2 * Real.pi) = (k : ℝ) * θ + k * (2 * Real.pi) := by ring
  rw [harg, Real.sin_add_int_mul_two_pi]

private lemma periodic_cos_int_mul (k : ℤ) :
    Function.Periodic (fun θ : ℝ ↦ Real.cos ((k : ℝ) * θ)) (2 * Real.pi) := by
  intro θ
  dsimp only
  have harg : (k : ℝ) * (θ + 2 * Real.pi) = (k : ℝ) * θ + k * (2 * Real.pi) := by ring
  rw [harg, Real.cos_add_int_mul_two_pi]

/-- For every nonzero integer harmonic `k ≠ 0`, the phase average of `θ ↦ sin (k θ)` over
`[0, 2π]` vanishes. -/
theorem phaseAverage_sin_int_mul {k : ℤ} (hk : k ≠ 0) :
    phaseAverage (fun θ ↦ Real.sin ((k : ℝ) * θ)) = 0 := by
  have hk' : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk
  have hshift := (periodic_sin_int_mul k).phaseAverage_add_right (Real.pi / (k : ℝ))
  have hfun :
      (fun θ : ℝ ↦ Real.sin ((k : ℝ) * (θ + Real.pi / (k : ℝ)))) =
        fun θ : ℝ ↦ (-1 : ℝ) * Real.sin ((k : ℝ) * θ) := by
    funext θ
    have harg : (k : ℝ) * (θ + Real.pi / (k : ℝ)) = (k : ℝ) * θ + Real.pi := by
      field_simp [hk']
    rw [harg, Real.sin_add_pi, neg_one_mul]
  rw [hfun, phaseAverage_smul] at hshift
  linarith

/-- For every nonzero integer harmonic `k ≠ 0`, the phase average of `θ ↦ cos (k θ)` over
`[0, 2π]` vanishes. -/
theorem phaseAverage_cos_int_mul {k : ℤ} (hk : k ≠ 0) :
    phaseAverage (fun θ ↦ Real.cos ((k : ℝ) * θ)) = 0 := by
  have hk' : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk
  have hshift := (periodic_cos_int_mul k).phaseAverage_add_right (Real.pi / (k : ℝ))
  have hfun :
      (fun θ : ℝ ↦ Real.cos ((k : ℝ) * (θ + Real.pi / (k : ℝ)))) =
        fun θ : ℝ ↦ (-1 : ℝ) * Real.cos ((k : ℝ) * θ) := by
    funext θ
    have harg : (k : ℝ) * (θ + Real.pi / (k : ℝ)) = (k : ℝ) * θ + Real.pi := by
      field_simp [hk']
    rw [harg, Real.cos_add_pi, neg_one_mul]
  rw [hfun, phaseAverage_smul] at hshift
  linarith

/-- For every nonzero integer harmonic `k ≠ 0`, the phase average of `θ ↦ cos (k θ) ^ 2` over
`[0, 2π]` equals `1 / 2`. -/
theorem phaseAverage_sq_cos_int_mul {k : ℤ} (hk : k ≠ 0) :
    phaseAverage (fun θ ↦ Real.cos ((k : ℝ) * θ) ^ 2) = 1 / 2 := by
  have hfun :
      (fun θ : ℝ ↦ Real.cos ((k : ℝ) * θ) ^ 2) =
        fun θ : ℝ ↦ (1 / 2 : ℝ) + (1 / 2 : ℝ) * Real.cos (((2 * k : ℤ) : ℝ) * θ) := by
    funext θ
    push_cast
    have h2 : (2 : ℝ) * (k : ℝ) * θ = 2 * ((k : ℝ) * θ) := by ring
    rw [h2, Real.cos_two_mul]
    ring
  have h2k : (2 * k : ℤ) ≠ 0 := mul_ne_zero two_ne_zero hk
  have hint_const : IntervalIntegrable (fun _ : ℝ ↦ (1 / 2 : ℝ)) volume 0 (2 * Real.pi) :=
    continuous_const.intervalIntegrable _ _
  have hint_cos :
      IntervalIntegrable (fun θ : ℝ ↦ (1 / 2 : ℝ) * Real.cos (((2 * k : ℤ) : ℝ) * θ))
        volume 0 (2 * Real.pi) :=
    (continuous_const.mul (Real.continuous_cos.comp
      (continuous_const.mul continuous_id))).intervalIntegrable _ _
  rw [hfun, phaseAverage_add hint_const hint_cos, phaseAverage_const, phaseAverage_smul,
    phaseAverage_cos_int_mul h2k, mul_zero, add_zero]

/-- For every nonzero integer harmonic `k ≠ 0`, the phase average of `θ ↦ sin (k θ) ^ 2` over
`[0, 2π]` equals `1 / 2`. -/
theorem phaseAverage_sq_sin_int_mul {k : ℤ} (hk : k ≠ 0) :
    phaseAverage (fun θ ↦ Real.sin ((k : ℝ) * θ) ^ 2) = 1 / 2 := by
  have hfun :
      (fun θ : ℝ ↦ Real.sin ((k : ℝ) * θ) ^ 2) =
        fun θ : ℝ ↦ (1 : ℝ) - Real.cos ((k : ℝ) * θ) ^ 2 := by
    funext θ
    exact Real.sin_sq ((k : ℝ) * θ)
  have hint_one : IntervalIntegrable (fun _ : ℝ ↦ (1 : ℝ)) volume 0 (2 * Real.pi) :=
    continuous_const.intervalIntegrable _ _
  have hint_cos :
      IntervalIntegrable (fun θ : ℝ ↦ Real.cos ((k : ℝ) * θ) ^ 2) volume 0 (2 * Real.pi) :=
    ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).pow 2).intervalIntegrable _ _
  rw [hfun, phaseAverage_sub hint_one hint_cos, phaseAverage_const, phaseAverage_sq_cos_int_mul hk]
  norm_num

/-- For every integer `k ∈ ℤ`, the phase average of `θ ↦ sin (k θ) cos (k θ)` over `[0, 2π]`
vanishes. -/
theorem phaseAverage_sin_mul_cos_int_mul (k : ℤ) :
    phaseAverage (fun θ ↦ Real.sin ((k : ℝ) * θ) * Real.cos ((k : ℝ) * θ)) = 0 := by
  by_cases hk : k = 0
  · subst hk
    have hzero :
        (fun θ : ℝ ↦ Real.sin (((0 : ℤ) : ℝ) * θ) * Real.cos (((0 : ℤ) : ℝ) * θ)) =
          fun _ ↦ 0 := by
      funext θ
      simp
    rw [hzero, phaseAverage_zero]
  · have hfun :
        (fun θ : ℝ ↦ Real.sin ((k : ℝ) * θ) * Real.cos ((k : ℝ) * θ)) =
          fun θ : ℝ ↦ (1 / 2 : ℝ) * Real.sin (((2 * k : ℤ) : ℝ) * θ) := by
      funext θ
      push_cast
      have h2 : (2 : ℝ) * (k : ℝ) * θ = 2 * ((k : ℝ) * θ) := by ring
      rw [h2, Real.sin_two_mul]
      ring
    rw [hfun, phaseAverage_smul, phaseAverage_sin_int_mul (mul_ne_zero two_ne_zero hk), mul_zero]

/-- The phase average of `θ ↦ cos θ ^ 2 * sin θ ^ 2` over `[0, 2π]` equals `1 / 8`. -/
theorem phaseAverage_sq_cos_mul_sq_sin :
    phaseAverage (fun θ ↦ Real.cos θ ^ 2 * Real.sin θ ^ 2) = 1 / 8 := by
  have hfun : (fun θ : ℝ ↦ Real.cos θ ^ 2 * Real.sin θ ^ 2) =
      fun θ : ℝ ↦ (1 / 4 : ℝ) * Real.sin (((2 : ℤ) : ℝ) * θ) ^ 2 := by
    funext θ; push_cast; rw [Real.sin_two_mul]; ring
  rw [hfun, phaseAverage_smul, phaseAverage_sq_sin_int_mul (by decide : (2 : ℤ) ≠ 0)]
  norm_num

/-- Fourth-harmonic phase observable `c + a sin (4 θ) + b cos (4 θ)` arising in planar quartic
radial perturbations of circular limit cycles. -/
@[expose] noncomputable def quadHarmonic (c a b θ : ℝ) : ℝ :=
  c + a * Real.sin (4 * θ) + b * Real.cos (4 * θ)

/-- Explicit equational unfolding of `PaperLib.Dynamics.quadHarmonic`. -/
theorem quadHarmonic_def (c a b θ : ℝ) :
    quadHarmonic c a b θ = c + a * Real.sin (4 * θ) + b * Real.cos (4 * θ) := rfl

/-- Pointwise evaluation of `PaperLib.Dynamics.quadHarmonic`. -/
@[grind =]
theorem quadHarmonic_apply (c a b θ : ℝ) :
    quadHarmonic c a b θ = c + a * Real.sin (4 * θ) + b * Real.cos (4 * θ) := rfl

/-- Quarter-turn antiphase identity: shifting `θ` by `π / 4` flips the signs of both oscillatory
terms in `PaperLib.Dynamics.quadHarmonic`. -/
theorem quadHarmonic_add_pi_div_four (c a b θ : ℝ) :
    quadHarmonic c a b (θ + Real.pi / 4) = c - a * Real.sin (4 * θ) - b * Real.cos (4 * θ) := by
  simp only [quadHarmonic_apply]
  have harg : 4 * (θ + Real.pi / 4) = 4 * θ + Real.pi := by ring
  rw [harg, Real.sin_add_pi, Real.cos_add_pi]; ring

/-- Pairwise cancellation of quarter-turn translates:
`quadHarmonic c a b θ + quadHarmonic c a b (θ + π / 4) = 2 * c`. -/
theorem quadHarmonic_add_self_add_pi_div_four (c a b θ : ℝ) :
    quadHarmonic c a b θ + quadHarmonic c a b (θ + Real.pi / 4) = 2 * c := by
  rw [quadHarmonic_add_pi_div_four, quadHarmonic_apply]; ring

/-- The phase average of `quadHarmonic c a b` over `[0, 2π]` equals its mean level `c`. -/
theorem phaseAverage_quadHarmonic (c a b : ℝ) : phaseAverage (quadHarmonic c a b) = c := by
  have hfun : quadHarmonic c a b = fun θ : ℝ ↦
      (c + a * Real.sin (((4 : ℤ) : ℝ) * θ)) + b * Real.cos (((4 : ℤ) : ℝ) * θ) := by
    funext θ; simp [quadHarmonic]
  have hint_c : IntervalIntegrable (fun _ : ℝ ↦ c) volume 0 (2 * Real.pi) :=
    continuous_const.intervalIntegrable _ _
  have hint_sin :
      IntervalIntegrable (fun θ : ℝ ↦ a * Real.sin (((4 : ℤ) : ℝ) * θ)) volume 0 (2 * Real.pi) :=
    (continuous_const.mul (Real.continuous_sin.comp
      (continuous_const.mul continuous_id))).intervalIntegrable _ _
  have hint_cos :
      IntervalIntegrable (fun θ : ℝ ↦ b * Real.cos (((4 : ℤ) : ℝ) * θ)) volume 0 (2 * Real.pi) :=
    (continuous_const.mul (Real.continuous_cos.comp
      (continuous_const.mul continuous_id))).intervalIntegrable _ _
  have h4 : (4 : ℤ) ≠ 0 := by decide
  rw [hfun, phaseAverage_add (hint_c.add hint_sin) hint_cos, phaseAverage_add hint_c hint_sin,
    phaseAverage_const, phaseAverage_smul, phaseAverage_smul, phaseAverage_sin_int_mul h4,
    phaseAverage_cos_int_mul h4]
  ring

/-- Quarter-turn periodicity: `quadHarmonic c a b` is periodic with period `π / 2`. -/
theorem periodic_quadHarmonic (c a b : ℝ) : Function.Periodic (quadHarmonic c a b) (Real.pi / 2) :=
  fun θ ↦ by
    simp only [quadHarmonic_apply]
    have harg : 4 * (θ + Real.pi / 2) = 4 * θ + 2 * Real.pi := by ring
    rw [harg, Real.sin_add_two_pi, Real.cos_add_two_pi]

/-- Minimal period `π / 2` of `quadHarmonic c a b`: whenever `a ≠ 0 ∨ b ≠ 0`, no `p ∈ (0, π / 2)`
is a period of `quadHarmonic c a b`. -/
theorem not_periodic_quadHarmonic_of_lt {c a b p : ℝ} (hab : a ≠ 0 ∨ b ≠ 0)
    (hp0 : 0 < p) (hp : p < Real.pi / 2) :
    ¬ Function.Periodic (quadHarmonic c a b) p := by
  intro hper
  have h0 := hper 0
  simp only [quadHarmonic_apply, zero_add, mul_zero, Real.sin_zero, Real.cos_zero, mul_one] at h0
  have hpi8 := hper (Real.pi / 8)
  have harg1 : 4 * (Real.pi / 8 + p) = 4 * p + Real.pi / 2 := by ring
  have harg2 : 4 * (Real.pi / 8) = Real.pi / 2 := by ring
  rw [quadHarmonic_apply, quadHarmonic_apply, harg1, harg2, Real.sin_add_pi_div_two,
    Real.cos_add_pi_div_two, Real.sin_pi_div_two, Real.cos_pi_div_two] at hpi8
  have hcomb : (a ^ 2 + b ^ 2) * Real.cos (4 * p) = a ^ 2 + b ^ 2 := by
    linear_combination b * h0 + a * hpi8
  have hab_pos : 0 < a ^ 2 + b ^ 2 := by
    rcases hab with ha | hb
    · linarith [sq_pos_of_ne_zero ha, sq_nonneg b]
    · linarith [sq_nonneg a, sq_pos_of_ne_zero hb]
  have hcos1 : Real.cos (4 * p) = 1 :=
    mul_left_cancel₀ hab_pos.ne' (by simpa only [mul_one] using hcomb)
  have hsin_pos : 0 < Real.sin (2 * p) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have htwo : Real.cos (4 * p) = 1 - 2 * Real.sin (2 * p) ^ 2 := by
    have h4 : 4 * p = 2 * (2 * p) := by ring
    rw [h4, Real.cos_two_mul', Real.cos_sq']
    ring
  nlinarith [sq_pos_of_pos hsin_pos]

private lemma abs_osc_quadHarmonic_le (a b θ : ℝ) :
    |a * Real.sin (4 * θ) + b * Real.cos (4 * θ)| ≤ Real.sqrt (a ^ 2 + b ^ 2) := by
  have hsq : (a * Real.sin (4 * θ) + b * Real.cos (4 * θ)) ^ 2 ≤ a ^ 2 + b ^ 2 := by
    have hid :
        (a * Real.sin (4 * θ) + b * Real.cos (4 * θ)) ^ 2 +
          (a * Real.cos (4 * θ) - b * Real.sin (4 * θ)) ^ 2 = a ^ 2 + b ^ 2 := by
      linear_combination (a ^ 2 + b ^ 2) * Real.sin_sq_add_cos_sq (4 * θ)
    linarith [sq_nonneg (a * Real.cos (4 * θ) - b * Real.sin (4 * θ))]
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt hsq

/-- Attainment of the global maximum of `quadHarmonic c a b`: there exists an angle `θ₀ : ℝ` at
which `quadHarmonic c a b θ₀ = c + √(a² + b²)`. -/
theorem exists_quadHarmonic_eq_add_sqrt (c a b : ℝ) :
    ∃ θ₀ : ℝ, quadHarmonic c a b θ₀ = c + Real.sqrt (a ^ 2 + b ^ 2) := by
  by_cases hab : a = 0 ∧ b = 0
  · refine ⟨0, ?_⟩
    rcases hab with ⟨rfl, rfl⟩
    simp [quadHarmonic_apply]
  · have hab_or : a ≠ 0 ∨ b ≠ 0 := not_and_or.mp hab
    have hab_pos : 0 < a ^ 2 + b ^ 2 := by
      rcases hab_or with ha | hb
      · linarith [sq_pos_of_ne_zero ha, sq_nonneg b]
      · linarith [sq_nonneg a, sq_pos_of_ne_zero hb]
    let z : ℂ := (b : ℂ) + (a : ℂ) * Complex.I
    have hz_re : z.re = b := by simp [z]
    have hz_im : z.im = a := by simp [z]
    have hz0 : z ≠ 0 := by
      intro h0
      rcases hab_or with ha | hb
      · exact ha (by simpa [hz_im] using congrArg Complex.im h0)
      · exact hb (by simpa [hz_re] using congrArg Complex.re h0)
    have hnorm : ‖z‖ = Real.sqrt (a ^ 2 + b ^ 2) := by
      rw [Complex.norm_def, Complex.normSq_apply, hz_re, hz_im]
      congr 1
      ring
    refine ⟨Complex.arg z / 4, ?_⟩
    have h4 : 4 * (Complex.arg z / 4) = Complex.arg z := by ring
    rw [quadHarmonic_apply, h4, Complex.sin_arg, Complex.cos_arg hz0, hz_re, hz_im, hnorm]
    have hR_pos : 0 < Real.sqrt (a ^ 2 + b ^ 2) := Real.sqrt_pos.mpr hab_pos
    have hR_sq : Real.sqrt (a ^ 2 + b ^ 2) ^ 2 = a ^ 2 + b ^ 2 := Real.sq_sqrt hab_pos.le
    have hsum :
        a * (a / Real.sqrt (a ^ 2 + b ^ 2)) + b * (b / Real.sqrt (a ^ 2 + b ^ 2)) =
          Real.sqrt (a ^ 2 + b ^ 2) := by
      field_simp [hR_pos.ne']
      linarith [hR_sq]
    linarith

/-- Attainment of the global minimum of `quadHarmonic c a b`: there exists an angle `θ₁ : ℝ` at
which `quadHarmonic c a b θ₁ = c - √(a² + b²)`. -/
theorem exists_quadHarmonic_eq_sub_sqrt (c a b : ℝ) :
    ∃ θ₁ : ℝ, quadHarmonic c a b θ₁ = c - Real.sqrt (a ^ 2 + b ^ 2) := by
  obtain ⟨θ₀, hθ₀⟩ := exists_quadHarmonic_eq_add_sqrt c a b
  refine ⟨θ₀ + Real.pi / 4, ?_⟩
  have hpair := quadHarmonic_add_self_add_pi_div_four c a b θ₀
  linarith

/-- Global supremum of `quadHarmonic c a b` over `ℝ`:
`sSup (range (quadHarmonic c a b)) = c + √(a² + b²)`. -/
theorem sSup_range_quadHarmonic (c a b : ℝ) :
    sSup (range (quadHarmonic c a b)) = c + Real.sqrt (a ^ 2 + b ^ 2) := by
  have hle : ∀ y ∈ range (quadHarmonic c a b), y ≤ c + Real.sqrt (a ^ 2 + b ^ 2) := by
    rintro _ ⟨θ, rfl⟩
    have habs := (abs_le.mp (abs_osc_quadHarmonic_le a b θ)).2
    rw [quadHarmonic_apply]
    linarith
  have hbdd : BddAbove (range (quadHarmonic c a b)) := ⟨c + Real.sqrt (a ^ 2 + b ^ 2), hle⟩
  obtain ⟨θ₀, hθ₀⟩ := exists_quadHarmonic_eq_add_sqrt c a b
  exact le_antisymm (csSup_le (range_nonempty _) hle) (hθ₀ ▸ le_csSup hbdd ⟨θ₀, rfl⟩)

/-- Global infimum of `quadHarmonic c a b` over `ℝ`:
`sInf (range (quadHarmonic c a b)) = c - √(a² + b²)`. -/
theorem sInf_range_quadHarmonic (c a b : ℝ) :
    sInf (range (quadHarmonic c a b)) = c - Real.sqrt (a ^ 2 + b ^ 2) := by
  have hge : ∀ y ∈ range (quadHarmonic c a b), c - Real.sqrt (a ^ 2 + b ^ 2) ≤ y := by
    rintro _ ⟨θ, rfl⟩
    have habs := (abs_le.mp (abs_osc_quadHarmonic_le a b θ)).1
    rw [quadHarmonic_apply]
    linarith
  have hbdd : BddBelow (range (quadHarmonic c a b)) := ⟨c - Real.sqrt (a ^ 2 + b ^ 2), hge⟩
  obtain ⟨θ₁, hθ₁⟩ := exists_quadHarmonic_eq_sub_sqrt c a b
  exact le_antisymm (hθ₁ ▸ csInf_le hbdd ⟨θ₁, rfl⟩) (le_csInf (range_nonempty _) hge)

/-- Symmetric-extrema characterization for `PaperLib.Dynamics.quadHarmonic`: the global minimum
equals the negative of the global maximum if and only if the mean offset `c` vanishes. -/
theorem sInf_range_quadHarmonic_eq_neg_sSup_iff (c a b : ℝ) :
    sInf (range (quadHarmonic c a b)) = -sSup (range (quadHarmonic c a b)) ↔ c = 0 := by
  rw [sInf_range_quadHarmonic, sSup_range_quadHarmonic]
  constructor <;> intro h <;> linarith

/-- Fourth-harmonic decomposition of `cos θ ^ 2 * sin θ ^ 2`:
`cos θ ^ 2 * sin θ ^ 2 = 1 / 8 - (1 / 8) * cos (4 * θ)`. -/
theorem sq_cos_mul_sq_sin_eq_cos_four_mul (θ : ℝ) :
    Real.cos θ ^ 2 * Real.sin θ ^ 2 = 1 / 8 - (1 / 8) * Real.cos (4 * θ) := by
  have h4 : 4 * θ = 2 * (2 * θ) := by ring
  rw [h4, Real.cos_two_mul, Real.cos_two_mul', Real.sin_sq]
  ring

/-- Fourth-harmonic decomposition of `cos θ ^ 4 + sin θ ^ 4`:
`cos θ ^ 4 + sin θ ^ 4 = 3 / 4 + (1 / 4) * cos (4 * θ)`. -/
theorem cos_pow_four_add_sin_pow_four (θ : ℝ) :
    Real.cos θ ^ 4 + Real.sin θ ^ 4 = 3 / 4 + (1 / 4) * Real.cos (4 * θ) := by
  linear_combination (Real.cos θ ^ 2 + Real.sin θ ^ 2 + 1) * Real.cos_sq_add_sin_sq θ -
    2 * sq_cos_mul_sq_sin_eq_cos_four_mul θ

/-- The phase average of `θ ↦ cos θ ^ 4` over `[0, 2π]` equals `3 / 8`. -/
theorem phaseAverage_cos_pow_four :
    phaseAverage (fun θ ↦ Real.cos θ ^ 4) = 3 / 8 := by
  have hfun : (fun θ : ℝ ↦ Real.cos θ ^ 4) = fun θ : ℝ ↦
      (3 / 8 + (1 / 2) * Real.cos (((2 : ℤ) : ℝ) * θ)) +
        (1 / 8) * Real.cos (((4 : ℤ) : ℝ) * θ) := by
    funext θ
    push_cast
    have h4 : (4 : ℝ) * θ = 2 * (2 * θ) := by ring
    have hc2 : Real.cos θ ^ 4 = (Real.cos θ ^ 2) ^ 2 := by ring
    rw [hc2, Real.cos_sq θ, h4, Real.cos_two_mul (2 * θ)]
    ring
  have hint_c : IntervalIntegrable (fun _ : ℝ ↦ (3 / 8 : ℝ)) volume 0 (2 * Real.pi) :=
    continuous_const.intervalIntegrable _ _
  have hint2 : IntervalIntegrable
      (fun θ : ℝ ↦ (1 / 2 : ℝ) * Real.cos (((2 : ℤ) : ℝ) * θ)) volume 0 (2 * Real.pi) :=
    (continuous_const.mul (Real.continuous_cos.comp
      (continuous_const.mul continuous_id))).intervalIntegrable _ _
  have hint4 : IntervalIntegrable
      (fun θ : ℝ ↦ (1 / 8 : ℝ) * Real.cos (((4 : ℤ) : ℝ) * θ)) volume 0 (2 * Real.pi) :=
    (continuous_const.mul (Real.continuous_cos.comp
      (continuous_const.mul continuous_id))).intervalIntegrable _ _
  rw [hfun, phaseAverage_add (hint_c.add hint2) hint4, phaseAverage_add hint_c hint2,
    phaseAverage_const, phaseAverage_smul, phaseAverage_smul,
    phaseAverage_cos_int_mul (by decide : (2 : ℤ) ≠ 0),
    phaseAverage_cos_int_mul (by decide : (4 : ℤ) ≠ 0)]
  norm_num

/-- The phase average of `θ ↦ sin θ ^ 4` over `[0, 2π]` equals `3 / 8`. -/
theorem phaseAverage_sin_pow_four :
    phaseAverage (fun θ ↦ Real.sin θ ^ 4) = 3 / 8 := by
  have hfun : (fun θ : ℝ ↦ Real.sin θ ^ 4) =
      fun θ : ℝ ↦ quadHarmonic (3 / 4) 0 (1 / 4) θ - Real.cos θ ^ 4 := by
    funext θ
    rw [quadHarmonic_apply, zero_mul, add_zero, ← cos_pow_four_add_sin_pow_four]
    ring
  have hint_q : IntervalIntegrable (quadHarmonic (3 / 4) 0 (1 / 4)) volume 0 (2 * Real.pi) := by
    change IntervalIntegrable (fun θ : ℝ ↦ 3 / 4 + 0 * Real.sin (4 * θ) +
      (1 / 4) * Real.cos (4 * θ)) volume 0 (2 * Real.pi)
    exact ((continuous_const.add (continuous_const.mul (Real.continuous_sin.comp
      (continuous_const.mul continuous_id)))).add (continuous_const.mul (Real.continuous_cos.comp
      (continuous_const.mul continuous_id)))).intervalIntegrable _ _
  have hint_c : IntervalIntegrable (fun θ : ℝ ↦ Real.cos θ ^ 4) volume 0 (2 * Real.pi) :=
    (Real.continuous_cos.pow 4).intervalIntegrable _ _
  rw [hfun, phaseAverage_sub hint_q hint_c, phaseAverage_quadHarmonic, phaseAverage_cos_pow_four]
  norm_num

/-- Global supremum of `θ ↦ cos θ ^ 4 + sin θ ^ 4` over `ℝ` equals `1`. -/
theorem sSup_range_cos_pow_four_add_sin_pow_four :
    sSup (range fun θ : ℝ ↦ Real.cos θ ^ 4 + Real.sin θ ^ 4) = 1 := by
  have hfun : (fun θ : ℝ ↦ Real.cos θ ^ 4 + Real.sin θ ^ 4) = quadHarmonic (3 / 4) 0 (1 / 4) := by
    funext θ
    rw [cos_pow_four_add_sin_pow_four, quadHarmonic_apply]
    ring
  rw [hfun, sSup_range_quadHarmonic]
  have hsqrt : Real.sqrt ((0 : ℝ) ^ 2 + (1 / 4) ^ 2) = 1 / 4 := by
    rw [show (0 : ℝ) ^ 2 + (1 / 4) ^ 2 = (1 / 4) ^ 2 by ring, Real.sqrt_sq (by norm_num)]
  linarith

/-- Global infimum of `θ ↦ cos θ ^ 4 + sin θ ^ 4` over `ℝ` equals `1 / 2`. -/
theorem sInf_range_cos_pow_four_add_sin_pow_four :
    sInf (range fun θ : ℝ ↦ Real.cos θ ^ 4 + Real.sin θ ^ 4) = 1 / 2 := by
  have hfun : (fun θ : ℝ ↦ Real.cos θ ^ 4 + Real.sin θ ^ 4) = quadHarmonic (3 / 4) 0 (1 / 4) := by
    funext θ
    rw [cos_pow_four_add_sin_pow_four, quadHarmonic_apply]
    ring
  rw [hfun, sInf_range_quadHarmonic]
  have hsqrt : Real.sqrt ((0 : ℝ) ^ 2 + (1 / 4) ^ 2) = 1 / 4 := by
    rw [show (0 : ℝ) ^ 2 + (1 / 4) ^ 2 = (1 / 4) ^ 2 by ring, Real.sqrt_sq (by norm_num)]
  linarith

end PaperLib.Dynamics
