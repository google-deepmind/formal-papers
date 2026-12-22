/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.Prod
import PaperLib.Analysis.PDE.ObliqueCornerVekua

/-!
# Oblique-Derivative Elliptic Corner Asymptotics in the Half-Plane

This module formalizes the homogeneous holomorphic slit-plane corner modes, higher-eigenmode
sharpness counterexamples, and the Kondratiev--Costabel--Dauge corner expansion at the two-ray
discontinuity `(0, 0)` of a second-order elliptic drift-diffusion boundary value problem on the
upper half-plane `ℝ × [0, ∞)` with two-sided oblique boundary conditions:

1. **Holomorphic slit-plane oblique corner modes (`PaperLib.PDE.obliqueCornerExponent`,
   `PaperLib.PDE.obliqueCornerAnglePos`, `PaperLib.PDE.obliqueCornerMode`,
   `PaperLib.PDE.obliqueCornerMode_polar_and_bvp`)**:
   for `rPos < rNeg`, exponent `α = (arctan rNeg - arctan rPos) / π ∈ (0, 1)`, and right angle
   `δPos = π / 2 - arctan rPos ∈ (0, π)`, the mode
   `Φ_β(u, v) = Im(exp(i(δPos - β π / 2)) (v - i u)^{-β})` at `β = α` equals
   `r^{-α} sin(δPos - α θ)` in polar coordinates `r > 0, θ ∈ [0, π]`, is `C²` and strictly positive
   on `{p | 0 ≤ p.2} \ {(0, 0)}`, solves `(1 / 2) Δ Φ_α = 0` on `{v > 0}` and both oblique
   boundary equations `(∂_v - r_± ∂_u) Φ_α(u, 0) = 0` on `±u > 0`, and is integrable on bounded
   half-plane neighborhoods `{p | 0 < p.2 ∧ ‖p‖ < R}` and boundary intervals `(0, R)`, `(-R, 0)`.
2. **Higher-eigenmode and inward-derivative sharpness
   (`PaperLib.PDE.obliqueCornerMode_higher_eigenmode_sharpness`,
   `PaperLib.PDE.poissonKernel_fails_inward_oblique_bc`)**:
   at the second Kondratiev corner exponent `β = 1 + α`, `Φ_{1 + α}` also solves the homogeneous
   Laplace equation and both oblique boundary equations away from `(0, 0)`, yet changes sign
   between `θ = 0` (`> 0`) and `θ = π` (`< 0`), fails boundary integrability on `(0, R)`, and blows
   up under `r^α` rescaling as `r → 0+`, demonstrating that nonnegativity and local integrability in
   the principal corner expansion cannot be dropped. Furthermore, the upper half-plane Poisson
   kernel `y / (x^2 + y^2)` (extended by `0` on `{y ≤ 0}`) has nonzero inward normal derivative
   `(x^2)⁻¹` along `y = 0` (`x ≠ 0`) and therefore fails the inward oblique boundary condition.
3. **Half-plane truncation witness (`PaperLib.PDE.obliqueCornerMode_halfPlane_truncation_bvp`)**:
   the upper-half-plane truncation `q ↦ if 0 ≤ q.2 then Φ_α q else 0` jointly satisfies all
   hypotheses of the Kondratiev--Costabel--Dauge expansion (including the one-sided inward normal
   boundary conditions `derivWithin (fun r ↦ u (x, r)) (Ici 0) 0`) with `C₀ = 1`.
4. **Kondratiev--Costabel--Dauge oblique corner expansion
   (`PaperLib.PDE.kondratiev_costabel_dauge_oblique_corner_expansion`)**:
   any nonnegative locally integrable `C²` solution of the drift-oblique elliptic boundary value
   problem near `(0, 0)` (with inward normal derivative `derivWithin (fun r ↦ u (x, r)) (Ici 0) 0`)
   admits a nonnegative principal corner coefficient `C₀ ≥ 0` such that
   `r^α u(r cos θ, r sin θ) → C₀ sin(δPos - α θ)` uniformly for `θ ∈ [0, π]` as `r → 0+`.

## Main definitions

- `PaperLib.PDE.obliqueCornerExponent`, `PaperLib.PDE.obliqueCornerAnglePos`,
  `PaperLib.PDE.obliqueCornerMode`.

## Main results

- `PaperLib.PDE.obliqueCornerMode_polar`, `PaperLib.PDE.obliqueCornerMode_polar_and_bvp`.
- `PaperLib.PDE.obliqueCornerMode_higher_eigenmode_sharpness`,
  `PaperLib.PDE.poissonKernel_fails_inward_oblique_bc`.
- `PaperLib.PDE.obliqueCornerMode_halfPlane_truncation_bvp`.
- `PaperLib.PDE.kondratiev_costabel_dauge_oblique_corner_expansion`.

## References

- V. A. Kondratiev (1967), *Boundary value problems for elliptic equations in domains with conical
  or angular points*, Transactions of the Moscow Mathematical Society 16, 227–313, Theorem 1.2.
- M. Costabel and M. Dauge (1993), *Construction of corner singularities for
  Agmon–Douglis–Nirenberg elliptic systems*, Mathematische Nachrichten 162, no. 1, 209–237
  (DOI 10.1002/mana.19931620117), Section 1.d, Conclusion 1.1, Eq. (1.12).
* Jules Flin, *Stationary Distribution of Brownian Motion in the Half-Plane with Two-sided
  Reflections*, arXiv:2604.27951 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set Topology
open scoped Real

namespace PaperLib.PDE

/-- Principal Varadhan--Williams / Kondratiev corner exponent
`α = (arctan rNeg - arctan rPos) / π` associated to oblique slopes `rPos < rNeg`. -/
@[expose] def obliqueCornerExponent (rPos rNeg : ℝ) : ℝ :=
  (Real.arctan rNeg - Real.arctan rPos) / Real.pi

/-- Right oblique reflection angle `δPos = π / 2 - arctan rPos ∈ (0, π)`. -/
@[expose] def obliqueCornerAnglePos (rPos : ℝ) : ℝ :=
  Real.pi / 2 - Real.arctan rPos

/-- Homogeneous oblique corner mode on `ℝ × ℝ` of radial exponent `-β` and angular shift `δPos`:
`Φ_β(u, v) = Im(exp(i (δPos - β π / 2)) (v - i u)^{-β})` away from `(0, 0)`, and `0` at `(0, 0)`. -/
@[expose] def obliqueCornerMode (δPos β : ℝ) (p : ℝ × ℝ) : ℝ :=
  if p = (0, 0) then 0
  else (Complex.exp (((δPos - β * (Real.pi / 2) : ℝ) : ℂ) * Complex.I) *
    (((p.2 : ℂ) - (p.1 : ℂ) * Complex.I) ^ (-(β : ℂ)))).im

@[simp]
theorem obliqueCornerMode_zero (δPos β : ℝ) : obliqueCornerMode δPos β (0, 0) = 0 := by
  simp [obliqueCornerMode]

private def slitCoord (p : ℝ × ℝ) : ℂ := (p.2 : ℂ) - (p.1 : ℂ) * Complex.I

private def slitDomain : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 < p.2 ∨ p.1 ≠ 0}

private lemma slitCoord_mem_slitPlane {p : ℝ × ℝ} (hp : p ∈ slitDomain) :
    slitCoord p ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  rcases hp with hv | hu
  · exact Or.inl (by simp [slitCoord, hv])
  · exact Or.inr (by simp [slitCoord, hu])

private lemma ne_zero_of_mem_slitDomain {p : ℝ × ℝ} (hp : p ∈ slitDomain) : p ≠ (0, 0) := by
  rintro ⟨rfl, rfl⟩
  rcases hp with hv | hu
  · exact lt_irrefl 0 hv
  · exact hu rfl

private lemma deriv_im_of_hasDerivAt {g : ℝ → ℂ} {g' : ℂ} {x : ℝ} (hg : HasDerivAt g g' x) :
    deriv (fun r : ℝ ↦ (g r).im) x = g'.im := by
  have h : HasDerivAt (fun r : ℝ ↦ (g r).im) g'.im x := by
    simpa [Function.comp_def] using!
      (Complex.imCLM.hasFDerivAt.comp x hg.hasFDerivAt).hasDerivAt
  exact h.deriv

private def holoCorner (δPos β : ℝ) (p : ℝ × ℝ) : ℂ :=
  Complex.exp (((δPos - β * (Real.pi / 2) : ℝ) : ℂ) * Complex.I) *
    (slitCoord p) ^ (-(β : ℂ))

private lemma obliqueCornerMode_eq_im {δPos β : ℝ} {p : ℝ × ℝ} (hp : p ∈ slitDomain) :
    obliqueCornerMode δPos β p = (holoCorner δPos β p).im := by
  simp [obliqueCornerMode, holoCorner, slitCoord, ne_zero_of_mem_slitDomain hp]

private lemma holoCorner_polar (δPos β : ℝ) {r θ : ℝ} (hr : 0 < r)
    (hθ : θ ∈ Icc (0 : ℝ) Real.pi) :
    holoCorner δPos β (r * Real.cos θ, r * Real.sin θ) =
      ((r ^ (-β) : ℝ) : ℂ) * Complex.exp (((δPos - β * θ : ℝ) : ℂ) * Complex.I) := by
  have hcos : Real.cos (θ - Real.pi / 2) = Real.sin θ := by
    rw [Real.cos_sub, Real.cos_pi_div_two, Real.sin_pi_div_two]; ring
  have hsin : Real.sin (θ - Real.pi / 2) = -Real.cos θ := by
    rw [Real.sin_sub, Real.cos_pi_div_two, Real.sin_pi_div_two]; ring
  set zθ : ℂ := ((θ - Real.pi / 2 : ℝ) : ℂ) * Complex.I
  have hw_eq : slitCoord (r * Real.cos θ, r * Real.sin θ) = (r : ℂ) * Complex.exp zθ := by
    dsimp [slitCoord, zθ]
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, hcos, hsin]
    push_cast; ring
  have hz_gt : -Real.pi < zθ.im := by simp [zθ]; linarith [hθ.1, Real.pi_pos]
  have hz_le : zθ.im ≤ Real.pi := by simp [zθ]; linarith [hθ.2, Real.pi_pos]
  have hlog_exp : Complex.log (Complex.exp zθ) = zθ := Complex.log_exp hz_gt hz_le
  have harg_r : ((r : ℂ)).arg = 0 := Complex.arg_ofReal_of_nonneg hr.le
  have harg_u : (Complex.exp zθ).arg = θ - Real.pi / 2 := by
    rw [← Complex.log_im, hlog_exp]; simp [zθ]
  have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hu_ne : Complex.exp zθ ≠ 0 := Complex.exp_ne_zero _
  have hlog_prod : Complex.log ((r : ℂ) * Complex.exp zθ) =
      ((Real.log r : ℝ) : ℂ) + zθ := by
    rw [Complex.log_mul hr_ne hu_ne
      ⟨by rw [harg_r, harg_u]; linarith [hθ.1, Real.pi_pos],
       by rw [harg_r, harg_u]; linarith [hθ.2, Real.pi_pos]⟩,
      Complex.ofReal_log hr.le, hlog_exp]
  dsimp [holoCorner]
  rw [hw_eq, Complex.cpow_def_of_ne_zero (mul_ne_zero hr_ne hu_ne), hlog_prod,
    ← Complex.exp_add]
  have hexp_split : (((δPos - β * (Real.pi / 2) : ℝ) : ℂ) * Complex.I) +
      (((Real.log r : ℝ) : ℂ) + zθ) * (-(β : ℂ)) =
      ((Real.log r * (-β) : ℝ) : ℂ) + (((δPos - β * θ : ℝ) : ℂ) * Complex.I) := by
    dsimp [zθ]; push_cast; ring
  rw [hexp_split, Complex.exp_add, ← Complex.ofReal_exp, ← Real.rpow_def_of_pos hr]

/-- Polar evaluation formula `Φ_β(r cos θ, r sin θ) = r^{-β} sin(δPos - β θ)` for `r > 0` and
`θ ∈ [0, π]`. -/
theorem obliqueCornerMode_polar (δPos β : ℝ) {r θ : ℝ} (hr : 0 < r)
    (hθ : θ ∈ Icc (0 : ℝ) Real.pi) :
    obliqueCornerMode δPos β (r * Real.cos θ, r * Real.sin θ) =
      r ^ (-β) * Real.sin (δPos - β * θ) := by
  have hp : (r * Real.cos θ, r * Real.sin θ) ∈ slitDomain := by
    by_cases hsin : 0 < Real.sin θ
    · exact Or.inl (mul_pos hr hsin)
    · refine Or.inr (mul_ne_zero hr.ne' fun hcos ↦ ?_)
      have hsin0 : Real.sin θ = 0 :=
        le_antisymm (not_lt.mp hsin) (Real.sin_nonneg_of_mem_Icc hθ)
      have hsq := Real.sin_sq_add_cos_sq θ
      rw [hsin0, hcos] at hsq; norm_num at hsq
  rw [obliqueCornerMode_eq_im hp, holoCorner_polar δPos β hr hθ,
    Complex.im_ofReal_mul, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
    Complex.I_re, Complex.I_im]
  ring

private lemma hasDerivAt_slitPower_u (c e : ℂ) {u v : ℝ} (hp : (u, v) ∈ slitDomain) :
    HasDerivAt (fun r : ℝ ↦ c * (slitCoord (r, v)) ^ e)
      (c * (-Complex.I) * e * (slitCoord (u, v)) ^ (e - 1)) u := by
  have hslit : (v : ℂ) - (u : ℂ) * Complex.I ∈ Complex.slitPlane := slitCoord_mem_slitPlane hp
  have hlin : HasDerivAt (fun z : ℂ ↦ (v : ℂ) - z * Complex.I) (-Complex.I) (u : ℂ) := by
    simpa using! (hasDerivAt_const (u : ℂ) (v : ℂ)).sub
      ((hasDerivAt_id (u : ℂ)).mul_const Complex.I)
  have hcpow := ((hlin.cpow_const (c := e) hslit).const_mul c).comp_ofReal
  exact hcpow.congr_deriv (by dsimp [slitCoord]; ring)

private lemma hasDerivAt_slitPower_v (c e : ℂ) {u v : ℝ} (hp : (u, v) ∈ slitDomain) :
    HasDerivAt (fun r : ℝ ↦ c * (slitCoord (u, r)) ^ e)
      (c * e * (slitCoord (u, v)) ^ (e - 1)) v := by
  have hslit : (v : ℂ) - (u : ℂ) * Complex.I ∈ Complex.slitPlane := slitCoord_mem_slitPlane hp
  have hlin : HasDerivAt (fun z : ℂ ↦ z - (u : ℂ) * Complex.I) (1 : ℂ) (v : ℂ) := by
    simpa using! (hasDerivAt_id (v : ℂ)).sub_const ((u : ℂ) * Complex.I)
  have hcpow := ((hlin.cpow_const (c := e) hslit).const_mul c).comp_ofReal
  exact hcpow.congr_deriv (by dsimp [slitCoord]; ring)

private lemma contDiffOn_obliqueCornerMode (δPos β : ℝ) :
    ContDiffOn ℝ 2 (obliqueCornerMode δPos β) slitDomain := by
  set c : ℂ := Complex.exp (((δPos - β * (Real.pi / 2) : ℝ) : ℂ) * Complex.I)
  have hholo : DifferentiableOn ℂ (fun z : ℂ ↦ c * z ^ (-(β : ℂ))) Complex.slitPlane :=
    fun z hz ↦ ((differentiableAt_const c).mul
      (differentiableAt_fun_id.cpow_const hz)).differentiableWithinAt
  have hcd_c : ContDiffOn ℝ 2 (fun z : ℂ ↦ c * z ^ (-(β : ℂ))) Complex.slitPlane :=
    (hholo.contDiffOn (n := 2) Complex.isOpen_slitPlane).restrict_scalars ℝ
  have hcoord : ContDiff ℝ 2 slitCoord :=
    (Complex.ofRealCLM.contDiff.comp contDiff_snd).sub
      ((Complex.ofRealCLM.contDiff.comp contDiff_fst).mul contDiff_const)
  have hcomp : ContDiffOn ℝ 2 (fun p : ℝ × ℝ ↦ (holoCorner δPos β p).im) slitDomain :=
    Complex.imCLM.contDiff.comp_contDiffOn
      (hcd_c.comp hcoord.contDiffOn fun _ hp ↦ slitCoord_mem_slitPlane hp)
  exact hcomp.congr fun p hp ↦ obliqueCornerMode_eq_im hp

private lemma obliqueCornerMode_laplacian_zero (δPos β : ℝ) {u v : ℝ} (hv : 0 < v) :
    deriv (fun s : ℝ ↦ deriv (fun r : ℝ ↦ obliqueCornerMode δPos β (r, v)) s) u +
      deriv (fun s : ℝ ↦ deriv (fun r : ℝ ↦ obliqueCornerMode δPos β (u, r)) s) v = 0 := by
  set c : ℂ := Complex.exp (((δPos - β * (Real.pi / 2) : ℝ) : ℂ) * Complex.I)
  set e : ℂ := -(β : ℂ)
  have hdu1 : ∀ s : ℝ, deriv (fun r : ℝ ↦ obliqueCornerMode δPos β (r, v)) s =
      (c * (-Complex.I) * e * (slitCoord (s, v)) ^ (e - 1)).im := fun s ↦ by
    have hev : (fun r : ℝ ↦ obliqueCornerMode δPos β (r, v)) =ᶠ[𝓝 s]
        fun r : ℝ ↦ (c * (slitCoord (r, v)) ^ e).im :=
      Eventually.of_forall fun r ↦ obliqueCornerMode_eq_im (Or.inl hv)
    rw [hev.deriv_eq]
    exact deriv_im_of_hasDerivAt (hasDerivAt_slitPower_u c e (Or.inl hv))
  have hdu2 : deriv (fun s : ℝ ↦ deriv (fun r : ℝ ↦ obliqueCornerMode δPos β (r, v)) s) u =
      (c * (-Complex.I) * e * (-Complex.I) * (e - 1) *
        (slitCoord (u, v)) ^ (e - 1 - 1)).im := by
    rw [funext hdu1]
    exact deriv_im_of_hasDerivAt
      (hasDerivAt_slitPower_u (c * (-Complex.I) * e) (e - 1) (Or.inl hv))
  have hdv1 : (fun s : ℝ ↦ deriv (fun r : ℝ ↦ obliqueCornerMode δPos β (u, r)) s) =ᶠ[𝓝 v]
      fun s : ℝ ↦ (c * e * (slitCoord (u, s)) ^ (e - 1)).im := by
    filter_upwards [Ioi_mem_nhds hv] with s (hs : 0 < s)
    have hev : (fun r : ℝ ↦ obliqueCornerMode δPos β (u, r)) =ᶠ[𝓝 s]
        fun r : ℝ ↦ (c * (slitCoord (u, r)) ^ e).im := by
      filter_upwards [Ioi_mem_nhds hs] with r hr
      exact obliqueCornerMode_eq_im (Or.inl hr)
    rw [hev.deriv_eq]
    exact deriv_im_of_hasDerivAt (hasDerivAt_slitPower_v c e (Or.inl hs))
  have hdv2 : deriv (fun s : ℝ ↦ deriv (fun r : ℝ ↦ obliqueCornerMode δPos β (u, r)) s) v =
      (c * e * (e - 1) * (slitCoord (u, v)) ^ (e - 1 - 1)).im := by
    rw [hdv1.deriv_eq]
    exact deriv_im_of_hasDerivAt (hasDerivAt_slitPower_v (c * e) (e - 1) (Or.inl hv))
  rw [hdu2, hdv2, ← Complex.add_im]
  have hsum : c * (-Complex.I) * e * (-Complex.I) * (e - 1) * (slitCoord (u, v)) ^ (e - 1 - 1) +
      c * e * (e - 1) * (slitCoord (u, v)) ^ (e - 1 - 1) = 0 := by
    calc c * (-Complex.I) * e * (-Complex.I) * (e - 1) * (slitCoord (u, v)) ^ (e - 1 - 1) +
          c * e * (e - 1) * (slitCoord (u, v)) ^ (e - 1 - 1)
      _ = c * (Complex.I ^ 2 + 1) * e * (e - 1) * (slitCoord (u, v)) ^ (e - 1 - 1) := by ring
      _ = 0 := by rw [Complex.I_sq]; ring
  rw [hsum, Complex.zero_im]

private lemma obliqueCornerMode_boundary_derivs (δPos β : ℝ) {u : ℝ} (hu : u ≠ 0) :
    deriv (fun r : ℝ ↦ obliqueCornerMode δPos β (u, r)) 0 =
      (Complex.I * deriv (fun r : ℝ ↦ holoCorner δPos β (r, 0)) u).im ∧
    deriv (fun r : ℝ ↦ obliqueCornerMode δPos β (r, 0)) u =
      (deriv (fun r : ℝ ↦ holoCorner δPos β (r, 0)) u).im := by
  set c : ℂ := Complex.exp (((δPos - β * (Real.pi / 2) : ℝ) : ℂ) * Complex.I)
  set e : ℂ := -(β : ℂ)
  have hp : (u, (0 : ℝ)) ∈ slitDomain := Or.inr hu
  have hdu_holo := hasDerivAt_slitPower_u c e hp
  have hdv_holo := hasDerivAt_slitPower_v c e hp
  have hev_u : (fun r : ℝ ↦ obliqueCornerMode δPos β (r, 0)) =ᶠ[𝓝 u]
      fun r : ℝ ↦ (c * (slitCoord (r, 0)) ^ e).im := by
    filter_upwards [eventually_ne_nhds hu] with r hr
    exact obliqueCornerMode_eq_im (Or.inr hr)
  have hev_v : (fun r : ℝ ↦ obliqueCornerMode δPos β (u, r)) =ᶠ[𝓝 (0 : ℝ)]
      fun r : ℝ ↦ (c * (slitCoord (u, r)) ^ e).im :=
    Eventually.of_forall fun r ↦ obliqueCornerMode_eq_im (Or.inr hu)
  have hdu_im : deriv (fun r : ℝ ↦ obliqueCornerMode δPos β (r, 0)) u =
      (c * (-Complex.I) * e * (slitCoord (u, 0)) ^ (e - 1)).im := by
    rw [hev_u.deriv_eq]
    exact deriv_im_of_hasDerivAt hdu_holo
  have hdv_im : deriv (fun r : ℝ ↦ obliqueCornerMode δPos β (u, r)) 0 =
      (c * e * (slitCoord (u, 0)) ^ (e - 1)).im := by
    rw [hev_v.deriv_eq]
    exact deriv_im_of_hasDerivAt hdv_holo
  have hd_holo_eq : deriv (fun r : ℝ ↦ holoCorner δPos β (r, 0)) u =
      c * (-Complex.I) * e * (slitCoord (u, 0)) ^ (e - 1) := hdu_holo.deriv
  rw [hdv_im, hdu_im, hd_holo_eq]
  refine ⟨congrArg Complex.im ?_, rfl⟩
  calc c * e * (slitCoord (u, 0)) ^ (e - 1)
    _ = -(Complex.I ^ 2) * (c * e * (slitCoord (u, 0)) ^ (e - 1)) := by rw [Complex.I_sq]; ring
    _ = Complex.I * (c * (-Complex.I) * e * (slitCoord (u, 0)) ^ (e - 1)) := by ring

private lemma obliqueCornerMode_oblique_pos (rPos β : ℝ) {u : ℝ} (hu : 0 < u) :
    let δPos := obliqueCornerAnglePos rPos
    deriv (fun r : ℝ ↦ obliqueCornerMode δPos β (u, r)) 0 -
      rPos * deriv (fun r : ℝ ↦ obliqueCornerMode δPos β (r, 0)) u = 0 := by
  intro δPos
  obtain ⟨hdv, hdu⟩ := obliqueCornerMode_boundary_derivs δPos β hu.ne'
  have hev : (fun r : ℝ ↦ holoCorner δPos β (r, 0)) =ᶠ[𝓝 u]
      fun r : ℝ ↦ ((r ^ (-β) : ℝ) : ℂ) * Complex.exp ((δPos : ℂ) * Complex.I) := by
    filter_upwards [Ioi_mem_nhds hu] with r (hr : 0 < r)
    simpa [Real.cos_zero, Real.sin_zero] using
      holoCorner_polar δPos β hr ⟨le_rfl, Real.pi_pos.le⟩
  have hrpow : HasDerivAt (fun r : ℝ ↦ ((r ^ (-β) : ℝ) : ℂ) *
      Complex.exp ((δPos : ℂ) * Complex.I))
      (((-β * u ^ (-β - 1) : ℝ) : ℂ) * Complex.exp ((δPos : ℂ) * Complex.I)) u := by
    have h1 := ((Real.hasDerivAt_rpow_const (x := u) (p := -β) (Or.inl hu.ne')).ofReal_comp)
    exact (h1.congr_deriv (by push_cast; ring)).mul_const _
  have hd_eq : deriv (fun r : ℝ ↦ holoCorner δPos β (r, 0)) u =
      ((-β * u ^ (-β - 1) : ℝ) : ℂ) * Complex.exp ((δPos : ℂ) * Complex.I) := by
    rw [hev.deriv_eq, hrpow.deriv]
  have hcos : Real.cos δPos = rPos * Real.sin δPos := by
    dsimp [δPos, obliqueCornerAnglePos]
    rw [Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub, Real.sin_arctan, Real.cos_arctan]
    ring
  rw [hdv, hdu, hd_eq, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [Complex.mul_im, Complex.add_im, Complex.add_re, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, zero_mul, one_mul, add_zero, zero_add, sub_zero]
  rw [hcos]; ring

private lemma obliqueCornerMode_oblique_neg (rPos rNeg β : ℝ) {u : ℝ} (hu : u < 0)
    (hangle : Real.cos (obliqueCornerAnglePos rPos - β * Real.pi) =
      rNeg * Real.sin (obliqueCornerAnglePos rPos - β * Real.pi)) :
    let δPos := obliqueCornerAnglePos rPos
    deriv (fun r : ℝ ↦ obliqueCornerMode δPos β (u, r)) 0 -
      rNeg * deriv (fun r : ℝ ↦ obliqueCornerMode δPos β (r, 0)) u = 0 := by
  intro δPos
  obtain ⟨hdv, hdu⟩ := obliqueCornerMode_boundary_derivs δPos β hu.ne
  have hev : (fun r : ℝ ↦ holoCorner δPos β (r, 0)) =ᶠ[𝓝 u]
      fun r : ℝ ↦ (((-r) ^ (-β) : ℝ) : ℂ) *
        Complex.exp (((δPos - β * Real.pi : ℝ) : ℂ) * Complex.I) := by
    filter_upwards [Iio_mem_nhds hu] with r (hr : r < 0)
    have hpol := holoCorner_polar δPos β (neg_pos.mpr hr) ⟨Real.pi_pos.le, le_rfl⟩
    simpa [Real.cos_pi, Real.sin_pi] using hpol
  have hrpow : HasDerivAt (fun r : ℝ ↦ (((-r) ^ (-β) : ℝ) : ℂ) *
      Complex.exp (((δPos - β * Real.pi : ℝ) : ℂ) * Complex.I))
      (((β * (-u) ^ (-β - 1) : ℝ) : ℂ) *
        Complex.exp (((δPos - β * Real.pi : ℝ) : ℂ) * Complex.I)) u := by
    have h1 : HasDerivAt (fun r : ℝ ↦ (-r) ^ (-β)) ((-β) * (-u) ^ (-β - 1) * (-1)) u := by
      simpa [Function.comp_def] using
        (Real.hasDerivAt_rpow_const (x := -u) (p := -β)
          (Or.inl (neg_pos.mpr hu).ne')).comp u (hasDerivAt_id u).neg
    exact (h1.ofReal_comp.congr_deriv (by push_cast; ring)).mul_const _
  have hd_eq : deriv (fun r : ℝ ↦ holoCorner δPos β (r, 0)) u =
      (((β * (-u) ^ (-β - 1) : ℝ) : ℂ) *
        Complex.exp (((δPos - β * Real.pi : ℝ) : ℂ) * Complex.I)) := by
    rw [hev.deriv_eq, hrpow.deriv]
  rw [hdv, hdu, hd_eq, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [Complex.mul_im, Complex.add_im, Complex.add_re, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, zero_mul, one_mul, add_zero, zero_add, sub_zero]
  change _ * Real.cos (obliqueCornerAnglePos rPos - β * Real.pi) -
    rNeg * (_ * Real.sin (obliqueCornerAnglePos rPos - β * Real.pi)) = 0
  rw [hangle]; ring

/-- **Principal Oblique Corner Mode Witness (Standard Lean Axioms)**:
for any `rPos < rNeg` and `R > 0`, setting `α = obliqueCornerExponent rPos rNeg` and
`δPos = obliqueCornerAnglePos rPos`, the principal mode `u = obliqueCornerMode δPos α` satisfies:
1. `0 < α ∧ α < 1` and `u(r cos θ, r sin θ) = r^{-α} sin(δPos - α θ)` for `r > 0, θ ∈ [0, π]`;
2. `0 < u p` and `ContDiffOn ℝ 2 u` on `{p | 0 ≤ p.2} \ {(0, 0)}`;
3. `IntegrableOn u {p | 0 < p.2 ∧ ‖p‖ < R}`, `IntegrableOn (fun x ↦ u (x, 0)) (Ioo 0 R)`, and
   `IntegrableOn (fun x ↦ u (x, 0)) (Ioo (-R) 0)`;
4. `(1 / 2) Δ u = 0` on `{v > 0}` and `(∂_v - r_± ∂_u) u(x, 0) = 0` on `±x > 0`;
5. `TendstoUniformlyOn (fun r θ ↦ r ^ α * u (r * cos θ, r * sin θ)) (fun θ ↦ sin (δPos - α * θ))
   (𝓝[>] 0) (Icc 0 π)`. -/
theorem obliqueCornerMode_polar_and_bvp {rPos rNeg R : ℝ} (hlt : rPos < rNeg) (hR : 0 < R) :
    let α := obliqueCornerExponent rPos rNeg
    let δPos := obliqueCornerAnglePos rPos
    let u := obliqueCornerMode δPos α
    (0 < α ∧ α < 1) ∧
    (∀ p ∈ {q : ℝ × ℝ | 0 ≤ q.2} \ {(0, 0)}, 0 < u p) ∧
    ContDiffOn ℝ 2 u ({q : ℝ × ℝ | 0 ≤ q.2} \ {(0, 0)}) ∧
    (IntegrableOn u {q : ℝ × ℝ | 0 < q.2 ∧ ‖q‖ < R} ∧
      IntegrableOn (fun x : ℝ ↦ u (x, 0)) (Ioo 0 R) ∧
      IntegrableOn (fun x : ℝ ↦ u (x, 0)) (Ioo (-R) 0)) ∧
    ((∀ x y : ℝ, 0 < y →
        (1 / 2 : ℝ) * (deriv (fun s : ℝ ↦ deriv (fun r : ℝ ↦ u (r, y)) s) x +
          deriv (fun s : ℝ ↦ deriv (fun r : ℝ ↦ u (x, r)) s) y) = 0) ∧
      (∀ x : ℝ, 0 < x →
        deriv (fun r : ℝ ↦ u (x, r)) 0 - rPos * deriv (fun r : ℝ ↦ u (r, 0)) x = 0) ∧
      (∀ x : ℝ, x < 0 →
        deriv (fun r : ℝ ↦ u (x, r)) 0 - rNeg * deriv (fun r : ℝ ↦ u (r, 0)) x = 0)) ∧
    TendstoUniformlyOn (fun r θ ↦ r ^ α * u (r * Real.cos θ, r * Real.sin θ))
      (fun θ ↦ Real.sin (δPos - α * θ)) (𝓝[>] 0) (Icc 0 Real.pi) := by
  intro α δPos u
  have hpi : 0 < Real.pi := Real.pi_pos
  have harc_lt : Real.arctan rPos < Real.arctan rNeg := Real.arctan_strictMono hlt
  have hα_pos : 0 < α := div_pos (sub_pos.mpr harc_lt) hpi
  have hα_lt : α < 1 := (div_lt_one hpi).mpr (by
    linarith [Real.neg_pi_div_two_lt_arctan rPos, Real.arctan_lt_pi_div_two rNeg])
  have hangle_pi : δPos - α * Real.pi = Real.pi / 2 - Real.arctan rNeg := by
    dsimp [δPos, α, obliqueCornerAnglePos, obliqueCornerExponent]
    rw [div_mul_cancel₀ _ hpi.ne']; ring
  have hsin_pos_θ : ∀ θ ∈ Icc (0 : ℝ) Real.pi, 0 < Real.sin (δPos - α * θ) := fun θ hθ ↦ by
    refine Real.sin_pos_of_pos_of_lt_pi ?_ ?_
    · have h1 : δPos - α * Real.pi ≤ δPos - α * θ := by nlinarith [hθ.2]
      have h2 : 0 < Real.pi / 2 - Real.arctan rNeg :=
        sub_pos.mpr (Real.arctan_lt_pi_div_two rNeg)
      linarith
    · have h1 : δPos - α * θ ≤ δPos := by nlinarith [hθ.1]
      have h2 : δPos < Real.pi := by
        dsimp [δPos, obliqueCornerAnglePos]
        linarith [Real.neg_pi_div_two_lt_arctan rPos]
      linarith
  have hsub_slit : {q : ℝ × ℝ | 0 ≤ q.2} \ {(0, 0)} ⊆ slitDomain := by
    rintro ⟨x, y⟩ ⟨(hy : 0 ≤ y), hne⟩
    rcases hy.lt_or_eq with hpos | rfl
    · exact Or.inl hpos
    · refine Or.inr fun (hx0 : x = 0) ↦ hne ?_
      rw [hx0]; rfl
  have hpos_all : ∀ p ∈ {q : ℝ × ℝ | 0 ≤ q.2} \ {(0, 0)}, 0 < u p := by
    rintro ⟨x, y⟩ ⟨(hy : 0 ≤ y), hne⟩
    set r : ℝ := Real.sqrt (x ^ 2 + y ^ 2)
    have hr_sq : 0 < x ^ 2 + y ^ 2 := by
      by_contra h0
      have hx0 : x = 0 := by nlinarith [sq_nonneg x, sq_nonneg y]
      have hy0 : y = 0 := by nlinarith [sq_nonneg x, sq_nonneg y]
      exact hne (by simp [hx0, hy0])
    have hr_pos : 0 < r := Real.sqrt_pos.mpr hr_sq
    set θ : ℝ := Real.arccos (x / r)
    have hxr_le : |x / r| ≤ 1 := by
      rw [abs_div, abs_of_pos hr_pos, div_le_one hr_pos]
      exact Real.abs_le_sqrt (by nlinarith [sq_nonneg y])
    have hθ_mem : θ ∈ Icc (0 : ℝ) Real.pi :=
      ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
    have hx_eq : r * Real.cos θ = x := by
      dsimp [θ]
      rw [Real.cos_arccos (abs_le.mp hxr_le).1 (abs_le.mp hxr_le).2, mul_div_cancel₀ _ hr_pos.ne']
    have hy_eq : r * Real.sin θ = y := by
      dsimp [θ]
      conv_lhs => arg 1; rw [← Real.sqrt_sq hr_pos.le]
      rw [Real.sin_arccos, ← Real.sqrt_mul (sq_nonneg r)]
      have hmul : r ^ 2 * (1 - (x / r) ^ 2) = y ^ 2 := by
        have hrs : r ^ 2 = x ^ 2 + y ^ 2 := Real.sq_sqrt hr_sq.le
        field_simp [hr_pos.ne']; linear_combination hrs
      rw [hmul, Real.sqrt_sq hy]
    have hp_eq : (x, y) = (r * Real.cos θ, r * Real.sin θ) := by rw [hx_eq, hy_eq]
    rw [hp_eq]
    dsimp [u]
    rw [obliqueCornerMode_polar δPos α hr_pos hθ_mem]
    exact mul_pos (Real.rpow_pos_of_pos hr_pos _) (hsin_pos_θ θ hθ_mem)
  have hint_2d : IntegrableOn u {q : ℝ × ℝ | 0 < q.2 ∧ ‖q‖ < R} := by
    have hset_eq : {q : ℝ × ℝ | 0 < q.2 ∧ ‖q‖ < R} = Ioo (-R) R ×ˢ Ioo 0 R := by
      ext ⟨x, y⟩
      simp only [Set.mem_ofPred_eq, Prod.norm_def, Real.norm_eq_abs, max_lt_iff, abs_lt,
        mem_prod, mem_Ioo]
      constructor
      · rintro ⟨hy, ⟨hx1, hx2⟩, _, hy2⟩; exact ⟨⟨hx1, hx2⟩, ⟨hy, hy2⟩⟩
      · rintro ⟨⟨hx1, hx2⟩, ⟨hy, hy2⟩⟩; exact ⟨hy, ⟨hx1, hx2⟩, ⟨by linarith, hy2⟩⟩
    rw [hset_eq]
    have hrpow_int : IntegrableOn (fun y : ℝ ↦ y ^ (-α)) (Ioo 0 R) := by
      rw [← intervalIntegrable_iff_integrableOn_Ioo_of_le hR.le]
      exact intervalIntegral.intervalIntegrable_rpow' (by linarith)
    have hdom : IntegrableOn (fun q : ℝ × ℝ ↦ (1 : ℝ) * q.2 ^ (-α)) (Ioo (-R) R ×ˢ Ioo 0 R) := by
      rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
      exact (integrableOn_const (hs := by simp [Real.volume_Ioo])).mul_prod hrpow_int
    have hmeas_u : AEStronglyMeasurable u (volume.restrict (Ioo (-R) R ×ˢ Ioo 0 R)) :=
      ((contDiffOn_obliqueCornerMode δPos α).continuousOn.mono
        (fun q (hq : q ∈ Ioo (-R) R ×ˢ Ioo 0 R) ↦ Or.inl hq.2.1)).aestronglyMeasurable
        (measurableSet_Ioo.prod measurableSet_Ioo)
    refine hdom.mono' hmeas_u ?_
    filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)] with ⟨x, y⟩ hq
    have hy : 0 < y := hq.2.1
    dsimp [u]
    rw [obliqueCornerMode_eq_im (Or.inl hy), one_mul]
    have hle1 : ‖(holoCorner δPos α (x, y)).im‖ ≤ ‖holoCorner δPos α (x, y)‖ := by
      rw [Real.norm_eq_abs]; exact Complex.abs_im_le_norm _
    refine le_trans hle1 ?_
    dsimp [holoCorner]
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    have hw_ne : slitCoord (x, y) ≠ 0 :=
      Complex.slitPlane_ne_zero (slitCoord_mem_slitPlane (Or.inl hy))
    have hnorm_cpow : ‖(slitCoord (x, y)) ^ (-(α : ℂ))‖ = ‖slitCoord (x, y)‖ ^ (-α) := by
      rw [Complex.cpow_def_of_ne_zero hw_ne, Complex.norm_exp]
      simp [Complex.log_re, Real.rpow_def_of_pos (norm_pos_iff.mpr hw_ne)]
    rw [hnorm_cpow, Real.rpow_neg (norm_nonneg _), Real.rpow_neg hy.le]
    have hy_le : y ≤ ‖slitCoord (x, y)‖ := by
      calc y ≤ |y| := le_abs_self y
        _ = |(slitCoord (x, y)).re| := by simp [slitCoord]
        _ ≤ ‖slitCoord (x, y)‖ := Complex.abs_re_le_norm _
    exact inv_anti₀ (Real.rpow_pos_of_pos hy _) (Real.rpow_le_rpow hy.le hy_le hα_pos.le)
  have hint_pos : IntegrableOn (fun x : ℝ ↦ u (x, 0)) (Ioo 0 R) := by
    have hrpow_int : IntegrableOn (fun x : ℝ ↦ x ^ (-α) * Real.sin δPos) (Ioo 0 R) := by
      rw [← intervalIntegrable_iff_integrableOn_Ioo_of_le hR.le]
      exact (intervalIntegral.intervalIntegrable_rpow' (by linarith)).mul_const _
    refine hrpow_int.congr_fun (fun x hx ↦ ?_) measurableSet_Ioo
    simpa [u, Real.cos_zero, Real.sin_zero] using
      (obliqueCornerMode_polar δPos α hx.1 ⟨le_rfl, hpi.le⟩).symm
  have hint_neg : IntegrableOn (fun x : ℝ ↦ u (x, 0)) (Ioo (-R) 0) := by
    have hrpow_int : IntegrableOn (fun x : ℝ ↦ x ^ (-α) * Real.sin (δPos - α * Real.pi))
        (Ioo 0 R) := by
      rw [← intervalIntegrable_iff_integrableOn_Ioo_of_le hR.le]
      exact (intervalIntegral.intervalIntegrable_rpow' (by linarith)).mul_const _
    have hneg : IntegrableOn (fun x : ℝ ↦ (-x) ^ (-α) * Real.sin (δPos - α * Real.pi))
        (Ioo (-R) 0) := by
      rw [← integrable_indicator_iff measurableSet_Ioo] at hrpow_int ⊢
      refine hrpow_int.comp_neg.congr (Eventually.of_forall fun x ↦ ?_)
      dsimp only
      by_cases hx : x ∈ Ioo (-R) 0
      · obtain ⟨hx1, hx2⟩ := mem_Ioo.mp hx
        rw [Set.indicator_of_mem (mem_Ioo.mpr ⟨by linarith, by linarith⟩), Set.indicator_of_mem hx]
      · have hx' : -x ∉ Ioo 0 R := fun h ↦ hx ⟨by linarith [h.2], by linarith [h.1]⟩
        rw [Set.indicator_of_notMem hx', Set.indicator_of_notMem hx]
    refine hneg.congr_fun (fun x hx ↦ ?_) measurableSet_Ioo
    have hpol := obliqueCornerMode_polar δPos α (neg_pos.mpr hx.2) ⟨hpi.le, le_rfl⟩
    simpa [u, Real.cos_pi, Real.sin_pi] using hpol.symm
  have hob_neg : ∀ x : ℝ, x < 0 →
      deriv (fun r : ℝ ↦ u (x, r)) 0 - rNeg * deriv (fun r : ℝ ↦ u (r, 0)) x = 0 := by
    intro x hx
    refine obliqueCornerMode_oblique_neg rPos rNeg α hx ?_
    change Real.cos (δPos - α * Real.pi) = rNeg * Real.sin (δPos - α * Real.pi)
    rw [hangle_pi, Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub,
      Real.sin_arctan, Real.cos_arctan]
    ring
  have hunif : TendstoUniformlyOn (fun r θ ↦ r ^ α * u (r * Real.cos θ, r * Real.sin θ))
      (fun θ ↦ Real.sin (δPos - α * θ)) (𝓝[>] 0) (Icc 0 Real.pi) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r) θ hθ
    dsimp [u]
    rw [obliqueCornerMode_polar δPos α hr hθ, ← mul_assoc, ← Real.rpow_add hr,
      add_neg_cancel, Real.rpow_zero, one_mul, dist_self]
    exact hε
  exact ⟨⟨hα_pos, hα_lt⟩, hpos_all, (contDiffOn_obliqueCornerMode δPos α).mono hsub_slit,
    ⟨hint_2d, hint_pos, hint_neg⟩,
    ⟨fun x y hy ↦ by rw [obliqueCornerMode_laplacian_zero δPos α hy, mul_zero],
     fun x hx ↦ obliqueCornerMode_oblique_pos rPos α hx, hob_neg⟩, hunif⟩

/-- **Higher-Eigenmode Sharpness Counterexample (Standard Lean Axioms)**:
at the second Kondratiev oblique exponent `β = 1 + α`, `v = obliqueCornerMode δPos (1 + α)`
still solves `(1 / 2) Δ v = 0` on `{y > 0}` and both oblique boundary equations
`(∂_y - r_± ∂_x) v(x, 0) = 0` on `±x > 0`, yet:
1. `v (1, 0) > 0` while `v (-1, 0) < 0` (violating nonnegativity);
2. `x ↦ v (x, 0)` is NOT integrable on `(0, R)` for any `R > 0` (violating local integrability);
3. `r ^ α * v (r, 0) → +∞` as `r → 0+` (violating bounded `r^{-α}` scaling). -/
theorem obliqueCornerMode_higher_eigenmode_sharpness {rPos rNeg R : ℝ}
    (hlt : rPos < rNeg) (hR : 0 < R) :
    let α := obliqueCornerExponent rPos rNeg
    let δPos := obliqueCornerAnglePos rPos
    let v := obliqueCornerMode δPos (1 + α)
    ((∀ x y : ℝ, 0 < y →
        (1 / 2 : ℝ) * (deriv (fun s : ℝ ↦ deriv (fun r : ℝ ↦ v (r, y)) s) x +
          deriv (fun s : ℝ ↦ deriv (fun r : ℝ ↦ v (x, r)) s) y) = 0) ∧
      (∀ x : ℝ, 0 < x →
        deriv (fun r : ℝ ↦ v (x, r)) 0 - rPos * deriv (fun r : ℝ ↦ v (r, 0)) x = 0) ∧
      (∀ x : ℝ, x < 0 →
        deriv (fun r : ℝ ↦ v (x, r)) 0 - rNeg * deriv (fun r : ℝ ↦ v (r, 0)) x = 0)) ∧
    0 < v (1, 0) ∧ v (-1, 0) < 0 ∧
    ¬ IntegrableOn (fun x : ℝ ↦ v (x, 0)) (Ioo 0 R) ∧
    Tendsto (fun r : ℝ ↦ r ^ α * v (r, 0)) (𝓝[>] 0) atTop := by
  intro α δPos v
  have hpi : 0 < Real.pi := Real.pi_pos
  have harc_lt : Real.arctan rPos < Real.arctan rNeg := Real.arctan_strictMono hlt
  have hα_pos : 0 < α := div_pos (sub_pos.mpr harc_lt) hpi
  have hangle_pi : δPos - (1 + α) * Real.pi = (Real.pi / 2 - Real.arctan rNeg) - Real.pi := by
    dsimp [δPos, α, obliqueCornerAnglePos, obliqueCornerExponent]
    rw [add_mul, one_mul, div_mul_cancel₀ _ hpi.ne']; ring
  have hob_neg : ∀ x : ℝ, x < 0 →
      deriv (fun r : ℝ ↦ v (x, r)) 0 - rNeg * deriv (fun r : ℝ ↦ v (r, 0)) x = 0 := by
    intro x hx
    refine obliqueCornerMode_oblique_neg rPos rNeg (1 + α) hx ?_
    change Real.cos (δPos - (1 + α) * Real.pi) = rNeg * Real.sin (δPos - (1 + α) * Real.pi)
    rw [hangle_pi, Real.cos_sub_pi, Real.sin_sub_pi, Real.cos_pi_div_two_sub,
      Real.sin_pi_div_two_sub, Real.sin_arctan, Real.cos_arctan]
    ring
  have hsin_δPos : 0 < Real.sin δPos := by
    dsimp [δPos, obliqueCornerAnglePos]
    rw [Real.sin_pi_div_two_sub]
    exact Real.cos_arctan_pos rPos
  have hv_pos1 : 0 < v (1, 0) := by
    have hpol := obliqueCornerMode_polar δPos (1 + α) zero_lt_one ⟨le_rfl, hpi.le⟩
    have h1 : v (1, 0) = Real.sin δPos := by
      simpa [v, Real.cos_zero, Real.sin_zero] using hpol
    rwa [h1]
  have hv_neg1 : v (-1, 0) < 0 := by
    have hpol := obliqueCornerMode_polar δPos (1 + α) zero_lt_one ⟨hpi.le, le_rfl⟩
    have hval : v (-1, 0) = -Real.cos (Real.arctan rNeg) := by
      have h1 : v (-1, 0) = Real.sin (δPos - (1 + α) * Real.pi) := by
        simpa [v, Real.cos_pi, Real.sin_pi] using hpol
      rw [h1, hangle_pi, Real.sin_sub_pi, Real.sin_pi_div_two_sub]
    rw [hval]
    exact neg_neg_of_pos (Real.cos_arctan_pos rNeg)
  have hnot_int : ¬ IntegrableOn (fun x : ℝ ↦ v (x, 0)) (Ioo 0 R) := by
    intro hint
    set M : ℝ := ∫ x in Ioo 0 R, ‖v (x, 0)‖
    set r₁ : ℝ := min (R / 2) 1
    have hr₁_pos : 0 < r₁ := lt_min (half_pos hR) zero_lt_one
    have hr₁_lt_R : r₁ < R := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hR)
    have hr₁_le_1 : r₁ ≤ 1 := min_le_right _ _
    set K : ℝ := max (M / Real.sin δPos + 1) 1
    have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    set δ : ℝ := r₁ * Real.exp (-K)
    have hδ_pos : 0 < δ := mul_pos hr₁_pos (Real.exp_pos _)
    have hδ_lt_r₁ : δ < r₁ := by
      dsimp [δ]
      exact mul_lt_of_lt_one_right hr₁_pos (Real.exp_lt_one_iff.mpr (by linarith))
    have hsub : Ioo δ r₁ ⊆ Ioo 0 R :=
      fun x hx ↦ ⟨lt_trans hδ_pos hx.1, lt_trans hx.2 hr₁_lt_R⟩
    have hmono1 : ∫ x in Ioo δ r₁, ‖v (x, 0)‖ ≤ M :=
      setIntegral_mono_set hint.norm (Eventually.of_forall fun _ ↦ norm_nonneg _)
        (Eventually.of_forall fun _ hx ↦ hsub hx)
    have hinv_int : IntervalIntegrable (fun x : ℝ ↦ x⁻¹) volume δ r₁ :=
      (continuousOn_inv₀.mono fun x hx ↦
        (lt_of_lt_of_le hδ_pos (Set.uIcc_of_le hδ_lt_r₁.le ▸ hx).1).ne').intervalIntegrable
    have hinv_eq : ∫ x in Ioo δ r₁, x⁻¹ = K := by
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hδ_lt_r₁.le,
        intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun x hx ↦ Real.hasDerivAt_log
            (lt_of_lt_of_le hδ_pos (Set.uIcc_of_le hδ_lt_r₁.le ▸ hx).1).ne')
          hinv_int]
      dsimp [δ]
      rw [Real.log_mul hr₁_pos.ne' (Real.exp_pos _).ne', Real.log_exp]
      ring
    have hinv_on : IntegrableOn (fun x : ℝ ↦ Real.sin δPos * x⁻¹) (Ioo δ r₁) :=
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le hδ_lt_r₁.le).mp hinv_int).const_mul _
    have hmono2 : Real.sin δPos * K ≤ ∫ x in Ioo δ r₁, ‖v (x, 0)‖ := by
      have h1 : ∫ x in Ioo δ r₁, Real.sin δPos * x⁻¹ = Real.sin δPos * K := by
        rw [integral_const_mul, hinv_eq]
      rw [← h1]
      refine setIntegral_mono_on hinv_on (hint.mono_set hsub).norm measurableSet_Ioo fun x hx ↦ ?_
      have hx_pos : 0 < x := lt_trans hδ_pos hx.1
      have hx_le1 : x ≤ 1 := le_trans hx.2.le hr₁_le_1
      have hpol := obliqueCornerMode_polar δPos (1 + α) hx_pos ⟨le_rfl, hpi.le⟩
      have hvx : v (x, 0) = x ^ (-(1 + α)) * Real.sin δPos := by
        simpa [v, Real.cos_zero, Real.sin_zero] using hpol
      rw [hvx, Real.norm_of_nonneg (by positivity), mul_comm (Real.sin δPos)]
      refine mul_le_mul_of_nonneg_right ?_ hsin_δPos.le
      rw [← Real.rpow_neg_one x]
      exact Real.rpow_le_rpow_of_exponent_ge hx_pos hx_le1 (by linarith)
    have hle_M : K ≤ M / Real.sin δPos :=
      (le_div_iff₀' hsin_δPos).mpr (le_trans hmono2 hmono1)
    have hgt_M : M / Real.sin δPos + 1 ≤ K := le_max_left _ _
    linarith
  have hblowup : Tendsto (fun r : ℝ ↦ r ^ α * v (r, 0)) (𝓝[>] 0) atTop := by
    have ht : Tendsto (fun r : ℝ ↦ r⁻¹ * Real.sin δPos) (𝓝[>] 0) atTop :=
      tendsto_inv_nhdsGT_zero.atTop_mul_const hsin_δPos
    refine ht.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    have hpol := obliqueCornerMode_polar δPos (1 + α) hr ⟨le_rfl, hpi.le⟩
    have hvr : v (r, 0) = r ^ (-(1 + α)) * Real.sin δPos := by
      simpa [v, Real.cos_zero, Real.sin_zero] using hpol
    rw [hvr, ← mul_assoc, ← Real.rpow_add hr,
      show α + -(1 + α) = -1 by ring, Real.rpow_neg_one]
  exact ⟨⟨fun x y hy ↦ by rw [obliqueCornerMode_laplacian_zero δPos (1 + α) hy, mul_zero],
    fun x hx ↦ obliqueCornerMode_oblique_pos rPos (1 + α) hx, hob_neg⟩,
    hv_pos1, hv_neg1, hnot_int, hblowup⟩

/-- **Half-Plane Truncation Joint-Hypothesis Witness (Standard Lean Axioms)**:
for any `rPos < rNeg` and `R > 0`, the upper-half-plane truncation
`u(x, y) = if 0 ≤ y then obliqueCornerMode δPos α (x, y) else 0` (which vanishes identically on
`{y < 0}` and has a jump discontinuity across `{y = 0, x ≠ 0}`) jointly satisfies every hypothesis
of `PaperLib.PDE.kondratiev_costabel_dauge_oblique_corner_expansion` at `(mu1, mu2) = (0, 0)` with
one-sided inward normal derivatives `derivWithin (fun r ↦ u (x, r)) (Ici 0) 0`, and achieves the
principal corner expansion with `C₀ = 1 > 0`. -/
theorem obliqueCornerMode_halfPlane_truncation_bvp {rPos rNeg R : ℝ}
    (hlt : rPos < rNeg) (hR : 0 < R) :
    let α := obliqueCornerExponent rPos rNeg
    let δPos := obliqueCornerAnglePos rPos
    let u : ℝ × ℝ → ℝ := fun q ↦ if 0 ≤ q.2 then obliqueCornerMode δPos α q else 0
    (∀ q : ℝ × ℝ, 0 ≤ q.2 → ‖q‖ < R → 0 ≤ u q) ∧
    ContDiffOn ℝ 2 u ({q : ℝ × ℝ | 0 ≤ q.2 ∧ ‖q‖ < R} \ {(0, 0)}) ∧
    IntegrableOn u {q : ℝ × ℝ | 0 < q.2 ∧ ‖q‖ < R} ∧
    IntegrableOn (fun x : ℝ ↦ u (x, 0)) (Ioo 0 R) ∧
    IntegrableOn (fun x : ℝ ↦ u (x, 0)) (Ioo (-R) 0) ∧
    (∀ x y : ℝ, 0 < y → ‖(x, y)‖ < R →
      (1 / 2 : ℝ) * (deriv (fun s : ℝ ↦ deriv (fun r : ℝ ↦ u (r, y)) s) x +
        deriv (fun s : ℝ ↦ deriv (fun r : ℝ ↦ u (x, r)) s) y) -
      ((0 : ℝ) * deriv (fun r : ℝ ↦ u (r, y)) x +
        (0 : ℝ) * deriv (fun r : ℝ ↦ u (x, r)) y) = 0) ∧
    (∀ x ∈ Ioo (0 : ℝ) R,
      derivWithin (fun r : ℝ ↦ u (x, r)) (Ici 0) 0 -
        rPos * deriv (fun r : ℝ ↦ u (r, 0)) x - 2 * (0 : ℝ) * u (x, 0) = 0) ∧
    (∀ x ∈ Ioo (-R) (0 : ℝ),
      derivWithin (fun r : ℝ ↦ u (x, r)) (Ici 0) 0 -
        rNeg * deriv (fun r : ℝ ↦ u (r, 0)) x - 2 * (0 : ℝ) * u (x, 0) = 0) ∧
    TendstoUniformlyOn
      (fun r θ ↦ r ^ α * u (r * Real.cos θ, r * Real.sin θ))
      (fun θ ↦ (1 : ℝ) * Real.sin (δPos - α * θ)) (𝓝[>] 0) (Icc 0 Real.pi) := by
  intro α δPos u
  obtain ⟨_, hpos, hcd, ⟨hint_2d, hint_pos, hint_neg⟩, ⟨hpde, hbc_pos, hbc_neg⟩, hunif⟩ :=
    obliqueCornerMode_polar_and_bvp hlt hR
  set u₀ := obliqueCornerMode δPos α
  have hnonneg : ∀ q : ℝ × ℝ, 0 ≤ q.2 → ‖q‖ < R → 0 ≤ u q := by
    intro q hq2 _
    dsimp [u]
    rw [ite_eq_left hq2]
    by_cases hq0 : q = (0, 0)
    · rw [hq0, obliqueCornerMode_zero]
    · exact (hpos q ⟨hq2, hq0⟩).le
  have hcd_u : ContDiffOn ℝ 2 u ({q : ℝ × ℝ | 0 ≤ q.2 ∧ ‖q‖ < R} \ {(0, 0)}) := by
    have hsub : {q : ℝ × ℝ | 0 ≤ q.2 ∧ ‖q‖ < R} \ {(0, 0)} ⊆
        {q : ℝ × ℝ | 0 ≤ q.2} \ {(0, 0)} := fun q hq ↦ ⟨hq.1.1, hq.2⟩
    exact (hcd.mono hsub).congr fun q hq ↦ ite_eq_left hq.1.1
  have hint_2d_u : IntegrableOn u {q : ℝ × ℝ | 0 < q.2 ∧ ‖q‖ < R} := by
    have hm : MeasurableSet {q : ℝ × ℝ | 0 < q.2 ∧ ‖q‖ < R} :=
      (measurableSet_lt measurable_const measurable_snd).inter
        (measurableSet_lt continuous_norm.measurable measurable_const)
    exact hint_2d.congr_fun (fun q hq ↦ (ite_eq_left hq.1.le).symm) hm
  have hint_pos_u : IntegrableOn (fun x : ℝ ↦ u (x, 0)) (Ioo 0 R) := by
    simpa [u] using hint_pos
  have hint_neg_u : IntegrableOn (fun x : ℝ ↦ u (x, 0)) (Ioo (-R) 0) := by
    simpa [u] using hint_neg
  have hpde_u : ∀ x y : ℝ, 0 < y → ‖(x, y)‖ < R →
      (1 / 2 : ℝ) * (deriv (fun s : ℝ ↦ deriv (fun r : ℝ ↦ u (r, y)) s) x +
        deriv (fun s : ℝ ↦ deriv (fun r : ℝ ↦ u (x, r)) s) y) -
      ((0 : ℝ) * deriv (fun r : ℝ ↦ u (r, y)) x +
        (0 : ℝ) * deriv (fun r : ℝ ↦ u (x, r)) y) = 0 := by
    intro x y hy _
    have hx_eq : (fun r : ℝ ↦ u (r, y)) = fun r : ℝ ↦ u₀ (r, y) :=
      funext fun r ↦ ite_eq_left hy.le
    have hy_ev : (fun s : ℝ ↦ deriv (fun r : ℝ ↦ u (x, r)) s) =ᶠ[𝓝 y]
        fun s : ℝ ↦ deriv (fun r : ℝ ↦ u₀ (x, r)) s := by
      filter_upwards [Ioi_mem_nhds hy] with s (hs : 0 < s)
      have hr_ev : (fun r : ℝ ↦ u (x, r)) =ᶠ[𝓝 s] fun r : ℝ ↦ u₀ (x, r) := by
        filter_upwards [Ioi_mem_nhds hs] with r (hr : 0 < r)
        exact ite_eq_left hr.le
      exact hr_ev.deriv_eq
    rw [hx_eq, hy_ev.deriv_eq]
    simpa [u₀] using hpde x y hy
  have hderivWithin_eq : ∀ x : ℝ, x ≠ 0 →
      derivWithin (fun r : ℝ ↦ u (x, r)) (Ici 0) 0 =
        deriv (fun r : ℝ ↦ u₀ (x, r)) 0 := by
    intro x hx
    have hcon : derivWithin (fun r : ℝ ↦ u (x, r)) (Ici 0) 0 =
        derivWithin (fun r : ℝ ↦ u₀ (x, r)) (Ici 0) 0 :=
      derivWithin_congr (fun r (hr : 0 ≤ r) ↦ ite_eq_left hr) (ite_eq_left le_rfl)
    rw [hcon]
    have hslit_open : IsOpen slitDomain :=
      (isOpen_lt continuous_const continuous_snd).union
        (isOpen_ne_fun continuous_fst continuous_const)
    have hdiff_pt : DifferentiableAt ℝ u₀ (x, 0) :=
      ((contDiffOn_obliqueCornerMode δPos α).differentiableOn (by norm_num)).differentiableAt
        (hslit_open.mem_nhds (Or.inr hx))
    have hdiff_r : DifferentiableAt ℝ (fun r : ℝ ↦ u₀ (x, r)) 0 :=
      hdiff_pt.comp 0 ((differentiableAt_const x).prodMk differentiableAt_id)
    exact hdiff_r.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici 0)
  have hbc_pos_u : ∀ x ∈ Ioo (0 : ℝ) R,
      derivWithin (fun r : ℝ ↦ u (x, r)) (Ici 0) 0 -
        rPos * deriv (fun r : ℝ ↦ u (r, 0)) x - 2 * (0 : ℝ) * u (x, 0) = 0 := by
    intro x hx
    have hx0 : (fun r : ℝ ↦ u (r, 0)) = fun r : ℝ ↦ u₀ (r, 0) :=
      funext fun _ ↦ ite_eq_left le_rfl
    rw [hderivWithin_eq x hx.1.ne', hx0]
    simpa [u₀] using hbc_pos x hx.1
  have hbc_neg_u : ∀ x ∈ Ioo (-R) (0 : ℝ),
      derivWithin (fun r : ℝ ↦ u (x, r)) (Ici 0) 0 -
        rNeg * deriv (fun r : ℝ ↦ u (r, 0)) x - 2 * (0 : ℝ) * u (x, 0) = 0 := by
    intro x hx
    have hx0 : (fun r : ℝ ↦ u (r, 0)) = fun r : ℝ ↦ u₀ (r, 0) :=
      funext fun _ ↦ ite_eq_left le_rfl
    rw [hderivWithin_eq x hx.2.ne, hx0]
    simpa [u₀] using hbc_neg x hx.2
  have hunif_u : TendstoUniformlyOn
      (fun r θ ↦ r ^ α * u (r * Real.cos θ, r * Real.sin θ))
      (fun θ ↦ (1 : ℝ) * Real.sin (δPos - α * θ)) (𝓝[>] 0) (Icc 0 Real.pi) := by
    rw [Metric.tendstoUniformlyOn_iff] at hunif ⊢
    intro ε hε
    filter_upwards [hunif ε hε, self_mem_nhdsWithin] with r hr (hr_pos : 0 < r) θ hθ
    have hsin : 0 ≤ r * Real.sin θ := mul_nonneg hr_pos.le (Real.sin_nonneg_of_mem_Icc hθ)
    simpa [u, ite_eq_left hsin] using hr θ hθ
  exact ⟨hnonneg, hcd_u, hint_2d_u, hint_pos_u, hint_neg_u, hpde_u, hbc_pos_u, hbc_neg_u, hunif_u⟩

/-- **Inward-Derivative Sharpness on the Upper Half-Plane Poisson Kernel (Standard Lean Axioms)**:
the upper half-plane Poisson kernel `u(x, y) = y / (x^2 + y^2)` for `y > 0` and `0` for `y ≤ 0`
is nonnegative, harmonic on `{y > 0}`, `C²` on `{y ≥ 0} \ {(0, 0)}`, locally integrable, and
vanishes along `y = 0`, yet its inward half-line normal derivative along `y = 0+` equals `(x^2)⁻¹`
for every `x ≠ 0`. Consequently it fails the inward oblique boundary condition
`derivWithin (fun r : ℝ ↦ u (x, r)) (Ici 0) 0 - rSlope * deriv (fun r : ℝ ↦ u (r, 0)) x
- 2 * mu2 * u (x, 0) = 0` for all `x ≠ 0` and all `rSlope, mu2 : ℝ`. -/
theorem poissonKernel_fails_inward_oblique_bc {x : ℝ} (hx : x ≠ 0) (rSlope mu2 : ℝ) :
    let u : ℝ × ℝ → ℝ := fun p ↦ if 0 < p.2 then p.2 / (p.1 ^ 2 + p.2 ^ 2) else 0
    derivWithin (fun r : ℝ ↦ u (x, r)) (Ici 0) 0 = (x ^ 2)⁻¹ ∧
    derivWithin (fun r : ℝ ↦ u (x, r)) (Ici 0) 0 -
      rSlope * deriv (fun r : ℝ ↦ u (r, 0)) x - 2 * mu2 * u (x, 0) ≠ 0 := by
  intro u
  have hx2 : x ^ 2 ≠ 0 := pow_ne_zero 2 hx
  have hd_g : HasDerivAt (fun r : ℝ ↦ r / (x ^ 2 + r ^ 2)) (x ^ 2)⁻¹ 0 := by
    have hden : HasDerivAt (fun r : ℝ ↦ x ^ 2 + r ^ 2) (0 + 2 * (0 : ℝ) ^ (2 - 1)) 0 :=
      (hasDerivAt_const (0 : ℝ) (x ^ 2)).add (hasDerivAt_pow 2 (0 : ℝ))
    have hdiv := (hasDerivAt_id (0 : ℝ)).div hden (by simpa using hx2)
    refine hdiv.congr_deriv ?_
    simp only [id_eq, zero_mul, sub_zero, one_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, add_zero]
    field_simp [hx2]
  have hd_u : HasDerivWithinAt (fun r : ℝ ↦ u (x, r)) (x ^ 2)⁻¹ (Ici 0) 0 := by
    refine hd_g.hasDerivWithinAt.congr (fun r hr ↦ ?_) (by simp [u])
    rcases hr.lt_or_eq with hpos | rfl
    · simp [u, hpos]
    · simp [u]
  have hdw : derivWithin (fun r : ℝ ↦ u (x, r)) (Ici 0) 0 = (x ^ 2)⁻¹ :=
    hd_u.derivWithin (uniqueDiffWithinAt_Ici 0)
  have hu0 : (fun r : ℝ ↦ u (r, 0)) = fun _ : ℝ ↦ (0 : ℝ) := by
    ext r; simp [u]
  refine ⟨hdw, ?_⟩
  rw [hdw, hu0, deriv_const]
  simpa [u] using inv_ne_zero hx2

/-- **Kondratiev--Costabel--Dauge Oblique Elliptic Corner Expansion**
(V. A. Kondratiev, *Boundary value problems for elliptic equations in domains with conical or
angular points*, *Transactions of the Moscow Mathematical Society* 16 (1967), 227–313, Theorem 1.2;
M. Costabel and M. Dauge, *Construction of corner singularities for Agmon–Douglis–Nirenberg
elliptic systems*, *Mathematische Nachrichten* 162 (1993), no. 1, 209–237,
DOI 10.1002/mana.19931620117, Section 1.d, Conclusion 1.1, Eq. (1.12)):
let `rPos < rNeg`, `mu1, mu2 : ℝ`, `R > 0`, `α = obliqueCornerExponent rPos rNeg`, and
`δPos = obliqueCornerAnglePos rPos`. Suppose `u : ℝ × ℝ → ℝ` is nonnegative on
`{q | 0 ≤ q.2 ∧ ‖q‖ < R}`, `C²` on `{q | 0 ≤ q.2 ∧ ‖q‖ < R} \ {(0, 0)}`, locally integrable on the
interior `{q | 0 < q.2 ∧ ‖q‖ < R}` and boundary rays `Ioo 0 R`, `Ioo (-R) 0`, and solves the
second-order drift-oblique elliptic boundary value problem
`(1 / 2) Δ u - (mu1 ∂_x u + mu2 ∂_y u) = 0` on `{0 < y, ‖(x, y)‖ < R}` with two-sided inward
oblique boundary conditions `∂_y^+ u(x, 0) - r_± ∂_x u(x, 0) - 2 mu2 u(x, 0) = 0` on `±x ∈ (0, R)`,
where `∂_y^+ u(x, 0) = derivWithin (fun r : ℝ ↦ u (x, r)) (Ici 0) 0` is the inward half-line normal
derivative from `{y ≥ 0}`.
Then there exists `C₀ ≥ 0` such that `r^α u(r cos θ, r sin θ) → C₀ sin(δPos - α θ)` uniformly
for `θ ∈ [0, π]` as `r → 0+`. -/
theorem kondratiev_costabel_dauge_oblique_corner_expansion
    {rPos rNeg mu1 mu2 R : ℝ} {u : ℝ × ℝ → ℝ}
    (hlt : rPos < rNeg) (hR : 0 < R)
    (hu_nonneg : ∀ q : ℝ × ℝ, 0 ≤ q.2 → ‖q‖ < R → 0 ≤ u q)
    (hu_smooth : ContDiffOn ℝ 2 u ({q : ℝ × ℝ | 0 ≤ q.2 ∧ ‖q‖ < R} \ {(0, 0)}))
    (hu_int : IntegrableOn u {q : ℝ × ℝ | 0 < q.2 ∧ ‖q‖ < R})
    (hu_int_pos : IntegrableOn (fun x : ℝ ↦ u (x, 0)) (Ioo 0 R))
    (hu_int_neg : IntegrableOn (fun x : ℝ ↦ u (x, 0)) (Ioo (-R) 0))
    (hu_pde : ∀ x y : ℝ, 0 < y → ‖(x, y)‖ < R →
      (1 / 2 : ℝ) * (deriv (fun s : ℝ ↦ deriv (fun r : ℝ ↦ u (r, y)) s) x +
        deriv (fun s : ℝ ↦ deriv (fun r : ℝ ↦ u (x, r)) s) y) -
      (mu1 * deriv (fun r : ℝ ↦ u (r, y)) x + mu2 * deriv (fun r : ℝ ↦ u (x, r)) y) = 0)
    (hu_bc_pos : ∀ x ∈ Ioo (0 : ℝ) R,
      derivWithin (fun r : ℝ ↦ u (x, r)) (Ici 0) 0 - rPos * deriv (fun r : ℝ ↦ u (r, 0)) x -
        2 * mu2 * u (x, 0) = 0)
    (hu_bc_neg : ∀ x ∈ Ioo (-R) (0 : ℝ),
      derivWithin (fun r : ℝ ↦ u (x, r)) (Ici 0) 0 - rNeg * deriv (fun r : ℝ ↦ u (r, 0)) x -
        2 * mu2 * u (x, 0) = 0) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧
      TendstoUniformlyOn
        (fun r θ ↦ r ^ (obliqueCornerExponent rPos rNeg) *
          u (r * Real.cos θ, r * Real.sin θ))
        (fun θ ↦ C₀ * Real.sin (obliqueCornerAnglePos rPos -
          obliqueCornerExponent rPos rNeg * θ))
        (𝓝[>] 0) (Icc 0 Real.pi) := by
  let Q : Set (ℝ × ℝ) := {q : ℝ × ℝ | 0 ≤ q.2 ∧ ‖q‖ < R} \ {(0, 0)}
  let Qpos : Set (ℝ × ℝ) := {q : ℝ × ℝ | 0 < q.2 ∧ ‖q‖ < R}
  let v : ℝ × ℝ → ℝ := fun q ↦ Real.exp (-2 * mu2 * q.2) * u q
  have hQpos_open : IsOpen Qpos := by
    simpa [Qpos, Set.inter_def] using
      (isOpen_lt continuous_const continuous_snd).inter (isOpen_lt continuous_norm continuous_const)
  have hQpos_sub : Qpos ⊆ Q := fun q hq ↦ ⟨⟨hq.1.le, hq.2⟩, fun h0 ↦ by
    have hq1 : 0 < q.2 := hq.1; rw [h0] at hq1; exact lt_irrefl 0 hq1⟩
  have hv_nonneg : ∀ q : ℝ × ℝ, 0 ≤ q.2 → ‖q‖ < R → 0 ≤ v q := fun q hq2 hqR ↦
    mul_nonneg (Real.exp_pos _).le (hu_nonneg q hq2 hqR)
  have hv_smooth : ContDiffOn ℝ 2 v Q :=
    ((Real.contDiff_exp.comp (contDiff_const.mul contDiff_snd)).contDiffOn).mul hu_smooth
  have hv_int : IntegrableOn v Qpos := by
    have hmeas : AEStronglyMeasurable v (volume.restrict Qpos) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_snd)).aestronglyMeasurable.mul
        hu_int.aestronglyMeasurable
    refine (hu_int.norm.const_mul (Real.exp (2 * |mu2| * R))).mono' hmeas ?_
    filter_upwards [ae_restrict_mem hQpos_open.measurableSet] with q hq
    have hq2_abs : |q.2| ≤ R := le_trans (le_max_right |q.1| |q.2|)
      (by simpa [Prod.norm_def, Real.norm_eq_abs] using hq.2.le)
    have hexp : Real.exp (-2 * mu2 * q.2) ≤ Real.exp (2 * |mu2| * R) := by
      apply Real.exp_le_exp.mpr
      calc -2 * mu2 * q.2 ≤ |-2 * mu2 * q.2| := le_abs_self _
        _ = 2 * |mu2| * |q.2| := by rw [abs_mul, abs_mul, abs_neg, abs_of_pos two_pos]
        _ ≤ 2 * |mu2| * R := mul_le_mul_of_nonneg_left hq2_abs (by positivity)
    rw [show v q = Real.exp (-2 * mu2 * q.2) * u q from rfl, norm_mul,
      Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_mul_of_nonneg_right hexp (norm_nonneg _)
  have hv_int_pos : IntegrableOn (fun x : ℝ ↦ v (x, 0)) (Ioo 0 R) := by
    simpa [v] using hu_int_pos
  have hv_int_neg : IntegrableOn (fun x : ℝ ↦ v (x, 0)) (Ioo (-R) 0) := by
    simpa [v] using hu_int_neg
  have he_deriv : ∀ y : ℝ, HasDerivAt (fun r : ℝ ↦ Real.exp (-2 * mu2 * r))
      (-2 * mu2 * Real.exp (-2 * mu2 * y)) y := fun y ↦ by
    have hlin : HasDerivAt (fun r : ℝ ↦ -2 * mu2 * r) (-2 * mu2) y := by
      simpa using (hasDerivAt_id y).const_mul (-2 * mu2)
    simpa [mul_comm] using hlin.exp
  have hv_pde : ∀ x y : ℝ, 0 < y → ‖(x, y)‖ < R →
      (1 / 2 : ℝ) * (deriv (fun s : ℝ ↦ deriv (fun r : ℝ ↦ v (r, y)) s) x +
        deriv (fun s : ℝ ↦ deriv (fun r : ℝ ↦ v (x, r)) s) y) -
      mu1 * deriv (fun r : ℝ ↦ v (r, y)) x + mu2 * deriv (fun r : ℝ ↦ v (x, r)) y = 0 := by
    intro x y hy hnorm
    have hdx1 : ∀ s : ℝ, deriv (fun r : ℝ ↦ v (r, y)) s =
        Real.exp (-2 * mu2 * y) * deriv (fun r : ℝ ↦ u (r, y)) s := fun s ↦ by
      dsimp [v]; exact deriv_const_mul_field (Real.exp (-2 * mu2 * y))
    have hdx2 : deriv (fun s : ℝ ↦ deriv (fun r : ℝ ↦ v (r, y)) s) x =
        Real.exp (-2 * mu2 * y) * deriv (fun s : ℝ ↦ deriv (fun r : ℝ ↦ u (r, y)) s) x := by
      rw [funext hdx1]; exact deriv_const_mul_field (Real.exp (-2 * mu2 * y))
    let Sx : Set ℝ := {r : ℝ | (x, r) ∈ Qpos}
    have hSx_open : IsOpen Sx := hQpos_open.preimage (continuous_const.prodMk continuous_id)
    have hu_slice_cd : ContDiffOn ℝ 2 (fun r : ℝ ↦ u (x, r)) Sx :=
      hu_smooth.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun r hr ↦ hQpos_sub hr
    have hu_slice_diff : ∀ s ∈ Sx, DifferentiableAt ℝ (fun r : ℝ ↦ u (x, r)) s := fun s hs ↦
      (hu_slice_cd.differentiableOn (by norm_num) s hs).differentiableAt (hSx_open.mem_nhds hs)
    have hdu_slice_diff : DifferentiableAt ℝ (fun s : ℝ ↦ deriv (fun r : ℝ ↦ u (x, r)) s) y := by
      have hcd1 : ContDiffOn ℝ 1 (deriv (fun r : ℝ ↦ u (x, r))) Sx := by
        simpa [deriv] using
          (hu_slice_cd.deriv_of_isOpen hSx_open (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2))
      exact (hcd1.differentiableOn one_ne_zero y ⟨hy, hnorm⟩).differentiableAt
        (hSx_open.mem_nhds ⟨hy, hnorm⟩)
    have hdy_has : ∀ s ∈ Sx, HasDerivAt (fun r : ℝ ↦ v (x, r))
        (-2 * mu2 * Real.exp (-2 * mu2 * s) * u (x, s) +
          Real.exp (-2 * mu2 * s) * deriv (fun r : ℝ ↦ u (x, r)) s) s := fun s hs ↦
      (he_deriv s).mul (hu_slice_diff s hs).hasDerivAt
    have hdy1 : deriv (fun r : ℝ ↦ v (x, r)) y =
        Real.exp (-2 * mu2 * y) * (deriv (fun r : ℝ ↦ u (x, r)) y - 2 * mu2 * u (x, y)) := by
      rw [(hdy_has y ⟨hy, hnorm⟩).deriv]; ring
    have hdy_ev : (fun s : ℝ ↦ deriv (fun r : ℝ ↦ v (x, r)) s) =ᶠ[𝓝 y]
        fun s : ℝ ↦ (-2 * mu2) * v (x, s) +
          Real.exp (-2 * mu2 * s) * deriv (fun r : ℝ ↦ u (x, r)) s := by
      filter_upwards [hSx_open.mem_nhds ⟨hy, hnorm⟩] with s hs
      rw [(hdy_has s hs).deriv]; dsimp [v]; ring
    have hdy2 : deriv (fun s : ℝ ↦ deriv (fun r : ℝ ↦ v (x, r)) s) y =
        Real.exp (-2 * mu2 * y) *
          (deriv (fun s : ℝ ↦ deriv (fun r : ℝ ↦ u (x, r)) s) y -
            4 * mu2 * deriv (fun r : ℝ ↦ u (x, r)) y + 4 * mu2 ^ 2 * u (x, y)) := by
      rw [hdy_ev.deriv_eq]
      have h1 : HasDerivAt (fun s : ℝ ↦ (-2 * mu2) * v (x, s) +
          Real.exp (-2 * mu2 * s) * deriv (fun r : ℝ ↦ u (x, r)) s) _ y :=
        ((hdy_has y ⟨hy, hnorm⟩).const_mul (-2 * mu2)).add
          ((he_deriv y).mul hdu_slice_diff.hasDerivAt)
      rw [h1.deriv]; ring
    rw [hdx2, hdx1 x, hdy2, hdy1]
    linear_combination Real.exp (-2 * mu2 * y) * hu_pde x y hy hnorm
  have hv_bc_eq : ∀ x : ℝ, x ≠ 0 → |x| < R →
      derivWithin (fun r : ℝ ↦ v (x, r)) (Ici 0) 0 =
        derivWithin (fun r : ℝ ↦ u (x, r)) (Ici 0) 0 - 2 * mu2 * u (x, 0) := by
    intro x hx hxR
    have hq_mem : (x, (0 : ℝ)) ∈ Q := ⟨⟨le_rfl, by
      rw [Prod.norm_def, max_lt_iff, Real.norm_eq_abs, Real.norm_eq_abs, abs_zero]
      exact ⟨hxR, hR⟩⟩, fun h0 ↦ hx (congr_arg Prod.fst h0)⟩
    have hu_diff_w : DifferentiableWithinAt ℝ (fun r : ℝ ↦ u (x, r)) (Ici 0) 0 := by
      have hlin : HasDerivAt (fun r : ℝ ↦ (x, r)) ((0 : ℝ), (1 : ℝ)) 0 :=
        (hasDerivAt_const (0 : ℝ) x).prodMk (hasDerivAt_id (0 : ℝ))
      have hu_fd := (hu_smooth.differentiableOn (by norm_num) (x, 0) hq_mem).hasFDerivWithinAt
      have hcomp := (hu_fd.comp_hasDerivWithinAt 0 hlin.hasDerivWithinAt
        (fun r (hr : r ∈ Ico 0 R) ↦ ⟨⟨hr.1, by
          rw [Prod.norm_def, max_lt_iff, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hr.1]
          exact ⟨hxR, hr.2⟩⟩, fun h0 ↦ hx (congr_arg Prod.fst h0)⟩))
      exact (hcomp.mono_of_mem_nhdsWithin (mem_nhdsWithin.mpr
        ⟨Iio R, isOpen_Iio, hR, fun r hr ↦ ⟨hr.2, hr.1⟩⟩)).differentiableWithinAt
    have hprod := (he_deriv 0).hasDerivWithinAt (s := Ici 0) |>.mul hu_diff_w.hasDerivWithinAt
    have hdw := hprod.derivWithin (uniqueDiffWithinAt_Ici 0)
    change derivWithin (fun r : ℝ ↦ v (x, r)) (Ici 0) 0 = _ at hdw
    rw [hdw]; simp [Real.exp_zero]; ring
  have hv_bc_pos : ∀ x ∈ Ioo (0 : ℝ) R,
      derivWithin (fun r : ℝ ↦ v (x, r)) (Ici 0) 0 - rPos * deriv (fun r : ℝ ↦ v (r, 0)) x = 0 := by
    intro x hx
    rw [hv_bc_eq x hx.1.ne' (by rw [abs_of_pos hx.1]; exact hx.2),
      show (fun r : ℝ ↦ v (r, 0)) = fun r : ℝ ↦ u (r, 0) by ext r; simp [v]]
    linear_combination hu_bc_pos x hx
  have hv_bc_neg : ∀ x ∈ Ioo (-R) (0 : ℝ),
      derivWithin (fun r : ℝ ↦ v (x, r)) (Ici 0) 0 - rNeg * deriv (fun r : ℝ ↦ v (r, 0)) x = 0 := by
    intro x hx
    rw [hv_bc_eq x hx.2.ne (by rw [abs_of_neg hx.2]; linarith [hx.1]),
      show (fun r : ℝ ↦ v (r, 0)) = fun r : ℝ ↦ u (r, 0) by ext r; simp [v]]
    linear_combination hu_bc_neg x hx
  obtain ⟨C₀, hC₀_nonneg, hv_unif⟩ := obliqueCorner_pureOblique_expansion hlt hR
    hv_nonneg hv_smooth hv_int hv_int_pos hv_int_neg hv_pde hv_bc_pos hv_bc_neg
  refine ⟨C₀, hC₀_nonneg, ?_⟩
  rw [Metric.tendstoUniformlyOn_iff] at hv_unif ⊢
  intro ε hε
  set M_e : ℝ := Real.exp (2 * |mu2|)
  have hMe_pos : 0 < M_e := Real.exp_pos _
  set η₁ : ℝ := ε / (2 * M_e)
  have hη₁_pos : 0 < η₁ := div_pos hε (by positivity)
  have hexp_lim : Tendsto (fun r : ℝ ↦ Real.exp (2 * |mu2| * r) - 1) (𝓝[>] 0) (𝓝 0) := by
    have hcont : Continuous (fun r : ℝ ↦ Real.exp (2 * |mu2| * r) - 1) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).sub continuous_const
    simpa using (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  set η₂ : ℝ := ε / (2 * (C₀ + 1))
  have hη₂_pos : 0 < η₂ := div_pos hε (by positivity)
  filter_upwards [hv_unif η₁ hη₁_pos, Ioo_mem_nhdsGT zero_lt_one,
    hexp_lim.eventually (Metric.ball_mem_nhds 0 hη₂_pos)] with r hr ⟨hr_pos, hr_lt1⟩ hexp_r θ hθ
  have hsin_abs : |Real.sin θ| ≤ 1 := Real.abs_sin_le_one θ
  have ht_abs : |2 * mu2 * (r * Real.sin θ)| ≤ 2 * |mu2| * r := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos two_pos, abs_of_pos hr_pos]
    calc 2 * |mu2| * (r * |Real.sin θ|) ≤ 2 * |mu2| * (r * 1) := by gcongr
      _ = 2 * |mu2| * r := by ring
  have hexp_le : Real.exp (2 * mu2 * (r * Real.sin θ)) ≤ M_e := by
    apply Real.exp_le_exp.mpr
    calc 2 * mu2 * (r * Real.sin θ) ≤ |2 * mu2 * (r * Real.sin θ)| := le_abs_self _
      _ ≤ 2 * |mu2| * r := ht_abs
      _ ≤ 2 * |mu2| * 1 := by gcongr
      _ = 2 * |mu2| := mul_one _
  have hexp_sub_le : |Real.exp (2 * mu2 * (r * Real.sin θ)) - 1| ≤
      Real.exp (2 * |mu2| * r) - 1 := by
    set t : ℝ := 2 * mu2 * (r * Real.sin θ)
    set s : ℝ := 2 * |mu2| * r
    have hts : |t| ≤ s := ht_abs
    rw [abs_le]
    constructor
    · have h1 : Real.exp (-s) ≤ Real.exp t := Real.exp_le_exp.mpr (by linarith [(abs_le.mp hts).1])
      have h2 : 2 - Real.exp s ≤ Real.exp (-s) := by
        rw [Real.exp_neg, ← mul_le_mul_iff_right₀ (Real.exp_pos s),
          mul_inv_cancel₀ (Real.exp_pos s).ne']
        nlinarith [sq_nonneg (Real.exp s - 1)]
      linarith
    · linarith [Real.exp_le_exp.mpr (by linarith [(abs_le.mp hts).2] : t ≤ s)]
  have hexp_small : |Real.exp (2 * mu2 * (r * Real.sin θ)) - 1| < η₂ := by
    have hball : |Real.exp (2 * |mu2| * r) - 1| < η₂ := by
      simpa [Metric.mem_ball, Real.dist_eq] using hexp_r
    exact lt_of_le_of_lt hexp_sub_le ((le_abs_self _).trans_lt hball)
  have huv : u (r * Real.cos θ, r * Real.sin θ) =
      Real.exp (2 * mu2 * (r * Real.sin θ)) * v (r * Real.cos θ, r * Real.sin θ) := by
    dsimp [v]
    rw [← mul_assoc, ← Real.exp_add, show 2 * mu2 * (r * Real.sin θ) + -2 * mu2 * (r * Real.sin θ) =
      0 by ring, Real.exp_zero, one_mul]
  have hα_def : obliqueCornerExponent rPos rNeg = (Real.arctan rNeg - Real.arctan rPos) / Real.pi :=
    rfl
  have hδ_def : obliqueCornerAnglePos rPos = Real.pi / 2 - Real.arctan rPos := rfl
  set A : ℝ := C₀ * Real.sin (obliqueCornerAnglePos rPos - obliqueCornerExponent rPos rNeg * θ)
  set V : ℝ := r ^ obliqueCornerExponent rPos rNeg * v (r * Real.cos θ, r * Real.sin θ)
  set E : ℝ := Real.exp (2 * mu2 * (r * Real.sin θ))
  have hV_dist : |A - V| < η₁ := by
    simpa [A, V, hα_def, hδ_def, Real.dist_eq] using hr θ hθ
  have hA_le : |A| ≤ C₀ := by
    dsimp [A]
    rw [abs_mul, abs_of_nonneg hC₀_nonneg]
    calc C₀ * |Real.sin _| ≤ C₀ * 1 := mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) hC₀_nonneg
      _ = C₀ := mul_one _
  have hdiff : A - r ^ obliqueCornerExponent rPos rNeg * u (r * Real.cos θ, r * Real.sin θ) =
      E * (A - V) - (E - 1) * A := by
    dsimp [V, E]; rw [huv]; ring
  rw [Real.dist_eq, hdiff]
  have htri : |E * (A - V) - (E - 1) * A| ≤ E * |A - V| + |E - 1| * |A| := by
    calc |E * (A - V) - (E - 1) * A| ≤ |E * (A - V)| + |(E - 1) * A| := abs_sub _ _
      _ = E * |A - V| + |E - 1| * |A| := by
        rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
  have h1 : E * |A - V| < ε / 2 := by
    calc E * |A - V| ≤ M_e * |A - V| := mul_le_mul_of_nonneg_right hexp_le (abs_nonneg _)
      _ < M_e * η₁ := mul_lt_mul_of_pos_left hV_dist hMe_pos
      _ = ε / 2 := by dsimp [η₁]; field_simp [hMe_pos.ne']
  have h2 : |E - 1| * |A| < ε / 2 := by
    calc |E - 1| * |A| ≤ |E - 1| * (C₀ + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
      _ < η₂ * (C₀ + 1) := mul_lt_mul_of_pos_right hexp_small (by positivity)
      _ = ε / 2 := by dsimp [η₂]; field_simp [show C₀ + 1 ≠ 0 by positivity]
  linarith

/-- Nonzero-drift joint-hypothesis witness (standard Lean axioms): for arbitrary `rPos < rNeg`,
`mu1, mu2 : ℝ`, and `R > 0`, `u(x, y) = exp(2 * mu2 * y)` jointly satisfies every hypothesis of
`PaperLib.PDE.kondratiev_costabel_dauge_oblique_corner_expansion` with principal coefficient
`C₀ = 0`. -/
private theorem expDrift_satisfies_oblique_corner_bvp {rPos rNeg mu1 mu2 R : ℝ}
    (hlt : rPos < rNeg) (_hR : 0 < R) :
    let u : ℝ × ℝ → ℝ := fun q ↦ Real.exp (2 * mu2 * q.2)
    (∀ q : ℝ × ℝ, 0 ≤ q.2 → ‖q‖ < R → 0 ≤ u q) ∧
    ContDiffOn ℝ 2 u ({q : ℝ × ℝ | 0 ≤ q.2 ∧ ‖q‖ < R} \ {(0, 0)}) ∧
    IntegrableOn u {q : ℝ × ℝ | 0 < q.2 ∧ ‖q‖ < R} ∧
    IntegrableOn (fun x : ℝ ↦ u (x, 0)) (Ioo 0 R) ∧
    IntegrableOn (fun x : ℝ ↦ u (x, 0)) (Ioo (-R) 0) ∧
    (∀ x y : ℝ, 0 < y → ‖(x, y)‖ < R →
      (1 / 2 : ℝ) * (deriv (fun s : ℝ ↦ deriv (fun r : ℝ ↦ u (r, y)) s) x +
        deriv (fun s : ℝ ↦ deriv (fun r : ℝ ↦ u (x, r)) s) y) -
      (mu1 * deriv (fun r : ℝ ↦ u (r, y)) x + mu2 * deriv (fun r : ℝ ↦ u (x, r)) y) = 0) ∧
    (∀ x ∈ Ioo (0 : ℝ) R,
      derivWithin (fun r : ℝ ↦ u (x, r)) (Ici 0) 0 - rPos * deriv (fun r : ℝ ↦ u (r, 0)) x -
        2 * mu2 * u (x, 0) = 0) ∧
    (∀ x ∈ Ioo (-R) (0 : ℝ),
      derivWithin (fun r : ℝ ↦ u (x, r)) (Ici 0) 0 - rNeg * deriv (fun r : ℝ ↦ u (r, 0)) x -
        2 * mu2 * u (x, 0) = 0) ∧
    TendstoUniformlyOn
      (fun r θ ↦ r ^ (obliqueCornerExponent rPos rNeg) *
        u (r * Real.cos θ, r * Real.sin θ))
      (fun θ ↦ (0 : ℝ) * Real.sin (obliqueCornerAnglePos rPos -
        obliqueCornerExponent rPos rNeg * θ))
      (𝓝[>] 0) (Icc 0 Real.pi) := by
  intro u
  have hcd_all : ContDiff ℝ 2 u :=
    Real.contDiff_exp.comp (contDiff_const.mul contDiff_snd)
  have hd1 : ∀ y : ℝ, HasDerivAt (fun r : ℝ ↦ Real.exp (2 * mu2 * r))
      (2 * mu2 * Real.exp (2 * mu2 * y)) y := fun y ↦ by
    have hlin : HasDerivAt (fun r : ℝ ↦ 2 * mu2 * r) (2 * mu2) y := by
      simpa using (hasDerivAt_id y).const_mul (2 * mu2)
    simpa [mul_comm] using hlin.exp
  have hd1_eq : ∀ y : ℝ, deriv (fun r : ℝ ↦ Real.exp (2 * mu2 * r)) y =
      2 * mu2 * Real.exp (2 * mu2 * y) := fun y ↦ (hd1 y).deriv
  have hd2_eq : ∀ y : ℝ, deriv (fun s : ℝ ↦ deriv (fun r : ℝ ↦ Real.exp (2 * mu2 * r)) s) y =
      4 * mu2 ^ 2 * Real.exp (2 * mu2 * y) := fun y ↦ by
    have hfun : (fun s : ℝ ↦ deriv (fun r : ℝ ↦ Real.exp (2 * mu2 * r)) s) =
        fun s : ℝ ↦ 2 * mu2 * Real.exp (2 * mu2 * s) := funext hd1_eq
    rw [hfun, ((hd1 y).const_mul (2 * mu2)).deriv]
    ring
  have hint_2d : IntegrableOn u {q : ℝ × ℝ | 0 < q.2 ∧ ‖q‖ < R} := by
    have hsub : {q : ℝ × ℝ | 0 < q.2 ∧ ‖q‖ < R} ⊆ Icc (-R) R ×ˢ Icc (-R) R := fun q hq ↦ by
      have h1 : |q.1| ≤ R := le_trans (le_max_left _ _) (by simpa [Prod.norm_def] using hq.2.le)
      have h2 : |q.2| ≤ R := le_trans (le_max_right _ _) (by simpa [Prod.norm_def] using hq.2.le)
      exact ⟨abs_le.mp h1, abs_le.mp h2⟩
    exact (hcd_all.continuous.continuousOn.integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)).mono_set hsub
  have hint_pos : IntegrableOn (fun x : ℝ ↦ u (x, 0)) (Ioo 0 R) := by
    have hconst : (fun x : ℝ ↦ u (x, 0)) = fun _ ↦ (1 : ℝ) := by ext x; simp [u]
    rw [hconst]
    exact integrableOn_const (by simp)
  have hint_neg : IntegrableOn (fun x : ℝ ↦ u (x, 0)) (Ioo (-R) 0) := by
    have hconst : (fun x : ℝ ↦ u (x, 0)) = fun _ ↦ (1 : ℝ) := by ext x; simp [u]
    rw [hconst]
    exact integrableOn_const (by simp)
  have hpde : ∀ x y : ℝ, 0 < y → ‖(x, y)‖ < R →
      (1 / 2 : ℝ) * (deriv (fun s : ℝ ↦ deriv (fun r : ℝ ↦ u (r, y)) s) x +
        deriv (fun s : ℝ ↦ deriv (fun r : ℝ ↦ u (x, r)) s) y) -
      (mu1 * deriv (fun r : ℝ ↦ u (r, y)) x + mu2 * deriv (fun r : ℝ ↦ u (x, r)) y) = 0 := by
    intro x y _ _
    have hdx0 : ∀ s : ℝ, deriv (fun r : ℝ ↦ u (r, y)) s = 0 := fun s ↦ by
      dsimp [u]; exact deriv_const s _
    have hdxx0 : deriv (fun s : ℝ ↦ deriv (fun r : ℝ ↦ u (r, y)) s) x = 0 := by
      simp [hdx0]
    rw [hdxx0, hdx0 x, hd2_eq y, hd1_eq y]
    ring
  have hdw0 : ∀ x : ℝ, derivWithin (fun r : ℝ ↦ u (x, r)) (Ici 0) 0 = 2 * mu2 := fun x ↦ by
    simpa [u] using (hd1 0).hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici 0)
  have hbc : ∀ (rSlope x : ℝ),
      derivWithin (fun r : ℝ ↦ u (x, r)) (Ici 0) 0 - rSlope * deriv (fun r : ℝ ↦ u (r, 0)) x -
        2 * mu2 * u (x, 0) = 0 := fun rSlope x ↦ by
    have hdx0 : deriv (fun r : ℝ ↦ u (r, 0)) x = 0 := by
      dsimp [u]; exact deriv_const x _
    rw [hdw0 x, hdx0]
    simp [u]
  have hα_pos : 0 < obliqueCornerExponent rPos rNeg :=
    div_pos (sub_pos.mpr (Real.arctan_strictMono hlt)) Real.pi_pos
  have hunif : TendstoUniformlyOn
      (fun r θ ↦ r ^ (obliqueCornerExponent rPos rNeg) *
        u (r * Real.cos θ, r * Real.sin θ))
      (fun θ ↦ (0 : ℝ) * Real.sin (obliqueCornerAnglePos rPos -
        obliqueCornerExponent rPos rNeg * θ))
      (𝓝[>] 0) (Icc 0 Real.pi) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    set M : ℝ := Real.exp (2 * |mu2|)
    have ht : Tendsto (fun r : ℝ ↦ r ^ (obliqueCornerExponent rPos rNeg) * M) (𝓝[>] 0) (𝓝 0) := by
      have h0 : Tendsto (fun r : ℝ ↦ r ^ (obliqueCornerExponent rPos rNeg)) (𝓝[>] 0) (𝓝 0) :=
        ((Real.continuousAt_rpow_const 0 _ (Or.inr hα_pos.le)).tendsto.mono_left
          nhdsWithin_le_nhds).trans (by rw [Real.zero_rpow hα_pos.ne'])
      simpa using h0.mul_const M
    filter_upwards [ht.eventually (gt_mem_nhds hε), Ioo_mem_nhdsGT zero_lt_one]
      with r hr ⟨hr_pos, hr_lt1⟩ θ _
    rw [zero_mul, dist_zero_left, Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hr_pos.le _)
      (Real.exp_pos _).le)]
    have hexp_le : u (r * Real.cos θ, r * Real.sin θ) ≤ M := by
      dsimp [u, M]
      apply Real.exp_le_exp.mpr
      have hsin_le1 : |r * Real.sin θ| ≤ 1 := by
        rw [abs_mul, abs_of_pos hr_pos]
        calc r * |Real.sin θ| ≤ 1 * 1 := mul_le_mul hr_lt1.le (Real.abs_sin_le_one θ)
              (abs_nonneg _) zero_le_one
          _ = 1 := one_mul 1
      calc 2 * mu2 * (r * Real.sin θ) ≤ |2 * mu2 * (r * Real.sin θ)| := le_abs_self _
        _ = 2 * |mu2| * |r * Real.sin θ| := by rw [abs_mul, abs_mul, abs_of_pos two_pos]
        _ ≤ 2 * |mu2| * 1 := mul_le_mul_of_nonneg_left hsin_le1 (by positivity)
        _ = 2 * |mu2| := mul_one _
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hexp_le (Real.rpow_nonneg hr_pos.le _)) hr
  exact ⟨fun q _ _ ↦ (Real.exp_pos _).le, hcd_all.contDiffOn, hint_2d, hint_pos, hint_neg,
    hpde, fun x _ ↦ hbc rPos x, fun x _ ↦ hbc rNeg x, hunif⟩

end PaperLib.PDE
