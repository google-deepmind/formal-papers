module

public import PaperLib.Analysis.SpecialFunctions.HyperbolicCotangent
public import TauCeti.Analysis.SpecialFunctions.Polylogarithm.Basic

import PaperLib.Analysis.SpecialFunctions.ComplexTrilogarithm
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Hyperbolic Trilogarithm Potential

This module defines the hyperbolic trilogarithm potential
`Complex.cothPotential z = z ^ 3 / 6 - (1 / 4 : ℂ) * TauCeti.Polylog.polylog 3 (exp (-2 * z))`
and develops its analytic properties, derivatives, and reflection discrepancy:
* analyticity and $C^m$-smoothness on
  $\{z \in \mathbb{C} : 1 - e^{-2z} \in \mathbb{C} \setminus (-\infty, 0]\}$;
* first, second, and third complex derivatives culminating in
  `iteratedDeriv 3 Complex.cothPotential z = Complex.coth z`, plus general and specialized scaled
  second-derivative identities;
* quadratic reflection discrepancies $f(z) - f(-z)$ on the horizontal strips
  $0 < \mathrm{Im}\,z < \pi/2$ and $-\pi/2 < \mathrm{Im}\,z < 0$ and on arbitrary connected open
  slit domains;
* concrete third-derivative and reflection-discrepancy evaluations.

## Main declarations

* `Complex.cothPotential`, `Complex.cothPotential_def`, `Complex.cothPotential_zero`
* `Complex.analyticAt_cothPotential`, `Complex.contDiffAt_cothPotential`,
  `Complex.hasDerivAt_cothPotential`, `Complex.hasDerivAt_cothPotential_deriv`,
  `Complex.hasDerivAt_cothPotential_deriv_deriv`, `Complex.iteratedDeriv_three_cothPotential`,
  `Complex.hasDerivAt_deriv_const_mul_cothPotential_mul`,
  `Complex.hasDerivAt_scaled_cothPotential_second`
* `Complex.cothPotential_sub_cothPotential_neg_of_im_pos`,
  `Complex.cothPotential_sub_cothPotential_neg_of_im_neg`,
  `Complex.cothPotential_sub_cothPotential_neg_of_slit`
* `Complex.cothPotential_three_deriv_one_ne_zero`,
  `Complex.cothPotential_sub_cothPotential_neg_pi_div_four_mul_I`

## References

* Misha Feigin, Leo Kaminski, Ian A.B. Strachan, *Legendre transforms for type $A_{n}$ and
  $B_{n}$ $\vee$-systems*, arXiv:2407.20349 (2024) (source licensed under CC BY 4.0).
-/

public section

namespace Complex

open Filter Set
open scoped ContDiff Topology

/-! ### Definition and Basic Properties -/

/-- The hyperbolic trilogarithm potential
$f(z) = \frac{z^3}{6} - \frac{1}{4}\,\mathrm{Li}_3(e^{-2z})$, satisfying $f'''(z) = \coth z$
away from the branch cut $1 - e^{-2z} \in (-\infty, 0]$. -/
noncomputable def cothPotential (z : ℂ) : ℂ :=
  z ^ 3 / 6 - (1 / 4 : ℂ) * TauCeti.Polylog.polylog 3 (exp (-2 * z))

/-- Definitional unfolding of `Complex.cothPotential`. -/
theorem cothPotential_def (z : ℂ) :
    cothPotential z = z ^ 3 / 6 - (1 / 4 : ℂ) * TauCeti.Polylog.polylog 3 (exp (-2 * z)) := by
  rfl

/-- Origin value of `Complex.cothPotential`: $f(0) = -\frac{1}{4}\mathrm{Li}_3(1)$. -/
@[simp, grind =]
theorem cothPotential_zero : cothPotential 0 = -(1 / 4 : ℂ) * TauCeti.Polylog.polylog 3 1 := by
  simp [cothPotential_def]

/-! ### Analyticity and Derivatives -/

/-- Complex analyticity of `Complex.cothPotential` whenever
$1 - e^{-2z} \in \mathbb{C} \setminus (-\infty, 0]$. -/
theorem analyticAt_cothPotential {z : ℂ} (hz : 1 - exp (-2 * z) ∈ slitPlane) :
    AnalyticAt ℂ cothPotential z := by
  rw [show cothPotential = fun w : ℂ ↦
      w ^ 3 / 6 - (1 / 4 : ℂ) * TauCeti.Polylog.polylog 3 (exp (-2 * w)) from
    funext cothPotential_def]
  have hexp : AnalyticAt ℂ (fun w : ℂ ↦ exp (-2 * w)) z :=
    (differentiable_exp.analyticAt _).comp (analyticAt_const.mul analyticAt_id)
  have hpoly : AnalyticAt ℂ (fun w : ℂ ↦ TauCeti.Polylog.polylog 3 (exp (-2 * w))) z :=
    AnalyticAt.comp (g := TauCeti.Polylog.polylog 3) (f := fun w : ℂ ↦ exp (-2 * w))
      (TauCeti.Polylog.analyticAt_polylog_three hz) hexp
  exact ((analyticAt_id.pow 3).div analyticAt_const (by norm_num)).sub
    (analyticAt_const.mul hpoly)

/-- Arbitrary-order $C^m$ regularity of `Complex.cothPotential` whenever
$1 - e^{-2z} \in \mathbb{C} \setminus (-\infty, 0]$. -/
theorem contDiffAt_cothPotential {z : ℂ} (hz : 1 - exp (-2 * z) ∈ slitPlane) {m : ℕ∞ω} :
    ContDiffAt ℂ m cothPotential z :=
  (analyticAt_cothPotential hz).contDiffAt

/-- First complex derivative of `Complex.cothPotential`:
$f'(z) = \frac{z^2}{2} + \frac{1}{2}\mathrm{Li}_2(e^{-2z})$ whenever
$1 - e^{-2z} \in \mathbb{C} \setminus (-\infty, 0]$. -/
theorem hasDerivAt_cothPotential {z : ℂ} (hz : 1 - exp (-2 * z) ∈ slitPlane) :
    HasDerivAt cothPotential
      (z ^ 2 / 2 + (1 / 2 : ℂ) * TauCeti.Polylog.polylog 2 (exp (-2 * z))) z := by
  rw [show cothPotential = fun w : ℂ ↦
      w ^ 3 / 6 - (1 / 4 : ℂ) * TauCeti.Polylog.polylog 3 (exp (-2 * w)) from
    funext cothPotential_def]
  have h1 := (hasDerivAt_pow 3 z).div_const 6
  have hlin : HasDerivAt (fun w : ℂ ↦ -2 * w) (-2) z := by
    simpa using (hasDerivAt_id z).const_mul (-2 : ℂ)
  have h2 := ((TauCeti.Polylog.hasDerivAt_polylog_three_exp hz).comp z hlin).const_mul (1 / 4 : ℂ)
  refine (h1.sub h2).congr_deriv ?_; ring

private lemma isOpen_slitExp (κ : ℂ) :
    IsOpen {w : ℂ | 1 - exp (-κ * w) ∈ slitPlane} :=
  isOpen_slitPlane.preimage
    (continuous_const.sub (continuous_exp.comp (continuous_const.mul continuous_id)))

/-- Second complex derivative of `Complex.cothPotential`:
$f''(z) = z + \log(1 - e^{-2z})$ whenever
$1 - e^{-2z} \in \mathbb{C} \setminus (-\infty, 0]$. -/
theorem hasDerivAt_cothPotential_deriv {z : ℂ} (hz : 1 - exp (-2 * z) ∈ slitPlane) :
    HasDerivAt (deriv cothPotential) (z + log (1 - exp (-2 * z))) z := by
  have hev : deriv cothPotential =ᶠ[𝓝 z]
      fun w ↦ w ^ 2 / 2 + (1 / 2 : ℂ) * TauCeti.Polylog.polylog 2 (exp (-2 * w)) := by
    filter_upwards [(isOpen_slitExp 2).mem_nhds hz] with w hw
    exact (hasDerivAt_cothPotential hw).deriv
  have h1 : HasDerivAt (fun w : ℂ ↦ w ^ 2 / 2) z z :=
    ((hasDerivAt_pow 2 z).div_const 2).congr_deriv (by simp)
  have hlin : HasDerivAt (fun w : ℂ ↦ -2 * w) (-2) z := by
    simpa using (hasDerivAt_id z).const_mul (-2 : ℂ)
  have h2 := ((TauCeti.Polylog.hasDerivAt_polylog_two_exp hz).comp z hlin).const_mul (1 / 2 : ℂ)
  exact ((h1.add h2).congr_of_eventuallyEq hev).congr_deriv (by ring)

private lemma one_sub_exp_neg_two_eq (z : ℂ) :
    1 - exp (-2 * z) = 2 * exp (-z) * sinh z := by
  rw [← show exp (-z) * exp z = 1 by rw [← exp_add, neg_add_cancel]; simp,
    ← show exp (-z) * exp (-z) = exp (-2 * z) by rw [← exp_add]; congr 1; ring,
    ← mul_sub, ← two_sinh]; ring

private lemma one_add_exp_neg_two_eq (z : ℂ) :
    1 + exp (-2 * z) = 2 * exp (-z) * cosh z := by
  rw [← show exp (-z) * exp z = 1 by rw [← exp_add, neg_add_cancel]; simp,
    ← show exp (-z) * exp (-z) = exp (-2 * z) by rw [← exp_add]; congr 1; ring,
    ← mul_add, ← two_cosh]; ring

/-- Third complex derivative of `Complex.cothPotential` in `HasDerivAt` form:
$\frac{\mathrm{d}}{\mathrm{d}z} f''(z) = \coth z$ whenever
$1 - e^{-2z} \in \mathbb{C} \setminus (-\infty, 0]$. -/
theorem hasDerivAt_cothPotential_deriv_deriv {z : ℂ} (hz : 1 - exp (-2 * z) ∈ slitPlane) :
    HasDerivAt (deriv (deriv cothPotential)) (coth z) z := by
  have hev : deriv (deriv cothPotential) =ᶠ[𝓝 z] fun w ↦ w + log (1 - exp (-2 * w)) := by
    filter_upwards [(isOpen_slitExp 2).mem_nhds hz] with w hw
    exact (hasDerivAt_cothPotential_deriv hw).deriv
  have hexp : HasDerivAt (fun w : ℂ ↦ 1 - exp (-2 * w)) (-((-2 : ℂ) * exp (-2 * z))) z := by
    have hlin : HasDerivAt (fun w : ℂ ↦ -2 * w) (-2) z := by
      simpa using (hasDerivAt_id z).const_mul (-2 : ℂ)
    exact ((hasDerivAt_exp (-2 * z)).comp z hlin |>.const_sub (1 : ℂ)).congr_deriv (by ring)
  have hlog := (hasDerivAt_id z).add (hexp.clog hz)
  refine (hlog.congr_of_eventuallyEq hev).congr_deriv ?_
  have hne : 1 - exp (-2 * z) ≠ 0 := slitPlane_ne_zero hz
  have hsh : sinh z ≠ 0 := fun h ↦ by
    apply hne; rw [one_sub_exp_neg_two_eq, h, mul_zero]
  rw [one_add_div hne, show (1 - exp (-2 * z)) + -((-2 : ℂ) * exp (-2 * z)) =
      1 + exp (-2 * z) by ring,
    one_add_exp_neg_two_eq, one_sub_exp_neg_two_eq, coth_eq_cosh_div_sinh]
  field_simp [exp_ne_zero (-z), hsh]

/-- Iterated third derivative of `Complex.cothPotential`:
`iteratedDeriv 3 cothPotential z = Complex.coth z` whenever
$1 - e^{-2z} \in \mathbb{C} \setminus (-\infty, 0]$. -/
theorem iteratedDeriv_three_cothPotential {z : ℂ} (hz : 1 - exp (-2 * z) ∈ slitPlane) :
    iteratedDeriv 3 cothPotential z = coth z := by
  rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one]
  exact (hasDerivAt_cothPotential_deriv_deriv hz).deriv

/-- General scaled second-derivative identity for `Complex.cothPotential`:
$\frac{\mathrm{d}^2}{\mathrm{d}w^2}\bigl(c\,f(a w)\bigr) =
c a^2 \bigl(a z + \log(1 - e^{-2 a z})\bigr)$ at $w = z$ whenever
$1 - e^{-2 a z} \in \mathbb{C} \setminus (-\infty, 0]$. -/
theorem hasDerivAt_deriv_const_mul_cothPotential_mul {c a z : ℂ}
    (hz : 1 - exp (-2 * (a * z)) ∈ slitPlane) :
    HasDerivAt (deriv (fun w ↦ c * cothPotential (a * w)))
      (c * a ^ 2 * (a * z + log (1 - exp (-2 * (a * z))))) z := by
  have hev : deriv (fun w ↦ c * cothPotential (a * w)) =ᶠ[𝓝 z]
      fun w ↦ c * a * deriv cothPotential (a * w) := by
    have hopen : IsOpen {w : ℂ | 1 - exp (-2 * (a * w)) ∈ slitPlane} :=
      (isOpen_slitExp 2).preimage
        (show Continuous (fun w : ℂ ↦ a * w) from continuous_const.mul continuous_id)
    filter_upwards [hopen.mem_nhds hz] with w hw
    have hlin : HasDerivAt (fun u : ℂ ↦ a * u) a w := by
      simpa using (hasDerivAt_id w).const_mul a
    have hcomp := ((hasDerivAt_cothPotential hw).comp w hlin).const_mul c
    change HasDerivAt (fun u : ℂ ↦ c * cothPotential (a * u)) _ w at hcomp
    rw [hcomp.deriv, (hasDerivAt_cothPotential hw).deriv]
    ring
  have hlin : HasDerivAt (fun w : ℂ ↦ a * w) a z := by
    simpa using (hasDerivAt_id z).const_mul a
  have h2 := ((hasDerivAt_cothPotential_deriv hz).comp z hlin).const_mul (c * a)
  exact (h2.congr_of_eventuallyEq hev).congr_deriv (by ring)

/-- Scaled second-derivative identity for `Complex.cothPotential`:
$\frac{\mathrm{d}^2}{\mathrm{d}w^2}\bigl(8\,f(\kappa w / 2)\bigr) =
\kappa^3 z + 2\kappa^2\log(1 - e^{-\kappa z})$ at $w = z$ whenever
$1 - e^{-\kappa z} \in \mathbb{C} \setminus (-\infty, 0]$. -/
theorem hasDerivAt_scaled_cothPotential_second {κ z : ℂ} (hz : 1 - exp (-κ * z) ∈ slitPlane) :
    HasDerivAt (deriv (fun w ↦ 8 * cothPotential (κ * w / 2)))
      (κ ^ 3 * z + 2 * κ ^ 2 * log (1 - exp (-κ * z))) z := by
  have hz' : 1 - exp (-2 * (κ / 2 * z)) ∈ slitPlane := by
    rw [show -2 * (κ / 2 * z) = -κ * z by ring]
    exact hz
  have h := hasDerivAt_deriv_const_mul_cothPotential_mul (c := 8) (a := κ / 2) hz'
  have hfn : (fun w ↦ 8 * cothPotential (κ * w / 2)) =
      fun w ↦ 8 * cothPotential (κ / 2 * w) := by
    funext w
    rw [show κ * w / 2 = κ / 2 * w by ring]
  rw [hfn]
  refine h.congr_deriv ?_
  rw [show -2 * (κ / 2 * z) = -κ * z by ring]
  ring

/-! ### Quadratic Reflection Discrepancy -/

private lemma cothPotential_sub_cothPotential_neg_of_log_eq {z s : ℂ}
    (hs : -exp (-2 * z) ∈ slitPlane) (hlog : log (-exp (-2 * z)) = -2 * z + s) :
    cothPotential z - cothPotential (-z) =
      z ^ 3 / 3 - (1 / 4 : ℂ) *
        (-(1 / 6 : ℂ) * (-2 * z + s) ^ 3 - (Real.pi ^ 2 / 6 : ℂ) * (-2 * z + s)) := by
  have hinv := TauCeti.Polylog.polylog_three_sub_polylog_three_inv hs
  rw [show (exp (-2 * z))⁻¹ = exp (2 * z) by rw [← exp_neg]; ring_nf, hlog] at hinv
  rw [cothPotential_def, cothPotential_def, show -2 * (-z) = 2 * z by ring]
  linear_combination -(1 / 4 : ℂ) * hinv

/-- Quadratic reflection discrepancy on the upper strip $0 < \mathrm{Im}\,z < \pi/2$:
$f(z) - f(-z) = \frac{i\pi}{2} z^2 + \frac{\pi^2}{6} z$. -/
theorem cothPotential_sub_cothPotential_neg_of_im_pos {z : ℂ}
    (hz0 : 0 < z.im) (hz1 : z.im < Real.pi / 2) :
    cothPotential z - cothPotential (-z) =
      (Real.pi * I / 2 : ℂ) * z ^ 2 + (Real.pi ^ 2 / 6 : ℂ) * z := by
  have hsin : 0 < Real.sin (2 * z.im) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have him_eq : (-2 * z).im = -(2 * z.im) := by simp
  have hslit : -exp (-2 * z) ∈ slitPlane := by
    right
    rw [neg_im, exp_im, him_eq, Real.sin_neg]
    exact neg_ne_zero.mpr (mul_ne_zero (Real.exp_pos _).ne' (neg_ne_zero.mpr hsin.ne'))
  have hlog : log (-exp (-2 * z)) = -2 * z + Real.pi * I := by
    rw [← show exp (-2 * z + Real.pi * I) = -exp (-2 * z) by
      rw [exp_add, exp_pi_mul_I, mul_neg_one]]
    refine log_exp ?_ ?_ <;> · simp; linarith
  have hI3 : I ^ 3 = -I := by rw [pow_succ, I_sq]; ring
  rw [cothPotential_sub_cothPotential_neg_of_log_eq hslit hlog]
  ring_nf; rw [hI3, I_sq]; ring

/-- Quadratic reflection discrepancy on the lower strip $-\pi/2 < \mathrm{Im}\,z < 0$:
$f(z) - f(-z) = -\frac{i\pi}{2} z^2 + \frac{\pi^2}{6} z$. -/
theorem cothPotential_sub_cothPotential_neg_of_im_neg {z : ℂ}
    (hz0 : -Real.pi / 2 < z.im) (hz1 : z.im < 0) :
    cothPotential z - cothPotential (-z) =
      -(Real.pi * I / 2 : ℂ) * z ^ 2 + (Real.pi ^ 2 / 6 : ℂ) * z := by
  have hsin : 0 < Real.sin (-(2 * z.im)) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have him_eq : (-2 * z).im = -(2 * z.im) := by simp
  have hslit : -exp (-2 * z) ∈ slitPlane := by
    right
    rw [neg_im, exp_im, him_eq]
    exact neg_ne_zero.mpr (mul_ne_zero (Real.exp_pos _).ne' hsin.ne')
  have hlog : log (-exp (-2 * z)) = -2 * z + -(Real.pi * I) := by
    rw [← show exp (-2 * z + -(Real.pi * I)) = -exp (-2 * z) by
      rw [exp_add, exp_neg, exp_pi_mul_I, inv_neg, inv_one, mul_neg_one]]
    refine log_exp ?_ ?_ <;> · simp; linarith [Real.pi_pos]
  have hI3 : I ^ 3 = -I := by rw [pow_succ, I_sq]; ring
  rw [cothPotential_sub_cothPotential_neg_of_log_eq hslit hlog]
  ring_nf; rw [hI3, I_sq]; ring

/-- General quadratic reflection discrepancy: on any open preconnected set $U \subseteq \mathbb{C}$
where both $1 - e^{-2z}$ and $1 - e^{2z}$ lie in the slit plane $\mathbb{C} \setminus (-\infty, 0]$,
the reflection difference $f(z) - f(-z)$ agrees with a complex quadratic polynomial
$a z^2 + b z + c$. -/
theorem cothPotential_sub_cothPotential_neg_of_slit {U : Set ℂ} (hU_open : IsOpen U)
    (hU_conn : IsPreconnected U) (hU_neg : ∀ z ∈ U, 1 - exp (-2 * z) ∈ slitPlane)
    (hU_pos : ∀ z ∈ U, 1 - exp (2 * z) ∈ slitPlane) :
    ∃ a b c : ℂ, ∀ z ∈ U, cothPotential z - cothPotential (-z) = a * z ^ 2 + b * z + c := by
  rcases U.eq_empty_or_nonempty with rfl | ⟨z₀, hz₀⟩
  · exact ⟨0, 0, 0, fun _ h ↦ h.elim⟩
  let F : ℂ → ℂ := fun z ↦ cothPotential z - cothPotential (-z)
  let F₁ : ℂ → ℂ := fun z ↦ deriv cothPotential z + deriv cothPotential (-z)
  let F₂ : ℂ → ℂ := fun z ↦ deriv (deriv cothPotential) z - deriv (deriv cothPotential) (-z)
  have hF_deriv : ∀ z ∈ U, HasDerivAt F (F₁ z) z := fun z hz ↦ by
    have h1 := hasDerivAt_cothPotential (hU_neg z hz)
    have h2 := (hasDerivAt_cothPotential (by simpa using hU_pos z hz)).comp z (hasDerivAt_id z).neg
    refine (h1.sub h2).congr_deriv ?_
    dsimp only [F₁]; rw [h1.deriv, (hasDerivAt_cothPotential (by simpa using hU_pos z hz)).deriv]
    simp; ring
  have hF1_deriv : ∀ z ∈ U, HasDerivAt F₁ (F₂ z) z := fun z hz ↦ by
    have h1 := hasDerivAt_cothPotential_deriv (hU_neg z hz)
    have h2 := (hasDerivAt_cothPotential_deriv (by simpa using hU_pos z hz)).comp z
      (hasDerivAt_id z).neg
    refine (h1.add h2).congr_deriv ?_
    dsimp only [F₂]
    rw [h1.deriv, (hasDerivAt_cothPotential_deriv (by simpa using hU_pos z hz)).deriv]; simp; ring
  have hF2_deriv : ∀ z ∈ U, HasDerivAt F₂ 0 z := fun z hz ↦
    ((hasDerivAt_cothPotential_deriv_deriv (hU_neg z hz)).sub
      ((hasDerivAt_cothPotential_deriv_deriv (by simpa using hU_pos z hz)).comp z
        (hasDerivAt_id z).neg)).congr_deriv (by simp [coth_neg])
  have hF2_const : ∀ z ∈ U, F₂ z = F₂ z₀ := fun z hz ↦ hU_open.is_const_of_deriv_eq_zero hU_conn
    (fun w hw ↦ (hF2_deriv w hw).differentiableAt.differentiableWithinAt)
    (fun w hw ↦ (hF2_deriv w hw).deriv) hz hz₀
  let a : ℂ := F₂ z₀ / 2
  let G₁ : ℂ → ℂ := fun z ↦ F₁ z - 2 * a * z
  have hG1_deriv : ∀ z ∈ U, HasDerivAt G₁ 0 z := fun z hz ↦ by
    have hlin : HasDerivAt (fun w : ℂ ↦ 2 * a * w) (2 * a) z := by
      simpa using (hasDerivAt_id z).const_mul (2 * a)
    refine ((hF1_deriv z hz).sub hlin).congr_deriv ?_; rw [hF2_const z hz]; dsimp only [a]; ring
  have hG1_const : ∀ z ∈ U, G₁ z = G₁ z₀ := fun z hz ↦ hU_open.is_const_of_deriv_eq_zero hU_conn
    (fun w hw ↦ (hG1_deriv w hw).differentiableAt.differentiableWithinAt)
    (fun w hw ↦ (hG1_deriv w hw).deriv) hz hz₀
  let b : ℂ := G₁ z₀
  let G₀ : ℂ → ℂ := fun z ↦ F z - (a * z ^ 2 + b * z)
  have hG0_deriv : ∀ z ∈ U, HasDerivAt G₀ 0 z := fun z hz ↦ by
    have hsq : HasDerivAt (fun w : ℂ ↦ a * w ^ 2) (a * (2 * z)) z :=
      ((hasDerivAt_pow 2 z).const_mul a).congr_deriv (by simp)
    have hl : HasDerivAt (fun w : ℂ ↦ b * w) b z := by
      simpa using (hasDerivAt_id z).const_mul b
    refine ((hF_deriv z hz).sub (hsq.add hl)).congr_deriv ?_
    have hg1 := hG1_const z hz; dsimp only [b, G₁] at hg1 ⊢; linear_combination hg1
  have hG0_const : ∀ z ∈ U, G₀ z = G₀ z₀ := fun z hz ↦ hU_open.is_const_of_deriv_eq_zero hU_conn
    (fun w hw ↦ (hG0_deriv w hw).differentiableAt.differentiableWithinAt)
    (fun w hw ↦ (hG0_deriv w hw).deriv) hz hz₀
  refine ⟨a, b, G₀ z₀, fun z hz ↦ ?_⟩
  have hg0 := hG0_const z hz; dsimp only [G₀, F] at hg0; linear_combination hg0

/-! ### Concrete Evaluations -/

/-- Third-derivative nonvanishing at $z = 1$:
`iteratedDeriv 3 Complex.cothPotential 1 ≠ 0` (with value $\coth 1 > 1$). -/
theorem cothPotential_three_deriv_one_ne_zero : iteratedDeriv 3 cothPotential 1 ≠ 0 := by
  have hz : 1 - exp (-2 * (1 : ℂ)) ∈ slitPlane := by
    left
    have hlt : Real.exp (-2) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    rw [show (1 - exp (-2 * (1 : ℂ))) = ((1 - Real.exp (-2) : ℝ) : ℂ) by
      rw [mul_one, show (-2 : ℂ) = ((-2 : ℝ) : ℂ) by norm_num, ← ofReal_exp]
      push_cast; rfl, ofReal_re]
    linarith
  rw [iteratedDeriv_three_cothPotential hz, ← ofReal_one, ← ofReal_coth]
  exact ofReal_ne_zero.mpr (Real.coth_pos_of_pos zero_lt_one).ne'

/-- Reflection discrepancy at $z = i\pi / 4$:
$f(i\pi / 4) - f(-i\pi / 4) = \frac{i\pi^3}{96} \ne 0$. -/
theorem cothPotential_sub_cothPotential_neg_pi_div_four_mul_I :
    cothPotential ((Real.pi / 4 : ℝ) * I) - cothPotential (-((Real.pi / 4 : ℝ) * I)) =
      ((Real.pi ^ 3 / 96 : ℝ) : ℂ) * I ∧
      cothPotential ((Real.pi / 4 : ℝ) * I) - cothPotential (-((Real.pi / 4 : ℝ) * I)) ≠ 0 := by
  have him : (((Real.pi / 4 : ℝ) : ℂ) * I).im = Real.pi / 4 := by simp
  have heq := cothPotential_sub_cothPotential_neg_of_im_pos (z := ((Real.pi / 4 : ℝ) : ℂ) * I)
    (by rw [him]; positivity) (by rw [him]; linarith [Real.pi_pos])
  rw [show (Real.pi * I / 2 : ℂ) * (((Real.pi / 4 : ℝ) : ℂ) * I) ^ 2 +
      (Real.pi ^ 2 / 6 : ℂ) * (((Real.pi / 4 : ℝ) : ℂ) * I) =
      ((Real.pi ^ 3 / 96 : ℝ) : ℂ) * I by push_cast; rw [mul_pow, I_sq]; ring] at heq
  exact ⟨heq, heq ▸ mul_ne_zero (ofReal_ne_zero.mpr (by positivity [Real.pi_pos])) I_ne_zero⟩

end Complex
