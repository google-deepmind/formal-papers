module

public import PaperLib.Analysis.SpecialFunctions.ComplexBesselK
public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.FirstKind

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Complex-Order Macdonald Modified Bessel Function on the Slit Plane

Holomorphic theory of Macdonald's modified Bessel function of the second kind
`Complex.macdonaldK ν z` for arbitrary complex order `ν : ℂ` and complex argument
`z ∈ Complex.slitPlane`, constructed via the bent-contour Schläfli integral along
`u ↦ u - i θ tanh u` (`θ ∈ {0, π / 2, -π / 2}`):

1. **Bent-contour Schläfli branches and sharp bilateral domain**: `Complex.macdonaldKBranch`,
   `Complex.macdonaldK`, and `Complex.MacdonaldKIntegrable` with the sharp characterization
   `MacdonaldKIntegrable ν z ↔ 0 < z.re` (positive and negative witnesses) and unconditional
   order symmetry `macdonaldK (-ν) z = macdonaldK ν z`.
2. **Sector bounds and Cauchy contour homotopy**: uniform real-part estimates on `{0 < z.re}`,
   `{0 < z.im}`, and `{z.im < 0}`, parametric differentiation in the tilt angle `θ`, and
   vanishing of the `u`-integral by the fundamental theorem of calculus on `ℝ`, yielding
   sector agreement and Schwarz reflection `macdonaldK (conj ν) (conj z) = conj (macdonaldK ν z)`
   on `Complex.slitPlane`.
3. **Right-half-plane representations and real-order bridge**: bilateral and half-line Schläfli
   integrals for `0 < z.re`, and `macdonaldK (ν : ℂ) z = Complex.besselK ν z` for `ν : ℝ`.
4. **Joint holomorphy, ODE, and Macdonald connection on `Complex.slitPlane`**: analyticity in
   `z ∈ Complex.slitPlane`, entireness in `ν : ℂ`, complex derivative
   `K_ν'(z) = -(K_{ν - 1}(z) + K_{ν + 1}(z)) / 2`, contiguous recurrence, modified Bessel
   differential equation, and Macdonald's connection formula
   `2 sin (π ν) K_ν(z) = π (I_{-ν}(z) - I_ν(z))` via analytic continuation in `(ν, z)`.
5. **Half-integer closed form and concrete witnesses**: `K_{1/2}(z) = √(π / (2 z)) exp (-z)` on
   `Complex.slitPlane`, nonvanishing at `z = i` and `z = -1 + i` (outside the bilateral domain),
   and real-axis evaluation at `(0, 1)`.

## Main declarations

* `Complex.macdonaldKBranch`, `Complex.macdonaldKBranch_def`, `Complex.macdonaldKBranch_neg_left`,
  `Complex.macdonaldKBranch_conj`, `Complex.macdonaldK`, `Complex.macdonaldK_def`,
  `Complex.macdonaldK_neg_left`.
* `Complex.MacdonaldKIntegrable`, `Complex.macdonaldKIntegrable_def`,
  `Complex.macdonaldKIntegrable_iff`, `Complex.exists_macdonaldKIntegrable`,
  `Complex.exists_not_macdonaldKIntegrable`.
* `Complex.macdonaldK_eq_macdonaldKBranch_zero`,
  `Complex.macdonaldK_eq_macdonaldKBranch_pi_div_two`,
  `Complex.macdonaldK_eq_macdonaldKBranch_neg_pi_div_two`, `Complex.macdonaldK_conj`.
* `Complex.macdonaldK_eq_bilateral_integral`, `Complex.macdonaldK_eq_integral_Ioi`,
  `Complex.macdonaldK_ofReal_left`, `Complex.macdonaldK_ofReal`.
* `Complex.hasDerivAt_macdonaldK`, `Complex.deriv_macdonaldK_eq_neg_add_div`,
  `Complex.differentiableAt_macdonaldK`, `Complex.differentiableOn_macdonaldK`,
  `Complex.analyticAt_macdonaldK`, `Complex.analyticOnNhd_macdonaldK`,
  `Complex.contDiffOn_macdonaldK`, `Complex.differentiable_macdonaldK_left_slitPlane`,
  `Complex.analyticOnNhd_macdonaldK_left_slitPlane`, `Complex.analyticOnNhd_macdonaldK_left`,
  `Complex.analyticOnNhd_besselI_left`.
* `Complex.macdonaldK_add_one_sub_macdonaldK_sub_one`, `Complex.deriv_macdonaldK`,
  `Complex.sq_mul_deriv_deriv_macdonaldK_sub`, `Complex.two_mul_sin_pi_mul_macdonaldK`,
  `Complex.macdonaldK_eq_pi_div_two_mul_sin`.
* `Complex.macdonaldK_one_half`, `Complex.macdonaldK_one_half_I`,
  `Complex.macdonaldK_one_half_I_ne_zero`, `Complex.macdonaldK_one_half_neg_one_add_I`,
  `Complex.macdonaldK_one_half_neg_one_add_I_ne_zero`, `Complex.macdonaldK_zero_one_eq`,
  `Complex.macdonaldK_zero_one_ne_zero`.

## References

* Parameshwar R. Pasnoori, *Generalized Coordinate Bethe Ansatz and Quantum Integrability of the
  Time-Dependent Massive Thirring Model*, arXiv:2610.29998 (2026) (source licensed under CC BY
  4.0).
-/

public section

noncomputable section

open Filter Set MeasureTheory
open scoped Nat Topology Real ContDiff

namespace Complex

/-! ### Bent-contour Schläfli branches, `macdonaldK`, and sharp bilateral integrability -/

/-- Bent-contour Schläfli branch integral at tilt angle `θ : ℝ` for complex order `ν` and
complex argument `z`:
`(1 / 2) ∫ u : ℝ, (1 - i θ sech² u) exp(-z cosh(u - i θ tanh u) + ν (u - i θ tanh u))`. -/
@[pp_nodot]
def macdonaldKBranch (θ : ℝ) (ν z : ℂ) : ℂ :=
  (1 / 2 : ℂ) * ∫ u : ℝ,
    (1 - I * (θ : ℂ) * ((Real.cosh u : ℂ)⁻¹ ^ 2)) *
      exp (-z * cosh ((u : ℂ) - I * ((θ * Real.tanh u : ℝ) : ℂ)) +
        ν * ((u : ℂ) - I * ((θ * Real.tanh u : ℝ) : ℂ)))

/-- Unfolding formula for `Complex.macdonaldKBranch`. -/
theorem macdonaldKBranch_def (θ : ℝ) (ν z : ℂ) :
    macdonaldKBranch θ ν z =
      (1 / 2 : ℂ) * ∫ u : ℝ,
        (1 - I * (θ : ℂ) * ((Real.cosh u : ℂ)⁻¹ ^ 2)) *
          exp (-z * cosh ((u : ℂ) - I * ((θ * Real.tanh u : ℝ) : ℂ)) +
            ν * ((u : ℂ) - I * ((θ * Real.tanh u : ℝ) : ℂ))) := by
  rfl

/-- Complex-order Macdonald modified Bessel function of the second kind `Complex.macdonaldK ν z`
on `Complex.slitPlane`, defined piecewise on three overlapping open sectors via bent-contour
Schläfli branches at tilt angles `0`, `π / 2`, and `-π / 2`. -/
@[pp_nodot]
def macdonaldK (ν z : ℂ) : ℂ :=
  if 0 < z.re then macdonaldKBranch 0 ν z
  else if 0 < z.im then macdonaldKBranch (Real.pi / 2) ν z
  else macdonaldKBranch (-Real.pi / 2) ν z

/-- Unfolding formula for `Complex.macdonaldK`. -/
theorem macdonaldK_def (ν z : ℂ) :
    macdonaldK ν z =
      if 0 < z.re then macdonaldKBranch 0 ν z
      else if 0 < z.im then macdonaldKBranch (Real.pi / 2) ν z
      else macdonaldKBranch (-Real.pi / 2) ν z := by
  rfl

/-- Bilateral integrability predicate for the unbent Schläfli integral of `macdonaldK ν z` on
`ℝ`. -/
def MacdonaldKIntegrable (ν z : ℂ) : Prop :=
  Integrable (fun u : ℝ ↦ exp (-z * cosh (u : ℂ) + ν * (u : ℂ)))

/-- Unfolding formula for `Complex.MacdonaldKIntegrable`. -/
theorem macdonaldKIntegrable_def (ν z : ℂ) :
    MacdonaldKIntegrable ν z ↔
      Integrable (fun u : ℝ ↦ exp (-z * cosh (u : ℂ) + ν * (u : ℂ))) := by
  rfl

private def bentPath (θ u : ℝ) : ℂ :=
  (u : ℂ) - I * ((θ * Real.tanh u : ℝ) : ℂ)

private def bentDeriv (θ u : ℝ) : ℂ :=
  1 - I * (θ : ℂ) * ((Real.cosh u : ℂ)⁻¹ ^ 2)

private lemma macdonaldKBranch_eq_bent (θ : ℝ) (ν z : ℂ) :
    macdonaldKBranch θ ν z =
      (1 / 2 : ℂ) * ∫ u : ℝ, bentDeriv θ u * exp (-z * cosh (bentPath θ u) + ν * bentPath θ u) :=
  rfl

private lemma continuous_bentPath_u (θ : ℝ) : Continuous (bentPath θ) := by
  change Continuous (fun u : ℝ ↦ (u : ℂ) - I * ((θ * Real.tanh u : ℝ) : ℂ)); fun_prop

private lemma continuous_bentPath_theta (u : ℝ) :
    Continuous (fun θ : ℝ ↦ bentPath θ u) := by
  dsimp only [bentPath]; fun_prop

private lemma continuous_bentDeriv_u (θ : ℝ) : Continuous (bentDeriv θ) := by
  change Continuous (fun u : ℝ ↦ 1 - I * (θ : ℂ) * ((Real.cosh u : ℂ)⁻¹ ^ 2))
  exact continuous_const.sub (continuous_const.mul
    (((continuous_ofReal.comp Real.continuous_cosh).inv₀
      (fun u ↦ ofReal_ne_zero.mpr (Real.cosh_pos u).ne')).pow 2))

private lemma continuous_bentDeriv_theta (u : ℝ) :
    Continuous (fun θ : ℝ ↦ bentDeriv θ u) := by
  dsimp only [bentDeriv]; fun_prop

private lemma continuous_bentIntegrand_u (θ : ℝ) (ν z : ℂ) :
    Continuous (fun u : ℝ ↦
      bentDeriv θ u * exp (-z * cosh (bentPath θ u) + ν * bentPath θ u)) :=
  (continuous_bentDeriv_u θ).mul (Continuous.cexp
    ((continuous_const.mul (continuous_cosh.comp (continuous_bentPath_u θ))).add
      (continuous_const.mul (continuous_bentPath_u θ))))

private lemma continuous_bentIntegrand_theta (u : ℝ) (ν z : ℂ) :
    Continuous (fun θ : ℝ ↦
      bentDeriv θ u * exp (-z * cosh (bentPath θ u) + ν * bentPath θ u)) :=
  (continuous_bentDeriv_theta u).mul (Continuous.cexp
    ((continuous_const.mul (continuous_cosh.comp (continuous_bentPath_theta u))).add
      (continuous_const.mul (continuous_bentPath_theta u))))

private lemma bentPath_neg (θ u : ℝ) : bentPath θ (-u) = -bentPath θ u := by
  simp only [bentPath, ofReal_neg, Real.tanh_neg, mul_neg]
  ring

private lemma bentDeriv_neg (θ u : ℝ) : bentDeriv θ (-u) = bentDeriv θ u := by
  simp only [bentDeriv, Real.cosh_neg]

private lemma star_bentPath (θ u : ℝ) : (starRingEnd ℂ) (bentPath θ u) = bentPath (-θ) u := by
  simp only [bentPath, map_sub, map_mul, conj_ofReal, conj_I, ofReal_neg, neg_mul]
  ring

private lemma star_bentDeriv (θ u : ℝ) : (starRingEnd ℂ) (bentDeriv θ u) = bentDeriv (-θ) u := by
  simp only [bentDeriv, map_sub, map_one, map_mul, map_pow, map_inv₀, conj_ofReal, conj_I,
    ofReal_neg]
  ring

/-- Order symmetry `macdonaldKBranch θ (-ν) z = macdonaldKBranch θ ν z`. -/
theorem macdonaldKBranch_neg_left (θ : ℝ) (ν z : ℂ) :
    macdonaldKBranch θ (-ν) z = macdonaldKBranch θ ν z := by
  simp only [macdonaldKBranch_eq_bent]
  congr 1
  conv_lhs => rw [← Measure.map_neg_eq_self (volume : Measure ℝ)]
  rw [integral_map measurable_neg.aemeasurable
    (continuous_bentIntegrand_u θ (-ν) z).aestronglyMeasurable]
  refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
  dsimp only
  rw [bentDeriv_neg, bentPath_neg, cosh_neg]
  ring_nf

/-- Unconditional order symmetry `Complex.macdonaldK (-ν) z = Complex.macdonaldK ν z`. -/
@[simp, grind =]
theorem macdonaldK_neg_left (ν z : ℂ) : macdonaldK (-ν) z = macdonaldK ν z := by
  simp only [macdonaldK_def, macdonaldKBranch_neg_left]

/-- Complex conjugation identity for bent-contour branches:
`macdonaldKBranch (-θ) ν z` equals `conj (macdonaldKBranch θ (conj ν) (conj z))`. -/
theorem macdonaldKBranch_conj (θ : ℝ) (ν z : ℂ) :
    macdonaldKBranch (-θ) ν z =
      (starRingEnd ℂ) (macdonaldKBranch θ ((starRingEnd ℂ) ν) ((starRingEnd ℂ) z)) := by
  simp only [macdonaldKBranch_eq_bent, map_mul, map_div₀, map_one, map_ofNat]
  congr 1
  rw [← integral_conj]
  refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
  dsimp only
  rw [map_mul, star_bentDeriv, ← exp_conj, map_add, map_mul, map_neg, map_mul, ← cosh_conj,
    star_bentPath, conj_conj, conj_conj]

private lemma exp_abs_le_two_mul_cosh (u : ℝ) : Real.exp |u| ≤ 2 * Real.cosh u := by
  rw [Real.cosh_eq]
  rcases le_or_gt 0 u with hu | hu
  · rw [abs_of_nonneg hu]; linarith [Real.exp_pos (-u)]
  · rw [abs_of_neg hu]; linarith [Real.exp_pos u]

private lemma cosh_le_exp_abs (u : ℝ) : Real.cosh u ≤ Real.exp |u| := by
  rw [Real.cosh_eq]
  rcases le_or_gt 0 u with hu | hu
  · rw [abs_of_nonneg hu]; linarith [Real.exp_le_exp.mpr (by linarith : -u ≤ u)]
  · rw [abs_of_neg hu]; linarith [Real.exp_le_exp.mpr (by linarith : u ≤ -u)]

private lemma exp_neg_mul_cosh_mul_exp_abs_le {c A : ℝ} (hc : 0 < c) (hA : 0 ≤ A) (u : ℝ) :
    Real.exp (-c * Real.cosh u + A * |u|) ≤
      Real.exp ((A + 1) * (Real.log (2 * (A + 1) / c) - 1)) * Real.exp (-|u|) := by
  set a : ℝ := A + 1
  have ha : 0 < a := by positivity
  set M : ℝ := Real.log (2 * a / c)
  have hexpM : (c / 2) * Real.exp M = a := by
    rw [Real.exp_log (by positivity)]; field_simp [hc.ne']
  have h1 : 1 + (|u| - M) ≤ Real.exp |u| / Real.exp M := by
    rw [← Real.exp_sub]; linarith [Real.add_one_le_exp (|u| - M)]
  have h2 : a * (1 + (|u| - M)) ≤ a * (Real.exp |u| / Real.exp M) :=
    mul_le_mul_of_nonneg_left h1 ha.le
  have h3 : a * (Real.exp |u| / Real.exp M) = (c / 2) * Real.exp |u| := by
    rw [← hexpM]; field_simp [(Real.exp_pos M).ne']
  have h4 : (c / 2) * Real.exp |u| ≤ c * Real.cosh u := by nlinarith [exp_abs_le_two_mul_cosh u]
  rw [← Real.exp_add]
  exact Real.exp_le_exp.mpr (by dsimp [a] at h2 ⊢; linarith)

private lemma integrable_exp_neg_abs : Integrable (fun u : ℝ ↦ Real.exp (-|u|)) := by
  have hpos : IntegrableOn (fun u : ℝ ↦ Real.exp (-u)) (Ioi 0) := by
    simpa using Real.GammaIntegral_convergent (s := 1) zero_lt_one
  have hIoi : IntegrableOn (fun u : ℝ ↦ Real.exp (-|u|)) (Ioi 0) :=
    hpos.congr_fun (fun u hu ↦ by rw [abs_of_pos hu]) measurableSet_Ioi
  have hIic : IntegrableOn (fun u : ℝ ↦ Real.exp (-|u|)) (Iic 0) := by
    have hIci : IntegrableOn (fun u : ℝ ↦ Real.exp (-|u|)) (Ici 0) :=
      hIoi.congr_set_ae Ioi_ae_eq_Ici.symm
    rw [← Measure.map_neg_eq_self (volume : Measure ℝ), ← Homeomorph.coe_neg,
      (Homeomorph.neg ℝ).measurableEmbedding.integrableOn_map_iff]
    simpa [Function.comp_def] using hIci
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
  exact hIic.union hIoi

private lemma integrable_exp_neg_mul_cosh_add_mul_abs {c A : ℝ} (hc : 0 < c) (hA : 0 ≤ A)
    (B : ℝ) : Integrable (fun u : ℝ ↦ Real.exp (-c * Real.cosh u + A * |u| + B)) := by
  refine (integrable_exp_neg_abs.const_mul
    (Real.exp B * Real.exp ((A + 1) * (Real.log (2 * (A + 1) / c) - 1)))).mono'
    (by fun_prop) (Eventually.of_forall fun u ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), show -c * Real.cosh u + A * |u| + B =
    (-c * Real.cosh u + A * |u|) + B by ring, Real.exp_add, mul_comm _ (Real.exp B), mul_assoc]
  exact mul_le_mul_of_nonneg_left (exp_neg_mul_cosh_mul_exp_abs_le hc hA u) (Real.exp_pos B).le

private lemma tendsto_exp_neg_abs_atTop_atBot :
    Tendsto (fun u : ℝ ↦ Real.exp (-|u|)) atTop (𝓝 0) ∧
      Tendsto (fun u : ℝ ↦ Real.exp (-|u|)) atBot (𝓝 0) := by
  refine ⟨?_, ?_⟩
  · have h : (fun u : ℝ ↦ Real.exp (-|u|)) =ᶠ[atTop] fun u : ℝ ↦ Real.exp (-u) := by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with u hu using by rw [abs_of_nonneg hu]
    exact Real.tendsto_exp_neg_atTop_nhds_zero.congr' h.symm
  · have h : (fun u : ℝ ↦ Real.exp (-|u|)) =ᶠ[atBot] fun u : ℝ ↦ Real.exp u := by
      filter_upwards [eventually_le_atBot (0 : ℝ)] with u hu using by
        rw [abs_of_nonpos hu, neg_neg]
    exact Real.tendsto_exp_atBot.congr' h.symm

private lemma norm_bilateralIntegrand (ν z : ℂ) (u : ℝ) :
    ‖exp (-z * cosh (u : ℂ) + ν * (u : ℂ))‖ = Real.exp (-z.re * Real.cosh u + ν.re * u) := by
  rw [Complex.norm_exp, add_re, neg_mul, neg_re, ← ofReal_cosh, re_mul_ofReal,
    re_mul_ofReal, neg_mul]

/-- Sharp bilateral integrability domain: `Complex.MacdonaldKIntegrable ν z ↔ 0 < z.re`. -/
@[simp, grind =]
theorem macdonaldKIntegrable_iff {ν z : ℂ} : MacdonaldKIntegrable ν z ↔ 0 < z.re := by
  constructor
  · intro hint
    rw [macdonaldKIntegrable_def] at hint
    by_contra! hz
    rcases le_or_gt 0 ν.re with hν | hν
    · have h1 : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Ioi 0) := by
        refine (hint.restrict (s := Ioi 0)).mono aestronglyMeasurable_const ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
        rw [Real.norm_eq_abs, abs_one, norm_bilateralIntegrand]
        exact Real.one_le_exp (add_nonneg (mul_nonneg (neg_nonneg.mpr hz) (Real.cosh_pos u).le)
          (mul_nonneg hν hu.le))
      have hfin := (integrableOn_const_iff (C := (1 : ℝ))).mp h1 |>.resolve_left (by simp)
      simp at hfin
    · have h1 : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Iio 0) := by
        refine (hint.restrict (s := Iio 0)).mono aestronglyMeasurable_const ?_
        filter_upwards [ae_restrict_mem measurableSet_Iio] with u (hu : u < 0)
        rw [Real.norm_eq_abs, abs_one, norm_bilateralIntegrand]
        exact Real.one_le_exp (add_nonneg (mul_nonneg (neg_nonneg.mpr hz) (Real.cosh_pos u).le)
          (mul_nonneg_of_nonpos_of_nonpos hν.le hu.le))
      have hfin := (integrableOn_const_iff (C := (1 : ℝ))).mp h1 |>.resolve_left (by simp)
      simp at hfin
  · intro hz
    rw [macdonaldKIntegrable_def]
    refine (integrable_exp_neg_mul_cosh_add_mul_abs hz (abs_nonneg ν.re) 0).mono' (by fun_prop)
      (Eventually.of_forall fun u ↦ ?_)
    rw [norm_bilateralIntegrand, add_zero]
    exact Real.exp_le_exp.mpr (by
      linarith [(le_abs_self (ν.re * u)).trans_eq (abs_mul ν.re u)])

/-- Non-vacuity witness: for every `ν : ℂ`, there exists `z : ℂ` satisfying
`MacdonaldKIntegrable`. -/
theorem exists_macdonaldKIntegrable (ν : ℂ) : ∃ z : ℂ, MacdonaldKIntegrable ν z :=
  ⟨1, macdonaldKIntegrable_iff.mpr (by simp)⟩

/-- Non-tautology witness: for every `ν : ℂ`, there exists `z : ℂ` failing
`MacdonaldKIntegrable`. -/
theorem exists_not_macdonaldKIntegrable (ν : ℂ) : ∃ z : ℂ, ¬ MacdonaldKIntegrable ν z :=
  ⟨I, by simp⟩

/-! ### Sector bounds and Cauchy contour homotopy -/

private lemma cosh_bentPath (θ u : ℝ) :
    cosh (bentPath θ u) =
      ((Real.cosh u * Real.cos (θ * Real.tanh u) : ℝ) : ℂ) -
        I * ((Real.sinh u * Real.sin (θ * Real.tanh u) : ℝ) : ℂ) := by
  dsimp only [bentPath]
  rw [Complex.cosh_sub, show I * ((θ * Real.tanh u : ℝ) : ℂ) = ((θ * Real.tanh u : ℝ) : ℂ) * I by
    ring, cosh_mul_I, sinh_mul_I, ← ofReal_cosh, ← ofReal_sinh, ← ofReal_cos, ← ofReal_sin]
  push_cast; ring

private lemma sinh_bentPath (θ u : ℝ) :
    sinh (bentPath θ u) =
      ((Real.sinh u * Real.cos (θ * Real.tanh u) : ℝ) : ℂ) -
        I * ((Real.cosh u * Real.sin (θ * Real.tanh u) : ℝ) : ℂ) := by
  dsimp only [bentPath]
  rw [Complex.sinh_sub, show I * ((θ * Real.tanh u : ℝ) : ℂ) = ((θ * Real.tanh u : ℝ) : ℂ) * I by
    ring, cosh_mul_I, sinh_mul_I, ← ofReal_cosh, ← ofReal_sinh, ← ofReal_cos, ← ofReal_sin]
  push_cast; ring

private lemma re_mul_cosh_bentPath (z : ℂ) (θ u : ℝ) :
    (z * cosh (bentPath θ u)).re =
      z.re * Real.cosh u * Real.cos (θ * Real.tanh u) +
        z.im * Real.sinh u * Real.sin (θ * Real.tanh u) := by
  rw [cosh_bentPath, mul_sub, sub_re, re_mul_ofReal, mul_left_comm z I, mul_re, I_re, I_im,
    mul_im]
  simp only [ofReal_re, ofReal_im]
  ring

private lemma re_mul_bentPath (ν : ℂ) (θ u : ℝ) :
    (ν * bentPath θ u).re = ν.re * u + ν.im * (θ * Real.tanh u) := by
  dsimp only [bentPath]
  rw [mul_sub, sub_re, re_mul_ofReal, mul_left_comm ν I, mul_re, I_re, I_im, mul_im]
  simp only [ofReal_re, ofReal_im]
  ring

private lemma norm_bentPath_le (θ u : ℝ) : ‖bentPath θ u‖ ≤ |u| + |θ| := by
  refine (norm_sub_le _ _).trans ?_
  rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, norm_I, one_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_mul]
  linarith [mul_le_of_le_one_right (abs_nonneg θ) (Real.abs_tanh_lt_one u).le]

private lemma norm_bentDeriv_le (θ u : ℝ) : ‖bentDeriv θ u‖ ≤ 1 + |θ| := by
  refine (norm_sub_le _ _).trans ?_
  rw [norm_one, norm_mul, norm_mul, norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
    norm_pow, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.cosh_pos u)]
  have h1 : (Real.cosh u)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_cosh u)
  have hsq : (Real.cosh u)⁻¹ ^ 2 ≤ 1 := by nlinarith [inv_nonneg.mpr (Real.cosh_pos u).le]
  exact add_le_add_right (mul_le_of_le_one_right (abs_nonneg θ) hsq) 1

private lemma norm_cosh_bentPath_le (θ u : ℝ) : ‖cosh (bentPath θ u)‖ ≤ 2 * Real.cosh u := by
  rw [cosh_bentPath]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_real,
    Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.cosh_pos u)]
  have h1 : Real.cosh u * |Real.cos (θ * Real.tanh u)| ≤ Real.cosh u :=
    mul_le_of_le_one_right (Real.cosh_pos u).le (Real.abs_cos_le_one _)
  have h2 : |Real.sinh u| * |Real.sin (θ * Real.tanh u)| ≤ Real.cosh u :=
    (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)).trans
      (Real.abs_sinh_lt_cosh u).le
  linarith

private lemma norm_sinh_bentPath_le (θ u : ℝ) : ‖sinh (bentPath θ u)‖ ≤ 2 * Real.cosh u := by
  rw [sinh_bentPath]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_real,
    Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.cosh_pos u)]
  have h1 : |Real.sinh u| * |Real.cos (θ * Real.tanh u)| ≤ Real.cosh u :=
    (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)).trans
      (Real.abs_sinh_lt_cosh u).le
  have h2 : Real.cosh u * |Real.sin (θ * Real.tanh u)| ≤ Real.cosh u :=
    mul_le_of_le_one_right (Real.cosh_pos u).le (Real.abs_sin_le_one _)
  linarith

private lemma abs_cosh_mul_cos_pi_div_two_tanh_le (u : ℝ) :
    |Real.cosh u * Real.cos ((Real.pi / 2) * Real.tanh u)| ≤ Real.pi / 2 := by
  wlog hu : 0 ≤ u
  · simpa [Real.cosh_neg, Real.tanh_neg, Real.cos_neg] using this (-u) (by linarith)
  have ht0 : 0 ≤ Real.tanh u := Real.tanh_nonneg_iff.mpr hu
  have ht1 : Real.tanh u < 1 := (abs_lt.mp (Real.abs_tanh_lt_one u)).2
  have hcos_nn : 0 ≤ Real.cos ((Real.pi / 2) * Real.tanh u) :=
    Real.cos_nonneg_of_mem_Icc ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
  rw [abs_of_nonneg (mul_nonneg (Real.cosh_pos u).le hcos_nn), ← Real.sin_pi_div_two_sub]
  have hsub : Real.cosh u * (1 - Real.tanh u) = Real.exp (-u) := by
    rw [Real.one_sub_tanh]; field_simp [(Real.cosh_pos u).ne']
  have h1 := mul_le_mul_of_nonneg_left
    (Real.sin_le (by nlinarith [Real.pi_pos] : 0 ≤ Real.pi / 2 - Real.pi / 2 * Real.tanh u))
    (Real.cosh_pos u).le
  have h2 := mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr (by linarith : -u ≤ 0))
    (half_pos Real.pi_pos).le
  have h3 : Real.cosh u * (Real.pi / 2 - Real.pi / 2 * Real.tanh u) =
      (Real.pi / 2) * Real.exp (-u) := by linear_combination (Real.pi / 2) * hsub
  linarith

private lemma cosh_sub_one_le_sinh_mul_sin_pi_div_two_tanh (u : ℝ) :
    Real.cosh u - 1 ≤ Real.sinh u * Real.sin ((Real.pi / 2) * Real.tanh u) := by
  wlog hu : 0 ≤ u
  · simpa [Real.cosh_neg, Real.sinh_neg, Real.tanh_neg, Real.sin_neg] using
      this (-u) (by linarith)
  have ht0 : 0 ≤ Real.tanh u := Real.tanh_nonneg_iff.mpr hu
  have ht1 : Real.tanh u ≤ 1 := (Real.abs_tanh_lt_one u).le.trans' (le_abs_self _)
  have hsin : Real.tanh u ≤ Real.sin ((Real.pi / 2) * Real.tanh u) := by
    have h := Real.mul_le_sin (by nlinarith [Real.pi_pos] : 0 ≤ (Real.pi / 2) * Real.tanh u)
      (by nlinarith [Real.pi_pos])
    rwa [show 2 / Real.pi * ((Real.pi / 2) * Real.tanh u) = Real.tanh u by
      field_simp [Real.pi_ne_zero]] at h
  have hsq : Real.sinh u * Real.tanh u = Real.cosh u - (Real.cosh u)⁻¹ := by
    rw [Real.tanh_eq_sinh_div_cosh]
    have hc := Real.cosh_sq_sub_sinh_sq u
    field_simp [(Real.cosh_pos u).ne']; linarith
  have hinv : (Real.cosh u)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_cosh u)
  have hmul := mul_le_mul_of_nonneg_left hsin (Real.sinh_nonneg_iff.mpr hu)
  linarith

private lemma re_mul_cosh_bentPath_pi_div_two_ge {z : ℂ} (hz : 0 < z.im) (u : ℝ) :
    z.im * Real.cosh u - (z.im + |z.re| * (Real.pi / 2)) ≤
      (z * cosh (bentPath (Real.pi / 2) u)).re := by
  rw [re_mul_cosh_bentPath]
  have h1 : -(|z.re| * (Real.pi / 2)) ≤
      z.re * (Real.cosh u * Real.cos ((Real.pi / 2) * Real.tanh u)) := by
    have h := mul_le_mul_of_nonneg_left (abs_cosh_mul_cos_pi_div_two_tanh_le u) (abs_nonneg z.re)
    rw [← abs_mul] at h
    linarith [neg_abs_le (z.re * (Real.cosh u * Real.cos ((Real.pi / 2) * Real.tanh u)))]
  have h2 := mul_le_mul_of_nonneg_left (cosh_sub_one_le_sinh_mul_sin_pi_div_two_tanh u) hz.le
  linarith

private lemma cosh_sub_one_le_sqrt_two_mul_sinh {u : ℝ} (hu : 0 ≤ u) :
    Real.cosh u - 1 ≤ Real.sqrt 2 * Real.sinh u := by
  set x : ℝ := Real.exp u
  have hx1 : 1 ≤ x := Real.one_le_exp hu
  have hx0 : 0 < x := Real.exp_pos u
  have hsqrt : 1 < Real.sqrt 2 := by rw [Real.lt_sqrt (by positivity)]; norm_num
  have hnum : 0 ≤ (x - 1) * ((Real.sqrt 2 - 1) * x + (Real.sqrt 2 + 1)) :=
    mul_nonneg (by linarith) (by nlinarith)
  have hid : (x - 1) * ((Real.sqrt 2 - 1) * x + (Real.sqrt 2 + 1)) =
      2 * x * (Real.sqrt 2 * Real.sinh u - (Real.cosh u - 1)) := by
    rw [Real.sinh_eq, Real.cosh_eq, show Real.exp (-u) = x⁻¹ by simp [x, Real.exp_neg]]
    field_simp [hx0.ne']; ring
  nlinarith

private lemma re_mul_cosh_bentPath_sector_ge {z : ℂ} (hzre : 0 < z.re) (hzim : 0 < z.im)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ Real.pi / 2) (u : ℝ) :
    min (z.re / Real.sqrt 2) (z.im / 2) * (Real.cosh u - 1) ≤
      (z * cosh (bentPath θ u)).re := by
  wlog hu : 0 ≤ u
  · have h := this hzre hzim hθ0 hθ1 (-u) (by linarith)
    rw [re_mul_cosh_bentPath] at h ⊢
    simpa [Real.cosh_neg, Real.sinh_neg, Real.tanh_neg] using h
  rw [re_mul_cosh_bentPath]
  set α : ℝ := θ * Real.tanh u
  have ht0 : 0 ≤ Real.tanh u := Real.tanh_nonneg_iff.mpr hu
  have ht1 : Real.tanh u < 1 := (abs_lt.mp (Real.abs_tanh_lt_one u)).2
  have hα0 : 0 ≤ α := mul_nonneg hθ0 ht0
  have hαpi2 : α ≤ Real.pi / 2 := by nlinarith [Real.pi_pos]
  have hcos_nn : 0 ≤ Real.cos α :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hsin_nn : 0 ≤ Real.sin α :=
    Real.sin_nonneg_of_nonneg_of_le_pi hα0 (by linarith [Real.pi_pos])
  have hterm1 : 0 ≤ z.re * Real.cosh u * Real.cos α :=
    mul_nonneg (mul_nonneg hzre.le (Real.cosh_pos u).le) hcos_nn
  have hterm2 : 0 ≤ z.im * Real.sinh u * Real.sin α :=
    mul_nonneg (mul_nonneg hzim.le (Real.sinh_nonneg_iff.mpr hu)) hsin_nn
  have hsq2 : Real.sqrt 2 / 2 = 1 / Real.sqrt 2 := by
    field_simp [Real.sqrt_pos.mpr zero_lt_two]; rw [Real.sq_sqrt zero_le_two]
  set c : ℝ := min (z.re / Real.sqrt 2) (z.im / 2)
  have hc0 : 0 ≤ Real.cosh u - 1 := by linarith [Real.one_le_cosh u]
  rcases le_or_gt α (Real.pi / 4) with hα | hα
  · have hcos : 1 / Real.sqrt 2 ≤ Real.cos α := by
      have h1 := Real.cos_le_cos_of_nonneg_of_le_pi hα0 (by linarith [Real.pi_pos]) hα
      rwa [Real.cos_pi_div_four, hsq2] at h1
    have hc1 : c * (Real.cosh u - 1) ≤ (z.re / Real.sqrt 2) * Real.cosh u :=
      (mul_le_mul_of_nonneg_right (min_le_left _ _) hc0).trans
        (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
    have h1 : (z.re / Real.sqrt 2) * Real.cosh u ≤ z.re * Real.cosh u * Real.cos α := by
      rw [show (z.re / Real.sqrt 2) * Real.cosh u =
        z.re * Real.cosh u * (1 / Real.sqrt 2) by ring]
      exact mul_le_mul_of_nonneg_left hcos (mul_nonneg hzre.le (Real.cosh_pos u).le)
    linarith
  · have hsin : 1 / Real.sqrt 2 ≤ Real.sin α := by
      have h1 := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hαpi2 hα.le
      rwa [Real.sin_pi_div_four, hsq2] at h1
    have hc1 : c * (Real.cosh u - 1) ≤ (z.im / 2) * (Real.cosh u - 1) :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) hc0
    have h2 : (z.im / 2) * (Real.cosh u - 1) ≤ z.im * Real.sinh u * (1 / Real.sqrt 2) := by
      calc (z.im / 2) * (Real.cosh u - 1)
          ≤ (z.im / 2) * (Real.sqrt 2 * Real.sinh u) :=
            mul_le_mul_of_nonneg_left (cosh_sub_one_le_sqrt_two_mul_sinh hu) (by positivity)
        _ = z.im * Real.sinh u * (1 / Real.sqrt 2) := by rw [← hsq2]; ring
    have h3 : z.im * Real.sinh u * (1 / Real.sqrt 2) ≤ z.im * Real.sinh u * Real.sin α :=
      mul_le_mul_of_nonneg_left hsin (mul_nonneg hzim.le (Real.sinh_nonneg_iff.mpr hu))
    linarith

private lemma norm_exp_bent_le_of_re_ge {ν z : ℂ} {θ c C₀ : ℝ} (hθ : |θ| ≤ Real.pi)
    (hge : ∀ u : ℝ, c * Real.cosh u - C₀ ≤ (z * cosh (bentPath θ u)).re) (u : ℝ) :
    ‖exp (-z * cosh (bentPath θ u) + ν * bentPath θ u)‖ ≤
      Real.exp (-c * Real.cosh u + |ν.re| * |u| + (C₀ + |ν.im| * Real.pi)) := by
  rw [Complex.norm_exp, add_re, neg_mul, neg_re, re_mul_bentPath]
  refine Real.exp_le_exp.mpr ?_
  have hz := hge u
  have hvre : ν.re * u ≤ |ν.re| * |u| := (le_abs_self _).trans_eq (abs_mul ν.re u)
  have hvim : ν.im * (θ * Real.tanh u) ≤ |ν.im| * Real.pi := by
    calc ν.im * (θ * Real.tanh u) ≤ |ν.im * (θ * Real.tanh u)| := le_abs_self _
      _ = |ν.im| * (|θ| * |Real.tanh u|) := by rw [abs_mul, abs_mul]
      _ ≤ |ν.im| * (Real.pi * 1) := by gcongr; exact (Real.abs_tanh_lt_one u).le
      _ = |ν.im| * Real.pi := by ring
  linarith

private lemma integrable_bentDeriv_mul_exp {ν z : ℂ} {θ c C₀ : ℝ} (hc : 0 < c)
    (hθ : |θ| ≤ Real.pi) (hge : ∀ u : ℝ, c * Real.cosh u - C₀ ≤ (z * cosh (bentPath θ u)).re) :
    Integrable
      (fun u : ℝ ↦ bentDeriv θ u * exp (-z * cosh (bentPath θ u) + ν * bentPath θ u)) := by
  refine ((integrable_exp_neg_mul_cosh_add_mul_abs hc (abs_nonneg ν.re)
    (C₀ + |ν.im| * Real.pi)).const_mul (1 + Real.pi)).mono'
    (continuous_bentIntegrand_u θ ν z).aestronglyMeasurable
    (Eventually.of_forall fun u ↦ ?_)
  rw [norm_mul]
  exact mul_le_mul ((norm_bentDeriv_le θ u).trans (by linarith : 1 + |θ| ≤ 1 + Real.pi))
    (norm_exp_bent_le_of_re_ge hθ hge u) (norm_nonneg _) (by positivity)

private lemma hasDerivAt_bentPath_theta (u θ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ bentPath t u) (-I * (Real.tanh u : ℂ)) θ := by
  have h1 : HasDerivAt (fun t : ℝ ↦ ((t * Real.tanh u : ℝ) : ℂ)) (Real.tanh u : ℂ) θ :=
    (((hasDerivAt_id' θ).mul_const (Real.tanh u)).congr_deriv (one_mul _)).ofReal_comp
  exact ((hasDerivAt_const θ (u : ℂ)).sub (h1.const_mul I)).congr_deriv (by ring)

private lemma hasDerivAt_bentDeriv_theta (u θ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ bentDeriv t u) (-I * ((Real.cosh u : ℂ)⁻¹ ^ 2)) θ := by
  have hlin : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 θ := (hasDerivAt_id' θ).ofReal_comp
  exact ((hasDerivAt_const θ (1 : ℂ)).sub ((hlin.const_mul I).mul_const _)).congr_deriv (by ring)

private lemma hasDerivAt_bentPath_u (θ u : ℝ) :
    HasDerivAt (fun s : ℝ ↦ bentPath θ s) (bentDeriv θ u) u := by
  have h2 : HasDerivAt (fun s : ℝ ↦ ((θ * Real.tanh s : ℝ) : ℂ))
      ((θ : ℂ) * ((Real.cosh u : ℂ)⁻¹ ^ 2)) u := by
    have h := ((Real.hasDerivAt_tanh u).const_mul θ).ofReal_comp
    refine h.congr_deriv ?_; push_cast; ring
  have hid : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) 1 u := (hasDerivAt_id' u).ofReal_comp
  exact (hid.sub (h2.const_mul I)).congr_deriv (by dsimp only [bentDeriv]; ring)

private lemma macdonaldKBranch_pi_div_two_eq_zero {ν z : ℂ} (hzre : 0 < z.re) (hzim : 0 < z.im) :
    macdonaldKBranch (Real.pi / 2) ν z = macdonaldKBranch 0 ν z := by
  set c : ℝ := min (z.re / Real.sqrt 2) (z.im / 2)
  have hc : 0 < c := lt_min (div_pos hzre (Real.sqrt_pos.mpr zero_lt_two)) (half_pos hzim)
  have hge : ∀ θ ∈ Icc (0 : ℝ) (Real.pi / 2), ∀ u : ℝ,
      c * Real.cosh u - c ≤ (z * cosh (bentPath θ u)).re := fun θ hθ u ↦ by
    have h := re_mul_cosh_bentPath_sector_ge hzre hzim hθ.1 hθ.2 u
    linarith
  have hθ_le_pi : ∀ θ ∈ Icc (0 : ℝ) (Real.pi / 2), |θ| ≤ Real.pi := fun θ hθ ↦ by
    rw [abs_of_nonneg hθ.1]; linarith [hθ.2, Real.pi_pos]
  let F : ℝ → ℝ → ℂ := fun θ u ↦
    bentDeriv θ u * exp (-z * cosh (bentPath θ u) + ν * bentPath θ u)
  let F' : ℝ → ℝ → ℂ := fun θ u ↦
    (-I * ((Real.cosh u : ℂ)⁻¹ ^ 2) + bentDeriv θ u *
      (-I * (Real.tanh u : ℂ)) * (-z * sinh (bentPath θ u) + ν)) *
      exp (-z * cosh (bentPath θ u) + ν * bentPath θ u)
  have hF'_cont : ∀ θ : ℝ, Continuous (F' θ) := fun θ ↦ by
    have hch : Continuous (fun u : ℝ ↦ (Real.cosh u : ℂ)⁻¹ ^ 2) :=
      ((continuous_ofReal.comp Real.continuous_cosh).inv₀
        (fun u ↦ ofReal_ne_zero.mpr (Real.cosh_pos u).ne')).pow 2
    have hth : Continuous (fun u : ℝ ↦ -I * (Real.tanh u : ℂ)) :=
      continuous_const.mul (continuous_ofReal.comp Real.continuous_tanh)
    have hsh : Continuous (fun u : ℝ ↦ -z * sinh (bentPath θ u) + ν) :=
      (continuous_const.mul (continuous_sinh.comp (continuous_bentPath_u θ))).add continuous_const
    exact ((continuous_const.mul hch).add
      (((continuous_bentDeriv_u θ).mul hth).mul hsh)).mul
      (Continuous.cexp ((continuous_const.mul
        (continuous_cosh.comp (continuous_bentPath_u θ))).add
        (continuous_const.mul (continuous_bentPath_u θ))))
  let bound0 : ℝ → ℝ := fun u ↦ (1 + Real.pi) *
    Real.exp (-c * Real.cosh u + |ν.re| * |u| + (c + |ν.im| * Real.pi))
  have hbound0_int : Integrable bound0 :=
    (integrable_exp_neg_mul_cosh_add_mul_abs hc (abs_nonneg ν.re)
      (c + |ν.im| * Real.pi)).const_mul (1 + Real.pi)
  have hcont : ContinuousOn (fun θ : ℝ ↦ macdonaldKBranch θ ν z) (Icc 0 (Real.pi / 2)) := by
    refine continuousOn_const.mul (continuousOn_of_dominated
      (fun θ _ ↦ (continuous_bentIntegrand_u θ ν z).aestronglyMeasurable)
      (fun θ hθ ↦ Eventually.of_forall fun u ↦ ?_) hbound0_int
      (Eventually.of_forall fun u ↦ (continuous_bentIntegrand_theta u ν z).continuousOn))
    dsimp only [F, bound0]; rw [norm_mul]
    exact mul_le_mul ((norm_bentDeriv_le θ u).trans
      (by linarith [hθ_le_pi θ hθ] : 1 + |θ| ≤ 1 + Real.pi))
      (norm_exp_bent_le_of_re_ge (hθ_le_pi θ hθ) (hge θ hθ) u) (norm_nonneg _) (by positivity)
  have hderiv : ∀ θ ∈ Ioo (0 : ℝ) (Real.pi / 2),
      HasDerivAt (fun t : ℝ ↦ macdonaldKBranch t ν z) 0 θ := by
    intro θ hθ
    have hθIcc : θ ∈ Icc 0 (Real.pi / 2) := Ioo_subset_Icc_self hθ
    let B : ℝ → ℝ := fun u ↦
      (1 + (1 + Real.pi) * (2 * ‖z‖ * Real.exp |u| + ‖ν‖)) *
        Real.exp (-c * Real.cosh u + |ν.re| * |u| + (c + |ν.im| * Real.pi))
    have hB_int : Integrable B := by
      have hB1 := (integrable_exp_neg_mul_cosh_add_mul_abs hc (abs_nonneg ν.re)
        (c + |ν.im| * Real.pi)).const_mul (1 + (1 + Real.pi) * ‖ν‖)
      have hB2 := (integrable_exp_neg_mul_cosh_add_mul_abs hc (by positivity : 0 ≤ |ν.re| + 1)
        (c + |ν.im| * Real.pi)).const_mul ((1 + Real.pi) * (2 * ‖z‖))
      refine (hB1.add hB2).congr (Eventually.of_forall fun u ↦ ?_)
      dsimp only [Pi.add_apply, B]
      have hexp_mul : Real.exp (-c * Real.cosh u + (|ν.re| + 1) * |u| + (c + |ν.im| * Real.pi)) =
          Real.exp (-c * Real.cosh u + |ν.re| * |u| + (c + |ν.im| * Real.pi)) *
            Real.exp |u| := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hexp_mul]; ring
    have hle : ∀ u : ℝ, ∀ t ∈ Ioo (0 : ℝ) (Real.pi / 2), ‖F' t u‖ ≤ B u := by
      intro u t ht
      have htIcc : t ∈ Icc 0 (Real.pi / 2) := Ioo_subset_Icc_self ht
      dsimp only [F', B]; rw [norm_mul]
      have hcosh1 : ‖-I * ((Real.cosh u : ℂ)⁻¹ ^ 2)‖ ≤ 1 := by
        rw [norm_mul, norm_neg, norm_I, one_mul, norm_pow, norm_inv, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos (Real.cosh_pos u)]
        have hi : (Real.cosh u)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_cosh u)
        nlinarith [inv_nonneg.mpr (Real.cosh_pos u).le]
      have hbd : ‖bentDeriv t u‖ ≤ 1 + Real.pi :=
        (norm_bentDeriv_le t u).trans (by linarith [hθ_le_pi t htIcc] : 1 + |t| ≤ 1 + Real.pi)
      have hth : ‖-I * (Real.tanh u : ℂ)‖ ≤ 1 := by
        rw [norm_mul, norm_neg, norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
        exact (Real.abs_tanh_lt_one u).le
      have hsz : ‖-z * sinh (bentPath t u) + ν‖ ≤ 2 * ‖z‖ * Real.exp |u| + ‖ν‖ := by
        have hs : ‖-z * sinh (bentPath t u)‖ ≤ 2 * ‖z‖ * Real.exp |u| := by
          rw [norm_mul, norm_neg]
          have hsh : ‖sinh (bentPath t u)‖ ≤ 2 * Real.exp |u| :=
            (norm_sinh_bentPath_le t u).trans
              (mul_le_mul_of_nonneg_left (cosh_le_exp_abs u) zero_le_two)
          linarith [mul_le_mul_of_nonneg_left hsh (norm_nonneg z)]
        exact (norm_add_le _ _).trans (add_le_add_left hs _)
      have hprod : ‖bentDeriv t u * (-I * (Real.tanh u : ℂ)) * (-z * sinh (bentPath t u) + ν)‖ ≤
          (1 + Real.pi) * (2 * ‖z‖ * Real.exp |u| + ‖ν‖) := by
        rw [norm_mul, norm_mul]
        calc ‖bentDeriv t u‖ * ‖-I * (Real.tanh u : ℂ)‖ * ‖-z * sinh (bentPath t u) + ν‖
            ≤ (1 + Real.pi) * 1 * (2 * ‖z‖ * Real.exp |u| + ‖ν‖) := by gcongr
          _ = (1 + Real.pi) * (2 * ‖z‖ * Real.exp |u| + ‖ν‖) := by ring
      exact mul_le_mul ((norm_add_le _ _).trans (add_le_add hcosh1 hprod))
        (norm_exp_bent_le_of_re_ge (hθ_le_pi t htIcc) (hge t htIcc) u) (norm_nonneg _)
        (by positivity)
    have hderiv_t : ∀ u : ℝ, ∀ t ∈ Ioo (0 : ℝ) (Real.pi / 2),
        HasDerivAt (fun s : ℝ ↦ F s u) (F' t u) t := by
      intro u t _
      dsimp only [F, F']
      have hch := (hasDerivAt_cosh (bentPath t u)).comp t (hasDerivAt_bentPath_theta u t)
      have harg := (hch.const_mul (-z)).add ((hasDerivAt_bentPath_theta u t).const_mul ν)
      exact ((hasDerivAt_bentDeriv_theta u t).mul harg.cexp).congr_deriv
        (by dsimp only [Pi.add_apply, Function.comp_apply]; ring)
    have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
      (s := Ioo 0 (Real.pi / 2)) (F := F) (F' := F') (bound := B)
      (isOpen_Ioo.mem_nhds hθ)
      (Eventually.of_forall fun t ↦ (continuous_bentIntegrand_u t ν z).aestronglyMeasurable)
      (integrable_bentDeriv_mul_exp hc (hθ_le_pi θ hθIcc) (hge θ hθIcc))
      (hF'_cont θ).aestronglyMeasurable (Eventually.of_forall hle) hB_int
      (Eventually.of_forall hderiv_t)).2
    let g : ℝ → ℂ := fun u ↦
      (-I * (Real.tanh u : ℂ)) * exp (-z * cosh (bentPath θ u) + ν * bentPath θ u)
    have hg_deriv : ∀ u : ℝ, HasDerivAt g (F' θ u) u := by
      intro u
      have htanh : HasDerivAt (fun s : ℝ ↦ -I * (Real.tanh s : ℂ))
          (-I * ((Real.cosh u : ℂ)⁻¹ ^ 2)) u := by
        have h := ((Real.hasDerivAt_tanh u).ofReal_comp).const_mul (-I)
        refine h.congr_deriv ?_; push_cast; ring
      have hch := (hasDerivAt_cosh (bentPath θ u)).comp u (hasDerivAt_bentPath_u θ u)
      have harg := (hch.const_mul (-z)).add ((hasDerivAt_bentPath_u θ u).const_mul ν)
      exact (htanh.mul harg.cexp).congr_deriv
        (by dsimp only [F', Pi.add_apply, Function.comp_apply]; ring)
    have hF'_int : Integrable (F' θ) :=
      hB_int.mono' (hF'_cont θ).aestronglyMeasurable (Eventually.of_forall fun u ↦ hle u θ hθ)
    set K : ℝ := Real.exp (c + |ν.im| * Real.pi) *
      Real.exp ((|ν.re| + 1) * (Real.log (2 * (|ν.re| + 1) / c) - 1))
    have hdom : ∀ u : ℝ, ‖g u‖ ≤ K * Real.exp (-|u|) := fun u ↦ by
      dsimp only [g]
      rw [norm_mul, show ‖-I * (Real.tanh u : ℂ)‖ = |Real.tanh u| by
        rw [norm_mul, norm_neg, norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]]
      calc |Real.tanh u| * ‖exp (-z * cosh (bentPath θ u) + ν * bentPath θ u)‖
          ≤ 1 * Real.exp (-c * Real.cosh u + |ν.re| * |u| + (c + |ν.im| * Real.pi)) :=
            mul_le_mul (Real.abs_tanh_lt_one u).le
              (norm_exp_bent_le_of_re_ge (hθ_le_pi θ hθIcc) (hge θ hθIcc) u)
              (norm_nonneg _) zero_le_one
        _ = Real.exp (c + |ν.im| * Real.pi) * Real.exp (-c * Real.cosh u + |ν.re| * |u|) := by
            rw [one_mul, ← Real.exp_add]; congr 1; ring
        _ ≤ K * Real.exp (-|u|) := by
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_left
              (exp_neg_mul_cosh_mul_exp_abs_le hc (abs_nonneg ν.re) u) (Real.exp_pos _).le
    have htop := squeeze_zero (fun _ ↦ norm_nonneg _) hdom
      (by simpa using tendsto_exp_neg_abs_atTop_atBot.1.const_mul K)
    have hbot := squeeze_zero (fun _ ↦ norm_nonneg _) hdom
      (by simpa using tendsto_exp_neg_abs_atTop_atBot.2.const_mul K)
    have hint0 : ∫ u : ℝ, F' θ u = 0 := by
      simpa using integral_of_hasDerivAt_of_tendsto hg_deriv hF'_int
        (tendsto_zero_iff_norm_tendsto_zero.mpr hbot)
        (tendsto_zero_iff_norm_tendsto_zero.mpr htop)
    exact (hd.const_mul (1 / 2 : ℂ)).congr_deriv (by rw [hint0, mul_zero])
  have hpi2 : (0 : ℝ) < Real.pi / 2 := half_pos Real.pi_pos
  have hre : (macdonaldKBranch (Real.pi / 2) ν z).re = (macdonaldKBranch 0 ν z).re := by
    obtain ⟨_, _, heq⟩ := exists_hasDerivAt_eq_slope (fun t ↦ (macdonaldKBranch t ν z).re)
      (fun _ ↦ 0) hpi2 (continuous_re.comp_continuousOn hcont)
      (fun t ht ↦ (reCLM.hasFDerivAt.comp_hasDerivAt t (hderiv t ht)).congr_deriv (by simp))
    field_simp [hpi2.ne'] at heq; linarith
  have him : (macdonaldKBranch (Real.pi / 2) ν z).im = (macdonaldKBranch 0 ν z).im := by
    obtain ⟨_, _, heq⟩ := exists_hasDerivAt_eq_slope (fun t ↦ (macdonaldKBranch t ν z).im)
      (fun _ ↦ 0) hpi2 (continuous_im.comp_continuousOn hcont)
      (fun t ht ↦ (imCLM.hasFDerivAt.comp_hasDerivAt t (hderiv t ht)).congr_deriv (by simp))
    field_simp [hpi2.ne'] at heq; linarith
  exact Complex.ext hre him

private lemma macdonaldKBranch_neg_pi_div_two_eq_zero {ν z : ℂ} (hzre : 0 < z.re)
    (hzim : z.im < 0) :
    macdonaldKBranch (-Real.pi / 2) ν z = macdonaldKBranch 0 ν z := by
  have hconj := macdonaldKBranch_pi_div_two_eq_zero
    (ν := (starRingEnd ℂ) ν) (z := (starRingEnd ℂ) z) (by simpa using hzre) (by simpa using hzim)
  have h1 := macdonaldKBranch_conj (Real.pi / 2) ν z
  have h2 := macdonaldKBranch_conj 0 ν z
  rw [neg_zero] at h2
  rw [show -Real.pi / 2 = -(Real.pi / 2) by ring, h1, h2, hconj]

/-- On `{z : ℂ | 0 < z.re}`, `Complex.macdonaldK ν z` equals the horizontal branch
`Complex.macdonaldKBranch 0 ν z`. -/
theorem macdonaldK_eq_macdonaldKBranch_zero (ν : ℂ) {z : ℂ} (hz : 0 < z.re) :
    macdonaldK ν z = macdonaldKBranch 0 ν z := by
  rw [macdonaldK_def]
  exact ite_eq_left_iff.mpr fun h ↦ absurd hz h

/-- On `{z : ℂ | 0 < z.im}`, `Complex.macdonaldK ν z` equals the upper bent branch
`Complex.macdonaldKBranch (Real.pi / 2) ν z`. -/
theorem macdonaldK_eq_macdonaldKBranch_pi_div_two (ν : ℂ) {z : ℂ} (hz : 0 < z.im) :
    macdonaldK ν z = macdonaldKBranch (Real.pi / 2) ν z := by
  rw [macdonaldK_def]
  split_ifs with hre
  · exact (macdonaldKBranch_pi_div_two_eq_zero hre hz).symm
  · rfl

/-- On `{z : ℂ | z.im < 0}`, `Complex.macdonaldK ν z` equals the lower bent branch
`Complex.macdonaldKBranch (-Real.pi / 2) ν z`. -/
theorem macdonaldK_eq_macdonaldKBranch_neg_pi_div_two (ν : ℂ) {z : ℂ} (hz : z.im < 0) :
    macdonaldK ν z = macdonaldKBranch (-Real.pi / 2) ν z := by
  rw [macdonaldK_def]
  split_ifs with hre him
  · exact (macdonaldKBranch_neg_pi_div_two_eq_zero hre hz).symm
  · linarith
  · rfl

/-- Schwarz reflection for `Complex.macdonaldK` on `Complex.slitPlane`:
`macdonaldK (conj ν) (conj z) = conj (macdonaldK ν z)`. -/
theorem macdonaldK_conj (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    macdonaldK ((starRingEnd ℂ) ν) ((starRingEnd ℂ) z) = (starRingEnd ℂ) (macdonaldK ν z) := by
  rcases mem_slitPlane_iff.mp hz with hre | him
  · rw [macdonaldK_eq_macdonaldKBranch_zero _ (by simpa using hre),
      macdonaldK_eq_macdonaldKBranch_zero _ hre]
    have h := macdonaldKBranch_conj 0 ν z
    rw [neg_zero] at h
    have hconj := congrArg (starRingEnd ℂ) h
    simpa only [conj_conj] using hconj.symm
  · rcases lt_or_gt_of_ne him with hlt | hgt
    · rw [macdonaldK_eq_macdonaldKBranch_pi_div_two _ (by simpa using hlt),
        macdonaldK_eq_macdonaldKBranch_neg_pi_div_two _ hlt,
        show -Real.pi / 2 = -(Real.pi / 2) by ring, macdonaldKBranch_conj (Real.pi / 2) ν z,
        conj_conj]
    · rw [macdonaldK_eq_macdonaldKBranch_neg_pi_div_two _ (by simpa using hgt),
        macdonaldK_eq_macdonaldKBranch_pi_div_two _ hgt,
        show -Real.pi / 2 = -(Real.pi / 2) by ring,
        macdonaldKBranch_conj (Real.pi / 2) ((starRingEnd ℂ) ν) ((starRingEnd ℂ) z),
        conj_conj, conj_conj]

/-! ### Right-half-plane Schläfli representations and real-order compatibility -/

/-- Bilateral Schläfli integral representation for `0 < z.re`:
`2 * Complex.macdonaldK ν z = ∫ v : ℝ, exp (-z * cosh v + ν * v)`. -/
theorem macdonaldK_eq_bilateral_integral {ν z : ℂ} (hz : 0 < z.re) :
    2 * macdonaldK ν z = ∫ v : ℝ, exp (-z * cosh (v : ℂ) + ν * (v : ℂ)) := by
  rw [macdonaldK_eq_macdonaldKBranch_zero ν hz, macdonaldKBranch_def]
  simp only [ofReal_zero, mul_zero, zero_mul, sub_zero, one_mul]
  ring_nf

/-- Half-line Schläfli integral representation for `0 < z.re` and complex order `ν : ℂ`:
`Complex.macdonaldK ν z = ∫ t in Ioi 0, exp (-z * cosh t) * cosh (ν * t)`. -/
theorem macdonaldK_eq_integral_Ioi {ν z : ℂ} (hz : 0 < z.re) :
    macdonaldK ν z =
      ∫ t in Ioi (0 : ℝ), exp (-z * (Real.cosh t : ℂ)) * cosh (ν * (t : ℂ)) := by
  have hf : Integrable (fun v : ℝ ↦ exp (-z * cosh (v : ℂ) + ν * (v : ℂ))) :=
    macdonaldKIntegrable_iff.mpr hz
  have hf_neg : Integrable (fun v : ℝ ↦ exp (-z * cosh (v : ℂ) + (-ν) * (v : ℂ))) :=
    macdonaldKIntegrable_iff.mpr hz
  have hneg : (∫ v : ℝ, exp (-z * cosh (v : ℂ) + (-ν) * (v : ℂ))) =
      ∫ v : ℝ, exp (-z * cosh (v : ℂ) + ν * (v : ℂ)) := by
    conv_rhs => rw [← Measure.map_neg_eq_self (volume : Measure ℝ)]
    rw [integral_map measurable_neg.aemeasurable
      (hf.aestronglyMeasurable.mono_measure (Measure.map_neg_eq_self (volume : Measure ℝ)).le)]
    refine integral_congr_ae (Eventually.of_forall fun v ↦ ?_)
    dsimp only; rw [ofReal_neg, cosh_neg]; ring_nf
  let g : ℝ → ℂ := fun v ↦ exp (-z * cosh (v : ℂ)) * cosh (ν * (v : ℂ))
  have h2g_eq : ∀ v : ℝ, exp (-z * cosh (v : ℂ) + ν * (v : ℂ)) +
      exp (-z * cosh (v : ℂ) + (-ν) * (v : ℂ)) = 2 * g v := fun v ↦ by
    rw [show (-ν) * (v : ℂ) = -(ν * (v : ℂ)) by ring, exp_add, exp_add, ← mul_add,
      ← Complex.two_cosh]
    dsimp only [g]; ring
  have hsum : (∫ v : ℝ, exp (-z * cosh (v : ℂ) + ν * (v : ℂ))) +
      (∫ v : ℝ, exp (-z * cosh (v : ℂ) + (-ν) * (v : ℂ))) = 2 * ∫ v : ℝ, g v := by
    rw [← integral_add hf hf_neg, ← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall h2g_eq)
  have hg_int : Integrable g :=
    (((hf.add hf_neg).congr (Eventually.of_forall h2g_eq)).const_mul (1 / 2 : ℂ)).congr
      (Eventually.of_forall fun v ↦ by ring)
  have heven : ∫ v : ℝ, g v = 2 * ∫ t in Ioi (0 : ℝ), g t := by
    have hsplit := integral_add_compl (f := g) (s := Iic (0 : ℝ)) measurableSet_Iic hg_int
    rw [Set.compl_Iic] at hsplit
    have hIic : ∫ v in Iic (0 : ℝ), g v = ∫ t in Ioi (0 : ℝ), g t := by
      have h := integral_comp_neg_Iic (0 : ℝ) g
      have hge : (fun v : ℝ ↦ g (-v)) = g := by
        ext v; simp only [g, ofReal_neg, cosh_neg, mul_neg]
      rwa [neg_zero, hge] at h
    rw [← hsplit, hIic, two_mul]
  have hIoi : ∫ t in Ioi (0 : ℝ), g t =
      ∫ t in Ioi (0 : ℝ), exp (-z * (Real.cosh t : ℂ)) * cosh (ν * (t : ℂ)) :=
    setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by simp only [g, ofReal_cosh]
  have h2 := macdonaldK_eq_bilateral_integral (ν := ν) hz
  rw [hneg] at hsum
  linear_combination (h2 + hsum / 2 + heven + 2 * hIoi) / 2

/-- Real-order compatibility on `{z : ℂ | 0 < z.re}`:
`Complex.macdonaldK (ν : ℂ) z = Complex.besselK ν z` for `ν : ℝ`. -/
@[simp, grind =]
theorem macdonaldK_ofReal_left (ν : ℝ) {z : ℂ} (hz : 0 < z.re) :
    macdonaldK (ν : ℂ) z = besselK ν z := by
  rw [macdonaldK_eq_integral_Ioi hz, besselK_def]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  rw [← ofReal_mul, ← ofReal_cosh]

/-- Positive real-axis compatibility:
`Complex.macdonaldK (ν : ℂ) (x : ℂ) = (Real.besselK ν x : ℂ)` for `ν : ℝ` and `0 < x`. -/
theorem macdonaldK_ofReal (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    macdonaldK (ν : ℂ) (x : ℂ) = (Real.besselK ν x : ℂ) := by
  rw [macdonaldK_ofReal_left ν (by simpa using hx), besselK_ofReal]

/-! ### Holomorphy in `z ∈ slitPlane` and in `ν ∈ ℂ` -/

private lemma cosh_mul_exp_eq (w ν : ℂ) :
    cosh w * exp (ν * w) = (exp ((ν - 1) * w) + exp ((ν + 1) * w)) / 2 := by
  have hc := Complex.two_cosh w
  have he1 : exp w * exp (ν * w) = exp ((ν + 1) * w) := by rw [← exp_add]; congr 1; ring
  have he2 : exp (-w) * exp (ν * w) = exp ((ν - 1) * w) := by rw [← exp_add]; congr 1; ring
  linear_combination (exp (ν * w) * hc + he1 + he2) / 2

private lemma hasDerivAt_macdonaldKBranch_of_bound (θ : ℝ) (ν z₀ : ℂ) {U : Set ℂ}
    (hU : IsOpen U) (hz₀ : z₀ ∈ U) (hθ : |θ| ≤ Real.pi) {c C₀ : ℝ} (hc : 0 < c)
    (hge : ∀ w ∈ U, ∀ u : ℝ, c * Real.cosh u - C₀ ≤ (w * cosh (bentPath θ u)).re) :
    HasDerivAt (macdonaldKBranch θ ν)
      (-(macdonaldKBranch θ (ν - 1) z₀ + macdonaldKBranch θ (ν + 1) z₀) / 2) z₀ := by
  let F : ℂ → ℝ → ℂ := fun w u ↦
    bentDeriv θ u * exp (-w * cosh (bentPath θ u) + ν * bentPath θ u)
  let F' : ℂ → ℝ → ℂ := fun w u ↦
    -(bentDeriv θ u * cosh (bentPath θ u) * exp (-w * cosh (bentPath θ u) + ν * bentPath θ u))
  have hF'_cont : Continuous (F' z₀) :=
    ((continuous_bentDeriv_u θ).mul (continuous_cosh.comp (continuous_bentPath_u θ))).mul
      (Continuous.cexp ((continuous_const.mul
        (continuous_cosh.comp (continuous_bentPath_u θ))).add
        (continuous_const.mul (continuous_bentPath_u θ)))) |>.neg
  let B : ℝ → ℝ := fun u ↦ (1 + Real.pi) * 2 *
    Real.exp (-c * Real.cosh u + (|ν.re| + 1) * |u| + (C₀ + |ν.im| * Real.pi))
  have hB_int : Integrable B :=
    (integrable_exp_neg_mul_cosh_add_mul_abs hc (by positivity)
      (C₀ + |ν.im| * Real.pi)).const_mul ((1 + Real.pi) * 2)
  have hle : ∀ u : ℝ, ∀ w ∈ U, ‖F' w u‖ ≤ B u := by
    intro u w hw
    dsimp only [F', B]
    rw [norm_neg, norm_mul, norm_mul]
    have hcsh : ‖cosh (bentPath θ u)‖ ≤ 2 * Real.exp |u| :=
      (norm_cosh_bentPath_le θ u).trans
        (mul_le_mul_of_nonneg_left (cosh_le_exp_abs u) zero_le_two)
    have hprod := mul_le_mul ((norm_bentDeriv_le θ u).trans
      (by linarith : 1 + |θ| ≤ 1 + Real.pi)) hcsh (norm_nonneg _) (by positivity)
    have hexp := norm_exp_bent_le_of_re_ge (ν := ν) hθ (hge w hw) u
    have hexp_mul : Real.exp (-c * Real.cosh u + (|ν.re| + 1) * |u| + (C₀ + |ν.im| * Real.pi)) =
        Real.exp (-c * Real.cosh u + |ν.re| * |u| + (C₀ + |ν.im| * Real.pi)) * Real.exp |u| := by
      rw [← Real.exp_add]; congr 1; ring
    calc ‖bentDeriv θ u‖ * ‖cosh (bentPath θ u)‖ *
          ‖exp (-w * cosh (bentPath θ u) + ν * bentPath θ u)‖
        ≤ ((1 + Real.pi) * (2 * Real.exp |u|)) *
            Real.exp (-c * Real.cosh u + |ν.re| * |u| + (C₀ + |ν.im| * Real.pi)) :=
          mul_le_mul hprod hexp (norm_nonneg _) (by positivity)
      _ = (1 + Real.pi) * 2 *
            Real.exp (-c * Real.cosh u + (|ν.re| + 1) * |u| + (C₀ + |ν.im| * Real.pi)) := by
          rw [hexp_mul]; ring
  have hderiv_w : ∀ u : ℝ, ∀ w ∈ U, HasDerivAt (fun z ↦ F z u) (F' w u) w := by
    intro u w _
    dsimp only [F, F']
    have hlin : HasDerivAt (fun z : ℂ ↦ -z * cosh (bentPath θ u) + ν * bentPath θ u)
        (-cosh (bentPath θ u)) w := by
      simpa using ((hasDerivAt_id' w).neg.mul_const (cosh (bentPath θ u))).add_const
        (ν * bentPath θ u)
    exact (hlin.cexp.const_mul (bentDeriv θ u)).congr_deriv (by ring)
  have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (s := U)
    (F := F) (F' := F') (bound := B) (hU.mem_nhds hz₀)
    (Eventually.of_forall fun w ↦ (continuous_bentIntegrand_u θ ν w).aestronglyMeasurable)
    (integrable_bentDeriv_mul_exp hc hθ (hge z₀ hz₀)) hF'_cont.aestronglyMeasurable
    (Eventually.of_forall hle) hB_int (Eventually.of_forall hderiv_w)).2
  refine (hd.const_mul (1 / 2 : ℂ)).congr_deriv ?_
  let Fm : ℝ → ℂ := fun u ↦
    bentDeriv θ u * exp (-z₀ * cosh (bentPath θ u) + (ν - 1) * bentPath θ u)
  let Fp : ℝ → ℂ := fun u ↦
    bentDeriv θ u * exp (-z₀ * cosh (bentPath θ u) + (ν + 1) * bentPath θ u)
  have hFm_int : Integrable Fm := integrable_bentDeriv_mul_exp hc hθ (hge z₀ hz₀)
  have hFp_int : Integrable Fp := integrable_bentDeriv_mul_exp hc hθ (hge z₀ hz₀)
  have hcongr : (fun u : ℝ ↦ F' z₀ u) = fun u ↦ -((Fm u + Fp u) / 2) := by
    ext u; dsimp only [F', Fm, Fp]
    have hexp := cosh_mul_exp_eq (bentPath θ u) ν
    rw [exp_add, exp_add, exp_add]
    linear_combination -bentDeriv θ u * exp (-z₀ * cosh (bentPath θ u)) * hexp
  rw [hcongr, integral_neg, integral_div, integral_add hFm_int hFp_int]
  simp only [macdonaldKBranch_eq_bent]
  ring

private lemma hasDerivAt_conj_comp_conj {f : ℂ → ℂ} {d z : ℂ}
    (hf : HasDerivAt f d ((starRingEnd ℂ) z)) :
    HasDerivAt (fun w : ℂ ↦ (starRingEnd ℂ) (f ((starRingEnd ℂ) w))) ((starRingEnd ℂ) d) z := by
  rw [hasDerivAt_iff_isLittleO_nhds_zero] at hf ⊢
  rw [Asymptotics.isLittleO_iff] at hf ⊢
  intro c hc
  have htend : Tendsto (starRingEnd ℂ) (𝓝 (0 : ℂ)) (𝓝 (0 : ℂ)) := by
    simpa only [map_zero] using continuous_conj.tendsto (0 : ℂ)
  filter_upwards [htend (hf hc)] with h hh
  calc ‖(starRingEnd ℂ) (f ((starRingEnd ℂ) (z + h))) -
          (starRingEnd ℂ) (f ((starRingEnd ℂ) z)) - h • (starRingEnd ℂ) d‖
      = ‖(starRingEnd ℂ) (f ((starRingEnd ℂ) z + (starRingEnd ℂ) h) -
          f ((starRingEnd ℂ) z) - ((starRingEnd ℂ) h) • d)‖ := by
          congr 1; simp [smul_eq_mul]
    _ = ‖f ((starRingEnd ℂ) z + (starRingEnd ℂ) h) -
          f ((starRingEnd ℂ) z) - ((starRingEnd ℂ) h) • d‖ := Complex.norm_conj _
    _ ≤ c * ‖(starRingEnd ℂ) h‖ := hh
    _ = c * ‖h‖ := by rw [Complex.norm_conj]

private lemma hasDerivAt_macdonaldKBranch_pi_div_two (ν : ℂ) {z : ℂ} (hz : 0 < z.im) :
    HasDerivAt (macdonaldKBranch (Real.pi / 2) ν)
      (-(macdonaldKBranch (Real.pi / 2) (ν - 1) z +
        macdonaldKBranch (Real.pi / 2) (ν + 1) z) / 2) z := by
  let U : Set ℂ := {w : ℂ | z.im / 2 < w.im ∧ |w.re| < |z.re| + 1}
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const continuous_im).inter
      (isOpen_lt (continuous_abs.comp continuous_re) continuous_const)
  exact hasDerivAt_macdonaldKBranch_of_bound (Real.pi / 2) ν z hU_open
    ⟨half_lt_self hz, by linarith⟩
    (by rw [abs_of_nonneg (half_pos Real.pi_pos).le]; linarith [Real.pi_pos])
    (half_pos hz) (c := z.im / 2) (C₀ := z.im / 2 + (|z.re| + 1) * (Real.pi / 2))
    (fun w hw u ↦ by
      have hw1 : z.im / 2 < w.im := hw.1
      have hw2 : |w.re| < |z.re| + 1 := hw.2
      have hge := re_mul_cosh_bentPath_pi_div_two_ge (by linarith : 0 < w.im) u
      have hc0 : 0 ≤ Real.cosh u - 1 := by linarith [Real.one_le_cosh u]
      nlinarith [Real.pi_pos])

/-- Complex derivative of `Complex.macdonaldK ν` at every `z ∈ Complex.slitPlane`:
`K_ν'(z) = -(K_{ν - 1}(z) + K_{ν + 1}(z)) / 2`. -/
theorem hasDerivAt_macdonaldK (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    HasDerivAt (macdonaldK ν) (-(macdonaldK (ν - 1) z + macdonaldK (ν + 1) z) / 2) z := by
  rcases mem_slitPlane_iff.mp hz with hre | him
  · have hd := hasDerivAt_macdonaldKBranch_of_bound 0 ν z
      (isOpen_lt (continuous_const : Continuous fun _ : ℂ ↦ z.re / 2) continuous_re)
      (half_lt_self hre) (by simp [Real.pi_pos.le]) (half_pos hre) (c := z.re / 2) (C₀ := 0)
      (fun w (hw : z.re / 2 < w.re) u ↦ by
        simp only [bentPath, ofReal_zero, zero_mul, sub_zero, ← ofReal_cosh, mul_re, ofReal_re,
          ofReal_im, mul_zero, sub_zero]
        nlinarith [Real.cosh_pos u])
    have hev : macdonaldK ν =ᶠ[𝓝 z] macdonaldKBranch 0 ν := by
      filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds hre] with w hw
      exact macdonaldK_eq_macdonaldKBranch_zero ν hw
    rw [← macdonaldK_eq_macdonaldKBranch_zero (ν - 1) hre,
      ← macdonaldK_eq_macdonaldKBranch_zero (ν + 1) hre] at hd
    exact hd.congr_of_eventuallyEq hev
  · rcases lt_or_gt_of_ne him with hlt | hgt
    · have hd := hasDerivAt_macdonaldKBranch_pi_div_two ((starRingEnd ℂ) ν)
        (by simpa using neg_pos.mpr hlt : 0 < ((starRingEnd ℂ) z).im)
      have hd_conj := hasDerivAt_conj_comp_conj hd
      rw [show (fun w : ℂ ↦ (starRingEnd ℂ) (macdonaldKBranch (Real.pi / 2)
          ((starRingEnd ℂ) ν) ((starRingEnd ℂ) w))) = macdonaldKBranch (-Real.pi / 2) ν by
        ext w; rw [show -Real.pi / 2 = -(Real.pi / 2) by ring, macdonaldKBranch_conj]] at hd_conj
      have hderiv_eq : (starRingEnd ℂ) (-(macdonaldKBranch (Real.pi / 2)
          ((starRingEnd ℂ) ν - 1) ((starRingEnd ℂ) z) +
          macdonaldKBranch (Real.pi / 2) ((starRingEnd ℂ) ν + 1) ((starRingEnd ℂ) z)) / 2) =
          -(macdonaldK (ν - 1) z + macdonaldK (ν + 1) z) / 2 := by
        simp only [map_div₀, map_neg, map_add, map_ofNat]
        rw [show (starRingEnd ℂ) ν - 1 = (starRingEnd ℂ) (ν - 1) by simp,
          show (starRingEnd ℂ) ν + 1 = (starRingEnd ℂ) (ν + 1) by simp,
          ← macdonaldKBranch_conj, ← macdonaldKBranch_conj,
          show -(Real.pi / 2) = -Real.pi / 2 by ring,
          macdonaldK_eq_macdonaldKBranch_neg_pi_div_two (ν - 1) hlt,
          macdonaldK_eq_macdonaldKBranch_neg_pi_div_two (ν + 1) hlt]
      rw [hderiv_eq] at hd_conj
      exact hd_conj.congr_of_eventuallyEq (by
        filter_upwards [(isOpen_lt continuous_im continuous_const).mem_nhds hlt] with w hw
        exact macdonaldK_eq_macdonaldKBranch_neg_pi_div_two ν hw)
    · have hd := hasDerivAt_macdonaldKBranch_pi_div_two ν hgt
      rw [← macdonaldK_eq_macdonaldKBranch_pi_div_two (ν - 1) hgt,
        ← macdonaldK_eq_macdonaldKBranch_pi_div_two (ν + 1) hgt] at hd
      exact hd.congr_of_eventuallyEq (by
        filter_upwards [(isOpen_lt continuous_const continuous_im).mem_nhds hgt] with w hw
        exact macdonaldK_eq_macdonaldKBranch_pi_div_two ν hw)

/-- Derivative formula
`deriv (macdonaldK ν) z = -(macdonaldK (ν - 1) z + macdonaldK (ν + 1) z) / 2`
for every `z ∈ Complex.slitPlane`. -/
theorem deriv_macdonaldK_eq_neg_add_div (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    deriv (macdonaldK ν) z = -(macdonaldK (ν - 1) z + macdonaldK (ν + 1) z) / 2 :=
  (hasDerivAt_macdonaldK ν hz).deriv

/-- `Complex.macdonaldK ν` is complex-differentiable at every `z ∈ Complex.slitPlane`. -/
@[fun_prop]
theorem differentiableAt_macdonaldK (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    DifferentiableAt ℂ (macdonaldK ν) z :=
  (hasDerivAt_macdonaldK ν hz).differentiableAt

/-- `Complex.macdonaldK ν` is complex-differentiable on `Complex.slitPlane`. -/
@[fun_prop]
theorem differentiableOn_macdonaldK (ν : ℂ) :
    DifferentiableOn ℂ (macdonaldK ν) slitPlane :=
  fun _ hz ↦ (differentiableAt_macdonaldK ν hz).differentiableWithinAt

/-- `Complex.macdonaldK ν` is complex-analytic at every `z ∈ Complex.slitPlane`. -/
@[fun_prop]
theorem analyticAt_macdonaldK (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    AnalyticAt ℂ (macdonaldK ν) z :=
  (differentiableOn_macdonaldK ν).analyticAt (isOpen_slitPlane.mem_nhds hz)

/-- `Complex.macdonaldK ν` is complex-analytic on `Complex.slitPlane`. -/
@[fun_prop]
theorem analyticOnNhd_macdonaldK (ν : ℂ) : AnalyticOnNhd ℂ (macdonaldK ν) slitPlane :=
  fun _ hz ↦ analyticAt_macdonaldK ν hz

/-- `Complex.macdonaldK ν` is `C^∞` complex-smooth on `Complex.slitPlane`. -/
@[fun_prop]
theorem contDiffOn_macdonaldK (ν : ℂ) : ContDiffOn ℂ ⊤ (macdonaldK ν) slitPlane :=
  (analyticOnNhd_macdonaldK ν).contDiffOn isOpen_slitPlane.uniqueDiffOn

private lemma differentiable_macdonaldKBranch_left_of_bound (θ : ℝ) (z : ℂ) (hθ : |θ| ≤ Real.pi)
    {c C₀ : ℝ} (hc : 0 < c)
    (hge : ∀ u : ℝ, c * Real.cosh u - C₀ ≤ (z * cosh (bentPath θ u)).re) :
    Differentiable ℂ (fun ν : ℂ ↦ macdonaldKBranch θ ν z) := by
  intro ν₀
  set R : ℝ := ‖ν₀‖ + 1
  let F : ℂ → ℝ → ℂ := fun μ u ↦
    bentDeriv θ u * exp (-z * cosh (bentPath θ u) + μ * bentPath θ u)
  let F' : ℂ → ℝ → ℂ := fun μ u ↦
    bentDeriv θ u * bentPath θ u * exp (-z * cosh (bentPath θ u) + μ * bentPath θ u)
  have hF'_cont : Continuous (F' ν₀) :=
    ((continuous_bentDeriv_u θ).mul (continuous_bentPath_u θ)).mul
      (Continuous.cexp ((continuous_const.mul
        (continuous_cosh.comp (continuous_bentPath_u θ))).add
        (continuous_const.mul (continuous_bentPath_u θ))))
  let B : ℝ → ℝ := fun u ↦ (1 + Real.pi) * (Real.exp |u| + Real.pi) *
    Real.exp (-c * Real.cosh u + R * |u| + (C₀ + R * Real.pi))
  have hB_int : Integrable B := by
    have hB1 := (integrable_exp_neg_mul_cosh_add_mul_abs hc (by positivity : 0 ≤ R + 1)
      (C₀ + R * Real.pi)).const_mul (1 + Real.pi)
    have hB2 := (integrable_exp_neg_mul_cosh_add_mul_abs hc (by positivity : 0 ≤ R)
      (C₀ + R * Real.pi)).const_mul ((1 + Real.pi) * Real.pi)
    refine (hB1.add hB2).congr (Eventually.of_forall fun u ↦ ?_)
    dsimp only [Pi.add_apply, B]
    have hexp_mul : Real.exp (-c * Real.cosh u + (R + 1) * |u| + (C₀ + R * Real.pi)) =
        Real.exp (-c * Real.cosh u + R * |u| + (C₀ + R * Real.pi)) * Real.exp |u| := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hexp_mul]; ring
  have hle : ∀ u : ℝ, ∀ μ ∈ Metric.ball ν₀ 1, ‖F' μ u‖ ≤ B u := by
    intro u μ hμ
    have hμR : ‖μ‖ ≤ R := by
      have hd : ‖μ - ν₀‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hμ
      calc ‖μ‖ = ‖(μ - ν₀) + ν₀‖ := by ring_nf
        _ ≤ ‖μ - ν₀‖ + ‖ν₀‖ := norm_add_le _ _
        _ ≤ 1 + ‖ν₀‖ := by linarith
        _ = R := by ring
    have hexp_le : ‖exp (-z * cosh (bentPath θ u) + μ * bentPath θ u)‖ ≤
        Real.exp (-c * Real.cosh u + R * |u| + (C₀ + R * Real.pi)) := by
      refine (norm_exp_bent_le_of_re_ge hθ hge u).trans (Real.exp_le_exp.mpr ?_)
      have h1 : |μ.re| * |u| ≤ R * |u| :=
        mul_le_mul_of_nonneg_right ((abs_re_le_norm μ).trans hμR) (abs_nonneg u)
      have h2 : |μ.im| * Real.pi ≤ R * Real.pi :=
        mul_le_mul_of_nonneg_right ((abs_im_le_norm μ).trans hμR) Real.pi_pos.le
      linarith
    have hbp : ‖bentPath θ u‖ ≤ Real.exp |u| + Real.pi :=
      (norm_bentPath_le θ u).trans (add_le_add (by linarith [Real.add_one_le_exp |u|]) hθ)
    dsimp only [F', B]; rw [norm_mul, norm_mul]
    have hbd := (norm_bentDeriv_le θ u).trans (by linarith : 1 + |θ| ≤ 1 + Real.pi)
    exact mul_le_mul (mul_le_mul hbd hbp (norm_nonneg _) (by positivity)) hexp_le
      (norm_nonneg _) (by positivity)
  have hderiv_μ : ∀ u : ℝ, ∀ μ ∈ Metric.ball ν₀ 1, HasDerivAt (fun ν ↦ F ν u) (F' μ u) μ := by
    intro u μ _
    dsimp only [F, F']
    have hlin : HasDerivAt (fun ν : ℂ ↦ -z * cosh (bentPath θ u) + ν * bentPath θ u)
        (bentPath θ u) μ := by
      simpa using ((hasDerivAt_id' μ).mul_const (bentPath θ u)).const_add
        (-z * cosh (bentPath θ u))
    exact (hlin.cexp.const_mul (bentDeriv θ u)).congr_deriv (by ring)
  have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (s := Metric.ball ν₀ 1) (F := F) (F' := F') (bound := B) (Metric.ball_mem_nhds ν₀ one_pos)
    (Eventually.of_forall fun μ ↦ (continuous_bentIntegrand_u θ μ z).aestronglyMeasurable)
    (integrable_bentDeriv_mul_exp hc hθ hge) hF'_cont.aestronglyMeasurable
    (Eventually.of_forall hle) hB_int (Eventually.of_forall hderiv_μ)).2
  exact (hd.const_mul (1 / 2 : ℂ)).differentiableAt

/-- For every `z ∈ Complex.slitPlane`, `ν ↦ Complex.macdonaldK ν z` is complex-differentiable on
all of `ℂ`. -/
theorem differentiable_macdonaldK_left_slitPlane {z : ℂ} (hz : z ∈ slitPlane) :
    Differentiable ℂ (fun ν : ℂ ↦ macdonaldK ν z) := by
  rcases mem_slitPlane_iff.mp hz with hre | him
  · have hfun : (fun ν : ℂ ↦ macdonaldK ν z) = fun ν ↦ macdonaldKBranch 0 ν z :=
      funext fun ν ↦ macdonaldK_eq_macdonaldKBranch_zero ν hre
    rw [hfun]
    exact differentiable_macdonaldKBranch_left_of_bound 0 z (by simp [Real.pi_pos.le]) hre
      (c := z.re) (C₀ := 0) (fun u ↦ by
        simp only [bentPath, ofReal_zero, zero_mul, sub_zero, ← ofReal_cosh, mul_re, ofReal_re,
          ofReal_im, mul_zero, sub_zero]
        ring_nf; rfl)
  · rcases lt_or_gt_of_ne him with hlt | hgt
    · have hfun : (fun ν : ℂ ↦ macdonaldK ν z) = fun ν ↦ macdonaldKBranch (-Real.pi / 2) ν z :=
        funext fun ν ↦ macdonaldK_eq_macdonaldKBranch_neg_pi_div_two ν hlt
      rw [hfun]
      have hd := differentiable_macdonaldKBranch_left_of_bound (Real.pi / 2) ((starRingEnd ℂ) z)
        (by rw [abs_of_nonneg (half_pos Real.pi_pos).le]; linarith [Real.pi_pos])
        (neg_pos.mpr hlt) (c := -z.im) (C₀ := -z.im + |z.re| * (Real.pi / 2))
        (fun u ↦ by
          have hge := re_mul_cosh_bentPath_pi_div_two_ge (z := (starRingEnd ℂ) z)
            (by simpa using neg_pos.mpr hlt) u
          simpa using hge)
      intro ν
      have hconj := hasDerivAt_conj_comp_conj (hd ((starRingEnd ℂ) ν)).hasDerivAt
      have hEq : (fun w : ℂ ↦ (starRingEnd ℂ) (macdonaldKBranch (Real.pi / 2)
          ((starRingEnd ℂ) w) ((starRingEnd ℂ) z))) =
          fun w ↦ macdonaldKBranch (-Real.pi / 2) w z := by
        ext w; rw [show -Real.pi / 2 = -(Real.pi / 2) by ring, macdonaldKBranch_conj]
      rw [hEq] at hconj
      exact hconj.differentiableAt
    · have hfun : (fun ν : ℂ ↦ macdonaldK ν z) = fun ν ↦ macdonaldKBranch (Real.pi / 2) ν z :=
        funext fun ν ↦ macdonaldK_eq_macdonaldKBranch_pi_div_two ν hgt
      rw [hfun]
      exact differentiable_macdonaldKBranch_left_of_bound (Real.pi / 2) z
        (by rw [abs_of_nonneg (half_pos Real.pi_pos).le]; linarith [Real.pi_pos]) hgt
        (c := z.im) (C₀ := z.im + |z.re| * (Real.pi / 2))
        (re_mul_cosh_bentPath_pi_div_two_ge hgt)

/-- For every `z ∈ Complex.slitPlane`, `ν ↦ Complex.macdonaldK ν z` is entire on `ℂ`. -/
@[fun_prop]
theorem analyticOnNhd_macdonaldK_left_slitPlane {z : ℂ} (hz : z ∈ slitPlane) :
    AnalyticOnNhd ℂ (fun ν : ℂ ↦ macdonaldK ν z) univ :=
  (differentiable_macdonaldK_left_slitPlane hz).differentiableOn.analyticOnNhd isOpen_univ

/-- For every `z` with `0 < z.re`, `ν ↦ Complex.macdonaldK ν z` is entire on `ℂ`. -/
@[fun_prop]
theorem analyticOnNhd_macdonaldK_left {z : ℂ} (hz : 0 < z.re) :
    AnalyticOnNhd ℂ (fun ν : ℂ ↦ macdonaldK ν z) univ :=
  analyticOnNhd_macdonaldK_left_slitPlane (mem_slitPlane_iff.mpr (Or.inl hz))

/-- For every `z ≠ 0`, `ν ↦ Complex.besselI ν z` is entire on `ℂ`. -/
@[fun_prop]
theorem analyticOnNhd_besselI_left {z : ℂ} (hz : z ≠ 0) :
    AnalyticOnNhd ℂ (fun ν : ℂ ↦ besselI ν z) univ := by
  have hz2 : z / 2 ≠ 0 := div_ne_zero hz two_ne_zero
  have hpow : Differentiable ℂ (fun ν : ℂ ↦ (z / 2) ^ ν) := by
    rw [show (fun ν : ℂ ↦ (z / 2) ^ ν) = fun ν : ℂ ↦ exp (log (z / 2) * ν) from
      funext fun ν ↦ cpow_def_of_ne_zero hz2 ν]
    intro ν
    exact ((hasDerivAt_id' ν).const_mul (log (z / 2))).cexp.differentiableAt
  have hreg : ∀ w : ℂ, Differentiable ℂ (fun ν : ℂ ↦ regularizedHGFun 0 {ν + 1} w) := by
    intro w ν₀
    let K : ℕ := Nat.ceil (‖ν₀‖ + 1) + 1
    let g : ℕ → ℂ → ℝ := fun j ν ↦ ‖(Gamma (ν + 1 + (j : ℂ)))⁻¹‖
    have hg_bd : ∀ j : ℕ, ∃ C ≥ 0, ∀ ν ∈ Metric.closedBall ν₀ 1, g j ν ≤ C := fun j ↦ by
      have hcont : ContinuousOn (g j) (Metric.closedBall ν₀ 1) :=
        ((differentiable_one_div_Gamma.continuous.comp
          (by fun_prop : Continuous fun ν : ℂ ↦ ν + 1 + (j : ℂ))).norm).continuousOn
      obtain ⟨C, hC⟩ := (isCompact_closedBall ν₀ 1).exists_bound_of_continuousOn hcont
      refine ⟨max C 0, le_max_right _ _, fun ν hν ↦ ?_⟩
      have h1 : |g j ν| ≤ C := by simpa [Real.norm_eq_abs] using hC ν hν
      exact (le_abs_self _).trans (h1.trans (le_max_left _ _))
    choose C hC_nn hC_bd using hg_bd
    let M : ℝ := ∑ j ∈ Finset.range (K + 1), C j
    have hM_nn : 0 ≤ M := Finset.sum_nonneg fun j _ ↦ hC_nn j
    let F : ℕ → ℂ → ℂ := fun j ν ↦ (Gamma (ν + 1 + (j : ℂ)))⁻¹ * (w ^ j / (j ! : ℂ))
    have hF_sum : ∀ ν : ℂ, regularizedHGFun 0 {ν + 1} w = ∑' j : ℕ, F j ν := by
      intro ν; rw [← (hasSum_regularizedHGFun (a := 0) (b := {ν + 1}) (by simp) w).tsum_eq]
      congr 1; ext j; rw [regularizedHGFunCoeff_zero_singleton]; ring
    have hF_diff : ∀ j : ℕ, DifferentiableOn ℂ (F j) (Metric.ball ν₀ 1) := fun j ↦
      ((differentiable_one_div_Gamma.comp
        (by fun_prop : Differentiable ℂ fun ν : ℂ ↦ ν + 1 + (j : ℂ))).mul_const
        _).differentiableOn
    have hF_le : ∀ (j : ℕ) (ν : ℂ), ν ∈ Metric.ball ν₀ 1 →
        ‖F j ν‖ ≤ M * (‖w‖ ^ j / (j ! : ℝ)) := by
      intro j ν hν
      have hν_cl : ν ∈ Metric.closedBall ν₀ 1 := Metric.ball_subset_closedBall hν
      have hg_le : g j ν ≤ M := by
        rcases le_or_gt j K with hj | hj
        · exact (hC_bd j ν hν_cl).trans (Finset.single_le_sum (fun i _ ↦ hC_nn i)
            (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)))
        · obtain ⟨k, hk⟩ : ∃ k : ℕ, j = K + k := ⟨j - K, by omega⟩
          have hre1 : 1 ≤ (ν + 1 + (K : ℂ)).re := by
            have hdist : ‖ν - ν₀‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hν
            have hnorm : ‖ν‖ ≤ ‖ν₀‖ + 1 := by
              have h := norm_add_le (ν - ν₀) ν₀; rw [sub_add_cancel] at h; linarith
            have hre_lb : -(‖ν₀‖ + 1) ≤ ν.re := by linarith [abs_re_le_norm ν, neg_abs_le ν.re]
            have hceil : ‖ν₀‖ + 1 ≤ (Nat.ceil (‖ν₀‖ + 1) : ℝ) := Nat.le_ceil _
            simp only [add_re, one_re, natCast_re, Nat.cast_add, Nat.cast_one, K]; linarith
          have hgam := norm_inv_Gamma_add_natCast_le hre1 k
          have hk1 : (1 : ℝ) ≤ (k ! : ℝ) := by exact_mod_cast Nat.factorial_pos k
          have hK_le : g K ν ≤ M := (hC_bd K ν hν_cl).trans
            (Finset.single_le_sum (fun i _ ↦ hC_nn i) (Finset.mem_range.mpr (Nat.lt_succ_self K)))
          have hgj : g j ν = ‖(Gamma ((ν + 1 + (K : ℂ)) + (k : ℂ)))⁻¹‖ := by
            dsimp only [g]; rw [hk]; push_cast; ring_nf
          exact hgj.trans_le (hgam.trans ((div_le_div_of_nonneg_left (norm_nonneg _)
            zero_lt_one hk1).trans (by simpa only [div_one] using hK_le)))
      dsimp only [F, g] at hg_le ⊢
      rw [norm_mul, norm_div, norm_pow, Complex.norm_natCast]
      exact mul_le_mul_of_nonneg_right hg_le (by positivity)
    have hd_ball := differentiableOn_tsum_of_summable_norm
      ((Real.summable_pow_div_factorial ‖w‖).mul_left M) hF_diff Metric.isOpen_ball hF_le
    rw [show (fun ν : ℂ ↦ regularizedHGFun 0 {ν + 1} w) = fun ν : ℂ ↦ ∑' j : ℕ, F j ν from
      funext hF_sum]
    exact hd_ball.differentiableAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self one_pos))
  have hdiff : Differentiable ℂ (fun ν : ℂ ↦ besselI ν z) := by
    rw [show (fun ν : ℂ ↦ besselI ν z) =
        fun ν : ℂ ↦ (z / 2) ^ ν * regularizedHGFun 0 {ν + 1} ((z / 2) ^ 2) from
      funext fun ν ↦ besselI_def ν z]
    exact hpow.mul (hreg ((z / 2) ^ 2))
  exact hdiff.differentiableOn.analyticOnNhd isOpen_univ

/-! ### Contiguous recurrence, modified Bessel ODE, and Macdonald connection on `slitPlane` -/

private lemma tendsto_one_add_one_div_atTop :
    Tendsto (fun n : ℕ ↦ ((1 + 1 / ((n : ℝ) + 1) : ℝ) : ℂ)) atTop (𝓝[≠] (1 : ℂ)) := by
  have hre : Tendsto (fun n : ℕ ↦ (1 : ℝ) + 1 / ((n : ℝ) + 1)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add tendsto_one_div_add_atTop_nhds_zero_nat
  exact tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    ((continuous_ofReal.tendsto 1).comp hre) (Eventually.of_forall fun n heq ↦ by
      have h := congrArg Complex.re heq
      simp only [ofReal_re, one_re] at h
      linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity])

private lemma eqOn_univ_of_eqOn_pos {f g : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f univ) (hg : AnalyticOnNhd ℂ g univ)
    (hpos : ∀ r : ℝ, 0 < r → f (r : ℂ) = g (r : ℂ)) : ∀ ν : ℂ, f ν = g ν := fun ν ↦
  hf.eqOn_of_preconnected_of_frequently_eq hg isPreconnected_univ (mem_univ (1 : ℂ))
    (tendsto_one_add_one_div_atTop.frequently
      (Frequently.of_forall fun n ↦ hpos _ (by positivity)))
    (mem_univ ν)

private lemma eqOn_slitPlane_of_eqOn_pos {f g : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f slitPlane) (hg : AnalyticOnNhd ℂ g slitPlane)
    (hpos : ∀ x : ℝ, 0 < x → f (x : ℂ) = g (x : ℂ)) : EqOn f g slitPlane :=
  hf.eqOn_of_preconnected_of_frequently_eq hg
    (starConvex_one_slitPlane.isPathConnected one_mem_slitPlane).isConnected.isPreconnected
    one_mem_slitPlane
    (tendsto_one_add_one_div_atTop.frequently
      (Frequently.of_forall fun n ↦ hpos _ (by positivity)))

/-- Contiguous recurrence for complex-order `Complex.macdonaldK` on `Complex.slitPlane`:
`K_{ν + 1}(z) - K_{ν - 1}(z) = (2 ν / z) K_ν(z)`. -/
theorem macdonaldK_add_one_sub_macdonaldK_sub_one (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    macdonaldK (ν + 1) z - macdonaldK (ν - 1) z = 2 * ν / z * macdonaldK ν z := by
  have hmul : z * (macdonaldK (ν + 1) z - macdonaldK (ν - 1) z) = 2 * ν * macdonaldK ν z := by
    refine eqOn_slitPlane_of_eqOn_pos
      (analyticOnNhd_id.mul
        ((analyticOnNhd_macdonaldK (ν + 1)).sub (analyticOnNhd_macdonaldK (ν - 1))))
      (analyticOnNhd_const.mul (analyticOnNhd_macdonaldK ν)) (fun x hx ↦ ?_) hz
    simp only [Pi.sub_apply]
    have hx' : 0 < (x : ℂ).re := by simpa using hx
    refine eqOn_univ_of_eqOn_pos
      (analyticOnNhd_const.mul
        (((analyticOnNhd_macdonaldK_left hx').comp (analyticOnNhd_id.add analyticOnNhd_const)
          fun _ _ ↦ mem_univ _).sub
          ((analyticOnNhd_macdonaldK_left hx').comp (analyticOnNhd_id.sub analyticOnNhd_const)
            fun _ _ ↦ mem_univ _)))
      ((analyticOnNhd_const.mul analyticOnNhd_id).mul (analyticOnNhd_macdonaldK_left hx'))
      (fun r _ ↦ ?_) ν
    simp only [Pi.sub_apply, Pi.add_apply, Function.comp_apply]
    rw [show (r : ℂ) + 1 = ((r + 1 : ℝ) : ℂ) by push_cast; ring,
      show (r : ℂ) - 1 = ((r - 1 : ℝ) : ℂ) by push_cast; ring,
      macdonaldK_ofReal _ hx, macdonaldK_ofReal _ hx, macdonaldK_ofReal _ hx]
    have hR := Real.besselK_add_one_sub_besselK_sub_one r hx
    have hR' : x * (Real.besselK (r + 1) x - Real.besselK (r - 1) x) =
        2 * r * Real.besselK r x := by field_simp [hx.ne'] at hR; linarith
    exact_mod_cast hR'
  field_simp [slitPlane_ne_zero hz]; linear_combination hmul

/-- Order-raising derivative formula `deriv (macdonaldK ν) z = (ν / z) K_ν(z) - K_{ν + 1}(z)`
for every `ν : ℂ` and `z ∈ Complex.slitPlane`. -/
theorem deriv_macdonaldK (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    deriv (macdonaldK ν) z = ν / z * macdonaldK ν z - macdonaldK (ν + 1) z := by
  rw [deriv_macdonaldK_eq_neg_add_div ν hz]
  linear_combination (macdonaldK_add_one_sub_macdonaldK_sub_one ν hz) / 2

/-- **Complex modified Bessel differential equation** for `Complex.macdonaldK ν` on
`Complex.slitPlane`: `z² K_ν''(z) + z K_ν'(z) - (z² + ν²) K_ν(z) = 0`. -/
theorem sq_mul_deriv_deriv_macdonaldK_sub (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    z ^ 2 * deriv (deriv (macdonaldK ν)) z + z * deriv (macdonaldK ν) z -
      (z ^ 2 + ν ^ 2) * macdonaldK ν z = 0 := by
  have hev : deriv (macdonaldK ν) =ᶠ[𝓝 z]
      fun w ↦ -(macdonaldK (ν - 1) w + macdonaldK (ν + 1) w) / 2 := by
    filter_upwards [isOpen_slitPlane.mem_nhds hz] with w hw using
      deriv_macdonaldK_eq_neg_add_div ν hw
  have hd2 := ((((hasDerivAt_macdonaldK (ν - 1) hz).add
    (hasDerivAt_macdonaldK (ν + 1) hz)).neg).div_const 2).congr_of_eventuallyEq hev
  have h0 := macdonaldK_add_one_sub_macdonaldK_sub_one ν hz
  have hm := macdonaldK_add_one_sub_macdonaldK_sub_one (ν - 1) hz
  have hp := macdonaldK_add_one_sub_macdonaldK_sub_one (ν + 1) hz
  rw [hd2.deriv, deriv_macdonaldK_eq_neg_add_div ν hz, show ν - 1 + 1 = ν by ring,
    show ν + 1 - 1 = ν by ring]
  rw [show ν - 1 + 1 = ν by ring] at hm; rw [show ν + 1 - 1 = ν by ring] at hp
  field_simp [slitPlane_ne_zero hz] at h0 hm hp
  linear_combination -z / 4 * hm + z / 4 * hp + ν / 2 * h0

/-- **Macdonald connection formula (product form)** for complex order `ν : ℂ` on
`Complex.slitPlane`: `2 sin (π ν) K_ν(z) = π (I_{-ν}(z) - I_ν(z))`. -/
theorem two_mul_sin_pi_mul_macdonaldK (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    2 * sin ((Real.pi : ℂ) * ν) * macdonaldK ν z =
      (Real.pi : ℂ) * (besselI (-ν) z - besselI ν z) := by
  refine eqOn_slitPlane_of_eqOn_pos
    (analyticOnNhd_const.mul (analyticOnNhd_macdonaldK ν))
    (analyticOnNhd_const.mul ((analyticOnNhd_besselI (-ν)).sub (analyticOnNhd_besselI ν)))
    (fun x hx ↦ ?_) hz
  simp only [Pi.sub_apply]
  have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx.ne'
  have hx' : 0 < (x : ℂ).re := by simpa using hx
  refine eqOn_univ_of_eqOn_pos
    ((analyticOnNhd_const.mul (analyticOnNhd_sin.comp
      (analyticOnNhd_const.mul analyticOnNhd_id) fun _ _ ↦ mem_univ _)).mul
      (analyticOnNhd_macdonaldK_left hx'))
    (analyticOnNhd_const.mul
      (((analyticOnNhd_besselI_left hx0).comp analyticOnNhd_id.neg fun _ _ ↦ mem_univ _).sub
        (analyticOnNhd_besselI_left hx0)))
    (fun r _ ↦ ?_) ν
  simp only [Pi.sub_apply, Function.comp_apply, Pi.neg_apply]
  rw [macdonaldK_ofReal r hx, ← Real.ofReal_besselI_of_pos r hx,
    show -(r : ℂ) = ((-r : ℝ) : ℂ) by push_cast; ring,
    ← Real.ofReal_besselI_of_pos (-r) hx, ← ofReal_mul, ← ofReal_sin]
  exact_mod_cast Real.two_mul_sin_pi_mul_besselK r hx

/-- **Macdonald connection formula (quotient form)** for complex order `ν : ℂ` with
`sin (π ν) ≠ 0` on `Complex.slitPlane`:
`K_ν(z) = π / (2 sin (π ν)) * (I_{-ν}(z) - I_ν(z))`. -/
theorem macdonaldK_eq_pi_div_two_mul_sin {ν : ℂ} (hsin : sin ((Real.pi : ℂ) * ν) ≠ 0)
    {z : ℂ} (hz : z ∈ slitPlane) :
    macdonaldK ν z =
      (Real.pi : ℂ) / (2 * sin ((Real.pi : ℂ) * ν)) * (besselI (-ν) z - besselI ν z) := by
  field_simp [hsin]; linear_combination two_mul_sin_pi_mul_macdonaldK ν hz

/-! ### Half-integer closed form and concrete witnesses -/

private lemma pi_div_two_mul_mem_slitPlane {z : ℂ} (hz : z ∈ slitPlane) :
    (Real.pi : ℂ) / (2 * z) ∈ slitPlane := by
  have hz0 : z ≠ 0 := slitPlane_ne_zero hz
  have hinv : z⁻¹ ∈ slitPlane := by
    rw [mem_slitPlane_iff] at hz ⊢
    rw [inv_re, inv_im]
    have hns : 0 < normSq z := normSq_pos.mpr hz0
    rcases hz with hre | him
    · exact Or.inl (div_pos hre hns)
    · exact Or.inr (div_ne_zero (neg_ne_zero.mpr him) hns.ne')
  have hpi2 : (0 : ℝ) < Real.pi / 2 := half_pos Real.pi_pos
  have heq : (Real.pi : ℂ) / (2 * z) = ((Real.pi / 2 : ℝ) : ℂ) * z⁻¹ := by push_cast; ring
  rw [heq, mem_slitPlane_iff]
  rw [mem_slitPlane_iff] at hinv
  rcases hinv with hre | him
  · exact Or.inl (by simpa [re_ofReal_mul] using mul_pos hpi2 hre)
  · exact Or.inr (by simpa [im_ofReal_mul] using mul_ne_zero hpi2.ne' him)

/-- Exact half-integer closed form on `Complex.slitPlane`:
`K_{1/2}(z) = (π / (2 * z)) ^ (1 / 2 : ℂ) * exp (-z)`. -/
theorem macdonaldK_one_half {z : ℂ} (hz : z ∈ slitPlane) :
    macdonaldK (1 / 2) z = ((Real.pi : ℂ) / (2 * z)) ^ (1 / 2 : ℂ) * exp (-z) := by
  have hpow : AnalyticOnNhd ℂ (fun w : ℂ ↦ ((Real.pi : ℂ) / (2 * w)) ^ (1 / 2 : ℂ) * exp (-w))
      slitPlane := fun w hw ↦
    (((analyticAt_const.div (analyticAt_const.mul analyticAt_id)
      (mul_ne_zero two_ne_zero (slitPlane_ne_zero hw))).cpow
      analyticAt_const (pi_div_two_mul_mem_slitPlane hw)).mul (analyticAt_id.neg.cexp))
  refine eqOn_slitPlane_of_eqOn_pos (analyticOnNhd_macdonaldK (1 / 2)) hpow (fun x hx ↦ ?_) hz
  rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring,
    macdonaldK_ofReal (1 / 2) hx, Real.besselK_one_half hx]
  have hnn : 0 ≤ Real.pi / (2 * x) := by positivity
  rw [Real.sqrt_eq_rpow, ofReal_mul, ofReal_cpow hnn, ofReal_exp, ofReal_neg]
  push_cast; rfl

/-- Exact evaluation at `ν = 1 / 2` and `z = I`:
`K_{1/2}(i) = (π / (2 * i)) ^ (1 / 2 : ℂ) * exp (-i)`. -/
theorem macdonaldK_one_half_I :
    macdonaldK (1 / 2) I = ((Real.pi : ℂ) / (2 * I)) ^ (1 / 2 : ℂ) * exp (-I) :=
  macdonaldK_one_half (mem_slitPlane_iff.mpr (Or.inr one_ne_zero))

private lemma macdonaldK_one_half_ne_zero {z : ℂ} (hz : z ∈ slitPlane) :
    macdonaldK (1 / 2) z ≠ 0 := by
  rw [macdonaldK_one_half hz]
  have hbase : (Real.pi : ℂ) / (2 * z) ≠ 0 := div_ne_zero
    (ofReal_ne_zero.mpr Real.pi_ne_zero) (mul_ne_zero two_ne_zero (slitPlane_ne_zero hz))
  exact mul_ne_zero (by rw [cpow_def_of_ne_zero hbase]; exact exp_ne_zero _) (exp_ne_zero _)

/-- Nonvanishing witness on the imaginary axis (`ν = 1 / 2`, `z = I`): `K_{1/2}(i) ≠ 0`. -/
theorem macdonaldK_one_half_I_ne_zero : macdonaldK (1 / 2) I ≠ 0 :=
  macdonaldK_one_half_ne_zero (mem_slitPlane_iff.mpr (Or.inr one_ne_zero))

/-- Left-half-plane closed-form witness (`z = -1 + i ∈ slitPlane`, outside `{0 < z.re}`):
`K_{1/2}(-1 + i) = (π / (2 * (-1 + i))) ^ (1 / 2 : ℂ) * exp (-(-1 + i))`. -/
theorem macdonaldK_one_half_neg_one_add_I :
    macdonaldK (1 / 2) (-1 + I) =
      ((Real.pi : ℂ) / (2 * (-1 + I))) ^ (1 / 2 : ℂ) * exp (-(-1 + I)) :=
  macdonaldK_one_half (mem_slitPlane_iff.mpr (Or.inr (by simp)))

/-- Nonvanishing left-half-plane witness (`z = -1 + i`): `K_{1/2}(-1 + i) ≠ 0`, while the
unbent bilateral integral diverges (`¬ MacdonaldKIntegrable (1 / 2) (-1 + i)`). -/
theorem macdonaldK_one_half_neg_one_add_I_ne_zero :
    macdonaldK (1 / 2) (-1 + I) ≠ 0 ∧ ¬ MacdonaldKIntegrable (1 / 2) (-1 + I) :=
  ⟨macdonaldK_one_half_ne_zero (mem_slitPlane_iff.mpr (Or.inr (by simp))), by simp⟩

/-- Concrete real-axis evaluation at `(ν, z) = (0, 1)`:
`Complex.macdonaldK 0 1 = (Real.besselK 0 1 : ℂ)`. -/
theorem macdonaldK_zero_one_eq : macdonaldK 0 1 = (Real.besselK 0 1 : ℂ) := by
  simpa using macdonaldK_ofReal 0 zero_lt_one

/-- Nonvanishing real-axis witness at `(0, 1)`: `Complex.macdonaldK 0 1 ≠ 0`. -/
theorem macdonaldK_zero_one_ne_zero : macdonaldK 0 1 ≠ 0 := by
  rw [macdonaldK_zero_one_eq]
  exact ofReal_ne_zero.mpr (Real.besselK_pos 0 zero_lt_one).ne'

end Complex

end
