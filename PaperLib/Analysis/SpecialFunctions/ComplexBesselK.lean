module

public import PaperLib.Analysis.SpecialFunctions.HankelAsymptotics
public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.FirstKind

import PaperLib.Analysis.SpecialFunctions.Airy
import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Complex-Argument Modified Bessel Function of the Second Kind

Complex-argument theory of Macdonald's modified Bessel function `Complex.besselK` on
`{z : ℂ | 0 < z.re}`, extending `Real.besselK` and `Complex.besselI`:

1. **Definition, integrability, real-axis bridge, and modulus bound**: `Complex.besselK` via
   Schläfli's integral, sharp domain `BesselKIntegrable ν z ↔ 0 < z.re`, `besselK_ofReal`,
   `besselK_neg_left`, and `‖besselK ν z‖ ≤ Real.besselK ν z.re`.
2. **Holomorphy, ODE, and Macdonald connection**: differentiation under the integral sign,
   `DifferentiableOn`/`AnalyticOnNhd`/`ContDiffOn ℂ ⊤`, contiguous recurrence, complex modified
   Bessel ODE, scaled radial ODE for `r ↦ K_ν(β * r)`, and Macdonald's connection formula.
3. **Small-argument asymptotics, `r ∂_r`-regularity, and weighted $L^2$ criterion**:
   `besselKLeadNegCoeff`, `besselKLeadPosCoeff`, `besselKRemainder` with `O(r^{2 - ν})` bounds for
   `R`, `r R'`, and `r (r R')'` when `0 < ν < 1`, positive-integer limit
   `r^n K_n(β r) → 2^{n - 1} (n - 1)! / β^n`, and `r ‖K_ν(β r)‖²` integrable on `(0, ∞) ↔ |ν| < 1`.
4. **Leading-coefficient matrix**: `besselKLeadMatrixDet`, nonvanishing on `β_± = exp (∓I π / 4)`
   for `0 < ν < 1`, and unique spanning of arbitrary `(r^{-ν}, r^ν)` data.

## Main declarations

* `Complex.besselK`, `Complex.BesselKIntegrable`, `Complex.besselKIntegrable_iff`,
  `Complex.besselK_ofReal`, `Complex.besselK_neg_left`, `Complex.norm_besselK_le`.
* `Complex.hasDerivAt_besselK`, `Complex.differentiableOn_besselK`, `Complex.analyticOnNhd_besselK`,
  `Complex.contDiffOn_besselK`, `Complex.besselK_add_one_sub_besselK_sub_one`,
  `Complex.sq_mul_deriv_deriv_besselK_sub`, `Complex.two_mul_sin_pi_mul_besselK`,
  `Complex.sq_mul_deriv_deriv_besselK_mul_sub`, `Complex.radialBesselOp_besselK_mul`.
* `Complex.besselKLeadNegCoeff`, `Complex.besselKLeadPosCoeff`, `Complex.besselKRemainder`,
  `Complex.isBigO_*besselKRemainder_nhdsGT_zero`, `Complex.tendsto_pow_mul_besselK_nat_nhdsGT_zero`,
  `Complex.integrableOn_mul_norm_besselK_sq_iff`.
* `Complex.besselKLeadMatrixDet`, `Complex.besselKLeadMatrixDet_exp_pi_div_four_ne_zero`,
  `Complex.existsUnique_linearComb_besselKLead_exp_pi_div_four`.
-/

public section

noncomputable section

open Filter Set MeasureTheory Asymptotics
open scoped Nat Topology Real

namespace Complex

/-! ### Definition, sharp integrability domain, real-axis bridge, and modulus bound -/

/-- Complex-argument Macdonald modified Bessel function of the second kind on `{z : ℂ | 0 < z.re}`,
defined via Schläfli's hyperbolic integral
`K_ν(z) = ∫ t in Ioi 0, exp (-z * cosh t) * cosh (ν * t)`. -/
@[pp_nodot]
def besselK (ν : ℝ) (z : ℂ) : ℂ :=
  ∫ t in Ioi (0 : ℝ), exp (-z * (Real.cosh t : ℂ)) * (Real.cosh (ν * t) : ℂ)

/-- Unfolding formula for `Complex.besselK`. -/
theorem besselK_def (ν : ℝ) (z : ℂ) :
    besselK ν z = ∫ t in Ioi (0 : ℝ), exp (-z * (Real.cosh t : ℂ)) * (Real.cosh (ν * t) : ℂ) := by
  rfl

/-- Integrability predicate for Schläfli's integral defining `Complex.besselK ν z` on `(0, ∞)`. -/
def BesselKIntegrable (ν : ℝ) (z : ℂ) : Prop :=
  IntegrableOn (fun t : ℝ ↦ exp (-z * (Real.cosh t : ℂ)) * (Real.cosh (ν * t) : ℂ)) (Ioi 0)

/-- Unfolding formula for `Complex.BesselKIntegrable`. -/
theorem besselKIntegrable_def (ν : ℝ) (z : ℂ) :
    BesselKIntegrable ν z ↔
      IntegrableOn (fun t : ℝ ↦ exp (-z * (Real.cosh t : ℂ)) * (Real.cosh (ν * t) : ℂ))
        (Ioi 0) := by
  rfl

private lemma norm_besselKIntegrand (ν : ℝ) (z : ℂ) (t : ℝ) :
    ‖exp (-z * (Real.cosh t : ℂ)) * (Real.cosh (ν * t) : ℂ)‖ =
      Real.exp (-z.re * Real.cosh t) * Real.cosh (ν * t) := by
  rw [norm_mul, Complex.norm_exp, norm_real, Real.norm_eq_abs, abs_of_pos (Real.cosh_pos _)]; simp

/-- Sharp integrability domain characterization: `Complex.BesselKIntegrable ν z ↔ 0 < z.re`. -/
@[simp, grind =]
theorem besselKIntegrable_iff {ν : ℝ} {z : ℂ} : BesselKIntegrable ν z ↔ 0 < z.re := by
  rw [besselKIntegrable_def, ← Real.besselKIntegrable_iff (ν := ν) (x := z.re),
    Real.besselKIntegrable_def, IntegrableOn,
    ← integrable_norm_iff (by fun_prop : Continuous _).aestronglyMeasurable]
  simp_rw [norm_besselKIntegrand]; rfl

/-- For `0 < z.re`, Schläfli's complex integrand is integrable on `(0, ∞)`. -/
theorem integrableOn_exp_neg_mul_cosh_mul_cosh (ν : ℝ) {z : ℂ} (hz : 0 < z.re) :
    IntegrableOn (fun t : ℝ ↦ exp (-z * (Real.cosh t : ℂ)) * (Real.cosh (ν * t) : ℂ)) (Ioi 0) :=
  besselKIntegrable_iff.mpr hz

/-- Non-vacuity witness: for every `ν : ℝ`, there exists `z : ℂ` satisfying `BesselKIntegrable`. -/
theorem exists_besselKIntegrable (ν : ℝ) : ∃ z : ℂ, BesselKIntegrable ν z :=
  ⟨1, besselKIntegrable_iff.mpr (by simp)⟩

/-- Non-tautology witness: for every `ν : ℝ`, there exists `z : ℂ` failing `BesselKIntegrable`. -/
theorem exists_not_besselKIntegrable (ν : ℝ) : ∃ z : ℂ, ¬ BesselKIntegrable ν z :=
  ⟨I, by simp⟩

/-- Unconditional real-axis compatibility: `Complex.besselK ν (x : ℂ) = (Real.besselK ν x : ℂ)`. -/
@[simp, grind =]
theorem besselK_ofReal (ν x : ℝ) : besselK ν (x : ℂ) = (Real.besselK ν x : ℂ) := by
  rw [besselK_def, Real.besselK_def]
  simpa [ofReal_exp] using integral_ofReal (𝕜 := ℂ) (μ := volume.restrict (Ioi (0 : ℝ)))
    (f := fun t : ℝ ↦ Real.exp (-x * Real.cosh t) * Real.cosh (ν * t))

/-- Order symmetry `Complex.besselK (-ν) z = Complex.besselK ν z`. -/
@[simp, grind =]
theorem besselK_neg_left (ν : ℝ) (z : ℂ) : besselK (-ν) z = besselK ν z := by
  simp only [besselK_def, neg_mul, Real.cosh_neg]

/-- Modulus bound `‖Complex.besselK ν z‖ ≤ Real.besselK ν z.re` (unconditional on `ℂ`). -/
theorem norm_besselK_le (ν : ℝ) (z : ℂ) : ‖besselK ν z‖ ≤ Real.besselK ν z.re := by
  rw [besselK_def, Real.besselK_def]
  exact (norm_integral_le_integral_norm _).trans_eq (by simp_rw [norm_besselKIntegrand])

/-! ### Holomorphy, derivatives, ODE, and Macdonald connection on `{z : ℂ | 0 < z.re}` -/

private lemma two_mul_cosh_mul_cosh (ν t : ℝ) :
    2 * Real.cosh t * Real.cosh (ν * t) = Real.cosh ((ν - 1) * t) + Real.cosh ((ν + 1) * t) := by
  rw [show (ν - 1) * t = ν * t - t by ring, show (ν + 1) * t = ν * t + t by ring,
    Real.cosh_sub, Real.cosh_add]; ring

/-- Complex derivative `K_ν'(z) = -(K_{ν - 1}(z) + K_{ν + 1}(z)) / 2` for `0 < z.re`. -/
theorem hasDerivAt_besselK (ν : ℝ) {z : ℂ} (hz : 0 < z.re) :
    HasDerivAt (besselK ν) (-(besselK (ν - 1) z + besselK (ν + 1) z) / 2) z := by
  have hz2 : 0 < z.re / 2 := half_pos hz
  let F : ℂ → ℝ → ℂ := fun w t ↦ exp (-w * (Real.cosh t : ℂ)) * (Real.cosh (ν * t) : ℂ)
  let F' : ℂ → ℝ → ℂ := fun w t ↦
    -(exp (-w * (Real.cosh t : ℂ)) * (Real.cosh t : ℂ) * (Real.cosh (ν * t) : ℂ))
  have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ioi (0 : ℝ))) (s := {w : ℂ | z.re / 2 < w.re}) (F := F) (F' := F')
    (bound := fun t ↦ (Real.exp (-(z.re / 2) * Real.cosh t) * Real.cosh ((ν - 1) * t) +
      Real.exp (-(z.re / 2) * Real.cosh t) * Real.cosh ((ν + 1) * t)) / 2)
    ((isOpen_lt continuous_const continuous_re).mem_nhds (half_lt_self hz))
    (Eventually.of_forall fun w ↦ (by fun_prop : Continuous (F w)).aestronglyMeasurable)
    (integrableOn_exp_neg_mul_cosh_mul_cosh ν hz)
    (by fun_prop : Continuous (F' z)).aestronglyMeasurable
    (Eventually.of_forall fun t w (hw : z.re / 2 < w.re) ↦ by
      dsimp only [F']
      rw [norm_neg, norm_mul, norm_mul, Complex.norm_exp, norm_real, norm_real, Real.norm_eq_abs,
        Real.norm_eq_abs, abs_of_pos (Real.cosh_pos t), abs_of_pos (Real.cosh_pos _),
        show (-w * (Real.cosh t : ℂ)).re = -w.re * Real.cosh t by simp]
      have hexp := Real.exp_le_exp.mpr (show -w.re * Real.cosh t ≤ -(z.re / 2) * Real.cosh t by
        nlinarith [Real.cosh_pos t])
      have h1 : Real.exp (-w.re * Real.cosh t) * Real.cosh t * Real.cosh (ν * t) ≤
          Real.exp (-(z.re / 2) * Real.cosh t) * Real.cosh t * Real.cosh (ν * t) := by
        nlinarith [mul_pos (Real.cosh_pos t) (Real.cosh_pos (ν * t))]
      linarith [show Real.exp (-(z.re / 2) * Real.cosh t) * Real.cosh t * Real.cosh (ν * t) =
          (Real.exp (-(z.re / 2) * Real.cosh t) * Real.cosh ((ν - 1) * t) +
            Real.exp (-(z.re / 2) * Real.cosh t) * Real.cosh ((ν + 1) * t)) / 2 by
        linear_combination Real.exp (-(z.re / 2) * Real.cosh t) / 2 * two_mul_cosh_mul_cosh ν t])
    (((Real.integrableOn_exp_neg_mul_cosh_mul_cosh (ν - 1) hz2).add
      (Real.integrableOn_exp_neg_mul_cosh_mul_cosh (ν + 1) hz2)).div_const 2)
    (Eventually.of_forall fun t w _ ↦ by
      have h1 : HasDerivAt (fun u : ℂ ↦ -u * (Real.cosh t : ℂ)) (-(Real.cosh t : ℂ)) w :=
        ((hasDerivAt_id w).neg.mul_const _).congr_deriv (by ring)
      exact (h1.cexp.mul_const _).congr_deriv (by dsimp only [F']; ring))).2
  refine hd.congr_deriv ?_
  have hcongr : (fun t : ℝ ↦ F' z t) = fun t ↦
      -((exp (-z * (Real.cosh t : ℂ)) * (Real.cosh ((ν - 1) * t) : ℂ) +
        exp (-z * (Real.cosh t : ℂ)) * (Real.cosh ((ν + 1) * t) : ℂ)) / 2) := by
    ext t; dsimp only [F']
    have hc : (2 : ℂ) * (Real.cosh t : ℂ) * (Real.cosh (ν * t) : ℂ) =
        (Real.cosh ((ν - 1) * t) : ℂ) + (Real.cosh ((ν + 1) * t) : ℂ) := by
      exact_mod_cast two_mul_cosh_mul_cosh ν t
    linear_combination -exp (-z * (Real.cosh t : ℂ)) / 2 * hc
  rw [hcongr, integral_neg, integral_div,
    integral_add (integrableOn_exp_neg_mul_cosh_mul_cosh (ν - 1) hz)
      (integrableOn_exp_neg_mul_cosh_mul_cosh (ν + 1) hz),
    ← besselK_def, ← besselK_def]; ring

/-- Derivative formula `deriv (besselK ν) z = -(besselK (ν - 1) z + besselK (ν + 1) z) / 2`. -/
theorem deriv_besselK_eq_neg_add_div (ν : ℝ) {z : ℂ} (hz : 0 < z.re) :
    deriv (besselK ν) z = -(besselK (ν - 1) z + besselK (ν + 1) z) / 2 :=
  (hasDerivAt_besselK ν hz).deriv

/-- `Complex.besselK ν` is complex-differentiable at every `z` with `0 < z.re`. -/
@[fun_prop]
theorem differentiableAt_besselK (ν : ℝ) {z : ℂ} (hz : 0 < z.re) :
    DifferentiableAt ℂ (besselK ν) z := (hasDerivAt_besselK ν hz).differentiableAt

/-- `Complex.besselK ν` is complex-differentiable on `{z : ℂ | 0 < z.re}`. -/
@[fun_prop]
theorem differentiableOn_besselK (ν : ℝ) :
    DifferentiableOn ℂ (besselK ν) {z : ℂ | 0 < z.re} :=
  fun _ hz ↦ (differentiableAt_besselK ν hz).differentiableWithinAt

/-- `Complex.besselK ν` is complex-analytic at every `z` with `0 < z.re`. -/
@[fun_prop]
theorem analyticAt_besselK (ν : ℝ) {z : ℂ} (hz : 0 < z.re) : AnalyticAt ℂ (besselK ν) z :=
  (differentiableOn_besselK ν).analyticAt ((isOpen_lt continuous_const continuous_re).mem_nhds hz)

/-- `Complex.besselK ν` is complex-analytic on `{z : ℂ | 0 < z.re}`. -/
@[fun_prop]
theorem analyticOnNhd_besselK (ν : ℝ) : AnalyticOnNhd ℂ (besselK ν) {z : ℂ | 0 < z.re} :=
  fun _ hz ↦ analyticAt_besselK ν hz

/-- `Complex.besselK ν` is `C^∞` complex-smooth on `{z : ℂ | 0 < z.re}`. -/
@[fun_prop]
theorem contDiffOn_besselK (ν : ℝ) : ContDiffOn ℂ ⊤ (besselK ν) {z : ℂ | 0 < z.re} :=
  (analyticOnNhd_besselK ν).contDiffOn (isOpen_lt continuous_const continuous_re).uniqueDiffOn

private lemma eqOn_rightHalfPlane_of_eqOn_pos {f g : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f {z : ℂ | 0 < z.re}) (hg : AnalyticOnNhd ℂ g {z : ℂ | 0 < z.re})
    (hpos : ∀ x : ℝ, 0 < x → f (x : ℂ) = g (x : ℂ)) : EqOn f g {z : ℂ | 0 < z.re} := by
  have hre : Tendsto (fun n : ℕ ↦ (1 : ℝ) + 1 / ((n : ℝ) + 1)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add tendsto_one_div_add_atTop_nhds_zero_nat
  have htend : Tendsto (fun n : ℕ ↦ ((1 + 1 / ((n : ℝ) + 1) : ℝ) : ℂ)) atTop (𝓝[≠] (1 : ℂ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((continuous_ofReal.tendsto 1).comp hre) (Eventually.of_forall fun n heq ↦ by
        have hre := congrArg Complex.re heq; simp only [ofReal_re, one_re] at hre
        linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity])
  exact hf.eqOn_of_preconnected_of_frequently_eq hg (convex_halfSpace_re_gt 0).isPreconnected
    (by simp) (htend.frequently (Frequently.of_forall fun n ↦ hpos _ (by positivity)))

/-- Contiguous recurrence `K_{ν + 1}(z) - K_{ν - 1}(z) = (2 ν / z) K_ν(z)` for `0 < z.re`. -/
theorem besselK_add_one_sub_besselK_sub_one (ν : ℝ) {z : ℂ} (hz : 0 < z.re) :
    besselK (ν + 1) z - besselK (ν - 1) z = 2 * (ν : ℂ) / z * besselK ν z := by
  have hmul : z * (besselK (ν + 1) z - besselK (ν - 1) z) = 2 * (ν : ℂ) * besselK ν z := by
    refine eqOn_rightHalfPlane_of_eqOn_pos
      (analyticOnNhd_id.mul ((analyticOnNhd_besselK (ν + 1)).sub (analyticOnNhd_besselK (ν - 1))))
      (analyticOnNhd_const.mul (analyticOnNhd_besselK ν)) (fun x hx ↦ ?_) hz
    simp only [Pi.sub_apply, besselK_ofReal]
    have hR := Real.besselK_add_one_sub_besselK_sub_one ν hx
    have hR' : x * (Real.besselK (ν + 1) x - Real.besselK (ν - 1) x) =
        2 * ν * Real.besselK ν x := by field_simp [hx.ne'] at hR; linarith
    exact_mod_cast hR'
  field_simp [show z ≠ 0 from fun h0 ↦ by simp [h0] at hz]; linear_combination hmul

/-- Order-raising derivative `deriv (besselK ν) z = (ν / z) K_ν(z) - K_{ν + 1}(z)`. -/
theorem deriv_besselK (ν : ℝ) {z : ℂ} (hz : 0 < z.re) :
    deriv (besselK ν) z = (ν : ℂ) / z * besselK ν z - besselK (ν + 1) z := by
  rw [deriv_besselK_eq_neg_add_div ν hz]
  linear_combination (besselK_add_one_sub_besselK_sub_one ν hz) / 2

/-- **Complex modified Bessel ODE** for `Complex.besselK ν` on `{z | 0 < z.re}`. -/
theorem sq_mul_deriv_deriv_besselK_sub (ν : ℝ) {z : ℂ} (hz : 0 < z.re) :
    z ^ 2 * deriv (deriv (besselK ν)) z + z * deriv (besselK ν) z -
      (z ^ 2 + (ν : ℂ) ^ 2) * besselK ν z = 0 := by
  have hev : deriv (besselK ν) =ᶠ[𝓝 z]
      fun w ↦ -(besselK (ν - 1) w + besselK (ν + 1) w) / 2 := by
    filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds hz] with w hw using
      deriv_besselK_eq_neg_add_div ν hw
  have hd2 := ((((hasDerivAt_besselK (ν - 1) hz).add
    (hasDerivAt_besselK (ν + 1) hz)).neg).div_const 2).congr_of_eventuallyEq hev
  have h0 := besselK_add_one_sub_besselK_sub_one ν hz
  have hm := besselK_add_one_sub_besselK_sub_one (ν - 1) hz
  have hp := besselK_add_one_sub_besselK_sub_one (ν + 1) hz
  rw [hd2.deriv, deriv_besselK_eq_neg_add_div ν hz, show ν - 1 + 1 = ν by ring,
    show ν + 1 - 1 = ν by ring]
  rw [show ν - 1 + 1 = ν by ring] at hm; rw [show ν + 1 - 1 = ν by ring] at hp
  push_cast at hm hp ⊢
  field_simp [show z ≠ 0 from fun h0 ↦ by simp [h0] at hz] at h0 hm hp
  linear_combination -z / 4 * hm + z / 4 * hp + (ν : ℂ) / 2 * h0

/-- **Complex Macdonald connection formula (product form)**: for `ν : ℝ` and `0 < z.re`,
`2 * sin (π * ν) * K_ν(z) = π * (I_{-ν}(z) - I_ν(z))`. -/
theorem two_mul_sin_pi_mul_besselK (ν : ℝ) {z : ℂ} (hz : 0 < z.re) :
    2 * sin ((Real.pi : ℂ) * (ν : ℂ)) * besselK ν z =
      (Real.pi : ℂ) * (besselI (-(ν : ℂ)) z - besselI (ν : ℂ) z) := by
  have hsub : {w : ℂ | 0 < w.re} ⊆ slitPlane := fun _ hw ↦ mem_slitPlane_iff.mpr (Or.inl hw)
  refine eqOn_rightHalfPlane_of_eqOn_pos (analyticOnNhd_const.mul (analyticOnNhd_besselK ν))
    (analyticOnNhd_const.mul (((analyticOnNhd_besselI (-(ν : ℂ))).mono hsub).sub
      ((analyticOnNhd_besselI (ν : ℂ)).mono hsub))) (fun x hx ↦ ?_) hz
  simp only [Pi.sub_apply, besselK_ofReal]
  have hR := Real.two_mul_sin_pi_mul_besselK ν hx
  rw [← Real.ofReal_besselI_of_pos ν hx, show -(ν : ℂ) = ((-ν : ℝ) : ℂ) by push_cast; ring,
    ← Real.ofReal_besselI_of_pos (-ν) hx, ← ofReal_mul, ← ofReal_sin]
  exact_mod_cast hR

/-- **Complex Macdonald connection formula (quotient form)**: for `sin (π * ν) ≠ 0` and
`0 < z.re`, `K_ν(z) = π / (2 * sin (π * ν)) * (I_{-ν}(z) - I_ν(z))`. -/
theorem besselK_eq_pi_div_two_mul_sin {ν : ℝ} (hsin : Real.sin (Real.pi * ν) ≠ 0)
    {z : ℂ} (hz : 0 < z.re) :
    besselK ν z = (Real.pi : ℂ) / (2 * sin ((Real.pi : ℂ) * (ν : ℂ))) *
      (besselI (-(ν : ℂ)) z - besselI (ν : ℂ) z) := by
  have hsinC : sin ((Real.pi : ℂ) * (ν : ℂ)) ≠ 0 := by
    rw [← ofReal_mul, ← ofReal_sin]; exact ofReal_ne_zero.mpr hsin
  field_simp [hsinC]; linear_combination two_mul_sin_pi_mul_besselK ν hz

/-- Derivative of the radial slice `r ↦ besselK ν (β * r)` for `0 < β.re` and `0 < r`. -/
theorem hasDerivAt_besselK_mul (ν : ℝ) {β : ℂ} (hβ : 0 < β.re) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun s : ℝ ↦ besselK ν (β * (s : ℂ)))
      (β * deriv (besselK ν) (β * (r : ℂ))) r := by
  have hβr : 0 < (β * (r : ℂ)).re := by simpa [mul_re] using mul_pos hβ hr
  have hlin : HasDerivAt (fun s : ℝ ↦ β * (s : ℂ)) β r := by
    simpa using (ofRealCLM.hasDerivAt (x := r)).const_mul β
  exact ((differentiableAt_besselK ν hβr).hasDerivAt.comp r hlin).congr_deriv (mul_comm _ _)

/-- **Scaled radial modified Bessel ODE**: for `0 < β.re` and `0 < r`,
`f r := besselK ν (β * r)` satisfies `r^2 f'' + r f' - (β^2 r^2 + ν^2) f = 0`. -/
theorem sq_mul_deriv_deriv_besselK_mul_sub (ν : ℝ) {β : ℂ} (hβ : 0 < β.re) {r : ℝ} (hr : 0 < r) :
    (r : ℂ) ^ 2 * deriv (deriv (fun s : ℝ ↦ besselK ν (β * (s : ℂ)))) r +
      (r : ℂ) * deriv (fun s : ℝ ↦ besselK ν (β * (s : ℂ))) r -
      (β ^ 2 * (r : ℂ) ^ 2 + (ν : ℂ) ^ 2) * besselK ν (β * (r : ℂ)) = 0 := by
  have hβr : 0 < (β * (r : ℂ)).re := by simpa [mul_re] using mul_pos hβ hr
  have hd1 := (hasDerivAt_besselK_mul ν hβ hr).deriv
  have hev : deriv (fun s : ℝ ↦ besselK ν (β * (s : ℂ))) =ᶠ[𝓝 r]
      fun s : ℝ ↦ β * deriv (besselK ν) (β * (s : ℂ)) := by
    filter_upwards [eventually_gt_nhds hr] with s hs using (hasDerivAt_besselK_mul ν hβ hs).deriv
  have hlin : HasDerivAt (fun s : ℝ ↦ β * (s : ℂ)) β r := by
    simpa using (ofRealCLM.hasDerivAt (x := r)).const_mul β
  have hd2 : deriv (deriv (fun s : ℝ ↦ besselK ν (β * (s : ℂ)))) r =
      β ^ 2 * deriv (deriv (besselK ν)) (β * (r : ℂ)) := by
    rw [(((((analyticAt_besselK ν hβr).deriv.differentiableAt.hasDerivAt).comp r
      hlin).const_mul β).congr_of_eventuallyEq hev).deriv]; ring
  rw [hd1, hd2]; linear_combination sq_mul_deriv_deriv_besselK_sub ν hβr

/-- Radial differential operator eigenvalue form: for `0 < β.re` and `0 < r`,
`-f''(r) - r⁻¹ f'(r) + (ν² / r²) f(r) = -β² f(r)` for `f r = besselK ν (β * r)`. -/
theorem radialBesselOp_besselK_mul (ν : ℝ) {β : ℂ} (hβ : 0 < β.re) {r : ℝ} (hr : 0 < r) :
    -deriv (deriv (fun s : ℝ ↦ besselK ν (β * (s : ℂ)))) r -
      (r : ℂ)⁻¹ * deriv (fun s : ℝ ↦ besselK ν (β * (s : ℂ))) r +
      ((ν : ℂ) ^ 2 / (r : ℂ) ^ 2) * besselK ν (β * (r : ℂ)) =
      -(β ^ 2) * besselK ν (β * (r : ℂ)) := by
  field_simp [ofReal_ne_zero.mpr hr.ne']
  linear_combination -sq_mul_deriv_deriv_besselK_mul_sub ν hβ hr

/-! ### Small-argument decomposition, `r ∂_r`-regularity, and weighted $L^2$ threshold -/

/-- Singular leading small-argument coefficient `(π / (2 sin(π ν))) * (β / 2)^(-ν) / Γ(1 - ν)`
of `r ↦ Complex.besselK ν (β * r)`. -/
def besselKLeadNegCoeff (ν : ℝ) (β : ℂ) : ℂ :=
  ((Real.pi : ℂ) / (2 * sin ((Real.pi : ℂ) * (ν : ℂ)))) * (β / 2) ^ (-(ν : ℂ)) /
    Gamma (1 - (ν : ℂ))

/-- Unfolding formula for `Complex.besselKLeadNegCoeff`. -/
theorem besselKLeadNegCoeff_def (ν : ℝ) (β : ℂ) :
    besselKLeadNegCoeff ν β =
      ((Real.pi : ℂ) / (2 * sin ((Real.pi : ℂ) * (ν : ℂ)))) * (β / 2) ^ (-(ν : ℂ)) /
        Gamma (1 - (ν : ℂ)) := by
  rfl

/-- Regular leading small-argument coefficient `-(π / (2 sin(π ν))) * (β / 2)^ν / Γ(1 + ν)`
of `r ↦ Complex.besselK ν (β * r)`. -/
def besselKLeadPosCoeff (ν : ℝ) (β : ℂ) : ℂ :=
  -((Real.pi : ℂ) / (2 * sin ((Real.pi : ℂ) * (ν : ℂ)))) * (β / 2) ^ (ν : ℂ) /
    Gamma (1 + (ν : ℂ))

/-- Unfolding formula for `Complex.besselKLeadPosCoeff`. -/
theorem besselKLeadPosCoeff_def (ν : ℝ) (β : ℂ) :
    besselKLeadPosCoeff ν β =
      -((Real.pi : ℂ) / (2 * sin ((Real.pi : ℂ) * (ν : ℂ)))) * (β / 2) ^ (ν : ℂ) /
        Gamma (1 + (ν : ℂ)) := by
  rfl

/-- Two-term small-argument remainder
`K_ν(β r) - besselKLeadNegCoeff ν β * r^(-ν) - besselKLeadPosCoeff ν β * r^ν`. -/
def besselKRemainder (ν : ℝ) (β : ℂ) (r : ℝ) : ℂ :=
  besselK ν (β * (r : ℂ)) - besselKLeadNegCoeff ν β * (r : ℂ) ^ (-(ν : ℂ)) -
    besselKLeadPosCoeff ν β * (r : ℂ) ^ (ν : ℂ)

/-- Unfolding formula for `Complex.besselKRemainder`. -/
theorem besselKRemainder_def (ν : ℝ) (β : ℂ) (r : ℝ) :
    besselKRemainder ν β r =
      besselK ν (β * (r : ℂ)) - besselKLeadNegCoeff ν β * (r : ℂ) ^ (-(ν : ℂ)) -
        besselKLeadPosCoeff ν β * (r : ℂ) ^ (ν : ℂ) := by
  rfl

/-- Exact two-term decomposition of `r ↦ Complex.besselK ν (β * r)`. -/
theorem besselK_mul_eq_lead_add_remainder (ν : ℝ) (β : ℂ) (r : ℝ) :
    besselK ν (β * (r : ℂ)) =
      besselKLeadNegCoeff ν β * (r : ℂ) ^ (-(ν : ℂ)) +
        besselKLeadPosCoeff ν β * (r : ℂ) ^ (ν : ℂ) + besselKRemainder ν β r := by
  rw [besselKRemainder_def]; ring

private lemma mul_cpow_ofReal_pos {w : ℂ} (hw : w ≠ 0) {r : ℝ} (hr : 0 < r) (s : ℂ) :
    (w * (r : ℂ)) ^ s = w ^ s * (r : ℂ) ^ s := by
  have hrC : (r : ℂ) ≠ 0 := ofReal_ne_zero.mpr hr.ne'
  rw [cpow_def_of_ne_zero (mul_ne_zero hw hrC), cpow_def_of_ne_zero hw, cpow_def_of_ne_zero hrC,
    log_mul_ofReal r hr w hw, ← ofReal_log hr.le, add_mul, exp_add, mul_comm]

private lemma norm_ofReal_cpow_of_pos {r : ℝ} (hr : 0 < r) (μ : ℝ) :
    ‖(r : ℂ) ^ (μ : ℂ)‖ = r ^ μ := by
  rw [← ofReal_cpow hr.le μ, norm_real, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hr μ)]

private lemma hasDerivAt_ofReal_cpow {r : ℝ} (hr : 0 < r) (μ : ℂ) :
    HasDerivAt (fun s : ℝ ↦ (s : ℂ) ^ μ) (μ * (r : ℂ) ^ (μ - 1)) r := by
  simpa [mul_one] using
    ((hasDerivAt_id (r : ℂ)).cpow_const (c := μ) (ofReal_mem_slitPlane.mpr hr)).comp_ofReal

private lemma hasDerivAt_const_mul_ofReal_sq (a : ℂ) (r : ℝ) :
    HasDerivAt (fun s : ℝ ↦ a * (s : ℂ) ^ 2) (2 * a * (r : ℂ)) r :=
  (((by simpa using (hasDerivAt_pow 2 (r : ℂ)).comp_ofReal :
    HasDerivAt (fun s : ℝ ↦ (s : ℂ) ^ 2) (2 * (r : ℂ)) r)).const_mul a).congr_deriv (by ring)

private lemma continuous_hg01 (b : ℂ) : Continuous (regularizedHGFun 0 {b}) :=
  continuous_iff_continuousAt.mpr fun w ↦
    (hasDerivAt_regularizedHGFun_zero_singleton b w).continuousAt

private lemma isBigO_const_mul_pow_two (a : ℂ) {k : ℕ} (hk : 2 ≤ k) :
    (fun r : ℝ ↦ a * (r : ℂ) ^ k) =O[𝓝[>] 0] (fun r : ℝ ↦ r ^ (2 : ℝ)) := by
  refine IsBigO.of_bound ‖a‖ ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with r hr
  rw [norm_mul, norm_pow, norm_real, Real.norm_eq_abs, abs_of_pos hr.1,
    Real.norm_of_nonneg (Real.rpow_nonneg hr.1.le _), Real.rpow_two]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr.1.le hr.2.le hk) (norm_nonneg a)

private lemma isBigO_pow_hg (a b c : ℂ) {k : ℕ} (hk : 2 ≤ k) :
    (fun r : ℝ ↦ a * (r : ℂ) ^ k * regularizedHGFun 0 {b} (c * (r : ℂ) ^ 2)) =O[𝓝[>] 0]
      (fun r : ℝ ↦ r ^ (2 : ℝ)) := by
  simpa using (isBigO_const_mul_pow_two a hk).mul
    ((((continuous_hg01 b).comp (by fun_prop : Continuous fun s : ℝ ↦ c * (s : ℂ) ^ 2)
      ).continuousAt.isBigO_one ℝ).mono nhdsWithin_le_nhds)

private lemma besselI_sub_lead_triple (μ : ℝ) {β : ℂ} (hβ : 0 < β.re) :
    let F : ℝ → ℂ := fun r ↦
      besselI (μ : ℂ) (β * (r : ℂ)) - (β / 2) ^ (μ : ℂ) / Gamma ((μ : ℂ) + 1) * (r : ℂ) ^ (μ : ℂ)
    (∀ r : ℝ, 0 < r → DifferentiableAt ℝ F r ∧
      DifferentiableAt ℝ (fun s : ℝ ↦ (s : ℂ) * deriv F s) r) ∧
    (F =O[𝓝[>] 0] (fun r : ℝ ↦ r ^ (μ + 2))) ∧
    ((fun r : ℝ ↦ (r : ℂ) * deriv F r) =O[𝓝[>] 0] (fun r : ℝ ↦ r ^ (μ + 2))) ∧
    ((fun r : ℝ ↦ (r : ℂ) * deriv (fun s : ℝ ↦ (s : ℂ) * deriv F s) r) =O[𝓝[>] 0]
      (fun r : ℝ ↦ r ^ (μ + 2))) := by
  intro F
  have hβ2 : β / 2 ≠ 0 := div_ne_zero (fun h0 ↦ by simp [h0] at hβ) two_ne_zero
  set c : ℂ := (β / 2) ^ 2
  set A : ℂ := (β / 2) ^ (μ : ℂ)
  let g : ℝ → ℂ := fun r ↦
    regularizedHGFun 0 {(μ : ℂ) + 1} (c * (r : ℂ) ^ 2) - (Gamma ((μ : ℂ) + 1))⁻¹
  have hH0 : regularizedHGFun 0 {(μ : ℂ) + 1} 0 = (Gamma ((μ : ℂ) + 1))⁻¹ := by
    simp [regularizedHGFun_zero]
  have hdg : ∀ r : ℝ, HasDerivAt g
      (2 * c * (r : ℂ) * regularizedHGFun 0 {(μ : ℂ) + 2} (c * (r : ℂ) ^ 2)) r := fun r ↦ by
    have hF := (hasDerivAt_regularizedHGFun_zero_singleton ((μ : ℂ) + 1) (c * (r : ℂ) ^ 2)).comp
      r (hasDerivAt_const_mul_ofReal_sq c r)
    exact (hF.sub_const _).congr_deriv (by rw [show (μ : ℂ) + 1 + 1 = (μ : ℂ) + 2 by ring]; ring)
  have hg0 : g =O[𝓝[>] 0] (fun r : ℝ ↦ r ^ (2 : ℝ)) := by
    have hq : Tendsto (fun r : ℝ ↦ c * (r : ℂ) ^ 2) (𝓝[>] 0) (𝓝 0) := by
      simpa using ((by fun_prop : Continuous fun r : ℝ ↦ c * (r : ℂ) ^ 2).tendsto 0).mono_left
        nhdsWithin_le_nhds
    have hd :=
      ((hasDerivAt_regularizedHGFun_zero_singleton ((μ : ℂ) + 1) 0).isBigO_sub).comp_tendsto hq
    exact (hd.trans ((isBigO_const_mul_pow_two c le_rfl).congr'
      (Eventually.of_forall fun r ↦ (sub_zero _).symm) (Eventually.of_forall fun _ ↦ rfl))).congr'
      (Eventually.of_forall fun r ↦ by dsimp only [g, Function.comp_apply]; rw [hH0])
      (Eventually.of_forall fun _ ↦ rfl)
  have hrg_eq : (fun s : ℝ ↦ (s : ℂ) * deriv g s) =
      fun s : ℝ ↦ 2 * c * (s : ℂ) ^ 2 * regularizedHGFun 0 {(μ : ℂ) + 2} (c * (s : ℂ) ^ 2) := by
    ext s; rw [(hdg s).deriv]; ring
  have hg1 : (fun r : ℝ ↦ (r : ℂ) * deriv g r) =O[𝓝[>] 0] (fun r : ℝ ↦ r ^ (2 : ℝ)) :=
    hrg_eq ▸ isBigO_pow_hg (2 * c) ((μ : ℂ) + 2) c le_rfl
  have hd_rg : ∀ r : ℝ, HasDerivAt (fun s : ℝ ↦ (s : ℂ) * deriv g s)
      (4 * c * (r : ℂ) * regularizedHGFun 0 {(μ : ℂ) + 2} (c * (r : ℂ) ^ 2) +
        4 * c ^ 2 * (r : ℂ) ^ 3 * regularizedHGFun 0 {(μ : ℂ) + 3} (c * (r : ℂ) ^ 2)) r := by
    rw [hrg_eq]; intro r
    have h2 := (hasDerivAt_regularizedHGFun_zero_singleton ((μ : ℂ) + 2)
      (c * (r : ℂ) ^ 2)).comp r (hasDerivAt_const_mul_ofReal_sq c r)
    rw [show (μ : ℂ) + 2 + 1 = (μ : ℂ) + 3 by ring] at h2
    exact ((hasDerivAt_const_mul_ofReal_sq (2 * c) r).mul h2).congr_deriv
      (by dsimp only [Function.comp_apply]; ring)
  have hg2 : (fun r : ℝ ↦ (r : ℂ) * deriv (fun s : ℝ ↦ (s : ℂ) * deriv g s) r) =O[𝓝[>] 0]
      (fun r : ℝ ↦ r ^ (2 : ℝ)) :=
    ((isBigO_pow_hg (4 * c) ((μ : ℂ) + 2) c (k := 2) le_rfl).add
      (isBigO_pow_hg (4 * c ^ 2) ((μ : ℂ) + 3) c (k := 4) (by norm_num))).congr'
      (Eventually.of_forall fun r ↦ by dsimp only [Pi.add_apply]; rw [(hd_rg r).deriv]; ring)
      (Eventually.of_forall fun _ ↦ rfl)
  have hF_eq : ∀ r : ℝ, 0 < r → F r = A * ((r : ℂ) ^ (μ : ℂ) * g r) := fun r hr ↦ by
    dsimp only [F, A, g, c]
    rw [besselI_def, show β * (r : ℂ) / 2 = (β / 2) * (r : ℂ) by ring,
      mul_cpow_ofReal_pos hβ2 hr, mul_pow, div_eq_mul_inv]; ring
  have hrpow_mul : ∀ r : ℝ, 0 < r → (r : ℂ) * (r : ℂ) ^ ((μ : ℂ) - 1) = (r : ℂ) ^ (μ : ℂ) :=
    fun r hr ↦ by conv_rhs => rw [show (μ : ℂ) = 1 + ((μ : ℂ) - 1) by ring,
      cpow_add _ _ (ofReal_ne_zero.mpr hr.ne'), cpow_one]
  have hD1 : ∀ r : ℝ, 0 < r → DifferentiableAt ℝ F r ∧
      (r : ℂ) * deriv F r = A * ((r : ℂ) ^ (μ : ℂ) * ((μ : ℂ) * g r + (r : ℂ) * deriv g r)) :=
    fun r hr ↦ by
      have hev : F =ᶠ[𝓝 r] fun s : ℝ ↦ A * ((s : ℂ) ^ (μ : ℂ) * g s) := by
        filter_upwards [eventually_gt_nhds hr] with s hs using hF_eq s hs
      have hd := (((hasDerivAt_ofReal_cpow hr (μ : ℂ)).mul (hdg r)).const_mul
        A).congr_of_eventuallyEq hev
      exact ⟨hd.differentiableAt, by
        rw [hd.deriv, (hdg r).deriv]; linear_combination A * (μ : ℂ) * g r * hrpow_mul r hr⟩
  have hD2 : ∀ r : ℝ, 0 < r → DifferentiableAt ℝ (fun s : ℝ ↦ (s : ℂ) * deriv F s) r ∧
      (r : ℂ) * deriv (fun s : ℝ ↦ (s : ℂ) * deriv F s) r =
        A * ((r : ℂ) ^ (μ : ℂ) * ((μ : ℂ) ^ 2 * g r + 2 * (μ : ℂ) * ((r : ℂ) * deriv g r) +
          (r : ℂ) * deriv (fun s : ℝ ↦ (s : ℂ) * deriv g s) r)) := fun r hr ↦ by
    have hev : (fun s : ℝ ↦ (s : ℂ) * deriv F s) =ᶠ[𝓝 r]
        fun s : ℝ ↦ A * ((s : ℂ) ^ (μ : ℂ) * ((μ : ℂ) * g s + (s : ℂ) * deriv g s)) := by
      filter_upwards [eventually_gt_nhds hr] with s hs using (hD1 s hs).2
    have hd := (((hasDerivAt_ofReal_cpow hr (μ : ℂ)).mul
      (((hdg r).const_mul (μ : ℂ)).add (hd_rg r).differentiableAt.hasDerivAt)).const_mul
        A).congr_of_eventuallyEq hev
    refine ⟨hd.differentiableAt, ?_⟩
    rw [hd.deriv]; simp only [Pi.add_apply, ← (hdg r).deriv]
    linear_combination A * (μ : ℂ) * ((μ : ℂ) * g r + (r : ℂ) * deriv g r) * hrpow_mul r hr
  have hpow_O : (fun r : ℝ ↦ (r : ℂ) ^ (μ : ℂ)) =O[𝓝[>] 0] (fun r : ℝ ↦ r ^ μ) := by
    refine IsBigO.of_bound 1 ?_
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    rw [one_mul, norm_ofReal_cpow_of_pos hr μ, Real.norm_of_nonneg (Real.rpow_nonneg hr.le μ)]
  have mul_O {h : ℝ → ℂ} (hh : h =O[𝓝[>] 0] (fun r : ℝ ↦ r ^ (2 : ℝ))) :
      (fun r : ℝ ↦ A * ((r : ℂ) ^ (μ : ℂ) * h r)) =O[𝓝[>] 0] (fun r : ℝ ↦ r ^ (μ + 2)) := by
    refine ((hpow_O.mul hh).const_mul_left A).congr' (Eventually.of_forall fun _ ↦ rfl) ?_
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r); rw [Real.rpow_add hr]
  exact ⟨fun r hr ↦ ⟨(hD1 r hr).1, (hD2 r hr).1⟩,
    (mul_O hg0).congr' (eventually_nhdsWithin_of_forall fun r hr ↦ (hF_eq r hr).symm)
      (Eventually.of_forall fun _ ↦ rfl),
    (mul_O ((hg0.const_mul_left (μ : ℂ)).add hg1)).congr'
      (eventually_nhdsWithin_of_forall fun r hr ↦ (hD1 r hr).2.symm)
      (Eventually.of_forall fun _ ↦ rfl),
    (mul_O (((hg0.const_mul_left ((μ : ℂ) ^ 2)).add
      (hg1.const_mul_left (2 * (μ : ℂ)))).add hg2)).congr'
      (eventually_nhdsWithin_of_forall fun r hr ↦ (hD2 r hr).2.symm)
      (Eventually.of_forall fun _ ↦ rfl)⟩

private lemma besselKRemainder_isBigO_triple {ν : ℝ} (hν0 : 0 < ν) (hν1 : ν < 1)
    {β : ℂ} (hβ : 0 < β.re) :
    (besselKRemainder ν β =O[𝓝[>] 0] (fun r : ℝ ↦ r ^ (2 - ν))) ∧
    ((fun r : ℝ ↦ (r : ℂ) * deriv (besselKRemainder ν β) r) =O[𝓝[>] 0]
      (fun r : ℝ ↦ r ^ (2 - ν))) ∧
    ((fun r : ℝ ↦ (r : ℂ) * deriv (fun s : ℝ ↦ (s : ℂ) * deriv (besselKRemainder ν β) s) r)
      =O[𝓝[>] 0] (fun r : ℝ ↦ r ^ (2 - ν))) := by
  have hsin : Real.sin (Real.pi * ν) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hν0) (by nlinarith [Real.pi_pos])).ne'
  set C : ℂ := (Real.pi : ℂ) / (2 * sin ((Real.pi : ℂ) * (ν : ℂ)))
  let Fn : ℝ → ℂ := fun r ↦ besselI ((-ν : ℝ) : ℂ) (β * (r : ℂ)) -
    (β / 2) ^ ((-ν : ℝ) : ℂ) / Gamma (((-ν : ℝ) : ℂ) + 1) * (r : ℂ) ^ ((-ν : ℝ) : ℂ)
  let Fp : ℝ → ℂ := fun r ↦ besselI (ν : ℂ) (β * (r : ℂ)) -
    (β / 2) ^ (ν : ℂ) / Gamma ((ν : ℂ) + 1) * (r : ℂ) ^ (ν : ℂ)
  obtain ⟨hdn, hn0, hn1, hn2⟩ := besselI_sub_lead_triple (-ν) hβ
  obtain ⟨hdp, hp0, hp1, hp2⟩ := besselI_sub_lead_triple ν hβ
  rw [show -ν + 2 = 2 - ν by ring] at hn0 hn1 hn2
  have hdom : (fun r : ℝ ↦ r ^ (ν + 2)) =O[𝓝[>] 0] (fun r : ℝ ↦ r ^ (2 - ν)) := by
    refine IsBigO.of_bound 1 ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with r hr
    rw [one_mul, Real.norm_of_nonneg (Real.rpow_nonneg hr.1.le _),
      Real.norm_of_nonneg (Real.rpow_nonneg hr.1.le _)]
    exact Real.rpow_le_rpow_of_exponent_ge hr.1 hr.2.le (by linarith)
  have hrem : ∀ r : ℝ, 0 < r → besselKRemainder ν β r = C * (Fn r - Fp r) := fun r hr ↦ by
    have hβr : 0 < (β * (r : ℂ)).re := by simpa [mul_re] using mul_pos hβ hr
    rw [besselKRemainder_def, besselKLeadNegCoeff_def, besselKLeadPosCoeff_def,
      besselK_eq_pi_div_two_mul_sin hsin hβr]
    dsimp only [Fn, Fp, C]; push_cast
    rw [show -(ν : ℂ) + 1 = 1 - (ν : ℂ) by ring, show (ν : ℂ) + 1 = 1 + (ν : ℂ) by ring]; ring
  have hrem1 : ∀ r : ℝ, 0 < r → (r : ℂ) * deriv (besselKRemainder ν β) r =
      C * ((r : ℂ) * deriv Fn r - (r : ℂ) * deriv Fp r) := fun r hr ↦ by
    have hev : besselKRemainder ν β =ᶠ[𝓝 r] fun s ↦ C * (Fn s - Fp s) := by
      filter_upwards [eventually_gt_nhds hr] with s hs using hrem s hs
    rw [((((hdn r hr).1.hasDerivAt.sub (hdp r hr).1.hasDerivAt).const_mul C).congr_of_eventuallyEq
      hev).deriv]; ring
  have hrem2 : ∀ r : ℝ, 0 < r →
      (r : ℂ) * deriv (fun s : ℝ ↦ (s : ℂ) * deriv (besselKRemainder ν β) s) r =
        C * ((r : ℂ) * deriv (fun s : ℝ ↦ (s : ℂ) * deriv Fn s) r -
          (r : ℂ) * deriv (fun s : ℝ ↦ (s : ℂ) * deriv Fp s) r) := fun r hr ↦ by
    have hev : (fun s : ℝ ↦ (s : ℂ) * deriv (besselKRemainder ν β) s) =ᶠ[𝓝 r]
        fun s : ℝ ↦ C * ((s : ℂ) * deriv Fn s - (s : ℂ) * deriv Fp s) := by
      filter_upwards [eventually_gt_nhds hr] with s hs using hrem1 s hs
    rw [((((hdn r hr).2.hasDerivAt.sub (hdp r hr).2.hasDerivAt).const_mul C).congr_of_eventuallyEq
      hev).deriv]; ring
  exact ⟨((hn0.sub (hp0.trans hdom)).const_mul_left C).congr'
      (eventually_nhdsWithin_of_forall fun r hr ↦ (hrem r hr).symm)
      (Eventually.of_forall fun _ ↦ rfl),
    ((hn1.sub (hp1.trans hdom)).const_mul_left C).congr'
      (eventually_nhdsWithin_of_forall fun r hr ↦ (hrem1 r hr).symm)
      (Eventually.of_forall fun _ ↦ rfl),
    ((hn2.sub (hp2.trans hdom)).const_mul_left C).congr'
      (eventually_nhdsWithin_of_forall fun r hr ↦ (hrem2 r hr).symm)
      (Eventually.of_forall fun _ ↦ rfl)⟩

/-- Small-argument remainder bound for `Complex.besselK` in `0 < ν < 1`:
`besselKRemainder ν β r = O(r^(2 - ν))` as `r → 0⁺`. -/
theorem isBigO_besselKRemainder_nhdsGT_zero {ν : ℝ} (hν0 : 0 < ν) (hν1 : ν < 1)
    {β : ℂ} (hβ : 0 < β.re) :
    besselKRemainder ν β =O[𝓝[>] 0] (fun r : ℝ ↦ r ^ (2 - ν)) :=
  (besselKRemainder_isBigO_triple hν0 hν1 hβ).1

/-- First `r ∂_r`-derivative bound for `Complex.besselKRemainder` in `0 < ν < 1`:
`r * deriv (besselKRemainder ν β) r = O(r^(2 - ν))` as `r → 0⁺`. -/
theorem isBigO_mul_deriv_besselKRemainder_nhdsGT_zero {ν : ℝ} (hν0 : 0 < ν) (hν1 : ν < 1)
    {β : ℂ} (hβ : 0 < β.re) :
    (fun r : ℝ ↦ (r : ℂ) * deriv (besselKRemainder ν β) r) =O[𝓝[>] 0]
      (fun r : ℝ ↦ r ^ (2 - ν)) :=
  (besselKRemainder_isBigO_triple hν0 hν1 hβ).2.1

/-- Second `(r ∂_r)^2`-derivative bound for `Complex.besselKRemainder` in `0 < ν < 1`:
`r * deriv (fun s ↦ s * deriv (besselKRemainder ν β) s) r = O(r^(2 - ν))` as `r → 0⁺`. -/
theorem isBigO_mul_deriv_mul_deriv_besselKRemainder_nhdsGT_zero {ν : ℝ} (hν0 : 0 < ν) (hν1 : ν < 1)
    {β : ℂ} (hβ : 0 < β.re) :
    (fun r : ℝ ↦ (r : ℂ) * deriv (fun s : ℝ ↦ (s : ℂ) * deriv (besselKRemainder ν β) s) r)
      =O[𝓝[>] 0] (fun r : ℝ ↦ r ^ (2 - ν)) :=
  (besselKRemainder_isBigO_triple hν0 hν1 hβ).2.2

private lemma norm_besselK_one_sub_exp_div_le {z : ℂ} (hz : 0 < z.re) :
    ‖besselK 1 z - exp (-z) / z‖ ≤ 1 := by
  have hz0 : z ≠ 0 := fun h0 ↦ by simp [h0] at hz
  have hint1 : IntegrableOn (fun t : ℝ ↦ Real.exp (-t)) (Ioi 0) := by
    simpa using Real.GammaIntegral_convergent (s := 1) zero_lt_one
  have hle_exp : ∀ t : ℝ, ‖exp (-z * (Real.cosh t : ℂ)) * (Real.exp (-t) : ℂ)‖ ≤ Real.exp (-t) :=
    fun t ↦ by
      rw [norm_mul, Complex.norm_exp, norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
        show (-z * (Real.cosh t : ℂ)).re = -z.re * Real.cosh t by simp]
      nlinarith [Real.exp_pos (-t), Real.exp_le_one_iff.mpr
        (show -z.re * Real.cosh t ≤ 0 by nlinarith [Real.cosh_pos t])]
  have hint_exp : IntegrableOn (fun t : ℝ ↦ exp (-z * (Real.cosh t : ℂ)) * (Real.exp (-t) : ℂ))
      (Ioi 0) := hint1.mono' (by fun_prop : Continuous _).aestronglyMeasurable
    (Eventually.of_forall hle_exp)
  have hint_sinh : IntegrableOn (fun t : ℝ ↦ exp (-z * (Real.cosh t : ℂ)) * (Real.sinh t : ℂ))
      (Ioi 0) := by
    refine (integrableOn_exp_neg_mul_cosh_mul_cosh 1 hz).norm.mono'
      (by fun_prop : Continuous _).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    rw [norm_mul, norm_besselKIntegrand, one_mul, Complex.norm_exp, norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.sinh_pos_iff.mpr ht),
      show (-z * (Real.cosh t : ℂ)).re = -z.re * Real.cosh t by simp]
    exact mul_le_mul_of_nonneg_left
      (by rw [Real.sinh_eq, Real.cosh_eq]; linarith [Real.exp_pos (-t)]) (Real.exp_pos _).le
  have hftc : ∫ t in Ioi (0 : ℝ), exp (-z * (Real.cosh t : ℂ)) * (Real.sinh t : ℂ) =
      exp (-z) / z := by
    let g : ℝ → ℂ := fun t ↦ -(exp (-z * (Real.cosh t : ℂ)) / z)
    have htop : Tendsto g atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
        (by simpa using (Real.tendsto_exp_atBot.comp
          (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hz))).div_const ‖z‖)
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      rw [show ‖g t‖ = Real.exp (-z.re * Real.cosh t) / ‖z‖ by
        dsimp only [g]; rw [norm_neg, norm_div, Complex.norm_exp]; simp]
      have h1 : 1 + t / 2 ≤ Real.exp (t / 2) := by linarith [Real.add_one_le_exp (t / 2)]
      have h2 : (1 + t / 2) ^ 2 ≤ Real.exp t :=
        (pow_le_pow_left₀ (by linarith) h1 2).trans_eq (by rw [sq, ← Real.exp_add]; congr 1; ring)
      have hct : t ≤ Real.cosh t := by
        rw [Real.cosh_eq]; nlinarith [sq_nonneg (t / 2 - 1), Real.exp_pos (-t)]
      exact div_le_div_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith)) (norm_nonneg z)
    simpa [g, Real.cosh_zero] using integral_Ioi_of_hasDerivAt_of_tendsto'
      (fun t _ ↦ ((((Real.hasDerivAt_cosh t).ofReal_comp).const_mul (-z)).cexp.div_const
        z).neg.congr_deriv (by field_simp [hz0])) hint_sinh htop
  rw [show besselK 1 z - exp (-z) / z =
      ∫ t in Ioi (0 : ℝ), exp (-z * (Real.cosh t : ℂ)) * (Real.exp (-t) : ℂ) by
    rw [besselK_def, ← hftc, ← integral_sub (integrableOn_exp_neg_mul_cosh_mul_cosh 1 hz) hint_sinh]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    rw [one_mul, ← mul_sub, show (Real.cosh t : ℂ) - (Real.sinh t : ℂ) = (Real.exp (-t) : ℂ) by
      exact_mod_cast Real.cosh_sub_sinh t]]
  exact ((norm_integral_le_integral_norm _).trans
    (setIntegral_mono_on hint_exp.norm hint1 measurableSet_Ioi fun t _ ↦ hle_exp t)).trans_eq
    (by simpa using (Real.Gamma_eq_integral (s := 1) zero_lt_one).symm.trans Real.Gamma_one)

/-- Exact small-argument limit for positive integer orders `1 ≤ n` and `0 < β.re`:
`r^n * K_n(β r) → 2^(n - 1) * (n - 1)! / β^n` as `r → 0⁺`. -/
theorem tendsto_pow_mul_besselK_nat_nhdsGT_zero {n : ℕ} (hn : 1 ≤ n)
    {β : ℂ} (hβ : 0 < β.re) :
    Tendsto (fun r : ℝ ↦ (r : ℂ) ^ n * besselK (n : ℝ) (β * (r : ℂ))) (𝓝[>] 0)
      (𝓝 ((2 : ℂ) ^ (n - 1) * ((n - 1).factorial : ℂ) / β ^ n)) := by
  have hβ0 : β ≠ 0 := fun h0 ↦ by simp [h0] at hβ
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases eq_or_lt_of_le hn with rfl | hgt
    · simp only [pow_one, Nat.cast_one, Nat.sub_self, pow_zero, Nat.factorial_zero, one_mul]
      have hexp : Tendsto (fun r : ℝ ↦ exp (-(β * (r : ℂ))) / β) (𝓝[>] 0) (𝓝 (1 / β)) := by
        simpa using ((by fun_prop : Continuous fun r : ℝ ↦ exp (-(β * (r : ℂ))) / β).tendsto
          0).mono_left nhdsWithin_le_nhds
      have hdiff : Tendsto (fun r : ℝ ↦ (r : ℂ) * besselK 1 (β * (r : ℂ)) -
          exp (-(β * (r : ℂ))) / β) (𝓝[>] 0) (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        refine squeeze_zero_norm' ?_ ((continuous_id.tendsto 0).mono_left nhdsWithin_le_nhds)
        filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
        have hfac : (r : ℂ) * besselK 1 (β * (r : ℂ)) - exp (-(β * (r : ℂ))) / β =
            (r : ℂ) * (besselK 1 (β * (r : ℂ)) - exp (-(β * (r : ℂ))) / (β * (r : ℂ))) := by
          field_simp [hβ0, ofReal_ne_zero.mpr hr.ne']
        rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), hfac, norm_mul, norm_real,
          Real.norm_eq_abs, abs_of_pos hr]
        exact mul_le_of_le_one_right hr.le
          (norm_besselK_one_sub_exp_div_le (by simpa [mul_re] using mul_pos hβ hr))
      simpa using hdiff.add hexp
    · obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, by omega⟩
      have hm1 : 1 ≤ m := by omega
      have hrec : ∀ r : ℝ, 0 < r →
          (r : ℂ) ^ (m + 1) * besselK ((m + 1 : ℕ) : ℝ) (β * (r : ℂ)) =
            (r : ℂ) ^ 2 * ((r : ℂ) ^ (m - 1) * besselK ((m - 1 : ℕ) : ℝ) (β * (r : ℂ))) +
              (2 * (m : ℂ) / β) * ((r : ℂ) ^ m * besselK (m : ℝ) (β * (r : ℂ))) := fun r hr ↦ by
        have hβr : 0 < (β * (r : ℂ)).re := by simpa [mul_re] using mul_pos hβ hr
        have hK := besselK_add_one_sub_besselK_sub_one (m : ℝ) hβr
        rw [show ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 by push_cast; ring,
          show ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 by rw [Nat.cast_sub hm1, Nat.cast_one]]
        have hpow : (r : ℂ) ^ (m + 1) = (r : ℂ) ^ 2 * (r : ℂ) ^ (m - 1) := by
          rw [← pow_add]; congr 1; omega
        rw [show besselK ((m : ℝ) + 1) (β * (r : ℂ)) = besselK ((m : ℝ) - 1) (β * (r : ℂ)) +
          2 * (m : ℂ) / (β * (r : ℂ)) * besselK (m : ℝ) (β * (r : ℂ)) by linear_combination hK,
          mul_add, hpow, mul_assoc]; congr 1
        rw [← hpow, pow_succ']; field_simp [hβ0, ofReal_ne_zero.mpr hr.ne']
      have hterm1 : Tendsto (fun r : ℝ ↦ (r : ℂ) ^ 2 *
          ((r : ℂ) ^ (m - 1) * besselK ((m - 1 : ℕ) : ℝ) (β * (r : ℂ)))) (𝓝[>] 0) (𝓝 0) := by
        rcases eq_or_lt_of_le hm1 with rfl | hm2
        · simp only [Nat.sub_self, pow_zero, Nat.cast_zero, one_mul]
          rw [tendsto_zero_iff_norm_tendsto_zero]
          refine squeeze_zero_norm' ?_ (by simpa using ((by fun_prop : Continuous fun r : ℝ ↦
            (2 / β.re) * r + Real.exp (-1) * r ^ 2).tendsto 0).mono_left nhdsWithin_le_nhds)
          filter_upwards [Ioo_mem_nhdsGT (div_pos two_pos hβ)] with r hr
          have hre_eq : (β * (r : ℂ)).re = β.re * r := by simp
          have hK0 := (norm_besselK_le 0 (β * (r : ℂ))).trans
            (hre_eq ▸ Real.besselK_zero_le_log_two_div_add_exp_neg_one (mul_pos hβ hr.1)
              (by linarith [(lt_div_iff₀' hβ).mp hr.2]))
          rw [hre_eq] at hK0
          have hlog : Real.log (2 / (β.re * r)) ≤ 2 / (β.re * r) := by
            linarith [Real.log_le_sub_one_of_pos (div_pos two_pos (mul_pos hβ hr.1))]
          rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), norm_mul, norm_pow, norm_real,
            Real.norm_eq_abs, abs_of_pos hr.1]
          exact (mul_le_mul_of_nonneg_left
            (hK0.trans (by linarith : _ ≤ 2 / (β.re * r) + Real.exp (-1))) (sq_nonneg r)).trans_eq
            (by field_simp [hβ.ne', hr.1.ne'])
        · simpa using (((by fun_prop : Continuous fun r : ℝ ↦ (r : ℂ) ^ 2).tendsto 0).mono_left
            nhdsWithin_le_nhds).mul (ih (m - 1) (by omega) (by omega))
      have hval : 0 + (2 * (m : ℂ) / β) * ((2 : ℂ) ^ (m - 1) * ((m - 1).factorial : ℂ) / β ^ m) =
          (2 : ℂ) ^ (m + 1 - 1) * (((m + 1 - 1).factorial : ℕ) : ℂ) / β ^ (m + 1) := by
        simp only [Nat.add_sub_cancel]
        rw [show (2 : ℂ) ^ m = 2 * (2 : ℂ) ^ (m - 1) by
              conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ'],
          show (m.factorial : ℂ) = (m : ℂ) * ((m - 1).factorial : ℂ) by
            exact_mod_cast (Nat.mul_factorial_pred (by omega : m ≠ 0)).symm,
          pow_succ]; field_simp [hβ0]; ring
      rw [← hval]
      exact (hterm1.add ((ih m (by omega) hm1).const_mul (2 * (m : ℂ) / β))).congr'
        (eventually_nhdsWithin_of_forall fun r hr ↦ (hrec r hr).symm)

private lemma exists_lower_of_tendsto_rpow_mul {f : ℝ → ℂ} {ν : ℝ} {L : ℂ} (hL : L ≠ 0)
    (hlim : Tendsto (fun r : ℝ ↦ (r : ℂ) ^ (ν : ℂ) * f r) (𝓝[>] 0) (𝓝 L)) :
    ∃ C > 0, ∃ δ > 0, ∀ r : ℝ, 0 < r → r < δ → C * r ^ (-ν) ≤ ‖f r‖ := by
  have hLp : 0 < ‖L‖ := norm_pos_iff.mpr hL
  obtain ⟨δ, hδ, hP⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp
    (hlim.norm.eventually (Ioi_mem_nhds (by linarith : ‖L‖ / 2 < ‖L‖))))
  refine ⟨‖L‖ / 2, by positivity, δ, hδ, fun r hr0 hrδ ↦ ?_⟩
  have hgt : ‖L‖ / 2 < ‖(r : ℂ) ^ (ν : ℂ) * f r‖ :=
    hP (by rwa [Real.dist_eq, sub_zero, abs_of_pos hr0]) hr0
  rw [norm_mul, norm_ofReal_cpow_of_pos hr0 ν] at hgt
  have hmul := mul_le_mul_of_nonneg_left hgt.le (Real.rpow_nonneg hr0.le (-ν))
  rw [← mul_assoc, ← Real.rpow_add hr0, neg_add_cancel, Real.rpow_zero, one_mul] at hmul; linarith

private lemma exists_lower_bound_norm_besselK_of_one_le {ν : ℝ} (hν : 1 ≤ ν)
    {β : ℂ} (hβ : 0 < β.re) :
    ∃ C > 0, ∃ δ > 0, ∀ r : ℝ, 0 < r → r < δ → C * r ^ (-ν) ≤ ‖besselK ν (β * (r : ℂ))‖ := by
  have hβ0 : β ≠ 0 := fun h0 ↦ by simp [h0] at hβ
  have hβ2 : β / 2 ≠ 0 := div_ne_zero hβ0 two_ne_zero
  by_cases hsin : Real.sin (Real.pi * ν) = 0
  · obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hsin
    have hνk : ν = (k : ℝ) := mul_left_cancel₀ Real.pi_ne_zero (by linear_combination -hk)
    have hk1 : 1 ≤ k := by exact_mod_cast (hνk ▸ hν : (1 : ℝ) ≤ (k : ℝ))
    obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ k)
    rw [Int.cast_natCast] at hνk; subst hνk
    refine exists_lower_of_tendsto_rpow_mul
      (L := (2 : ℂ) ^ (n - 1) * ((n - 1).factorial : ℂ) / β ^ n)
      (div_ne_zero (mul_ne_zero (pow_ne_zero (n - 1) two_ne_zero)
        (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - 1)))) (pow_ne_zero n hβ0))
      ((tendsto_pow_mul_besselK_nat_nhdsGT_zero (by omega) hβ).congr'
        (eventually_nhdsWithin_of_forall fun r _ ↦ by simp [cpow_natCast]))
  · refine exists_lower_of_tendsto_rpow_mul (L := besselKLeadNegCoeff ν β) ?_ ?_
    · rw [besselKLeadNegCoeff_def]
      exact div_ne_zero (mul_ne_zero (div_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)
        (mul_ne_zero two_ne_zero (by
          rw [← ofReal_mul, ← ofReal_sin]; exact ofReal_ne_zero.mpr hsin)))
        (cpow_ne_zero_iff.mpr (Or.inl hβ2))) (Gamma_ne_zero fun m hm ↦ hsin <| by
          have hre := congrArg Complex.re hm; simp only [sub_re, one_re, ofReal_re, neg_re,
            natCast_re] at hre
          rw [show ν = ((m + 1 : ℕ) : ℝ) by push_cast; linarith, mul_comm, Real.sin_nat_mul_pi])
    · have hH : ∀ b : ℂ, Tendsto (fun r : ℝ ↦ regularizedHGFun 0 {b} ((β / 2) ^ 2 * (r : ℂ) ^ 2))
          (𝓝[>] 0) (𝓝 (Gamma b)⁻¹) := fun b ↦ by
        simpa [regularizedHGFun_zero, Function.comp_def] using (((continuous_hg01 b).comp
          (by fun_prop : Continuous fun r : ℝ ↦ (β / 2) ^ 2 * (r : ℂ) ^ 2)).tendsto 0).mono_left
          nhdsWithin_le_nhds
      have hpow : Tendsto (fun r : ℝ ↦ (r : ℂ) ^ (2 * (ν : ℂ))) (𝓝[>] 0) (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        have hreal : Tendsto (fun r : ℝ ↦ r ^ (2 * ν)) (𝓝[>] 0) (𝓝 0) := by
          simpa [Real.zero_rpow (by linarith : 2 * ν ≠ 0)] using
            ((continuous_id.rpow_const fun _ ↦ Or.inr (by linarith : 0 ≤ 2 * ν)).tendsto
              0).mono_left nhdsWithin_le_nhds
        exact hreal.congr' (eventually_nhdsWithin_of_forall fun r hr ↦ by
          dsimp only; rw [show (2 : ℂ) * (ν : ℂ) = ((2 * ν : ℝ) : ℂ) by push_cast; ring,
            norm_ofReal_cpow_of_pos hr (2 * ν)])
      set A : ℂ := (Real.pi : ℂ) / (2 * sin ((Real.pi : ℂ) * (ν : ℂ)))
      have hcomb := (((hH (1 - (ν : ℂ))).const_mul ((β / 2) ^ (-(ν : ℂ)))).sub
        ((by simpa using hpow.mul (hH (1 + (ν : ℂ))) :
          Tendsto (fun r : ℝ ↦ (r : ℂ) ^ (2 * (ν : ℂ)) *
            regularizedHGFun 0 {1 + (ν : ℂ)} ((β / 2) ^ 2 * (r : ℂ) ^ 2)) (𝓝[>] 0)
            (𝓝 0)).const_mul ((β / 2) ^ (ν : ℂ)))).const_mul A
      rw [show A * ((β / 2) ^ (-(ν : ℂ)) * (Gamma (1 - (ν : ℂ)))⁻¹ - (β / 2) ^ (ν : ℂ) * 0) =
        besselKLeadNegCoeff ν β by rw [besselKLeadNegCoeff_def]; dsimp only [A]; ring] at hcomb
      refine hcomb.congr' (eventually_nhdsWithin_of_forall fun r hr ↦ ?_)
      dsimp only; have hrC : (r : ℂ) ≠ 0 := ofReal_ne_zero.mpr hr.ne'
      rw [besselK_eq_pi_div_two_mul_sin hsin (by simpa [mul_re] using mul_pos hβ hr),
        besselI_def, besselI_def, show β * (r : ℂ) / 2 = (β / 2) * (r : ℂ) by ring,
        mul_cpow_ofReal_pos hβ2 hr, mul_cpow_ofReal_pos hβ2 hr, mul_pow,
        show -(ν : ℂ) + 1 = 1 - (ν : ℂ) by ring, show (ν : ℂ) + 1 = 1 + (ν : ℂ) by ring]
      have hp1 : (r : ℂ) ^ (ν : ℂ) * (r : ℂ) ^ (-(ν : ℂ)) = 1 := by
        rw [← cpow_add _ _ hrC, add_neg_cancel, cpow_zero]
      have hp2 : (r : ℂ) ^ (ν : ℂ) * (r : ℂ) ^ (ν : ℂ) = (r : ℂ) ^ (2 * (ν : ℂ)) := by
        rw [← cpow_add _ _ hrC, two_mul]
      dsimp only [A]
      linear_combination -A * (β / 2) ^ (-(ν : ℂ)) *
          regularizedHGFun 0 {1 - (ν : ℂ)} ((β / 2) ^ 2 * (r : ℂ) ^ 2) * hp1 +
        A * (β / 2) ^ (ν : ℂ) *
          regularizedHGFun 0 {1 + (ν : ℂ)} ((β / 2) ^ 2 * (r : ℂ) ^ 2) * hp2

/-- **Sharp weighted $L^2((0, \infty), r\,\mathrm{d}r)$ integrability threshold for complex
`besselK`**: for every `ν : ℝ` and `0 < β.re`,
`IntegrableOn (fun r : ℝ ↦ r * ‖besselK ν (β * (r : ℂ))‖ ^ 2) (Ioi 0) ↔ |ν| < 1`. -/
theorem integrableOn_mul_norm_besselK_sq_iff {ν : ℝ} {β : ℂ} (hβ : 0 < β.re) :
    IntegrableOn (fun r : ℝ ↦ r * ‖besselK ν (β * (r : ℂ))‖ ^ 2) (Ioi 0) ↔ |ν| < 1 := by
  refine ⟨fun hint ↦ lt_of_not_ge fun hge ↦ ?_, fun hlt ↦ ?_⟩
  · obtain ⟨C, hC, δ, hδ, hle0⟩ := exists_lower_bound_norm_besselK_of_one_le hge hβ
    have hrpow : IntegrableOn (fun r : ℝ ↦ r ^ (1 - 2 * |ν|)) (Ioo 0 δ) := by
      refine ((hint.mono_set Ioo_subset_Ioi_self).const_mul (C ^ 2)⁻¹).mono' (by fun_prop) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
      have hr0 : 0 < r := hr.1
      have hle : C * r ^ (-|ν|) ≤ ‖besselK ν (β * (r : ℂ))‖ := by
        rcases le_or_gt 0 ν with hν | hν
        · simpa [abs_of_nonneg hν] using hle0 r hr0 hr.2
        · simpa [abs_of_neg hν, besselK_neg_left] using hle0 r hr0 hr.2
      have hsq : C ^ 2 * r ^ (1 - 2 * |ν|) ≤ r * ‖besselK ν (β * (r : ℂ))‖ ^ 2 := by
        have h2 : r * (C * r ^ (-|ν|)) ^ 2 = C ^ 2 * r ^ (1 - 2 * |ν|) := by
          rw [mul_pow, ← Real.rpow_two (r ^ (-|ν|)), ← Real.rpow_mul hr0.le]
          nth_rw 1 [← Real.rpow_one r]; rw [mul_left_comm, ← Real.rpow_add hr0]; congr 2; ring
        linarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hle 2) hr0.le]
      rw [Real.norm_of_nonneg (Real.rpow_nonneg hr0.le _)]
      have := mul_le_mul_of_nonneg_left hsq (inv_nonneg.mpr (sq_nonneg C))
      rwa [inv_mul_cancel_left₀ (pow_ne_zero 2 hC.ne')] at this
    exact (by linarith : ¬ -1 < 1 - 2 * |ν|)
      ((intervalIntegral.integrableOn_Ioo_rpow_iff hδ).mp hrpow)
  · have hcont : ContinuousOn (fun r : ℝ ↦ r * ‖besselK ν (β * (r : ℂ))‖ ^ 2) (Ioi 0) :=
      continuousOn_id.mul (ContinuousOn.pow (((differentiableOn_besselK ν).continuousOn.comp
        (continuous_const.mul continuous_ofReal).continuousOn
          fun _ hr ↦ by simpa [mul_re] using mul_pos hβ hr).norm) 2)
    refine ((Real.integrableOn_mul_besselK_sq_iff hβ).mpr hlt).mono'
      (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r (hr : 0 < r)
    rw [Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
      (by simpa using norm_besselK_le ν (β * (r : ℂ))) 2) hr.le

/-! ### Non-singularity of the `2 × 2` leading-coefficient matrix -/

/-- Determinant of the `2 × 2` matrix of leading `(r^(-ν), r^ν)` coefficients of
`r ↦ besselK ν (β₁ * r)` and `r ↦ besselK ν (β₂ * r)`. -/
def besselKLeadMatrixDet (ν : ℝ) (β₁ β₂ : ℂ) : ℂ :=
  besselKLeadNegCoeff ν β₁ * besselKLeadPosCoeff ν β₂ -
    besselKLeadNegCoeff ν β₂ * besselKLeadPosCoeff ν β₁

/-- Unfolding formula for `Complex.besselKLeadMatrixDet`. -/
theorem besselKLeadMatrixDet_def (ν : ℝ) (β₁ β₂ : ℂ) :
    besselKLeadMatrixDet ν β₁ β₂ =
      besselKLeadNegCoeff ν β₁ * besselKLeadPosCoeff ν β₂ -
        besselKLeadNegCoeff ν β₂ * besselKLeadPosCoeff ν β₁ := by
  rfl

private lemma exp_div_two_cpow {θ : ℝ} (hθ1 : -Real.pi < θ) (hθ2 : θ ≤ Real.pi) (s : ℂ) :
    (exp (I * (θ : ℂ)) / 2) ^ s = exp (-((Real.log 2 : ℝ) : ℂ) * s + I * (θ : ℂ) * s) := by
  have h2 : (2 : ℂ) = exp ((Real.log 2 : ℝ) : ℂ) := by
    rw [← ofReal_exp, Real.exp_log two_pos]; norm_num
  have him : (-((Real.log 2 : ℝ) : ℂ) + I * (θ : ℂ)).im = θ := by
    rw [add_im, neg_im, ofReal_im, mul_im, I_re, I_im, ofReal_re, ofReal_im]; ring
  rw [show exp (I * (θ : ℂ)) / 2 = exp (-((Real.log 2 : ℝ) : ℂ) + I * (θ : ℂ)) by
        rw [h2, ← exp_sub]; congr 1; ring,
    cpow_def_of_ne_zero (exp_ne_zero _),
    log_exp (by rw [him]; exact hθ1) (by rw [him]; exact hθ2)]; congr 1; ring

/-- Explicit formula for `besselKLeadMatrixDet` on the conjugate rays
`β₊ = exp (-I * π / 4)` and `β₋ = exp (I * π / 4)`. -/
theorem besselKLeadMatrixDet_exp_pi_div_four {ν : ℝ} :
    besselKLeadMatrixDet ν (exp (-I * (Real.pi : ℂ) / 4)) (exp (I * (Real.pi : ℂ) / 4)) =
      -(((Real.pi : ℂ) / (2 * sin ((Real.pi : ℂ) * (ν : ℂ)))) ^ 2 /
        (Gamma (1 - (ν : ℂ)) * Gamma (1 + (ν : ℂ)))) *
        (2 * I * sin ((Real.pi : ℂ) * (ν : ℂ) / 2)) := by
  simp only [besselKLeadMatrixDet_def, besselKLeadNegCoeff_def, besselKLeadPosCoeff_def,
    show exp (-I * (Real.pi : ℂ) / 4) = exp (I * ((-(Real.pi / 4) : ℝ) : ℂ)) by
      congr 1; push_cast; ring,
    show exp (I * (Real.pi : ℂ) / 4) = exp (I * ((Real.pi / 4 : ℝ) : ℂ)) by
      congr 1; push_cast; ring]
  rw [exp_div_two_cpow (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]),
    exp_div_two_cpow (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]),
    exp_div_two_cpow (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]),
    exp_div_two_cpow (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]
  rw [show 2 * I * sin ((Real.pi : ℂ) * (ν : ℂ) / 2) =
      exp (I * ((Real.pi : ℂ) * (ν : ℂ) / 2)) - exp (-(I * ((Real.pi : ℂ) * (ν : ℂ) / 2))) by
    rw [Complex.sin, show ((Real.pi : ℂ) * (ν : ℂ) / 2) * I = I * ((Real.pi : ℂ) * (ν : ℂ) / 2)
      by ring, show -((Real.pi : ℂ) * (ν : ℂ) / 2) * I = -(I * ((Real.pi : ℂ) * (ν : ℂ) / 2))
      by ring]; ring_nf; rw [I_sq]; ring]
  rw [show exp (I * ((Real.pi : ℂ) * (ν : ℂ) / 2)) =
      exp (-((Real.log 2 : ℝ) : ℂ) * -(ν : ℂ) + I * ((-(Real.pi / 4) : ℝ) : ℂ) * -(ν : ℂ)) *
        exp (-((Real.log 2 : ℝ) : ℂ) * (ν : ℂ) + I * ((Real.pi / 4 : ℝ) : ℂ) * (ν : ℂ)) by
    rw [← exp_add]; congr 1; push_cast; ring,
    show exp (-(I * ((Real.pi : ℂ) * (ν : ℂ) / 2))) =
      exp (-((Real.log 2 : ℝ) : ℂ) * -(ν : ℂ) + I * ((Real.pi / 4 : ℝ) : ℂ) * -(ν : ℂ)) *
        exp (-((Real.log 2 : ℝ) : ℂ) * (ν : ℂ) + I * ((-(Real.pi / 4) : ℝ) : ℂ) * (ν : ℂ)) by
    rw [← exp_add]; congr 1; push_cast; ring]; ring

/-- Nonvanishing of the `2 × 2` leading-coefficient determinant for `0 < ν < 1` at the conjugate
deficiency rays `β₊ = exp (-I * π / 4)` and `β₋ = exp (I * π / 4)`. -/
theorem besselKLeadMatrixDet_exp_pi_div_four_ne_zero {ν : ℝ} (hν0 : 0 < ν) (hν1 : ν < 1) :
    besselKLeadMatrixDet ν (exp (-I * (Real.pi : ℂ) / 4)) (exp (I * (Real.pi : ℂ) / 4)) ≠ 0 := by
  rw [besselKLeadMatrixDet_exp_pi_div_four]
  refine mul_ne_zero (neg_ne_zero.mpr (div_ne_zero (pow_ne_zero 2 (div_ne_zero
    (ofReal_ne_zero.mpr Real.pi_ne_zero) (mul_ne_zero two_ne_zero (by
      rw [← ofReal_mul, ← ofReal_sin]; exact ofReal_ne_zero.mpr
        (Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hν0)
          (by nlinarith [Real.pi_pos])).ne'))))
    (mul_ne_zero (Gamma_ne_zero_of_re_pos (by simp; linarith))
      (Gamma_ne_zero_of_re_pos (by simp; linarith)))))
    (mul_ne_zero (mul_ne_zero two_ne_zero I_ne_zero) (by
      rw [show (Real.pi : ℂ) * (ν : ℂ) / 2 = ((Real.pi * ν / 2 : ℝ) : ℂ) by push_cast; ring,
        ← ofReal_sin]; exact ofReal_ne_zero.mpr
        (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])).ne'))

/-- Unique spanning of arbitrary `(r^(-ν), r^ν)` leading coefficients by the two conjugate
deficiency modes `K_ν(exp (-I * π / 4) * r)` and `K_ν(exp (I * π / 4) * r)` when `0 < ν < 1`. -/
theorem existsUnique_linearComb_besselKLead_exp_pi_div_four {ν : ℝ} (hν0 : 0 < ν) (hν1 : ν < 1)
    (cNeg cPos : ℂ) :
    ∃! p : ℂ × ℂ,
      p.1 * besselKLeadNegCoeff ν (exp (-I * (Real.pi : ℂ) / 4)) +
          p.2 * besselKLeadNegCoeff ν (exp (I * (Real.pi : ℂ) / 4)) = cNeg ∧
        p.1 * besselKLeadPosCoeff ν (exp (-I * (Real.pi : ℂ) / 4)) +
          p.2 * besselKLeadPosCoeff ν (exp (I * (Real.pi : ℂ) / 4)) = cPos := by
  set a := besselKLeadNegCoeff ν (exp (-I * (Real.pi : ℂ) / 4))
  set b := besselKLeadNegCoeff ν (exp (I * (Real.pi : ℂ) / 4))
  set c := besselKLeadPosCoeff ν (exp (-I * (Real.pi : ℂ) / 4))
  set d := besselKLeadPosCoeff ν (exp (I * (Real.pi : ℂ) / 4))
  set D : ℂ := a * d - b * c
  have hD : D ≠ 0 := besselKLeadMatrixDet_exp_pi_div_four_ne_zero hν0 hν1
  refine ⟨((cNeg * d - b * cPos) / D, (a * cPos - cNeg * c) / D),
    ⟨by field_simp [hD]; dsimp only [D]; ring, by field_simp [hD]; dsimp only [D]; ring⟩,
    fun ⟨x, y⟩ ⟨h1, h2⟩ ↦ Prod.ext
      (by rw [eq_div_iff hD]; linear_combination d * h1 - b * h2)
      (by rw [eq_div_iff hD]; linear_combination a * h2 - c * h1)⟩

/-! ### Concrete witnesses -/

/-- Witness for `β₊ = exp (-I * π / 4)`: `0 < β₊.re` and `β₊^2 = -I`. -/
theorem re_exp_neg_I_mul_pi_div_four_pos :
    0 < (exp (-I * (Real.pi : ℂ) / 4)).re ∧ (exp (-I * (Real.pi : ℂ) / 4)) ^ 2 = -I :=
  ⟨by rw [show -I * (Real.pi : ℂ) / 4 = ((-(Real.pi / 4) : ℝ) : ℂ) * I by push_cast; ring,
        exp_ofReal_mul_I_re, Real.cos_neg, Real.cos_pi_div_four]; positivity,
   by rw [← exp_natCast_mul, show (2 : ℕ) * (-I * (Real.pi : ℂ) / 4) = -((Real.pi / 2 : ℂ) * I) by
        push_cast; ring, exp_neg, exp_pi_div_two_mul_I, inv_I]⟩

/-- Witness for `β₋ = exp (I * π / 4)`: `0 < β₋.re` and `β₋^2 = I`. -/
theorem re_exp_I_mul_pi_div_four_pos :
    0 < (exp (I * (Real.pi : ℂ) / 4)).re ∧ (exp (I * (Real.pi : ℂ) / 4)) ^ 2 = I :=
  ⟨by rw [show I * (Real.pi : ℂ) / 4 = ((Real.pi / 4 : ℝ) : ℂ) * I by push_cast; ring,
        exp_ofReal_mul_I_re, Real.cos_pi_div_four]; positivity,
   by rw [← exp_natCast_mul, show (2 : ℕ) * (I * (Real.pi : ℂ) / 4) = (Real.pi / 2 : ℂ) * I by
        push_cast; ring, exp_pi_div_two_mul_I]⟩

/-- Positive weighted $L^2$ witness for complex `besselK` at `ν = 1 / 2`, `β = exp (-I * π / 4)`. -/
theorem integrableOn_mul_norm_besselK_one_half_sq :
    IntegrableOn (fun r : ℝ ↦ r * ‖besselK (1 / 2) (exp (-I * (Real.pi : ℂ) / 4) * (r : ℂ))‖ ^ 2)
      (Ioi 0) :=
  (integrableOn_mul_norm_besselK_sq_iff re_exp_neg_I_mul_pi_div_four_pos.1).mpr (by norm_num)

/-- Negative boundary $L^2$ witness for complex `besselK` at `ν = 1`, `β = exp (-I * π / 4)`. -/
theorem not_integrableOn_mul_norm_besselK_one_sq :
    ¬ IntegrableOn (fun r : ℝ ↦ r * ‖besselK 1 (exp (-I * (Real.pi : ℂ) / 4) * (r : ℂ))‖ ^ 2)
      (Ioi 0) :=
  (integrableOn_mul_norm_besselK_sq_iff re_exp_neg_I_mul_pi_div_four_pos.1).not.mpr (by norm_num)

end Complex

end
