module

public import PaperLib.Analysis.ODE.PlanarStability
public import TauCeti.Analysis.Green.Jordan
public import TauCeti.Analysis.ODE.ExponentialDichotomy.Hyperbolic
public import TauCeti.Analysis.ODE.LyapunovPerron.VectorField

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.Basis.Fin
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Circle
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Bendixson–Dulac Criterion, Planar Hyperbolic Saddle Manifolds, and Autonomous Orbit Calculus

This module develops four reusable pillars of qualitative planar ODE theory directly on canonical
`Mathlib`, `TauCeti`, and `PaperLib` carriers:

1. **Bendixson–Dulac criteria and uniform $C^1$ approximation via Green's theorem**:
   positive finite Lebesgue area of the bounded Jordan interior
   `filledHull (γ '' uIcc a b) \ (γ '' uIcc a b)`, classical Bendixson and Dulac non-existence
   criteria via `TauCeti.Green.green_ac_flux_jordan`, and uniformly $C^1$-approximated Bendixson
   theorems (plus a direct planar autonomous ODE corollary) for merely continuous/Lipschitz fields
   admitting $C^1$ regularizations whose divergence stays asymptotically bounded away from zero.
2. **Planar $2 \times 2$ hyperbolic classification and saddle invariant manifolds**:
   extension of `PaperLib.Analysis.ODE.PlanarStability` with unstable Routh–Hurwitz criteria,
   negative-determinant saddle hyperbolicity, unstable node and focus classifications, and the
   Lyapunov–Perron saddle manifold bridge yielding a nontrivial exponential dichotomy (`P ≠ 0`,
   `id - P ≠ 0`), local $C^n$ stable and unstable manifold graphs, and genuine non-equilibrium
   forward and backward converging integral curves.
3. **Autonomous symmetries, periodic-orbit time shifts, and implicit phase-curve calculus**:
   odd-field reflection invariance, autonomous time-shift invariance, strict interior time-shift
   multiplicity for non-constant periodic orbits, and guarded implicit phase-curve slope and
   curvature formulas.
4. **`[Nontrivial]` witnesses and sharpness**:
   radial expansion (`div = 2 > 0`) vs. planar rotation (`div = 0`, admitting `circleMap 0 1`), and
   hyperbolic saddle `V (x, y) = (x, -y)` vs. center `V (x, y) = (-y, x)`.

## Main declarations

* `ODE.volume_filledHull_sdiff_pos`, `ODE.volume_filledHull_sdiff_lt_top`,
  `ODE.volume_real_filledHull_sdiff_pos`,
  `ODE.absolutelyContinuousOnInterval_mk_complex_of_hasDerivAt`,
  `ODE.not_simpleClosed_tangent_of_div_pos`, `ODE.not_simpleClosed_tangent_of_div_neg`,
  `ODE.not_simpleClosed_tangent_of_mul_div_pos`, `ODE.not_simpleClosed_tangent_of_mul_div_neg`,
  `ODE.not_simpleClosed_tangent_of_tendsto_div_ge`,
  `ODE.not_simpleClosed_tangent_of_tendsto_div_le`,
  `ODE.not_simpleClosed_ode_of_tendsto_div_ge`.
* `ODE.forall_re_pos_of_isPlanarCharRoot_iff`, `ODE.forall_re_pos_of_charpoly_finTwo_iff`,
  `ODE.exists_neg_of_isPlanarCharRoot_of_det_neg`,
  `ODE.forall_re_ne_zero_of_isPlanarCharRoot_of_det_neg`,
  `ODE.exists_real_pos_roots_of_trace_pos_det_pos_disc_nonneg`,
  `ODE.exists_complex_pos_re_roots_of_trace_pos_disc_neg`,
  `ODE.exists_planar_saddle_localManifolds_of_det_neg`.
* `ODE.hasDerivAt_neg_of_odd_field`, `ODE.hasDerivAt_comp_add_const_autonomous`,
  `ODE.exists_ne_timeShift_of_nonconst_periodic`, `ODE.hasDerivAt_phaseSlope`,
  `ODE.hasDerivAt_phaseCurvature`, `ODE.phaseCurvature_eq`.
* `ODE.exists_bendixson_witness_and_counterexample`,
  `ODE.exists_planar_saddle_witness_and_center_counterexample`.
-/

@[expose] public section

open Filter Matrix MeasureTheory Polynomial Set TauCeti
open scoped NNReal Topology

namespace ODE

/-! ### 1. Bendixson–Dulac Criterion & Uniform $C^1$ Approximation via Green's Theorem -/

section BendixsonDulac

/-- The bounded Jordan interior `filledHull (γ '' uIcc a b) \ (γ '' uIcc a b)` of a simple closed
absolutely continuous planar curve has strictly positive Lebesgue measure. -/
theorem volume_filledHull_sdiff_pos {γ : ℝ → ℂ} {a b : ℝ}
    (hab : a < b) (hγ : AbsolutelyContinuousOnInterval γ a b)
    (hclosed : γ a = γ b) (hinj : InjOn γ (Ico a b)) :
    0 < volume (filledHull (γ '' uIcc a b) \ (γ '' uIcc a b)) := by
  have hD_open : IsOpen (filledHull (γ '' uIcc a b) \ (γ '' uIcc a b)) :=
    (isCompact_uIcc.image_of_continuousOn hγ.continuousOn).isClosed.isOpen_filledHull_sdiff
  have hD_ne : (filledHull (γ '' uIcc a b) \ (γ '' uIcc a b)).Nonempty := by
    rcases hγ.jordanSign_eq_one_or_neg_one hab hclosed hinj with h1 | hneg
    · exact (TauCeti.Contour.jordanSign_eq_one_iff.mp h1).1
    · exact (TauCeti.Contour.jordanSign_eq_neg_one_iff.mp hneg).1
  exact hD_open.measure_pos volume hD_ne

/-- The bounded Jordan interior `filledHull (γ '' uIcc a b) \ (γ '' uIcc a b)` of a simple closed
absolutely continuous planar curve has finite Lebesgue measure. -/
theorem volume_filledHull_sdiff_lt_top {γ : ℝ → ℂ} {a b : ℝ}
    (hγ : AbsolutelyContinuousOnInterval γ a b) :
    volume (filledHull (γ '' uIcc a b) \ (γ '' uIcc a b)) < ⊤ :=
  ((TauCeti.isBounded_filledHull.mpr
    (isCompact_uIcc.image_of_continuousOn hγ.continuousOn).isBounded).subset
      sdiff_subset).measure_lt_top

/-- The real Lebesgue area `volume.real` of the bounded Jordan interior of a simple closed
absolutely continuous planar curve is strictly positive. -/
theorem volume_real_filledHull_sdiff_pos {γ : ℝ → ℂ} {a b : ℝ}
    (hab : a < b) (hγ : AbsolutelyContinuousOnInterval γ a b)
    (hclosed : γ a = γ b) (hinj : InjOn γ (Ico a b)) :
    0 < volume.real (filledHull (γ '' uIcc a b) \ (γ '' uIcc a b)) :=
  ENNReal.toReal_pos
    (volume_filledHull_sdiff_pos hab hγ hclosed hinj).ne'
    (volume_filledHull_sdiff_lt_top hγ).ne

private theorem hasDerivAt_mk_complex {z m : ℝ → ℝ} {t z' m' : ℝ}
    (hz : HasDerivAt z z' t) (hm : HasDerivAt m m' t) :
    HasDerivAt (fun s ↦ (⟨z s, m s⟩ : ℂ)) ⟨z', m'⟩ t := by
  have hsum : HasDerivAt (fun s ↦ (z s : ℂ) + (m s : ℂ) * Complex.I)
      ((z' : ℂ) + (m' : ℂ) * Complex.I) t :=
    (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hz).add
      ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hm).mul_const Complex.I)
  rwa [show (fun s ↦ (z s : ℂ) + (m s : ℂ) * Complex.I) = fun s ↦ (⟨z s, m s⟩ : ℂ) by
      funext s; apply Complex.ext <;> simp,
    show (z' : ℂ) + (m' : ℂ) * Complex.I = ⟨z', m'⟩ by apply Complex.ext <;> simp] at hsum

/-- A planar curve `t ↦ ⟨z t, m t⟩` whose real coordinate functions have continuous derivatives
on `[a, b]` (`a ≤ b`) is absolutely continuous on `[a, b]`. -/
theorem absolutelyContinuousOnInterval_mk_complex_of_hasDerivAt
    {z m z' m' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hderiv : ∀ t ∈ Icc a b, HasDerivAt z (z' t) t ∧ HasDerivAt m (m' t) t)
    (hcont_z' : ContinuousOn z' (Icc a b)) (hcont_m' : ContinuousOn m' (Icc a b)) :
    AbsolutelyContinuousOnInterval (fun t ↦ (⟨z t, m t⟩ : ℂ)) a b := by
  let v : ℝ → ℂ := fun t ↦ ⟨z' t, m' t⟩
  have hv_cont : ContinuousOn v (Icc a b) := by
    rw [show v = fun t ↦ (z' t : ℂ) + (m' t : ℂ) * Complex.I by
      funext t; apply Complex.ext <;> simp [v]]
    exact (Complex.continuous_ofReal.comp_continuousOn hcont_z').add
      ((Complex.continuous_ofReal.comp_continuousOn hcont_m').mul continuousOn_const)
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hv_cont
  let K : ℝ≥0 := Real.toNNReal (max C 0)
  have hlip : LipschitzOnWith K (fun t ↦ (⟨z t, m t⟩ : ℂ)) (uIcc a b) := by
    rw [uIcc_of_le hab]
    refine Convex.lipschitzOnWith_of_nnNorm_hasDerivWithin_le (convex_Icc a b)
      (fun t ht ↦ (hasDerivAt_mk_complex (hderiv t ht).1 (hderiv t ht).2).hasDerivWithinAt)
      fun t ht ↦ ?_
    change ‖v t‖ ≤ (K : ℝ)
    exact (hC t ht).trans ((le_max_left C 0).trans_eq (Real.coe_toNNReal _ (le_max_right C 0)).symm)
  exact hlip.absolutelyContinuousOnInterval

/-- **Bendixson's criterion (positive divergence)**: if `X, Y : ℂ → ℝ` are `C¹` on an open set `U`
with strictly positive divergence `∂ₓ X + ∂ᵧ Y > 0` on `U`, then no simple closed absolutely
continuous curve `γ` whose filled hull lies in `U` is tangent to `(X, Y)` almost everywhere on
`Ioo a b`. -/
theorem not_simpleClosed_tangent_of_div_pos
    {U : Set ℂ} {X Y : ℂ → ℝ} {γ : ℝ → ℂ} {a b : ℝ}
    (hU : IsOpen U) (hX : ContDiffOn ℝ 1 X U) (hY : ContDiffOn ℝ 1 Y U)
    (hdiv : ∀ z ∈ U, 0 < fderiv ℝ X z 1 + fderiv ℝ Y z Complex.I)
    (hab : a < b) (hγ : AbsolutelyContinuousOnInterval γ a b)
    (hclosed : γ a = γ b) (hinj : InjOn γ (Ico a b))
    (hregion : filledHull (γ '' uIcc a b) ⊆ U) :
    ¬ (∀ᵐ t ∂volume.restrict (Ioo a b),
        X (γ t) * (deriv γ t).im - Y (γ t) * (deriv γ t).re = 0) := by
  intro htang
  let D : Set ℂ := filledHull (γ '' uIcc a b) \ (γ '' uIcc a b)
  let divF : ℂ → ℝ := fun z ↦ fderiv ℝ X z 1 + fderiv ℝ Y z Complex.I
  obtain ⟨_, hint_div, hgreen⟩ :=
    TauCeti.Green.green_ac_flux_jordan hab hγ hclosed hinj hU hregion hX hY
  have hflux_zero : (∫ t in a..b, X (γ t) * (deriv γ t).im - Y (γ t) * (deriv γ t).re) = 0 := by
    rw [intervalIntegral.integral_of_le hab.le, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    exact MeasureTheory.integral_eq_zero_of_ae htang
  have hσ_ne : (TauCeti.Contour.jordanSign γ a b : ℝ) ≠ 0 := by
    rcases hγ.jordanSign_eq_one_or_neg_one hab hclosed hinj with h | h <;> simp [h]
  have hint_zero : ∫ z in D, divF z = 0 :=
    (mul_eq_zero.mp (by simpa [D, divF, hflux_zero] using hgreen.symm)).resolve_left hσ_ne
  have hDU : D ⊆ U := sdiff_subset.trans hregion
  have hD_meas : MeasurableSet D :=
    (isCompact_uIcc.image_of_continuousOn hγ.continuousOn).isClosed
      |>.isOpen_filledHull_sdiff.measurableSet
  have hnonneg : 0 ≤ᵐ[volume.restrict D] divF := by
    change ∀ᵐ z ∂volume.restrict D, 0 ≤ divF z
    rw [ae_restrict_iff' hD_meas]
    exact Eventually.of_forall fun z hz ↦ (hdiv z (hDU hz)).le
  have hpos_int : 0 < ∫ z in D, divF z := by
    rw [MeasureTheory.integral_pos_iff_support_of_nonneg_ae hnonneg hint_div,
      Measure.restrict_apply' hD_meas]
    exact (volume_filledHull_sdiff_pos hab hγ hclosed hinj).trans_le
      (measure_mono fun z hz ↦ ⟨(hdiv z (hDU hz)).ne', hz⟩)
  linarith

/-- **Bendixson's criterion (negative divergence)**: if `X, Y : ℂ → ℝ` are `C¹` on an open set `U`
with strictly negative divergence `∂ₓ X + ∂ᵧ Y < 0` on `U`, then no simple closed absolutely
continuous curve `γ` whose filled hull lies in `U` is tangent to `(X, Y)` almost everywhere on
`Ioo a b`. -/
theorem not_simpleClosed_tangent_of_div_neg
    {U : Set ℂ} {X Y : ℂ → ℝ} {γ : ℝ → ℂ} {a b : ℝ}
    (hU : IsOpen U) (hX : ContDiffOn ℝ 1 X U) (hY : ContDiffOn ℝ 1 Y U)
    (hdiv : ∀ z ∈ U, fderiv ℝ X z 1 + fderiv ℝ Y z Complex.I < 0)
    (hab : a < b) (hγ : AbsolutelyContinuousOnInterval γ a b)
    (hclosed : γ a = γ b) (hinj : InjOn γ (Ico a b))
    (hregion : filledHull (γ '' uIcc a b) ⊆ U) :
    ¬ (∀ᵐ t ∂volume.restrict (Ioo a b),
        X (γ t) * (deriv γ t).im - Y (γ t) * (deriv γ t).re = 0) := by
  intro htang
  refine not_simpleClosed_tangent_of_div_pos (X := -X) (Y := -Y) hU hX.neg hY.neg
    (fun z hz ↦ ?_) hab hγ hclosed hinj hregion ?_
  · rw [fderiv_neg, fderiv_neg, neg_apply, neg_apply]; linarith [hdiv z hz]
  · filter_upwards [htang] with t ht; simp only [Pi.neg_apply]; linarith

private theorem ae_mul_tangent_zero {B X Y : ℂ → ℝ} {γ : ℝ → ℂ} {a b : ℝ}
    (htang : ∀ᵐ t ∂volume.restrict (Ioo a b),
        X (γ t) * (deriv γ t).im - Y (γ t) * (deriv γ t).re = 0) :
    ∀ᵐ t ∂volume.restrict (Ioo a b),
      B (γ t) * X (γ t) * (deriv γ t).im - B (γ t) * Y (γ t) * (deriv γ t).re = 0 := by
  filter_upwards [htang] with t ht
  linear_combination B (γ t) * ht

/-- **Bendixson–Dulac criterion (positive divergence)**: if `B, X, Y : ℂ → ℝ` are `C¹` on an open
set `U` and `div(B X, B Y) > 0` on `U`, then no simple closed absolutely continuous curve `γ` with
filled hull in `U` is tangent to `(X, Y)` almost everywhere on `Ioo a b`. -/
theorem not_simpleClosed_tangent_of_mul_div_pos
    {U : Set ℂ} {B X Y : ℂ → ℝ} {γ : ℝ → ℂ} {a b : ℝ}
    (hU : IsOpen U) (hB : ContDiffOn ℝ 1 B U) (hX : ContDiffOn ℝ 1 X U) (hY : ContDiffOn ℝ 1 Y U)
    (hdiv : ∀ z ∈ U, 0 < fderiv ℝ (fun w ↦ B w * X w) z 1 +
        fderiv ℝ (fun w ↦ B w * Y w) z Complex.I)
    (hab : a < b) (hγ : AbsolutelyContinuousOnInterval γ a b)
    (hclosed : γ a = γ b) (hinj : InjOn γ (Ico a b))
    (hregion : filledHull (γ '' uIcc a b) ⊆ U) :
    ¬ (∀ᵐ t ∂volume.restrict (Ioo a b),
        X (γ t) * (deriv γ t).im - Y (γ t) * (deriv γ t).re = 0) :=
  fun htang ↦ not_simpleClosed_tangent_of_div_pos hU (hB.mul hX) (hB.mul hY) hdiv
    hab hγ hclosed hinj hregion (ae_mul_tangent_zero htang)

/-- **Bendixson–Dulac criterion (negative divergence)**: if `B, X, Y : ℂ → ℝ` are `C¹` on an open
set `U` and `div(B X, B Y) < 0` on `U`, then no simple closed absolutely continuous curve `γ` with
filled hull in `U` is tangent to `(X, Y)` almost everywhere on `Ioo a b`. -/
theorem not_simpleClosed_tangent_of_mul_div_neg
    {U : Set ℂ} {B X Y : ℂ → ℝ} {γ : ℝ → ℂ} {a b : ℝ}
    (hU : IsOpen U) (hB : ContDiffOn ℝ 1 B U) (hX : ContDiffOn ℝ 1 X U) (hY : ContDiffOn ℝ 1 Y U)
    (hdiv : ∀ z ∈ U, fderiv ℝ (fun w ↦ B w * X w) z 1 +
        fderiv ℝ (fun w ↦ B w * Y w) z Complex.I < 0)
    (hab : a < b) (hγ : AbsolutelyContinuousOnInterval γ a b)
    (hclosed : γ a = γ b) (hinj : InjOn γ (Ico a b))
    (hregion : filledHull (γ '' uIcc a b) ⊆ U) :
    ¬ (∀ᵐ t ∂volume.restrict (Ioo a b),
        X (γ t) * (deriv γ t).im - Y (γ t) * (deriv γ t).re = 0) :=
  fun htang ↦ not_simpleClosed_tangent_of_div_neg hU (hB.mul hX) (hB.mul hY) hdiv
    hab hγ hclosed hinj hregion (ae_mul_tangent_zero htang)

/-- **Uniformly $C^1$-approximated Bendixson theorem (positive lower bound)**: if `(X, Y)` is
uniformly approximated on the trace of a simple closed absolutely continuous curve `γ` by `C¹`
fields `(Xₙ, Yₙ)` on an open neighborhood `U` of `filledHull (γ '' uIcc a b)` whose divergence
satisfies `c - εₙ ≤ div(Xₙ, Yₙ)` on `U` with `c > 0` and `εₙ → 0`, then `γ` cannot be tangent to
`(X, Y)` almost everywhere on `Ioo a b`. -/
theorem not_simpleClosed_tangent_of_tendsto_div_ge
    {U : Set ℂ} {X Y : ℂ → ℝ} {c : ℝ} {γ : ℝ → ℂ} {a b : ℝ}
    {Xₙ Yₙ : ℕ → ℂ → ℝ} {ε M : ℕ → ℝ}
    (hU : IsOpen U) (hc : 0 < c) (hab : a < b) (hγ : AbsolutelyContinuousOnInterval γ a b)
    (hclosed : γ a = γ b) (hinj : InjOn γ (Ico a b)) (hregion : filledHull (γ '' uIcc a b) ⊆ U)
    (hC1 : ∀ n, ContDiffOn ℝ 1 (Xₙ n) U ∧ ContDiffOn ℝ 1 (Yₙ n) U)
    (hε : Tendsto ε atTop (𝓝 0))
    (hdiv : ∀ n, ∀ z ∈ U, c - ε n ≤ fderiv ℝ (Xₙ n) z 1 + fderiv ℝ (Yₙ n) z Complex.I)
    (hM : Tendsto M atTop (𝓝 0))
    (hunif : ∀ n, ∀ z ∈ γ '' uIcc a b, |Xₙ n z - X z| ≤ M n ∧ |Yₙ n z - Y z| ≤ M n) :
    ¬ (∀ᵐ t ∂volume.restrict (Ioo a b),
        X (γ t) * (deriv γ t).im - Y (γ t) * (deriv γ t).re = 0) := by
  intro htang
  let D : Set ℂ := filledHull (γ '' uIcc a b) \ (γ '' uIcc a b)
  have hD_pos : 0 < volume.real D := volume_real_filledHull_sdiff_pos hab hγ hclosed hinj
  have hD_meas : MeasurableSet D :=
    (isCompact_uIcc.image_of_continuousOn hγ.continuousOn).isClosed
      |>.isOpen_filledHull_sdiff.measurableSet
  have hnorm_int_Ioo : IntegrableOn (fun t ↦ ‖deriv γ t‖) (Ioo a b) volume :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).mp
      hγ.intervalIntegrable_deriv_of_finiteDimensional.norm
  let L : ℝ := ∫ t in Ioo a b, ‖deriv γ t‖
  have hbound_all : ∀ n, (c - ε n) * volume.real D ≤ 2 * M n * L := fun n ↦ by
    obtain ⟨hflux_int, hdiv_int, hgreen⟩ :=
      TauCeti.Green.green_ac_flux_jordan hab hγ hclosed hinj hU hregion (hC1 n).1 (hC1 n).2
    have hdiv_ge : (c - ε n) * volume.real D ≤
        ∫ z in D, fderiv ℝ (Xₙ n) z 1 + fderiv ℝ (Yₙ n) z Complex.I := by
      rw [← mul_comm (volume.real D), ← smul_eq_mul, ← MeasureTheory.setIntegral_const]
      exact MeasureTheory.setIntegral_mono_on
        (integrableOn_const (hs := (volume_filledHull_sdiff_lt_top hγ).ne)) hdiv_int
        hD_meas fun z hz ↦ hdiv n z (sdiff_subset.trans hregion hz)
    have hσ_abs : |(TauCeti.Contour.jordanSign γ a b : ℝ)| = 1 := by
      rcases hγ.jordanSign_eq_one_or_neg_one hab hclosed hinj with h | h <;> simp [h]
    have habs_eq : |∫ z in D, fderiv ℝ (Xₙ n) z 1 + fderiv ℝ (Yₙ n) z Complex.I| =
        |∫ t in Ioo a b, Xₙ n (γ t) * (deriv γ t).im - Yₙ n (γ t) * (deriv γ t).re| := by
      have h1 := congrArg abs hgreen
      rw [abs_mul, hσ_abs, one_mul, intervalIntegral.integral_of_le hab.le,
        MeasureTheory.integral_Ioc_eq_integral_Ioo] at h1
      exact h1.symm
    have hflux_ae_le : ∀ᵐ t ∂volume.restrict (Ioo a b),
        |Xₙ n (γ t) * (deriv γ t).im - Yₙ n (γ t) * (deriv γ t).re| ≤ 2 * M n * ‖deriv γ t‖ := by
      filter_upwards [htang, ae_restrict_mem measurableSet_Ioo] with t ht htIoo
      obtain ⟨hXerr, hYerr⟩ :=
        hunif n (γ t) ⟨t, (Ioo_subset_Icc_self.trans (by rw [uIcc_of_le hab.le])) htIoo, rfl⟩
      have hMn : 0 ≤ M n := (abs_nonneg _).trans hXerr
      rw [show Xₙ n (γ t) * (deriv γ t).im - Yₙ n (γ t) * (deriv γ t).re =
          (Xₙ n (γ t) - X (γ t)) * (deriv γ t).im -
            (Yₙ n (γ t) - Y (γ t)) * (deriv γ t).re by linarith]
      calc |(Xₙ n (γ t) - X (γ t)) * (deriv γ t).im -
              (Yₙ n (γ t) - Y (γ t)) * (deriv γ t).re|
          ≤ |Xₙ n (γ t) - X (γ t)| * |(deriv γ t).im| +
              |Yₙ n (γ t) - Y (γ t)| * |(deriv γ t).re| := by
            simpa only [abs_mul] using abs_sub ((Xₙ n (γ t) - X (γ t)) * (deriv γ t).im)
              ((Yₙ n (γ t) - Y (γ t)) * (deriv γ t).re)
        _ ≤ M n * ‖deriv γ t‖ + M n * ‖deriv γ t‖ :=
            add_le_add (mul_le_mul hXerr (Complex.abs_im_le_norm _) (abs_nonneg _) hMn)
              (mul_le_mul hYerr (Complex.abs_re_le_norm _) (abs_nonneg _) hMn)
        _ = 2 * M n * ‖deriv γ t‖ := by ring
    have hflux_le : |∫ t in Ioo a b,
          Xₙ n (γ t) * (deriv γ t).im - Yₙ n (γ t) * (deriv γ t).re| ≤ 2 * M n * L := calc
      _ ≤ ∫ t in Ioo a b, |Xₙ n (γ t) * (deriv γ t).im - Yₙ n (γ t) * (deriv γ t).re| := by
            simpa only [Real.norm_eq_abs] using MeasureTheory.norm_integral_le_integral_norm
              (fun t ↦ Xₙ n (γ t) * (deriv γ t).im - Yₙ n (γ t) * (deriv γ t).re)
      _ ≤ ∫ t in Ioo a b, 2 * M n * ‖deriv γ t‖ :=
            MeasureTheory.integral_mono_ae
              ((intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).mp hflux_int).norm
              (hnorm_int_Ioo.const_mul (2 * M n)) hflux_ae_le
      _ = 2 * M n * L := MeasureTheory.integral_const_mul _ _
    exact hdiv_ge.trans ((le_abs_self _).trans (habs_eq.trans_le hflux_le))
  have hlhs : Tendsto (fun n ↦ (c - ε n) * volume.real D) atTop (𝓝 (c * volume.real D)) := by
    simpa only [sub_zero] using (tendsto_const_nhds.sub hε).mul tendsto_const_nhds
  have hrhs : Tendsto (fun n ↦ 2 * M n * L) atTop (𝓝 0) := by
    simpa only [mul_zero, zero_mul] using (tendsto_const_nhds.mul hM).mul tendsto_const_nhds
  linarith [le_of_tendsto_of_tendsto hlhs hrhs (Eventually.of_forall hbound_all), mul_pos hc hD_pos]

/-- **Uniformly $C^1$-approximated Bendixson theorem (negative upper bound)**: symmetric negative
divergence version of `ODE.not_simpleClosed_tangent_of_tendsto_div_ge`, ruling out simple closed
tangent curves when `div(Xₙ, Yₙ) ≤ -c + εₙ` with `c > 0` and `εₙ → 0`. -/
theorem not_simpleClosed_tangent_of_tendsto_div_le
    {U : Set ℂ} {X Y : ℂ → ℝ} {c : ℝ} {γ : ℝ → ℂ} {a b : ℝ} {Xₙ Yₙ : ℕ → ℂ → ℝ} {ε M : ℕ → ℝ}
    (hU : IsOpen U) (hc : 0 < c) (hab : a < b) (hγ : AbsolutelyContinuousOnInterval γ a b)
    (hclosed : γ a = γ b) (hinj : InjOn γ (Ico a b)) (hregion : filledHull (γ '' uIcc a b) ⊆ U)
    (hC1 : ∀ n, ContDiffOn ℝ 1 (Xₙ n) U ∧ ContDiffOn ℝ 1 (Yₙ n) U)
    (hε : Tendsto ε atTop (𝓝 0))
    (hdiv : ∀ n, ∀ z ∈ U, fderiv ℝ (Xₙ n) z 1 + fderiv ℝ (Yₙ n) z Complex.I ≤ -c + ε n)
    (hM : Tendsto M atTop (𝓝 0))
    (hunif : ∀ n, ∀ z ∈ γ '' uIcc a b, |Xₙ n z - X z| ≤ M n ∧ |Yₙ n z - Y z| ≤ M n) :
    ¬ (∀ᵐ t ∂volume.restrict (Ioo a b),
        X (γ t) * (deriv γ t).im - Y (γ t) * (deriv γ t).re = 0) := by
  intro htang
  refine not_simpleClosed_tangent_of_tendsto_div_ge (X := -X) (Y := -Y)
    (Xₙ := fun n ↦ -Xₙ n) (Yₙ := fun n ↦ -Yₙ n) hU hc hab hγ hclosed hinj hregion
    (fun n ↦ ⟨(hC1 n).1.neg, (hC1 n).2.neg⟩) hε (fun n z hz ↦ ?_) hM (fun n z hz ↦ ?_) ?_
  · rw [fderiv_neg, fderiv_neg, neg_apply, neg_apply]; linarith [hdiv n z hz]
  · obtain ⟨hXerr, hYerr⟩ := hunif n z hz; simp only [Pi.neg_apply]
    exact ⟨by rwa [show -Xₙ n z - -X z = -(Xₙ n z - X z) by ring, abs_neg],
      by rwa [show -Yₙ n z - -Y z = -(Yₙ n z - Y z) by ring, abs_neg]⟩
  · filter_upwards [htang] with t ht; simp only [Pi.neg_apply]; linarith

/-- **ODE corollary of the uniformly $C^1$-approximated Bendixson theorem**: a real planar
autonomous system `(z', m') = (f(z, m), g(z, m))` whose complexified vector field admits uniform
`C¹` approximations with divergence asymptotically bounded below by `c > 0` on an open neighborhood
of `filledHull ((fun t ↦ ⟨z t, m t⟩) '' uIcc a b)` cannot admit a simple closed trajectory `(z, m)`
with continuous derivatives on `[a, b]`. -/
theorem not_simpleClosed_ode_of_tendsto_div_ge
    {U : Set ℂ} {f g : ℝ → ℝ → ℝ} {c : ℝ} {z m : ℝ → ℝ} {a b : ℝ} {Xₙ Yₙ : ℕ → ℂ → ℝ} {ε M : ℕ → ℝ}
    (hU : IsOpen U) (hc : 0 < c) (hab : a < b)
    (hcont_f : ContinuousOn (fun t ↦ f (z t) (m t)) (Icc a b))
    (hcont_g : ContinuousOn (fun t ↦ g (z t) (m t)) (Icc a b))
    (hclosed : (z a, m a) = (z b, m b)) (hinj : InjOn (fun t ↦ (z t, m t)) (Ico a b))
    (hregion : filledHull ((fun t ↦ (⟨z t, m t⟩ : ℂ)) '' uIcc a b) ⊆ U)
    (hC1 : ∀ n, ContDiffOn ℝ 1 (Xₙ n) U ∧ ContDiffOn ℝ 1 (Yₙ n) U)
    (hε : Tendsto ε atTop (𝓝 0))
    (hdiv : ∀ n, ∀ w ∈ U, c - ε n ≤ fderiv ℝ (Xₙ n) w 1 + fderiv ℝ (Yₙ n) w Complex.I)
    (hM : Tendsto M atTop (𝓝 0))
    (hunif : ∀ n, ∀ w ∈ (fun t ↦ (⟨z t, m t⟩ : ℂ)) '' uIcc a b,
        |Xₙ n w - f w.re w.im| ≤ M n ∧ |Yₙ n w - g w.re w.im| ≤ M n) :
    ¬ (∀ t ∈ Icc a b, HasDerivAt z (f (z t) (m t)) t ∧ HasDerivAt m (g (z t) (m t)) t) := by
  intro hderiv
  refine not_simpleClosed_tangent_of_tendsto_div_ge
    (X := fun w ↦ f w.re w.im) (Y := fun w ↦ g w.re w.im) hU hc hab
    (absolutelyContinuousOnInterval_mk_complex_of_hasDerivAt hab.le hderiv hcont_f hcont_g)
    (Complex.ext (Prod.mk.inj hclosed).1 (Prod.mk.inj hclosed).2)
    (fun s hs t ht heq ↦ hinj hs ht (Prod.ext (congrArg Complex.re heq) (congrArg Complex.im heq)))
    hregion hC1 hε hdiv hM hunif ?_
  rw [ae_restrict_iff' measurableSet_Ioo]
  refine Eventually.of_forall fun t ht ↦ ?_
  rw [(hasDerivAt_mk_complex (hderiv t (Ioo_subset_Icc_self ht)).1
    (hderiv t (Ioo_subset_Icc_self ht)).2).deriv]
  ring

end BendixsonDulac

/-! ### 2. Planar $2 \times 2$ Hyperbolic Classification & Saddle Local Invariant Manifolds -/

section PlanarHyperbolic

/-- **Unstable planar Routh–Hurwitz criterion (entry form)**: all roots of
`ODE.IsPlanarCharRoot a b c d` have strictly positive real part if and only if
`0 < a + d` and `0 < a * d - b * c`. -/
theorem forall_re_pos_of_isPlanarCharRoot_iff (a b c d : ℝ) :
    (∀ μ : ℂ, IsPlanarCharRoot a b c d μ → 0 < μ.re) ↔
      0 < a + d ∧ 0 < a * d - b * c := by
  have hneg := forall_re_neg_of_isPlanarCharRoot_iff (-a) (-b) (-c) (-d)
  have heq :
      (∀ μ : ℂ, IsPlanarCharRoot (-a) (-b) (-c) (-d) μ → μ.re < 0) ↔
        (∀ μ : ℂ, IsPlanarCharRoot a b c d μ → 0 < μ.re) :=
    ⟨fun h μ hμ ↦ by
        simpa using h (-μ)
          (by rw [isPlanarCharRoot_iff] at hμ ⊢; push_cast at hμ ⊢; linear_combination hμ),
      fun h μ hμ ↦ by
        simpa using h (-μ)
          (by rw [isPlanarCharRoot_iff] at hμ ⊢; push_cast at hμ ⊢; linear_combination hμ)⟩
  rw [heq] at hneg
  exact hneg.trans ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩,
    fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩

/-- **Unstable planar Routh–Hurwitz criterion (matrix form)**: all eigenvalues of a `2 × 2` real
matrix `M` have strictly positive real part if and only if `0 < M.trace` and `0 < M.det`. -/
theorem forall_re_pos_of_charpoly_finTwo_iff (M : Matrix (Fin 2) (Fin 2) ℝ) :
    (∀ μ : ℂ, (M.map Complex.ofReal).charpoly.eval μ = 0 → 0 < μ.re) ↔
      0 < M.trace ∧ 0 < M.det := by
  simp_rw [isPlanarCharRoot_iff_charpoly, forall_re_pos_of_isPlanarCharRoot_iff,
    Matrix.trace_fin_two, Matrix.det_fin_two]

/-- **Saddle stable-eigenvalue criterion**: if the determinant `a * d - b * c` is strictly
negative, then there exists a strictly negative real characteristic root `μ < 0`. -/
theorem exists_neg_of_isPlanarCharRoot_of_det_neg {a b c d : ℝ}
    (hdet : a * d - b * c < 0) :
    ∃ μ : ℝ, μ < 0 ∧ IsPlanarCharRoot a b c d μ := by
  obtain ⟨r, hr_pos, hr_root⟩ :=
    exists_pos_of_isPlanarCharRoot_of_det_neg (a := -a) (b := -b) (c := -c) (d := -d) (by linarith)
  refine ⟨-r, neg_lt_zero.mpr hr_pos, ?_⟩
  rw [isPlanarCharRoot_iff] at hr_root ⊢; push_cast at hr_root ⊢; linear_combination hr_root

/-- **Hyperbolicity of negative-determinant planar matrices**: if `a * d - b * c < 0`, then no
complex characteristic root lies on the imaginary axis. -/
theorem forall_re_ne_zero_of_isPlanarCharRoot_of_det_neg {a b c d : ℝ}
    (hdet : a * d - b * c < 0) :
    ∀ μ : ℂ, IsPlanarCharRoot a b c d μ → μ.re ≠ 0 := by
  intro μ hμ hre0
  rw [isPlanarCharRoot_iff] at hμ
  have hre : μ.re ^ 2 - μ.im ^ 2 - (a + d) * μ.re + (a * d - b * c) = 0 := by
    have h0 := congrArg Complex.re hμ
    simp only [sq, Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.zero_re, zero_mul, sub_zero] at h0
    linarith
  rw [hre0] at hre
  nlinarith [sq_nonneg μ.im]

/-- **Unstable planar node classification**: when trace and determinant are strictly positive and
the discriminant `(a + d)^2 - 4 (a d - b c)` is nonnegative, both characteristic roots are strictly
positive real numbers satisfying Vieta's relations. -/
theorem exists_real_pos_roots_of_trace_pos_det_pos_disc_nonneg {a b c d : ℝ}
    (htr : 0 < a + d) (hdet : 0 < a * d - b * c)
    (hdisc : 0 ≤ (a + d) ^ 2 - 4 * (a * d - b * c)) :
    ∃ μ₁ μ₂ : ℝ, 0 < μ₁ ∧ 0 < μ₂ ∧ μ₁ ≤ μ₂ ∧
      μ₁ + μ₂ = a + d ∧ μ₁ * μ₂ = a * d - b * c ∧
      IsPlanarCharRoot a b c d μ₁ ∧ IsPlanarCharRoot a b c d μ₂ := by
  set s : ℝ := Real.sqrt ((a + d) ^ 2 - 4 * (a * d - b * c))
  have hs_nn : 0 ≤ s := Real.sqrt_nonneg _
  have hs_sq : s ^ 2 = (a + d) ^ 2 - 4 * (a * d - b * c) := Real.sq_sqrt hdisc
  have hs_lt : s < a + d := by nlinarith
  refine ⟨(a + d - s) / 2, (a + d + s) / 2, by linarith, by linarith, by linarith, by ring,
    by linear_combination -(1 / 4 : ℝ) * hs_sq, ?_, ?_⟩
  · rw [isPlanarCharRoot_iff]
    exact_mod_cast (show ((a + d - s) / 2) ^ 2 - (a + d) * ((a + d - s) / 2) +
      (a * d - b * c) = 0 by linear_combination (1 / 4 : ℝ) * hs_sq)
  · rw [isPlanarCharRoot_iff]
    exact_mod_cast (show ((a + d + s) / 2) ^ 2 - (a + d) * ((a + d + s) / 2) +
      (a * d - b * c) = 0 by linear_combination (1 / 4 : ℝ) * hs_sq)

/-- **Unstable planar spiral/focus classification**: when the trace `a + d` is strictly positive
and the discriminant `(a + d)^2 - 4 (a d - b c)` is strictly negative, there is a complex-conjugate
pair of non-real characteristic roots with common positive real part `(a + d) / 2`. -/
theorem exists_complex_pos_re_roots_of_trace_pos_disc_neg {a b c d : ℝ}
    (htr : 0 < a + d) (hdisc : (a + d) ^ 2 - 4 * (a * d - b * c) < 0) :
    ∃ μ : ℂ, μ.re = (a + d) / 2 ∧ 0 < μ.re ∧ 0 < μ.im ∧
      IsPlanarCharRoot a b c d μ ∧ IsPlanarCharRoot a b c d (starRingEnd ℂ μ) := by
  set ω : ℝ := Real.sqrt (4 * (a * d - b * c) - (a + d) ^ 2) / 2
  have hω_pos : 0 < ω := half_pos (Real.sqrt_pos.mpr (by linarith))
  have hω_sq : ω ^ 2 = (a * d - b * c) - (a + d) ^ 2 / 4 := by
    dsimp [ω]; rw [div_pow, Real.sq_sqrt (by linarith)]; ring
  let μ : ℂ := ⟨(a + d) / 2, ω⟩
  have hμ : IsPlanarCharRoot a b c d μ := by
    rw [isPlanarCharRoot_iff]
    apply Complex.ext
    · simp only [μ, sq, Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.zero_re, zero_mul, sub_zero]
      linarith [hω_sq]
    · simp only [μ, sq, Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.zero_im, zero_mul, add_zero]
      ring
  exact ⟨μ, rfl, half_pos htr, hω_pos, hμ, isPlanarCharRoot_conj.mpr hμ⟩

private theorem planar_aeval_charpoly_eq (A : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) (z : ℂ) :
    aeval z (A : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)).charpoly =
      z ^ 2 - (((A (1, 0)).1 + (A (0, 1)).2 : ℝ) : ℂ) * z +
        (((A (1, 0)).1 * (A (0, 1)).2 - (A (0, 1)).1 * (A (1, 0)).2 : ℝ) : ℂ) := by
  let e : Module.Basis (Fin 2) ℝ (ℝ × ℝ) := Module.Basis.finTwoProd ℝ
  rw [← LinearMap.charpoly_toMatrix (A : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) e,
    Matrix.charpoly_fin_two, Matrix.trace_fin_two, Matrix.det_fin_two]
  simp only [LinearMap.toMatrix_apply, e, Module.Basis.finTwoProd_zero, Module.Basis.finTwoProd_one,
    Module.Basis.coe_finTwoProd_repr, Matrix.cons_val_zero, Matrix.cons_val_one,
    ContinuousLinearMap.coe_coe, map_add, map_sub, map_pow, map_mul, aeval_X, aeval_C,
    Complex.coe_algebraMap]
  push_cast; rfl

private theorem exists_ne_zero_eigenvector_of_isPlanarCharRoot
    (A : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) {μ : ℝ}
    (hμ : IsPlanarCharRoot (A (1, 0)).1 (A (0, 1)).1 (A (1, 0)).2 (A (0, 1)).2 μ) :
    ∃ v : ℝ × ℝ, v ≠ 0 ∧ A v = μ • v := by
  set a := (A (1, 0)).1; set b := (A (0, 1)).1; set c := (A (1, 0)).2; set d := (A (0, 1)).2
  have hpoly : μ ^ 2 - (a + d) * μ + (a * d - b * c) = 0 := by
    rw [isPlanarCharRoot_iff] at hμ; exact_mod_cast hμ
  have hAv : ∀ x y : ℝ, A (x, y) = (a * x + b * y, c * x + d * y) := fun x y ↦ by
    conv_lhs => rw [show (x, y) = x • (1, 0) + y • (0, 1) by ext <;> simp]
    rw [map_add, map_smul, map_smul]; ext <;> simp [a, b, c, d, mul_comm]
  by_cases hb : b ≠ 0
  · refine ⟨(b, μ - a), fun h ↦ hb (congrArg Prod.fst h), ?_⟩
    rw [hAv]; ext <;> dsimp <;> linarith [hpoly]
  · push Not at hb; rw [hb] at hpoly
    by_cases hc : c ≠ 0
    · refine ⟨(μ - d, c), fun h ↦ hc (congrArg Prod.snd h), ?_⟩
      rw [hAv, hb]; ext <;> dsimp <;> linarith [hpoly]
    · push Not at hc
      rcases mul_eq_zero.mp (show (μ - a) * (μ - d) = 0 by linarith) with hma | hmd
      · refine ⟨(1, 0), by simp, ?_⟩; rw [hAv, hb, hc]; ext <;> dsimp <;> linarith
      · refine ⟨(0, 1), by simp, ?_⟩; rw [hAv, hb, hc]; ext <;> dsimp <;> linarith

private theorem exp_smul_apply_of_apply_eq_smul
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (A : E →L[ℝ] E) {v : E} {μ : ℝ} (hv : A v = μ • v) (t : ℝ) :
    NormedSpace.exp (t • A) v = Real.exp (t * μ) • v := by
  have hpow : ∀ k : ℕ, ((t • A) ^ k) v = ((t * μ) ^ k) • v := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', show ((t • A) * (t • A) ^ k) v = (t • A) (((t • A) ^ k) v) from rfl,
        ih, map_smul, smul_apply, hv, smul_smul, smul_smul, pow_succ']; ring_nf
  have hsum_real : HasSum (fun k : ℕ ↦ ((k.factorial : ℝ)⁻¹ • (t * μ) ^ k)) (Real.exp (t * μ)) := by
    rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (t * μ)
  have hsum_ev := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (t • A)).map
    (ContinuousLinearMap.apply ℝ E v) (ContinuousLinearMap.apply ℝ E v).continuous
  refine hsum_ev.unique ?_
  convert hsum_real.smul_const v using 1
  ext k; simp [hpow k, smul_smul]

private theorem not_exp_le_const_mul_exp_of_lt {K : ℝ≥0} {a b : ℝ} (hab : b < a)
    (h : ∀ T : ℝ, 0 ≤ T → Real.exp (T * a) ≤ (K : ℝ) * Real.exp (T * b)) : False := by
  have hr : 0 < a - b := sub_pos.mpr hab
  set T : ℝ := max 1 (Real.log ((K : ℝ) + 1) / (a - b) + 1)
  have hmul := mul_le_mul_of_nonneg_right
    (h T (le_trans zero_le_one (le_max_left _ _))) (Real.exp_pos (-(T * b))).le
  have hleK : Real.exp (T * (a - b)) ≤ (K : ℝ) := by
    rw [← Real.exp_add, mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one] at hmul
    rw [mul_sub, sub_eq_add_neg]; exact hmul
  have hlog_lt : Real.log ((K : ℝ) + 1) < T * (a - b) := by
    have hm := mul_le_mul_of_nonneg_right
      (le_max_right 1 (Real.log ((K : ℝ) + 1) / (a - b) + 1)) hr.le
    rw [add_mul, div_mul_cancel₀ _ hr.ne', one_mul] at hm; linarith
  have hK_lt : (K : ℝ) + 1 < Real.exp (T * (a - b)) := by
    rw [← Real.exp_log (show (0 : ℝ) < (K : ℝ) + 1 by positivity)]
    exact Real.exp_lt_exp.mpr hlog_lt
  linarith

private theorem exists_nonEq_shift_of_graph
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {V : E → E} {x : E} {Q : E →L[ℝ] E} {r ρ : ℝ} {g : E → E} {s : Set ℝ} {l : Filter ℝ}
    {Pcond : E → Prop}
    (hQ : IsIdempotentElem Q) (hQ_ne : Q ≠ 0) (hρ : 0 < ρ) (hQg : ∀ z, Q (g z) = 0)
    (hset : {z : E | (∃ y : ℝ → E, IsIntegralCurveOn y (fun _ w ↦ V (x + w)) s ∧
        y 0 = z ∧ MapsTo y s (Metric.closedBall 0 r)) ∧ Pcond z} =
      (fun z ↦ z + g z) '' (Set.range Q ∩ Metric.closedBall (0 : E) ρ))
    (htend : ∀ y : ℝ → E, IsIntegralCurveOn y (fun _ w ↦ V (x + w)) s →
      MapsTo y s (Metric.closedBall 0 r) → Tendsto y l (𝓝 0)) :
    ∃ y : ℝ → E, IsIntegralCurveOn y (fun _ w ↦ V w) s ∧ y 0 ≠ x ∧ Tendsto y l (𝓝 x) := by
  have ⟨v₀, hv₀⟩ : ∃ v₀ : E, Q v₀ ≠ 0 := by
    by_contra h; push Not at h
    exact hQ_ne (ContinuousLinearMap.ext fun v ↦ by simpa using h v)
  let u : E := (ρ / (2 * ‖Q v₀‖)) • Q v₀
  have hu_range : u ∈ Set.range Q := ⟨(ρ / (2 * ‖Q v₀‖)) • v₀, by simp [u]⟩
  have hu_norm : ‖u‖ = ρ / 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    have hne : ‖Q v₀‖ ≠ 0 := norm_ne_zero_iff.mpr hv₀
    field_simp [hne]
  have hu_ball : u ∈ Metric.closedBall (0 : E) ρ := by
    rw [Metric.mem_closedBall, dist_zero_right, hu_norm]; linarith
  have hmem : u + g u ∈ {z : E | (∃ y : ℝ → E, IsIntegralCurveOn y (fun _ w ↦ V (x + w)) s ∧
      y 0 = z ∧ MapsTo y s (Metric.closedBall 0 r)) ∧ Pcond z} := by
    rw [hset]; exact ⟨u, ⟨hu_range, hu_ball⟩, rfl⟩
  obtain ⟨⟨y₀, hy₀_curve, hy₀_zero, hy₀_maps⟩, _⟩ := hmem
  have hz_ne : u + g u ≠ 0 := by
    intro h0
    have hQu : Q u = u := by
      obtain ⟨w, hw⟩ := hu_range; rw [← hw]; change (Q * Q) w = Q w; rw [hQ.eq]
    have hQ0 : Q (u + g u) = 0 := by rw [h0, map_zero]
    rw [map_add, hQu, hQg u, add_zero] at hQ0
    exact (fun hu0 ↦ by rw [hu0, norm_zero] at hu_norm; linarith) hQ0
  refine ⟨fun t ↦ x + y₀ t, fun t ht ↦ by simpa using (hy₀_curve t ht).const_add x, ?_,
    by simpa using tendsto_const_nhds.add (htend y₀ hy₀_curve hy₀_maps)⟩
  dsimp only; rw [hy₀_zero]
  exact fun h ↦ hz_ne (add_left_cancel (h.trans (add_zero x).symm))

/-- **Planar hyperbolic saddle local stable and unstable manifolds**: let `V : ℝ × ℝ → ℝ × ℝ` be
`C^n` (`1 ≤ n`) at an equilibrium `x` (`V x = 0`) with Fréchet derivative `A` whose `2 × 2`
Jacobian determinant is strictly negative. Then:
1. `A` admits a nontrivial exponential dichotomy `(P, K, α)` with `P ≠ 0` and `id - P ≠ 0`;
2. `V` admits a local `C^n` stable manifold graph tangent to `range P` and a genuine
   non-equilibrium forward integral curve `y` (`y 0 ≠ x`) converging to `x` as `t → +∞`;
3. `V` admits a local `C^n` unstable manifold graph tangent to `range (id - P)` and a genuine
   non-equilibrium backward integral curve `y` (`y 0 ≠ x`) converging to `x` as `t → -∞`. -/
theorem exists_planar_saddle_localManifolds_of_det_neg
    {V : (ℝ × ℝ) → (ℝ × ℝ)} {x : ℝ × ℝ} {A : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)} {n : ℕ}
    (hn : 1 ≤ n) (hV : ContDiffAt ℝ n V x) (hx : V x = 0) (hA : HasFDerivAt V A x)
    (hdet : (A (1, 0)).1 * (A (0, 1)).2 - (A (0, 1)).1 * (A (1, 0)).2 < 0) :
    ∃ P : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ),
      IsIdempotentElem P ∧ Commute A P ∧
      P ≠ 0 ∧ ContinuousLinearMap.id ℝ (ℝ × ℝ) - P ≠ 0 ∧
      (∃ K α : ℝ≥0, 0 < K ∧ 0 < α ∧
        (∀ t : ℝ, 0 ≤ t → ∀ v : ℝ × ℝ,
          ‖NormedSpace.exp (t • A) (P v)‖ ≤ K * Real.exp (-α * t) * ‖v‖) ∧
        (∀ t : ℝ, t ≤ 0 → ∀ v : ℝ × ℝ,
          ‖NormedSpace.exp (t • A) (v - P v)‖ ≤ K * Real.exp (α * t) * ‖v‖)) ∧
      (∃ r > 0, ∃ ρ > 0, ∃ g : (ℝ × ℝ) → (ℝ × ℝ), ∃ C : ℝ≥0,
        LipschitzWith C g ∧ g 0 = 0 ∧ HasFDerivAt g (0 : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) 0 ∧
        (∀ z ∈ Metric.closedBall (0 : ℝ × ℝ) ρ, ContDiffAt ℝ n g z) ∧
        (∀ z, P (g z) = 0) ∧ (∀ z, g (P z) = g z) ∧
        {z : ℝ × ℝ | (∃ y : ℝ → ℝ × ℝ, IsIntegralCurveOn y (fun _ w ↦ V (x + w)) (Ici 0) ∧
          y 0 = z ∧ MapsTo y (Ici 0) (Metric.closedBall 0 r)) ∧ ‖P z‖ ≤ ρ} =
          (fun z ↦ z + g z) '' (Set.range P ∩ Metric.closedBall 0 ρ)) ∧
      (∃ y : ℝ → ℝ × ℝ, IsIntegralCurveOn y (fun _ w ↦ V w) (Ici 0) ∧
        y 0 ≠ x ∧ Tendsto y atTop (𝓝 x)) ∧
      (∃ r > 0, ∃ ρ > 0, ∃ g : (ℝ × ℝ) → (ℝ × ℝ), ∃ C : ℝ≥0,
        LipschitzWith C g ∧ g 0 = 0 ∧ HasFDerivAt g (0 : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) 0 ∧
        (∀ z ∈ Metric.closedBall (0 : ℝ × ℝ) ρ, ContDiffAt ℝ n g z) ∧
        (∀ z, (ContinuousLinearMap.id ℝ (ℝ × ℝ) - P) (g z) = 0) ∧
        (∀ z, g ((ContinuousLinearMap.id ℝ (ℝ × ℝ) - P) z) = g z) ∧
        {z : ℝ × ℝ | (∃ y : ℝ → ℝ × ℝ, IsIntegralCurveOn y (fun _ w ↦ V (x + w)) (Iic 0) ∧
          y 0 = z ∧ MapsTo y (Iic 0) (Metric.closedBall 0 r)) ∧ ‖z - P z‖ ≤ ρ} =
          (fun z ↦ z + g z) ''
            (Set.range (ContinuousLinearMap.id ℝ (ℝ × ℝ) - P) ∩ Metric.closedBall 0 ρ)) ∧
      (∃ y : ℝ → ℝ × ℝ, IsIntegralCurveOn y (fun _ w ↦ V w) (Iic 0) ∧
        y 0 ≠ x ∧ Tendsto y atBot (𝓝 x)) := by
  have hhyp : ∀ z : ℂ, aeval z (A : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)).charpoly = 0 → z.re ≠ 0 := by
    intro z hz; rw [planar_aeval_charpoly_eq] at hz
    exact forall_re_ne_zero_of_isPlanarCharRoot_of_det_neg hdet z (isPlanarCharRoot_iff.mpr hz)
  obtain ⟨P, hP, hAP, K, α, hK, hα, hs, hu⟩ :=
    A.exists_projection_exponential_bounds_of_charpoly hhyp
  have hαR : (0 : ℝ) < α := hα
  have hP_ne : P ≠ 0 := by
    intro hP0
    obtain ⟨μ, hμ_neg, hμ_root⟩ := exists_neg_of_isPlanarCharRoot_of_det_neg hdet
    obtain ⟨v, hv_ne, hv_eig⟩ := exists_ne_zero_eigenvector_of_isPlanarCharRoot A hμ_root
    refine not_exp_le_const_mul_exp_of_lt (K := K) (a := -μ) (b := -(α : ℝ)) (by linarith)
      fun T hT ↦ ?_
    have hbd := hu (-T) (by linarith) v
    rw [hP0, zero_apply, sub_zero, exp_smul_apply_of_apply_eq_smul A hv_eig (-T), norm_smul,
      Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] at hbd
    simpa [mul_comm, mul_neg, neg_mul] using le_of_mul_le_mul_right hbd (norm_pos_iff.mpr hv_ne)
  have hQ_ne : ContinuousLinearMap.id ℝ (ℝ × ℝ) - P ≠ 0 := by
    intro hQ0
    have hPid : ∀ v : ℝ × ℝ, P v = v := fun v ↦ by
      have h := DFunLike.congr_fun hQ0 v
      simp only [sub_apply, ContinuousLinearMap.id_apply, zero_apply, sub_eq_zero] at h
      exact h.symm
    obtain ⟨μ, hμ_pos, hμ_root⟩ := exists_pos_of_isPlanarCharRoot_of_det_neg hdet
    obtain ⟨v, hv_ne, hv_eig⟩ := exists_ne_zero_eigenvector_of_isPlanarCharRoot A hμ_root
    refine not_exp_le_const_mul_exp_of_lt (K := K) (a := μ) (b := -(α : ℝ)) (by linarith)
      fun T hT ↦ ?_
    have hbd := hs T hT v
    rw [hPid v, exp_smul_apply_of_apply_eq_smul A hv_eig T, norm_smul, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _)] at hbd
    simpa [mul_comm, mul_neg, neg_mul] using le_of_mul_le_mul_right hbd (norm_pos_iff.mpr hv_ne)
  obtain ⟨rₛ, hrₛ, _, ρₛ, hρₛ, gₛ, Cₛ, hgₛ_lip, hgₛ_zero, hgₛ_fderiv, hgₛ_cd, hPgₛ, hgₛ_P,
      hsetₛ, htendₛ⟩ :=
    ContinuousLinearMap.exists_localStableGraph_of_contDiffAt A P hs hu hα hP hAP hn hV hx hA
      (R := 1) zero_lt_one
  obtain ⟨rᵤ, hrᵤ, _, ρᵤ, hρᵤ, gᵤ, Cᵤ, hgᵤ_lip, hgᵤ_zero, hgᵤ_fderiv, hgᵤ_cd, hQgᵤ, hgᵤ_Q,
      hsetᵤ, htendᵤ⟩ :=
    ContinuousLinearMap.exists_localUnstableGraph_of_contDiffAt A P hs hu hα hP hAP hn hV hx hA
      (R := 1) zero_lt_one
  exact ⟨P, hP, hAP, hP_ne, hQ_ne, ⟨K, α, hK, hα, hs, hu⟩,
    ⟨rₛ, hrₛ, ρₛ, hρₛ, gₛ, Cₛ, hgₛ_lip, hgₛ_zero, hgₛ_fderiv, hgₛ_cd, hPgₛ, hgₛ_P, hsetₛ⟩,
    exists_nonEq_shift_of_graph hP hP_ne hρₛ hPgₛ hsetₛ htendₛ,
    ⟨rᵤ, hrᵤ, ρᵤ, hρᵤ, gᵤ, Cᵤ, hgᵤ_lip, hgᵤ_zero, hgᵤ_fderiv, hgᵤ_cd, hQgᵤ, hgᵤ_Q, hsetᵤ⟩,
    exists_nonEq_shift_of_graph hP.one_sub hQ_ne hρᵤ hQgᵤ hsetᵤ htendᵤ⟩

end PlanarHyperbolic

/-! ### 3. Autonomous Symmetries, Periodic Time Shifts, & Implicit Phase-Curve Calculus -/

section AutonomousAndPhaseCalculus

/-- **Odd vector-field reflection symmetry**: if `V (-p) = -V p` everywhere on a real normed space
and `γ` satisfies `γ'(t) = V (γ t)`, then `-γ` satisfies `(-γ)'(t) = V (-γ t)`. -/
theorem hasDerivAt_neg_of_odd_field
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {V : E → E} {γ : ℝ → E} {t : ℝ}
    (hodd : ∀ p, V (-p) = -V p) (hγ : HasDerivAt γ (V (γ t)) t) :
    HasDerivAt (fun s ↦ -γ s) (V (-γ t)) t := by
  rw [hodd (γ t)]; exact hγ.neg

/-- **Autonomous time-shift invariance**: if `γ` satisfies the autonomous ODE
`γ'(t + τ) = V (γ (t + τ))` at `t + τ`, then the shifted curve `s ↦ γ (s + τ)` satisfies
`(s ↦ γ (s + τ))'(t) = V (γ (t + τ))` at `t`. -/
theorem hasDerivAt_comp_add_const_autonomous
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {V : E → E} {γ : ℝ → E} {t τ : ℝ}
    (hγ : HasDerivAt γ (V (γ (t + τ))) (t + τ)) :
    HasDerivAt (fun s ↦ γ (s + τ)) (V (γ (t + τ))) t := by
  simpa only [Function.comp_def, id_eq, one_smul] using
    hγ.scomp t ((hasDerivAt_id t).add_const τ)

/-- **Time-shift multiplicity for non-constant periodic autonomous orbits**: any non-constant
`T`-periodic (`0 < T`) global integral curve `γ` of an autonomous vector field `V` admits a strict
interior time shift `τ ∈ (0, T)` such that `s ↦ γ (s + τ)` is a distinct `T`-periodic global
integral curve of `V`. -/
theorem exists_ne_timeShift_of_nonconst_periodic
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {V : E → E} {γ : ℝ → E} {T : ℝ}
    (hT : 0 < T) (hγ : ∀ t, HasDerivAt γ (V (γ t)) t)
    (hper : Function.Periodic γ T) (hnc : ∃ t₁ t₂, γ t₁ ≠ γ t₂) :
    ∃ τ : ℝ, 0 < τ ∧ τ < T ∧
      (∀ t, HasDerivAt (fun s ↦ γ (s + τ)) (V (γ (t + τ))) t) ∧
      Function.Periodic (fun s ↦ γ (s + τ)) T ∧
      (fun s ↦ γ (s + τ)) ≠ γ := by
  obtain ⟨t₁, t₂, hne⟩ := hnc
  let k : ℤ := ⌊(t₂ - t₁) / T⌋
  let τ : ℝ := (t₂ - t₁) - (k : ℝ) * T
  have hτ_nonneg : 0 ≤ τ := by
    have hfl := mul_le_mul_of_nonneg_right (Int.floor_le ((t₂ - t₁) / T)) hT.le
    rw [div_mul_cancel₀ _ hT.ne'] at hfl; dsimp [τ]; linarith
  have hτ_lt : τ < T := by
    have hfl := mul_lt_mul_of_pos_right (Int.lt_floor_add_one ((t₂ - t₁) / T)) hT
    rw [div_mul_cancel₀ _ hT.ne'] at hfl; dsimp [τ]; linarith
  have hshift_val : γ (t₁ + τ) = γ t₂ := by
    rw [show t₂ = (t₁ + τ) + (k : ℝ) * T by dsimp [τ]; ring, hper.int_mul k (t₁ + τ)]
  have hτ_pos : 0 < τ := lt_of_le_of_ne hτ_nonneg fun h0 ↦ by
    rw [← h0, add_zero] at hshift_val; exact hne hshift_val
  refine ⟨τ, hτ_pos, hτ_lt, fun t ↦ hasDerivAt_comp_add_const_autonomous (hγ (t + τ)),
    fun s ↦ ?_, fun heq ↦ ?_⟩
  · dsimp only; rw [show s + T + τ = (s + τ) + T by ring, hper (s + τ)]
  · have h := congrFun heq t₁; rw [hshift_val] at h; exact hne h.symm

/-- **Implicit phase-curve slope**: if a parametric planar trajectory `(z, m)` satisfies
`HasStrictDerivAt z (X (z t) (m t)) t` with `X (z t) (m t) ≠ 0`, `HasDerivAt m (Y (z t) (m t)) t`,
and `M : ℝ → ℝ` agrees locally with the graph relation `M (z s) = m s` near `t`, then `M` is
differentiable at `z t` with slope `M'(z t) = Y (z t) (m t) / X (z t) (m t)`. -/
theorem hasDerivAt_phaseSlope
    {X Y : ℝ → ℝ → ℝ} {z m M : ℝ → ℝ} {t : ℝ}
    (hz : HasStrictDerivAt z (X (z t) (m t)) t)
    (hm : HasDerivAt m (Y (z t) (m t)) t)
    (hX : X (z t) (m t) ≠ 0)
    (hgraph : ∀ᶠ s in 𝓝 t, M (z s) = m s) :
    HasDerivAt M (Y (z t) (m t) / X (z t) (m t)) (z t) := by
  let zInv := hz.localInverse z (X (z t) (m t)) t hX
  have hzInv_deriv : HasDerivAt zInv (X (z t) (m t))⁻¹ (z t) := (hz.to_localInverse hX).hasDerivAt
  have hzInv_at : zInv (z t) = t := (hz.hasStrictFDerivAt_equiv hX).localInverse_apply_image
  have hzInv_tend : Tendsto zInv (𝓝 (z t)) (𝓝 t) :=
    (hz.hasStrictFDerivAt_equiv hX).localInverse_tendsto
  have hm' : HasDerivAt m (Y (z t) (m t)) (zInv (z t)) := by rwa [hzInv_at]
  have hcomp : HasDerivAt (fun u ↦ m (zInv u)) (Y (z t) (m t) / X (z t) (m t)) (z t) := by
    rw [div_eq_mul_inv]; exact hm'.comp (z t) hzInv_deriv
  have hev : M =ᶠ[𝓝 (z t)] fun u ↦ m (zInv u) := by
    filter_upwards [hz.eventually_right_inverse hX, hzInv_tend.eventually hgraph] with u hru hgu
    simpa [zInv, hru] using hgu
  exact hcomp.congr_of_eventuallyEq hev

/-- **Implicit phase-curve second derivative (`HasDerivAt` form)**: if `M : ℝ → ℝ` satisfies the
phase-slope ODE `M'(u) = Y u (M u) / X u (M u)` in a neighborhood of `z₀` with `X z₀ (M z₀) ≠ 0`
and `X, Y` have Fréchet derivatives `L_X, L_Y` at `(z₀, M z₀)`, then `deriv M` has derivative
`((Y_z + Y_m * (Y / X)) * X - Y * (X_z + X_m * (Y / X))) / X ^ 2` at `z₀`. -/
theorem hasDerivAt_phaseCurvature
    {X Y : ℝ → ℝ → ℝ} {M : ℝ → ℝ} {z₀ : ℝ} {L_X L_Y : (ℝ × ℝ) →L[ℝ] ℝ}
    (hM : ∀ᶠ u in 𝓝 z₀, HasDerivAt M (Y u (M u) / X u (M u)) u)
    (hX_ne : X z₀ (M z₀) ≠ 0)
    (hX : HasFDerivAt (fun p : ℝ × ℝ ↦ X p.1 p.2) L_X (z₀, M z₀))
    (hY : HasFDerivAt (fun p : ℝ × ℝ ↦ Y p.1 p.2) L_Y (z₀, M z₀)) :
    HasDerivAt (deriv M)
      (((L_Y (1, 0) + L_Y (0, 1) * (Y z₀ (M z₀) / X z₀ (M z₀))) * X z₀ (M z₀) -
          Y z₀ (M z₀) * (L_X (1, 0) + L_X (0, 1) * (Y z₀ (M z₀) / X z₀ (M z₀)))) /
        X z₀ (M z₀) ^ 2) z₀ := by
  have hpair : HasDerivAt (fun u ↦ (u, M u)) (1, Y z₀ (M z₀) / X z₀ (M z₀)) z₀ :=
    (hasDerivAt_id z₀).prodMk hM.self_of_nhds
  have hvec : ((1 : ℝ), Y z₀ (M z₀) / X z₀ (M z₀)) =
      (1 : ℝ) • ((1 : ℝ), (0 : ℝ)) + (Y z₀ (M z₀) / X z₀ (M z₀)) • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  have hchain : ∀ (F : ℝ → ℝ → ℝ) (L : (ℝ × ℝ) →L[ℝ] ℝ),
      HasFDerivAt (fun p : ℝ × ℝ ↦ F p.1 p.2) L (z₀, M z₀) →
      HasDerivAt (fun u ↦ F u (M u)) (L (1, 0) + L (0, 1) * (Y z₀ (M z₀) / X z₀ (M z₀))) z₀ := by
    intro F L hF
    refine (hF.comp_hasDerivAt z₀ hpair).congr_deriv ?_
    rw [hvec, map_add, map_smul, map_smul, one_smul, smul_eq_mul, mul_comm]
  exact ((hchain Y L_Y hY).div (hchain X L_X hX) hX_ne).congr_of_eventuallyEq
    (hM.mono fun _ hu ↦ hu.deriv)

/-- **Implicit phase-curve curvature formula**: guarded evaluation of `m''(z₀)` along an implicit
phase curve `M'(u) = Y u (M u) / X u (M u)` when `X z₀ (M z₀) ≠ 0`. -/
theorem phaseCurvature_eq
    {X Y : ℝ → ℝ → ℝ} {M : ℝ → ℝ} {z₀ : ℝ} {L_X L_Y : (ℝ × ℝ) →L[ℝ] ℝ}
    (hM : ∀ᶠ u in 𝓝 z₀, HasDerivAt M (Y u (M u) / X u (M u)) u)
    (hX_ne : X z₀ (M z₀) ≠ 0)
    (hX : HasFDerivAt (fun p : ℝ × ℝ ↦ X p.1 p.2) L_X (z₀, M z₀))
    (hY : HasFDerivAt (fun p : ℝ × ℝ ↦ Y p.1 p.2) L_Y (z₀, M z₀)) :
    deriv (deriv M) z₀ =
      ((L_Y (1, 0) + L_Y (0, 1) * (Y z₀ (M z₀) / X z₀ (M z₀))) * X z₀ (M z₀) -
          Y z₀ (M z₀) * (L_X (1, 0) + L_X (0, 1) * (Y z₀ (M z₀) / X z₀ (M z₀)))) /
        X z₀ (M z₀) ^ 2 :=
  (hasDerivAt_phaseCurvature hM hX_ne hX hY).deriv

end AutonomousAndPhaseCalculus

/-! ### 4. `[Nontrivial]` Witnesses & Sharpness Counterexamples -/

section Witnesses

/-- **`[Nontrivial]` Bendixson positive witness and sharpness counterexample**:
1. The radial expansion field `X z = z.re`, `Y z = z.im` has constant divergence `2 > 0` on `ℂ`
   and therefore admits no simple closed absolutely continuous tangent curve.
2. The rotational field `X z = -z.im`, `Y z = z.re` has identically zero divergence on `ℂ` and
   admits the unit circle `circleMap 0 1` on `[0, 2π]` as a simple closed absolutely continuous
   tangent curve, showing strict sign sharpness of Bendixson's criterion. -/
theorem exists_bendixson_witness_and_counterexample :
    (∀ z : ℂ, fderiv ℝ Complex.re z 1 + fderiv ℝ Complex.im z Complex.I = 2) ∧
    (∀ (γ : ℝ → ℂ) (a b : ℝ), a < b → AbsolutelyContinuousOnInterval γ a b →
      γ a = γ b → InjOn γ (Ico a b) →
      ¬ (∀ᵐ t ∂volume.restrict (Ioo a b),
          (γ t).re * (deriv γ t).im - (γ t).im * (deriv γ t).re = 0)) ∧
    (∀ z : ℂ, fderiv ℝ (fun w : ℂ ↦ -w.im) z 1 + fderiv ℝ Complex.re z Complex.I = 0) ∧
    ((0 : ℝ) < 2 * Real.pi ∧
      AbsolutelyContinuousOnInterval (circleMap 0 1) 0 (2 * Real.pi) ∧
      circleMap 0 1 0 = circleMap 0 1 (2 * Real.pi) ∧
      InjOn (circleMap 0 1) (Ico 0 (2 * Real.pi)) ∧
      (∀ᵐ t ∂volume.restrict (Ioo 0 (2 * Real.pi)),
        (-(circleMap 0 1 t).im) * (deriv (circleMap 0 1) t).im -
          (circleMap 0 1 t).re * (deriv (circleMap 0 1) t).re = 0)) := by
  have hre : ∀ z : ℂ, fderiv ℝ Complex.re z = Complex.reCLM := fun _ ↦
    Complex.reCLM.hasFDerivAt.fderiv
  have him : ∀ z : ℂ, fderiv ℝ Complex.im z = Complex.imCLM := fun _ ↦
    Complex.imCLM.hasFDerivAt.fderiv
  have hrad_div : ∀ z : ℂ, fderiv ℝ Complex.re z 1 + fderiv ℝ Complex.im z Complex.I = 2 :=
    fun z ↦ by rw [hre z, him z]; norm_num
  have hrot_div : ∀ z : ℂ,
      fderiv ℝ (fun w : ℂ ↦ -w.im) z 1 + fderiv ℝ Complex.re z Complex.I = 0 := fun z ↦ by
    have hneg : fderiv ℝ (fun w : ℂ ↦ -w.im) z = -Complex.imCLM :=
      Complex.imCLM.hasFDerivAt.neg.fderiv
    rw [hneg, hre z]; norm_num
  refine ⟨hrad_div, fun γ a b hab hγ hclosed hinj ↦
      not_simpleClosed_tangent_of_div_pos isOpen_univ
        Complex.reCLM.contDiff.contDiffOn Complex.imCLM.contDiff.contDiffOn
        (fun z _ ↦ by rw [hrad_div z]; norm_num) hab hγ hclosed hinj (subset_univ _),
    hrot_div, by positivity, TauCeti.absolutelyContinuousOnInterval_circleMap 0 1 0 (2 * Real.pi),
    by simpa using (periodic_circleMap (0 : ℂ) 1 0).symm,
    injOn_circleMap_of_abs_sub_le' one_ne_zero (by linarith [Real.pi_pos]), ?_⟩
  rw [ae_restrict_iff' measurableSet_Ioo]
  refine Eventually.of_forall fun t _ ↦ ?_
  have hd : deriv (circleMap 0 1) t = Complex.I * circleMap 0 1 t := by
    rw [(hasDerivAt_circleMap (0 : ℂ) 1 t).deriv]
    simp only [circleMap, zero_add, Complex.ofReal_one, one_mul]; ring
  rw [hd]; simp only [Complex.mul_im, Complex.I_re, Complex.I_im, Complex.mul_re]; ring

/-- **`[Nontrivial]` planar saddle witness and center sharpness counterexample**:
1. The hyperbolic saddle `V (x, y) = (x, -y)` at `(0, 0)` satisfies `det = -1 < 0` and exhibits all
   conclusions of `ODE.exists_planar_saddle_localManifolds_of_det_neg`, including nontrivial
   non-equilibrium forward and backward converging integral curves.
2. The linear center `V (x, y) = (-y, x)` at `(0, 0)` has `det = 1 > 0`, purely imaginary
   characteristic root `i`, and conserves `x ^ 2 + y ^ 2` along every forward integral curve,
   hence admits no non-equilibrium forward integral curve converging to `(0, 0)`. -/
theorem exists_planar_saddle_witness_and_center_counterexample :
    (∃ V : (ℝ × ℝ) → (ℝ × ℝ), ∃ A : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ),
      ContDiffAt ℝ 1 V (0, 0) ∧ V (0, 0) = (0, 0) ∧ HasFDerivAt V A (0, 0) ∧
      (A (1, 0)).1 * (A (0, 1)).2 - (A (0, 1)).1 * (A (1, 0)).2 < 0 ∧
      (∃ y : ℝ → ℝ × ℝ, IsIntegralCurveOn y (fun _ w ↦ V w) (Ici 0) ∧
        y 0 ≠ (0, 0) ∧ Tendsto y atTop (𝓝 (0, 0))) ∧
      (∃ y : ℝ → ℝ × ℝ, IsIntegralCurveOn y (fun _ w ↦ V w) (Iic 0) ∧
        y 0 ≠ (0, 0) ∧ Tendsto y atBot (𝓝 (0, 0)))) ∧
    (∃ V : (ℝ × ℝ) → (ℝ × ℝ), ∃ A : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ),
      ContDiffAt ℝ 1 V (0, 0) ∧ V (0, 0) = (0, 0) ∧ HasFDerivAt V A (0, 0) ∧
      0 < (A (1, 0)).1 * (A (0, 1)).2 - (A (0, 1)).1 * (A (1, 0)).2 ∧
      IsPlanarCharRoot (A (1, 0)).1 (A (0, 1)).1 (A (1, 0)).2 (A (0, 1)).2 Complex.I ∧
      ¬ (∃ y : ℝ → ℝ × ℝ, IsIntegralCurveOn y (fun _ w ↦ V w) (Ici 0) ∧
        y 0 ≠ (0, 0) ∧ Tendsto y atTop (𝓝 (0, 0)))) := by
  let A₁ : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).prod (-(ContinuousLinearMap.snd ℝ ℝ ℝ))
  have hdet₁ : (A₁ (1, 0)).1 * (A₁ (0, 1)).2 - (A₁ (0, 1)).1 * (A₁ (1, 0)).2 < 0 := by simp [A₁]
  obtain ⟨_, _, _, _, _, _, _, hfwd, _, hbwd⟩ :=
    exists_planar_saddle_localManifolds_of_det_neg (V := A₁) (x := (0, 0)) (A := A₁) (n := 1)
      le_rfl A₁.contDiff.contDiffAt (map_zero A₁) A₁.hasFDerivAt hdet₁
  let A₂ : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
    (-(ContinuousLinearMap.snd ℝ ℝ ℝ)).prod (ContinuousLinearMap.fst ℝ ℝ ℝ)
  have hdet₂ : 0 < (A₂ (1, 0)).1 * (A₂ (0, 1)).2 - (A₂ (0, 1)).1 * (A₂ (1, 0)).2 := by simp [A₂]
  have hroot₂ : IsPlanarCharRoot (A₂ (1, 0)).1 (A₂ (0, 1)).1 (A₂ (1, 0)).2 (A₂ (0, 1)).2
      Complex.I := by rw [isPlanarCharRoot_iff]; simp [A₂, Complex.I_sq]
  have hno_conv : ¬ (∃ y : ℝ → ℝ × ℝ, IsIntegralCurveOn y (fun _ w ↦ A₂ w) (Ici 0) ∧
      y 0 ≠ (0, 0) ∧ Tendsto y atTop (𝓝 (0, 0))) := by
    rintro ⟨y, hy_curve, hy0, hytend⟩
    let E : ℝ → ℝ := fun t ↦ (y t).1 ^ 2 + (y t).2 ^ 2
    have hE_deriv : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt E 0 (Ici 0) t := fun t ht ↦ by
      have h1 := (hasFDerivAt_fst (𝕜 := ℝ)).comp_hasDerivWithinAt t (hy_curve t ht)
      have h2 := (hasFDerivAt_snd (𝕜 := ℝ)).comp_hasDerivWithinAt t (hy_curve t ht)
      refine ((h1.pow 2).add (h2.pow 2)).congr_deriv ?_
      simp only [A₂, ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.coe_snd', neg_apply, Function.comp_apply]
      ring
    have hE_const : ∀ t ∈ Ici (0 : ℝ), E t = E 0 := fun t ht ↦
      (convex_Ici (0 : ℝ)).is_const_of_fderivWithin_eq_zero
        (fun s hs ↦ (hE_deriv s hs).differentiableWithinAt)
        (fun s hs ↦ by
          rw [(hE_deriv s hs).hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Ici 0 s hs)]; simp)
        ht self_mem_Ici
    have hE_tend : Tendsto E atTop (𝓝 0) := by
      simpa [E] using (((continuous_fst.tendsto (0, 0)).comp hytend).pow 2).add
        (((continuous_snd.tendsto (0, 0)).comp hytend).pow 2)
    have hE0 : E 0 = 0 := tendsto_nhds_unique
      (tendsto_const_nhds.congr' <| by
        filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht; exact (hE_const t ht).symm)
      hE_tend
    have hpos : 0 < E 0 := by
      dsimp [E]
      by_cases hx0 : (y 0).1 = 0
      · have hy0' : (y 0).2 ≠ 0 := fun h ↦ hy0 (Prod.ext hx0 h); positivity
      · positivity
    linarith
  exact ⟨⟨A₁, A₁, A₁.contDiff.contDiffAt, map_zero A₁, A₁.hasFDerivAt, hdet₁, hfwd, hbwd⟩,
    ⟨A₂, A₂, A₂.contDiff.contDiffAt, map_zero A₂, A₂.hasFDerivAt, hdet₂, hroot₂, hno_conv⟩⟩

end Witnesses

end ODE

end
