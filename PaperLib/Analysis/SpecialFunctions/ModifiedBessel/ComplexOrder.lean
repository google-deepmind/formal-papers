module

public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.SecondKind
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Bounds
import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.ImaginaryOrder
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-!
# Complex-Order Macdonald Modified Bessel Function and Weighted Series

Theory of Macdonald's modified Bessel function of the second kind `K_ν(x)` for complex order
`ν : ℂ` and real argument `x : ℝ`, together with power-weighted differentiation formulas for
`Real.besselK` and convergence and holomorphy of modified Bessel Dirichlet-type series:

1. **Complex-order Macdonald function (`Complex.besselKOrder`)**: Schläfli's hyperbolic integral
   `K_ν(x) = ∫ t in Ioi 0, exp (-x * cosh t) * cosh (ν * t)`, real-axis compatibility,
   evenness in `ν`, integrability for `0 < x`, unconditional modulus bound
   `‖K_ν(x)‖ ≤ K_{Re ν}(x)`, complex entireness in `ν` for fixed `0 < x`, and the complex-order
   Basset–Macdonald integral representation.
2. **Real power-weighted derivatives**: `d/dt (t^ν K_ν(t)) = -t^ν K_{ν - 1}(t)`, the order-`2`
   specialization `d/dt (t^2 K_2(t)) = -t^2 K_1(t)`, and the square-root chain-rule identity
   `d/dv (v K_2(a √v)) = -(a / 2) √v K_1(a √v)`.
3. **Weighted modified Bessel series**: summability of `(n + 1)^α K_ν(a (n + 1))` for `a > 0`,
   exponential vanishing as `a → +∞`, complex-order summability, and entire holomorphy of
   `s ↦ ∑' n, (n + 1)^(s - k) K_{s - k}(a (n + 1))`.

## Main declarations

* `Complex.besselKOrder`, `Complex.besselKOrder_def`, `Complex.besselKOrder_ofReal`,
  `Complex.besselKOrder_neg_left`, `Complex.integrableOn_besselKOrder_integrand`,
  `Complex.norm_besselKOrder_le`, `Complex.hasDerivAt_besselKOrder`,
  `Complex.differentiable_besselKOrder`, `Complex.differentiableAt_besselKOrder`,
  `Complex.continuous_besselKOrder`: complex-order Macdonald function, basic symmetries, modulus
  bound, and entire holomorphy in the order parameter.
* `Complex.integrableOn_bassetMacdonald_complexOrder`, `Complex.besselKOrder_eq_basset_integral`:
  complex-order Basset–Macdonald integral representation for `0 < x`.
* `Real.hasDerivAt_rpow_mul_besselK`, `Real.hasDerivAt_sq_mul_besselK_two`,
  `Real.hasDerivAt_mul_besselK_two_sqrt`: power-weighted and square-root derivative identities for
  `Real.besselK`.
* `Real.summable_rpow_mul_besselK`, `Real.tendsto_tsum_rpow_mul_besselK_atTop`,
  `Complex.summable_cpow_mul_besselKOrder`, `Complex.differentiable_tsum_cpow_mul_besselKOrder`:
  convergence, large-argument decay, and entire holomorphy of modified Bessel series.

## References

* A. J. D. Farias Junior, A. Smirnov, Herondy F. Santana Mota, E. R. Bezerra de Mello, *Vacuum
  Energy and Topological Mass in Interacting Elko and Scalar Field Theories*, arXiv:2512.08750
  (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Set MeasureTheory
open scoped Topology Real

namespace Complex

/-! ### Complex-order Macdonald function `Complex.besselKOrder` -/

/-- Macdonald's modified Bessel function of the second kind of complex order `ν : ℂ` and real
argument `x : ℝ`, defined via Schläfli's hyperbolic integral
`K_ν(x) = ∫ t in Ioi 0, exp (-x * cosh t) * cosh (ν * t)`. -/
@[pp_nodot]
def besselKOrder (ν : ℂ) (x : ℝ) : ℂ :=
  ∫ t in Ioi (0 : ℝ), (Real.exp (-x * Real.cosh t) : ℂ) * cosh (ν * (t : ℂ))

/-- Unfolds `Complex.besselKOrder` to Schläfli's hyperbolic integral on `(0, ∞)`. -/
theorem besselKOrder_def (ν : ℂ) (x : ℝ) :
    besselKOrder ν x =
      ∫ t in Ioi (0 : ℝ), (Real.exp (-x * Real.cosh t) : ℂ) * cosh (ν * (t : ℂ)) := by rfl

/-- Real-order compatibility: `Complex.besselKOrder (ν : ℂ) x = (Real.besselK ν x : ℂ)`. -/
@[simp, grind =]
theorem besselKOrder_ofReal (ν x : ℝ) : besselKOrder (ν : ℂ) x = (Real.besselK ν x : ℂ) := by
  rw [besselKOrder_def, Real.besselK_def]
  have hcongr : (fun t : ℝ ↦ (Real.exp (-x * Real.cosh t) : ℂ) * cosh ((ν : ℂ) * (t : ℂ))) =
      fun t : ℝ ↦ ((Real.exp (-x * Real.cosh t) * Real.cosh (ν * t) : ℝ) : ℂ) := by
    ext t
    rw [← ofReal_mul, ← ofReal_cosh, ← ofReal_mul]
  rw [hcongr]
  exact integral_ofReal

/-- Order symmetry: `Complex.besselKOrder (-ν) x = Complex.besselKOrder ν x`. -/
@[simp, grind =]
theorem besselKOrder_neg_left (ν : ℂ) (x : ℝ) : besselKOrder (-ν) x = besselKOrder ν x := by
  simp only [besselKOrder_def, neg_mul, cosh_neg]

private lemma norm_cosh_le_cosh_re (z : ℂ) : ‖cosh z‖ ≤ Real.cosh z.re := by
  have htwo : 2 * ‖cosh z‖ = ‖exp z + exp (-z)‖ := by
    rw [← two_cosh, norm_mul, norm_ofNat]
  have h1 : ‖exp z + exp (-z)‖ ≤ Real.exp z.re + Real.exp (-z.re) :=
    (norm_add_le _ _).trans (by rw [norm_exp, norm_exp, neg_re])
  rw [Real.cosh_eq]
  linarith

private lemma abs_sinh_re_le_norm_cosh (z : ℂ) : |Real.sinh z.re| ≤ ‖cosh z‖ := by
  have htwo : 2 * ‖cosh z‖ = ‖exp z + exp (-z)‖ := by
    rw [← two_cosh, norm_mul, norm_ofNat]
  have h : |‖exp z‖ - ‖-exp (-z)‖| ≤ ‖exp z + exp (-z)‖ := by
    simpa [sub_neg_eq_add] using abs_norm_sub_norm_le (exp z) (-exp (-z))
  rw [norm_exp, norm_neg, norm_exp, neg_re] at h
  have hsinh : 2 * |Real.sinh z.re| = |Real.exp z.re - Real.exp (-z.re)| := by
    have h2 : |(2 : ℝ)| * |Real.sinh z.re| = |2 * Real.sinh z.re| := (abs_mul 2 _).symm
    rw [abs_of_pos two_pos] at h2
    rw [h2, Real.sinh_eq]
    congr 1; ring
  linarith

private lemma norm_sinh_le_cosh_re (z : ℂ) : ‖sinh z‖ ≤ Real.cosh z.re := by
  have htwo : 2 * ‖sinh z‖ = ‖exp z - exp (-z)‖ := by
    rw [← two_sinh, norm_mul, norm_ofNat]
  have h1 : ‖exp z - exp (-z)‖ ≤ Real.exp z.re + Real.exp (-z.re) :=
    (norm_sub_le _ _).trans (by rw [norm_exp, norm_exp, neg_re])
  rw [Real.cosh_eq]
  linarith

/-- For `0 < x`, the Schläfli integrand of `Complex.besselKOrder ν x` is integrable on
`(0, ∞)`. -/
theorem integrableOn_besselKOrder_integrand (ν : ℂ) {x : ℝ} (hx : 0 < x) :
    IntegrableOn
      (fun t : ℝ ↦ (Real.exp (-x * Real.cosh t) : ℂ) * cosh (ν * (t : ℂ))) (Ioi 0) := by
  refine (Real.integrableOn_exp_neg_mul_cosh_mul_cosh ν.re hx).mono' (by fun_prop) ?_
  filter_upwards with t
  rw [norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  simpa using norm_cosh_le_cosh_re (ν * (t : ℂ))

private lemma not_integrableOn_besselKOrder_of_nonpos (ν : ℂ) {x : ℝ} (hx : x ≤ 0) :
    ¬ IntegrableOn
      (fun t : ℝ ↦ (Real.exp (-x * Real.cosh t) : ℂ) * cosh (ν * (t : ℂ))) (Ioi 0) := by
  intro hint
  by_cases hre : ν.re = 0
  · set b : ℝ := ν.im
    have hν : ν = (b : ℂ) * I := by apply Complex.ext <;> simp [hre, b]
    have himag : Real.BesselKImagIntegrable b x := by
      rw [Real.besselKImagIntegrable_def]
      refine hint.norm.mono' (by fun_prop) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), norm_mul, norm_real,
        Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      have hcosh : cosh (ν * (t : ℂ)) = (Real.cos (b * t) : ℂ) := by
        rw [hν, show (b : ℂ) * I * (t : ℂ) = ((b * t : ℝ) : ℂ) * I by push_cast; ring,
          cosh_mul_I, ← ofReal_cos]
      rw [hcosh, norm_real, Real.norm_eq_abs]
    exact Real.not_besselKImagIntegrable_of_nonpos b hx himag
  · set T : ℝ := 1 / |ν.re|
    have hT : 0 < T := by positivity
    have hsub : Ici T ⊆ Ioi (0 : ℝ) := fun t ht ↦ hT.trans_le ht
    have h1 : IntegrableOn (fun _ : ℝ ↦ Real.sinh 1) (Ici T) := by
      refine (hint.mono_set hsub).norm.mono' aestronglyMeasurable_const ?_
      filter_upwards [ae_restrict_mem measurableSet_Ici] with t (ht : T ≤ t)
      have hle : 1 ≤ |ν.re * t| := by
        rw [abs_mul, abs_of_pos (hT.trans_le ht)]
        calc 1 = |ν.re| * T := by dsimp [T]; field_simp [abs_ne_zero.mpr hre]
          _ ≤ |ν.re| * t := mul_le_mul_of_nonneg_left ht (abs_nonneg _)
      have hsinh : Real.sinh 1 ≤ |Real.sinh (ν.re * t)| := by
        have habs_sinh : |Real.sinh (ν.re * t)| = Real.sinh |ν.re * t| := by
          rcases le_or_gt 0 (ν.re * t) with h | h
          · rw [abs_of_nonneg h, abs_of_nonneg (Real.sinh_nonneg_iff.mpr h)]
          · rw [abs_of_neg h, Real.sinh_neg, abs_of_neg (Real.sinh_neg_iff.mpr h)]
        rw [habs_sinh]
        exact Real.sinh_le_sinh.mpr hle
      have hexp : 1 ≤ Real.exp (-x * Real.cosh t) :=
        Real.one_le_exp (mul_nonneg (neg_nonneg.mpr hx) (Real.cosh_pos t).le)
      have hcosh : |Real.sinh (ν.re * t)| ≤ ‖cosh (ν * (t : ℂ))‖ := by
        simpa using abs_sinh_re_le_norm_cosh (ν * (t : ℂ))
      rw [Real.norm_eq_abs, abs_of_pos (Real.sinh_pos_iff.mpr one_pos), norm_mul, norm_real,
        Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      nlinarith [Real.sinh_pos_iff.mpr one_pos]
    have hne : ‖Real.sinh 1‖ₑ ≠ 0 := by
      simp [(Real.sinh_pos_iff.mpr one_pos).ne']
    have hfin : volume (Ici T) < ⊤ :=
      ((integrableOn_const_iff (C := Real.sinh 1)).mp h1).resolve_left hne
    simp at hfin

/-- Unconditional modulus bound: `‖Complex.besselKOrder ν x‖ ≤ Real.besselK ν.re x` for all
`ν : ℂ` and `x : ℝ`. -/
theorem norm_besselKOrder_le (ν : ℂ) (x : ℝ) : ‖besselKOrder ν x‖ ≤ Real.besselK ν.re x := by
  by_cases hx : 0 < x
  · rw [besselKOrder_def, Real.besselK_def]
    refine (norm_integral_le_integral_norm _).trans ?_
    refine setIntegral_mono_on (integrableOn_besselKOrder_integrand ν hx).norm
      (Real.integrableOn_exp_neg_mul_cosh_mul_cosh ν.re hx) measurableSet_Ioi fun t _ ↦ ?_
    rw [norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    simpa using norm_cosh_le_cosh_re (ν * (t : ℂ))
  · have hxle : x ≤ 0 := le_of_not_gt hx
    have h0 : besselKOrder ν x = 0 := by
      rw [besselKOrder_def]
      exact integral_undef (not_integrableOn_besselKOrder_of_nonpos ν hxle)
    have hr0 : Real.besselK ν.re x = 0 := by
      rw [Real.besselK_def]
      exact integral_undef (Real.not_integrableOn_exp_neg_mul_cosh_mul_cosh_of_nonpos ν.re hxle)
    simp [h0, hr0]

private lemma exp_le_two_mul_cosh_real (u : ℝ) : Real.exp u ≤ 2 * Real.cosh u := by
  rw [Real.cosh_eq]
  linarith [Real.exp_pos (-u)]

private lemma cosh_re_le_exp_abs_real (u : ℝ) : Real.cosh u ≤ Real.exp |u| := by
  rw [Real.cosh_eq]
  rcases le_or_gt 0 u with hu | hu
  · rw [abs_of_nonneg hu]
    linarith [Real.exp_le_exp.mpr (by linarith : -u ≤ u)]
  · rw [abs_of_neg hu]
    linarith [Real.exp_le_exp.mpr (by linarith : u ≤ -u)]

/-- Parametric differentiation of `ν ↦ Complex.besselKOrder ν x` with respect to the complex
order `ν` for fixed `0 < x`. -/
theorem hasDerivAt_besselKOrder (ν : ℂ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun μ : ℂ ↦ besselKOrder μ x)
      (∫ t in Ioi (0 : ℝ),
        (Real.exp (-x * Real.cosh t) : ℂ) * ((t : ℂ) * sinh (ν * (t : ℂ)))) ν := by
  let F : ℂ → ℝ → ℂ := fun μ t ↦ (Real.exp (-x * Real.cosh t) : ℂ) * cosh (μ * (t : ℂ))
  let F' : ℂ → ℝ → ℂ :=
    fun μ t ↦ (Real.exp (-x * Real.cosh t) : ℂ) * ((t : ℂ) * sinh (μ * (t : ℂ)))
  let bound : ℝ → ℝ := fun t ↦ 2 * (Real.exp (-x * Real.cosh t) * Real.cosh ((‖ν‖ + 2) * t))
  have hb_int : IntegrableOn bound (Ioi 0) :=
    (Real.integrableOn_exp_neg_mul_cosh_mul_cosh (‖ν‖ + 2) hx).const_mul 2
  have hK : (fun μ : ℂ ↦ besselKOrder μ x) = fun μ : ℂ ↦ ∫ t in Ioi (0 : ℝ), F μ t :=
    funext fun μ ↦ besselKOrder_def μ x
  rw [hK]
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ioi (0 : ℝ))) (s := Metric.ball ν 1) (F := F) (F' := F')
    (bound := bound)
    (Metric.ball_mem_nhds ν one_pos)
    (Eventually.of_forall fun μ ↦ (by fun_prop : Continuous (F μ)).aestronglyMeasurable)
    (integrableOn_besselKOrder_integrand ν hx)
    (by fun_prop : Continuous (F' ν)).aestronglyMeasurable
    ?_ hb_int ?_).2
  · refine ae_restrict_of_forall_mem measurableSet_Ioi fun t (ht : 0 < t) μ hμ ↦ ?_
    have hμ_le : |μ.re| ≤ ‖ν‖ + 1 := by
      have hdist : ‖μ - ν‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hμ
      calc |μ.re| ≤ ‖μ‖ := abs_re_le_norm μ
        _ = ‖(μ - ν) + ν‖ := by ring_nf
        _ ≤ ‖μ - ν‖ + ‖ν‖ := norm_add_le _ _
        _ ≤ ‖ν‖ + 1 := by linarith
    dsimp only [F', bound]
    rw [norm_mul, norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
      norm_real, Real.norm_eq_abs, abs_of_pos ht]
    have hsinh : ‖sinh (μ * (t : ℂ))‖ ≤ Real.exp ((‖ν‖ + 1) * t) := by
      calc ‖sinh (μ * (t : ℂ))‖ ≤ Real.cosh (μ * (t : ℂ)).re := norm_sinh_le_cosh_re _
        _ = Real.cosh (μ.re * t) := by simp
        _ ≤ Real.exp |μ.re * t| := cosh_re_le_exp_abs_real _
        _ = Real.exp (|μ.re| * t) := by rw [abs_mul, abs_of_pos ht]
        _ ≤ Real.exp ((‖ν‖ + 1) * t) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hμ_le ht.le)
    have ht_exp : t ≤ Real.exp t := by linarith [Real.add_one_le_exp t]
    have hprod : t * ‖sinh (μ * (t : ℂ))‖ ≤ 2 * Real.cosh ((‖ν‖ + 2) * t) := by
      calc t * ‖sinh (μ * (t : ℂ))‖ ≤ Real.exp t * Real.exp ((‖ν‖ + 1) * t) :=
            mul_le_mul ht_exp hsinh (norm_nonneg _) (Real.exp_pos t).le
        _ = Real.exp ((‖ν‖ + 2) * t) := by rw [← Real.exp_add]; congr 1; ring
        _ ≤ 2 * Real.cosh ((‖ν‖ + 2) * t) := exp_le_two_mul_cosh_real _
    calc Real.exp (-x * Real.cosh t) * (t * ‖sinh (μ * (t : ℂ))‖)
        ≤ Real.exp (-x * Real.cosh t) * (2 * Real.cosh ((‖ν‖ + 2) * t)) :=
          mul_le_mul_of_nonneg_left hprod (Real.exp_pos _).le
      _ = 2 * (Real.exp (-x * Real.cosh t) * Real.cosh ((‖ν‖ + 2) * t)) := by ring
  · refine Eventually.of_forall fun t μ _ ↦ ?_
    dsimp only [F, F']
    have hlin : HasDerivAt (fun y : ℂ ↦ y * (t : ℂ)) (t : ℂ) μ := by
      simpa using (hasDerivAt_id' μ).mul_const (t : ℂ)
    have hc0 := (hasDerivAt_cosh (μ * (t : ℂ))).comp μ hlin
    exact (hc0.const_mul (Real.exp (-x * Real.cosh t) : ℂ)).congr_deriv (by ring)

/-- For `0 < x`, `ν ↦ Complex.besselKOrder ν x` is complex-differentiable at every `ν : ℂ`. -/
@[fun_prop]
theorem differentiableAt_besselKOrder (ν : ℂ) {x : ℝ} (hx : 0 < x) :
    DifferentiableAt ℂ (fun μ : ℂ ↦ besselKOrder μ x) ν :=
  (hasDerivAt_besselKOrder ν hx).differentiableAt

/-- For `0 < x`, `ν ↦ Complex.besselKOrder ν x` is entire (complex-differentiable on `ℂ`). -/
@[fun_prop]
theorem differentiable_besselKOrder {x : ℝ} (hx : 0 < x) :
    Differentiable ℂ (fun ν : ℂ ↦ besselKOrder ν x) :=
  fun ν ↦ differentiableAt_besselKOrder ν hx

/-- For `0 < x`, `ν ↦ Complex.besselKOrder ν x` is continuous on `ℂ`. -/
@[fun_prop]
theorem continuous_besselKOrder {x : ℝ} (hx : 0 < x) :
    Continuous (fun ν : ℂ ↦ besselKOrder ν x) :=
  (differentiable_besselKOrder hx).continuous

private lemma integrable_cexp_neg_cosh_add_mul (ν : ℂ) {x : ℝ} (hx : 0 < x) :
    Integrable (fun t : ℝ ↦ (Real.exp (-x * Real.cosh t) : ℂ) * exp (ν * (t : ℂ))) := by
  have hIoi : IntegrableOn (fun t : ℝ ↦ Real.exp (-x * Real.cosh t) * Real.cosh (ν.re * t))
      (Ioi 0) :=
    Real.integrableOn_exp_neg_mul_cosh_mul_cosh ν.re hx
  have hIci : IntegrableOn (fun t : ℝ ↦ Real.exp (-x * Real.cosh t) * Real.cosh (ν.re * t))
      (Ici 0) :=
    hIoi.congr_set_ae Ioi_ae_eq_Ici.symm
  have hIic : IntegrableOn (fun t : ℝ ↦ Real.exp (-x * Real.cosh t) * Real.cosh (ν.re * t))
      (Iic 0) := by
    rw [← Measure.map_neg_eq_self (volume : Measure ℝ), ← Homeomorph.coe_neg,
      (Homeomorph.neg ℝ).measurableEmbedding.integrableOn_map_iff]
    have hpre : (Homeomorph.neg ℝ) ⁻¹' Iic (0 : ℝ) = Ici (0 : ℝ) := by
      ext t; simp
    rw [hpre]
    refine hIci.congr_fun (fun t _ ↦ ?_) measurableSet_Ici
    simp [Real.cosh_neg]
  have hdom : Integrable (fun t : ℝ ↦
      2 * (Real.exp (-x * Real.cosh t) * Real.cosh (ν.re * t))) := by
    rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
    exact (hIic.union hIoi).const_mul 2
  refine hdom.mono' (by fun_prop) ?_
  refine Eventually.of_forall fun t ↦ ?_
  rw [norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), norm_exp]
  have hre : (ν * (t : ℂ)).re = ν.re * t := by simp
  rw [hre]
  calc Real.exp (-x * Real.cosh t) * Real.exp (ν.re * t)
      ≤ Real.exp (-x * Real.cosh t) * (2 * Real.cosh (ν.re * t)) :=
        mul_le_mul_of_nonneg_left (exp_le_two_mul_cosh_real _) (Real.exp_pos _).le
    _ = 2 * (Real.exp (-x * Real.cosh t) * Real.cosh (ν.re * t)) := by ring

private lemma basset_subst_integrand (ν : ℂ) (x t : ℝ) :
    |Real.exp t| • (((Real.exp t : ℝ) : ℂ) ^ (ν - 1) *
        exp (-(x / 2 : ℂ) * (((Real.exp t : ℝ) : ℂ) + ((Real.exp t : ℝ) : ℂ)⁻¹))) =
      (Real.exp (-x * Real.cosh t) : ℂ) * exp (ν * (t : ℂ)) := by
  have hcpow : ((Real.exp t : ℝ) : ℂ) ^ (ν - 1) = exp ((ν - 1) * (t : ℂ)) := by
    rw [cpow_def_of_ne_zero (ofReal_ne_zero.mpr (Real.exp_pos t).ne'),
      ← ofReal_log (Real.exp_pos t).le, Real.log_exp, mul_comm]
  have hexp_eq : -(x / 2 : ℂ) * (((Real.exp t : ℝ) : ℂ) + ((Real.exp t : ℝ) : ℂ)⁻¹) =
      ((-x * Real.cosh t : ℝ) : ℂ) := by
    rw [ofReal_exp, ← exp_neg, ← two_cosh, ← ofReal_cosh]
    push_cast; ring
  rw [real_smul, abs_of_pos (Real.exp_pos t), hcpow, hexp_eq]
  rw [ofReal_exp t, ofReal_exp (-x * Real.cosh t)]
  rw [← mul_assoc, ← exp_add, ← exp_add, ← exp_add]
  congr 1; push_cast; ring

/-- Integrability of the complex-order Basset–Macdonald integrand
`u ↦ u ^ (ν - 1) * exp (-(x / 2) * (u + u⁻¹))` on `(0, ∞)` for `0 < x`. -/
theorem integrableOn_bassetMacdonald_complexOrder (ν : ℂ) {x : ℝ} (hx : 0 < x) :
    IntegrableOn
      (fun u : ℝ ↦ (u : ℂ) ^ (ν - 1) * exp (-(x / 2 : ℂ) * ((u : ℂ) + (u : ℂ)⁻¹)))
      (Ioi 0) := by
  have himg : Real.exp '' (univ : Set ℝ) = Ioi (0 : ℝ) := by rw [image_univ, Real.range_exp]
  rw [← himg, integrableOn_image_iff_integrableOn_abs_deriv_smul MeasurableSet.univ
    (fun t _ ↦ (Real.hasDerivAt_exp t).hasDerivWithinAt) Real.exp_injective.injOn]
  refine (integrableOn_univ.mpr (integrable_cexp_neg_cosh_add_mul ν hx)).congr_fun
    (fun t _ ↦ (basset_subst_integrand ν x t).symm) MeasurableSet.univ

private lemma integral_univ_eq_two_mul_besselKOrder (ν : ℂ) {x : ℝ} (hx : 0 < x) :
    ∫ t : ℝ, (Real.exp (-x * Real.cosh t) : ℂ) * exp (ν * (t : ℂ)) = 2 * besselKOrder ν x := by
  have hf := integrable_cexp_neg_cosh_add_mul ν hx
  have hf_neg := integrable_cexp_neg_cosh_add_mul (-ν) hx
  have hneg : (∫ t : ℝ, (Real.exp (-x * Real.cosh t) : ℂ) * exp ((-ν) * (t : ℂ))) =
      ∫ t : ℝ, (Real.exp (-x * Real.cosh t) : ℂ) * exp (ν * (t : ℂ)) := by
    conv_rhs => rw [← Measure.map_neg_eq_self (volume : Measure ℝ)]
    rw [integral_map measurable_neg.aemeasurable (by fun_prop)]
    refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
    dsimp only
    rw [Real.cosh_neg, ofReal_neg, mul_neg, ← neg_mul]
  have hadd : (∫ t : ℝ, (Real.exp (-x * Real.cosh t) : ℂ) * exp (ν * (t : ℂ))) +
        (∫ t : ℝ, (Real.exp (-x * Real.cosh t) : ℂ) * exp ((-ν) * (t : ℂ))) =
      2 * ∫ t : ℝ, (Real.exp (-x * Real.cosh t) : ℂ) * cosh (ν * (t : ℂ)) := by
    rw [← integral_add hf hf_neg, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
    dsimp only
    rw [show (-ν) * (t : ℂ) = -(ν * (t : ℂ)) by ring, ← mul_add, ← two_cosh]; ring
  have heven : (∫ t : ℝ, (Real.exp (-x * Real.cosh t) : ℂ) * cosh (ν * (t : ℂ))) =
      2 * besselKOrder ν x := by
    let g : ℝ → ℂ := fun t ↦ (Real.exp (-x * Real.cosh t) : ℂ) * cosh (ν * (t : ℂ))
    have hg : Integrable g := by
      refine ((hf.add hf_neg).div_const 2).congr (Eventually.of_forall fun t ↦ ?_)
      simp only [g, Pi.add_apply, neg_mul, ← mul_add, ← two_cosh]
      ring
    have hdisj : Disjoint (Iic (0 : ℝ)) (Ioi (0 : ℝ)) :=
      Set.disjoint_left.mpr fun t ht1 ht2 ↦ not_lt_of_ge ht1 ht2
    have hsplit : (∫ t : ℝ, g t) =
        (∫ t in Iic (0 : ℝ), g t) + (∫ t in Ioi (0 : ℝ), g t) := by
      rw [← setIntegral_univ, ← Iic_union_Ioi (a := (0 : ℝ)),
        setIntegral_union hdisj measurableSet_Ioi hg.integrableOn hg.integrableOn]
    have hIic : (∫ t in Iic (0 : ℝ), g t) = ∫ t in Ioi (0 : ℝ), g t := by
      have him : Neg.neg '' Ici (0 : ℝ) = Iic (0 : ℝ) := by
        ext y; simp only [mem_image, mem_Ici, mem_Iic]
        exact ⟨fun ⟨t, ht, hty⟩ ↦ by linarith, fun hy ↦ ⟨-y, by linarith, neg_neg y⟩⟩
      rw [← him, integral_image_eq_integral_abs_deriv_smul measurableSet_Ici
        (fun t _ ↦ (hasDerivAt_neg t).hasDerivWithinAt) neg_injective.injOn]
      rw [← setIntegral_congr_set Ioi_ae_eq_Ici]
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
      simp only [g, abs_neg, abs_one, one_smul, Real.cosh_neg, ofReal_neg, mul_neg, cosh_neg]
    rw [hsplit, hIic]
    dsimp only [g]
    rw [← besselKOrder_def]; ring
  rw [hneg] at hadd
  linear_combination (hadd + 2 * heven) / 2

/-- **Complex-order Basset–Macdonald integral representation**: for `ν : ℂ` and `0 < x`,
`K_ν(x) = (1 / 2) * ∫ u in Ioi 0, u ^ (ν - 1) * exp (-(x / 2) * (u + u⁻¹))`. -/
theorem besselKOrder_eq_basset_integral (ν : ℂ) {x : ℝ} (hx : 0 < x) :
    besselKOrder ν x = (1 / 2 : ℂ) *
      ∫ u in Ioi (0 : ℝ), (u : ℂ) ^ (ν - 1) * exp (-(x / 2 : ℂ) * ((u : ℂ) + (u : ℂ)⁻¹)) := by
  have himg : Real.exp '' (univ : Set ℝ) = Ioi (0 : ℝ) := by rw [image_univ, Real.range_exp]
  rw [← himg, integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ
    (fun t _ ↦ (Real.hasDerivAt_exp t).hasDerivWithinAt) Real.exp_injective.injOn]
  have hcongr : ∫ t in (univ : Set ℝ),
        |Real.exp t| • (((Real.exp t : ℝ) : ℂ) ^ (ν - 1) *
          exp (-(x / 2 : ℂ) * (((Real.exp t : ℝ) : ℂ) + ((Real.exp t : ℝ) : ℂ)⁻¹))) =
      ∫ t : ℝ, (Real.exp (-x * Real.cosh t) : ℂ) * exp (ν * (t : ℂ)) := by
    rw [setIntegral_univ]
    exact integral_congr_ae (Eventually.of_forall fun t ↦ basset_subst_integrand ν x t)
  rw [hcongr, integral_univ_eq_two_mul_besselKOrder ν hx]
  ring

end Complex

namespace Real

/-! ### Power-weighted derivative identities and series convergence for `Real.besselK` -/

/-- Power-weighted derivative formula `d/dt (t^ν K_ν(t)) = -t^ν K_{ν - 1}(t)` for `0 < x`. -/
theorem hasDerivAt_rpow_mul_besselK (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t : ℝ ↦ t ^ ν * besselK ν t) (-(x ^ ν) * besselK (ν - 1) x) x := by
  have hrpow : HasDerivAt (fun t : ℝ ↦ t ^ ν) (ν * x ^ (ν - 1)) x := by
    simpa using (hasDerivAt_id' x).rpow_const (Or.inl hx.ne')
  have hK : HasDerivAt (besselK ν) (-ν / x * besselK ν x - besselK (ν - 1) x) x := by
    refine (hasDerivAt_besselK ν hx).congr_deriv ?_
    linear_combination -(besselK_add_one_sub_besselK_sub_one ν hx) / 2
  refine (hrpow.mul hK).congr_deriv ?_
  have hsub : x ^ (ν - 1) = x ^ ν / x := by
    rw [rpow_sub hx, rpow_one]
  rw [hsub]
  field_simp [hx.ne']
  ring

/-- Order-`2` specialization: `d/dt (t^2 K_2(t)) = -t^2 K_1(t)` for `0 < x`. -/
theorem hasDerivAt_sq_mul_besselK_two {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t : ℝ ↦ t ^ 2 * besselK 2 t) (-(x ^ 2) * besselK 1 x) x := by
  have h := hasDerivAt_rpow_mul_besselK 2 hx
  simpa [rpow_two, show (2 : ℝ) - 1 = 1 by norm_num] using h

/-- Square-root chain rule for `v ↦ v * besselK 2 (a * √v)`: for `0 < a` and `0 < u`,
`d/dv (v * K_2(a √v)) = -(a / 2) * √u * K_1(a √v)`. -/
theorem hasDerivAt_mul_besselK_two_sqrt {a u : ℝ} (ha : 0 < a) (hu : 0 < u) :
    HasDerivAt (fun v : ℝ ↦ v * besselK 2 (a * √v))
      (-(a / 2) * √u * besselK 1 (a * √u)) u := by
  have harg : HasDerivAt (fun v : ℝ ↦ a * √v) (a * (1 / (2 * √u))) u :=
    (hasDerivAt_sqrt hu.ne').const_mul a
  have hcomp := (hasDerivAt_sq_mul_besselK_two (mul_pos ha (sqrt_pos.mpr hu))).comp u harg
  have hscaled := hcomp.const_mul (a ^ 2)⁻¹
  have hev : (fun v : ℝ ↦ v * besselK 2 (a * √v)) =ᶠ[𝓝 u]
      fun v : ℝ ↦ (a ^ 2)⁻¹ * ((fun t : ℝ ↦ t ^ 2 * besselK 2 t) ∘ fun v : ℝ ↦ a * √v) v := by
    filter_upwards [eventually_gt_nhds hu] with v hv
    dsimp only [Function.comp_apply]
    rw [mul_pow, sq_sqrt hv.le]
    field_simp [ha.ne']
  refine (hscaled.congr_of_eventuallyEq hev).congr_deriv ?_
  field_simp [ha.ne', (sqrt_pos.mpr hu).ne']

private lemma summable_rpow_mul_exp_neg (α : ℝ) {c : ℝ} (hc : 0 < c) :
    Summable (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ α * exp (-c * (n + 1 : ℕ))) := by
  set m : ℕ := Nat.ceil (max α 0)
  have hm : α ≤ (m : ℝ) := (le_max_left α 0).trans (Nat.le_ceil _)
  set r : ℝ := exp (-(c / 2))
  have hr0 : 0 ≤ r := (exp_pos _).le
  have hr1 : r < 1 := exp_lt_one_iff.mpr (by linarith)
  have hgeom : Summable (fun n : ℕ ↦ ((m.factorial : ℝ) / (c / 2) ^ m) * r ^ (n + 1)) :=
    ((summable_geometric_of_lt_one hr0 hr1).comp_injective Nat.succ_injective).mul_left _
  refine hgeom.of_nonneg_of_le (fun n ↦ by positivity) fun n ↦ ?_
  have hn1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
  have hrpow : ((n + 1 : ℕ) : ℝ) ^ α ≤ ((n + 1 : ℕ) : ℝ) ^ m := by
    simpa [rpow_natCast] using rpow_le_rpow_of_exponent_le hn1 hm
  have hpow : ((c / 2) * ((n + 1 : ℕ) : ℝ)) ^ m / (m.factorial : ℝ) ≤
      exp ((c / 2) * ((n + 1 : ℕ) : ℝ)) :=
    pow_div_factorial_le_exp _ (by positivity) m
  have hpow_le : ((n + 1 : ℕ) : ℝ) ^ m ≤
      ((m.factorial : ℝ) / (c / 2) ^ m) * exp ((c / 2) * ((n + 1 : ℕ) : ℝ)) := by
    rw [mul_pow] at hpow
    have hfac : (0 : ℝ) < m.factorial := by exact_mod_cast Nat.factorial_pos m
    have hc2 : (0 : ℝ) < (c / 2) ^ m := by positivity
    rw [div_le_iff₀ hfac] at hpow
    rw [div_mul_eq_mul_div, le_div_iff₀ hc2]
    nlinarith
  have hexp_eq : exp ((c / 2) * ((n + 1 : ℕ) : ℝ)) * exp (-c * ((n + 1 : ℕ) : ℝ)) =
      r ^ (n + 1) := by
    dsimp [r]
    rw [← exp_natCast_mul, ← exp_add]
    congr 1
    push_cast; ring
  calc ((n + 1 : ℕ) : ℝ) ^ α * exp (-c * (n + 1 : ℕ))
      ≤ ((n + 1 : ℕ) : ℝ) ^ m * exp (-c * (n + 1 : ℕ)) :=
        mul_le_mul_of_nonneg_right hrpow (exp_pos _).le
    _ ≤ (((m.factorial : ℝ) / (c / 2) ^ m) * exp ((c / 2) * (n + 1 : ℕ))) *
          exp (-c * (n + 1 : ℕ)) :=
        mul_le_mul_of_nonneg_right hpow_le (exp_pos _).le
    _ = ((m.factorial : ℝ) / (c / 2) ^ m) * r ^ (n + 1) := by
        rw [mul_assoc, hexp_eq]

/-- Summability of power-weighted modified Bessel series: for all `α, ν : ℝ` and `0 < a`,
`n ↦ (n + 1)^α * besselK ν (a * (n + 1))` is summable. -/
theorem summable_rpow_mul_besselK (α ν : ℝ) {a : ℝ} (ha : 0 < a) :
    Summable (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ α * besselK ν (a * (n + 1 : ℕ))) := by
  set C : ℝ := √(2 * π / a) * exp (ν ^ 2 / (2 * a))
  refine ((summable_rpow_mul_exp_neg α ha).mul_left C).of_nonneg_of_le
    (fun n ↦ mul_nonneg (by positivity) (besselK_pos ν (by positivity)).le) fun n ↦ ?_
  have hn1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
  have hK := besselK_le_sqrt_two_mul_pi_div_mul_exp ν (x := a * (n + 1 : ℕ)) (by positivity)
  have hsqrt : √(2 * π / (a * (n + 1 : ℕ))) ≤ √(2 * π / a) := by
    refine sqrt_le_sqrt ?_
    exact div_le_div_of_nonneg_left (by positivity) ha (le_mul_of_one_le_right ha.le hn1)
  have hexp : exp (-(a * (n + 1 : ℕ)) + ν ^ 2 / (2 * (a * (n + 1 : ℕ)))) ≤
      exp (ν ^ 2 / (2 * a)) * exp (-a * (n + 1 : ℕ)) := by
    rw [← exp_add]
    refine exp_le_exp.mpr ?_
    have hdiv : ν ^ 2 / (2 * (a * (n + 1 : ℕ))) ≤ ν ^ 2 / (2 * a) :=
      div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
        (mul_le_mul_of_nonneg_left (le_mul_of_one_le_right ha.le hn1) zero_le_two)
    linarith
  have hprod : besselK ν (a * (n + 1 : ℕ)) ≤ C * exp (-a * (n + 1 : ℕ)) := by
    calc besselK ν (a * (n + 1 : ℕ))
        ≤ √(2 * π / (a * (n + 1 : ℕ))) *
            exp (-(a * (n + 1 : ℕ)) + ν ^ 2 / (2 * (a * (n + 1 : ℕ)))) := hK
      _ ≤ √(2 * π / a) * (exp (ν ^ 2 / (2 * a)) * exp (-a * (n + 1 : ℕ))) :=
          mul_le_mul hsqrt hexp (exp_pos _).le (sqrt_nonneg _)
      _ = C * exp (-a * (n + 1 : ℕ)) := by dsimp [C]; ring
  calc ((n + 1 : ℕ) : ℝ) ^ α * besselK ν (a * (n + 1 : ℕ))
      ≤ ((n + 1 : ℕ) : ℝ) ^ α * (C * exp (-a * (n + 1 : ℕ))) :=
        mul_le_mul_of_nonneg_left hprod (by positivity)
    _ = C * (((n + 1 : ℕ) : ℝ) ^ α * exp (-a * (n + 1 : ℕ))) := by ring

/-- Large-argument exponential vanishing of power-weighted modified Bessel series:
`∑' n, (n + 1)^α * besselK ν (x * (n + 1)) → 0` as `x → +∞`. -/
theorem tendsto_tsum_rpow_mul_besselK_atTop (α ν : ℝ) :
    Tendsto (fun x : ℝ ↦ ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ α * besselK ν (x * (n + 1 : ℕ)))
      atTop (𝓝 0) := by
  let c : ℕ → ℝ := fun n ↦ ((n + 1 : ℕ) : ℝ) ^ α * exp (-1 * (n + 1 : ℕ))
  have hc_sum : Summable c := summable_rpow_mul_exp_neg α one_pos
  set M : ℝ := √(2 * π) * exp (ν ^ 2 / 2) * exp 1 * ∑' n : ℕ, c n
  have hlim : Tendsto (fun x : ℝ ↦ M * exp (-x)) atTop (𝓝 0) := by
    simpa using (tendsto_exp_neg_atTop_nhds_zero.const_mul M)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    exact tsum_nonneg fun n ↦ mul_nonneg (by positivity) (besselK_pos ν (by positivity)).le
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    have hx0 : 0 < x := lt_of_lt_of_le one_pos hx
    have hterm : ∀ n : ℕ, ((n + 1 : ℕ) : ℝ) ^ α * besselK ν (x * (n + 1 : ℕ)) ≤
        (√(2 * π) * exp (ν ^ 2 / 2) * exp 1 * exp (-x)) * c n := by
      intro n
      have hn1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
      have hxn : 1 ≤ x * ((n + 1 : ℕ) : ℝ) := one_le_mul_of_one_le_of_one_le hx hn1
      have hK := besselK_le_sqrt_two_mul_pi_div_mul_exp ν (x := x * (n + 1 : ℕ)) (by positivity)
      have hsqrt : √(2 * π / (x * (n + 1 : ℕ))) ≤ √(2 * π) :=
        sqrt_le_sqrt (div_le_self (by positivity) hxn)
      have hexp_le : -(x * ((n + 1 : ℕ) : ℝ)) + ν ^ 2 / (2 * (x * ((n + 1 : ℕ) : ℝ))) ≤
          -x + 1 - ((n + 1 : ℕ) : ℝ) + ν ^ 2 / 2 := by
        have hdiv : ν ^ 2 / (2 * (x * ((n + 1 : ℕ) : ℝ))) ≤ ν ^ 2 / 2 :=
          div_le_div_of_nonneg_left (sq_nonneg _) zero_lt_two (by linarith)
        have hlin : x + ((n + 1 : ℕ) : ℝ) - 1 ≤ x * ((n + 1 : ℕ) : ℝ) := by
          nlinarith [hx, hn1]
        linarith
      have hexp : exp (-(x * (n + 1 : ℕ)) + ν ^ 2 / (2 * (x * (n + 1 : ℕ)))) ≤
          exp (ν ^ 2 / 2) * exp 1 * exp (-x) * exp (-1 * (n + 1 : ℕ)) := by
        rw [← exp_add, ← exp_add, ← exp_add]
        exact exp_le_exp.mpr (by linarith)
      calc ((n + 1 : ℕ) : ℝ) ^ α * besselK ν (x * (n + 1 : ℕ))
          ≤ ((n + 1 : ℕ) : ℝ) ^ α * (√(2 * π) *
              (exp (ν ^ 2 / 2) * exp 1 * exp (-x) * exp (-1 * (n + 1 : ℕ)))) :=
            mul_le_mul_of_nonneg_left
              (hK.trans (mul_le_mul hsqrt hexp (exp_pos _).le (sqrt_nonneg _))) (by positivity)
        _ = (√(2 * π) * exp (ν ^ 2 / 2) * exp 1 * exp (-x)) * c n := by dsimp [c]; ring
    calc ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ α * besselK ν (x * (n + 1 : ℕ))
        ≤ ∑' n : ℕ, (√(2 * π) * exp (ν ^ 2 / 2) * exp 1 * exp (-x)) * c n :=
          (summable_rpow_mul_besselK α ν hx0).tsum_le_tsum hterm (hc_sum.mul_left _)
      _ = M * exp (-x) := by rw [tsum_mul_left]; dsimp [M]; ring

end Real

namespace Complex

/-! ### Complex-order modified Bessel series and entire holomorphy -/

/-- Summability of complex-order power-weighted modified Bessel series: for all `α, ν : ℂ` and
`0 < a`, `n ↦ (n + 1)^α * Complex.besselKOrder ν (a * (n + 1))` is summable. -/
theorem summable_cpow_mul_besselKOrder (α ν : ℂ) {a : ℝ} (ha : 0 < a) :
    Summable (fun n : ℕ ↦ ((n + 1 : ℕ) : ℂ) ^ α * besselKOrder ν (a * (n + 1 : ℕ))) := by
  refine ((Real.summable_rpow_mul_besselK α.re ν.re ha).of_norm_bounded fun n ↦ ?_)
  rw [norm_mul, show ((n + 1 : ℕ) : ℂ) = (((n + 1 : ℕ) : ℝ) : ℂ) by push_cast; rfl,
    norm_cpow_eq_rpow_re_of_pos (by positivity)]
  exact mul_le_mul_of_nonneg_left (norm_besselKOrder_le ν _) (by positivity)

/-- Entire holomorphy of modified Bessel Dirichlet-type series: for `0 < a` and `k : ℝ`,
`s ↦ ∑' n, (n + 1)^(s - k) * Complex.besselKOrder (s - k) (a * (n + 1))` is complex-differentiable
on `ℂ`. -/
theorem differentiable_tsum_cpow_mul_besselKOrder {a : ℝ} (ha : 0 < a) (k : ℝ) :
    Differentiable ℂ (fun s : ℂ ↦
      ∑' n : ℕ, ((n + 1 : ℕ) : ℂ) ^ (s - k) * besselKOrder (s - k) (a * (n + 1 : ℕ))) := by
  intro s₀
  set R : ℝ := ‖s₀‖ + 1
  have hR : 0 < R := by positivity
  let F : ℕ → ℂ → ℂ := fun n w ↦
    ((n + 1 : ℕ) : ℂ) ^ (w - k) * besselKOrder (w - k) (a * (n + 1 : ℕ))
  let u : ℕ → ℝ := fun n ↦ ((n + 1 : ℕ) : ℝ) ^ (R - k) * Real.besselK (R + |k|) (a * (n + 1 : ℕ))
  have hu : Summable u := Real.summable_rpow_mul_besselK (R - k) (R + |k|) ha
  have hF_diff : ∀ n : ℕ, DifferentiableOn ℂ (F n) (Metric.ball 0 R) := by
    intro n
    refine Differentiable.differentiableOn ?_
    have hpow : Differentiable ℂ (fun w : ℂ ↦ ((n + 1 : ℕ) : ℂ) ^ (w - k)) := by
      intro w
      have hne : ((n + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
      exact ((differentiableAt_id.sub_const (k : ℂ)).const_cpow (Or.inl hne))
    have hK : Differentiable ℂ (fun w : ℂ ↦ besselKOrder (w - k) (a * (n + 1 : ℕ))) :=
      (differentiable_besselKOrder (by positivity)).comp (differentiable_id.sub_const (k : ℂ))
    exact hpow.mul hK
  have hF_le : ∀ (n : ℕ) (w : ℂ), w ∈ Metric.ball 0 R → ‖F n w‖ ≤ u n := by
    intro n w hw
    have hw_norm : ‖w‖ < R := by simpa [Metric.mem_ball] using hw
    have hw_re : w.re ≤ R := (le_abs_self w.re).trans ((abs_re_le_norm w).trans hw_norm.le)
    have hre_abs : |(w - (k : ℂ)).re| ≤ R + |k| := by
      rw [sub_re, ofReal_re]
      calc |w.re - k| ≤ |w.re| + |k| := abs_sub _ _
        _ ≤ ‖w‖ + |k| := add_le_add (abs_re_le_norm w) le_rfl
        _ ≤ R + |k| := add_le_add hw_norm.le le_rfl
    have hn1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
    have hpow_le : ((n + 1 : ℕ) : ℝ) ^ (w.re - k) ≤ ((n + 1 : ℕ) : ℝ) ^ (R - k) :=
      Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
    have hK_le : Real.besselK (w - (k : ℂ)).re (a * (n + 1 : ℕ)) ≤
        Real.besselK (R + |k|) (a * (n + 1 : ℕ)) := by
      have habs_eq : Real.besselK (w - (k : ℂ)).re (a * (n + 1 : ℕ)) =
          Real.besselK |(w - (k : ℂ)).re| (a * (n + 1 : ℕ)) := by
        rcases le_or_gt 0 (w - (k : ℂ)).re with h | h
        · rw [abs_of_nonneg h]
        · rw [abs_of_neg h, Real.besselK_neg_left]
      rw [habs_eq]
      exact Real.besselK_mono_left (by positivity) (abs_nonneg _) hre_abs
    dsimp only [F, u]
    rw [norm_mul, show ((n + 1 : ℕ) : ℂ) = (((n + 1 : ℕ) : ℝ) : ℂ) by push_cast; rfl,
      norm_cpow_eq_rpow_re_of_pos (by positivity), sub_re, ofReal_re]
    exact mul_le_mul hpow_le ((norm_besselKOrder_le _ _).trans hK_le)
      (norm_nonneg _) (by positivity)
  have hdiffOn := differentiableOn_tsum_of_summable_norm hu hF_diff Metric.isOpen_ball hF_le
  have hs₀ : s₀ ∈ Metric.ball (0 : ℂ) R := by
    rw [Metric.mem_ball, dist_zero_right]
    dsimp [R]; linarith
  exact hdiffOn.differentiableAt (Metric.isOpen_ball.mem_nhds hs₀)

end Complex

end
