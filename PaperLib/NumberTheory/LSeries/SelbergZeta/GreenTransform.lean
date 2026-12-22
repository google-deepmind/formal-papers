module

public import PaperLib.NumberTheory.LSeries.SelbergZeta.GreenKernel

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Complex.UpperHalfPlane.Displacement

/-!
# Horocyclic Transform, Localization, and Hyperbolic Orbital Integrals of `greenKernel`

This module derives the exact horocyclic integral, total mass, horocyclic (Fourier–Mellin)
transform, approximate-identity localization, and hyperbolic orbital integral of the free
hyperbolic Green's function `greenKernel` defined in `GreenKernel.lean`.

## Main results

Inside `namespace PaperLib.NumberTheory.SelbergZeta`:

- `lintegral_greenKernel_horocycle`, `integrable_greenKernel_horocycle`,
  `integral_greenKernel_horocycle`: exact horocyclic integral
  `∫ x : ℝ, G_s(d(I, x + iy)) = √y · exp(-(s - 1/2)|log y|) / (2s - 1)`.
- `integral_greenKernel_dist`: total mass `∫ w : ℍ, G_s(d(z, w)) = (s (s - 1))⁻¹`.
- `integrable_greenKernel_dist_mul_im_rpow`, `integral_greenKernel_horocyclicTransform`:
  exact horocyclic transform
  `∫ w : ℍ, G_s(d(I, w)) (Im w)^{1/2 + it} = (t² + (s - 1/2)²)⁻¹`.
- `tendsto_integral_greenKernel_outside_ball`: approximate-identity localization as `s → ∞`.
- `hyperbolicStrip`, `integral_greenKernel_hyperbolicOrbital`,
  `integral_greenDiff_hyperbolicOrbital`: exact hyperbolic orbital integral over
  `{z : ℍ | 1 ≤ z.im ∧ z.im < exp ℓ₀}`.

## References

- D. A. Hejhal, *The Selberg Trace Formula for $\mathrm{PSL}(2, \mathbb{R})$, Vol. 1*,
  Lecture Notes in Mathematics **548**, Springer (1976), Chapter 1, §3–§4.
- H. Iwaniec, *Spectral Methods of Automorphic Forms*, Graduate Studies in Mathematics **53**,
  AMS (2002), Chapters 1 and 10, DOI `10.1090/gsm/053`.
- A. Selberg, *Harmonic analysis and discontinuous groups in weakly symmetric Riemannian spaces
  with applications to Dirichlet series*, J. Indian Math. Soc. (N.S.) **20** (1956), 47–87.
* Shin-ya Koyama, Nobushige Kurokawa, *Functional equations for Selberg zeta functions with Tate
  motives*, arXiv:2011.08429 (2020) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Metric Set Topology UpperHalfPlane
open scoped ENNReal MatrixGroups NNReal Real

namespace PaperLib.NumberTheory.SelbergZeta

/-! ### 1. Exact Horocyclic Integral and Total Mass -/

private theorem cosh_dist_I_upperHalfPlaneOfProd {x y : ℝ} (hy : 0 < y) :
    Real.cosh (dist UpperHalfPlane.I (upperHalfPlaneOfProd (x, y))) =
      Real.cosh (Real.log y) + x ^ 2 / (2 * y) := by
  rw [dist_comm, UpperHalfPlane.cosh_dist']
  simp only [UpperHalfPlane.I_re, UpperHalfPlane.I_im, sub_zero, mul_one,
    upperHalfPlaneOfProd_re hy, upperHalfPlaneOfProd_im hy]
  rw [Real.cosh_eq, Real.exp_log hy, Real.exp_neg, Real.exp_log hy]
  field_simp
  ring

/-- **Exact horocyclic Lebesgue integral of `greenKernel s`**: for every `s > 1` and `y > 0`,
`∫⁻ x : ℝ, ENNReal.ofReal (G_s(d(I, x + iy)))` equals
`ENNReal.ofReal (√y · e^{-(s-1/2)|log y|} / (2s-1))`. -/
theorem lintegral_greenKernel_horocycle {s : ℝ} (hs : 1 < s) {y : ℝ} (hy : 0 < y) :
    ∫⁻ x : ℝ, ENNReal.ofReal
        (greenKernel s (dist UpperHalfPlane.I (upperHalfPlaneOfProd (x, y)))) =
      ENNReal.ofReal (Real.sqrt y * Real.exp (-(s - 1 / 2) * |Real.log y|) / (2 * s - 1)) := by
  have hs0 : 0 < s := zero_lt_one.trans hs
  set r : ℝ := Real.log y
  let K : ℝ × ℝ → ℝ≥0∞ := fun p ↦
    if dist UpperHalfPlane.I (upperHalfPlaneOfProd (p.1, y)) < p.2 then
      ENNReal.ofReal (Real.exp (-(s - 1 / 2) * p.2) /
        Real.sqrt (Real.cosh p.2 -
          Real.cosh (dist UpperHalfPlane.I (upperHalfPlaneOfProd (p.1, y)))))
    else 0
  have hK_meas : Measurable K := by
    refine Measurable.ite ?_ ?_ measurable_const
    · exact measurableSet_lt
        ((continuous_const.dist continuous_id).measurable.comp
          (measurable_upperHalfPlaneOfProd.comp (measurable_fst.prodMk measurable_const)))
        measurable_snd
    · fun_prop
  have hae_x : ∀ᵐ x : ℝ,
      ENNReal.ofReal (greenKernel s (dist UpperHalfPlane.I (upperHalfPlaneOfProd (x, y)))) =
        ENNReal.ofReal (1 / (2 * Real.pi * Real.sqrt 2)) * ∫⁻ u : ℝ, K (x, u) := by
    filter_upwards [compl_mem_ae_iff.2 (Real.volume_singleton (a := (0 : ℝ)))] with x hx
    have hx : x ≠ 0 := mem_compl_singleton_iff.1 hx
    set ρ : ℝ := dist UpperHalfPlane.I (upperHalfPlaneOfProd (x, y))
    have hρ : 0 < ρ := dist_pos.2 fun h ↦ hx <| by
      have := congrArg UpperHalfPlane.re h
      simp [upperHalfPlaneOfProd_re hy] at this
      exact this.symm
    rw [greenKernel_eq_cosh_integral hρ, ENNReal.ofReal_mul (by positivity)]
    congr 1
    have hnonneg : 0 ≤ᵐ[volume.restrict (Ioi ρ)] fun u : ℝ ↦
        Real.exp (-(s - 1 / 2) * u) / Real.sqrt (Real.cosh u - Real.cosh ρ) :=
      ae_of_all _ fun _ ↦ div_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _)
    have hint_u : IntegrableOn
        (fun u : ℝ ↦ Real.exp (-(s - 1 / 2) * u) / Real.sqrt (Real.cosh u - Real.cosh ρ))
        (Ioi ρ) volume := by
      have h1 : IntegrableOn
          (fun t : ℝ ↦ Real.sqrt 2 * Real.exp (-s * ρ) *
            (Real.exp (-s * t) /
              Real.sqrt ((1 - Real.exp (-t)) * (1 - Real.exp (-2 * ρ - t)))))
          (Ioi (0 : ℝ)) volume :=
        (integrableOn_greenKernel_integrand hs0 hρ).const_mul (Real.sqrt 2 * Real.exp (-s * ρ))
      rw [← integrable_indicator_iff measurableSet_Ioi] at h1 ⊢
      have htr := h1.comp_sub_right ρ
      refine htr.congr (ae_of_all _ fun u ↦ ?_)
      dsimp only
      by_cases hu : ρ < u
      · have hu0 : 0 < u - ρ := sub_pos.2 hu
        rw [Set.indicator_of_mem hu0, Set.indicator_of_mem hu]
        have hcosh := cosh_add_sub_cosh ρ (u - ρ)
        rw [sub_add_cancel] at hcosh
        rw [hcosh, Real.sqrt_div (by
          have h1' : 0 < 1 - Real.exp (-(u - ρ)) :=
            sub_pos.2 (Real.exp_lt_one_iff.2 (by linarith))
          have h2' : 0 < 1 - Real.exp (-2 * ρ - (u - ρ)) :=
            sub_pos.2 (Real.exp_lt_one_iff.2 (by linarith))
          positivity), Real.sqrt_mul (Real.exp_pos _).le]
        have hsq_e : Real.sqrt (Real.exp u) = Real.exp (u / 2) := by
          rw [Real.sqrt_eq_rpow, ← Real.exp_mul]; congr 1; ring
        have hexp_sp : Real.exp (-(s - 1 / 2) * u) =
            Real.exp (-s * ρ) * Real.exp (-s * (u - ρ)) * Real.exp (u / 2) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
        rw [hsq_e, hexp_sp]
        have hne : Real.exp (u / 2) ≠ 0 := (Real.exp_pos _).ne'
        have hsq2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.2 two_pos).ne'
        field_simp
      · have hu0 : ¬(0 < u - ρ) := by linarith
        rw [Set.indicator_of_notMem hu0, Set.indicator_of_notMem hu]
    rw [ofReal_integral_eq_lintegral_ofReal hint_u hnonneg,
      ← lintegral_indicator measurableSet_Ioi]
    refine lintegral_congr fun u ↦ ?_
    dsimp only [K, ρ]
    by_cases hu : dist UpperHalfPlane.I (upperHalfPlaneOfProd (x, y)) < u
    · rw [Set.indicator_of_mem hu]; simp only [hu, ↓reduceIte]
    · rw [Set.indicator_of_notMem hu]; simp only [hu, ↓reduceIte]
  rw [lintegral_congr_ae hae_x, lintegral_const_mul _ (hK_meas.lintegral_prod_right'),
    lintegral_lintegral_swap hK_meas.aemeasurable]
  have hinner : ∀ u : ℝ, ∫⁻ x : ℝ, K (x, u) =
      (Ioi |r|).indicator
        (fun u : ℝ ↦ ENNReal.ofReal (Real.pi * Real.sqrt (2 * y) * Real.exp (-(s - 1 / 2) * u)))
        u := by
    intro u
    by_cases hu : |r| < u
    · rw [Set.indicator_of_mem hu]
      have hu_pos : 0 < u := (abs_nonneg r).trans_lt hu
      have hcosh_lt : Real.cosh r < Real.cosh u := by
        rw [← Real.cosh_abs r]
        exact Real.cosh_lt_cosh.2
          (by rw [abs_of_nonneg (abs_nonneg r), abs_of_pos hu_pos]; exact hu)
      set A : ℝ := Real.sqrt (2 * y * (Real.cosh u - Real.cosh r))
      have hA_pos : 0 < A := Real.sqrt_pos.2 (mul_pos (by positivity) (sub_pos.2 hcosh_lt))
      have hA_sq : A ^ 2 = 2 * y * (Real.cosh u - Real.cosh r) :=
        Real.sq_sqrt (mul_nonneg (by positivity) (sub_pos.2 hcosh_lt).le)
      have hK_eq : ∀ x : ℝ, K (x, u) =
          (Ioo (-A) A).indicator (fun x : ℝ ↦
            ENNReal.ofReal (Real.exp (-(s - 1 / 2) * u) * Real.sqrt (2 * y)) *
              ENNReal.ofReal ((Real.sqrt (A ^ 2 - x ^ 2))⁻¹)) x := by
        intro x
        dsimp only [K]
        have hiff :
            dist UpperHalfPlane.I (upperHalfPlaneOfProd (x, y)) < u ↔ x ∈ Ioo (-A) A := by
          have h1 : dist UpperHalfPlane.I (upperHalfPlaneOfProd (x, y)) < u ↔
              Real.cosh (dist UpperHalfPlane.I (upperHalfPlaneOfProd (x, y))) < Real.cosh u := by
            rw [Real.cosh_lt_cosh, abs_of_nonneg dist_nonneg, abs_of_pos hu_pos]
          rw [h1, cosh_dist_I_upperHalfPlaneOfProd hy]
          constructor
          · intro hlt
            have hsq : x ^ 2 < A ^ 2 := by
              rw [hA_sq]
              have h2 : x ^ 2 / (2 * y) < Real.cosh u - Real.cosh r := by linarith
              have h3 := (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * y)).1 h2
              linarith
            exact abs_lt.1 (by nlinarith [sq_abs x, hA_pos])
          · intro hx
            have hsq : x ^ 2 < A ^ 2 := by
              have hax : |x| < A := abs_lt.2 hx
              nlinarith [sq_abs x, abs_nonneg x]
            rw [hA_sq] at hsq
            have h2 : x ^ 2 / (2 * y) < Real.cosh u - Real.cosh r :=
              (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * y)).2 (by linarith)
            linarith
        by_cases hx : x ∈ Ioo (-A) A
        · have hx' : dist UpperHalfPlane.I (upperHalfPlaneOfProd (x, y)) < u := hiff.2 hx
          simp only [hx', ↓reduceIte]
          rw [Set.indicator_of_mem hx, ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          rw [cosh_dist_I_upperHalfPlaneOfProd hy]
          have hdiff : Real.cosh u - (Real.cosh r + x ^ 2 / (2 * y)) =
              (A ^ 2 - x ^ 2) / (2 * y) := by
            rw [hA_sq]; field_simp; ring
          have hnum_pos : 0 < A ^ 2 - x ^ 2 := by
            have hax : |x| < A := abs_lt.2 hx
            nlinarith [sq_abs x, abs_nonneg x]
          rw [hdiff, Real.sqrt_div hnum_pos.le]
          have hne : Real.sqrt (2 * y) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
          field_simp
        · have hx' : ¬(dist UpperHalfPlane.I (upperHalfPlaneOfProd (x, y)) < u) := mt hiff.1 hx
          simp only [hx', ↓reduceIte, Set.indicator_of_notMem hx]
      simp_rw [hK_eq]
      rw [lintegral_indicator measurableSet_Ioo, lintegral_const_mul _ (by fun_prop)]
      have hint_arc : IntegrableOn (fun x : ℝ ↦ (Real.sqrt (A ^ 2 - x ^ 2))⁻¹)
          (Ioo (-A) A) volume := by
        rw [← integrableOn_Ioc_iff_integrableOn_Ioo]
        have hderiv : ∀ x ∈ Ioo (-A) A,
            HasDerivAt (fun t : ℝ ↦ Real.arcsin (t / A))
              ((Real.sqrt (A ^ 2 - x ^ 2))⁻¹) x := by
          intro x hx
          have hax : |x| < A := abs_lt.2 hx
          have hne1 : x / A ≠ -1 := by
            intro h; rw [div_eq_iff hA_pos.ne'] at h; linarith [hx.1]
          have hne2 : x / A ≠ 1 := by
            intro h; rw [div_eq_iff hA_pos.ne'] at h; linarith [hx.2]
          have hd := (Real.hasDerivAt_arcsin hne1 hne2).comp x ((hasDerivAt_id x).div_const A)
          refine hd.congr_deriv ?_
          have hsq : 1 - (x / A) ^ 2 = (A ^ 2 - x ^ 2) / A ^ 2 := by field_simp
          have hpos : 0 < A ^ 2 - x ^ 2 := by nlinarith [sq_abs x, abs_nonneg x]
          rw [hsq, Real.sqrt_div hpos.le, Real.sqrt_sq hA_pos.le]
          field_simp
        exact intervalIntegral.integrableOn_deriv_of_nonneg
          (Real.continuous_arcsin.comp (continuous_id.div_const A)).continuousOn
          hderiv (fun _ _ ↦ inv_nonneg.2 (Real.sqrt_nonneg _))
      rw [← ofReal_integral_eq_lintegral_ofReal hint_arc
        (ae_of_all _ fun _ ↦ inv_nonneg.2 (Real.sqrt_nonneg _)),
        integral_Ioo_inv_sqrt_sq_sub_sq hA_pos, ← ENNReal.ofReal_mul (by positivity)]
      congr 1; ring
    · rw [Set.indicator_of_notMem hu]
      have hzero : ∀ x : ℝ, K (x, u) = 0 := by
        intro x
        dsimp only [K]
        have hnot : ¬(dist UpperHalfPlane.I (upperHalfPlaneOfProd (x, y)) < u) := by
          refine not_lt.2 ?_
          have hge_r : |r| ≤ dist UpperHalfPlane.I (upperHalfPlaneOfProd (x, y)) := by
            have hcosh_le : Real.cosh |r| ≤
                Real.cosh (dist UpperHalfPlane.I (upperHalfPlaneOfProd (x, y))) := by
              rw [Real.cosh_abs, cosh_dist_I_upperHalfPlaneOfProd hy]
              linarith [div_nonneg (sq_nonneg x) (by positivity : (0 : ℝ) ≤ 2 * y)]
            simpa [abs_of_nonneg (abs_nonneg r), abs_of_nonneg dist_nonneg] using
              Real.cosh_le_cosh.1 hcosh_le
          linarith [not_lt.1 hu]
        simp only [hnot, ↓reduceIte]
      simp only [hzero, lintegral_zero]
  simp_rw [hinner]
  rw [lintegral_indicator measurableSet_Ioi]
  have hint_exp : IntegrableOn
      (fun u : ℝ ↦ Real.pi * Real.sqrt (2 * y) * Real.exp (-(s - 1 / 2) * u))
      (Ioi |r|) volume :=
    (integrableOn_exp_mul_Ioi (show -(s - 1 / 2) < 0 by linarith) |r|).const_mul _
  rw [← ofReal_integral_eq_lintegral_ofReal hint_exp (ae_of_all _ fun _ ↦ by positivity),
    integral_const_mul, integral_exp_mul_Ioi (show -(s - 1 / 2) < 0 by linarith) |r|,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [Real.sqrt_mul two_pos.le]
  have hne1 : Real.pi ≠ 0 := Real.pi_pos.ne'
  have hne2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.2 two_pos).ne'
  have hne3 : 2 * s - 1 ≠ 0 := by linarith
  have hne4 : -(s - 1 / 2) ≠ 0 := by linarith
  field_simp

/-- Horocyclic slice integrability of `greenKernel s`. -/
theorem integrable_greenKernel_horocycle {s : ℝ} (hs : 1 < s) {y : ℝ} (hy : 0 < y) :
    Integrable (fun x : ℝ ↦ greenKernel s (dist UpperHalfPlane.I (upperHalfPlaneOfProd (x, y))))
      volume := by
  have hs0 : 0 < s := zero_lt_one.trans hs
  have hmeas_x : Measurable fun x : ℝ ↦
      greenKernel s (dist UpperHalfPlane.I (upperHalfPlaneOfProd (x, y))) :=
    (measurable_greenKernel hs0).comp
      ((continuous_const.dist continuous_id).measurable.comp
        (measurable_upperHalfPlaneOfProd.comp (measurable_id.prodMk measurable_const)))
  refine ⟨hmeas_x.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦ greenKernel_nonneg hs0),
    lintegral_greenKernel_horocycle hs hy]
  exact ENNReal.ofReal_lt_top

/-- **Exact horocyclic integral of `greenKernel s`**: for every `s > 1` and `y > 0`,
`∫ x : ℝ, G_s(d(I, x + iy)) = √y · exp(-(s - 1/2)|log y|) / (2s - 1)`. -/
theorem integral_greenKernel_horocycle {s : ℝ} (hs : 1 < s) {y : ℝ} (hy : 0 < y) :
    ∫ x : ℝ, greenKernel s (dist UpperHalfPlane.I (upperHalfPlaneOfProd (x, y))) =
      Real.sqrt y * Real.exp (-(s - 1 / 2) * |Real.log y|) / (2 * s - 1) := by
  have hs0 : 0 < s := zero_lt_one.trans hs
  have hmeas_x : Measurable fun x : ℝ ↦
      greenKernel s (dist UpperHalfPlane.I (upperHalfPlaneOfProd (x, y))) :=
    (measurable_greenKernel hs0).comp
      ((continuous_const.dist continuous_id).measurable.comp
        (measurable_upperHalfPlaneOfProd.comp (measurable_id.prodMk measurable_const)))
  have hpos2s : 0 < 2 * s - 1 := by linarith
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ greenKernel_nonneg hs0)
    hmeas_x.aestronglyMeasurable, lintegral_greenKernel_horocycle hs hy,
    ENNReal.toReal_ofReal (by positivity)]

/-- **Total hyperbolic integral of `greenKernel s`**: for every `s > 1` and `z : ℍ`,
`∫ w : ℍ, greenKernel s (dist z w) = (s * (s - 1))⁻¹`. -/
theorem integral_greenKernel_dist {s : ℝ} (hs : 1 < s) (z : ℍ) :
    ∫ w : ℍ, greenKernel s (dist z w) = (s * (s - 1))⁻¹ := by
  have hs0 : 0 < s := zero_lt_one.trans hs
  obtain ⟨g, rfl⟩ := exists_psl_smul_I_eq z
  have hmp : MeasurePreserving (fun w : ℍ ↦ g⁻¹ • w) (volume : Measure ℍ) volume :=
    measurePreserving_smul g⁻¹ volume
  have hshift : ∫ w : ℍ, greenKernel s (dist (g • UpperHalfPlane.I) w) =
      ∫ w : ℍ, greenKernel s (dist UpperHalfPlane.I w) := by
    have hmeas_g : Measurable (fun w : ℍ ↦ greenKernel s (dist (g • UpperHalfPlane.I) w)) :=
      (measurable_greenKernel hs0).comp (continuous_const.dist continuous_id).measurable
    have hmeas_I : Measurable (fun w : ℍ ↦ greenKernel s (dist UpperHalfPlane.I w)) :=
      (measurable_greenKernel hs0).comp (continuous_const.dist continuous_id).measurable
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ greenKernel_nonneg hs0)
        hmeas_g.aestronglyMeasurable,
      integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ greenKernel_nonneg hs0)
        hmeas_I.aestronglyMeasurable]
    congr 1
    have h1 := hmp.lintegral_comp
      (f := fun w : ℍ ↦ ENNReal.ofReal (greenKernel s (dist UpperHalfPlane.I w)))
      (ENNReal.measurable_ofReal.comp hmeas_I)
    rw [← h1]
    refine lintegral_congr fun w ↦ ?_
    rw [← dist_smul g UpperHalfPlane.I (g⁻¹ • w), smul_inv_smul]
  rw [hshift, integral_upperHalfPlane (integrable_greenKernel_dist hs UpperHalfPlane.I)]
  have hcongr : ∫ y in Ioi (0 : ℝ), (y ^ 2)⁻¹ •
      ∫ x : ℝ, greenKernel s (dist UpperHalfPlane.I (upperHalfPlaneOfProd (x, y))) =
      ∫ y in Ioi (0 : ℝ), y⁻¹ •
        (y ^ (-(1 / 2 : ℝ)) * Real.exp (-(s - 1 / 2) * |Real.log y|) / (2 * s - 1)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun y (hy : 0 < y) ↦ ?_
    rw [integral_greenKernel_horocycle hs hy, smul_eq_mul, smul_eq_mul,
      Real.sqrt_eq_rpow, Real.rpow_neg hy.le]
    have hsq : (y ^ (1 / 2 : ℝ)) ^ 2 = y := by
      rw [sq, ← Real.rpow_add hy]; norm_num
    have hne1 : y ≠ 0 := hy.ne'
    have hne2 : y ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hy _).ne'
    field_simp
    rw [hsq]
  rw [hcongr, integral_Ioi_div_eq_integral_exp]
  have hsimp : (fun r : ℝ ↦
      Real.exp r ^ (-(1 / 2 : ℝ)) * Real.exp (-(s - 1 / 2) * |Real.log (Real.exp r)|) /
        (2 * s - 1)) =
      fun r : ℝ ↦ (2 * s - 1)⁻¹ *
        (Real.exp (-(1 / 2 : ℝ) * r) * Real.exp (-(s - 1 / 2) * |r|)) := by
    funext r
    rw [Real.log_exp, ← Real.exp_mul]
    have hmul : r * -(1 / 2 : ℝ) = -(1 / 2 : ℝ) * r := by ring
    rw [hmul]
    ring
  rw [hsimp, integral_const_mul]
  have hpos_int : IntegrableOn (fun r : ℝ ↦ Real.exp (-s * r)) (Ioi (0 : ℝ)) volume :=
    integrableOn_exp_mul_Ioi (by linarith) 0
  have hneg_int : IntegrableOn (fun r : ℝ ↦ Real.exp ((s - 1) * r)) (Iic (0 : ℝ)) volume :=
    integrableOn_exp_mul_Iic (by linarith) 0
  have hIoi : IntegrableOn
      (fun r : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * r) * Real.exp (-(s - 1 / 2) * |r|))
      (Ioi (0 : ℝ)) volume :=
    hpos_int.congr_fun (fun (r : ℝ) (hr : 0 < r) ↦
      show Real.exp (-s * r) =
          Real.exp (-(1 / 2 : ℝ) * r) * Real.exp (-(s - 1 / 2) * |r|) by
        rw [abs_of_pos hr, ← Real.exp_add]; congr 1; ring) measurableSet_Ioi
  have hIic : IntegrableOn
      (fun r : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * r) * Real.exp (-(s - 1 / 2) * |r|))
      (Iic (0 : ℝ)) volume :=
    hneg_int.congr_fun (fun (r : ℝ) (hr : r ≤ 0) ↦
      show Real.exp ((s - 1) * r) =
          Real.exp (-(1 / 2 : ℝ) * r) * Real.exp (-(s - 1 / 2) * |r|) by
        rw [abs_of_nonpos hr, ← Real.exp_add]; congr 1; ring) measurableSet_Iic
  rw [← integral_add_compl (measurableSet_Ioi (a := (0 : ℝ))) (by
    rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ)), integrableOn_union]
    exact ⟨hIic, hIoi⟩)]
  have h1 : ∫ r in Ioi (0 : ℝ),
      Real.exp (-(1 / 2 : ℝ) * r) * Real.exp (-(s - 1 / 2) * |r|) = s⁻¹ := by
    rw [setIntegral_congr_fun measurableSet_Ioi (fun r (hr : 0 < r) ↦
      show Real.exp (-(1 / 2 : ℝ) * r) * Real.exp (-(s - 1 / 2) * |r|) =
          Real.exp (-s * r) by
        rw [abs_of_pos hr, ← Real.exp_add]; congr 1; ring),
      integral_exp_mul_Ioi (show -s < 0 by linarith) 0]
    simp
  have h2 : ∫ r in (Ioi (0 : ℝ))ᶜ,
      Real.exp (-(1 / 2 : ℝ) * r) * Real.exp (-(s - 1 / 2) * |r|) = (s - 1)⁻¹ := by
    rw [compl_Ioi, setIntegral_congr_fun measurableSet_Iic (fun r (hr : r ≤ 0) ↦
      show Real.exp (-(1 / 2 : ℝ) * r) * Real.exp (-(s - 1 / 2) * |r|) =
          Real.exp ((s - 1) * r) by
        rw [abs_of_nonpos hr, ← Real.exp_add]; congr 1; ring),
      integral_exp_mul_Iic (show 0 < s - 1 by linarith) 0]
    simp
  rw [h1, h2]
  have hne1 : 2 * s - 1 ≠ 0 := by linarith
  have hne2 : s ≠ 0 := by linarith
  have hne3 : s - 1 ≠ 0 := by linarith
  field_simp
  ring

/-! ### 2. Horocyclic Transform of `greenKernel s` -/

/-- Integrability of `w ↦ G_s(d(I, w)) * (Im w)^{1/2 + it}` on `ℍ` for `s > 1` and `t : ℝ`. -/
theorem integrable_greenKernel_dist_mul_im_rpow {s : ℝ} (hs : 1 < s) (t : ℝ) :
    Integrable
      (fun w : ℍ ↦ (greenKernel s (dist UpperHalfPlane.I w) : ℂ) *
        ((w.im : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)))
      (volume : Measure ℍ) := by
  have hs0 : 0 < s := zero_lt_one.trans hs
  have hmeas : Measurable (fun w : ℍ ↦
      (greenKernel s (dist UpperHalfPlane.I w) : ℂ) *
        ((w.im : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * Complex.I))) := by
    refine (Complex.continuous_ofReal.measurable.comp
      ((measurable_greenKernel hs0).comp (continuous_const.dist continuous_id).measurable)).mul ?_
    exact (Continuous.cpow (Complex.continuous_ofReal.comp UpperHalfPlane.continuous_im)
      continuous_const (fun w ↦ Or.inl (by simp [w.im_pos]))).measurable
  refine ⟨hmeas.aestronglyMeasurable, ?_⟩
  have hnorm_eq : ∀ w : ℍ,
      ‖(greenKernel s (dist UpperHalfPlane.I w) : ℂ) *
        ((w.im : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * Complex.I))‖ =
      greenKernel s (dist UpperHalfPlane.I w) * Real.sqrt w.im := by
    intro w
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (greenKernel_nonneg hs0),
      Complex.norm_cpow_eq_rpow_re_of_pos w.im_pos, Real.sqrt_eq_rpow]
    simp
  rw [hasFiniteIntegral_iff_norm]
  simp_rw [hnorm_eq]
  rw [lintegral_upperHalfPlane
    (f := fun w : ℍ ↦ ENNReal.ofReal
      (greenKernel s (dist UpperHalfPlane.I w) * Real.sqrt w.im))
    (ENNReal.measurable_ofReal.comp
      (((measurable_greenKernel hs0).comp (continuous_const.dist continuous_id).measurable).mul
        (Real.continuous_sqrt.measurable.comp UpperHalfPlane.continuous_im.measurable)))]
  have hinner : ∀ y ∈ Ioi (0 : ℝ),
      (∫⁻ x : ℝ, ENNReal.ofReal
          (greenKernel s (dist UpperHalfPlane.I (upperHalfPlaneOfProd (x, y))) *
            Real.sqrt (upperHalfPlaneOfProd (x, y)).im) * ENNReal.ofReal ((y ^ 2)⁻¹)) =
      ENNReal.ofReal (y⁻¹ * (Real.exp (-(s - 1 / 2) * |Real.log y|) / (2 * s - 1))) := by
    intro y (hy : 0 < y)
    have hcongr : ∀ x : ℝ,
        ENNReal.ofReal (greenKernel s (dist UpperHalfPlane.I (upperHalfPlaneOfProd (x, y))) *
          Real.sqrt (upperHalfPlaneOfProd (x, y)).im) * ENNReal.ofReal ((y ^ 2)⁻¹) =
        ENNReal.ofReal (Real.sqrt y * (y ^ 2)⁻¹) *
          ENNReal.ofReal (greenKernel s (dist UpperHalfPlane.I (upperHalfPlaneOfProd (x, y)))) := by
      intro x
      rw [upperHalfPlaneOfProd_im hy, ENNReal.ofReal_mul (greenKernel_nonneg hs0),
        mul_assoc, ← ENNReal.ofReal_mul (Real.sqrt_nonneg y), mul_comm]
    simp_rw [hcongr]
    rw [lintegral_const_mul _ (f := fun x : ℝ ↦ ENNReal.ofReal (greenKernel s
        (dist UpperHalfPlane.I (upperHalfPlaneOfProd (x, y)))))
      (ENNReal.measurable_ofReal.comp ((measurable_greenKernel hs0).comp
        ((continuous_const.dist continuous_id).measurable.comp
          (measurable_upperHalfPlaneOfProd.comp (measurable_id.prodMk measurable_const))))),
      lintegral_greenKernel_horocycle hs hy, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have hne : y ≠ 0 := hy.ne'
    field_simp
    rw [Real.sq_sqrt hy.le]
  rw [setLIntegral_congr_fun measurableSet_Ioi hinner]
  have hint_y : IntegrableOn
      (fun y : ℝ ↦ y⁻¹ * (Real.exp (-(s - 1 / 2) * |Real.log y|) / (2 * s - 1)))
      (Ioi (0 : ℝ)) volume := by
    have hpos :
        Integrable (fun r : ℝ ↦ Real.exp (-(s - 1 / 2) * |r|) / (2 * s - 1)) volume := by
      rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ)), integrableOn_union]
      constructor
      · exact ((integrableOn_exp_mul_Iic (show 0 < s - 1 / 2 by linarith) 0).congr_fun
          (fun r (hr : r ≤ 0) ↦ by
            rw [abs_of_nonpos hr]; congr 1; ring) measurableSet_Iic).div_const _
      · exact ((integrableOn_exp_mul_Ioi (show -(s - 1 / 2) < 0 by linarith) 0).congr_fun
          (fun r (hr : 0 < r) ↦ by rw [abs_of_pos hr]) measurableSet_Ioi).div_const _
    have himg : Real.exp '' (univ : Set ℝ) = Ioi (0 : ℝ) := by
      rw [Set.image_univ, Real.range_exp]
    rw [← himg, integrableOn_image_iff_integrableOn_abs_deriv_smul MeasurableSet.univ
      (fun r _ ↦ (Real.hasDerivAt_exp r).hasDerivWithinAt) Real.exp_injective.injOn,
      integrableOn_univ]
    refine hpos.congr (ae_of_all _ fun r ↦ ?_)
    simp [abs_of_pos (Real.exp_pos r), Real.log_exp]
  have hnn_y : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))]
      fun y : ℝ ↦ y⁻¹ * (Real.exp (-(s - 1 / 2) * |Real.log y|) / (2 * s - 1)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y (hy : 0 < y)
    have hsm : 0 < 2 * s - 1 := by linarith
    positivity
  rw [← ofReal_integral_eq_lintegral_ofReal hint_y hnn_y]
  exact ENNReal.ofReal_lt_top

/-- **Exact horocyclic transform of `greenKernel s`**: for every `s > 1` and `t : ℝ`,
`∫ w : ℍ, (G_s(d(I, w)) : ℂ) * (Im w)^{1/2 + it} = (t² + (s - 1/2)²)⁻¹`. -/
theorem integral_greenKernel_horocyclicTransform {s : ℝ} (hs : 1 < s) (t : ℝ) :
    ∫ w : ℍ, (greenKernel s (dist UpperHalfPlane.I w) : ℂ) *
        ((w.im : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)) =
      (((t : ℂ) ^ 2 + ((s : ℂ) - 1 / 2) ^ 2)⁻¹ : ℂ) := by
  rw [integral_upperHalfPlane (integrable_greenKernel_dist_mul_im_rpow hs t)]
  have hcongr : ∫ y in Ioi (0 : ℝ), (y ^ 2)⁻¹ •
      ∫ x : ℝ, (greenKernel s (dist UpperHalfPlane.I (upperHalfPlaneOfProd (x, y))) : ℂ) *
        (((upperHalfPlaneOfProd (x, y)).im : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)) =
      ∫ y in Ioi (0 : ℝ), y⁻¹ •
        (((y : ℂ) ^ ((t : ℂ) * Complex.I)) *
          ((Real.exp (-(s - 1 / 2) * |Real.log y|) / (2 * s - 1) : ℝ) : ℂ)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun y (hy : 0 < y) ↦ ?_
    have hpull : ∫ x : ℝ,
          (greenKernel s (dist UpperHalfPlane.I (upperHalfPlaneOfProd (x, y))) : ℂ) *
            (((upperHalfPlaneOfProd (x, y)).im : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)) =
        Complex.ofReal
            (∫ x : ℝ, greenKernel s (dist UpperHalfPlane.I (upperHalfPlaneOfProd (x, y)))) *
          ((y : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)) := by
      simp_rw [upperHalfPlaneOfProd_im hy]
      rw [integral_mul_const]
      congr 1
      exact Complex.ofRealCLM.integral_comp_comm (integrable_greenKernel_horocycle hs hy)
    rw [hpull, integral_greenKernel_horocycle hs hy]
    rw [Complex.real_smul, Complex.real_smul]
    have hyc : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hy.ne'
    rw [Complex.cpow_add _ _ hyc]
    have hsq : ((y : ℂ) ^ (1 / 2 : ℂ)) = ((Real.sqrt y : ℝ) : ℂ) := by
      rw [Real.sqrt_eq_rpow, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
        ← Complex.ofReal_cpow hy.le]
    rw [hsq]
    have hsqc : ((Real.sqrt y : ℂ)) ^ 2 = (y : ℂ) := by
      norm_cast; exact Real.sq_sqrt hy.le
    push_cast
    have hy2 : (y : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 hyc
    field_simp
    rw [hsqc]
  rw [hcongr, integral_Ioi_div_eq_integral_exp]
  have hsimp : (fun r : ℝ ↦
      ((Real.exp r : ℂ) ^ ((t : ℂ) * Complex.I)) *
        ((Real.exp (-(s - 1 / 2) * |Real.log (Real.exp r)|) / (2 * s - 1) : ℝ) : ℂ)) =
      fun r : ℝ ↦ ((2 * s - 1 : ℂ)⁻¹) *
        (Complex.exp ((t : ℂ) * Complex.I * (r : ℂ)) *
          Complex.exp (-(((s : ℂ) - 1 / 2) * ((|r| : ℝ) : ℂ)))) := by
    funext r
    rw [Real.log_exp, Complex.ofReal_div, Complex.ofReal_exp, ← Complex.ofReal_exp,
      Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.2 (Real.exp_pos r).ne'),
      Complex.ofReal_exp, Complex.log_exp]
    · push_cast
      ring_nf
    · simp [Real.pi_pos]
    · simp [Real.pi_pos.le]
  rw [hsimp, integral_const_mul]
  let a1 : ℂ := -(((s : ℂ) - 1 / 2) - (t : ℂ) * Complex.I)
  let a2 : ℂ := ((s : ℂ) - 1 / 2) + (t : ℂ) * Complex.I
  have ha1 : a1.re < 0 := by simp [a1]; linarith
  have ha2 : 0 < a2.re := by simp [a2]; linarith
  have hIoi : IntegrableOn
      (fun r : ℝ ↦ Complex.exp ((t : ℂ) * Complex.I * (r : ℂ)) *
        Complex.exp (-(((s : ℂ) - 1 / 2) * ((|r| : ℝ) : ℂ)))) (Ioi (0 : ℝ)) volume := by
    refine (integrableOn_exp_mul_complex_Ioi ha1 0).congr_fun
      (fun (r : ℝ) (hr : 0 < r) ↦
        show Complex.exp (a1 * (r : ℂ)) = Complex.exp ((t : ℂ) * Complex.I * (r : ℂ)) *
            Complex.exp (-(((s : ℂ) - 1 / 2) * ((|r| : ℝ) : ℂ))) by
          rw [abs_of_pos hr, ← Complex.exp_add]; congr 1; dsimp only [a1]; ring)
      measurableSet_Ioi
  have hIic : IntegrableOn
      (fun r : ℝ ↦ Complex.exp ((t : ℂ) * Complex.I * (r : ℂ)) *
        Complex.exp (-(((s : ℂ) - 1 / 2) * ((|r| : ℝ) : ℂ)))) (Iic (0 : ℝ)) volume := by
    refine (integrableOn_exp_mul_complex_Iic ha2 0).congr_fun
      (fun (r : ℝ) (hr : r ≤ 0) ↦
        show Complex.exp (a2 * (r : ℂ)) = Complex.exp ((t : ℂ) * Complex.I * (r : ℂ)) *
            Complex.exp (-(((s : ℂ) - 1 / 2) * ((|r| : ℝ) : ℂ))) by
          rw [abs_of_nonpos hr, ← Complex.exp_add]; congr 1; dsimp only [a2]; push_cast; ring)
      measurableSet_Iic
  rw [← integral_add_compl (measurableSet_Ioi (a := (0 : ℝ))) (by
    rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ)), integrableOn_union]
    exact ⟨hIic, hIoi⟩)]
  have h1 : ∫ r in Ioi (0 : ℝ),
      Complex.exp ((t : ℂ) * Complex.I * (r : ℂ)) *
        Complex.exp (-(((s : ℂ) - 1 / 2) * ((|r| : ℝ) : ℂ))) = -a1⁻¹ := by
    rw [setIntegral_congr_fun measurableSet_Ioi (fun (r : ℝ) (hr : 0 < r) ↦
      show Complex.exp ((t : ℂ) * Complex.I * (r : ℂ)) *
          Complex.exp (-(((s : ℂ) - 1 / 2) * ((|r| : ℝ) : ℂ))) = Complex.exp (a1 * (r : ℂ)) by
        rw [abs_of_pos hr, ← Complex.exp_add]; congr 1; dsimp only [a1]; ring),
      integral_exp_mul_complex_Ioi ha1 0]
    simp [div_eq_mul_inv]
  have h2 : ∫ r in (Ioi (0 : ℝ))ᶜ,
      Complex.exp ((t : ℂ) * Complex.I * (r : ℂ)) *
        Complex.exp (-(((s : ℂ) - 1 / 2) * ((|r| : ℝ) : ℂ))) = a2⁻¹ := by
    rw [compl_Ioi, setIntegral_congr_fun measurableSet_Iic (fun (r : ℝ) (hr : r ≤ 0) ↦
      show Complex.exp ((t : ℂ) * Complex.I * (r : ℂ)) *
          Complex.exp (-(((s : ℂ) - 1 / 2) * ((|r| : ℝ) : ℂ))) = Complex.exp (a2 * (r : ℂ)) by
        rw [abs_of_nonpos hr, ← Complex.exp_add]; congr 1; dsimp only [a2]; push_cast; ring),
      integral_exp_mul_complex_Iic ha2 0]
    simp [div_eq_mul_inv]
  rw [h1, h2]
  have hne1 : a1 ≠ 0 := fun h ↦ by have := congrArg Complex.re h; simp [a1] at this; linarith
  have hne2 : a2 ≠ 0 := fun h ↦ by have := congrArg Complex.re h; simp [a2] at this; linarith
  have hne3 : (2 * (s : ℂ) - 1) ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have hne4 : (t : ℂ) ^ 2 + ((s : ℂ) - 1 / 2) ^ 2 ≠ 0 := by
    intro h
    have hre := congrArg Complex.re h
    simp only [Complex.add_re, Complex.zero_re, sq, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero, Complex.sub_re, Complex.one_re,
      Complex.div_ofNat_re, Complex.sub_im, Complex.one_im, Complex.div_ofNat_im] at hre
    have hs_pos : 0 < (s - 1 / 2) * (s - 1 / 2) := by nlinarith
    nlinarith [mul_self_nonneg t]
  have hprod : (-a1) * a2 = (t : ℂ) ^ 2 + ((s : ℂ) - 1 / 2) ^ 2 := by
    dsimp only [a1, a2]
    linear_combination -(t : ℂ) ^ 2 * Complex.I_sq
  have hsum : -a1⁻¹ + a2⁻¹ = (2 * (s : ℂ) - 1) / ((t : ℂ) ^ 2 + ((s : ℂ) - 1 / 2) ^ 2) := by
    rw [← hprod]
    have hna1 : -a1 ≠ 0 := neg_ne_zero.2 hne1
    rw [← inv_neg]
    field_simp [hna1, hne2]
    dsimp only [a1, a2]
    ring
  rw [hsum]
  field_simp [hne3, hne4]

/-! ### 3. Approximate-Identity Localization as `s → ∞` -/

/-- **Approximate-identity localization**: for every `δ > 0` and `z : ℍ`,
`s * (s - 1) * ∫ w in (ball z δ)ᶜ, G_s(d(z, w)) → 0` as `s → ∞`. -/
theorem tendsto_integral_greenKernel_outside_ball {δ : ℝ} (hδ : 0 < δ) (z : ℍ) :
    Tendsto (fun s : ℝ ↦ s * (s - 1) *
        ∫ w in (Metric.ball z δ)ᶜ, greenKernel s (dist z w))
      atTop (𝓝 0) := by
  have hlim_dom : Tendsto (fun s : ℝ ↦ s * (s - 1) * Real.exp (-(s - 2) * δ) * (2 : ℝ)⁻¹)
      atTop (𝓝 0) := by
    have hpow : Tendsto (fun u : ℝ ↦ u ^ 2 * Real.exp (-u)) atTop (𝓝 0) := by
      simpa [Real.exp_neg, div_eq_mul_inv] using
        Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2
    have hcomp : Tendsto (fun s : ℝ ↦ (δ * s) ^ 2 * Real.exp (-(δ * s))) atTop (𝓝 0) :=
      hpow.comp (Tendsto.const_mul_atTop hδ tendsto_id)
    have hscale : Tendsto (fun s : ℝ ↦
        (Real.exp (2 * δ) / (2 * δ ^ 2)) *
          ((δ * s) ^ 2 * Real.exp (-(δ * s)))) atTop (𝓝 0) := by
      simpa using hcomp.const_mul (Real.exp (2 * δ) / (2 * δ ^ 2))
    refine squeeze_zero' ?_ ?_ hscale
    · filter_upwards [eventually_ge_atTop (2 : ℝ)] with s hs
      have hs1 : 0 < s - 1 := by linarith
      positivity
    · filter_upwards [eventually_ge_atTop (2 : ℝ)] with s hs
      have hexp : Real.exp (-(s - 2) * δ) = Real.exp (2 * δ) * Real.exp (-(δ * s)) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hexp]
      have hsq : s * (s - 1) ≤ s ^ 2 := by nlinarith
      have hfac : (Real.exp (2 * δ) / (2 * δ ^ 2)) * ((δ * s) ^ 2 * Real.exp (-(δ * s))) =
          s ^ 2 * (Real.exp (2 * δ) * Real.exp (-(δ * s))) * 2⁻¹ := by
        have hδne : δ ≠ 0 := hδ.ne'
        field_simp
      rw [hfac]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hsq (by positivity)) (by positivity)
  refine squeeze_zero' ?_ ?_ hlim_dom
  · filter_upwards [eventually_ge_atTop (2 : ℝ)] with s hs
    have hs0 : 0 < s := by linarith
    exact mul_nonneg (by nlinarith)
      (setIntegral_nonneg measurableSet_ball.compl fun _ _ ↦ greenKernel_nonneg hs0)
  · filter_upwards [eventually_ge_atTop (2 : ℝ)] with s hs
    have hs1 : 1 < s := by linarith
    have hint_s : IntegrableOn (fun w : ℍ ↦ greenKernel s (dist z w))
        (Metric.ball z δ)ᶜ volume :=
      (integrable_greenKernel_dist hs1 z).integrableOn
    have hint_2 : IntegrableOn
        (fun w : ℍ ↦ Real.exp (-(s - 2) * δ) * greenKernel 2 (dist z w))
        (Metric.ball z δ)ᶜ volume :=
      ((integrable_greenKernel_dist (by norm_num : (1 : ℝ) < 2) z).const_mul _).integrableOn
    have hle_int : (∫ w in (Metric.ball z δ)ᶜ, greenKernel s (dist z w)) ≤
        Real.exp (-(s - 2) * δ) * (2 : ℝ)⁻¹ := by
      calc ∫ w in (Metric.ball z δ)ᶜ, greenKernel s (dist z w)
          ≤ ∫ w in (Metric.ball z δ)ᶜ,
              Real.exp (-(s - 2) * δ) * greenKernel 2 (dist z w) := by
            refine setIntegral_mono_on hint_s hint_2 measurableSet_ball.compl fun w hw ↦ ?_
            have hd : δ ≤ dist z w := by
              rw [mem_compl_iff, Metric.mem_ball, dist_comm, not_lt] at hw; exact hw
            have h1 := greenKernel_le_exp_mul_greenKernel (by norm_num : (0 : ℝ) < 2) hs
              (hδ.trans_le hd)
            have h2 : Real.exp (-(s - 2) * dist z w) ≤ Real.exp (-(s - 2) * δ) :=
              Real.exp_le_exp.2 (by nlinarith)
            exact h1.trans (mul_le_mul_of_nonneg_right h2 (greenKernel_nonneg (by norm_num)))
        _ = Real.exp (-(s - 2) * δ) * ∫ w in (Metric.ball z δ)ᶜ, greenKernel 2 (dist z w) :=
            integral_const_mul _ _
        _ ≤ Real.exp (-(s - 2) * δ) * ∫ w : ℍ, greenKernel 2 (dist z w) := by
            refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
            exact setIntegral_le_integral
              (integrable_greenKernel_dist (by norm_num : (1 : ℝ) < 2) z)
              (ae_of_all _ fun _ ↦ greenKernel_nonneg (by norm_num))
        _ = Real.exp (-(s - 2) * δ) * (2 : ℝ)⁻¹ := by
            rw [integral_greenKernel_dist (by norm_num : (1 : ℝ) < 2) z]
            norm_num
    calc s * (s - 1) * ∫ w in (Metric.ball z δ)ᶜ, greenKernel s (dist z w)
        ≤ s * (s - 1) * (Real.exp (-(s - 2) * δ) * (2 : ℝ)⁻¹) :=
          mul_le_mul_of_nonneg_left hle_int (by nlinarith)
      _ = s * (s - 1) * Real.exp (-(s - 2) * δ) * (2 : ℝ)⁻¹ := by ring

/-! ### 4. Hyperbolic Orbital Integral -/

/-- The horizontal strip `{z : ℍ | 1 ≤ z.im ∧ z.im < exp ℓ₀}`, a fundamental domain for
the cyclic dilation group `⟨dilation ℓ₀⟩` acting on `ℍ`. -/
def hyperbolicStrip (ℓ₀ : ℝ) : Set ℍ :=
  {z : ℍ | 1 ≤ z.im ∧ z.im < Real.exp ℓ₀}

/-- Definitional unfolding of `hyperbolicStrip`. -/
theorem hyperbolicStrip_def (ℓ₀ : ℝ) :
    hyperbolicStrip ℓ₀ = {z : ℍ | 1 ≤ z.im ∧ z.im < Real.exp ℓ₀} := by
  rfl

theorem measurableSet_hyperbolicStrip (ℓ₀ : ℝ) : MeasurableSet (hyperbolicStrip ℓ₀) :=
  (measurableSet_le measurable_const UpperHalfPlane.continuous_im.measurable).inter
    (measurableSet_lt UpperHalfPlane.continuous_im.measurable measurable_const)

private theorem dist_dilation_smul_eq_dist_I {ℓ x y : ℝ} (hy : 0 < y) :
    dist (upperHalfPlaneOfProd (x, y))
        (((Matrix.SpecialLinearGroup.dilation ℓ : SL(2, ℝ)) : PSL(2, ℝ)) •
          upperHalfPlaneOfProd (x, y)) =
      dist UpperHalfPlane.I
        (upperHalfPlaneOfProd
          (2 * Real.exp (ℓ / 2) * Real.sinh (ℓ / 2) * (x / y), Real.exp ℓ)) := by
  have hcosh_eq :
      Real.cosh (dist (upperHalfPlaneOfProd (x, y))
          (((Matrix.SpecialLinearGroup.dilation ℓ : SL(2, ℝ)) : PSL(2, ℝ)) •
            upperHalfPlaneOfProd (x, y))) =
        Real.cosh (dist UpperHalfPlane.I
          (upperHalfPlaneOfProd
            (2 * Real.exp (ℓ / 2) * Real.sinh (ℓ / 2) * (x / y), Real.exp ℓ))) := by
    rw [dist_comm, UpperHalfPlane.pslMk_smul, Matrix.SpecialLinearGroup.cosh_dist_dilation_smul,
      upperHalfPlaneOfProd_re hy, upperHalfPlaneOfProd_im hy,
      cosh_dist_I_upperHalfPlaneOfProd (Real.exp_pos ℓ), Real.log_exp]
    have hsinh_sq : 2 * Real.sinh (ℓ / 2) ^ 2 = Real.cosh ℓ - 1 := by
      rw [Real.sinh_eq, Real.cosh_eq]
      have h1 : Real.exp (ℓ / 2) ^ 2 = Real.exp ℓ := by
        rw [sq, ← Real.exp_add]; congr 1; ring
      have h2 : Real.exp (-(ℓ / 2)) ^ 2 = Real.exp (-ℓ) := by
        rw [sq, ← Real.exp_add]; congr 1; ring
      have h3 : Real.exp (ℓ / 2) * Real.exp (-(ℓ / 2)) = 1 := by
        rw [← Real.exp_add]; simp
      linear_combination (h1 + h2 - 2 * h3) / 2
    have hexp_sq : Real.exp (ℓ / 2) ^ 2 = Real.exp ℓ := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    have hne : Real.exp ℓ ≠ 0 := (Real.exp_pos ℓ).ne'
    have hnum : (2 * Real.exp (ℓ / 2) * Real.sinh (ℓ / 2) * (x / y)) ^ 2 / (2 * Real.exp ℓ) =
        (Real.cosh ℓ - 1) * (x / y) ^ 2 := by
      calc (2 * Real.exp (ℓ / 2) * Real.sinh (ℓ / 2) * (x / y)) ^ 2 / (2 * Real.exp ℓ)
          = (2 * Real.exp (ℓ / 2) ^ 2) * (2 * Real.sinh (ℓ / 2) ^ 2) * (x / y) ^ 2 /
              (2 * Real.exp ℓ) := by ring
        _ = (2 * Real.exp ℓ) * (Real.cosh ℓ - 1) * (x / y) ^ 2 / (2 * Real.exp ℓ) := by
            rw [hexp_sq, hsinh_sq]
        _ = (Real.cosh ℓ - 1) * (x / y) ^ 2 := by field_simp
    rw [hnum]
    ring
  exact Real.cosh_strictMonoOn.injOn dist_nonneg dist_nonneg hcosh_eq

/-- Integrability of `z ↦ G_s(d(z, dilation ℓ • z))` on `hyperbolicStrip ℓ₀`
for `s > 1`, `ℓ₀, ℓ > 0`. -/
theorem integrableOn_greenKernel_hyperbolicOrbital {s ℓ₀ ℓ : ℝ}
    (hs : 1 < s) (hℓ : 0 < ℓ) :
    IntegrableOn
      (fun z : ℍ ↦ greenKernel s
        (dist z (((Matrix.SpecialLinearGroup.dilation ℓ : SL(2, ℝ)) : PSL(2, ℝ)) • z)))
      (hyperbolicStrip ℓ₀) volume := by
  have hs0 : 0 < s := zero_lt_one.trans hs
  set g : PSL(2, ℝ) := ((Matrix.SpecialLinearGroup.dilation ℓ : SL(2, ℝ)) : PSL(2, ℝ))
  have hmeas : Measurable fun z : ℍ ↦ greenKernel s (dist z (g • z)) :=
    (measurable_greenKernel hs0).comp
      (continuous_id.dist (continuous_const_smul g)).measurable
  rw [← integrable_indicator_iff (measurableSet_hyperbolicStrip ℓ₀)]
  refine ⟨(hmeas.indicator (measurableSet_hyperbolicStrip ℓ₀)).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun z ↦
    Set.indicator_nonneg (fun _ _ ↦ greenKernel_nonneg hs0) z)]
  rw [lintegral_upperHalfPlane
    (f := fun z : ℍ ↦ ENNReal.ofReal ((hyperbolicStrip ℓ₀).indicator
      (fun w : ℍ ↦ greenKernel s (dist w (g • w))) z))
    (ENNReal.measurable_ofReal.comp (hmeas.indicator (measurableSet_hyperbolicStrip ℓ₀)))]
  set c : ℝ := 2 * Real.exp (ℓ / 2) * Real.sinh (ℓ / 2)
  have hc_pos : 0 < c := by
    have : 0 < Real.sinh (ℓ / 2) := Real.sinh_pos_iff.2 (half_pos hℓ)
    positivity
  have hinner : ∀ y ∈ Ioi (0 : ℝ),
      (∫⁻ x : ℝ, ENNReal.ofReal
          ((hyperbolicStrip ℓ₀).indicator (fun z : ℍ ↦ greenKernel s (dist z (g • z)))
            (upperHalfPlaneOfProd (x, y))) * ENNReal.ofReal ((y ^ 2)⁻¹)) =
      (Ico 1 (Real.exp ℓ₀)).indicator (fun y : ℝ ↦
        ENNReal.ofReal (y⁻¹ * (Real.exp (-(s - 1 / 2) * ℓ) /
          (2 * Real.sinh (ℓ / 2) * (2 * s - 1))))) y := by
    intro y (hy : 0 < y)
    by_cases hy_mem : y ∈ Ico (1 : ℝ) (Real.exp ℓ₀)
    · rw [Set.indicator_of_mem hy_mem]
      have hpt : ∀ x : ℝ,
          ENNReal.ofReal ((hyperbolicStrip ℓ₀).indicator
              (fun z : ℍ ↦ greenKernel s (dist z (g • z))) (upperHalfPlaneOfProd (x, y))) *
            ENNReal.ofReal ((y ^ 2)⁻¹) =
          ENNReal.ofReal ((y ^ 2)⁻¹) *
            ENNReal.ofReal (greenKernel s (dist UpperHalfPlane.I
              (upperHalfPlaneOfProd ((c / y) * x, Real.exp ℓ)))) := by
        intro x
        have hmem : upperHalfPlaneOfProd (x, y) ∈ hyperbolicStrip ℓ₀ := by
          simp [hyperbolicStrip, upperHalfPlaneOfProd_im hy, hy_mem.1, hy_mem.2]
        rw [Set.indicator_of_mem hmem, mul_comm, dist_dilation_smul_eq_dist_I hy]
        have harg : 2 * Real.exp (ℓ / 2) * Real.sinh (ℓ / 2) * (x / y) = c / y * x := by
          dsimp only [c]; ring
        rw [harg]
      simp_rw [hpt]
      have hmeas_sc : Measurable fun x : ℝ ↦ ENNReal.ofReal (greenKernel s
          (dist UpperHalfPlane.I (upperHalfPlaneOfProd ((c / y) * x, Real.exp ℓ)))) :=
        ENNReal.measurable_ofReal.comp ((measurable_greenKernel hs0).comp
          ((continuous_const.dist continuous_id).measurable.comp
            (measurable_upperHalfPlaneOfProd.comp
              ((measurable_const.mul measurable_id).prodMk measurable_const))))
      rw [lintegral_const_mul _ hmeas_sc]
      have hscale : ∫⁻ x : ℝ, ENNReal.ofReal (greenKernel s
            (dist UpperHalfPlane.I (upperHalfPlaneOfProd ((c / y) * x, Real.exp ℓ)))) =
          ENNReal.ofReal (y / c) * ∫⁻ u : ℝ, ENNReal.ofReal (greenKernel s
            (dist UpperHalfPlane.I (upperHalfPlaneOfProd (u, Real.exp ℓ)))) := by
        have hcy_pos : 0 < c / y := div_pos hc_pos hy
        have hint_u := integrable_greenKernel_horocycle hs (Real.exp_pos ℓ)
        have hint_sc := hint_u.comp_mul_left' hcy_pos.ne'
        rw [← ofReal_integral_eq_lintegral_ofReal hint_sc
              (ae_of_all _ fun _ ↦ greenKernel_nonneg hs0),
          ← ofReal_integral_eq_lintegral_ofReal hint_u
              (ae_of_all _ fun _ ↦ greenKernel_nonneg hs0),
          Measure.integral_comp_mul_left
            (fun u : ℝ ↦ greenKernel s
              (dist UpperHalfPlane.I (upperHalfPlaneOfProd (u, Real.exp ℓ))))
            (c / y),
          abs_inv, abs_of_pos hcy_pos, inv_div, smul_eq_mul,
          ENNReal.ofReal_mul (by positivity)]
      rw [hscale, lintegral_greenKernel_horocycle hs (Real.exp_pos ℓ), Real.log_exp,
        abs_of_pos hℓ, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      have hsq : Real.sqrt (Real.exp ℓ) = Real.exp (ℓ / 2) := by
        rw [Real.sqrt_eq_rpow, ← Real.exp_mul]; congr 1; ring
      rw [hsq]
      dsimp only [c]
      have hne1 : Real.exp (ℓ / 2) ≠ 0 := (Real.exp_pos _).ne'
      have hne2 : Real.sinh (ℓ / 2) ≠ 0 := (Real.sinh_pos_iff.2 (half_pos hℓ)).ne'
      have hne3 : y ≠ 0 := hy.ne'
      have hne4 : 2 * s - 1 ≠ 0 := by linarith
      field_simp
    · rw [Set.indicator_of_notMem hy_mem]
      have hzero : ∀ x : ℝ,
          ENNReal.ofReal ((hyperbolicStrip ℓ₀).indicator
              (fun z : ℍ ↦ greenKernel s (dist z (g • z))) (upperHalfPlaneOfProd (x, y))) *
            ENNReal.ofReal ((y ^ 2)⁻¹) = 0 := by
        intro x
        have hnot : upperHalfPlaneOfProd (x, y) ∉ hyperbolicStrip ℓ₀ := by
          intro hmem
          simp only [hyperbolicStrip, mem_ofPred_eq, upperHalfPlaneOfProd_im hy] at hmem
          exact hy_mem ⟨hmem.1, hmem.2⟩
        rw [Set.indicator_of_notMem hnot]
        simp
      simp only [hzero, lintegral_zero]
  rw [setLIntegral_congr_fun measurableSet_Ioi hinner,
    lintegral_indicator measurableSet_Ico, Measure.restrict_restrict measurableSet_Ico]
  have hsub : Ico (1 : ℝ) (Real.exp ℓ₀) ⊆ Ioi (0 : ℝ) := fun y hy ↦
    zero_lt_one.trans_le hy.1
  rw [inter_eq_left.2 hsub]
  have hconst_pos :
      0 < Real.exp (-(s - 1 / 2) * ℓ) / (2 * Real.sinh (ℓ / 2) * (2 * s - 1)) := by
    have : 0 < Real.sinh (ℓ / 2) := Real.sinh_pos_iff.2 (half_pos hℓ)
    have : 0 < 2 * s - 1 := by linarith
    positivity
  have hint_y : IntegrableOn
      (fun y : ℝ ↦ y⁻¹ *
        (Real.exp (-(s - 1 / 2) * ℓ) / (2 * Real.sinh (ℓ / 2) * (2 * s - 1))))
      (Ico (1 : ℝ) (Real.exp ℓ₀)) volume := by
    refine ContinuousOn.integrableOn_compact isCompact_Icc ?_ |>.mono_set Ico_subset_Icc_self
    intro y hy
    have hne : y ≠ 0 := (zero_lt_one.trans_le hy.1).ne'
    exact ((continuousAt_id.inv₀ hne).mul continuousAt_const).continuousWithinAt
  have hnn : 0 ≤ᵐ[volume.restrict (Ico (1 : ℝ) (Real.exp ℓ₀))]
      fun y : ℝ ↦ y⁻¹ *
        (Real.exp (-(s - 1 / 2) * ℓ) / (2 * Real.sinh (ℓ / 2) * (2 * s - 1))) := by
    filter_upwards [ae_restrict_mem measurableSet_Ico] with y hy
    have : 0 < y := zero_lt_one.trans_le hy.1
    positivity
  rw [← ofReal_integral_eq_lintegral_ofReal hint_y hnn]
  exact ENNReal.ofReal_lt_top

/-- **Exact hyperbolic orbital integral of `greenKernel s`**: for `s > 1`, `ℓ₀ > 0`, `ℓ > 0`,
`∫ z in hyperbolicStrip ℓ₀, G_s(d(z, dilation ℓ • z))` equals
`ℓ₀ / (2 sinh (ℓ / 2)) * exp(-(s - 1/2)ℓ) / (2s - 1)`. -/
theorem integral_greenKernel_hyperbolicOrbital {s ℓ₀ ℓ : ℝ}
    (hs : 1 < s) (hℓ₀ : 0 < ℓ₀) (hℓ : 0 < ℓ) :
    ∫ z in hyperbolicStrip ℓ₀,
        greenKernel s
          (dist z (((Matrix.SpecialLinearGroup.dilation ℓ : SL(2, ℝ)) : PSL(2, ℝ)) • z)) =
      ℓ₀ / (2 * Real.sinh (ℓ / 2)) * (Real.exp (-(s - 1 / 2) * ℓ) / (2 * s - 1)) := by
  have hs0 : 0 < s := zero_lt_one.trans hs
  set g : PSL(2, ℝ) := ((Matrix.SpecialLinearGroup.dilation ℓ : SL(2, ℝ)) : PSL(2, ℝ))
  have hint := integrableOn_greenKernel_hyperbolicOrbital (ℓ₀ := ℓ₀) hs hℓ
  rw [← integral_indicator (measurableSet_hyperbolicStrip ℓ₀)]
  rw [integral_upperHalfPlane
    ((integrable_indicator_iff (measurableSet_hyperbolicStrip ℓ₀)).2 hint)]
  set c : ℝ := 2 * Real.exp (ℓ / 2) * Real.sinh (ℓ / 2)
  have hc_pos : 0 < c := by
    have : 0 < Real.sinh (ℓ / 2) := Real.sinh_pos_iff.2 (half_pos hℓ)
    positivity
  have hinner : ∀ y ∈ Ioi (0 : ℝ),
      (y ^ 2)⁻¹ • ∫ x : ℝ, (hyperbolicStrip ℓ₀).indicator
          (fun z : ℍ ↦ greenKernel s (dist z (g • z))) (upperHalfPlaneOfProd (x, y)) =
      (Ico 1 (Real.exp ℓ₀)).indicator (fun y : ℝ ↦
        y⁻¹ * (Real.exp (-(s - 1 / 2) * ℓ) / (2 * Real.sinh (ℓ / 2) * (2 * s - 1)))) y := by
    intro y (hy : 0 < y)
    by_cases hy_mem : y ∈ Ico (1 : ℝ) (Real.exp ℓ₀)
    · rw [Set.indicator_of_mem hy_mem, smul_eq_mul]
      have hpt : (fun x : ℝ ↦ (hyperbolicStrip ℓ₀).indicator
            (fun z : ℍ ↦ greenKernel s (dist z (g • z))) (upperHalfPlaneOfProd (x, y))) =
          fun x : ℝ ↦ greenKernel s (dist UpperHalfPlane.I
            (upperHalfPlaneOfProd ((c / y) * x, Real.exp ℓ))) := by
        funext x
        have hmem : upperHalfPlaneOfProd (x, y) ∈ hyperbolicStrip ℓ₀ := by
          simp [hyperbolicStrip, upperHalfPlaneOfProd_im hy, hy_mem.1, hy_mem.2]
        rw [Set.indicator_of_mem hmem, dist_dilation_smul_eq_dist_I hy]
        have harg : 2 * Real.exp (ℓ / 2) * Real.sinh (ℓ / 2) * (x / y) = c / y * x := by
          dsimp only [c]; ring
        rw [harg]
      rw [hpt, Measure.integral_comp_mul_left
        (fun u : ℝ ↦ greenKernel s
          (dist UpperHalfPlane.I (upperHalfPlaneOfProd (u, Real.exp ℓ))))
        (c / y), abs_inv, abs_of_pos (div_pos hc_pos hy), inv_div, smul_eq_mul,
        integral_greenKernel_horocycle hs (Real.exp_pos ℓ), Real.log_exp, abs_of_pos hℓ]
      have hsq : Real.sqrt (Real.exp ℓ) = Real.exp (ℓ / 2) := by
        rw [Real.sqrt_eq_rpow, ← Real.exp_mul]; congr 1; ring
      rw [hsq]
      dsimp only [c]
      have hne1 : Real.exp (ℓ / 2) ≠ 0 := (Real.exp_pos _).ne'
      have hne2 : Real.sinh (ℓ / 2) ≠ 0 := (Real.sinh_pos_iff.2 (half_pos hℓ)).ne'
      have hne3 : y ≠ 0 := hy.ne'
      have hne4 : 2 * s - 1 ≠ 0 := by linarith
      field_simp
    · rw [Set.indicator_of_notMem hy_mem]
      have hzero : ∀ x : ℝ, (hyperbolicStrip ℓ₀).indicator
          (fun z : ℍ ↦ greenKernel s (dist z (g • z))) (upperHalfPlaneOfProd (x, y)) = 0 := by
        intro x
        have hnot : upperHalfPlaneOfProd (x, y) ∉ hyperbolicStrip ℓ₀ := by
          intro hmem
          simp only [hyperbolicStrip, mem_ofPred_eq, upperHalfPlaneOfProd_im hy] at hmem
          exact hy_mem ⟨hmem.1, hmem.2⟩
        exact Set.indicator_of_notMem hnot _
      simp [hzero]
  rw [setIntegral_congr_fun measurableSet_Ioi hinner,
    setIntegral_indicator measurableSet_Ico]
  have hsub : Ico (1 : ℝ) (Real.exp ℓ₀) ⊆ Ioi (0 : ℝ) := fun y hy ↦
    zero_lt_one.trans_le hy.1
  rw [inter_eq_right.2 hsub, integral_mul_const, integral_Ico_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (Real.one_le_exp hℓ₀.le),
    integral_inv_of_pos zero_lt_one (Real.exp_pos ℓ₀), div_one, Real.log_exp]
  have hne1 : Real.sinh (ℓ / 2) ≠ 0 := (Real.sinh_pos_iff.2 (half_pos hℓ)).ne'
  have hne2 : 2 * s - 1 ≠ 0 := by linarith
  field_simp

/-- **Exact hyperbolic orbital integral of `greenDiff s a`**
for `s, a > 1`, `ℓ₀ > 0`, `ℓ > 0`. -/
theorem integral_greenDiff_hyperbolicOrbital {s a ℓ₀ ℓ : ℝ}
    (hs : 1 < s) (ha : 1 < a) (hℓ₀ : 0 < ℓ₀) (hℓ : 0 < ℓ) :
    ∫ z in hyperbolicStrip ℓ₀,
        greenDiff s a
          (dist z (((Matrix.SpecialLinearGroup.dilation ℓ : SL(2, ℝ)) : PSL(2, ℝ)) • z)) =
      ℓ₀ / (2 * Real.sinh (ℓ / 2)) *
        (Real.exp (-(s - 1 / 2) * ℓ) / (2 * s - 1) -
          Real.exp (-(a - 1 / 2) * ℓ) / (2 * a - 1)) := by
  set g : PSL(2, ℝ) := ((Matrix.SpecialLinearGroup.dilation ℓ : SL(2, ℝ)) : PSL(2, ℝ))
  have hcongr : ∀ z ∈ hyperbolicStrip ℓ₀,
      greenDiff s a (dist z (g • z)) =
        greenKernel s (dist z (g • z)) - greenKernel a (dist z (g • z)) := by
    intro z _
    have hpos : 0 < dist z (g • z) := by
      rw [dist_comm, UpperHalfPlane.pslMk_smul]
      have hge := Matrix.SpecialLinearGroup.abs_le_dist_dilation_smul ℓ z
      rw [abs_of_pos hℓ] at hge
      exact hℓ.trans_le hge
    exact greenDiff_of_ne_zero hpos.ne'
  rw [setIntegral_congr_fun (measurableSet_hyperbolicStrip ℓ₀) hcongr,
    integral_sub (integrableOn_greenKernel_hyperbolicOrbital (ℓ₀ := ℓ₀) hs hℓ)
      (integrableOn_greenKernel_hyperbolicOrbital (ℓ₀ := ℓ₀) ha hℓ),
    integral_greenKernel_hyperbolicOrbital hs hℓ₀ hℓ,
    integral_greenKernel_hyperbolicOrbital ha hℓ₀ hℓ]
  ring

end PaperLib.NumberTheory.SelbergZeta
