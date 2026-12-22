module

public import PaperLib.Dynamics.Circle.ExpandingErgodic
public import PaperLib.Dynamics.Interval.UnimodalMap
public import PaperLib.Probability.Distributions.EquilibriumArcsine
public import TauCeti.Probability.Distributions.Arcsine.Basic

/-!
# Ergodicity, Circle Semiconjugacy, Density Bridge, and Moments of the Full Logistic Map

Trigonometric factor semiconjugacy $s : \mathbb{S} \to [0, 1]$,
$s(y) = \sin^2(\pi y) = (1 - \cos(2 \pi y)) / 2$, from the angle-doubling circle endomorphism
$E_2(z) = 2 \cdot z$ (`Dynamics.circleMulMap 2`) onto the full logistic map
$L_4(x) = 4 x (1 - x)$ (`Dynamics.fullLogisticMap`), yielding ergodicity of $L_4$ with respect
to the arcsine probability measure (`Dynamics.arcsineMeasure`), identification of
`Dynamics.arcsineMeasure` with `TauCeti.Probability.arcsineMeasure` and its explicit Lebesgue
density $(\pi \sqrt{x(1 - x)})^{-1}$ on $(0, 1)$, exact centered moments and one-step
autocorrelation under $\mu_{\mathrm{arc}}$, and sharpness witnesses demonstrating failure of
ergodicity for `id` and `logisticMap 0`.

## Main declarations

- `Dynamics.circleToLogisticMap`, `Dynamics.circleToLogisticMap_def`,
  `Dynamics.circleToLogisticMap_coe`, `Dynamics.circleToLogisticMap_coe_eq_one_sub_cos`,
  `Dynamics.continuous_circleToLogisticMap`, `Dynamics.measurable_circleToLogisticMap`,
  `Dynamics.circleToLogisticMap_mem_Icc`, `Dynamics.circleToLogisticMap_neg`,
  `Dynamics.two_mul_circleToLogisticMap_sub_one`, `Dynamics.semiconj_circleToLogisticMap`
- `Dynamics.measurePreserving_circleToLogisticMap`,
  `Dynamics.ergodic_fullLogisticMap_arcsineMeasure`,
  `Dynamics.ergodic_logisticFour_arcsineMeasure`
- `Dynamics.map_two_mul_sub_one_arcsineMeasure`, `Dynamics.arcsineMeasure_eq_tauCeti`,
  `Dynamics.arcsineMeasure_eq_withDensity`, `Dynamics.measurePreserving_one_sub_arcsineMeasure`
- `Dynamics.two_mul_fullLogisticMap_sub_one`,
  `Dynamics.integral_two_mul_sub_one_arcsineMeasure`,
  `Dynamics.integral_two_mul_sub_one_sq_arcsineMeasure`,
  `Dynamics.integral_two_mul_sub_one_pow_four_arcsineMeasure`,
  `Dynamics.integral_two_mul_sub_one_sq_mul_fullLogisticMap_arcsineMeasure`
- `Dynamics.not_ergodic_id_arcsineMeasure`, `Dynamics.not_ergodic_logisticMap_zero_arcsineMeasure`

## References

* Netzer Moriya, *A Hybrid Zernike-Lyapunov Framework for Aberration-Based Statistical Wavefront
  Reconstruction of Chaotic Optical Surfaces*, arXiv:2506.16847 (2025) (source licensed under CC
  BY 4.0).
-/

@[expose] public section

namespace Dynamics

open Function MeasureTheory Set
open scoped ENNReal Real

section CircleToLogisticMap

/-- The trigonometric factor map $s : \mathbb{S} \to [0, 1]$ sending a point $z \in \mathbb{S}$
on `UnitAddCircle` to $(1 - \mathrm{Re}(\exp(2 \pi i z))) / 2 = \sin^2(\pi z)$. -/
noncomputable def circleToLogisticMap (z : UnitAddCircle) : ℝ :=
  (1 - (AddCircle.toCircle z : ℂ).re) / 2

/-- Definitional unfolding of `Dynamics.circleToLogisticMap`. -/
theorem circleToLogisticMap_def :
    circleToLogisticMap = fun z : UnitAddCircle ↦ (1 - (AddCircle.toCircle z : ℂ).re) / 2 := rfl

/-- Cosine evaluation of `Dynamics.circleToLogisticMap` on a real representative:
$s(e(y)) = (1 - \cos(2 \pi y)) / 2$. -/
theorem circleToLogisticMap_coe_eq_one_sub_cos (y : ℝ) :
    circleToLogisticMap (y : UnitAddCircle) = (1 - Real.cos (2 * Real.pi * y)) / 2 := by
  rw [circleToLogisticMap_def]
  change (1 - ((AddCircle.toCircle (y : UnitAddCircle) : Circle) : ℂ).re) / 2 = _
  rw [AddCircle.toCircle_apply_mk, div_one, Circle.coe_exp, Complex.exp_ofReal_mul_I_re]

/-- Sine-squared evaluation of `Dynamics.circleToLogisticMap` on a real representative:
$s(e(y)) = \sin^2(\pi y)$. -/
@[simp, grind =]
theorem circleToLogisticMap_coe (y : ℝ) :
    circleToLogisticMap (y : UnitAddCircle) = Real.sin (Real.pi * y) ^ 2 := by
  rw [circleToLogisticMap_coe_eq_one_sub_cos, Real.sin_sq]
  have hcos : Real.cos (2 * Real.pi * y) = 2 * Real.cos (Real.pi * y) ^ 2 - 1 := by
    rw [mul_assoc]
    exact Real.cos_two_mul (Real.pi * y)
  rw [hcos]
  ring

/-- `Dynamics.circleToLogisticMap` is continuous on `UnitAddCircle`. -/
@[continuity, fun_prop]
theorem continuous_circleToLogisticMap : Continuous circleToLogisticMap := by
  rw [circleToLogisticMap_def]
  fun_prop

/-- `Dynamics.circleToLogisticMap` is Borel measurable on `UnitAddCircle`. -/
@[fun_prop]
theorem measurable_circleToLogisticMap : Measurable circleToLogisticMap :=
  continuous_circleToLogisticMap.measurable

/-- Every value of `Dynamics.circleToLogisticMap` lies in $[0, 1]$. -/
theorem circleToLogisticMap_mem_Icc (z : UnitAddCircle) :
    circleToLogisticMap z ∈ Icc (0 : ℝ) 1 := by
  induction z using QuotientAddGroup.induction_on with | H y =>
  rw [circleToLogisticMap_coe]
  exact ⟨sq_nonneg _, Real.sin_sq_le_one _⟩

/-- `Dynamics.circleToLogisticMap` is even under negation on `UnitAddCircle`:
$s(-z) = s(z)$. -/
theorem circleToLogisticMap_neg (z : UnitAddCircle) :
    circleToLogisticMap (-z) = circleToLogisticMap z := by
  induction z using QuotientAddGroup.induction_on with | H y =>
  rw [← AddCircle.coe_neg, circleToLogisticMap_coe, circleToLogisticMap_coe, mul_neg,
    Real.sin_neg, neg_sq]

/-- Centered cosine identity $2 s(e(y)) - 1 = -\cos(2 \pi y)$ for all $y \in \mathbb{R}$. -/
theorem two_mul_circleToLogisticMap_sub_one (y : ℝ) :
    2 * circleToLogisticMap (y : UnitAddCircle) - 1 = -Real.cos (2 * Real.pi * y) := by
  rw [circleToLogisticMap_coe_eq_one_sub_cos]
  ring

/-- **Circle-to-logistic semiconjugacy**: `Dynamics.circleToLogisticMap` semiconjugates the
angle-doubling map `Dynamics.circleMulMap 2` on `UnitAddCircle` to `Dynamics.fullLogisticMap`
on $\mathbb{R}$, i.e., $s(2 \cdot z) = L_4(s(z))$. -/
theorem semiconj_circleToLogisticMap :
    Semiconj circleToLogisticMap (circleMulMap 2) fullLogisticMap := fun z ↦ by
  induction z using QuotientAddGroup.induction_on with | H y =>
  rw [circleMulMap_coe, Nat.cast_ofNat, circleToLogisticMap_coe_eq_one_sub_cos,
    fullLogisticMap_apply, circleToLogisticMap_coe_eq_one_sub_cos]
  have hcos : Real.cos (2 * Real.pi * (2 * y)) = 2 * Real.cos (2 * Real.pi * y) ^ 2 - 1 := by
    rw [show 2 * Real.pi * (2 * y) = 2 * (2 * Real.pi * y) by ring]
    exact Real.cos_two_mul (2 * Real.pi * y)
  rw [hcos]
  ring

end CircleToLogisticMap

section Ergodicity

private lemma ulamVonNeumannMap_two_mul (y : ℝ) :
    ulamVonNeumannMap (2 * y) = circleToLogisticMap (y : UnitAddCircle) := by
  rw [ulamVonNeumannMap_apply, circleToLogisticMap_coe]
  congr 2
  ring

private lemma ulamVonNeumannMap_two_mul_one_sub (y : ℝ) :
    ulamVonNeumannMap (2 * (1 - y)) = circleToLogisticMap (y : UnitAddCircle) := by
  rw [ulamVonNeumannMap_apply, circleToLogisticMap_coe]
  have harg : Real.pi * (2 * (1 - y)) / 2 = Real.pi - Real.pi * y := by ring
  rw [harg, Real.sin_pi_sub]

/-- **Measure-preserving circle factor**: `Dynamics.circleToLogisticMap` pushes Haar measure on
`UnitAddCircle` forward to `Dynamics.arcsineMeasure`. -/
theorem measurePreserving_circleToLogisticMap :
    MeasurePreserving circleToLogisticMap (volume : Measure UnitAddCircle) arcsineMeasure := by
  refine ⟨measurable_circleToLogisticMap, ?_⟩
  have hmk : MeasurePreserving ((↑) : ℝ → UnitAddCircle) (volume.restrict (Ioc (0 : ℝ) 1))
      (volume : Measure UnitAddCircle) := by
    simpa only [zero_add] using AddCircle.measurePreserving_mk (1 : ℝ) 0
  have hIoc_eq : (volume.restrict (Ioc (0 : ℝ) 1)) = volume.restrict (Icc (0 : ℝ) 1) :=
    Measure.restrict_congr_set Ioc_ae_eq_Icc
  rw [← hmk.map_eq, Measure.map_map measurable_circleToLogisticMap AddCircle.measurable_mk',
    arcsineMeasure_def]
  ext s hs
  rw [Measure.map_apply (measurable_circleToLogisticMap.comp AddCircle.measurable_mk') hs,
    Measure.map_apply continuous_ulamVonNeumannMap.measurable hs]
  have hsplit : Ioc (0 : ℝ) 1 = Ioc (0 : ℝ) (1 / 2) ∪ Ioc (1 / 2) 1 :=
    (Ioc_union_Ioc_eq_Ioc (by norm_num) (by norm_num)).symm
  have hdisj : Disjoint (Ioc (0 : ℝ) (1 / 2)) (Ioc (1 / 2) 1) :=
    disjoint_left.mpr fun _ hx1 hx2 ↦ not_lt_of_ge hx1.2 hx2.1
  have hf_meas : Measurable (circleToLogisticMap ∘ ((↑) : ℝ → UnitAddCircle)) :=
    measurable_circleToLogisticMap.comp AddCircle.measurable_mk'
  rw [Measure.restrict_apply (hf_meas hs), Measure.restrict_apply
    (continuous_ulamVonNeumannMap.measurable hs), hsplit, inter_union_distrib_left,
    measure_union (hdisj.mono inter_subset_right inter_subset_right)
      ((hf_meas hs).inter measurableSet_Ioc)]
  have hleft :
      volume ((circleToLogisticMap ∘ ((↑) : ℝ → UnitAddCircle)) ⁻¹' s ∩ Ioc (0 : ℝ) (1 / 2)) =
        (ENNReal.ofReal 2)⁻¹ * volume (ulamVonNeumannMap ⁻¹' s ∩ Ioc (0 : ℝ) 1) := by
    have hpre : (circleToLogisticMap ∘ ((↑) : ℝ → UnitAddCircle)) ⁻¹' s ∩ Ioc (0 : ℝ) (1 / 2) =
        (fun y : ℝ ↦ (2 : ℝ) • y) ⁻¹' (ulamVonNeumannMap ⁻¹' s ∩ Ioc (0 : ℝ) 1) := by
      ext y
      simp only [mem_inter_iff, mem_preimage, comp_apply, mem_Ioc, smul_eq_mul,
        ← ulamVonNeumannMap_two_mul y]
      exact ⟨fun ⟨hs', h0, h1⟩ ↦ ⟨hs', by linarith, by linarith⟩,
        fun ⟨hs', h0, h1⟩ ↦ ⟨hs', by linarith, by linarith⟩⟩
    rw [hpre, Measure.addHaar_preimage_smul volume (by norm_num : (2 : ℝ) ≠ 0),
      Module.finrank_self, pow_one, show |(2 : ℝ)⁻¹| = (2 : ℝ)⁻¹ by norm_num,
      ENNReal.ofReal_inv_of_pos (by norm_num)]
  have hright :
      volume ((circleToLogisticMap ∘ ((↑) : ℝ → UnitAddCircle)) ⁻¹' s ∩ Ioc (1 / 2) 1) =
        (ENNReal.ofReal 2)⁻¹ * volume (ulamVonNeumannMap ⁻¹' s ∩ Ico (0 : ℝ) 1) := by
    have hpre : (circleToLogisticMap ∘ ((↑) : ℝ → UnitAddCircle)) ⁻¹' s ∩ Ioc (1 / 2) 1 =
        (fun y : ℝ ↦ 2 * (1 - y)) ⁻¹' (ulamVonNeumannMap ⁻¹' s ∩ Ico (0 : ℝ) 1) := by
      ext y
      simp only [mem_inter_iff, mem_preimage, comp_apply, mem_Ioc, mem_Ico,
        ← ulamVonNeumannMap_two_mul_one_sub y]
      exact ⟨fun ⟨hs', h0, h1⟩ ↦ ⟨hs', by linarith, by linarith⟩,
        fun ⟨hs', h0, h1⟩ ↦ ⟨hs', by linarith, by linarith⟩⟩
    have haff : (fun y : ℝ ↦ 2 * (1 - y)) =
        (fun u : ℝ ↦ u + 2) ∘ (fun y : ℝ ↦ (-2 : ℝ) • y) := by
      ext y; simp only [comp_apply, smul_eq_mul]; ring
    rw [hpre, haff, preimage_comp,
      Measure.addHaar_preimage_smul volume (by norm_num : (-2 : ℝ) ≠ 0),
      measure_preimage_add_right, Module.finrank_self, pow_one,
      show |(-2 : ℝ)⁻¹| = (2 : ℝ)⁻¹ by norm_num, ENNReal.ofReal_inv_of_pos (by norm_num)]
  have hIoc_Icc : volume (ulamVonNeumannMap ⁻¹' s ∩ Ioc (0 : ℝ) 1) =
      volume (ulamVonNeumannMap ⁻¹' s ∩ Icc (0 : ℝ) 1) := by
    rw [← Measure.restrict_apply (continuous_ulamVonNeumannMap.measurable hs),
      ← Measure.restrict_apply (continuous_ulamVonNeumannMap.measurable hs), hIoc_eq]
  have hIco_Icc : volume (ulamVonNeumannMap ⁻¹' s ∩ Ico (0 : ℝ) 1) =
      volume (ulamVonNeumannMap ⁻¹' s ∩ Icc (0 : ℝ) 1) := by
    rw [← Measure.restrict_apply (continuous_ulamVonNeumannMap.measurable hs),
      ← Measure.restrict_apply (continuous_ulamVonNeumannMap.measurable hs),
      Measure.restrict_congr_set Ico_ae_eq_Icc]
  rw [hleft, hright, hIoc_Icc, hIco_Icc, ← two_mul, ← mul_assoc,
    show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
    ENNReal.mul_inv_cancel (by norm_num) ENNReal.ofReal_ne_top, one_mul]

/-- **Ergodicity of the full logistic map**: `Dynamics.fullLogisticMap` ($L_4(x) = 4 x (1 - x)$)
is ergodic with respect to the arcsine probability measure `Dynamics.arcsineMeasure`. -/
theorem ergodic_fullLogisticMap_arcsineMeasure :
    Ergodic fullLogisticMap arcsineMeasure :=
  measurePreserving_circleToLogisticMap.ergodic_of_ergodic_semiconj
    (ergodic_circleMulMap (le_refl 2)) continuous_fullLogisticMap.measurable
    semiconj_circleToLogisticMap

/-- Ergodicity of `Dynamics.logisticMap 4` with respect to `Dynamics.arcsineMeasure`. -/
theorem ergodic_logisticFour_arcsineMeasure :
    Ergodic (logisticMap 4) arcsineMeasure := by
  simpa only [fullLogisticMap_def] using ergodic_fullLogisticMap_arcsineMeasure

end Ergodicity

section DensityBridgeAndSymmetry

/-- **Affine centering pushforward**: pushing `Dynamics.arcsineMeasure` forward along
$x \mapsto 2 x - 1$ yields the equilibrium (Chebyshev) arcsine probability measure
`ProbabilityTheory.equilibriumArcsineMeasure` on $[-1, 1]$. -/
theorem map_two_mul_sub_one_arcsineMeasure :
    arcsineMeasure.map (fun x : ℝ ↦ 2 * x - 1) = ProbabilityTheory.equilibriumArcsineMeasure := by
  have hlin_meas : Measurable (fun x : ℝ ↦ 2 * x - 1) := by fun_prop
  have hU_meas : Measurable ulamVonNeumannMap := continuous_ulamVonNeumannMap.measurable
  have : IsFiniteMeasure (arcsineMeasure.map (fun x : ℝ ↦ 2 * x - 1)) :=
    Measure.isFiniteMeasure_map _ _
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f ↦ ?_
  have hf_lin : Continuous (fun x : ℝ ↦ f (2 * x - 1)) := f.continuous.comp (by fun_prop)
  rw [integral_map hlin_meas.aemeasurable f.continuous.aestronglyMeasurable, arcsineMeasure_def,
    integral_map hU_meas.aemeasurable hf_lin.aestronglyMeasurable]
  have hsimp : (fun t : ℝ ↦ f (2 * ulamVonNeumannMap t - 1)) =
      fun t : ℝ ↦ f (Real.cos (Real.pi * (1 - t))) := by
    ext t
    rw [ulamVonNeumannMap_eq_one_sub_cos, show Real.pi * (1 - t) = Real.pi - Real.pi * t by ring,
      Real.cos_pi_sub]
    congr 1
    ring
  rw [hsimp, Measure.restrict_congr_set (Ioc_ae_eq_Icc (a := (0 : ℝ)) (b := 1)).symm,
    ← intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
  have hsub1 := intervalIntegral.integral_comp_sub_left
    (fun u : ℝ ↦ f (Real.cos (Real.pi * u))) 1 (a := (0 : ℝ)) (b := 1)
  rw [sub_self, sub_zero] at hsub1
  rw [hsub1]
  have hsub2 := intervalIntegral.integral_comp_mul_left
    (fun θ : ℝ ↦ f (Real.cos θ)) Real.pi_ne_zero (a := (0 : ℝ)) (b := 1)
  rw [mul_zero, mul_one, smul_eq_mul] at hsub2
  rw [hsub2, ProbabilityTheory.integral_equilibriumArcsineMeasure_eq_integral_cos]

/-- **Measure identification bridge**: the dynamical arcsine measure `Dynamics.arcsineMeasure`
agrees identically with the probabilistic Beta$(1/2, 1/2)$ arcsine measure
`TauCeti.Probability.arcsineMeasure`. -/
theorem arcsineMeasure_eq_tauCeti :
    arcsineMeasure = TauCeti.Probability.arcsineMeasure := by
  have heq : arcsineMeasure.map (fun x : ℝ ↦ 2 * x - 1) =
      TauCeti.Probability.arcsineMeasure.map (fun x : ℝ ↦ 2 * x - 1) :=
    map_two_mul_sub_one_arcsineMeasure.trans
      ProbabilityTheory.equilibriumArcsineMeasure_eq_map_arcsineMeasure
  have hinv_meas : Measurable (fun y : ℝ ↦ (y + 1) / 2) := by fun_prop
  have hlin_meas : Measurable (fun x : ℝ ↦ 2 * x - 1) := by fun_prop
  have hcomp : (fun y : ℝ ↦ (y + 1) / 2) ∘ (fun x : ℝ ↦ 2 * x - 1) = id := by
    ext x; dsimp; ring
  have hmap := congrArg (Measure.map (fun y : ℝ ↦ (y + 1) / 2)) heq
  rwa [Measure.map_map hinv_meas hlin_meas, Measure.map_map hinv_meas hlin_meas, hcomp,
    Measure.map_id, Measure.map_id] at hmap

/-- **Explicit Lebesgue density of `Dynamics.arcsineMeasure`**: on $(0, 1)$,
$\mu_{\mathrm{arc}}$ has density $x \mapsto (\pi \sqrt{x(1 - x)})^{-1}$ with respect to
Lebesgue measure. -/
theorem arcsineMeasure_eq_withDensity :
    arcsineMeasure = (volume.restrict (Ioo (0 : ℝ) 1)).withDensity
      fun x ↦ ENNReal.ofReal ((Real.pi * Real.sqrt (x * (1 - x)))⁻¹) := by
  rw [arcsineMeasure_eq_tauCeti, TauCeti.Probability.arcsineMeasure_eq_betaMeasure,
    TauCeti.Probability.betaMeasure_eq_withDensity_restrict_Ioo]
  refine withDensity_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  have hbeta : ProbabilityTheory.beta (1 / 2) (1 / 2) = Real.pi := by
    rw [ProbabilityTheory.beta, Real.Gamma_one_half_eq]
    norm_num
    rw [Real.mul_self_sqrt Real.pi_pos.le]
  have hx0 : 0 < x := hx.1
  have hx1 : 0 < 1 - x := sub_pos.mpr hx.2
  rw [ProbabilityTheory.betaPDF, ProbabilityTheory.betaPDFReal, ite_eq_left ⟨hx0, hx.2⟩, hbeta]
  congr 1
  rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg hx0.le,
    Real.rpow_neg hx1.le, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow,
    Real.sqrt_mul hx0.le, mul_inv, mul_inv, one_div]
  ring

/-- Reflection symmetry of `Dynamics.arcsineMeasure` under $x \mapsto 1 - x$. -/
theorem measurePreserving_one_sub_arcsineMeasure :
    MeasurePreserving (fun x : ℝ ↦ 1 - x) arcsineMeasure arcsineMeasure := by
  have hmeas_sub : Measurable (fun x : ℝ ↦ 1 - x) := by fun_prop
  have hmeas_U : Measurable ulamVonNeumannMap := continuous_ulamVonNeumannMap.measurable
  refine ⟨hmeas_sub, ?_⟩
  rw [arcsineMeasure_def, Measure.map_map hmeas_sub hmeas_U,
    show (fun x : ℝ ↦ 1 - x) ∘ ulamVonNeumannMap =
      ulamVonNeumannMap ∘ (fun t : ℝ ↦ 1 - t) from
      funext fun t ↦ (ulamVonNeumannMap_one_sub t).symm,
    ← Measure.map_map hmeas_U hmeas_sub]
  congr 1
  ext s hs
  rw [Measure.map_apply hmeas_sub hs, Measure.restrict_apply (hmeas_sub hs),
    Measure.restrict_apply hs]
  have hpre : (fun t : ℝ ↦ 1 - t) ⁻¹' s ∩ Icc (0 : ℝ) 1 =
      (fun t : ℝ ↦ 1 - t) ⁻¹' (s ∩ Icc (0 : ℝ) 1) := by
    ext t
    simp only [mem_inter_iff, mem_preimage, mem_Icc]
    exact ⟨fun ⟨ht, h0, h1⟩ ↦ ⟨ht, by linarith, by linarith⟩,
      fun ⟨ht, h0, h1⟩ ↦ ⟨ht, by linarith, by linarith⟩⟩
  rw [hpre]
  have haff : (fun t : ℝ ↦ 1 - t) =
      (fun u : ℝ ↦ u + 1) ∘ (fun t : ℝ ↦ (-1 : ℝ) • t) := by
    ext t; simp only [comp_apply, smul_eq_mul]; ring
  rw [haff, preimage_comp, Measure.addHaar_preimage_smul volume (by norm_num : (-1 : ℝ) ≠ 0),
    measure_preimage_add_right]
  norm_num

end DensityBridgeAndSymmetry

section CenteredMoments

/-- Algebraic recurrence in centered coordinates $u(x) = 2x - 1$:
$2 L_4(x) - 1 = 1 - 2 (2x - 1)^2$ for all $x \in \mathbb{R}$. -/
theorem two_mul_fullLogisticMap_sub_one (x : ℝ) :
    2 * fullLogisticMap x - 1 = 1 - 2 * (2 * x - 1) ^ 2 := by
  rw [fullLogisticMap_apply]
  ring

private lemma integral_centered_arcsineMeasure (g : ℝ → ℝ) (hg : Continuous g) :
    ∫ x, g (2 * x - 1) ∂arcsineMeasure =
      ∫ u, g u ∂ProbabilityTheory.equilibriumArcsineMeasure := by
  have hlin_meas : Measurable (fun x : ℝ ↦ 2 * x - 1) := by fun_prop
  rw [← map_two_mul_sub_one_arcsineMeasure,
    integral_map hlin_meas.aemeasurable hg.aestronglyMeasurable]

/-- First centered moment of `Dynamics.arcsineMeasure`:
$\int (2x - 1)\, d\mu_{\mathrm{arc}}(x) = 0$. -/
theorem integral_two_mul_sub_one_arcsineMeasure :
    ∫ x, (2 * x - 1) ∂arcsineMeasure = 0 := by
  simpa using integral_centered_arcsineMeasure id continuous_id

/-- Second centered moment of `Dynamics.arcsineMeasure`:
$\int (2x - 1)^2\, d\mu_{\mathrm{arc}}(x) = 1 / 2$. -/
theorem integral_two_mul_sub_one_sq_arcsineMeasure :
    ∫ x, (2 * x - 1) ^ 2 ∂arcsineMeasure = 1 / 2 := by
  rw [integral_centered_arcsineMeasure (fun u : ℝ ↦ u ^ 2) (by fun_prop)]
  exact ProbabilityTheory.integral_sq_equilibriumArcsineMeasure

/-- Fourth centered moment of `Dynamics.arcsineMeasure`:
$\int (2x - 1)^4\, d\mu_{\mathrm{arc}}(x) = 3 / 8$. -/
theorem integral_two_mul_sub_one_pow_four_arcsineMeasure :
    ∫ x, (2 * x - 1) ^ 4 ∂arcsineMeasure = 3 / 8 := by
  rw [integral_centered_arcsineMeasure (fun u : ℝ ↦ u ^ 4) (by fun_prop)]
  exact ProbabilityTheory.integral_pow_four_equilibriumArcsineMeasure

/-- One-step nonlinear correlation under `Dynamics.fullLogisticMap` and `Dynamics.arcsineMeasure`:
$\int (2x - 1)^2 (2 L_4(x) - 1)\, d\mu_{\mathrm{arc}}(x) = -1 / 4$. -/
theorem integral_two_mul_sub_one_sq_mul_fullLogisticMap_arcsineMeasure :
    ∫ x, (2 * x - 1) ^ 2 * (2 * fullLogisticMap x - 1) ∂arcsineMeasure = -(1 / 4) := by
  have hrew : (fun x : ℝ ↦ (2 * x - 1) ^ 2 * (2 * fullLogisticMap x - 1)) =
      fun x : ℝ ↦ (2 * x - 1) ^ 2 - 2 * (2 * x - 1) ^ 4 := by
    ext x
    rw [two_mul_fullLogisticMap_sub_one]
    ring
  rw [hrew, integral_centered_arcsineMeasure (fun u : ℝ ↦ u ^ 2 - 2 * u ^ 4) (by fun_prop),
    integral_sub (ProbabilityTheory.integrable_pow_equilibriumArcsineMeasure 2)
      ((ProbabilityTheory.integrable_pow_equilibriumArcsineMeasure 4).const_mul 2),
    integral_const_mul, ProbabilityTheory.integral_sq_equilibriumArcsineMeasure,
    ProbabilityTheory.integral_pow_four_equilibriumArcsineMeasure]
  norm_num

end CenteredMoments

section SharpnessWitnesses

private lemma arcsineMeasure_Icc_zero_half :
    arcsineMeasure (Icc (0 : ℝ) (1 / 2)) = ENNReal.ofReal (1 / 2) := by
  rw [arcsineMeasure_def,
    Measure.map_apply continuous_ulamVonNeumannMap.measurable measurableSet_Icc,
    Measure.restrict_apply (continuous_ulamVonNeumannMap.measurable measurableSet_Icc)]
  have hpre : ulamVonNeumannMap ⁻¹' Icc (0 : ℝ) (1 / 2) ∩ Icc (0 : ℝ) 1 = Icc (0 : ℝ) (1 / 2) := by
    ext t
    simp only [mem_inter_iff, mem_preimage, mem_Icc]
    refine ⟨fun ⟨⟨_, hle⟩, ht0, ht1⟩ ↦ ⟨ht0, ?_⟩, fun ⟨ht0, ht1⟩ ↦ ?_⟩
    · by_contra hgt
      push Not at hgt
      have hlt := strictMonoOn_ulamVonNeumannMap
        ⟨by norm_num, by norm_num⟩ ⟨ht0, ht1⟩ hgt
      rw [ulamVonNeumannMap_half] at hlt
      exact not_lt_of_ge hle hlt
    · refine ⟨⟨(ulamVonNeumannMap_mem_unitInterval t).1, ?_⟩, ht0, by linarith⟩
      rcases eq_or_lt_of_le ht1 with rfl | hlt
      · rw [ulamVonNeumannMap_half]
      · exact (strictMonoOn_ulamVonNeumannMap ⟨ht0, by linarith⟩
          ⟨by norm_num, by norm_num⟩ hlt).le.trans_eq ulamVonNeumannMap_half
  rw [hpre, Real.volume_Icc, sub_zero]

/-- **Sharpness witness (identity map)**: the identity map on $\mathbb{R}$ preserves
`Dynamics.arcsineMeasure` but is not ergodic, since $[0, 1/2]$ is invariant of measure $1/2$. -/
theorem not_ergodic_id_arcsineMeasure :
    ¬ Ergodic (id : ℝ → ℝ) arcsineMeasure := by
  intro herg
  have hinv : (id : ℝ → ℝ) ⁻¹' Icc (0 : ℝ) (1 / 2) =ᵐ[arcsineMeasure] Icc (0 : ℝ) (1 / 2) := by
    rw [preimage_id]
  rcases herg.prob_eq_zero_or_one measurableSet_Icc.nullMeasurableSet hinv with h0 | h1
  · rw [arcsineMeasure_Icc_zero_half] at h0
    exact (ENNReal.ofReal_pos.mpr (by norm_num : (0 : ℝ) < 1 / 2)).ne' h0
  · rw [arcsineMeasure_Icc_zero_half, ← ENNReal.ofReal_one] at h1
    have hhalf : (1 / 2 : ℝ) = 1 :=
      (ENNReal.ofReal_eq_ofReal_iff (by norm_num) zero_le_one).mp h1
    norm_num at hhalf

/-- **Sharpness witness ($r = 0$)**: the degenerate logistic map `Dynamics.logisticMap 0`
(identically zero) is not ergodic with respect to `Dynamics.arcsineMeasure`, as it does not
preserve `Dynamics.arcsineMeasure`. -/
theorem not_ergodic_logisticMap_zero_arcsineMeasure :
    ¬ Ergodic (logisticMap 0) arcsineMeasure := by
  intro herg
  have hpre : logisticMap 0 ⁻¹' Icc (0 : ℝ) (1 / 2) = univ :=
    eq_univ_iff_forall.mpr fun x ↦ by
      rw [mem_preimage, logisticMap_apply, zero_mul, zero_mul]
      exact ⟨le_rfl, by norm_num⟩
  have hmeas := herg.measure_preimage (s := Icc (0 : ℝ) (1 / 2))
    measurableSet_Icc.nullMeasurableSet
  rw [hpre, measure_univ, arcsineMeasure_Icc_zero_half, ← ENNReal.ofReal_one] at hmeas
  have hhalf : (1 : ℝ) = 1 / 2 :=
    (ENNReal.ofReal_eq_ofReal_iff zero_le_one (by norm_num)).mp hmeas
  norm_num at hhalf

end SharpnessWitnesses

end Dynamics
