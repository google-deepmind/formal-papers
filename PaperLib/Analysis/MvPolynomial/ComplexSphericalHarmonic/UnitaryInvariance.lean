module

public import PaperLib.Analysis.MvPolynomial.ComplexSphericalHarmonic.SphericalBasis
public import TauCeti.Analysis.Matrix.EuclideanLin

import PaperLib.Analysis.SeveralComplexVariables.InvariantHarmonic.SphericalIntegrals
import Mathlib.Analysis.SpecialFunctions.PolarCoord

/-!
# Slice Integration, Unitary Group Action, and Density on the Complex Sphere

Complex sphere slice integration for functions of a complex inner product `⟪ξ, η⟫_ℂ` against
`TauCeti.Probability.uniformSphereMeasure`, bihomogeneous spherical polynomial subspaces
`bihomogeneousSphereSubmodule` with their finite orthogonal bigraded harmonic decomposition and
uniform Stone–Weierstrass density in `C(S^{2n-1}, ℂ)`, and the transitive, measure-preserving
action of the unitary group `Matrix.unitaryGroup (Fin n) ℂ` on `S^{2n-1}` intertwining the
complex Laplacian and leaving every bihomogeneous and biharmonic spherical subspace invariant.

## Main declarations

* `MvPolynomial.map_re_im_inner_uniformSphereMeasure_eq_withDensity`,
  `MvPolynomial.integral_complexSphere_coord_eq`,
  `MvPolynomial.integral_complexSphere_firstCoord_eq`
* `MvPolynomial.biharmonicSphereSubmodule_def`, `MvPolynomial.mem_biharmonicSphereSubmodule_iff`,
  `MvPolynomial.bihomogeneousSphereSubmodule`, `MvPolynomial.finrank_bihomogeneousSphereSubmodule`,
  `MvPolynomial.bihomogeneousSphereSubmodule_eq_iSup_biharmonic`,
  `MvPolynomial.integral_star_biharmonicSphere_mul_uniformSphereMeasure_eq_zero_of_ne`,
  `MvPolynomial.iSupIndep_biharmonicSphereSubmodule`,
  `MvPolynomial.iSupIndep_biharmonicSphere_decomp`,
  `MvPolynomial.dense_iSup_biharmonicSphereSubmodule`
* `MvPolynomial.isPretransitive_unitaryGroup_sphere`,
  `MvPolynomial.measurePreserving_unitaryGroup_smul`,
  `MvPolynomial.unitaryPolyComp`, `MvPolynomial.evalComplexConj_unitaryPolyComp`,
  `MvPolynomial.complexSphereEval_unitaryPolyComp`,
  `MvPolynomial.unitaryPolyComp_mem_bihomogeneousSubmodule`,
  `MvPolynomial.complexLaplacian_unitaryPolyComp`,
  `MvPolynomial.unitaryPolyComp_mem_biharmonicSubmodule`,
  `MvPolynomial.bihomogeneousSphereSubmodule_unitary_invariant`,
  `MvPolynomial.biharmonicSphereSubmodule_unitary_invariant`
* `MvPolynomial.integral_complexSphere_coord_one_two`,
  `MvPolynomial.unitaryInvariance_nontrivial_witness`

## References

* Andreas Defant, Daniel Galicer, Martín Mansilla, Mieczysław Mastyło, Santiago Muro,
  *Ryll-Wojtaszczyk Formulas for bihomogeneous polynomials on the sphere*, arXiv:2411.12579
  (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory Metric ProbabilityTheory Set
open scoped ComplexConjugate ENNReal Matrix

namespace MvPolynomial

/-! ### Section 1: Complex sphere slice integration -/

section SliceIntegration

private lemma beta_half_prod_eq {n : ℕ} (hn : 2 ≤ n) :
    beta (1 / 2) (((2 * n : ℝ) - 1) / 2) * beta (1 / 2) ((n : ℝ) - 1) =
      Real.pi / ((n : ℝ) - 1) := by
  have hn2 : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn
  have ha : (0 : ℝ) < ((2 * n : ℝ) - 1) / 2 := by linarith
  have hb : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hGn : Real.Gamma (n : ℝ) = ((n : ℝ) - 1) * Real.Gamma ((n : ℝ) - 1) := by
    have h1 := Real.Gamma_add_one hb.ne'; rwa [show ((n : ℝ) - 1) + 1 = (n : ℝ) by ring] at h1
  rw [ProbabilityTheory.beta, ProbabilityTheory.beta, Real.Gamma_one_half_eq,
    show (1 / 2 : ℝ) + ((2 * n : ℝ) - 1) / 2 = (n : ℝ) by ring,
    show (1 / 2 : ℝ) + ((n : ℝ) - 1) = ((2 * n : ℝ) - 1) / 2 by ring, hGn]
  field_simp [(Real.Gamma_pos_of_pos ha).ne', (Real.Gamma_pos_of_pos hb).ne', hb.ne']
  linarith [Real.mul_self_sqrt Real.pi_pos.le]

private lemma disk_density_pointwise {n : ℕ} (hn : 2 ≤ n) {x u : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    let a : ℝ := ((2 * n : ℝ) - 1) / 2
    let b : ℝ := (n : ℝ) - 1
    let c : ℝ := Real.sqrt (1 - x ^ 2)
    ENNReal.ofReal ((1 - x ^ 2) ^ (a - 1) / beta (1 / 2) a) *
        (ENNReal.ofReal c⁻¹ *
          (Ioo (-1 : ℝ) 1).indicator
            (fun z ↦ ENNReal.ofReal ((1 - z ^ 2) ^ (b - 1) / beta (1 / 2) b)) (c⁻¹ * u)) =
      if x ^ 2 + u ^ 2 < 1 then
        ENNReal.ofReal ((((n : ℝ) - 1) / Real.pi) * (1 - x ^ 2 - u ^ 2) ^ (n - 2))
      else 0 := by
  intro a b c
  have hn2 : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn
  have ha : 0 < a := by dsimp only [a]; linarith
  have hb : 0 < b := by dsimp only [b]; linarith
  have hba : 0 < beta (1 / 2) a := beta_pos (by norm_num) ha
  have hbb : 0 < beta (1 / 2) b := beta_pos (by norm_num) hb
  have h1x : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
  have hc : 0 < c := Real.sqrt_pos.mpr h1x
  have hc2 : c ^ 2 = 1 - x ^ 2 := Real.sq_sqrt h1x.le
  have hmem_iff : c⁻¹ * u ∈ Ioo (-1 : ℝ) 1 ↔ x ^ 2 + u ^ 2 < 1 := by
    rw [mem_Ioo, ← abs_lt, abs_mul, abs_inv, abs_of_pos hc, inv_mul_lt_iff₀ hc, mul_one,
      ← sq_lt_sq₀ (abs_nonneg u) hc.le, sq_abs, hc2]
    constructor <;> intro h <;> linarith
  by_cases hdisk : x ^ 2 + u ^ 2 < 1
  · have hmem : c⁻¹ * u ∈ Ioo (-1 : ℝ) 1 := hmem_iff.mpr hdisk
    rw [indicator_of_mem hmem, ite_eq_left hdisk]
    have h1y : 0 < 1 - (c⁻¹ * u) ^ 2 := by nlinarith [hmem.1, hmem.2]
    have hpow_a : (1 - x ^ 2) ^ (a - 1) * c⁻¹ = (1 - x ^ 2) ^ (n - 2) := by
      have hcinv : c⁻¹ = (1 - x ^ 2) ^ (-(1 / 2 : ℝ)) := by
        dsimp only [c]; rw [Real.rpow_neg h1x.le, Real.sqrt_eq_rpow]
      rw [hcinv, ← Real.rpow_add h1x, ← Real.rpow_natCast (1 - x ^ 2) (n - 2), Nat.cast_sub hn]
      congr 1; dsimp only [a]; push_cast; ring
    have hpow_b : (1 - (c⁻¹ * u) ^ 2) ^ (b - 1) = (1 - (c⁻¹ * u) ^ 2) ^ (n - 2) := by
      rw [← Real.rpow_natCast (1 - (c⁻¹ * u) ^ 2) (n - 2), Nat.cast_sub hn]
      congr 1; dsimp only [b]; push_cast; ring
    have hprod_pow : (1 - x ^ 2) ^ (n - 2) * (1 - (c⁻¹ * u) ^ 2) ^ (n - 2) =
        (1 - x ^ 2 - u ^ 2) ^ (n - 2) := by
      rw [← mul_pow]; congr 1
      rw [mul_pow, inv_pow, hc2]; field_simp [h1x.ne']
    have hconst : (beta (1 / 2) a * beta (1 / 2) b)⁻¹ = ((n : ℝ) - 1) / Real.pi := by
      rw [beta_half_prod_eq hn, inv_div]
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    calc (1 - x ^ 2) ^ (a - 1) / beta (1 / 2) a *
          (c⁻¹ * ((1 - (c⁻¹ * u) ^ 2) ^ (b - 1) / beta (1 / 2) b))
      _ = (beta (1 / 2) a * beta (1 / 2) b)⁻¹ *
          (((1 - x ^ 2) ^ (a - 1) * c⁻¹) * (1 - (c⁻¹ * u) ^ 2) ^ (b - 1)) := by ring
      _ = (((n : ℝ) - 1) / Real.pi) * (1 - x ^ 2 - u ^ 2) ^ (n - 2) := by
          rw [hconst, hpow_a, hpow_b, hprod_pow]
  · rw [indicator_of_notMem (mt hmem_iff.mp hdisk), ite_eq_right hdisk, mul_zero, mul_zero]

/-- Explicit planar Lebesgue density of the joint law of `(Re ⟪ξ, η⟫_ℂ, Im ⟪ξ, η⟫_ℂ)` for a
uniform unit vector `η ∈ S^{2n-1} ⊂ ℂⁿ` (`n ≥ 2`) and any unit vector `ξ ∈ S^{2n-1}`: supported on
the open unit disk `{x² + y² < 1}` with density `((n - 1) / π) (1 - x² - y²)^(n - 2)`. -/
theorem map_re_im_inner_uniformSphereMeasure_eq_withDensity {n : ℕ} (hn : 2 ≤ n)
    (ξ : sphere (0 : EuclideanSpace ℂ (Fin n)) 1) :
    (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℂ (Fin n))).map
        (fun η : sphere (0 : EuclideanSpace ℂ (Fin n)) 1 ↦
          ((inner ℂ (ξ : EuclideanSpace ℂ (Fin n)) (η : EuclideanSpace ℂ (Fin n))).re,
            (inner ℂ (ξ : EuclideanSpace ℂ (Fin n)) (η : EuclideanSpace ℂ (Fin n))).im)) =
      (volume : Measure (ℝ × ℝ)).withDensity fun q : ℝ × ℝ ↦
        if q.1 ^ 2 + q.2 ^ 2 < 1 then
          ENNReal.ofReal ((((n : ℝ) - 1) / Real.pi) * (1 - q.1 ^ 2 - q.2 ^ 2) ^ (n - 2))
        else 0 := by
  have hn2 : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn
  let a : ℝ := ((2 * n : ℝ) - 1) / 2
  let b : ℝ := (n : ℝ) - 1
  have ha : 0 < a := by dsimp only [a]; linarith
  have hb : 0 < b := by dsimp only [b]; linarith
  have := isProbabilityMeasureBeta ha ha
  have := isProbabilityMeasureBeta hb hb
  let μa : Measure ℝ := (betaMeasure a a).map (fun t ↦ -1 + 2 * t)
  let μb : Measure ℝ := (betaMeasure b b).map (fun t ↦ -1 + 2 * t)
  have : IsProbabilityMeasure μa :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
  have : IsProbabilityMeasure μb :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
  let wa : ℝ → ℝ≥0∞ := (Ioo (-1 : ℝ) 1).indicator fun z ↦
    ENNReal.ofReal ((1 - z ^ 2) ^ (a - 1) / beta (1 / 2) a)
  let wb : ℝ → ℝ≥0∞ := (Ioo (-1 : ℝ) 1).indicator fun z ↦
    ENNReal.ofReal ((1 - z ^ 2) ^ (b - 1) / beta (1 / 2) b)
  let ρ : ℝ × ℝ → ℝ≥0∞ := fun q ↦
    if q.1 ^ 2 + q.2 ^ 2 < 1 then
      ENNReal.ofReal ((((n : ℝ) - 1) / Real.pi) * (1 - q.1 ^ 2 - q.2 ^ 2) ^ (n - 2))
    else 0
  have hwa : Measurable wa := Measurable.indicator (by fun_prop) measurableSet_Ioo
  have hwb : Measurable wb := Measurable.indicator (by fun_prop) measurableSet_Ioo
  have hρ : Measurable ρ := Measurable.ite
    (measurableSet_lt (by fun_prop) measurable_const) (by fun_prop) measurable_const
  rw [PaperLib.Complex.map_re_im_inner_uniformSphereMeasure hn (norm_eq_of_mem_sphere ξ)]
  ext s hs
  let combine : ℝ × ℝ → ℝ × ℝ := fun p ↦ (p.1, Real.sqrt (1 - p.1 ^ 2) * p.2)
  have hcomb : Measurable combine := by fun_prop
  rw [Measure.map_apply hcomb hs, withDensity_apply _ hs,
    ← lintegral_indicator_one (hs.preimage hcomb)]
  have hcomp_ind : (combine ⁻¹' s).indicator (1 : ℝ × ℝ → ℝ≥0∞) =
      fun p ↦ s.indicator 1 (combine p) := by
    ext p; by_cases hp : combine p ∈ s <;> simp [hp]
  change ∫⁻ p, (combine ⁻¹' s).indicator 1 p ∂(μa.prod μb) = ∫⁻ a in s, ρ a ∂volume
  rw [hcomp_ind, lintegral_prod (fun p ↦ s.indicator 1 (combine p))
    ((measurable_one.indicator hs).comp hcomb).aemeasurable]
  simp_rw [show μa = volume.withDensity wa from
      TauCeti.Probability.betaMeasure_map_centered_eq_withDensity a,
    show μb = volume.withDensity wb from
      TauCeti.Probability.betaMeasure_map_centered_eq_withDensity b]
  have hmeas_inner : Measurable (fun x : ℝ ↦
      ∫⁻ y, s.indicator 1 (combine (x, y)) ∂volume.withDensity wb) :=
    Measurable.lintegral_prod_right' ((measurable_one.indicator hs).comp hcomb)
  rw [lintegral_withDensity_eq_lintegral_mul _ hwa hmeas_inner]
  simp only [Pi.mul_apply]
  have hinner : ∀ x : ℝ, wa x * (∫⁻ y, s.indicator 1 (combine (x, y)) ∂volume.withDensity wb) =
      ∫⁻ u, ρ (x, u) * s.indicator 1 (x, u) ∂volume := fun x ↦ by
    by_cases hx : x ∈ Ioo (-1 : ℝ) 1
    · have h1x : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
      let c : ℝ := Real.sqrt (1 - x ^ 2)
      have hc : 0 < c := Real.sqrt_pos.mpr h1x
      have hsec : Measurable (fun y : ℝ ↦ s.indicator (1 : ℝ × ℝ → ℝ≥0∞) (x, c * y)) :=
        (measurable_one.indicator hs).comp
          (measurable_const.prodMk (measurable_const.mul measurable_id))
      rw [lintegral_withDensity_eq_lintegral_mul _ hwb hsec]
      simp only [Pi.mul_apply]
      let g : ℝ → ℝ≥0∞ := fun u ↦ wb (c⁻¹ * u) * s.indicator 1 (x, u)
      have hg_meas : Measurable g :=
        (hwb.comp (measurable_const.mul measurable_id)).mul
          ((measurable_one.indicator hs).comp (measurable_const.prodMk measurable_id))
      have hsub : (fun y : ℝ ↦ wb y * s.indicator 1 (x, c * y)) = fun y ↦ g (c * y) := by
        ext y; simp only [g, inv_mul_cancel_left₀ hc.ne']
      rw [hsub, ← lintegral_map hg_meas (measurable_const_mul c), Real.map_volume_mul_left hc.ne',
        abs_inv, abs_of_pos hc, lintegral_smul_measure, smul_eq_mul,
        ← lintegral_const_mul _ hg_meas, ← lintegral_const_mul _ (hg_meas.const_mul _)]
      refine lintegral_congr fun u ↦ ?_
      dsimp only [wa, wb, ρ, g, a, b, c]
      rw [indicator_of_mem hx, ← mul_assoc, ← mul_assoc, mul_assoc (ENNReal.ofReal _),
        disk_density_pointwise hn hx]
    · have hnodisk : ∀ u : ℝ, ¬ (x ^ 2 + u ^ 2 < 1) := fun u hlt ↦ hx <| by
        rw [mem_Ioo, ← abs_lt, ← sq_lt_sq₀ (abs_nonneg x) zero_le_one, one_pow, sq_abs]
        nlinarith [sq_nonneg u]
      rw [show wa x = 0 from indicator_of_notMem hx _, zero_mul]
      exact (lintegral_eq_zero_iff ((hρ.comp (measurable_const.prodMk measurable_id)).mul
        ((measurable_one.indicator hs).comp (measurable_const.prodMk measurable_id)))).mpr
        (Filter.Eventually.of_forall fun u ↦ by simp [ρ, hnodisk u]) |>.symm
  simp_rw [hinner]
  rw [← lintegral_prod (fun q : ℝ × ℝ ↦ ρ q * s.indicator 1 q)
      (hρ.mul (measurable_one.indicator hs)).aemeasurable,
    ← Measure.volume_eq_prod, ← lintegral_indicator hs]
  exact lintegral_congr fun q ↦ by by_cases hq : q ∈ s <;> simp [hq]

/-- **Complex sphere slice integration**: for `n ≥ 2`, any unit vector `ξ ∈ S^{2n-1} ⊂ ℂⁿ`, any
real normed space `E`, and any continuous `f : ℂ → E`, the uniform spherical average of
`η ↦ f (⟪ξ, η⟫_ℂ)` equals `((n - 1) / π)` times the polar integral of
`(1 - r²) ^ (n - 2) * r • f (r e^{i θ})` over `(r, θ) ∈ [0, 1] × [-π, π]`. -/
theorem integral_complexSphere_coord_eq {n : ℕ} (hn : 2 ≤ n)
    (ξ : sphere (0 : EuclideanSpace ℂ (Fin n)) 1)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℂ → E} (hf : Continuous f) :
    ∫ η : sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
        f (inner ℂ (ξ : EuclideanSpace ℂ (Fin n)) (η : EuclideanSpace ℂ (Fin n)))
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℂ (Fin n)) =
      (((n : ℝ) - 1) / Real.pi) •
        ∫ r in (0 : ℝ)..1, ∫ θ in (-Real.pi)..Real.pi,
          ((1 - r ^ 2) ^ (n - 2) * r) • f ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := by
  have hn2 : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn
  let g : ℝ × ℝ → E := fun q ↦ f (Complex.equivRealProdCLM.symm q)
  have hg_cont : Continuous g := hf.comp Complex.equivRealProdCLM.symm.continuous
  let obs : sphere (0 : EuclideanSpace ℂ (Fin n)) 1 → ℝ × ℝ := fun η ↦
    ((inner ℂ (ξ : EuclideanSpace ℂ (Fin n)) (η : EuclideanSpace ℂ (Fin n))).re,
      (inner ℂ (ξ : EuclideanSpace ℂ (Fin n)) (η : EuclideanSpace ℂ (Fin n))).im)
  have hobs_meas : Measurable obs :=
    (Complex.continuous_re.comp ((innerSL ℂ (ξ : EuclideanSpace ℂ (Fin n))).continuous.comp
      continuous_subtypeVal)).measurable.prodMk
      (Complex.continuous_im.comp ((innerSL ℂ (ξ : EuclideanSpace ℂ (Fin n))).continuous.comp
        continuous_subtypeVal)).measurable
  let ρ : ℝ × ℝ → ℝ≥0∞ := fun q ↦
    if q.1 ^ 2 + q.2 ^ 2 < 1 then
      ENNReal.ofReal ((((n : ℝ) - 1) / Real.pi) * (1 - q.1 ^ 2 - q.2 ^ 2) ^ (n - 2))
    else 0
  have hρ_meas : Measurable ρ := Measurable.ite
    (measurableSet_lt (by fun_prop) measurable_const) (by fun_prop) measurable_const
  have hρ_lt : ∀ᵐ q ∂(volume : Measure (ℝ × ℝ)), ρ q < ⊤ :=
    Filter.Eventually.of_forall fun q ↦ by dsimp only [ρ]; split_ifs <;> simp
  rw [show (fun η : sphere (0 : EuclideanSpace ℂ (Fin n)) 1 ↦
      f (inner ℂ (ξ : EuclideanSpace ℂ (Fin n)) (η : EuclideanSpace ℂ (Fin n)))) =
      fun η ↦ g (obs η) from rfl,
    ← integral_map hobs_meas.aemeasurable hg_cont.aestronglyMeasurable,
    map_re_im_inner_uniformSphereMeasure_eq_withDensity hn ξ,
    integral_withDensity_eq_integral_toReal_smul hρ_meas hρ_lt]
  let h : ℝ × ℝ → E := fun q ↦
    if q.1 ^ 2 + q.2 ^ 2 < 1 then (1 - q.1 ^ 2 - q.2 ^ 2) ^ (n - 2) • g q else 0
  have hpull : (fun q : ℝ × ℝ ↦ (ρ q).toReal • g q) =
      fun q ↦ (((n : ℝ) - 1) / Real.pi) • h q := by
    ext q; dsimp only [ρ, h]; split_ifs with hq
    · rw [ENNReal.toReal_ofReal (mul_nonneg (div_nonneg (by linarith) Real.pi_pos.le)
        (pow_nonneg (by linarith) _)), mul_smul]
    · simp
  rw [hpull, integral_smul]; congr 1
  rw [← integral_comp_polarCoord_symm h]
  let F : ℝ × ℝ → E := fun p ↦
    ((1 - p.1 ^ 2) ^ (n - 2) * p.1) • f ((p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I))
  have hF_cont : Continuous F :=
    (show Continuous (fun p : ℝ × ℝ ↦ (1 - p.1 ^ 2) ^ (n - 2) * p.1) by fun_prop).smul
      (hf.comp (by fun_prop))
  have hpolar_eq : ∀ p ∈ polarCoord.target,
      p.1 • h (polarCoord.symm p) =
        (Ioo (0 : ℝ) 1 ×ˢ Ioo (-Real.pi) Real.pi).indicator F p := fun p hp ↦ by
    have hnorm : (polarCoord.symm p).1 ^ 2 + (polarCoord.symm p).2 ^ 2 = p.1 ^ 2 := by
      simp only [polarCoord_symm_apply]
      linear_combination p.1 ^ 2 * Real.sin_sq_add_cos_sq p.2
    have hmem_iff : p.1 ^ 2 < 1 ↔ p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (-Real.pi) Real.pi := by
      have hr0 : 0 < p.1 := hp.1
      simp only [mem_prod, mem_Ioo, hr0, hp.2, true_and, and_true]
      rw [← sq_lt_sq₀ hr0.le zero_le_one, one_pow]
    dsimp only [h]; rw [hnorm]
    by_cases hr1 : p.1 ^ 2 < 1
    · rw [ite_eq_left hr1, indicator_of_mem (hmem_iff.mp hr1)]
      have harg : Complex.equivRealProdCLM.symm (polarCoord.symm p) =
          (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I) := by
        apply Complex.ext <;>
          simp [polarCoord_symm_apply, Complex.equivRealProdCLM_symm_apply, Complex.exp_mul_I]
      dsimp only [g, F]
      rw [harg, smul_smul, mul_comm p.1, show 1 - (polarCoord.symm p).1 ^ 2 -
        (polarCoord.symm p).2 ^ 2 = 1 - p.1 ^ 2 by linarith [hnorm]]
    · rw [ite_eq_right hr1, smul_zero, indicator_of_notMem (mt hmem_iff.mpr hr1)]
  rw [setIntegral_congr_fun polarCoord.open_target.measurableSet hpolar_eq,
    setIntegral_indicator (measurableSet_Ioo.prod measurableSet_Ioo),
    show polarCoord.target ∩ (Ioo (0 : ℝ) 1 ×ˢ Ioo (-Real.pi) Real.pi) =
        Ioo (0 : ℝ) 1 ×ˢ Ioo (-Real.pi) Real.pi from
      inter_eq_right.mpr fun p hp ↦ ⟨hp.1.1, hp.2⟩]
  have hF_int : IntegrableOn F (Ioo (0 : ℝ) 1 ×ˢ Ioo (-Real.pi) Real.pi)
      ((volume : Measure ℝ).prod (volume : Measure ℝ)) := by
    rw [← Measure.volume_eq_prod]
    exact (hF_cont.continuousOn.integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)).mono_set
      (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
  rw [Measure.volume_eq_prod, setIntegral_prod F hF_int,
    intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun r _ ↦ ?_
  rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos]), integral_Ioc_eq_integral_Ioo]

/-- First-coordinate specialization of `integral_complexSphere_coord_eq`: for `n ≥ 2` and any
continuous `f : ℂ → E`, the uniform spherical average of `η ↦ f (η₀)` equals the polar integral
of `((n - 1) / π) (1 - r²) ^ (n - 2) * r • f (r e^{i θ})` over `[0, 1] × [-π, π]`. -/
theorem integral_complexSphere_firstCoord_eq {n : ℕ} (hn : 2 ≤ n)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℂ → E} (hf : Continuous f) :
    ∫ η : sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
        f (η.val ⟨0, by omega⟩)
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℂ (Fin n)) =
      (((n : ℝ) - 1) / Real.pi) •
        ∫ r in (0 : ℝ)..1, ∫ θ in (-Real.pi)..Real.pi,
          ((1 - r ^ 2) ^ (n - 2) * r) • f ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := by
  let i0 : Fin n := ⟨0, by omega⟩
  let ξ : sphere (0 : EuclideanSpace ℂ (Fin n)) 1 := ⟨EuclideanSpace.single i0 1, by simp⟩
  have hinner : ∀ η : sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
      inner ℂ (ξ : EuclideanSpace ℂ (Fin n)) (η : EuclideanSpace ℂ (Fin n)) = η.val i0 := fun η ↦ by
    simp [ξ, EuclideanSpace.inner_single_left]
  simpa only [hinner] using integral_complexSphere_coord_eq hn ξ hf

end SliceIntegration

/-! ### Section 2: Bihomogeneous sphere subspaces, orthogonal decomposition, and density -/

section BihomogeneousSphere

/-- Unfolding equation for `biharmonicSphereSubmodule`. -/
theorem biharmonicSphereSubmodule_def (n p q : ℕ) :
    biharmonicSphereSubmodule n p q =
      (biharmonicSubmodule n p q).map (complexSphereEval n).toLinearMap := rfl

@[simp, grind =]
theorem mem_biharmonicSphereSubmodule_iff {n p q : ℕ}
    {f : C(sphere (0 : EuclideanSpace ℂ (Fin n)) 1, ℂ)} :
    f ∈ biharmonicSphereSubmodule n p q ↔
      ∃ P ∈ biharmonicSubmodule n p q, complexSphereEval n P = f := Iff.rfl

/-- Subspace of `(p, q)`-bihomogeneous polynomial functions on `S^{2n-1} ⊂ ℂⁿ`. -/
def bihomogeneousSphereSubmodule (n p q : ℕ) :
    Submodule ℂ C(sphere (0 : EuclideanSpace ℂ (Fin n)) 1, ℂ) :=
  (bihomogeneousSubmodule n p q).map (complexSphereEval n).toLinearMap

/-- Unfolding equation for `bihomogeneousSphereSubmodule`. -/
theorem bihomogeneousSphereSubmodule_def (n p q : ℕ) :
    bihomogeneousSphereSubmodule n p q =
      (bihomogeneousSubmodule n p q).map (complexSphereEval n).toLinearMap := by rfl

@[simp, grind =]
theorem mem_bihomogeneousSphereSubmodule_iff {n p q : ℕ}
    {f : C(sphere (0 : EuclideanSpace ℂ (Fin n)) 1, ℂ)} :
    f ∈ bihomogeneousSphereSubmodule n p q ↔
      ∃ P ∈ bihomogeneousSubmodule n p q, complexSphereEval n P = f := by
  exact Iff.rfl

/-- Every bihomogeneous spherical polynomial subspace is finite-dimensional over `ℂ`. -/
instance instFiniteDimensionalBihomogeneousSphereSubmodule (n p q : ℕ) :
    FiniteDimensional ℂ (bihomogeneousSphereSubmodule n p q) := by
  rw [show bihomogeneousSphereSubmodule n p q = LinearMap.range
      ((complexSphereEval n).toLinearMap.comp (bihomogeneousSubmodule n p q).subtype)
      by ext; simp [bihomogeneousSphereSubmodule_def]]
  exact LinearMap.finiteDimensional_range _

/-- Exact `ℂ`-dimension of `bihomogeneousSphereSubmodule n p q` (`n ≥ 1`):
`(n + p - 1).choose p * (n + q - 1).choose q`. -/
theorem finrank_bihomogeneousSphereSubmodule {n p q : ℕ} [NeZero n] :
    Module.finrank ℂ (bihomogeneousSphereSubmodule n p q) =
      (n + p - 1).choose p * (n + q - 1).choose q := by
  have hinj : Function.Injective ((complexSphereEval n).toLinearMap.comp
      (bihomogeneousSubmodule n p q).subtype) :=
    (injective_iff_map_eq_zero _).mpr fun ⟨P, hP⟩ h ↦ Subtype.ext <|
      (mem_bihomogeneousSubmodule_iff.mp hP).isHomogeneous.eq_zero_of_complexSphereEval_eq_zero h
  rw [show bihomogeneousSphereSubmodule n p q = LinearMap.range
      ((complexSphereEval n).toLinearMap.comp (bihomogeneousSubmodule n p q).subtype)
      by ext; simp [bihomogeneousSphereSubmodule_def],
    LinearMap.finrank_range_of_inj hinj, finrank_bihomogeneousSubmodule]

/-- **Spherical bigraded Fischer decomposition**: on `S^{2n-1}` (`n ≥ 1`), the
`(p, q)`-bihomogeneous polynomial functions decompose as the finite supremum of
`biharmonicSphereSubmodule n (p - j) (q - j)` for `0 ≤ j ≤ min p q`. -/
theorem bihomogeneousSphereSubmodule_eq_iSup_biharmonic {n : ℕ} [NeZero n] (p q : ℕ) :
    bihomogeneousSphereSubmodule n p q =
      ⨆ j ∈ Finset.range (min p q + 1), biharmonicSphereSubmodule n (p - j) (q - j) := by
  rw [bihomogeneousSphereSubmodule_def, bihomogeneousSubmodule_eq_biSup_biharmonicSubmodule p q,
    Submodule.map_iSup]
  refine iSup_congr fun j ↦ ?_
  rw [Submodule.map_iSup, Finset.mem_range, Nat.lt_succ_iff]
  refine iSup_congr fun _ ↦ ?_
  rw [← Submodule.map_comp, biharmonicSphereSubmodule_def]
  congr 1
  ext P
  simp

/-- Complex `L²` orthogonality of distinct bigraded spherical harmonic subspaces under the
normalized uniform probability measure `TauCeti.Probability.uniformSphereMeasure`. -/
theorem integral_star_biharmonicSphere_mul_uniformSphereMeasure_eq_zero_of_ne
    {n p q r s : ℕ} {f g : C(sphere (0 : EuclideanSpace ℂ (Fin n)) 1, ℂ)}
    (hf : f ∈ biharmonicSphereSubmodule n p q) (hg : g ∈ biharmonicSphereSubmodule n r s)
    (hne : (p, q) ≠ (r, s)) :
    ∫ η : sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
        star (f η) * g η
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℂ (Fin n)) = 0 := by
  rcases mem_biharmonicSphereSubmodule_iff.mp hf with ⟨P, hP, rfl⟩
  rcases mem_biharmonicSphereSubmodule_iff.mp hg with ⟨Q, hQ, rfl⟩
  rw [TauCeti.Probability.uniformSphereMeasure_def, integral_smul_measure,
    integral_star_complexSphereEval_mul_toSphere_eq_zero_of_ne hP hQ hne, smul_zero]

/-- All bigraded complex spherical harmonic subspaces `biharmonicSphereSubmodule n p q` are
mutually independent in `C(S^{2n-1}, ℂ)`. -/
theorem iSupIndep_biharmonicSphereSubmodule (n : ℕ) :
    iSupIndep (fun pq : ℕ × ℕ ↦ biharmonicSphereSubmodule n pq.1 pq.2) := by
  classical
  rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero]
  intro s v hv hv0 i hi
  let μ := (volume : Measure (EuclideanSpace ℂ (Fin n))).toSphere
  have hint (j : ℕ × ℕ) : Integrable (fun η : sphere (0 : EuclideanSpace ℂ (Fin n)) 1 ↦
      star (v i η) * v j η) μ :=
    ((continuous_star.comp (v i).continuous).mul (v j).continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hsum : ∫ η : sphere (0 : EuclideanSpace ℂ (Fin n)) 1, star (v i η) * v i η ∂μ = 0 := by
    have h0 : ∫ η : sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
        ∑ j ∈ s, star (v i η) * v j η ∂μ = 0 := by
      have hfn : (fun η : sphere (0 : EuclideanSpace ℂ (Fin n)) 1 ↦
          ∑ j ∈ s, star (v i η) * v j η) = fun _ ↦ 0 := by
        ext η; rw [← Finset.mul_sum, show (∑ j ∈ s, v j η) = (∑ j ∈ s, v j) η by simp, hv0]; simp
      rw [hfn, integral_zero]
    rw [integral_finsetSum s (fun j _ ↦ hint j), Finset.sum_eq_single i] at h0
    · exact h0
    · intro j hj hji
      rcases mem_biharmonicSphereSubmodule_iff.mp (hv i hi) with ⟨P, hP, hPf⟩
      rcases mem_biharmonicSphereSubmodule_iff.mp (hv j hj) with ⟨Q, hQ, hQg⟩
      rw [← hPf, ← hQg]
      exact integral_star_complexSphereEval_mul_toSphere_eq_zero_of_ne hP hQ (Ne.symm hji)
    · intro hni; exact (hni hi).elim
  have hnorm0 : ∫ η : sphere (0 : EuclideanSpace ℂ (Fin n)) 1, ‖v i η‖ ^ 2 ∂μ = 0 := by
    have hre := integral_re (hint i)
    simp only [RCLike.re_eq_complex_re] at hre; rw [hsum, Complex.zero_re] at hre
    simpa [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow] using hre
  have hae : (fun η : sphere (0 : EuclideanSpace ℂ (Fin n)) 1 ↦ ‖v i η‖ ^ 2) =ᵐ[μ] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _)
      (((v i).continuous.norm.pow 2).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))).mp hnorm0
  ext η
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (congrFun
    (((v i).continuous.norm.pow 2).ae_eq_iff_eq μ continuous_const |>.mp hae) η))

/-- The orthogonal bigraded harmonic summands `j ↦ biharmonicSphereSubmodule n (p - j) (q - j)`
for `j : Fin (min p q + 1)` are independent in `C(S^{2n-1}, ℂ)`. -/
theorem iSupIndep_biharmonicSphere_decomp (n p q : ℕ) :
    iSupIndep (fun j : Fin (min p q + 1) ↦ biharmonicSphereSubmodule n (p - j.val) (q - j.val)) :=
  (iSupIndep_biharmonicSphereSubmodule n).comp
    (f := fun j : Fin (min p q + 1) ↦ (p - j.val, q - j.val)) fun j k h ↦ by
      have hj : j.val ≤ p := Nat.le_trans (Nat.le_of_lt_succ j.isLt) (min_le_left p q)
      have hk : k.val ≤ p := Nat.le_trans (Nat.le_of_lt_succ k.isLt) (min_le_left p q)
      have hf : p - j.val = p - k.val := congrArg Prod.fst h
      exact Fin.ext (by omega)

/-- **Uniform density of complex spherical harmonics**: for `n ≥ 1`, the `ℂ`-linear span
`⨆ p, ⨆ q, biharmonicSphereSubmodule n p q` is uniformly dense in `C(S^{2n-1}, ℂ)`. -/
theorem dense_iSup_biharmonicSphereSubmodule {n : ℕ} [NeZero n] :
    Dense ((⨆ p, ⨆ q, biharmonicSphereSubmodule n p q :
      Submodule ℂ C(sphere (0 : EuclideanSpace ℂ (Fin n)) 1, ℂ)) :
        Set C(sphere (0 : EuclideanSpace ℂ (Fin n)) 1, ℂ)) := by
  let A : StarSubalgebra ℂ C(sphere (0 : EuclideanSpace ℂ (Fin n)) 1, ℂ) :=
    { toSubalgebra := (complexSphereEval n).range
      star_mem' := by rintro _ ⟨P, rfl⟩; exact ⟨conjPoly n P, by ext ζ; simp⟩ }
  have hsep : A.SeparatesPoints := by
    intro ζ₁ ζ₂ hne
    obtain ⟨r, hr⟩ : ∃ r : Fin n, ζ₁.val r ≠ ζ₂.val r := by
      by_contra h; push Not at h
      exact hne (Subtype.ext (by ext r; exact h r))
    exact ⟨_, ⟨complexSphereEval n (X (Sum.inl r)), ⟨X (Sum.inl r), rfl⟩, rfl⟩, by simpa using hr⟩
  have htop : A.topologicalClosure = ⊤ :=
    ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints A hsep
  have hset : (A : Set C(sphere (0 : EuclideanSpace ℂ (Fin n)) 1, ℂ)) =
      ((⨆ p, ⨆ q, biharmonicSphereSubmodule n p q :
        Submodule ℂ C(sphere (0 : EuclideanSpace ℂ (Fin n)) 1, ℂ)) :
          Set C(sphere (0 : EuclideanSpace ℂ (Fin n)) 1, ℂ)) := by
    ext f
    change f ∈ (complexSphereEval n).range ↔ f ∈ ⨆ p, ⨆ q, biharmonicSphereSubmodule n p q
    constructor
    · rintro ⟨P, rfl⟩
      rw [P.as_sum, map_sum]; refine Submodule.sum_mem _ fun s _ ↦ ?_
      have hbi : complexSphereEval n (monomial s (P.coeff s)) ∈
          bihomogeneousSphereSubmodule n (holoDeg s) (antiHoloDeg s) :=
        ⟨monomial s (P.coeff s), mem_bihomogeneousSubmodule_iff.mpr (isBihomogeneous_monomial _ _),
          rfl⟩
      rw [bihomogeneousSphereSubmodule_eq_iSup_biharmonic] at hbi
      have hle : (⨆ j ∈ Finset.range (min (holoDeg s) (antiHoloDeg s) + 1),
            biharmonicSphereSubmodule n (holoDeg s - j) (antiHoloDeg s - j)) ≤
          ⨆ p, ⨆ q, biharmonicSphereSubmodule n p q :=
        iSup₂_le fun j _ ↦ le_iSup_of_le (holoDeg s - j)
          (le_iSup (fun q ↦ biharmonicSphereSubmodule n (holoDeg s - j) q) (antiHoloDeg s - j))
      exact hle hbi
    · intro hf
      have hle : (⨆ p, ⨆ q, biharmonicSphereSubmodule n p q) ≤
          LinearMap.range (complexSphereEval n).toLinearMap :=
        iSup_le fun p ↦ iSup_le fun q ↦ by rintro _ ⟨P, _, rfl⟩; exact ⟨P, rfl⟩
      exact hle hf
  rw [← hset, dense_iff_closure_eq, ← StarSubalgebra.topologicalClosure_coe, htop]; rfl

end BihomogeneousSphere

/-! ### Section 3: Unitary group action and invariance of `P_{p,q}` and `H_{p,q}` -/

section UnitaryAction

/-- **Transitivity of the unitary action on `S^{2n-1}`**: for any two points on the complex unit
sphere, there is a unitary matrix mapping one to the other. -/
theorem isPretransitive_unitaryGroup_sphere (n : ℕ) :
    MulAction.IsPretransitive (Matrix.unitaryGroup (Fin n) ℂ)
      (sphere (0 : EuclideanSpace ℂ (Fin n)) 1) where
  exists_smul_eq x y := by
    obtain ⟨e, he⟩ := MulAction.exists_smul_eq
      (EuclideanSpace ℂ (Fin n) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n)) x y
    exact ⟨Matrix.UnitaryGroup.ofLinearIsometryEquiv e, by
      rw [Matrix.UnitaryGroup.ofLinearIsometryEquiv_smul_unitSphere, he]⟩

/-- Scoped pretransitivity instance for the unitary group action on `S^{2n-1}`. -/
scoped instance instIsPretransitiveUnitaryGroupSphere (n : ℕ) :
    MulAction.IsPretransitive (Matrix.unitaryGroup (Fin n) ℂ)
      (sphere (0 : EuclideanSpace ℂ (Fin n)) 1) :=
  isPretransitive_unitaryGroup_sphere n

/-- **Unitary invariance of uniform spherical probability measure**: left multiplication by every
`U ∈ Matrix.unitaryGroup (Fin n) ℂ` preserves `TauCeti.Probability.uniformSphereMeasure`. -/
theorem measurePreserving_unitaryGroup_smul {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℂ) :
    MeasurePreserving (fun ζ : sphere (0 : EuclideanSpace ℂ (Fin n)) 1 ↦ U • ζ)
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℂ (Fin n)))
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℂ (Fin n))) := by
  refine ⟨(continuous_const_smul U).measurable, ?_⟩
  let eℂ := Matrix.UnitaryGroup.toLinearIsometryEquiv U
  let eℝ : EuclideanSpace ℂ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℂ (Fin n) :=
    { toLinearEquiv := eℂ.toLinearEquiv.restrictScalars ℝ
      norm_map' := eℂ.norm_map }
  have hfn : (fun ζ : sphere (0 : EuclideanSpace ℂ (Fin n)) 1 ↦ U • ζ) =
      Subtype.map eℝ (fun x hx ↦ by simpa using hx) := by
    ext ζ r
    change ((U • ζ : sphere (0 : EuclideanSpace ℂ (Fin n)) 1) : EuclideanSpace ℂ (Fin n)) r =
      eℂ (ζ : EuclideanSpace ℂ (Fin n)) r
    simp [eℂ, Matrix.UnitaryGroup.coe_smul_unitSphere,
      Matrix.UnitaryGroup.toLinearIsometryEquiv_apply]
  rw [hfn]
  exact eℝ.map_uniformSphereMeasure

/-- Algebra endomorphism of `MvPolynomial (Fin n ⊕ Fin n) ℂ` pulling back holomorphic coordinates
by `U` and antiholomorphic coordinates by `conj U`. -/
def unitaryPolyComp {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℂ) :
    MvPolynomial (Fin n ⊕ Fin n) ℂ →ₐ[ℂ] MvPolynomial (Fin n ⊕ Fin n) ℂ :=
  aeval (Sum.elim
    (fun r ↦ ∑ s : Fin n, C (U.val r s) * X (Sum.inl s))
    (fun r ↦ ∑ s : Fin n, C (star (U.val r s)) * X (Sum.inr s)))

/-- Unfolding equation for `unitaryPolyComp`. -/
theorem unitaryPolyComp_def {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℂ) :
    unitaryPolyComp U = aeval (Sum.elim
      (fun r ↦ ∑ s : Fin n, C (U.val r s) * X (Sum.inl s))
      (fun r ↦ ∑ s : Fin n, C (star (U.val r s)) * X (Sum.inr s))) := by rfl

@[simp, grind =]
theorem unitaryPolyComp_X_inl {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℂ) (r : Fin n) :
    unitaryPolyComp U (X (Sum.inl r)) = ∑ s : Fin n, C (U.val r s) * X (Sum.inl s) := by
  simp [unitaryPolyComp_def]

@[simp, grind =]
theorem unitaryPolyComp_X_inr {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℂ) (r : Fin n) :
    unitaryPolyComp U (X (Sum.inr r)) = ∑ s : Fin n, C (star (U.val r s)) * X (Sum.inr s) := by
  simp [unitaryPolyComp_def]

@[simp, grind =]
theorem unitaryPolyComp_one (n : ℕ) :
    unitaryPolyComp (1 : Matrix.unitaryGroup (Fin n) ℂ) = AlgHom.id ℂ _ := by
  apply MvPolynomial.algHom_ext; intro i; cases i with
  | inl r =>
    simp only [unitaryPolyComp_X_inl, AlgHom.id_apply, OneMemClass.coe_one, Matrix.one_apply]
    rw [Finset.sum_eq_single r (fun s _ hne ↦ by simp [Ne.symm hne]) (by simp)]; simp
  | inr r =>
    simp only [unitaryPolyComp_X_inr, AlgHom.id_apply, OneMemClass.coe_one, Matrix.one_apply]
    rw [Finset.sum_eq_single r (fun s _ hne ↦ by simp [Ne.symm hne]) (by simp)]; simp

@[simp, grind =]
theorem unitaryPolyComp_mul {n : ℕ} (U V : Matrix.unitaryGroup (Fin n) ℂ) :
    unitaryPolyComp (U * V) = (unitaryPolyComp V).comp (unitaryPolyComp U) := by
  have hC (c : ℂ) : unitaryPolyComp V (C c) = C c := by rw [unitaryPolyComp_def, aeval_C]; rfl
  apply MvPolynomial.algHom_ext; intro i; cases i with
  | inl r =>
    simp only [AlgHom.comp_apply, unitaryPolyComp_X_inl, map_sum, map_mul, hC, Submonoid.coe_mul,
      Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_assoc _ _ _
  | inr r =>
    simp only [AlgHom.comp_apply, unitaryPolyComp_X_inr, map_sum, map_mul, hC, Submonoid.coe_mul,
      Matrix.mul_apply, star_sum, star_mul', Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_assoc _ _ _

/-- Pointwise evaluation of `unitaryPolyComp U P` at `z` equals evaluation of `P` at `U z`. -/
theorem evalComplexConj_unitaryPolyComp {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℂ)
    (z : EuclideanSpace ℂ (Fin n)) (P : MvPolynomial (Fin n ⊕ Fin n) ℂ) :
    evalComplexConj z (unitaryPolyComp U P) =
      evalComplexConj (Matrix.UnitaryGroup.toLinearIsometryEquiv U z) P := by
  have hC (c : ℂ) : evalComplexConj z (C c) = c := by rw [← algebraMap_eq, AlgHom.commutes]; rfl
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add A B hA hB => simp [hA, hB]
  | mul_X A i hA =>
    rw [map_mul, map_mul, hA, map_mul]; congr 1
    cases i with
    | inl r =>
      simp only [unitaryPolyComp_X_inl, map_sum, map_mul, hC, evalComplexConj_X_inl,
        Matrix.UnitaryGroup.toLinearIsometryEquiv_apply, Matrix.mulVec, dotProduct]
    | inr r =>
      simp only [unitaryPolyComp_X_inr, map_sum, map_mul, hC, evalComplexConj_X_inr,
        Matrix.UnitaryGroup.toLinearIsometryEquiv_apply, Matrix.mulVec, dotProduct,
        star_sum, star_mul']

/-- Spherical restriction intertwines `unitaryPolyComp U` with composition by
`Homeomorph.smul U`. -/
theorem complexSphereEval_unitaryPolyComp {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℂ)
    (P : MvPolynomial (Fin n ⊕ Fin n) ℂ) :
    complexSphereEval n (unitaryPolyComp U P) =
      (complexSphereEval n P).comp (ContinuousMap.ofClass (Homeomorph.smul U)) := by
  ext ζ
  simp [evalComplexConj_unitaryPolyComp, Matrix.UnitaryGroup.coe_smul_unitSphere,
    Matrix.UnitaryGroup.toLinearIsometryEquiv_apply]

private lemma isBihomogeneous_pow {n j k : ℕ} {Q : MvPolynomial (Fin n ⊕ Fin n) ℂ}
    (hQ : IsBihomogeneous j k Q) : ∀ e : ℕ, IsBihomogeneous (e * j) (e * k) (Q ^ e)
  | 0 => by simpa using isBihomogeneous_C n 1
  | e + 1 => by
    rw [pow_succ, Nat.succ_mul, Nat.succ_mul]
    exact (isBihomogeneous_pow hQ e).mul hQ

private lemma isBihomogeneous_finset_prod {ι : Type*} {n : ℕ} (t : Finset ι)
    (f : ι → MvPolynomial (Fin n ⊕ Fin n) ℂ) (a b : ι → ℕ)
    (hf : ∀ i ∈ t, IsBihomogeneous (a i) (b i) (f i)) :
    IsBihomogeneous (∑ i ∈ t, a i) (∑ i ∈ t, b i) (∏ i ∈ t, f i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using isBihomogeneous_C n 1
  | insert i t hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i t)).mul
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- `unitaryPolyComp U` preserves every `(p, q)`-bihomogeneous polynomial submodule. -/
theorem unitaryPolyComp_mem_bihomogeneousSubmodule {n p q : ℕ}
    (U : Matrix.unitaryGroup (Fin n) ℂ) {P : MvPolynomial (Fin n ⊕ Fin n) ℂ}
    (hP : P ∈ bihomogeneousSubmodule n p q) :
    unitaryPolyComp U P ∈ bihomogeneousSubmodule n p q := by
  have hX_inl (r : Fin n) : IsBihomogeneous 1 0 (unitaryPolyComp U (X (Sum.inl r))) := by
    rw [unitaryPolyComp_X_inl, ← mem_bihomogeneousSubmodule_iff]
    refine Submodule.sum_mem _ fun s _ ↦ mem_bihomogeneousSubmodule_iff.mpr ?_
    simpa using (isBihomogeneous_C n (U.val r s)).mul (isBihomogeneous_X_inl s)
  have hX_inr (r : Fin n) : IsBihomogeneous 0 1 (unitaryPolyComp U (X (Sum.inr r))) := by
    rw [unitaryPolyComp_X_inr, ← mem_bihomogeneousSubmodule_iff]
    refine Submodule.sum_mem _ fun s _ ↦ mem_bihomogeneousSubmodule_iff.mpr ?_
    simpa using (isBihomogeneous_C n (star (U.val r s))).mul (isBihomogeneous_X_inr s)
  rw [P.as_sum, map_sum]
  refine Submodule.sum_mem _ fun s hs ↦ mem_bihomogeneousSubmodule_iff.mpr ?_
  obtain ⟨hp, hq⟩ := (mem_bihomogeneousSubmodule_iff.mp hP) s hs
  rw [unitaryPolyComp_def, aeval_monomial, algebraMap_eq,
    Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fintype.prod_sum_type]
  have h1 : IsBihomogeneous p 0
      (∏ r : Fin n, unitaryPolyComp U (X (Sum.inl r)) ^ s (Sum.inl r)) := by
    simpa only [mul_one, mul_zero, Finset.sum_const_zero,
        show ∑ r : Fin n, s (Sum.inl r) = p from hp]
      using isBihomogeneous_finset_prod Finset.univ
        (fun r : Fin n ↦ unitaryPolyComp U (X (Sum.inl r)) ^ s (Sum.inl r))
        (fun r ↦ s (Sum.inl r) * 1) (fun r ↦ s (Sum.inl r) * 0)
        (fun r _ ↦ isBihomogeneous_pow (hX_inl r) (s (Sum.inl r)))
  have h2 : IsBihomogeneous 0 q
      (∏ r : Fin n, unitaryPolyComp U (X (Sum.inr r)) ^ s (Sum.inr r)) := by
    simpa only [mul_one, mul_zero, Finset.sum_const_zero,
        show ∑ r : Fin n, s (Sum.inr r) = q from hq]
      using isBihomogeneous_finset_prod Finset.univ
        (fun r : Fin n ↦ unitaryPolyComp U (X (Sum.inr r)) ^ s (Sum.inr r))
        (fun r ↦ s (Sum.inr r) * 0) (fun r ↦ s (Sum.inr r) * 1)
        (fun r _ ↦ isBihomogeneous_pow (hX_inr r) (s (Sum.inr r)))
  have h12 : IsBihomogeneous p q
      ((∏ r : Fin n, unitaryPolyComp U (X (Sum.inl r)) ^ s (Sum.inl r)) *
        (∏ r : Fin n, unitaryPolyComp U (X (Sum.inr r)) ^ s (Sum.inr r))) := by
    simpa using h1.mul h2
  simpa [unitaryPolyComp_def] using (isBihomogeneous_C n (P.coeff s)).mul h12

private lemma pderiv_unitaryPolyComp_eq {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℂ)
    (j : Fin n ⊕ Fin n) (P : MvPolynomial (Fin n ⊕ Fin n) ℂ) :
    pderiv j (unitaryPolyComp U P) =
      ∑ i : Fin n ⊕ Fin n, pderiv j (unitaryPolyComp U (X i)) * unitaryPolyComp U (pderiv i P) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add A B hA hB => simp [hA, hB, mul_add, Finset.sum_add_distrib]
  | mul_X A s hA =>
    simp only [map_mul, pderiv_mul, hA, map_add, mul_add, Finset.sum_add_distrib, Finset.sum_mul]
    have h1 : ∑ i : Fin n ⊕ Fin n, pderiv j (unitaryPolyComp U (X i)) *
        (unitaryPolyComp U A * unitaryPolyComp U (pderiv i (X s))) =
        unitaryPolyComp U A * pderiv j (unitaryPolyComp U (X s)) := by
      rw [Finset.sum_eq_single s
        (fun i _ hne ↦ by rw [pderiv_X_of_ne (Ne.symm hne), map_zero, mul_zero, mul_zero])
        (by simp), pderiv_X_self, map_one, mul_one, mul_comm]
    rw [h1]
    congr 1
    exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- **Unitary equivariance of the complex Laplacian**: for every `U ∈ U(n)` and
`P ∈ ℂ[z₁, …, zₙ, w₁, …, wₙ]`, `Δ_ℂ (unitaryPolyComp U P) = unitaryPolyComp U (Δ_ℂ P)`. -/
theorem complexLaplacian_unitaryPolyComp {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℂ)
    (P : MvPolynomial (Fin n ⊕ Fin n) ℂ) :
    complexLaplacian n (unitaryPolyComp U P) = unitaryPolyComp U (complexLaplacian n P) := by
  have hp_inl (s : Fin n) (Q : MvPolynomial (Fin n ⊕ Fin n) ℂ) :
      pderiv (Sum.inl s) (unitaryPolyComp U Q) =
        ∑ r : Fin n, C (U.val r s) * unitaryPolyComp U (pderiv (Sum.inl r) Q) := by
    rw [pderiv_unitaryPolyComp_eq, Fintype.sum_sum_type]
    have h1 (r : Fin n) : pderiv (Sum.inl s) (unitaryPolyComp U (X (Sum.inl r))) =
        C (U.val r s) := by
      rw [unitaryPolyComp_X_inl, map_sum,
        Finset.sum_eq_single s
          (fun t _ hne ↦ by rw [pderiv_C_mul, pderiv_X_of_ne (by simpa using hne), mul_zero])
          (by simp), pderiv_C_mul, pderiv_X_self, mul_one]
    have h2 (r : Fin n) : pderiv (Sum.inl s) (unitaryPolyComp U (X (Sum.inr r))) = 0 := by
      rw [unitaryPolyComp_X_inr, map_sum]
      exact Finset.sum_eq_zero fun t _ ↦ by rw [pderiv_C_mul, pderiv_X_of_ne (by simp), mul_zero]
    simp only [h1, h2, zero_mul, Finset.sum_const_zero, add_zero]
  have hp_inr (s : Fin n) (Q : MvPolynomial (Fin n ⊕ Fin n) ℂ) :
      pderiv (Sum.inr s) (unitaryPolyComp U Q) =
        ∑ r : Fin n, C (star (U.val r s)) * unitaryPolyComp U (pderiv (Sum.inr r) Q) := by
    rw [pderiv_unitaryPolyComp_eq, Fintype.sum_sum_type]
    have h1 (r : Fin n) : pderiv (Sum.inr s) (unitaryPolyComp U (X (Sum.inl r))) = 0 := by
      rw [unitaryPolyComp_X_inl, map_sum]
      exact Finset.sum_eq_zero fun t _ ↦ by rw [pderiv_C_mul, pderiv_X_of_ne (by simp), mul_zero]
    have h2 (r : Fin n) : pderiv (Sum.inr s) (unitaryPolyComp U (X (Sum.inr r))) =
        C (star (U.val r s)) := by
      rw [unitaryPolyComp_X_inr, map_sum,
        Finset.sum_eq_single s
          (fun t _ hne ↦ by rw [pderiv_C_mul, pderiv_X_of_ne (by simpa using hne), mul_zero])
          (by simp), pderiv_C_mul, pderiv_X_self, mul_one]
    simp only [h1, h2, zero_mul, Finset.sum_const_zero, zero_add]
  have hunit (r₁ r₂ : Fin n) :
      ∑ s : Fin n, U.val r₁ s * star (U.val r₂ s) = if r₁ = r₂ then 1 else 0 := by
    have hUU := Matrix.mem_unitaryGroup_iff.mp U.property
    have hentry := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ ↦ M r₁ r₂) hUU
    simpa [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply] using hentry
  rw [complexLaplacian_apply, complexLaplacian_apply, map_sum]
  calc ∑ s : Fin n, pderiv (Sum.inl s) (pderiv (Sum.inr s) (unitaryPolyComp U P))
    _ = ∑ s : Fin n, ∑ r₂ : Fin n, ∑ r₁ : Fin n,
          C (U.val r₁ s * star (U.val r₂ s)) *
            unitaryPolyComp U (pderiv (Sum.inl r₁) (pderiv (Sum.inr r₂) P)) := by
        refine Finset.sum_congr rfl fun s _ ↦ ?_; rw [hp_inr, map_sum]
        refine Finset.sum_congr rfl fun r₂ _ ↦ ?_; rw [pderiv_C_mul, hp_inl, Finset.mul_sum]
        exact Finset.sum_congr rfl fun r₁ _ ↦ by rw [map_mul]; ring
    _ = ∑ r₁ : Fin n, ∑ r₂ : Fin n,
          C (∑ s : Fin n, U.val r₁ s * star (U.val r₂ s)) *
            unitaryPolyComp U (pderiv (Sum.inl r₁) (pderiv (Sum.inr r₂) P)) := by
        rw [Finset.sum_comm]; conv_lhs => arg 2; ext r₂; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun r₁ _ ↦ Finset.sum_congr rfl fun r₂ _ ↦ by
          rw [map_sum, Finset.sum_mul]
    _ = ∑ r₁ : Fin n, unitaryPolyComp U (pderiv (Sum.inl r₁) (pderiv (Sum.inr r₁) P)) := by
        refine Finset.sum_congr rfl fun r₁ _ ↦ ?_; simp only [hunit]
        rw [Finset.sum_eq_single r₁ (fun r₂ _ hne ↦ by simp [Ne.symm hne]) (by simp)]; simp

/-- `unitaryPolyComp U` preserves every `(p, q)`-biharmonic polynomial submodule. -/
theorem unitaryPolyComp_mem_biharmonicSubmodule {n p q : ℕ}
    (U : Matrix.unitaryGroup (Fin n) ℂ) {P : MvPolynomial (Fin n ⊕ Fin n) ℂ}
    (hP : P ∈ biharmonicSubmodule n p q) :
    unitaryPolyComp U P ∈ biharmonicSubmodule n p q := by
  have hbi : P ∈ bihomogeneousSubmodule n p q :=
    mem_bihomogeneousSubmodule_iff.mpr (mem_biharmonicSubmodule_iff.mp hP).1
  have hΔ : complexLaplacian n P = 0 := (mem_biharmonicSubmodule_iff.mp hP).2
  rw [mem_biharmonicSubmodule_iff]
  exact ⟨mem_bihomogeneousSubmodule_iff.mp (unitaryPolyComp_mem_bihomogeneousSubmodule U hbi),
    by rw [complexLaplacian_unitaryPolyComp, hΔ, map_zero]⟩

/-- **Unitary invariance of `bihomogeneousSphereSubmodule`**: for every `f ∈ P_{p,q}(S^{2n-1})`
and `U ∈ U(n)`, the pullback `f ∘ U` remains in `P_{p,q}(S^{2n-1})`. -/
theorem bihomogeneousSphereSubmodule_unitary_invariant {n p q : ℕ}
    {f : C(sphere (0 : EuclideanSpace ℂ (Fin n)) 1, ℂ)}
    (hf : f ∈ bihomogeneousSphereSubmodule n p q) (U : Matrix.unitaryGroup (Fin n) ℂ) :
    f.comp (ContinuousMap.ofClass (Homeomorph.smul U)) ∈
      bihomogeneousSphereSubmodule n p q := by
  rcases mem_bihomogeneousSphereSubmodule_iff.mp hf with ⟨P, hP, rfl⟩
  exact ⟨unitaryPolyComp U P, unitaryPolyComp_mem_bihomogeneousSubmodule U hP,
    complexSphereEval_unitaryPolyComp U P⟩

/-- **Unitary invariance of `biharmonicSphereSubmodule`**: for every `f ∈ H_{p,q}(S^{2n-1})` and
`U ∈ U(n)`, the pullback `f ∘ U` remains in `H_{p,q}(S^{2n-1})`. -/
theorem biharmonicSphereSubmodule_unitary_invariant {n p q : ℕ}
    {f : C(sphere (0 : EuclideanSpace ℂ (Fin n)) 1, ℂ)}
    (hf : f ∈ biharmonicSphereSubmodule n p q) (U : Matrix.unitaryGroup (Fin n) ℂ) :
    f.comp (ContinuousMap.ofClass (Homeomorph.smul U)) ∈
      biharmonicSphereSubmodule n p q := by
  rcases mem_biharmonicSphereSubmodule_iff.mp hf with ⟨P, hP, rfl⟩
  exact ⟨unitaryPolyComp U P, unitaryPolyComp_mem_biharmonicSubmodule U hP,
    complexSphereEval_unitaryPolyComp U P⟩

end UnitaryAction

/-! ### Section 4: Concrete non-vacuity witnesses on `ℂ²` -/

section Witnesses

/-- Concrete `n = 2` verification of complex sphere slice integration: on `S³ ⊂ ℂ²`, the slice
formula yields `1` for the constant function `1` and `1 / 2` for `z ↦ ‖z‖ ^ 2`. -/
theorem integral_complexSphere_coord_one_two :
    let ξ : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
    (∫ _ : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1,
        (1 : ℝ)
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℂ (Fin 2)) = 1) ∧
    (∫ η : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1,
        ‖inner ℂ (ξ : EuclideanSpace ℂ (Fin 2)) (η : EuclideanSpace ℂ (Fin 2))‖ ^ 2
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℂ (Fin 2)) = 1 / 2) := by
  intro ξ
  refine ⟨?_, ?_⟩
  · have h1 := integral_complexSphere_coord_eq (n := 2) le_rfl ξ (f := fun _ : ℂ ↦ (1 : ℝ))
      continuous_const
    simp only [Nat.cast_ofNat, Nat.sub_self, pow_zero, one_mul, smul_eq_mul, mul_one,
      intervalIntegral.integral_const, sub_neg_eq_add] at h1
    rw [h1, show (2 : ℝ) - 1 = 1 by norm_num, show Real.pi + Real.pi = 2 * Real.pi by ring,
      intervalIntegral.integral_const_mul, integral_id]
    field_simp [Real.pi_ne_zero]; norm_num
  · have h2 := integral_complexSphere_coord_eq (n := 2) le_rfl ξ
      (f := fun z : ℂ ↦ ‖z‖ ^ 2) (continuous_norm.pow 2)
    have hnorm : ∀ r θ : ℝ, ‖(r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ ^ 2 = r ^ 2 :=
      fun r θ ↦ by
        rw [norm_mul, Complex.norm_real, Complex.norm_exp_ofReal_mul_I, mul_one,
          Real.norm_eq_abs, sq_abs]
    simp only [Nat.cast_ofNat, Nat.sub_self, pow_zero, one_mul, smul_eq_mul, hnorm,
      intervalIntegral.integral_const, sub_neg_eq_add] at h2
    rw [h2, show (2 : ℝ) - 1 = 1 by norm_num, show Real.pi + Real.pi = 2 * Real.pi by ring]
    have hpow : (fun r : ℝ ↦ 2 * Real.pi * (r * r ^ 2)) = fun r ↦ (2 * Real.pi) * r ^ 3 := by
      ext r; ring
    rw [hpow, intervalIntegral.integral_const_mul, integral_pow]
    field_simp [Real.pi_ne_zero]; norm_num

/-- Concrete `n = 2` non-vacuity witness for unitary invariance and bihomogeneous dimension:
the monomial `z₀ w₁` defines a nonzero element of `biharmonicSphereSubmodule 2 1 1` whose pullback
by every `U ∈ U(2)` remains in `biharmonicSphereSubmodule 2 1 1`, while
`finrank ℂ (bihomogeneousSphereSubmodule 2 1 1) = 4`. -/
theorem unitaryInvariance_nontrivial_witness :
    let P : MvPolynomial (Fin 2 ⊕ Fin 2) ℂ := X (Sum.inl 0) * X (Sum.inr 1)
    complexSphereEval 2 P ∈ biharmonicSphereSubmodule 2 1 1 ∧
      complexSphereEval 2 P ≠ 0 ∧
      (∀ U : Matrix.unitaryGroup (Fin 2) ℂ,
        (complexSphereEval 2 P).comp (ContinuousMap.ofClass (Homeomorph.smul U)) ∈
          biharmonicSphereSubmodule 2 1 1) ∧
      Module.finrank ℂ (bihomogeneousSphereSubmodule 2 1 1) = 4 := by
  intro P
  have hPbi : IsBihomogeneous 1 1 P := by
    simpa using (isBihomogeneous_X_inl (m := 2) 0).mul (isBihomogeneous_X_inr (m := 2) 1)
  have hPΔ : complexLaplacian 2 P = 0 := by
    rw [complexLaplacian_apply, Fin.sum_univ_two]; simp [P, pderiv_X]
  have hPmem : complexSphereEval 2 P ∈ biharmonicSphereSubmodule 2 1 1 :=
    ⟨P, mem_biharmonicSubmodule_iff.mpr ⟨hPbi, hPΔ⟩, rfl⟩
  have hPne : complexSphereEval 2 P ≠ 0 := by
    intro h0
    let c : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
    have hc_norm : ‖c‖ ^ 2 = 1 / 2 := by
      rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.sqrt_pos.mpr zero_lt_two),
        inv_pow, Real.sq_sqrt zero_le_two, one_div]
    let ζ : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 :=
      ⟨WithLp.toLp 2 (fun _ : Fin 2 ↦ c), by
        rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow,
          EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp [hc_norm]; norm_num⟩
    have hv := congrArg (fun f ↦ f ζ) h0
    rw [zero_apply, show complexSphereEval 2 P ζ = c * star c by simp [P, ζ]] at hv
    have hc_ne : c ≠ 0 :=
      inv_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr zero_lt_two).ne')
    exact mul_ne_zero hc_ne (star_ne_zero.mpr hc_ne) hv
  refine ⟨hPmem, hPne, fun U ↦ biharmonicSphereSubmodule_unitary_invariant hPmem U, ?_⟩
  rw [finrank_bihomogeneousSphereSubmodule]; decide

end Witnesses

end MvPolynomial

