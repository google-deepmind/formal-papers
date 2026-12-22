module

public import PaperLib.InformationTheory.FDivergence.Csiszar
public import PaperLib.InformationTheory.Renyi.Hellinger

import Mathlib.Analysis.Convex.Deriv
import TauCeti.MeasureTheory.Measure.Decomposition.Lebesgue

/-!
# Vincze–Le Cam Triangular Discrimination

This module defines the Vincze–Le Cam **triangular discrimination**
`InformationTheory.triangularDisc` between probability (or general finite) measures on arbitrary
measurable spaces and develops its basic analytic, measure-theoretic, and bridge properties:

* `InformationTheory.triangularDisc`, `InformationTheory.triangularDisc_def`: defined via the
  strictly convex Csiszár generator `f_Δ(t) = (1 - t)^2 / (2 * (1 + t))` as
  `csiszarFDiv (fun t ↦ (1 - t)^2 / (2 * (1 + t))) μ ν` in `ℝ≥0∞`.
* `InformationTheory.triangularDisc_comm`, `InformationTheory.triangularDisc_self`,
  `InformationTheory.triangularDisc_eq_lintegral`,
  `InformationTheory.triangularDisc_eq_ofReal_integral`: symmetry, diagonal vanishing,
  dominating-measure `lintegral` and real Lebesgue integral formulas
  `(1 / 2) * ∫ (p - q)^2 / (p + q) dξ`.
* `InformationTheory.triangularDisc_le_one`, `InformationTheory.triangularDisc_eq_zero_iff`,
  `InformationTheory.ehellingerSq_le_triangularDisc`: `[0, 1]` probability bounds, zero
  characterization, and the Le Cam lower bound `H^2(μ, ν) ≤ Δ(μ, ν)` (equivalently
  `hellingerSq ≤ 2 * Δ`).
* `InformationTheory.triangularDisc_bernoulliMeasure`, `InformationTheory.triangularDisc_dirac_ne`,
  `InformationTheory.exists_bool_triangularDisc_interior_and_singular`: closed-form Bernoulli
  evaluation, orthogonal Dirac attainment (`Δ = 1`), and non-vacuity witnesses.

## References

* Tomohiro Nishiyama, *On Relations Between Tight Bounds for Symmetric $f$-Divergences and
  Binary Divergences*, arXiv:2210.09571 (2022) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace InformationTheory

/-! ### Definition and generator convexity -/

section Definition

variable {α : Type*} [MeasurableSpace α]

private lemma convexOn_triangularGen :
    ConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun t : ℝ ↦ (1 - t) ^ 2 / (2 * (1 + t))) := by
  set f : ℝ → ℝ := fun t ↦ (1 - t) ^ 2 / (2 * (1 + t))
  have hd1 : Set.EqOn (deriv f) (fun x : ℝ ↦ 1 / 2 - 2 / (1 + x) ^ 2) (Set.Ioi 0) := by
    intro x hx
    have hx_pos : (0 : ℝ) < x := hx
    have hx1 : (0 : ℝ) < 1 + x := by linarith
    have hev : f =ᶠ[𝓝 x] fun t : ℝ ↦ (1 / 2 : ℝ) * (t + 1) - 2 + 2 / (1 + t) := by
      filter_upwards [eventually_gt_nhds (show (-1 : ℝ) < x by linarith)] with t ht
      have ht1 : 1 + t ≠ 0 := by linarith
      dsimp [f]
      field_simp [ht1]; ring
    have hd : HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * (t + 1) - 2 + 2 / (1 + t))
        (1 / 2 - 2 / (1 + x) ^ 2) x := by
      have hlin : HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * (t + 1) - 2) (1 / 2) x := by
        simpa using (((hasDerivAt_id x).add_const 1).const_mul (1 / 2 : ℝ)).sub_const 2
      have hrec : HasDerivAt (fun t : ℝ ↦ 2 / (1 + t)) (-(2 : ℝ) / (1 + x) ^ 2) x := by
        convert (hasDerivAt_const x (2 : ℝ)).div ((hasDerivAt_const x (1 : ℝ)).add
          (hasDerivAt_id x)) hx1.ne' using 1
        · ext t; dsimp
        · simp only [Pi.add_apply, id_eq]; ring
      convert hlin.add hrec using 1; ring
    rw [hev.deriv_eq, hd.deriv]
  have hf_diff : DifferentiableOn ℝ f (Set.Ioi 0) := by
    refine DifferentiableOn.div
      (((differentiableOn_const (1 : ℝ)).sub differentiableOn_id).pow 2)
      ((differentiableOn_const (2 : ℝ)).mul
        ((differentiableOn_const (1 : ℝ)).add differentiableOn_id)) fun x hx ↦ ?_
    have : (0 : ℝ) < x := hx
    linarith
  have hd1_diff : DifferentiableOn ℝ (deriv f) (Set.Ioi 0) := by
    refine DifferentiableOn.congr ?_ hd1
    refine (differentiableOn_const _).sub
      (DifferentiableOn.div (differentiableOn_const _)
        (((differentiableOn_const (1 : ℝ)).add differentiableOn_id).pow 2) fun x hx ↦ ?_)
    have : (0 : ℝ) < x := hx
    positivity
  refine convexOn_of_deriv2_nonneg (convex_Ioi (0 : ℝ)) ?_ (by rwa [interior_Ioi])
    (by rwa [interior_Ioi]) ?_
  · refine ContinuousOn.div (by fun_prop) (by fun_prop) fun x hx ↦ ?_
    have : (0 : ℝ) < x := hx
    linarith
  · have hd2 : Set.EqOn (deriv (deriv f)) (fun x : ℝ ↦ 4 / (1 + x) ^ 3) (Set.Ioi 0) := by
      intro x hx
      have hx_pos : (0 : ℝ) < x := hx
      have hx1 : (0 : ℝ) < 1 + x := by linarith
      have hev : deriv f =ᶠ[𝓝 x] fun t : ℝ ↦ 1 / 2 - 2 / (1 + t) ^ 2 :=
        eventually_nhds_iff.mpr ⟨Set.Ioi 0, fun y hy ↦ hd1 hy, isOpen_Ioi, hx⟩
      rw [hev.deriv_eq]
      have hpow : HasDerivAt (fun t : ℝ ↦ (1 + t) ^ 2) (2 * (1 + x)) x := by
        convert ((hasDerivAt_const x (1 : ℝ)).add (hasDerivAt_id x)).pow 2 using 1
        · ext t; dsimp
        · simp only [Pi.add_apply, id_eq]; norm_num
      have hdiv : HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) - 2 / (1 + t) ^ 2)
          (4 / (1 + x) ^ 3) x := by
        have hq : HasDerivAt (fun t : ℝ ↦ (2 : ℝ) / (1 + t) ^ 2)
            (-(2 * (2 * (1 + x))) / ((1 + x) ^ 2) ^ 2) x := by
          convert (hasDerivAt_const x (2 : ℝ)).div hpow (pow_ne_zero 2 hx1.ne') using 1
          simp
        convert (hasDerivAt_const x (1 / 2 : ℝ)).sub hq using 1
        field_simp [hx1.ne']; ring
      exact hdiv.deriv
    intro x hx
    rw [interior_Ioi] at hx
    change 0 ≤ deriv (deriv f) x
    rw [hd2 hx]
    have hx1 : (0 : ℝ) < 1 + x := by linarith [Set.mem_Ioi.mp hx]
    positivity

/-- The **Vincze–Le Cam triangular discrimination** between two measures `μ, ν` in `ℝ≥0∞`,
defined via the Csiszár `f`-divergence of `t ↦ (1 - t)^2 / (2 * (1 + t))`. -/
noncomputable def triangularDisc (μ ν : Measure α) : ℝ≥0∞ :=
  csiszarFDiv (fun t : ℝ ↦ (1 - t) ^ 2 / (2 * (1 + t))) μ ν

/-- Definitional unfolding of `triangularDisc`. -/
theorem triangularDisc_def (μ ν : Measure α) :
    triangularDisc μ ν =
      csiszarFDiv (fun t : ℝ ↦ (1 - t) ^ 2 / (2 * (1 + t))) μ ν := by rfl

end Definition

/-! ### Integral representations, symmetry, and invariance -/

section IntegralAndInvariance

variable {α : Type*} [MeasurableSpace α]

/-- Self-triangular discrimination vanishes for any `σ`-finite measure. -/
@[simp, grind =]
theorem triangularDisc_self (μ : Measure α) [SigmaFinite μ] :
    triangularDisc μ μ = 0 :=
  csiszarFDiv_self (by norm_num) μ

/-- **Dominating-measure Lebesgue integral formula** for `triangularDisc`: for equal-mass finite
measures `μ, ν` dominated by a `σ`-finite measure `ξ`, `triangularDisc μ ν` equals
`∫⁻ x, ENNReal.ofReal ((p x - q x)^2 / (2 * (p x + q x))) ∂ξ`. -/
theorem triangularDisc_eq_lintegral {μ ν ξ : Measure α} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    [SigmaFinite ξ] (hmass : μ Set.univ = ν Set.univ) (hμξ : μ ≪ ξ) (hνξ : ν ≪ ξ) :
    triangularDisc μ ν = ∫⁻ x, ENNReal.ofReal (
      let p := (μ.rnDeriv ξ x).toReal
      let q := (ν.rnDeriv ξ x).toReal
      (p - q) ^ 2 / (2 * (p + q))) ∂ξ := by
  set f : ℝ → ℝ := fun t ↦ (1 - t) ^ 2 / (2 * (1 + t))
  have hf1 : f 1 = 0 := by simp [f]
  have hf_nn : ∀ t > 0, 0 ≤ f t := fun t ht ↦ by dsimp [f]; positivity
  have hcont0 : Tendsto f (𝓝[>] 0) (𝓝 (f 0)) := by
    have hc : ContinuousAt f 0 :=
      (ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num))
    exact hc.tendsto.mono_left nhdsWithin_le_nhds
  have hrec : Tendsto (fun u : ℝ ↦ f u / u) atTop (𝓝 (1 / 2 : ℝ)) := by
    have hev : (fun u : ℝ ↦ f u / u) =ᶠ[atTop]
        fun u : ℝ ↦ (1 / 2 : ℝ) * ((1 - u⁻¹) ^ 2 / (1 + u⁻¹)) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
      have hu1 : (0 : ℝ) < 1 + u := by linarith
      have hu2 : (0 : ℝ) < 1 + u⁻¹ := by positivity
      dsimp [f]
      field_simp [hu.ne', hu1.ne', hu2.ne']; ring
    have hlim : Tendsto (fun u : ℝ ↦ (1 / 2 : ℝ) * ((1 - u⁻¹) ^ 2 / (1 + u⁻¹)))
        atTop (𝓝 ((1 / 2 : ℝ) * ((1 - 0) ^ 2 / (1 + 0)))) := by
      refine tendsto_const_nhds.mul (Tendsto.div ((tendsto_const_nhds.sub
        tendsto_inv_atTop_zero).pow 2) (tendsto_const_nhds.add tendsto_inv_atTop_zero)
        (by norm_num))
    refine (by simpa using hlim : Tendsto (fun u : ℝ ↦ (1 / 2 : ℝ) * ((1 - u⁻¹) ^ 2 / (1 + u⁻¹)))
      atTop (𝓝 (1 / 2 : ℝ))).congr' hev.symm
  rw [triangularDisc_def, csiszarFDiv_eq_lintegral_of_nonneg convexOn_triangularGen hf1 hf_nn
    hcont0 hrec hmass hμξ hνξ]
  refine lintegral_congr fun x ↦ ?_
  dsimp only
  set p := (μ.rnDeriv ξ x).toReal; set q := (ν.rnDeriv ξ x).toReal
  have hp : 0 ≤ p := ENNReal.toReal_nonneg; have hq : 0 ≤ q := ENNReal.toReal_nonneg
  by_cases hq_pos : 0 < q
  · rcases hp.eq_or_lt with hp0 | hp_pos
    · rw [← hp0, ite_eq_left hq_pos, ite_eq_right (lt_irrefl 0)]
      congr 1; field_simp [hq_pos.ne']; ring
    · rw [ite_eq_left hq_pos, ite_eq_left hp_pos]
      congr 1; field_simp [hq_pos.ne', (by linarith : p + q ≠ 0)]; ring
  · have hq0 : q = 0 := le_antisymm (not_lt.mp hq_pos) hq
    rcases hp.eq_or_lt with hp0 | hp_pos
    · rw [← hp0, hq0]; simp
    · rw [ite_eq_right hq_pos, hq0, add_zero, sub_zero]
      congr 1; field_simp [hp_pos.ne']

/-- Symmetry of triangular discrimination for equal-mass finite measures:
`triangularDisc μ ν = triangularDisc ν μ`. -/
theorem triangularDisc_comm {μ ν : Measure α} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hmass : μ Set.univ = ν Set.univ) :
    triangularDisc μ ν = triangularDisc ν μ := by
  have h1 := triangularDisc_eq_lintegral hmass (Measure.AbsolutelyContinuous.rfl.add_right ν)
    (Measure.AbsolutelyContinuous.rfl.add_right' μ)
  have h2 := triangularDisc_eq_lintegral hmass.symm (Measure.AbsolutelyContinuous.rfl.add_right μ)
    (Measure.AbsolutelyContinuous.rfl.add_right' ν)
  rw [h1, h2, add_comm ν μ]
  refine lintegral_congr fun x ↦ ?_
  congr 1; ring

/-- Real-valued integral formula for `triangularDisc` for probability measures (and finite
equal-mass measures): `(triangularDisc μ ν).toReal = ∫ x, (p x - q x)^2 / (2 * (p x + q x)) ∂ξ`.
-/
theorem toReal_triangularDisc_eq_integral {μ ν ξ : Measure α} [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] [SigmaFinite ξ] (hmass : μ Set.univ = ν Set.univ) (hμξ : μ ≪ ξ)
    (hνξ : ν ≪ ξ) :
    (triangularDisc μ ν).toReal =
      ∫ x, ((μ.rnDeriv ξ x).toReal - (ν.rnDeriv ξ x).toReal) ^ 2 /
        (2 * ((μ.rnDeriv ξ x).toReal + (ν.rnDeriv ξ x).toReal)) ∂ξ := by
  set g : α → ℝ := fun x ↦ ((μ.rnDeriv ξ x).toReal - (ν.rnDeriv ξ x).toReal) ^ 2 /
    (2 * ((μ.rnDeriv ξ x).toReal + (ν.rnDeriv ξ x).toReal))
  have hg_nn : ∀ x, 0 ≤ g x := fun x ↦ by
    dsimp [g]
    have : 0 ≤ (μ.rnDeriv ξ x).toReal + (ν.rnDeriv ξ x).toReal :=
      add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
    positivity
  have hg_le : ∀ x, g x ≤ (1 / 2 : ℝ) * ((μ.rnDeriv ξ x).toReal + (ν.rnDeriv ξ x).toReal) := by
    intro x
    set p := (μ.rnDeriv ξ x).toReal; set q := (ν.rnDeriv ξ x).toReal
    have hp : 0 ≤ p := ENNReal.toReal_nonneg; have hq : 0 ≤ q := ENNReal.toReal_nonneg
    dsimp [g]
    rcases (add_nonneg hp hq).eq_or_lt with hpq0 | hpq_pos
    · have hp0 : p = 0 := by linarith
      have hq0 : q = 0 := by linarith
      simp only [show (μ.rnDeriv ξ x).toReal = p from rfl,
        show (ν.rnDeriv ξ x).toReal = q from rfl, hp0, hq0]
      norm_num
    · have hsq : (p - q) ^ 2 ≤ (p + q) ^ 2 := by nlinarith
      rw [div_le_iff₀ (by positivity)]
      nlinarith
  have hp_int : Integrable (fun x ↦ (μ.rnDeriv ξ x).toReal) ξ :=
    Measure.integrable_toReal_rnDeriv
  have hq_int : Integrable (fun x ↦ (ν.rnDeriv ξ x).toReal) ξ :=
    Measure.integrable_toReal_rnDeriv
  have hg_meas : AEStronglyMeasurable g ξ := by
    have hm : Measurable g := by
      have hp_m : Measurable fun x ↦ (μ.rnDeriv ξ x).toReal :=
        (μ.measurable_rnDeriv ξ).ennreal_toReal
      have hq_m : Measurable fun x ↦ (ν.rnDeriv ξ x).toReal :=
        (ν.measurable_rnDeriv ξ).ennreal_toReal
      exact ((hp_m.sub hq_m).pow_const 2).div (measurable_const.mul (hp_m.add hq_m))
    exact hm.aestronglyMeasurable
  have hg_int : Integrable g ξ :=
    ((hp_int.add hq_int).const_mul (1 / 2 : ℝ)).mono' hg_meas
      (ae_of_all ξ fun x ↦ by rw [Real.norm_of_nonneg (hg_nn x)]; exact hg_le x)
  rw [triangularDisc_eq_lintegral hmass hμξ hνξ,
    ← ofReal_integral_eq_lintegral_ofReal hg_int (ae_of_all ξ hg_nn),
    ENNReal.toReal_ofReal (integral_nonneg hg_nn)]

end IntegralAndInvariance

/-! ### `[0, 1]` bounds, zero characterization, and Le Cam inequality -/

section BoundsAndLeCam

variable {α : Type*} [MeasurableSpace α]

/-- Upper bound for `triangularDisc`: for equal-mass finite measures,
`triangularDisc μ ν ≤ (1 / 2 : ℝ≥0∞) * (μ Set.univ + ν Set.univ)` (so `≤ μ Set.univ`). -/
theorem triangularDisc_le_mass {μ ν : Measure α} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hmass : μ Set.univ = ν Set.univ) :
    triangularDisc μ ν ≤ μ Set.univ := by
  set ξ := μ + ν
  have hμξ : μ ≪ ξ := Measure.AbsolutelyContinuous.rfl.add_right ν
  have hνξ : ν ≪ ξ := Measure.AbsolutelyContinuous.rfl.add_right' μ
  rw [triangularDisc_eq_lintegral hmass hμξ hνξ]
  have hle : ∫⁻ x, ENNReal.ofReal
      (((μ.rnDeriv ξ x).toReal - (ν.rnDeriv ξ x).toReal) ^ 2 /
        (2 * ((μ.rnDeriv ξ x).toReal + (ν.rnDeriv ξ x).toReal))) ∂ξ ≤
      ∫⁻ x, (2⁻¹ : ℝ≥0∞) * (μ.rnDeriv ξ x + ν.rnDeriv ξ x) ∂ξ := by
    refine lintegral_mono_ae ?_
    filter_upwards [μ.rnDeriv_ne_top ξ, ν.rnDeriv_ne_top ξ] with x hμtop hνtop
    set p := (μ.rnDeriv ξ x).toReal; set q := (ν.rnDeriv ξ x).toReal
    have hp : 0 ≤ p := ENNReal.toReal_nonneg; have hq : 0 ≤ q := ENNReal.toReal_nonneg
    have hpt : (p - q) ^ 2 / (2 * (p + q)) ≤ (1 / 2 : ℝ) * (p + q) := by
      rcases (add_nonneg hp hq).eq_or_lt with hpq0 | hpq_pos
      · have hp0 : p = 0 := by linarith
        have hq0 : q = 0 := by linarith
        simp [hp0, hq0]
      · rw [div_le_iff₀ (by positivity)]; nlinarith [mul_nonneg hp hq]
    calc ENNReal.ofReal ((p - q) ^ 2 / (2 * (p + q)))
        ≤ ENNReal.ofReal ((1 / 2 : ℝ) * (p + q)) := ENNReal.ofReal_le_ofReal hpt
      _ = (2⁻¹ : ℝ≥0∞) * (μ.rnDeriv ξ x + ν.rnDeriv ξ x) := by
          rw [one_div, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_inv_of_pos zero_lt_two,
            ENNReal.ofReal_add hp hq, ENNReal.ofReal_toReal hμtop, ENNReal.ofReal_toReal hνtop]
          norm_num
  refine hle.trans_eq ?_
  rw [lintegral_const_mul _ (f := fun x ↦ μ.rnDeriv ξ x + ν.rnDeriv ξ x)
      ((μ.measurable_rnDeriv ξ).add (ν.measurable_rnDeriv ξ)),
    lintegral_add_left (f := fun x ↦ μ.rnDeriv ξ x) (μ.measurable_rnDeriv ξ),
    Measure.lintegral_rnDeriv hμξ,
    Measure.lintegral_rnDeriv hνξ, ← hmass, ← two_mul, ← mul_assoc,
    ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]

/-- For probability measures `μ, ν`, `triangularDisc μ ν ≤ 1` (and in particular `≠ ⊤`). -/
theorem triangularDisc_le_one (μ ν : Measure α) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] :
    triangularDisc μ ν ≤ 1 :=
  (triangularDisc_le_mass (by simp)).trans_eq measure_univ

/-- For probability measures `μ, ν`, `triangularDisc μ ν ≠ ⊤`. -/
theorem triangularDisc_ne_top (μ ν : Measure α) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] :
    triangularDisc μ ν ≠ ⊤ :=
  (lt_of_le_of_lt (triangularDisc_le_one μ ν) ENNReal.one_lt_top).ne

/-- For finite equal-mass measures, `triangularDisc μ ν = 0 ↔ μ = ν`. -/
@[simp, grind =]
theorem triangularDisc_eq_zero_iff {μ ν : Measure α} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hmass : μ Set.univ = ν Set.univ) :
    triangularDisc μ ν = 0 ↔ μ = ν := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ triangularDisc_self μ⟩
  set ξ := μ + ν
  have hμξ : μ ≪ ξ := Measure.AbsolutelyContinuous.rfl.add_right ν
  have hνξ : ν ≪ ξ := Measure.AbsolutelyContinuous.rfl.add_right' μ
  rw [triangularDisc_eq_lintegral hmass hμξ hνξ] at h
  have hae0 := (lintegral_eq_zero_iff (ENNReal.measurable_ofReal.comp
    ((((μ.measurable_rnDeriv ξ).ennreal_toReal.sub
      (ν.measurable_rnDeriv ξ).ennreal_toReal).pow_const 2).div
      (measurable_const.mul ((μ.measurable_rnDeriv ξ).ennreal_toReal.add
        (ν.measurable_rnDeriv ξ).ennreal_toReal))))).mp h
  have hrn : μ.rnDeriv ξ =ᵐ[ξ] ν.rnDeriv ξ := by
    filter_upwards [hae0, μ.rnDeriv_ne_top ξ, ν.rnDeriv_ne_top ξ] with x hx hμtop hνtop
    dsimp only [Function.comp_apply, Pi.zero_apply] at hx
    rw [ENNReal.ofReal_eq_zero] at hx
    dsimp only [Pi.div_apply, Pi.pow_apply, Pi.sub_apply, Pi.mul_apply, Pi.add_apply] at hx
    set p := (μ.rnDeriv ξ x).toReal; set q := (ν.rnDeriv ξ x).toReal
    have hp : 0 ≤ p := ENNReal.toReal_nonneg; have hq : 0 ≤ q := ENNReal.toReal_nonneg
    have hpq : p = q := by
      rcases (add_nonneg hp hq).eq_or_lt with hpq0 | hpq_pos
      · linarith
      · have hnum : (p - q) ^ 2 ≤ 0 := by
          by_contra hpos
          push Not at hpos
          have hdiv : 0 < (p - q) ^ 2 / (2 * (p + q)) := by positivity
          linarith
        nlinarith [sq_nonneg (p - q)]
    rw [← ENNReal.ofReal_toReal hμtop, ← ENNReal.ofReal_toReal hνtop]
    exact congrArg ENNReal.ofReal hpq
  exact (Measure.withDensity_rnDeriv_eq μ ξ hμξ).symm.trans
    ((withDensity_congr_ae hrn).trans (Measure.withDensity_rnDeriv_eq ν ξ hνξ))

/-- **Le Cam's lower bound** relating triangular discrimination and squared Hellinger distance:
`triangularDisc μ ν ≤ 2 * ehellingerSq μ ν` for all probability measures `μ, ν`. -/
theorem triangularDisc_le_two_mul_ehellingerSq (μ ν : Measure α) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] :
    triangularDisc μ ν ≤ 2 * ehellingerSq μ ν := by
  set ξ := μ + ν
  have hμξ : μ ≪ ξ := Measure.AbsolutelyContinuous.rfl.add_right ν
  have hνξ : ν ≪ ξ := Measure.AbsolutelyContinuous.rfl.add_right' μ
  rw [triangularDisc_eq_lintegral (by simp) hμξ hνξ, ehellingerSq_def, ← mul_assoc,
    ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
  refine lintegral_mono_ae ?_
  filter_upwards [μ.rnDeriv_ne_top ξ, ν.rnDeriv_ne_top ξ] with x hμtop hνtop
  set p := (μ.rnDeriv ξ x).toReal; set q := (ν.rnDeriv ξ x).toReal
  have hp : 0 ≤ p := ENNReal.toReal_nonneg; have hq : 0 ≤ q := ENNReal.toReal_nonneg
  have hpt : (p - q) ^ 2 / (2 * (p + q)) ≤ (Real.sqrt p - Real.sqrt q) ^ 2 := by
    rcases (add_nonneg hp hq).eq_or_lt with hpq0 | hpq_pos
    · have hp0 : p = 0 := by linarith
      have hq0 : q = 0 := by linarith
      simp [hp0, hq0]
    · have hprod : (Real.sqrt p - Real.sqrt q) * (Real.sqrt p + Real.sqrt q) = p - q := by
        rw [mul_comm]; ring_nf; rw [Real.sq_sqrt hp, Real.sq_sqrt hq]
      have hsum_sq : (Real.sqrt p + Real.sqrt q) ^ 2 ≤ 2 * (p + q) := by
        have : 2 * (Real.sqrt p * Real.sqrt q) ≤ p + q := by
          have := sq_nonneg (Real.sqrt p - Real.sqrt q)
          rw [sub_sq, Real.sq_sqrt hp, Real.sq_sqrt hq] at this; linarith
        rw [add_sq, Real.sq_sqrt hp, Real.sq_sqrt hq]; linarith
      have hnum_le : (p - q) ^ 2 ≤ 2 * (p + q) * (Real.sqrt p - Real.sqrt q) ^ 2 := by
        calc (p - q) ^ 2
            = (Real.sqrt p - Real.sqrt q) ^ 2 * (Real.sqrt p + Real.sqrt q) ^ 2 := by
                rw [← hprod, mul_pow]
          _ ≤ (Real.sqrt p - Real.sqrt q) ^ 2 * (2 * (p + q)) :=
                mul_le_mul_of_nonneg_left hsum_sq (sq_nonneg _)
          _ = 2 * (p + q) * (Real.sqrt p - Real.sqrt q) ^ 2 := by ring
      exact (div_le_iff₀ (by positivity)).mpr (hnum_le.trans_eq (by ring))
  exact ENNReal.ofReal_le_ofReal hpt

/-- **Le Cam's upper bound** relating squared Hellinger distance and triangular discrimination:
for all probability measures `μ, ν`, `ehellingerSq μ ν ≤ triangularDisc μ ν`. -/
theorem ehellingerSq_le_triangularDisc (μ ν : Measure α) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] :
    ehellingerSq μ ν ≤ triangularDisc μ ν := by
  set ξ := μ + ν
  have hμξ : μ ≪ ξ := Measure.AbsolutelyContinuous.rfl.add_right ν
  have hνξ : ν ≪ ξ := Measure.AbsolutelyContinuous.rfl.add_right' μ
  rw [ehellingerSq_def, triangularDisc_eq_lintegral (by simp) hμξ hνξ,
    ← lintegral_const_mul _ (by fun_prop)]
  refine lintegral_mono_ae ?_
  filter_upwards [μ.rnDeriv_ne_top ξ, ν.rnDeriv_ne_top ξ] with x hμtop hνtop
  set p := (μ.rnDeriv ξ x).toReal; set q := (ν.rnDeriv ξ x).toReal
  have hp : 0 ≤ p := ENNReal.toReal_nonneg; have hq : 0 ≤ q := ENNReal.toReal_nonneg
  have hhalf : (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / 2 : ℝ) := by
    rw [one_div, ENNReal.ofReal_inv_of_pos zero_lt_two]; norm_num
  have hpt : (1 / 2 : ℝ) * (Real.sqrt p - Real.sqrt q) ^ 2 ≤ (p - q) ^ 2 / (2 * (p + q)) := by
    rcases (add_nonneg hp hq).eq_or_lt with hpq0 | hpq_pos
    · have hp0 : p = 0 := by linarith
      have hq0 : q = 0 := by linarith
      simp [hp0, hq0]
    · have hprod : (Real.sqrt p - Real.sqrt q) * (Real.sqrt p + Real.sqrt q) = p - q := by
        rw [mul_comm]; ring_nf; rw [Real.sq_sqrt hp, Real.sq_sqrt hq]
      have hsum_sq : p + q ≤ (Real.sqrt p + Real.sqrt q) ^ 2 := by
        rw [add_sq, Real.sq_sqrt hp, Real.sq_sqrt hq]
        have : 0 ≤ 2 * (Real.sqrt p * Real.sqrt q) := by positivity
        linarith
      have hle : (p + q) * (Real.sqrt p - Real.sqrt q) ^ 2 ≤ (p - q) ^ 2 := by
        calc (p + q) * (Real.sqrt p - Real.sqrt q) ^ 2
            ≤ (Real.sqrt p + Real.sqrt q) ^ 2 * (Real.sqrt p - Real.sqrt q) ^ 2 :=
              mul_le_mul_of_nonneg_right hsum_sq (sq_nonneg _)
          _ = (p - q) ^ 2 := by rw [mul_comm, ← mul_pow, hprod]
      rw [mul_comm, ← div_div, le_div_iff₀ (show (0 : ℝ) < p + q by positivity),
        le_div_iff₀ zero_lt_two]
      linarith
  rw [hhalf, ← ENNReal.ofReal_mul (by norm_num)]
  exact ENNReal.ofReal_le_ofReal hpt

end BoundsAndLeCam

/-! ### Finite-space, Bernoulli evaluation, and non-vacuity witnesses -/

section Witnesses

variable {α : Type*} [MeasurableSpace α]

/-- **Finite-space formula for triangular discrimination**: for equal-mass finite measures `μ, ν` on
a finite measurable singleton space, `triangularDisc μ ν` equals
`∑ x, ENNReal.ofReal ((μ.real {x} - ν.real {x})^2 / (2 * (μ.real {x} + ν.real {x})))`. -/
theorem triangularDisc_fintype {β : Type*} [MeasurableSpace β] [Fintype β]
    [MeasurableSingletonClass β] (μ ν : Measure β) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hmass : μ Set.univ = ν Set.univ) :
    triangularDisc μ ν = ∑ x : β, ENNReal.ofReal
      ((μ.real {x} - ν.real {x}) ^ 2 / (2 * (μ.real {x} + ν.real {x}))) := by
  let ξ : Measure β := Measure.count
  have hμξ : μ ≪ ξ := Measure.AbsolutelyContinuous.mk fun s _ hξs ↦ by
    have hs_eq : s = ∅ := by
      by_contra hne
      obtain ⟨x, hx⟩ := Set.ne_empty_iff_nonempty.mp hne
      have h1 : (1 : ℝ≥0∞) ≤ ξ s :=
        (Measure.count_singleton x).symm.trans_le (measure_mono (Set.singleton_subset_iff.mpr hx))
      exact one_ne_zero (le_antisymm (h1.trans_eq hξs) bot_le)
    simp [hs_eq]
  have hνξ : ν ≪ ξ := Measure.AbsolutelyContinuous.mk fun s _ hξs ↦ by
    have hs_eq : s = ∅ := by
      by_contra hne
      obtain ⟨x, hx⟩ := Set.ne_empty_iff_nonempty.mp hne
      have h1 : (1 : ℝ≥0∞) ≤ ξ s :=
        (Measure.count_singleton x).symm.trans_le (measure_mono (Set.singleton_subset_iff.mpr hx))
      exact one_ne_zero (le_antisymm (h1.trans_eq hξs) bot_le)
    simp [hs_eq]
  rw [triangularDisc_eq_lintegral hmass hμξ hνξ, lintegral_fintype]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hξx : ξ {x} = 1 := Measure.count_singleton x
  rw [hξx, mul_one,
    Measure.rnDeriv_eq_measure_singleton_div (by rw [hξx]; exact one_ne_zero)
      (by rw [hξx]; exact ENNReal.one_ne_top),
    Measure.rnDeriv_eq_measure_singleton_div (by rw [hξx]; exact one_ne_zero)
      (by rw [hξx]; exact ENNReal.one_ne_top),
    hξx, div_one, div_one]
  rfl

/-- **Two-point Bernoulli evaluation**: for `p, q : unitInterval`,
`triangularDisc (bernoulliMeasure true false p) (bernoulliMeasure true false q)` equals the
explicit two-term ratio sum. -/
theorem triangularDisc_bernoulliMeasure (p q : unitInterval) :
    triangularDisc (bernoulliMeasure true false p) (bernoulliMeasure true false q) =
      ENNReal.ofReal (((p : ℝ) - (q : ℝ)) ^ 2 / (2 * ((p : ℝ) + (q : ℝ))) +
        ((1 - (p : ℝ)) - (1 - (q : ℝ))) ^ 2 / (2 * ((1 - (p : ℝ)) + (1 - (q : ℝ))))) := by
  rw [triangularDisc_fintype _ _ (by simp), Fintype.sum_bool]
  have hpt : (bernoulliMeasure true false p).real ({true} : Set Bool) = (p : ℝ) := by
    rw [bernoulliMeasure_real_apply_of_mem_of_notMem _ (MeasurableSet.singleton true) rfl
      (by decide)]
  have hqt : (bernoulliMeasure true false q).real ({true} : Set Bool) = (q : ℝ) := by
    rw [bernoulliMeasure_real_apply_of_mem_of_notMem _ (MeasurableSet.singleton true) rfl
      (by decide)]
  have hpf : (bernoulliMeasure true false p).real ({false} : Set Bool) = 1 - (p : ℝ) := by
    rw [bernoulliMeasure_real_apply_of_notMem_of_mem _ (MeasurableSet.singleton false)
      (by decide) rfl]
  have hqf : (bernoulliMeasure true false q).real ({false} : Set Bool) = 1 - (q : ℝ) := by
    rw [bernoulliMeasure_real_apply_of_notMem_of_mem _ (MeasurableSet.singleton false)
      (by decide) rfl]
  have hp_nn : (0 : ℝ) ≤ (p : ℝ) := p.property.1
  have hq_nn : (0 : ℝ) ≤ (q : ℝ) := q.property.1
  rw [hpt, hqt, hpf, hqf, ← ENNReal.ofReal_add]
  · refine div_nonneg (sq_nonneg _) (by positivity)
  · have hp1 : (0 : ℝ) ≤ 1 - (p : ℝ) := sub_nonneg.mpr p.property.2
    have hq1 : (0 : ℝ) ≤ 1 - (q : ℝ) := sub_nonneg.mpr q.property.2
    exact div_nonneg (sq_nonneg _) (by positivity)

/-- Distinct Dirac probability measures attain the maximum `triangularDisc = 1`. -/
theorem triangularDisc_dirac_ne [MeasurableSingletonClass α] {x y : α} (hxy : x ≠ y) :
    triangularDisc (Measure.dirac x) (Measure.dirac y) = 1 := by
  set μ : Measure α := Measure.dirac x
  set ν : Measure α := Measure.dirac y
  set ξ := μ + ν
  have hμξ : μ ≪ ξ := Measure.AbsolutelyContinuous.rfl.add_right ν
  have hνξ : ν ≪ ξ := Measure.AbsolutelyContinuous.rfl.add_right' μ
  rw [triangularDisc_eq_lintegral (by simp) hμξ hνξ, lintegral_add_measure,
    lintegral_dirac, lintegral_dirac]
  have hμx : μ {x} = 1 := Measure.dirac_apply_of_mem rfl
  have hνx : ν {x} = 0 := by simp [ν, hxy.symm]
  have hμy : μ {y} = 0 := by simp [μ, hxy]
  have hνy : ν {y} = 1 := Measure.dirac_apply_of_mem rfl
  have hξx : ξ {x} = 1 := by simp [ξ, hμx, hνx]
  have hξy : ξ {y} = 1 := by simp [ξ, hμy, hνy]
  have hrxμ : μ.rnDeriv ξ x = 1 := by
    rw [Measure.rnDeriv_eq_measure_singleton_div (by rw [hξx]; exact one_ne_zero)
      (by rw [hξx]; exact ENNReal.one_ne_top), hμx, hξx, div_one]
  have hrxν : ν.rnDeriv ξ x = 0 := by
    rw [Measure.rnDeriv_eq_measure_singleton_div (by rw [hξx]; exact one_ne_zero)
      (by rw [hξx]; exact ENNReal.one_ne_top), hνx, hξx, ENNReal.zero_div]
  have hryμ : μ.rnDeriv ξ y = 0 := by
    rw [Measure.rnDeriv_eq_measure_singleton_div (by rw [hξy]; exact one_ne_zero)
      (by rw [hξy]; exact ENNReal.one_ne_top), hμy, hξy, ENNReal.zero_div]
  have hryν : ν.rnDeriv ξ y = 1 := by
    rw [Measure.rnDeriv_eq_measure_singleton_div (by rw [hξy]; exact one_ne_zero)
      (by rw [hξy]; exact ENNReal.one_ne_top), hνy, hξy, div_one]
  dsimp only
  rw [hrxμ, hrxν, hryμ, hryν]
  simp only [ENNReal.toReal_one, ENNReal.toReal_zero]
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

/-- **Non-vacuity witness on `Bool`**: exhibits both distinct interior Bernoulli probability
measures with strictly intermediate `0 < Δ(μ, ν) < 1` and distinct Dirac measures attaining
`Δ = 1`. -/
theorem exists_bool_triangularDisc_interior_and_singular :
    (∃ μ ν : Measure Bool, IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
      0 < triangularDisc μ ν ∧ triangularDisc μ ν < 1) ∧
      triangularDisc (Measure.dirac true) (Measure.dirac false) = 1 := by
  let p : unitInterval := ⟨1 / 4, by norm_num, by norm_num⟩
  let q : unitInterval := ⟨3 / 4, by norm_num, by norm_num⟩
  refine ⟨⟨bernoulliMeasure true false p, bernoulliMeasure true false q,
    inferInstance, inferInstance, ?_, ?_⟩, triangularDisc_dirac_ne (by decide)⟩
  · rw [triangularDisc_bernoulliMeasure]
    norm_num [p, q]
  · rw [triangularDisc_bernoulliMeasure]
    exact ENNReal.ofReal_lt_one.mpr (by norm_num [p, q])

end Witnesses

end InformationTheory
