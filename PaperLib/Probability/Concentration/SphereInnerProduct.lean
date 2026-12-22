module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import TauCeti.Probability.Distributions.Beta.Basic
import TauCeti.Probability.Distributions.Uniform.Sphere.Coordinate
import TauCeti.Probability.Distributions.Uniform.Sphere.OneDimensional

/-!
# Sub-Gaussian Inner-Product Concentration on the Unit Sphere

Exponential tail bounds for linear observables `ξ ↦ ⟪v, ξ⟫_ℝ` and independent pairwise inner
products `⟪ξ, η⟫_ℝ` on the unit sphere `Metric.sphere (0 : E) 1` equipped with
`TauCeti.Probability.uniformSphereMeasure E` in any finite-dimensional real inner product space `E`
of positive dimension `d = Module.finrank ℝ E ≥ 1`:

1. **Moment-generating function bound**: for `d ≥ 5` and any unit vector
   `u : Metric.sphere (0 : E) 1`,
   `∫ ξ, Real.exp (t * ⟪(u : E), (ξ : E)⟫_ℝ) ∂uniformSphereMeasure E` is at most
   `4 * Real.exp (t ^ 2 / (2 * (d - 3)))`, proved via the Beta projection law
   `TauCeti.Probability.map_inner_uniformSphereMeasure` and Gaussian comparison on `(-1, 1)`.
2. **Sub-Gaussian tail bounds for single and independent spherical draws**:
   - `ProbabilityTheory.measureReal_abs_inner_ge_uniformSphereMeasure_sphere_le`: for all `d ≥ 1`
     and `ε ≥ 0`, `(uniformSphereMeasure E).real {ξ | ε ≤ |⟪(u : E), (ξ : E)⟫_ℝ|}` is at most
     `2 * Real.exp (-(1 / 32) * d * ε ^ 2)`.
   - `ProbabilityTheory.measureReal_abs_inner_ge_uniformSphereMeasure_le_of_norm_le_one`: extension
     to arbitrary vectors `v : E` with `‖v‖ ≤ 1`.
   - `ProbabilityTheory.IndepFun.measureReal_abs_inner_ge_uniformSphereMeasure_le`: Fubini
     conditioning bound for two independent uniformly distributed spherical random vectors
     `X, Y`.
3. **Non-vacuity and constant-sharpness witnesses**:
   - `ProbabilityTheory.exists_pos_measureReal_abs_inner_ge_uniformSphereMeasure`: positive tail
     mass and exponential bound on `EuclideanSpace ℝ (Fin 8)` at `ε = 1 / 2`.
   - `ProbabilityTheory.not_measureReal_abs_inner_ge_uniformSphereMeasure_le_of_lt`: failure of the
     `d = 1`, `ε = 1` bound for any decay constant `c > Real.log 2`.

## Main declarations

* `ProbabilityTheory.integral_exp_mul_inner_uniformSphereMeasure_le`
* `ProbabilityTheory.measureReal_abs_inner_ge_uniformSphereMeasure_sphere_le`
* `ProbabilityTheory.measureReal_abs_inner_ge_uniformSphereMeasure_le_of_norm_le_one`
* `ProbabilityTheory.IndepFun.measureReal_abs_inner_ge_uniformSphereMeasure_le`
* `ProbabilityTheory.exists_pos_measureReal_abs_inner_ge_uniformSphereMeasure`
* `ProbabilityTheory.not_measureReal_abs_inner_ge_uniformSphereMeasure_le_of_lt`

## References

* Jules Berman, Tobias Blickhan, Benjamin Peherstorfer, *Stochastic Lifting for Generating
  Trajectories of Stochastic Physical Systems*, arXiv:2605.29194 (2026) (source licensed under
  CC BY 4.0).
-/

public section

open MeasureTheory ProbabilityTheory Metric Set
open scoped ENNReal InnerProductSpace

namespace ProbabilityTheory

section Helpers

private lemma one_sub_ge_exp_neg_two_mul {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2) :
    Real.exp (-2 * u) ≤ 1 - u := by
  have h1 : 1 - u ≥ 1 / 2 := by linarith
  have h2 : (1 + 2 * u) * (1 - u) ≥ 1 := by nlinarith
  have hexp : 1 + 2 * u ≤ Real.exp (2 * u) := by linarith [Real.add_one_le_exp (2 * u)]
  have hpos : 0 < Real.exp (2 * u) := Real.exp_pos _
  rw [show -2 * u = -(2 * u) by ring, Real.exp_neg, inv_eq_one_div, div_le_iff₀ hpos]
  nlinarith

private lemma exp_two_gt_four : (4 : ℝ) < Real.exp 2 := by
  have h1 : (3 / 2 : ℝ) ≤ (1 / 2 : ℝ) + 1 := by norm_num
  have hbase : (3 / 2 : ℝ) ≤ Real.exp (1 / 2 : ℝ) :=
    h1.trans (Real.add_one_le_exp (1 / 2 : ℝ))
  have hpow : (3 / 2 : ℝ) ^ 4 ≤ Real.exp (1 / 2 : ℝ) ^ 4 :=
    pow_le_pow_left₀ (by norm_num) hbase 4
  rw [← Real.exp_natCast_mul] at hpow
  have hnum : (4 : ℝ) < (3 / 2 : ℝ) ^ 4 := by norm_num
  have hexp : Real.exp ((4 : ℕ) * (1 / 2 : ℝ)) = Real.exp 2 := by norm_num
  rw [hexp] at hpow
  exact lt_of_lt_of_le hnum hpow

private lemma sqrt_pi_le_two : √Real.pi ≤ 2 := by
  calc √Real.pi ≤ √(2 ^ 2 : ℝ) := Real.sqrt_le_sqrt (by linarith [Real.pi_lt_four])
    _ = 2 := Real.sqrt_sq (by norm_num)

private lemma beta_self_lower_bound {a : ℝ} (ha : 2 ≤ a) :
    (1 / 4 : ℝ) ^ (a - 1) / (4 * √(a - 1)) ≤ ProbabilityTheory.beta a a := by
  set b : ℝ := a - 1
  have hb1 : 1 ≤ b := by dsimp [b]; linarith
  have hb_pos : 0 < b := by linarith
  have ha_pos : 0 < a := by linarith
  have hsqrt_ge : 1 ≤ √b := Real.one_le_sqrt.mpr hb1
  have hsqrt_pos : 0 < √b := by linarith
  let _ := ProbabilityTheory.isProbabilityMeasureBeta ha_pos ha_pos
  have hprob : (1 : ℝ) = ∫ _ : ℝ, (1 : ℝ) ∂ProbabilityTheory.betaMeasure a a := by
    simp [measureReal_def]
  rw [TauCeti.Probability.integral_betaMeasure_eq_one_div_beta_smul ha_pos ha_pos] at hprob
  simp only [smul_eq_mul, mul_one, one_div] at hprob
  have hbeta_pos : 0 < ProbabilityTheory.beta a a := ProbabilityTheory.beta_pos ha_pos ha_pos
  have hbeta_eq : ProbabilityTheory.beta a a =
      ∫ y in Ioo (0 : ℝ) 1, y ^ b * (1 - y) ^ b := by
    have h := congrArg (fun z : ℝ ↦ ProbabilityTheory.beta a a * z) hprob
    rw [← mul_assoc, mul_inv_cancel₀ hbeta_pos.ne', one_mul] at h
    simpa [b] using h
  have hint_Ioo : IntegrableOn (fun y : ℝ ↦ y ^ b * (1 - y) ^ b) (Ioo (0 : ℝ) 1) := by
    have hint1 : Integrable (fun _ : ℝ ↦ (1 : ℝ)) (ProbabilityTheory.betaMeasure a a) :=
      integrable_const 1
    rw [TauCeti.Probability.integrable_betaMeasure_iff ha_pos ha_pos] at hint1
    have hcongr : EqOn (fun y : ℝ ↦ ProbabilityTheory.beta a a *
          (ProbabilityTheory.betaPDFReal a a y • (1 : ℝ)))
        (fun y : ℝ ↦ y ^ b * (1 - y) ^ b) (Ioo (0 : ℝ) 1) := by
      intro y hy
      simp only [ProbabilityTheory.betaPDFReal, mem_Ioo.mp hy, and_self, ↓reduceIte, smul_eq_mul,
        mul_one, one_div]
      dsimp [b]
      field_simp [hbeta_pos.ne']
    have hint_mul : IntegrableOn (fun y : ℝ ↦ ProbabilityTheory.beta a a *
        (ProbabilityTheory.betaPDFReal a a y • (1 : ℝ))) (Ioo 0 1) :=
      hint1.integrableOn.const_mul (ProbabilityTheory.beta a a)
    exact hint_mul.congr_fun hcongr measurableSet_Ioo
  set δ : ℝ := 1 / (4 * √b)
  have hδ_pos : 0 < δ := by dsimp [δ]; positivity
  have hδ_le : δ ≤ 1 / 4 := by
    dsimp [δ]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  set J : Set ℝ := Icc (1 / 2 - δ) (1 / 2 + δ)
  have hJ_sub : J ⊆ Ioo (0 : ℝ) 1 := fun y hy ↦ ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hJ_meas : MeasurableSet J := measurableSet_Icc
  have hnonneg : ∀ y ∈ Ioo (0 : ℝ) 1, 0 ≤ y ^ b * (1 - y) ^ b := fun y hy ↦
    mul_nonneg (Real.rpow_nonneg hy.1.le _) (Real.rpow_nonneg (sub_nonneg.mpr hy.2.le) _)
  have hJ_low : ∀ y ∈ J, (1 / 4 : ℝ) ^ b * (1 / 2) ≤ y ^ b * (1 - y) ^ b := by
    intro y hy
    have hy01 : y ∈ Ioo (0 : ℝ) 1 := hJ_sub hy
    have hmul_rpow : y ^ b * (1 - y) ^ b = (y * (1 - y)) ^ b :=
      (Real.mul_rpow hy01.1.le (sub_nonneg.mpr hy01.2.le)).symm
    have hprod_eq : y * (1 - y) = (1 - (-1 + 2 * y) ^ 2) / 4 := by ring
    have hz_abs : |-1 + 2 * y| ≤ 1 / (2 * √b) := by
      have h1 : -δ ≤ y - 1 / 2 := by linarith [hy.1]
      have h2 : y - 1 / 2 ≤ δ := by linarith [hy.2]
      have habs : |y - 1 / 2| ≤ δ := abs_le.mpr ⟨h1, h2⟩
      rw [show -1 + 2 * y = 2 * (y - 1 / 2) by ring, abs_mul, abs_of_pos two_pos]
      calc 2 * |y - 1 / 2| ≤ 2 * δ := by gcongr
        _ = 1 / (2 * √b) := by dsimp [δ]; field_simp; ring
    have hz_sq : (-1 + 2 * y) ^ 2 ≤ 1 / (4 * b) := by
      have hsq : |-1 + 2 * y| ^ 2 ≤ (1 / (2 * √b)) ^ 2 :=
        sq_le_sq' (by linarith [abs_nonneg (-1 + 2 * y)]) hz_abs
      rw [sq_abs] at hsq
      refine hsq.trans_eq ?_
      rw [div_pow, one_pow, mul_pow, Real.sq_sqrt hb_pos.le]
      ring
    have hz_half : (-1 + 2 * y) ^ 2 ≤ 1 / 2 := by
      have hle : 1 / (4 * b) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith
      exact hz_sq.trans hle
    have hexp_mul : (1 / 4 : ℝ) * Real.exp (-2 * (-1 + 2 * y) ^ 2) ≤ y * (1 - y) := by
      rw [hprod_eq]
      linarith [one_sub_ge_exp_neg_two_mul (sq_nonneg _) hz_half]
    have hrpow_le : ((1 / 4 : ℝ) * Real.exp (-2 * (-1 + 2 * y) ^ 2)) ^ b ≤
        (y * (1 - y)) ^ b :=
      Real.rpow_le_rpow (by positivity) hexp_mul hb_pos.le
    rw [Real.mul_rpow (by norm_num) (Real.exp_pos _).le, ← Real.exp_mul] at hrpow_le
    have hexp_half : (1 / 2 : ℝ) ≤ Real.exp (-2 * (-1 + 2 * y) ^ 2 * b) := by
      have harg : (-1 / 2 : ℝ) ≤ -2 * (-1 + 2 * y) ^ 2 * b := by
        have hmul : 2 * b * (-1 + 2 * y) ^ 2 ≤ 2 * b * (1 / (4 * b)) :=
          mul_le_mul_of_nonneg_left hz_sq (by positivity)
        have hhalf_eq : 2 * b * (1 / (4 * b)) = 1 / 2 := by field_simp; ring
        linarith
      have hadd := Real.add_one_le_exp (-1 / 2 : ℝ)
      exact (by linarith : (1 / 2 : ℝ) ≤ -1 / 2 + 1).trans (hadd.trans (Real.exp_le_exp.mpr harg))
    rw [hmul_rpow]
    calc (1 / 4 : ℝ) ^ b * (1 / 2)
        ≤ (1 / 4 : ℝ) ^ b * Real.exp (-2 * (-1 + 2 * y) ^ 2 * b) := by gcongr
      _ ≤ (y * (1 - y)) ^ b := hrpow_le
  have hconst_int : IntegrableOn (fun _ : ℝ ↦ (1 / 4 : ℝ) ^ b * (1 / 2)) J :=
    integrableOn_const (hs := measure_Icc_lt_top.ne)
  calc (1 / 4 : ℝ) ^ b / (4 * √b)
      = ((1 / 2 + δ) - (1 / 2 - δ)) * ((1 / 4 : ℝ) ^ b * (1 / 2)) := by
          dsimp [δ]; field_simp; ring
    _ = ∫ _ in J, ((1 / 4 : ℝ) ^ b * (1 / 2)) := by
          rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (by linarith)]
    _ ≤ ∫ y in J, y ^ b * (1 - y) ^ b :=
          setIntegral_mono_on hconst_int (hint_Ioo.mono_set hJ_sub) hJ_meas hJ_low
    _ ≤ ∫ y in Ioo (0 : ℝ) 1, y ^ b * (1 - y) ^ b :=
          setIntegral_mono_set hint_Ioo (ae_restrict_of_forall_mem measurableSet_Ioo hnonneg)
            hJ_sub.eventuallySubset
    _ = ProbabilityTheory.beta a a := hbeta_eq.symm

end Helpers

section SphereConcentration

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Moment-generating function bound for a unit-vector projection on the sphere**: in dimension
`d = Module.finrank ℝ E ≥ 5`, for any unit vector `u : Metric.sphere (0 : E) 1` and any real
parameter `t : ℝ`,
`∫ ξ, Real.exp (t * ⟪(u : E), (ξ : E)⟫_ℝ) ∂uniformSphereMeasure E` is at most
`4 * Real.exp (t ^ 2 / (2 * (d - 3)))`. -/
theorem integral_exp_mul_inner_uniformSphereMeasure_le (hd : 5 ≤ Module.finrank ℝ E)
    (u : Metric.sphere (0 : E) 1) (t : ℝ) :
    ∫ ξ : Metric.sphere (0 : E) 1, Real.exp (t * ⟪(u : E), (ξ : E)⟫_ℝ)
        ∂TauCeti.Probability.uniformSphereMeasure E ≤
      4 * Real.exp (t ^ 2 / (2 * ((Module.finrank ℝ E : ℝ) - 3))) := by
  have hd2 : 2 ≤ Module.finrank ℝ E := by omega
  have hu : ‖(u : E)‖ = 1 := norm_eq_of_mem_sphere u
  set a : ℝ := ((Module.finrank ℝ E : ℝ) - 1) / 2
  set b : ℝ := a - 1
  have ha2 : 2 ≤ a := by
    dsimp [a]
    have hd_real : (5 : ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast hd
    linarith
  have hb1 : 1 ≤ b := by dsimp [b]; linarith
  have hb_pos : 0 < b := by linarith
  have ha_pos : 0 < a := by linarith
  have hbeta_pos : 0 < ProbabilityTheory.beta a a := ProbabilityTheory.beta_pos ha_pos ha_pos
  let Z : Metric.sphere (0 : E) 1 → ℝ := fun ξ ↦ ⟪(u : E), (ξ : E)⟫_ℝ
  have hZ_meas : Measurable Z := (continuous_const.inner continuous_subtypeVal).measurable
  have hmap : (TauCeti.Probability.uniformSphereMeasure E).map Z =
      (ProbabilityTheory.betaMeasure a a).map (fun y : ℝ ↦ -1 + 2 * y) := by
    simpa [Z, hu, a] using TauCeti.Probability.map_inner_uniformSphereMeasure hd2 (u : E)
  have hexp_aesm : ∀ ν : Measure ℝ,
      AEStronglyMeasurable (fun z : ℝ ↦ Real.exp (t * z)) ν := fun _ ↦ by fun_prop
  have hint_sph :
      ∫ ξ : Metric.sphere (0 : E) 1, Real.exp (t * Z ξ)
          ∂TauCeti.Probability.uniformSphereMeasure E =
        ∫ y : ℝ, Real.exp (t * (-1 + 2 * y)) ∂ProbabilityTheory.betaMeasure a a := by
    calc ∫ ξ : Metric.sphere (0 : E) 1, Real.exp (t * Z ξ)
            ∂TauCeti.Probability.uniformSphereMeasure E
        = ∫ z : ℝ, Real.exp (t * z)
            ∂((TauCeti.Probability.uniformSphereMeasure E).map Z) :=
          (integral_map hZ_meas.aemeasurable (hexp_aesm _)).symm
      _ = ∫ z : ℝ, Real.exp (t * z)
            ∂((ProbabilityTheory.betaMeasure a a).map (fun y : ℝ ↦ -1 + 2 * y)) := by
          rw [hmap]
      _ = ∫ y : ℝ, Real.exp (t * (-1 + 2 * y)) ∂ProbabilityTheory.betaMeasure a a :=
          integral_map (by fun_prop) (hexp_aesm _)
  rw [hint_sph, TauCeti.Probability.integral_betaMeasure_eq_one_div_beta_smul ha_pos ha_pos]
  simp only [smul_eq_mul, one_div]
  let g : ℝ → ℝ := fun y ↦
    (1 / 4 : ℝ) ^ b * Real.exp (-b * (-1 + 2 * y) ^ 2 + t * (-1 + 2 * y))
  let y₀ : ℝ := 1 / 2 + t / (4 * b)
  have hg_eq : ∀ y : ℝ, g y =
      ((1 / 4 : ℝ) ^ b * Real.exp (t ^ 2 / (4 * b))) *
        Real.exp (-(4 * b) * (y - y₀) ^ 2) := fun y ↦ by
    dsimp [g, y₀]
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    field_simp
    ring
  have hg_int : Integrable g volume := by
    have hgauss : Integrable (fun y : ℝ ↦ Real.exp (-(4 * b) * (y - y₀) ^ 2)) volume :=
      (integrable_exp_neg_mul_sq (by positivity : 0 < 4 * b)).comp_sub_right y₀
    exact (hgauss.const_mul ((1 / 4 : ℝ) ^ b * Real.exp (t ^ 2 / (4 * b)))).congr
      (.of_forall fun y ↦ (hg_eq y).symm)
  have hg_integral : ∫ y : ℝ, g y =
      (1 / 4 : ℝ) ^ b * Real.exp (t ^ 2 / (4 * b)) * √(Real.pi / (4 * b)) := by
    simp_rw [hg_eq]
    rw [integral_const_mul, integral_sub_right_eq_self (fun y : ℝ ↦ Real.exp (-(4 * b) * y ^ 2)),
      integral_gaussian (4 * b), mul_assoc]
  have hnum_le :
      ∫ y in Ioo (0 : ℝ) 1, (y ^ b * (1 - y) ^ b) * Real.exp (t * (-1 + 2 * y)) ≤
        ∫ y : ℝ, g y := by
    have h_on : ∀ y ∈ Ioo (0 : ℝ) 1,
        (y ^ b * (1 - y) ^ b) * Real.exp (t * (-1 + 2 * y)) ≤ g y := fun y hy ↦ by
      have hmul_rpow : y ^ b * (1 - y) ^ b = (y * (1 - y)) ^ b :=
        (Real.mul_rpow hy.1.le (sub_nonneg.mpr hy.2.le)).symm
      have hprod_eq : y * (1 - y) = (1 - (-1 + 2 * y) ^ 2) / 4 := by ring
      have hprod_nonneg : 0 ≤ y * (1 - y) := mul_nonneg hy.1.le (sub_nonneg.mpr hy.2.le)
      have hadd := Real.add_one_le_exp (-(-1 + 2 * y) ^ 2)
      have hle1 : y * (1 - y) ≤ (1 / 4 : ℝ) * Real.exp (-(-1 + 2 * y) ^ 2) := by
        rw [hprod_eq]
        linarith
      have hrpow := Real.rpow_le_rpow hprod_nonneg hle1 hb_pos.le
      rw [Real.mul_rpow (by norm_num) (Real.exp_pos _).le, ← Real.exp_mul] at hrpow
      rw [hmul_rpow]
      calc (y * (1 - y)) ^ b * Real.exp (t * (-1 + 2 * y))
          ≤ ((1 / 4 : ℝ) ^ b * Real.exp (-(-1 + 2 * y) ^ 2 * b)) *
              Real.exp (t * (-1 + 2 * y)) := by gcongr
        _ = g y := by
            dsimp [g]
            rw [mul_assoc, ← Real.exp_add]
            congr 2
            ring
    have hg_nonneg : 0 ≤ᵐ[volume] g := .of_forall fun y ↦ by dsimp [g]; positivity
    have hg_int_Ioo : IntegrableOn g (Ioo 0 1) volume := hg_int.integrableOn
    have hf_int_Ioo : IntegrableOn
        (fun y : ℝ ↦ (y ^ b * (1 - y) ^ b) * Real.exp (t * (-1 + 2 * y))) (Ioo 0 1) volume := by
      have hcont : Continuous
          (fun y : ℝ ↦ (y ^ b * (1 - y) ^ b) * Real.exp (t * (-1 + 2 * y))) :=
        ((continuous_id.rpow_const fun _ ↦ Or.inr hb_pos.le).mul
          ((continuous_const.sub continuous_id).rpow_const fun _ ↦ Or.inr hb_pos.le)).mul
          (Real.continuous_exp.comp
            (continuous_const.mul (continuous_const.add (continuous_const.mul continuous_id))))
      refine Integrable.mono hg_int_Ioo hcont.aestronglyMeasurable
        (ae_restrict_of_forall_mem measurableSet_Ioo fun y hy ↦ ?_)
      have hnn : 0 ≤ (y ^ b * (1 - y) ^ b) * Real.exp (t * (-1 + 2 * y)) :=
        mul_nonneg (mul_nonneg (Real.rpow_nonneg hy.1.le _)
          (Real.rpow_nonneg (sub_nonneg.mpr hy.2.le) _)) (Real.exp_pos _).le
      rw [Real.norm_of_nonneg hnn, Real.norm_of_nonneg (by dsimp [g]; positivity)]
      exact h_on y hy
    calc ∫ y in Ioo (0 : ℝ) 1, (y ^ b * (1 - y) ^ b) * Real.exp (t * (-1 + 2 * y))
        ≤ ∫ y in Ioo (0 : ℝ) 1, g y :=
          setIntegral_mono_ae_restrict hf_int_Ioo hg_int_Ioo
            (ae_restrict_of_forall_mem measurableSet_Ioo h_on)
      _ ≤ ∫ y : ℝ, g y := setIntegral_le_integral hg_int hg_nonneg
  have hbeta_lb := beta_self_lower_bound ha2
  have hinv_le : (ProbabilityTheory.beta a a)⁻¹ ≤ (4 * √b) / (1 / 4 : ℝ) ^ b := by
    rw [inv_eq_one_div, div_le_div_iff₀ hbeta_pos (by positivity)]
    have hmul : (1 / 4 : ℝ) ^ b / (4 * √b) * (4 * √b) ≤ ProbabilityTheory.beta a a * (4 * √b) :=
      mul_le_mul_of_nonneg_right hbeta_lb (by positivity)
    have hcancel : (1 / 4 : ℝ) ^ b / (4 * √b) * (4 * √b) = (1 / 4 : ℝ) ^ b := by
      field_simp
    linarith
  have hsqrt_pi : √Real.pi ≤ 2 := sqrt_pi_le_two
  have hsqrt_div : √(Real.pi / (4 * b)) = √Real.pi / (2 * √b) := by
    rw [Real.sqrt_div Real.pi_nonneg, show (4 * b : ℝ) = 2 ^ 2 * b by ring,
      Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  have hb_eq : 4 * b = 2 * ((Module.finrank ℝ E : ℝ) - 3) := by
    dsimp [b, a]
    ring
  calc (ProbabilityTheory.beta a a)⁻¹ *
        ∫ y in Ioo (0 : ℝ) 1, (y ^ b * (1 - y) ^ b) * Real.exp (t * (-1 + 2 * y))
      ≤ ((4 * √b) / (1 / 4 : ℝ) ^ b) *
          ((1 / 4 : ℝ) ^ b * Real.exp (t ^ 2 / (4 * b)) * √(Real.pi / (4 * b))) := by
        refine mul_le_mul hinv_le (hnum_le.trans_eq hg_integral) ?_ (by positivity)
        refine setIntegral_nonneg measurableSet_Ioo fun y hy ↦ ?_
        exact mul_nonneg (mul_nonneg (Real.rpow_nonneg hy.1.le _)
          (Real.rpow_nonneg (sub_nonneg.mpr hy.2.le) _)) (Real.exp_pos _).le
    _ = 2 * √Real.pi * Real.exp (t ^ 2 / (4 * b)) := by
        rw [hsqrt_div]
        have h4b : (1 / 4 : ℝ) ^ b ≠ 0 := by positivity
        have hsb : √b ≠ 0 := by positivity
        field_simp
        ring
    _ ≤ 2 * 2 * Real.exp (t ^ 2 / (4 * b)) := by gcongr
    _ = 4 * Real.exp (t ^ 2 / (2 * ((Module.finrank ℝ E : ℝ) - 3))) := by
        rw [hb_eq]
        ring

private lemma measureReal_inner_ge_uniformSphereMeasure_le (hd : 5 ≤ Module.finrank ℝ E)
    (u : Metric.sphere (0 : E) 1) {ε : ℝ} (hε : 0 ≤ ε) :
    (TauCeti.Probability.uniformSphereMeasure E).real
        {ξ : Metric.sphere (0 : E) 1 | ε ≤ ⟪(u : E), (ξ : E)⟫_ℝ} ≤
      4 * Real.exp (-(((Module.finrank ℝ E : ℝ) - 3) / 2) * ε ^ 2) := by
  have hd_pos : 0 < Module.finrank ℝ E := by omega
  have : Nontrivial E := Module.nontrivial_of_finrank_pos hd_pos
  set b : ℝ := ((Module.finrank ℝ E : ℝ) - 3) / 2
  have hb_pos : 0 < b := by
    dsimp [b]
    have hd_real : (5 : ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast hd
    linarith
  set t : ℝ := 2 * b * ε
  have ht_nonneg : 0 ≤ t := by positivity
  have hint : Integrable (fun ξ : Metric.sphere (0 : E) 1 ↦ Real.exp (t * ⟪(u : E), (ξ : E)⟫_ℝ))
      (TauCeti.Probability.uniformSphereMeasure E) := by
    simpa only [real_inner_smul_left] using
      TauCeti.Probability.integrable_exp_inner_uniformSphereMeasure (t • (u : E))
  have hchernoff := measure_ge_le_exp_mul_mgf
    (μ := TauCeti.Probability.uniformSphereMeasure E)
    (X := fun ξ : Metric.sphere (0 : E) 1 ↦ ⟪(u : E), (ξ : E)⟫_ℝ) ε ht_nonneg hint
  refine hchernoff.trans ?_
  rw [mgf]
  have hmgf := integral_exp_mul_inner_uniformSphereMeasure_le hd u t
  have hexp_eq :
      Real.exp (-t * ε) * (4 * Real.exp (t ^ 2 / (2 * ((Module.finrank ℝ E : ℝ) - 3)))) =
        4 * Real.exp (-b * ε ^ 2) := by
    rw [mul_left_comm, ← Real.exp_add]
    congr 2
    dsimp [t, b]
    have hd_real : (5 : ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast hd
    have hd3 : (Module.finrank ℝ E : ℝ) - 3 ≠ 0 := by linarith
    field_simp
    ring
  calc Real.exp (-t * ε) *
        ∫ x : Metric.sphere (0 : E) 1, Real.exp (t * ⟪(u : E), (x : E)⟫_ℝ)
          ∂TauCeti.Probability.uniformSphereMeasure E
      ≤ Real.exp (-t * ε) *
          (4 * Real.exp (t ^ 2 / (2 * ((Module.finrank ℝ E : ℝ) - 3)))) :=
        mul_le_mul_of_nonneg_left hmgf (Real.exp_pos _).le
    _ = 4 * Real.exp (-b * ε ^ 2) := hexp_eq

/-- **Sub-Gaussian tail bound for unit-vector inner products on the unit sphere**: in any
nontrivial finite-dimensional real inner product space `E` (`d = Module.finrank ℝ E ≥ 1`), for
every unit vector `u : Metric.sphere (0 : E) 1` and every `ε ≥ 0`,
`(uniformSphereMeasure E).real {ξ | ε ≤ |⟪(u : E), (ξ : E)⟫_ℝ|}` is at most
`2 * Real.exp (-(1 / 32) * d * ε ^ 2)`. -/
theorem measureReal_abs_inner_ge_uniformSphereMeasure_sphere_le [Nontrivial E]
    (u : Metric.sphere (0 : E) 1) {ε : ℝ} (hε : 0 ≤ ε) :
    (TauCeti.Probability.uniformSphereMeasure E).real
        {ξ : Metric.sphere (0 : E) 1 | ε ≤ |⟪(u : E), (ξ : E)⟫_ℝ|} ≤
      2 * Real.exp (-(1 / 32 : ℝ) * (Module.finrank ℝ E : ℝ) * ε ^ 2) := by
  by_cases hd5 : 5 ≤ Module.finrank ℝ E
  · set b : ℝ := ((Module.finrank ℝ E : ℝ) - 3) / 2
    have hb_pos : 0 < b := by
      dsimp [b]
      have hd_real : (5 : ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast hd5
      linarith
    have hd_le_5b : (Module.finrank ℝ E : ℝ) ≤ 5 * b := by
      dsimp [b]
      have hd_real : (5 : ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast hd5
      linarith
    by_cases hsmall : b * ε ^ 2 ≤ 8 / 3
    · have harg : (-1 / 2 : ℝ) ≤ -(1 / 32 : ℝ) * (Module.finrank ℝ E : ℝ) * ε ^ 2 := by
        have h1 : (1 / 32 : ℝ) * (Module.finrank ℝ E : ℝ) * ε ^ 2 ≤ (5 / 32 : ℝ) * (b * ε ^ 2) := by
          have hmul : (Module.finrank ℝ E : ℝ) * ε ^ 2 ≤ (5 * b) * ε ^ 2 :=
            mul_le_mul_of_nonneg_right hd_le_5b (sq_nonneg ε)
          linarith
        linarith
      have hexp : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 32 : ℝ) * (Module.finrank ℝ E : ℝ) * ε ^ 2) := by
        have hadd := Real.add_one_le_exp (-1 / 2 : ℝ)
        exact (by linarith : (1 / 2 : ℝ) ≤ -1 / 2 + 1).trans (hadd.trans (Real.exp_le_exp.mpr harg))
      exact measureReal_le_one.trans (by linarith)
    · push Not at hsmall
      have hup := measureReal_inner_ge_uniformSphereMeasure_le hd5 u hε
      have hdown : (TauCeti.Probability.uniformSphereMeasure E).real
          {ξ : Metric.sphere (0 : E) 1 |
            ε ≤ ⟪((-u : Metric.sphere (0 : E) 1) : E), (ξ : E)⟫_ℝ} ≤
          4 * Real.exp (-b * ε ^ 2) :=
        measureReal_inner_ge_uniformSphereMeasure_le hd5 (-u) hε
      have hsub : {ξ : Metric.sphere (0 : E) 1 | ε ≤ |⟪(u : E), (ξ : E)⟫_ℝ|} ⊆
          {ξ : Metric.sphere (0 : E) 1 | ε ≤ ⟪(u : E), (ξ : E)⟫_ℝ} ∪
          {ξ : Metric.sphere (0 : E) 1 |
            ε ≤ ⟪((-u : Metric.sphere (0 : E) 1) : E), (ξ : E)⟫_ℝ} := by
        intro ξ hξ
        rw [Set.mem_ofPred_eq] at hξ
        rw [Set.mem_union, Set.mem_ofPred_eq, Set.mem_ofPred_eq]
        change ε ≤ ⟪(u : E), (ξ : E)⟫_ℝ ∨ ε ≤ ⟪-(u : E), (ξ : E)⟫_ℝ
        rw [inner_neg_left]
        rcases le_abs'.mp hξ with h | h
        · exact Or.inr (by linarith)
        · exact Or.inl h
      have h8 : (TauCeti.Probability.uniformSphereMeasure E).real
          {ξ : Metric.sphere (0 : E) 1 | ε ≤ |⟪(u : E), (ξ : E)⟫_ℝ|} ≤
          8 * Real.exp (-b * ε ^ 2) :=
        (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans (by linarith))
      have hdiff : (2 : ℝ) ≤ b * ε ^ 2 - (1 / 32 : ℝ) * (Module.finrank ℝ E : ℝ) * ε ^ 2 := by
        have h1 : (1 / 32 : ℝ) * (Module.finrank ℝ E : ℝ) * ε ^ 2 ≤ (5 / 32 : ℝ) * (b * ε ^ 2) := by
          have hmul : (Module.finrank ℝ E : ℝ) * ε ^ 2 ≤ (5 * b) * ε ^ 2 :=
            mul_le_mul_of_nonneg_right hd_le_5b (sq_nonneg ε)
          linarith
        linarith
      have hexp4 :
          (4 : ℝ) ≤ Real.exp (b * ε ^ 2 - (1 / 32 : ℝ) * (Module.finrank ℝ E : ℝ) * ε ^ 2) :=
        exp_two_gt_four.le.trans (Real.exp_le_exp.mpr hdiff)
      have hcmp : 8 * Real.exp (-b * ε ^ 2) ≤
          2 * Real.exp (-(1 / 32 : ℝ) * (Module.finrank ℝ E : ℝ) * ε ^ 2) := by
        have hmul : 4 * Real.exp (-b * ε ^ 2) ≤
            Real.exp (b * ε ^ 2 - (1 / 32 : ℝ) * (Module.finrank ℝ E : ℝ) * ε ^ 2) *
              Real.exp (-b * ε ^ 2) :=
          mul_le_mul_of_nonneg_right hexp4 (Real.exp_pos _).le
        rw [← Real.exp_add] at hmul
        have heq : (b * ε ^ 2 - (1 / 32 : ℝ) * (Module.finrank ℝ E : ℝ) * ε ^ 2) + -b * ε ^ 2 =
            -(1 / 32 : ℝ) * (Module.finrank ℝ E : ℝ) * ε ^ 2 := by ring
        rw [heq] at hmul
        linarith
      exact h8.trans hcmp
  · have hd4 : Module.finrank ℝ E ≤ 4 := by omega
    by_cases hε1 : ε ≤ 1
    · have harg : (-1 / 2 : ℝ) ≤ -(1 / 32 : ℝ) * (Module.finrank ℝ E : ℝ) * ε ^ 2 := by
        have hd_real : (Module.finrank ℝ E : ℝ) ≤ 4 := by exact_mod_cast hd4
        have hε_sq : ε ^ 2 ≤ 1 := by nlinarith
        have h1 : (Module.finrank ℝ E : ℝ) * ε ^ 2 ≤ 4 * 1 :=
          mul_le_mul hd_real hε_sq (sq_nonneg ε) (by norm_num)
        linarith
      have hexp : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 32 : ℝ) * (Module.finrank ℝ E : ℝ) * ε ^ 2) := by
        have hadd := Real.add_one_le_exp (-1 / 2 : ℝ)
        exact (by linarith : (1 / 2 : ℝ) ≤ -1 / 2 + 1).trans (hadd.trans (Real.exp_le_exp.mpr harg))
      exact measureReal_le_one.trans (by linarith)
    · push Not at hε1
      have hempty : {ξ : Metric.sphere (0 : E) 1 | ε ≤ |⟪(u : E), (ξ : E)⟫_ℝ|} = ∅ := by
        ext ξ
        simp only [Set.mem_ofPred_eq, mem_empty_iff_false, iff_false, not_le]
        calc |⟪(u : E), (ξ : E)⟫_ℝ| ≤ ‖(u : E)‖ * ‖(ξ : E)‖ := abs_real_inner_le_norm _ _
          _ = 1 * 1 := by rw [norm_eq_of_mem_sphere u, norm_eq_of_mem_sphere ξ]
          _ < ε := by linarith
      rw [hempty, measureReal_empty]
      positivity

/-- **Sub-Gaussian tail bound for inner products with any vector of norm at most `1`**: for any
`v : E` with `‖v‖ ≤ 1` and any `ε ≥ 0`,
`(uniformSphereMeasure E).real {ξ | ε ≤ |⟪v, (ξ : E)⟫_ℝ|}` is at most
`2 * Real.exp (-(1 / 32) * d * ε ^ 2)`. -/
theorem measureReal_abs_inner_ge_uniformSphereMeasure_le_of_norm_le_one [Nontrivial E]
    {v : E} (hv : ‖v‖ ≤ 1) {ε : ℝ} (hε : 0 ≤ ε) :
    (TauCeti.Probability.uniformSphereMeasure E).real
        {ξ : Metric.sphere (0 : E) 1 | ε ≤ |⟪v, (ξ : E)⟫_ℝ|} ≤
      2 * Real.exp (-(1 / 32 : ℝ) * (Module.finrank ℝ E : ℝ) * ε ^ 2) := by
  by_cases hv0 : v = 0
  · subst hv0
    rcases eq_or_lt_of_le hε with rfl | hε_pos
    · simp
    · have hempty : {ξ : Metric.sphere (0 : E) 1 | ε ≤ |⟪(0 : E), (ξ : E)⟫_ℝ|} = ∅ := by
        ext ξ
        simp [hε_pos]
      rw [hempty, measureReal_empty]
      positivity
  · let u : Metric.sphere (0 : E) 1 :=
      ⟨NormedSpace.normalize v, mem_sphere_zero_iff_norm.mpr (NormedSpace.norm_normalize hv0)⟩
    have hsub : {ξ : Metric.sphere (0 : E) 1 | ε ≤ |⟪v, (ξ : E)⟫_ℝ|} ⊆
        {ξ : Metric.sphere (0 : E) 1 | ε ≤ |⟪(u : E), (ξ : E)⟫_ℝ|} := by
      intro ξ hξ
      simp only [Set.mem_ofPred_eq] at hξ ⊢
      have hv_eq : v = ‖v‖ • (u : E) := (NormedSpace.norm_smul_normalize v).symm
      rw [hv_eq, real_inner_smul_left, abs_mul, abs_of_nonneg (norm_nonneg v)] at hξ
      exact hξ.trans (mul_le_of_le_one_left (abs_nonneg _) hv)
    exact (measureReal_mono hsub).trans
      (measureReal_abs_inner_ge_uniformSphereMeasure_sphere_le u hε)

/-- **Two-sample independent inner-product tail bound on the unit sphere**: if `X` and `Y` are
independent random vectors on a probability space `(Ω, P)` each distributed according to
`uniformSphereMeasure E` (`Module.finrank ℝ E ≥ 1`), then for every `ε ≥ 0`,
`P.real {ω | ε ≤ |⟪(X ω : E), (Y ω : E)⟫_ℝ|} ≤ 2 * Real.exp (-(1 / 32) * d * ε ^ 2)`. -/
theorem IndepFun.measureReal_abs_inner_ge_uniformSphereMeasure_le [Nontrivial E]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X Y : Ω → Metric.sphere (0 : E) 1} (hindep : IndepFun X Y P)
    (hX : HasLaw X (TauCeti.Probability.uniformSphereMeasure E) P)
    (hY : HasLaw Y (TauCeti.Probability.uniformSphereMeasure E) P)
    {ε : ℝ} (hε : 0 ≤ ε) :
    P.real {ω | ε ≤ |⟪(X ω : E), (Y ω : E)⟫_ℝ|} ≤
      2 * Real.exp (-(1 / 32 : ℝ) * (Module.finrank ℝ E : ℝ) * ε ^ 2) := by
  let μ : Measure (Metric.sphere (0 : E) 1) := TauCeti.Probability.uniformSphereMeasure E
  let S : Set (Metric.sphere (0 : E) 1 × Metric.sphere (0 : E) 1) :=
    {p | ε ≤ |⟪(p.1 : E), (p.2 : E)⟫_ℝ|}
  have hS_closed : IsClosed S := isClosed_le continuous_const
    ((continuous_subtypeVal.comp continuous_fst).inner
      (continuous_subtypeVal.comp continuous_snd)).abs
  have hS_meas : MeasurableSet S := hS_closed.measurableSet
  have hjoint : HasLaw (fun ω ↦ (X ω, Y ω)) (μ.prod μ) P :=
    (indepFun_iff_hasLaw_prodMk_prod hX hY).mp hindep
  have hpre : {ω | ε ≤ |⟪(X ω : E), (Y ω : E)⟫_ℝ|} = (fun ω ↦ (X ω, Y ω)) ⁻¹' S := rfl
  rw [hpre, measureReal_def, ← Measure.map_apply_of_aemeasurable hjoint.aemeasurable hS_meas,
    hjoint.map_eq, Measure.prod_apply hS_meas]
  set B : ℝ := 2 * Real.exp (-(1 / 32 : ℝ) * (Module.finrank ℝ E : ℝ) * ε ^ 2)
  have hB_nonneg : 0 ≤ B := by positivity
  have hsec : ∀ x : Metric.sphere (0 : E) 1,
      μ (Prod.mk x ⁻¹' S) ≤ ENNReal.ofReal B := fun x ↦ by
    have hpre_x : Prod.mk x ⁻¹' S = {y : Metric.sphere (0 : E) 1 | ε ≤ |⟪(x : E), (y : E)⟫_ℝ|} :=
      rfl
    rw [hpre_x, ← ofReal_measureReal]
    exact ENNReal.ofReal_le_ofReal
      (ProbabilityTheory.measureReal_abs_inner_ge_uniformSphereMeasure_sphere_le x hε)
  have hlint : ∫⁻ x, μ (Prod.mk x ⁻¹' S) ∂μ ≤ ENNReal.ofReal B := by
    calc ∫⁻ x, μ (Prod.mk x ⁻¹' S) ∂μ
        ≤ ∫⁻ _, ENNReal.ofReal B ∂μ := lintegral_mono hsec
      _ = ENNReal.ofReal B := by simp [μ]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hlint).trans_eq (ENNReal.toReal_ofReal hB_nonneg)

end SphereConcentration

section Witnesses

/-- **Non-vacuity witness on `ℝ⁸`**: the uniform sphere measure on `EuclideanSpace ℝ (Fin 8)`
assigns strictly positive probability to `{ξ | 1 / 2 ≤ |⟪e₀, ξ⟫_ℝ|}` and satisfies the exponential
upper bound `≤ 2 * Real.exp (-(1 / 32) * 8 * (1 / 2) ^ 2)`. -/
theorem exists_pos_measureReal_abs_inner_ge_uniformSphereMeasure :
    let E := EuclideanSpace ℝ (Fin 8)
    let e₀ : Metric.sphere (0 : E) 1 :=
      ⟨EuclideanSpace.single (0 : Fin 8) (1 : ℝ), mem_sphere_zero_iff_norm.mpr (by
        have hsq : ‖EuclideanSpace.single (0 : Fin 8) (1 : ℝ)‖ ^ 2 = 1 := by
          rw [EuclideanSpace.norm_sq_eq]; simp
        nlinarith [norm_nonneg (EuclideanSpace.single (0 : Fin 8) (1 : ℝ))])⟩
    0 < (TauCeti.Probability.uniformSphereMeasure E).real
        {ξ : Metric.sphere (0 : E) 1 | (1 / 2 : ℝ) ≤ |⟪(e₀ : E), (ξ : E)⟫_ℝ|} ∧
      (TauCeti.Probability.uniformSphereMeasure E).real
        {ξ : Metric.sphere (0 : E) 1 | (1 / 2 : ℝ) ≤ |⟪(e₀ : E), (ξ : E)⟫_ℝ|} ≤
        2 * Real.exp (-(1 / 32 : ℝ) * (Module.finrank ℝ E : ℝ) * (1 / 2 : ℝ) ^ 2) := by
  intro E e₀
  refine ⟨?_, measureReal_abs_inner_ge_uniformSphereMeasure_sphere_le e₀ (by norm_num)⟩
  let U : Set (Metric.sphere (0 : E) 1) :=
    {ξ : Metric.sphere (0 : E) 1 | (1 / 2 : ℝ) < ⟪(e₀ : E), (ξ : E)⟫_ℝ}
  have hU_open : IsOpen U :=
    isOpen_lt continuous_const (continuous_const.inner continuous_subtypeVal)
  have he₀_mem : e₀ ∈ U := by
    have h1 : (1 / 2 : ℝ) < ⟪(e₀ : E), (e₀ : E)⟫_ℝ := by
      rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere e₀]
      norm_num
    exact h1
  have he₀_supp : e₀ ∈ (TauCeti.Probability.uniformSphereMeasure E).support := by
    rw [TauCeti.Probability.support_uniformSphereMeasure]
    exact mem_univ e₀
  have hU_pos : 0 < TauCeti.Probability.uniformSphereMeasure E U :=
    (Measure.mem_support_iff_forall e₀).mp he₀_supp U (hU_open.mem_nhds he₀_mem)
  have hU_sub : U ⊆ {ξ : Metric.sphere (0 : E) 1 | (1 / 2 : ℝ) ≤ |⟪(e₀ : E), (ξ : E)⟫_ℝ|} := by
    intro ξ hξ
    rw [Set.mem_ofPred_eq] at hξ ⊢
    exact (le_of_lt hξ).trans (le_abs_self _)
  have hpos : 0 < TauCeti.Probability.uniformSphereMeasure E
      {ξ : Metric.sphere (0 : E) 1 | (1 / 2 : ℝ) ≤ |⟪(e₀ : E), (ξ : E)⟫_ℝ|} :=
    lt_of_lt_of_le hU_pos (measure_mono hU_sub)
  exact ENNReal.toReal_pos hpos.ne' (measure_ne_top _ _)

/-- **Constant-sharpness witness in dimension `1`**: on the unit sphere of `ℝ`,
`{ξ | 1 ≤ |⟪1, ξ⟫_ℝ|}` has full probability `1`, so no sub-Gaussian bound
`2 * Real.exp (-c * d * ε ^ 2)` can hold with `c > Real.log 2`. -/
theorem not_measureReal_abs_inner_ge_uniformSphereMeasure_le_of_lt {c : ℝ}
    (hc : Real.log 2 < c) :
    let e₀ : Metric.sphere (0 : ℝ) 1 := ⟨1, mem_sphere_zero_iff_norm.mpr (by norm_num)⟩
    ¬ ((TauCeti.Probability.uniformSphereMeasure ℝ).real
        {ξ : Metric.sphere (0 : ℝ) 1 | (1 : ℝ) ≤ |⟪(e₀ : ℝ), (ξ : ℝ)⟫_ℝ|} ≤
        2 * Real.exp (-c * (Module.finrank ℝ ℝ : ℝ) * (1 : ℝ) ^ 2)) := by
  intro e₀ hle
  have huniv : {ξ : Metric.sphere (0 : ℝ) 1 | (1 : ℝ) ≤ |⟪(e₀ : ℝ), (ξ : ℝ)⟫_ℝ|} = Set.univ := by
    ext ξ
    have hnorm : |(ξ : ℝ)| = 1 := (Real.norm_eq_abs (ξ : ℝ)).symm.trans (norm_eq_of_mem_sphere ξ)
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    change (1 : ℝ) ≤ |⟪(1 : ℝ), (ξ : ℝ)⟫_ℝ|
    simp [hnorm]
  rw [huniv, measureReal_def, measure_univ, ENNReal.toReal_one, Module.finrank_self, Nat.cast_one,
    mul_one, one_pow, mul_one] at hle
  have hexp : Real.exp (-c) < (2 : ℝ)⁻¹ := by
    rw [Real.exp_neg, inv_lt_inv₀ (Real.exp_pos c) two_pos]
    simpa [Real.exp_log two_pos] using Real.exp_lt_exp.mpr hc
  linarith

end Witnesses

end ProbabilityTheory
