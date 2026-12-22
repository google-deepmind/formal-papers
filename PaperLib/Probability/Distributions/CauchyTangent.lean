module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Probability.Distributions.Cauchy
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Probability.CDF
import TauCeti.Probability.Distributions.Cauchy.Basic
import TauCeti.Probability.Distributions.Uniform.AddCircle

/-!
# Cauchy–Uniform Tangent Bridge and Arnold's Transformation

Tangent/arctangent measure transport between the uniform distribution on `(-π/2, π/2)` and the
standard Cauchy distribution `cauchyMeasure 0 1`, together with Arnold's (1979) independence and
Cauchy-invariance theorem for `(X + Y) / (1 - X * Y)`:

1. `map_tan_uniformMeasure`: pushing `uniformMeasure (-(π / 2)) (π / 2)` forward by `Real.tan`
   yields `cauchyMeasure 0 1`, and pushing `cauchyMeasure 0 1` forward by `Real.arctan` recovers
   `uniformMeasure (-(π / 2)) (π / 2)`.
2. `map_cauchyMeasure_eq_self_iff_map_arctan_comp_tan`: an a.e.-measurable self-map `f : ℝ → ℝ`
   preserves `cauchyMeasure 0 1` if and only if `z ↦ Real.arctan (f (Real.tan z))` preserves
   `uniformMeasure (-(π / 2)) (π / 2)`.
3. `map_prod_cauchyMeasure_add_div_one_sub_mul_eq`,
   `IndepFun.hasLaw_add_div_one_sub_mul_of_cauchyMeasure`,
   `IndepFun.indepFun_add_div_one_sub_mul_of_cauchyMeasure`: if `X` and `Y` are independent
   standard Cauchy variables, then `(X + Y) / (1 - X * Y)` has law `cauchyMeasure 0 1` and is
   independent of `Y`.
4. Fiberwise image description of `y ↦ (a + y) / (1 - a * y)` on `ℝ \ {1 / a}` and a
   dependence sharpness witness when `X = Y`.

## Main declarations

- `ProbabilityTheory.map_tan_uniformMeasure`,
  `ProbabilityTheory.map_arctan_cauchyMeasure`,
  `ProbabilityTheory.HasLaw.tan_of_uniformMeasure`,
  `ProbabilityTheory.HasLaw.arctan_of_cauchyMeasure`:
  exact pushforward duality between `uniformMeasure (-(π / 2)) (π / 2)` and `cauchyMeasure 0 1`.
- `ProbabilityTheory.map_cauchyMeasure_eq_self_iff_map_arctan_comp_tan`,
  `ProbabilityTheory.map_cauchyMeasure_eq_self_of_map_arctan_comp_tan`:
  conjugacy characterization of maps preserving the standard Cauchy measure.
- `ProbabilityTheory.map_prod_cauchyMeasure_add_div_one_sub_mul_eq`,
  `ProbabilityTheory.IndepFun.hasLaw_add_div_one_sub_mul_of_cauchyMeasure`,
  `ProbabilityTheory.IndepFun.indepFun_add_div_one_sub_mul_of_cauchyMeasure`:
  Arnold's (1979) Cauchy invariance and independence theorem.
- `ProbabilityTheory.image_add_div_one_sub_mul`,
  `ProbabilityTheory.not_indepFun_add_div_one_sub_mul_self_cauchyMeasure`:
  fiberwise range outside the pole `{1 / a}` and independence sharpness witness.

## References

* Kazuki Okamura, *Non-existence of measurable solutions of certain functional equations via
  probabilistic approaches*, arXiv:2105.09804 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open MeasureTheory Real Set
open scoped ENNReal NNReal

namespace ProbabilityTheory

open TauCeti.Probability

private local instance : Fact (0 < π) := ⟨pi_pos⟩

private theorem half_pi_neg_lt_pos : -(π / 2) < π / 2 :=
  neg_lt_self pi_div_two_pos

private theorem uniformMeasure_half_pi_eq_smul_Ioo :
    uniformMeasure (-(π / 2)) (π / 2) =
      (ENNReal.ofReal π)⁻¹ • volume.restrict (Ioo (-(π / 2)) (π / 2)) := by
  rw [uniformMeasure_eq_smul, Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  have hpi : π / 2 - -(π / 2) = π := by ring
  rw [hpi]

private theorem isProbabilityMeasure_uniformMeasure_half_pi :
    IsProbabilityMeasure (uniformMeasure (-(π / 2)) (π / 2)) :=
  isProbabilityMeasure_uniformMeasure half_pi_neg_lt_pos

private theorem ae_mem_Ioo_uniformMeasure_half_pi :
    ∀ᵐ θ ∂(uniformMeasure (-(π / 2)) (π / 2)), θ ∈ Ioo (-(π / 2)) (π / 2) := by
  rw [uniformMeasure_half_pi_eq_smul_Ioo]
  refine Measure.ae_smul_measure ?_ _
  exact ae_restrict_mem measurableSet_Ioo

private theorem measurable_tan_real : Measurable Real.tan := by
  rw [show Real.tan = fun x : ℝ ↦ Real.sin x / Real.cos x from funext Real.tan_eq_sin_div_cos]
  exact Real.continuous_sin.measurable.div Real.continuous_cos.measurable

private theorem measurable_arctan_real : Measurable Real.arctan :=
  Real.continuous_arctan.measurable

section TangentBridge

/-- Pushing `uniformMeasure (-(π / 2)) (π / 2)` forward by `Real.tan` yields the standard Cauchy
distribution `cauchyMeasure 0 1`. -/
theorem map_tan_uniformMeasure :
    (uniformMeasure (-(π / 2)) (π / 2)).map Real.tan = cauchyMeasure 0 1 := by
  have := isProbabilityMeasure_uniformMeasure_half_pi
  refine Measure.ext_of_Iic _ _ fun x ↦ ?_
  rw [Measure.map_apply measurable_tan_real measurableSet_Iic,
    uniformMeasure_half_pi_eq_smul_Ioo, _root_.smul_apply, smul_eq_mul,
    Measure.restrict_apply' measurableSet_Ioo]
  have hinter : Real.tan ⁻¹' Iic x ∩ Ioo (-(π / 2)) (π / 2) = Ioc (-(π / 2)) (Real.arctan x) := by
    ext θ
    simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_Ioo, mem_Ioc]
    constructor
    · rintro ⟨htan, h1, h2⟩
      refine ⟨h1, ?_⟩
      rw [← Real.arctan_le_arctan_iff, Real.arctan_tan h1 h2] at htan
      exact htan
    · rintro ⟨h1, h2⟩
      have h2_lt : θ < π / 2 := lt_of_le_of_lt h2 (Real.arctan_lt_pi_div_two x)
      refine ⟨?_, h1, h2_lt⟩
      rw [← Real.arctan_le_arctan_iff, Real.arctan_tan h1 h2_lt]
      exact h2
  rw [hinter, Real.volume_Ioc]
  have hcdf := ofReal_cdf (cauchyMeasure 0 1) x
  rw [cdf_cauchyMeasure_of_scale_ne_zero 0 one_ne_zero x] at hcdf
  rw [← hcdf, ← ENNReal.ofReal_inv_of_pos pi_pos, ← ENNReal.ofReal_mul (inv_nonneg.mpr pi_pos.le)]
  congr 1
  simp only [NNReal.coe_one, sub_zero, div_one]
  field_simp [pi_ne_zero]
  ring

/-- Pushing the standard Cauchy distribution `cauchyMeasure 0 1` forward by `Real.arctan` yields
`uniformMeasure (-(π / 2)) (π / 2)`. -/
theorem map_arctan_cauchyMeasure :
    (cauchyMeasure 0 1).map Real.arctan = uniformMeasure (-(π / 2)) (π / 2) := by
  rw [← map_tan_uniformMeasure,
    Measure.map_map measurable_arctan_real measurable_tan_real]
  have h_ae : (Real.arctan ∘ Real.tan) =ᵐ[uniformMeasure (-(π / 2)) (π / 2)] id := by
    filter_upwards [ae_mem_Ioo_uniformMeasure_half_pi] with θ hθ
    exact Real.arctan_tan hθ.1 hθ.2
  rw [Measure.map_congr h_ae, Measure.map_id]

/-- If `Θ` is uniform on `(-π/2, π/2)`, then `Real.tan ∘ Θ` follows `cauchyMeasure 0 1`. -/
theorem HasLaw.tan_of_uniformMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Θ : Ω → ℝ} (hΘ : HasLaw Θ (uniformMeasure (-(π / 2)) (π / 2)) P) :
    HasLaw (fun ω ↦ Real.tan (Θ ω)) (cauchyMeasure 0 1) P := by
  have htan_law : HasLaw Real.tan (cauchyMeasure 0 1) (uniformMeasure (-(π / 2)) (π / 2)) :=
    ⟨measurable_tan_real.aemeasurable, map_tan_uniformMeasure⟩
  exact htan_law.comp hΘ

/-- If `X` follows `cauchyMeasure 0 1`, then `Real.arctan ∘ X` is uniform on `(-π/2, π/2)`. -/
theorem HasLaw.arctan_of_cauchyMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} (hX : HasLaw X (cauchyMeasure 0 1) P) :
    HasLaw (fun ω ↦ Real.arctan (X ω)) (uniformMeasure (-(π / 2)) (π / 2)) P := by
  have harctan_law :
      HasLaw Real.arctan (uniformMeasure (-(π / 2)) (π / 2)) (cauchyMeasure 0 1) :=
    ⟨measurable_arctan_real.aemeasurable, map_arctan_cauchyMeasure⟩
  exact harctan_law.comp hX

/-- Conjugacy characterization of maps preserving `cauchyMeasure 0 1`: an a.e.-measurable
function `f : ℝ → ℝ` preserves `cauchyMeasure 0 1` if and only if
`z ↦ Real.arctan (f (Real.tan z))` preserves `uniformMeasure (-(π / 2)) (π / 2)`. -/
theorem map_cauchyMeasure_eq_self_iff_map_arctan_comp_tan {f : ℝ → ℝ}
    (hf : AEMeasurable f (cauchyMeasure 0 1)) :
    (cauchyMeasure 0 1).map f = cauchyMeasure 0 1 ↔
      (uniformMeasure (-(π / 2)) (π / 2)).map (fun z ↦ Real.arctan (f (Real.tan z))) =
        uniformMeasure (-(π / 2)) (π / 2) := by
  have hcomp_eq : (uniformMeasure (-(π / 2)) (π / 2)).map (fun z ↦ Real.arctan (f (Real.tan z))) =
      ((cauchyMeasure 0 1).map f).map Real.arctan := by
    have hf_tan : AEMeasurable f ((uniformMeasure (-(π / 2)) (π / 2)).map Real.tan) := by
      rwa [map_tan_uniformMeasure]
    have harctan_f : AEMeasurable (fun x ↦ Real.arctan (f x)) (cauchyMeasure 0 1) :=
      measurable_arctan_real.comp_aemeasurable hf
    rw [show (fun z ↦ Real.arctan (f (Real.tan z))) = (fun x ↦ Real.arctan (f x)) ∘ Real.tan
      from rfl, ← AEMeasurable.map_map_of_aemeasurable (by rwa [map_tan_uniformMeasure])
      measurable_tan_real.aemeasurable, map_tan_uniformMeasure,
      show (fun x ↦ Real.arctan (f x)) = Real.arctan ∘ f from rfl,
      ← AEMeasurable.map_map_of_aemeasurable measurable_arctan_real.aemeasurable hf]
  rw [hcomp_eq]
  constructor
  · intro h
    rw [h, map_arctan_cauchyMeasure]
  · intro h
    have htan := congrArg (Measure.map Real.tan) h
    have hmap : (((cauchyMeasure 0 1).map f).map Real.arctan).map Real.tan =
        (cauchyMeasure 0 1).map f := by
      rw [Measure.map_map measurable_tan_real measurable_arctan_real]
      have hid : Real.tan ∘ Real.arctan = id := funext Real.tan_arctan
      rw [hid, Measure.map_id]
    rw [hmap, map_tan_uniformMeasure] at htan
    exact htan

/-- Conjugacy criterion for preserving the standard Cauchy measure: if `f` is a.e.-measurable
and `z ↦ Real.arctan (f (Real.tan z))` preserves `uniformMeasure (-(π / 2)) (π / 2)`, then `f`
preserves `cauchyMeasure 0 1`. -/
theorem map_cauchyMeasure_eq_self_of_map_arctan_comp_tan {f : ℝ → ℝ}
    (hf : AEMeasurable f (cauchyMeasure 0 1))
    (hpres : (uniformMeasure (-(π / 2)) (π / 2)).map (fun z ↦ Real.arctan (f (Real.tan z))) =
      uniformMeasure (-(π / 2)) (π / 2)) :
    (cauchyMeasure 0 1).map f = cauchyMeasure 0 1 :=
  (map_cauchyMeasure_eq_self_iff_map_arctan_comp_tan hf).mpr hpres

end TangentBridge

section ArnoldTransform

/-- Shearing `(a, b) ↦ (a + b, b)` preserves the product Haar measure on
`AddCircle π × AddCircle π`. -/
private theorem map_prod_haarAddCircle_pi_add_left :
    ((AddCircle.haarAddCircle : Measure (AddCircle π)).prod AddCircle.haarAddCircle).map
        (fun p : AddCircle π × AddCircle π ↦ (p.1 + p.2, p.2)) =
      (AddCircle.haarAddCircle : Measure (AddCircle π)).prod AddCircle.haarAddCircle := by
  let ℍ : Measure (AddCircle π) := AddCircle.haarAddCircle
  let S : AddCircle π × AddCircle π → AddCircle π × AddCircle π := fun p ↦ (p.1 + p.2, p.2)
  have hS : Measurable S := (measurable_fst.add measurable_snd).prodMk measurable_snd
  refine (Measure.prod_eq fun A B hA hB ↦ ?_).symm
  rw [Measure.map_apply hS (hA.prod hB)]
  change (ℍ.prod ℍ) (S ⁻¹' (A ×ˢ B)) = ℍ A * ℍ B
  rw [← lintegral_indicator_one (hS (hA.prod hB))]
  change ∫⁻ p : AddCircle π × AddCircle π,
    (S ⁻¹' (A ×ˢ B)).indicator (fun _ ↦ (1 : ℝ≥0∞)) p ∂(ℍ.prod ℍ) = ℍ A * ℍ B
  rw [lintegral_prod_symm _ (measurable_const.indicator (hS (hA.prod hB))).aemeasurable]
  have h_inner : ∀ b : AddCircle π,
      (∫⁻ a : AddCircle π, (S ⁻¹' (A ×ˢ B)).indicator (fun _ ↦ (1 : ℝ≥0∞)) (a, b) ∂ℍ) =
        B.indicator (fun _ ↦ ℍ A) b := by
    intro b
    by_cases hb : b ∈ B
    · have h_ind : (fun a : AddCircle π ↦
          (S ⁻¹' (A ×ˢ B)).indicator (fun _ ↦ (1 : ℝ≥0∞)) (a, b)) =
          fun a ↦ A.indicator (fun _ ↦ (1 : ℝ≥0∞)) (a + b) := by
        ext a
        by_cases ha : a + b ∈ A
        · simp [S, ha, hb]
        · simp [S, ha, hb]
      rw [h_ind, indicator_of_mem hb]
      have hmap := lintegral_map (f := A.indicator (fun _ ↦ (1 : ℝ≥0∞)))
        (measurable_const.indicator hA) (by fun_prop : Measurable (fun x ↦ x + b)) (μ := ℍ)
      rw [← hmap, show (ℍ.map (· + b)) = ℍ from map_add_right_eq_self ℍ b]
      exact lintegral_indicator_one hA
    · have h_ind : (fun a : AddCircle π ↦
          (S ⁻¹' (A ×ˢ B)).indicator (fun _ ↦ (1 : ℝ≥0∞)) (a, b)) = 0 := by
        ext a
        simp [S, hb]
      rw [h_ind, indicator_of_notMem hb]
      exact lintegral_zero
  simp_rw [h_inner]
  rw [lintegral_indicator hB, setLIntegral_const, mul_comm]

/-- `Real.tan` agrees on any two real numbers having the same class in `AddCircle π`. -/
private theorem tan_equivIco_coe_eq (x : ℝ) :
    Real.tan (AddCircle.equivIco π (-(π / 2)) (x : AddCircle π) : ℝ) = Real.tan x := by
  let y : ℝ := (AddCircle.equivIco π (-(π / 2)) (x : AddCircle π) : ℝ)
  have hcoe : (y : AddCircle π) = (x : AddCircle π) := AddCircle.coe_equivIco
  have hrel : -y + x ∈ AddSubgroup.zmultiples π := QuotientAddGroup.eq.mp hcoe
  obtain ⟨k, hk⟩ := hrel
  have hx : x = y + k * π := by
    change k • π = -y + x at hk
    rw [zsmul_eq_mul] at hk
    linarith
  conv_rhs => rw [hx, Real.tan_add_int_mul_pi]

/-- **Arnold's Cauchy transformation (product measure form):** pushing
`(cauchyMeasure 0 1).prod (cauchyMeasure 0 1)` forward by
`(x, y) ↦ ((x + y) / (1 - x * y), y)` preserves the product measure. -/
theorem map_prod_cauchyMeasure_add_div_one_sub_mul_eq :
    ((cauchyMeasure 0 1).prod (cauchyMeasure 0 1)).map
        (fun p : ℝ × ℝ ↦ ((p.1 + p.2) / (1 - p.1 * p.2), p.2)) =
      (cauchyMeasure 0 1).prod (cauchyMeasure 0 1) := by
  let υ : Measure ℝ := uniformMeasure (-(π / 2)) (π / 2)
  have hυ_prob : IsProbabilityMeasure υ := isProbabilityMeasure_uniformMeasure_half_pi
  let γ : Measure ℝ := cauchyMeasure 0 1
  let ℍ : Measure (AddCircle π) := AddCircle.haarAddCircle
  let πc : ℝ → AddCircle π := (↑)
  let ι : AddCircle π → ℝ := fun θ ↦ (AddCircle.equivIco π (-(π / 2)) θ : ℝ)
  have hπc : Measurable πc := AddCircle.measurable_mk'
  have hι : Measurable ι :=
    measurable_subtypeVal.comp (AddCircle.measurableEquivIco π (-(π / 2))).measurable
  have hpi_sum : -(π / 2) + π = π / 2 := by ring
  have h_map_πc : υ.map πc = ℍ := by
    have h := TauCeti.Probability.map_coe_uniformMeasure (T := π) (-(π / 2))
    rwa [hpi_sum] at h
  have h_map_ι : ℍ.map ι = υ := by
    have h := TauCeti.Probability.map_coe_equivIco_haarAddCircle (T := π) (-(π / 2))
    conv_rhs at h => rw [hpi_sum]
    exact h
  have h_shear : ((υ.prod υ).map (Prod.map πc πc)).map
      (fun p : AddCircle π × AddCircle π ↦ (p.1 + p.2, p.2)) = ℍ.prod ℍ := by
    rw [← Measure.map_prod_map υ υ hπc hπc, h_map_πc]
    exact map_prod_haarAddCircle_pi_add_left
  let φ : AddCircle π → ℝ := Real.tan ∘ ι
  have hφ : Measurable φ := measurable_tan_real.comp hι
  have h_back : ((((υ.prod υ).map (Prod.map πc πc)).map
      (fun p : AddCircle π × AddCircle π ↦ (p.1 + p.2, p.2))).map (Prod.map φ φ)) =
        (ℍ.prod ℍ).map (Prod.map φ φ) := congrArg (Measure.map (Prod.map φ φ)) h_shear
  have h_rhs : (ℍ.prod ℍ).map (Prod.map φ φ) = γ.prod γ := by
    rw [← Measure.map_prod_map ℍ ℍ hφ hφ]
    have hℍφ : ℍ.map φ = γ := by
      change ℍ.map (Real.tan ∘ ι) = γ
      rw [← Measure.map_map measurable_tan_real hι, h_map_ι]
      exact map_tan_uniformMeasure
    rw [hℍφ]
  have hS : Measurable (fun p : AddCircle π × AddCircle π ↦ (p.1 + p.2, p.2)) :=
    (measurable_fst.add measurable_snd).prodMk measurable_snd
  rw [h_rhs, Measure.map_map (hφ.prodMap hφ) hS,
    Measure.map_map ((hφ.prodMap hφ).comp hS) (hπc.prodMap hπc)] at h_back
  have h_lhs_ae : (fun p : ℝ × ℝ ↦ ((Prod.map φ φ ∘ fun q : AddCircle π × AddCircle π ↦
      (q.1 + q.2, q.2)) ∘ Prod.map πc πc) p) =ᵐ[υ.prod υ]
        (fun p : ℝ × ℝ ↦ ((Real.tan p.1 + Real.tan p.2) /
          (1 - Real.tan p.1 * Real.tan p.2), Real.tan p.2)) := by
    have h_fst : ∀ᵐ p : ℝ × ℝ ∂(υ.prod υ), p.1 ∈ Ioo (-(π / 2)) (π / 2) :=
      (measurePreserving_fst (μ := υ) (ν := υ)).quasiMeasurePreserving.ae
        ae_mem_Ioo_uniformMeasure_half_pi
    have h_snd : ∀ᵐ p : ℝ × ℝ ∂(υ.prod υ), p.2 ∈ Ioo (-(π / 2)) (π / 2) :=
      (measurePreserving_snd (μ := υ) (ν := υ)).quasiMeasurePreserving.ae
        ae_mem_Ioo_uniformMeasure_half_pi
    filter_upwards [h_fst, h_snd] with p hp1 hp2
    have h1 : φ (πc p.1 + πc p.2) = Real.tan (p.1 + p.2) := by
      have hm : (πc p.1 + πc p.2 : AddCircle π) = ((p.1 + p.2 : ℝ) : AddCircle π) := rfl
      simpa [φ, ι, hm] using tan_equivIco_coe_eq (p.1 + p.2)
    have h2 : φ (πc p.2) = Real.tan p.2 := by
      simpa [φ, ι, πc] using tan_equivIco_coe_eq p.2
    have hne : ∀ {x : ℝ}, x ∈ Ioo (-(π / 2)) (π / 2) → ∀ k : ℤ, x ≠ (2 * k + 1) * π / 2 := by
      intro x hx k hxk
      rw [hxk] at hx
      rcases lt_or_ge k 0 with hk | hk
      · have hk1 : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hk
        have : (2 * (k : ℝ) + 1) * π / 2 ≤ -(π / 2) := by nlinarith [pi_pos]
        linarith [hx.1]
      · have hk0 : (0 : ℝ) ≤ k := by exact_mod_cast hk
        have : π / 2 ≤ (2 * (k : ℝ) + 1) * π / 2 := by nlinarith [pi_pos]
        linarith [hx.2]
    have htan_add := Real.tan_add' ⟨hne hp1, hne hp2⟩
    exact Prod.ext (h1.trans htan_add) h2
  rw [Measure.map_congr h_lhs_ae] at h_back
  have hcomp_eq : (fun p : ℝ × ℝ ↦ ((Real.tan p.1 + Real.tan p.2) /
      (1 - Real.tan p.1 * Real.tan p.2), Real.tan p.2)) =
      (fun q : ℝ × ℝ ↦ ((q.1 + q.2) / (1 - q.1 * q.2), q.2)) ∘ Prod.map Real.tan Real.tan :=
    rfl
  have hG_meas : Measurable (fun q : ℝ × ℝ ↦ ((q.1 + q.2) / (1 - q.1 * q.2), q.2)) := by fun_prop
  rw [hcomp_eq, ← Measure.map_map hG_meas (measurable_tan_real.prodMap measurable_tan_real),
    ← Measure.map_prod_map υ υ measurable_tan_real measurable_tan_real, map_tan_uniformMeasure]
    at h_back
  exact h_back

private theorem hasLaw_and_indepFun_cauchy_add_div {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → ℝ} (hX : HasLaw X (cauchyMeasure 0 1) P) (hY : HasLaw Y (cauchyMeasure 0 1) P)
    (hXY : IndepFun X Y P) :
    HasLaw (fun ω ↦ (X ω + Y ω) / (1 - X ω * Y ω)) (cauchyMeasure 0 1) P ∧
      IndepFun (fun ω ↦ (X ω + Y ω) / (1 - X ω * Y ω)) Y P := by
  have := hX.isProbabilityMeasure
  let G : ℝ × ℝ → ℝ × ℝ := fun q ↦ ((q.1 + q.2) / (1 - q.1 * q.2), q.2)
  have hG : Measurable G := by fun_prop
  have hm : AEMeasurable (fun ω ↦ (X ω, Y ω)) P := hX.aemeasurable.prodMk hY.aemeasurable
  have hjoint : HasLaw (fun ω ↦ ((X ω + Y ω) / (1 - X ω * Y ω), Y ω))
      ((cauchyMeasure 0 1).prod (cauchyMeasure 0 1)) P := by
    refine ⟨hG.comp_aemeasurable hm, ?_⟩
    rw [show (fun ω ↦ ((X ω + Y ω) / (1 - X ω * Y ω), Y ω)) = G ∘ (fun ω ↦ (X ω, Y ω)) from rfl,
      ← AEMeasurable.map_map_of_aemeasurable hG.aemeasurable hm,
      (hXY.hasLaw_prod hX hY).map_eq]
    exact map_prod_cauchyMeasure_add_div_one_sub_mul_eq
  have hF_law : HasLaw (fun ω ↦ (X ω + Y ω) / (1 - X ω * Y ω)) (cauchyMeasure 0 1) P := by
    simpa [Function.comp_def, measurePreserving_fst.map_eq] using
      (measurePreserving_fst (μ := cauchyMeasure 0 1) (ν := cauchyMeasure 0 1)).comp_hasLaw hjoint
  exact ⟨hF_law, (indepFun_iff_hasLaw_prodMk_prod hF_law hY).mpr hjoint⟩

/-- If `X` and `Y` are independent standard Cauchy random variables, then
`(X + Y) / (1 - X * Y)` has law `cauchyMeasure 0 1`. -/
theorem IndepFun.hasLaw_add_div_one_sub_mul_of_cauchyMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X Y : Ω → ℝ} (hX : HasLaw X (cauchyMeasure 0 1) P)
    (hY : HasLaw Y (cauchyMeasure 0 1) P) (hXY : IndepFun X Y P) :
    HasLaw (fun ω ↦ (X ω + Y ω) / (1 - X ω * Y ω)) (cauchyMeasure 0 1) P :=
  (hasLaw_and_indepFun_cauchy_add_div hX hY hXY).1

/-- **Arnold's (1979) independence theorem:** if `X` and `Y` are independent standard Cauchy
random variables, then `(X + Y) / (1 - X * Y)` and `Y` are independent. -/
theorem IndepFun.indepFun_add_div_one_sub_mul_of_cauchyMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X Y : Ω → ℝ} (hX : HasLaw X (cauchyMeasure 0 1) P)
    (hY : HasLaw Y (cauchyMeasure 0 1) P) (hXY : IndepFun X Y P) :
    IndepFun (fun ω ↦ (X ω + Y ω) / (1 - X ω * Y ω)) Y P :=
  (hasLaw_and_indepFun_cauchy_add_div hX hY hXY).2

end ArnoldTransform

section FibersAndWitnesses

/-- Fiberwise image description for `y ↦ (a + y) / (1 - a * y)`:
- if `a = 0`, the map is the identity and maps `ℝ` onto `univ`;
- if `a ≠ 0`, the image of `{y : ℝ | a * y ≠ 1}` (equivalently `ℝ \ {1 / a}`) is
  `{z : ℝ | z ≠ -(1 / a)}` (equivalently `ℝ \ {-(1 / a)}`). -/
theorem image_add_div_one_sub_mul (a : ℝ) :
    (fun y : ℝ ↦ (a + y) / (1 - a * y)) '' {y : ℝ | a * y ≠ 1} =
      if a = 0 then univ else {z : ℝ | z ≠ -(1 / a)} := by
  by_cases ha : a = 0
  · subst ha
    simp only [zero_mul, ne_eq, zero_ne_one, not_false_eq_true, ofPred_true, zero_add, sub_zero,
      div_one, ↓reduceIte, image_id']
  · simp only [ha, ↓reduceIte]
    ext z
    simp only [mem_image, mem_ofPred_eq, ne_eq]
    constructor
    · rintro ⟨y, hy, rfl⟩ hbad
      have hden : 1 - a * y ≠ 0 := sub_ne_zero.mpr (Ne.symm hy)
      rw [div_eq_iff hden] at hbad
      have hsq : a ^ 2 + 1 = 0 := by
        calc
          a ^ 2 + 1 = a * ((a + y) - (-(1 / a)) * (1 - a * y)) := by field_simp [ha]; ring
          _ = a * 0 := by rw [hbad, sub_self]
          _ = 0 := mul_zero a
      nlinarith [sq_nonneg a]
    · intro hz
      let y : ℝ := (z - a) / (1 + a * z)
      have hden_y : 1 + a * z ≠ 0 := by
        intro h0
        apply hz
        field_simp [ha]
        linarith
      have ha2 : 1 + a ^ 2 ≠ 0 := by positivity
      have hden_out : 1 - a * y ≠ 0 := by
        intro h0
        have hcalc : (1 - a * y) * (1 + a * z) = 1 + a ^ 2 := by
          dsimp [y]
          field_simp [hden_y]
          ring
        rw [h0, zero_mul] at hcalc
        exact ha2 hcalc.symm
      refine ⟨y, ?_, ?_⟩
      · intro hay
        exact hden_out (sub_eq_zero.mpr hay.symm)
      · rw [div_eq_iff hden_out]
        dsimp [y]
        field_simp [hden_y]
        ring

/-- Sharpness witness for independence in
`IndepFun.indepFun_add_div_one_sub_mul_of_cauchyMeasure`: when `X = Y = id` under
`cauchyMeasure 0 1`, `(X + X) / (1 - X * X)` and `X` are not independent. -/
theorem not_indepFun_add_div_one_sub_mul_self_cauchyMeasure :
    ¬ IndepFun (fun x : ℝ ↦ (x + x) / (1 - x * x)) id (cauchyMeasure 0 1) := by
  intro hind
  let γ : Measure ℝ := cauchyMeasure 0 1
  have h := hind.measure_inter_preimage_eq_mul measurableSet_Ioi measurableSet_Ioo
    (s := Ioi 0) (t := Ioo 0 1)
  have hsub1 : (fun x : ℝ ↦ (x + x) / (1 - x * x)) ⁻¹' Ioi 0 ∩ id ⁻¹' Ioo 0 1 = Ioo 0 1 := by
    ext x
    simp only [mem_inter_iff, mem_preimage, mem_Ioi, id_eq, mem_Ioo, and_iff_right_iff_imp]
    rintro ⟨hx0, hx1⟩
    exact div_pos (by linarith) (by nlinarith)
  have hsub2 : (fun x : ℝ ↦ (x + x) / (1 - x * x)) ⁻¹' Ioi 0 ⊆ Iic 1 := by
    intro x hx
    rw [mem_preimage, mem_Ioi] at hx
    by_contra hgt
    rw [mem_Iic, not_le] at hgt
    have hden : 1 - x * x < 0 := by nlinarith
    have hnum : 0 < x + x := by linarith
    have hneg : (x + x) / (1 - x * x) < 0 := div_neg_of_pos_of_neg hnum hden
    linarith
  rw [hsub1] at h
  have h_pos_meas : 0 < γ (Ioo 0 1) := by
    have hpre : Real.tan ⁻¹' Ioo 0 1 ∩ Ioo (-(π / 2)) (π / 2) = Ioo 0 (π / 4) := by
      ext θ
      simp only [mem_inter_iff, mem_preimage, mem_Ioo]
      constructor
      · rintro ⟨⟨ht0, ht1⟩, h1, h2⟩
        rw [← Real.arctan_lt_arctan_iff, Real.arctan_tan h1 h2, Real.arctan_zero] at ht0
        rw [← Real.arctan_lt_arctan_iff, Real.arctan_tan h1 h2, Real.arctan_one] at ht1
        exact ⟨ht0, ht1⟩
      · rintro ⟨h0, h4⟩
        have h1 : -(π / 2) < θ := by linarith [pi_pos]
        have h2 : θ < π / 2 := by linarith [pi_pos]
        refine ⟨⟨?_, ?_⟩, h1, h2⟩
        · rw [← Real.arctan_lt_arctan_iff, Real.arctan_tan h1 h2, Real.arctan_zero]
          exact h0
        · rw [← Real.arctan_lt_arctan_iff, Real.arctan_tan h1 h2, Real.arctan_one]
          exact h4
    change γ (Ioo 0 1) > 0
    rw [show γ = (uniformMeasure (-(π / 2)) (π / 2)).map Real.tan from map_tan_uniformMeasure.symm,
      Measure.map_apply measurable_tan_real measurableSet_Ioo,
      uniformMeasure_half_pi_eq_smul_Ioo, _root_.smul_apply, smul_eq_mul,
      Measure.restrict_apply' measurableSet_Ioo, hpre, Real.volume_Ioo, sub_zero]
    exact ENNReal.mul_pos (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top)
      (ENNReal.ofReal_pos.mpr (by positivity : (0 : ℝ) < π / 4)).ne'
  have h_top_meas : γ (Ioo 0 1) ≠ ⊤ := measure_ne_top γ _
  have h_pre_le : γ ((fun x : ℝ ↦ (x + x) / (1 - x * x)) ⁻¹' Ioi 0) ≤ ENNReal.ofReal (3 / 4) := by
    calc
      γ ((fun x : ℝ ↦ (x + x) / (1 - x * x)) ⁻¹' Ioi 0) ≤ γ (Iic 1) := measure_mono hsub2
      _ = ENNReal.ofReal (cdf γ 1) := (ofReal_cdf γ 1).symm
      _ = ENNReal.ofReal (3 / 4) := by
          rw [cdf_cauchyMeasure_of_scale_ne_zero 0 one_ne_zero 1]
          congr 1
          simp only [NNReal.coe_one, sub_zero, div_one, Real.arctan_one]
          field_simp [pi_ne_zero]
          norm_num
  have h_le : γ (Ioo 0 1) ≤ ENNReal.ofReal (3 / 4) * γ (Ioo 0 1) := by
    calc
      γ (Ioo 0 1) = γ ((fun x : ℝ ↦ (x + x) / (1 - x * x)) ⁻¹' Ioi 0) * γ (Ioo 0 1) := h
      _ ≤ ENNReal.ofReal (3 / 4) * γ (Ioo 0 1) := by gcongr
  have h34_lt : ENNReal.ofReal (3 / 4) < 1 := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff one_pos).mpr (by norm_num)
  have h_lt : ENNReal.ofReal (3 / 4) * γ (Ioo 0 1) < 1 * γ (Ioo 0 1) := by
    rw [mul_comm (ENNReal.ofReal (3 / 4)), mul_comm 1]
    exact ENNReal.mul_lt_mul_right h_pos_meas.ne' h_top_meas h34_lt
  rw [one_mul] at h_lt
  exact not_lt_of_ge h_le h_lt

end FibersAndWitnesses

end ProbabilityTheory
