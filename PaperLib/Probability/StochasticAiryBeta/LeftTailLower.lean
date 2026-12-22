module

public import PaperLib.Probability.StochasticAiryBeta.NoiseLaw

import PaperLib.Probability.BrownianMotion.Bridge
import PaperLib.Probability.GaussianTail.MillsRatio
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import TauCeti.Probability.Independence.InfinitePi

/-!
# Left-Tail Lower Bound and Strict Positivity of the Tracy--Widom β Distribution

Establishes strict positivity `(twBetaLaw β).real (Iio a) > 0` for all `β > 0` and `a ∈ ℝ`
together with the asymptotic left-tail lower bound
`-((1 / 24 : ℝ) * β) - ε ≤ (a ^ 3)⁻¹ * Real.log ((twBetaLaw β).real (Iio (-a)))`
as `a → +∞`, proved via Cameron--Martin piecewise-linear shifts on `stdWienerInfinitePi` and the
`δ`-weighted Gårding inequality under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

* `ProbabilityTheory.twBetaLaw_Iio_pos`: strict positivity `(twBetaLaw β).real (Iio a) > 0`
  for all `β > 0` and `a ∈ ℝ`.
* `ProbabilityTheory.eventually_le_inv_pow_three_mul_log_twBetaLaw_Iio`: asymptotic left-tail
  lower bound `-((1 / 24 : ℝ) * β) - ε ≤ (a ^ 3)⁻¹ * Real.log ((twBetaLaw β).real (Iio (-a)))`.

## References

* Virginia Pedreira, *Stochastic comparisons of Tracy-Widom β distributions*, arXiv:2209.09386
  (2022) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open Filter MeasureTheory Set Topology
open scoped BigOperators ENNReal InnerProductSpace NNReal Real

namespace ProbabilityTheory

/-! ### Elementary sum-of-squares helpers -/

private lemma sum_range_sq_mul_six (n : ℕ) :
    6 * ∑ j ∈ Finset.range (n + 1), (j : ℝ) ^ 2 = (n : ℝ) * (n + 1) * (2 * n + 1) := by
  induction n with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, mul_add, ih]; push_cast; ring

private lemma sum_fin_sub_div_sq_ge (K : ℕ) :
    1 / 3 - 1 / ((K : ℝ) + 1) ≤
      (1 / ((K + 1 : ℕ) : ℝ)) *
        ∑ m : Fin (K + 1), (1 - ((m.val + 1 : ℕ) : ℝ) / ((K + 1 : ℕ) : ℝ)) ^ 2 := by
  have hKpos : (0 : ℝ) < ((K + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos K)
  have hsum_eq :
      ∑ m : Fin (K + 1), (1 - ((m.val + 1 : ℕ) : ℝ) / ((K + 1 : ℕ) : ℝ)) ^ 2 =
        (((K + 1 : ℕ) : ℝ) ^ 2)⁻¹ * ∑ j ∈ Finset.range (K + 1), (j : ℝ) ^ 2 := by
    rw [Fin.sum_univ_eq_sum_range (fun m ↦ (1 - ((m + 1 : ℕ) : ℝ) / ((K + 1 : ℕ) : ℝ)) ^ 2)]
    have hterm (m : ℕ) (hm : m ∈ Finset.range (K + 1)) :
        (1 - ((m + 1 : ℕ) : ℝ) / ((K + 1 : ℕ) : ℝ)) ^ 2 =
          (((K + 1 : ℕ) : ℝ) ^ 2)⁻¹ * ((K - m : ℕ) : ℝ) ^ 2 := by
      have hsub : ((K + 1 : ℕ) : ℝ) - ((m + 1 : ℕ) : ℝ) = ((K - m : ℕ) : ℝ) := by
        rw [Nat.cast_sub (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))]; push_cast; ring
      rw [show (1 : ℝ) - ((m + 1 : ℕ) : ℝ) / ((K + 1 : ℕ) : ℝ) =
          (((K + 1 : ℕ) : ℝ) - ((m + 1 : ℕ) : ℝ)) / ((K + 1 : ℕ) : ℝ) by
        field_simp [hKpos.ne'], hsub, div_pow]; ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    congr 1
    rw [← Finset.sum_range_reflect (fun j ↦ (j : ℝ) ^ 2) (K + 1)]
    exact Finset.sum_congr rfl fun j _ ↦ by simp
  rw [hsum_eq, ← mul_assoc,
    show ∑ j ∈ Finset.range (K + 1), (j : ℝ) ^ 2 = (K : ℝ) * (K + 1) * (2 * K + 1) / 6 by
      linarith [sum_range_sq_mul_six K], Nat.cast_add_one]
  have hpos' : (0 : ℝ) < (K : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) K]
  have h2 : 2 * ((K : ℝ) + 1) ^ 3 - 6 * ((K : ℝ) + 1) ^ 2 ≤
      (K : ℝ) * ((K : ℝ) + 1) * (2 * K + 1) := by nlinarith [Nat.cast_nonneg (α := ℝ) K]
  have h3 := (div_le_div_iff_of_pos_right (by positivity : 0 < 6 * ((K : ℝ) + 1) ^ 3)).mpr
    (by have h1 : (1 / 3 - 1 / ((K : ℝ) + 1)) * (6 * ((K : ℝ) + 1) ^ 3) =
          2 * ((K : ℝ) + 1) ^ 3 - 6 * ((K : ℝ) + 1) ^ 2 := by field_simp [hpos'.ne']; ring
        exact h1 ▸ h2)
  calc 1 / 3 - 1 / ((K : ℝ) + 1)
      = ((1 / 3 - 1 / ((K : ℝ) + 1)) * (6 * ((K : ℝ) + 1) ^ 3)) / (6 * ((K : ℝ) + 1) ^ 3) := by
        field_simp [hpos'.ne']
    _ ≤ ((K : ℝ) * ((K : ℝ) + 1) * (2 * K + 1)) / (6 * ((K : ℝ) + 1) ^ 3) := h3
    _ = 1 / ((K : ℝ) + 1) * (((K : ℝ) + 1) ^ 2)⁻¹ *
          ((K : ℝ) * ((K : ℝ) + 1) * (2 * K + 1) / 6) := by field_simp [hpos'.ne']

/-! ### Part 2: Cameron--Martin shifts on Wiener space and left-tail lower bound -/

private def unitBridge (γ : C(unitInterval, ℝ)) : C(unitInterval, ℝ) :=
  ⟨fun t : unitInterval ↦ γ t - (t : ℝ) * γ 1,
    γ.continuous.sub (continuous_subtypeVal.mul continuous_const)⟩

private def reconstruct (p : C(unitInterval, ℝ) × ℝ) : C(unitInterval, ℝ) :=
  ⟨fun t : unitInterval ↦ p.1 t + p.2 * (t : ℝ),
    p.1.continuous.add (continuous_const.mul continuous_subtypeVal)⟩

private def addLinear (s : ℝ) (γ : C(unitInterval, ℝ)) : C(unitInterval, ℝ) :=
  ⟨fun t : unitInterval ↦ γ t + s * (t : ℝ),
    γ.continuous.add (continuous_const.mul continuous_subtypeVal)⟩

private lemma measurable_unitBridge : Measurable unitBridge :=
  (ContinuousMap.measurable_iff_eval_of_dense dense_univ).mpr fun t _ ↦
    (ContinuousMap.measurable_eval t).sub (measurable_const.mul (ContinuousMap.measurable_eval 1))

private lemma measurable_reconstruct : Measurable reconstruct :=
  (ContinuousMap.measurable_iff_eval_of_dense dense_univ).mpr fun t _ ↦
    ((ContinuousMap.measurable_eval t).comp measurable_fst).add
      (measurable_snd.mul measurable_const)

private lemma measurable_addLinear (s : ℝ) : Measurable (addLinear s) :=
  (ContinuousMap.measurable_iff_eval_of_dense dense_univ).mpr fun t _ ↦
    (ContinuousMap.measurable_eval t).add measurable_const

private lemma reconstruct_unitBridge (γ : C(unitInterval, ℝ)) :
    reconstruct (unitBridge γ, γ 1) = γ := by
  ext t; simp [reconstruct, unitBridge]; ring

private lemma reconstruct_add_right (b : C(unitInterval, ℝ)) (z s : ℝ) :
    reconstruct (b, z + s) = addLinear s (reconstruct (b, z)) := by
  ext t; simp only [reconstruct, addLinear, ContinuousMap.coe_mk]; ring

private lemma indepFun_unitBridge_eval_one :
    IndepFun unitBridge (fun γ : C(unitInterval, ℝ) ↦ γ 1)
      (stdWienerMeasure : Measure C(unitInterval, ℝ)) := by
  let U := unitIntervalRestrict gluedWienerProcess continuous_gluedWienerProcess
  have hU_meas : Measurable U :=
    measurable_unitIntervalRestrict continuous_gluedWienerProcess measurable_gluedWienerProcess
  have hU_law := hasLaw_unitIntervalRestrict_stdWienerMeasure
    isPreBrownianReal_gluedWienerProcess continuous_gluedWienerProcess
  have hind_gl := indepFun_brownianBridge_eval isPreBrownianReal_gluedWienerProcess
    (zero_lt_one : (0 : ℝ≥0) < 1)
  have hcomp_eval : (fun γ : C(unitInterval, ℝ) ↦ γ 1) ∘ U = gluedWienerProcess 1 := by
    ext ω; simp only [Function.comp_apply, U, unitIntervalRestrict_apply]
    congr 1
  have hind_U : IndepFun (unitBridge ∘ U) (fun ω ↦ (U ω) 1) stdWienerInfinitePi := by
    change IndepFun (unitBridge ∘ U) ((fun γ : C(unitInterval, ℝ) ↦ γ 1) ∘ U)
      stdWienerInfinitePi
    rw [IndepFun_iff_Indep, hcomp_eval]
    rw [IndepFun_iff_Indep] at hind_gl
    refine indep_of_indep_of_le_left hind_gl ?_
    rw [ContinuousMap.measurableSpace_eq_iSup_comap_eval_of_dense dense_univ,
      MeasurableSpace.comap_iSup, iSup_le_iff]
    intro t
    rw [MeasurableSpace.comap_comp]
    let s : ℝ≥0 := ⟨t.val.val, t.val.property.1⟩
    have hs1 : s ≤ 1 := t.val.property.2
    have hev : (fun f : C(unitInterval, ℝ) ↦ f t.val) ∘ (unitBridge ∘ U) =
        (fun g : ℝ≥0 → ℝ ↦ g s) ∘
          (fun ω r ↦ brownianBridge 1 gluedWienerProcess r ω) := by
      ext ω
      simp only [Function.comp_apply, unitBridge, ContinuousMap.coe_mk, U,
        unitIntervalRestrict_apply]
      rw [brownianBridge_of_le (zero_lt_one : (0 : ℝ≥0) < 1) hs1]
      have h1 : (⟨((1 : unitInterval) : ℝ), (1 : unitInterval).property.1⟩ : ℝ≥0) = 1 := by
        apply NNReal.coe_injective; change ((1 : unitInterval) : ℝ) = 1; exact Set.Icc.coe_one
      rw [h1]
      have hsr : (s : ℝ) / ((1 : ℝ≥0) : ℝ) = t.val.val := by
        rw [NNReal.coe_one, div_one]; rfl
      rw [hsr]; rfl
    rw [hev, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (le_iSup (fun r : ℝ≥0 ↦
      MeasurableSpace.comap (fun g : ℝ≥0 → ℝ ↦ g r) inferInstance) s)
  rw [indepFun_iff_map_prod_eq_prod_map_map measurable_unitBridge.aemeasurable
    (ContinuousMap.measurable_eval 1).aemeasurable, ← hU_law.map_eq,
    Measure.map_map (measurable_unitBridge.prodMk (ContinuousMap.measurable_eval 1)) hU_meas,
    Measure.map_map measurable_unitBridge hU_meas,
    Measure.map_map (ContinuousMap.measurable_eval 1) hU_meas]
  exact hind_U.map_prod_eq_prod_map_map (measurable_unitBridge.comp hU_meas).aemeasurable
    ((ContinuousMap.measurable_eval 1).comp hU_meas).aemeasurable

private lemma stdWienerMeasure_map_pair :
    (stdWienerMeasure : Measure C(unitInterval, ℝ)).map (fun γ ↦ (unitBridge γ, γ 1)) =
      ((stdWienerMeasure : Measure C(unitInterval, ℝ)).map unitBridge).prod
        (gaussianReal 0 1) := by
  have h1 : (stdWienerMeasure : Measure C(unitInterval, ℝ)).map (fun γ ↦ γ 1) =
      gaussianReal 0 1 := by
    have h := map_eval_wienerMeasure 1 (1 : unitInterval)
    have hcoe : (1 : ℝ≥0) * ⟨((1 : unitInterval) : ℝ), (1 : unitInterval).property.1⟩ = 1 := by
      apply NNReal.coe_injective
      change (1 : ℝ) * ((1 : unitInterval) : ℝ) = 1
      rw [one_mul]; exact Set.Icc.coe_one
    rw [hcoe] at h; exact h
  rw [← h1]
  exact indepFun_unitBridge_eval_one.map_prod_eq_prod_map_map
    measurable_unitBridge.aemeasurable (ContinuousMap.measurable_eval 1).aemeasurable

private lemma lintegral_stdWienerMeasure_shift (s : ℝ) {F : C(unitInterval, ℝ) → ℝ≥0∞}
    (hF : Measurable F) :
    ∫⁻ γ, F γ ∂(stdWienerMeasure : Measure C(unitInterval, ℝ)) =
      ∫⁻ γ, F (addLinear s γ) * ENNReal.ofReal (Real.exp (-s * γ 1 - s ^ 2 / 2))
        ∂(stdWienerMeasure : Measure C(unitInterval, ℝ)) := by
  let μ₀ : Measure C(unitInterval, ℝ) := stdWienerMeasure
  let ν : Measure C(unitInterval, ℝ) := μ₀.map unitBridge
  have hpair : μ₀.map (fun γ ↦ (unitBridge γ, γ 1)) = ν.prod (gaussianReal 0 1) :=
    stdWienerMeasure_map_pair
  have hrecon_eq : (ν.prod (gaussianReal 0 1)).map reconstruct = μ₀ := by
    rw [← hpair, Measure.map_map measurable_reconstruct
      (measurable_unitBridge.prodMk (ContinuousMap.measurable_eval 1)),
      show reconstruct ∘ (fun γ ↦ (unitBridge γ, γ 1)) = id from funext reconstruct_unitBridge,
      Measure.map_id]
  have hshift_pdf (z : ℝ) :
      gaussianPDF 0 1 (z + s) =
        gaussianPDF 0 1 z * ENNReal.ofReal (Real.exp (-s * z - s ^ 2 / 2)) := by
    simp only [gaussianPDF_def]
    rw [← ENNReal.ofReal_mul (gaussianPDFReal_nonneg 0 1 z)]
    congr 1
    rw [TauCeti.Probability.gaussianPDFReal_zero_one, TauCeti.Probability.gaussianPDFReal_zero_one,
      mul_assoc, ← Real.exp_add]
    congr 2; ring
  have hm_rhs : Measurable (fun p : C(unitInterval, ℝ) × ℝ ↦
      F (addLinear s (reconstruct p)) * ENNReal.ofReal (Real.exp (-s * p.2 - s ^ 2 / 2))) :=
    (hF.comp ((measurable_addLinear s).comp measurable_reconstruct)).mul
      (Measurable.ennreal_ofReal (by fun_prop))
  calc ∫⁻ γ, F γ ∂μ₀
      = ∫⁻ γ, F γ ∂((ν.prod (gaussianReal 0 1)).map reconstruct) := by rw [hrecon_eq]
    _ = ∫⁻ p, F (reconstruct p) ∂(ν.prod (gaussianReal 0 1)) :=
        lintegral_map hF measurable_reconstruct
    _ = ∫⁻ b, ∫⁻ z, F (reconstruct (b, z)) ∂(gaussianReal 0 1) ∂ν :=
        lintegral_prod _ (hF.comp measurable_reconstruct).aemeasurable
    _ = ∫⁻ b, ∫⁻ z, F (addLinear s (reconstruct (b, z))) *
          ENNReal.ofReal (Real.exp (-s * z - s ^ 2 / 2)) ∂(gaussianReal 0 1) ∂ν := by
        refine lintegral_congr fun b ↦ ?_
        have hF_z : Measurable (fun z : ℝ ↦ F (reconstruct (b, z))) :=
          hF.comp (measurable_reconstruct.comp (measurable_const.prodMk measurable_id))
        have hF_zs : Measurable (fun z : ℝ ↦
            F (addLinear s (reconstruct (b, z))) *
              ENNReal.ofReal (Real.exp (-s * z - s ^ 2 / 2))) :=
          hm_rhs.comp (measurable_const.prodMk measurable_id)
        rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
          lintegral_withDensity_eq_lintegral_mul volume (measurable_gaussianPDF 0 1) hF_z,
          lintegral_withDensity_eq_lintegral_mul volume (measurable_gaussianPDF 0 1) hF_zs,
          ← lintegral_add_right_eq_self
            (fun z ↦ (gaussianPDF 0 1 * fun z ↦ F (reconstruct (b, z))) z) s]
        refine lintegral_congr fun z ↦ ?_
        simp only [Pi.mul_apply]
        rw [hshift_pdf z, reconstruct_add_right b z s]
        ring
    _ = ∫⁻ p, F (addLinear s (reconstruct p)) *
          ENNReal.ofReal (Real.exp (-s * p.2 - s ^ 2 / 2)) ∂(ν.prod (gaussianReal 0 1)) :=
        (lintegral_prod _ hm_rhs.aemeasurable).symm
    _ = ∫⁻ p, F (addLinear s (reconstruct p)) *
          ENNReal.ofReal (Real.exp (-s * p.2 - s ^ 2 / 2))
          ∂(μ₀.map (fun γ ↦ (unitBridge γ, γ 1))) := by rw [← hpair]
    _ = ∫⁻ γ, F (addLinear s γ) * ENNReal.ofReal (Real.exp (-s * γ 1 - s ^ 2 / 2)) ∂μ₀ := by
        rw [lintegral_map hm_rhs (measurable_unitBridge.prodMk (ContinuousMap.measurable_eval 1))]
        exact lintegral_congr fun γ ↦ by dsimp only; rw [reconstruct_unitBridge]

private lemma lintegral_stdWienerInfinitePi_update_shift (k : ℕ) (s : ℝ)
    {F : (ℕ → C(unitInterval, ℝ)) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ ω, F ω ∂stdWienerInfinitePi =
      ∫⁻ ω, F (Function.update ω k (addLinear s (ω k))) *
          ENNReal.ofReal (Real.exp (-s * (ω k 1) - s ^ 2 / 2))
        ∂stdWienerInfinitePi := by
  let restIdx := {j : ℕ // j ≠ k}
  have heg : Disjoint (Set.range (Subtype.val : restIdx → ℕ)) (Set.range fun _ : Unit ↦ k) := by
    rw [Set.disjoint_left]; rintro _ ⟨⟨j, hj⟩, rfl⟩ ⟨_, rfl⟩; exact hj rfl
  let μ₀ : Measure C(unitInterval, ℝ) := stdWienerMeasure
  have hpair_unit := TauCeti.Probability.infinitePi_map_pair_comp
    (fun _ : ℕ ↦ μ₀) (fun _ _ _ ↦ rfl : Function.Injective fun _ : Unit ↦ k) heg
  let dropUnit : (restIdx → C(unitInterval, ℝ)) × (Unit → C(unitInterval, ℝ)) →
      (restIdx → C(unitInterval, ℝ)) × C(unitInterval, ℝ) := Prod.map id (fun f ↦ f ())
  have hdrop_meas : Measurable dropUnit := measurable_id.prodMap (measurable_pi_apply ())
  have hpair_meas : Measurable (fun ω : ℕ → C(unitInterval, ℝ) ↦
      (fun a : restIdx ↦ ω a.val, fun _ : Unit ↦ ω k)) :=
    (measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _).prodMk
      (measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _)
  have hpair_eq : stdWienerInfinitePi.map (fun ω ↦ (fun a : restIdx ↦ ω a.val, ω k)) =
      (stdWienerInfinitePi.map (fun ω (a : restIdx) ↦ ω a.val)).prod μ₀ := by
    rw [stdWienerInfinitePi_def,
      show (fun ω : ℕ → C(unitInterval, ℝ) ↦ (fun a : restIdx ↦ ω a.val, ω k)) =
        dropUnit ∘ fun ω ↦ (fun a : restIdx ↦ ω a.val, fun _ : Unit ↦ ω k) from rfl,
      ← Measure.map_map hdrop_meas hpair_meas, hpair_unit]
    dsimp only [dropUnit]
    rw [← Measure.map_prod_map _ _ measurable_id (measurable_pi_apply ()), Measure.map_id,
      (measurePreserving_eval_infinitePi (fun _ : Unit ↦ μ₀) ()).map_eq]
  let joinK : (restIdx → C(unitInterval, ℝ)) × C(unitInterval, ℝ) → (ℕ → C(unitInterval, ℝ)) :=
    fun p j ↦ if h : j = k then p.2 else p.1 ⟨j, h⟩
  have hjoin_meas : Measurable joinK := by
    refine measurable_pi_iff.mpr fun j ↦ ?_
    by_cases hj : j = k
    · simp only [joinK, hj, ↓reduceDIte]; exact measurable_snd
    · simp only [joinK, hj, ↓reduceDIte]; exact (measurable_pi_apply _).comp measurable_fst
  have hjoin_id (ω : ℕ → C(unitInterval, ℝ)) : joinK (fun a : restIdx ↦ ω a.val, ω k) = ω := by
    ext j; by_cases hj : j = k <;> simp [joinK, hj]
  have hjoin_update (a : restIdx → C(unitInterval, ℝ)) (γ : C(unitInterval, ℝ)) :
      joinK (a, addLinear s γ) = Function.update (joinK (a, γ)) k (addLinear s γ) := by
    ext j; by_cases hj : j = k <;> simp [joinK, hj]
  let νR : Measure (restIdx → C(unitInterval, ℝ)) :=
    stdWienerInfinitePi.map (fun ω (a : restIdx) ↦ ω a.val)
  have hsplit_meas : Measurable (fun ω : ℕ → C(unitInterval, ℝ) ↦
      (fun a : restIdx ↦ ω a.val, ω k)) :=
    (measurable_pi_iff.mpr fun a ↦ measurable_pi_apply a.val).prodMk (measurable_pi_apply k)
  have hm1_eq : (fun p : (restIdx → C(unitInterval, ℝ)) × C(unitInterval, ℝ) ↦
        F (Function.update (joinK p) k (addLinear s p.2)) *
          ENNReal.ofReal (Real.exp (-s * (p.2 1) - s ^ 2 / 2))) =
      fun p ↦ F (joinK (p.1, addLinear s p.2)) *
        ENNReal.ofReal (Real.exp (-s * (p.2 1) - s ^ 2 / 2)) :=
    funext fun p ↦ by rw [hjoin_update]
  have hm1 : Measurable (fun p : (restIdx → C(unitInterval, ℝ)) × C(unitInterval, ℝ) ↦
      F (Function.update (joinK p) k (addLinear s p.2)) *
        ENNReal.ofReal (Real.exp (-s * (p.2 1) - s ^ 2 / 2))) := by
    rw [hm1_eq]
    exact (hF.comp (hjoin_meas.comp
      (measurable_fst.prodMk ((measurable_addLinear s).comp measurable_snd)))).mul
      (Measurable.ennreal_ofReal
        ((((ContinuousMap.measurable_eval 1).comp measurable_snd).const_mul _).sub
          measurable_const |>.exp))
  calc ∫⁻ ω, F ω ∂stdWienerInfinitePi
      = ∫⁻ ω, F (joinK (fun a : restIdx ↦ ω a.val, ω k)) ∂stdWienerInfinitePi :=
        lintegral_congr fun ω ↦ by rw [hjoin_id]
    _ = ∫⁻ p, F (joinK p) ∂(stdWienerInfinitePi.map
          (fun ω ↦ (fun a : restIdx ↦ ω a.val, ω k))) :=
        (lintegral_map (hF.comp hjoin_meas) hsplit_meas).symm
    _ = ∫⁻ a, ∫⁻ γ, F (joinK (a, γ)) ∂μ₀ ∂νR := by
        rw [hpair_eq]; exact lintegral_prod _ (hF.comp hjoin_meas).aemeasurable
    _ = ∫⁻ a, ∫⁻ γ, F (joinK (a, addLinear s γ)) *
          ENNReal.ofReal (Real.exp (-s * (γ 1) - s ^ 2 / 2)) ∂μ₀ ∂νR :=
        lintegral_congr fun a ↦ lintegral_stdWienerMeasure_shift s
          (hF.comp (hjoin_meas.comp (measurable_const.prodMk measurable_id)))
    _ = ∫⁻ p, F (Function.update (joinK p) k (addLinear s p.2)) *
          ENNReal.ofReal (Real.exp (-s * (p.2 1) - s ^ 2 / 2))
          ∂(stdWienerInfinitePi.map (fun ω ↦ (fun a : restIdx ↦ ω a.val, ω k))) := by
        rw [hpair_eq]
        exact ((lintegral_prod _ hm1.aemeasurable).trans
          (lintegral_congr fun a ↦ lintegral_congr fun γ ↦ by rw [hjoin_update])).symm
    _ = ∫⁻ ω, F (Function.update ω k (addLinear s (ω k))) *
          ENNReal.ofReal (Real.exp (-s * (ω k 1) - s ^ 2 / 2)) ∂stdWienerInfinitePi := by
        rw [lintegral_map hm1 hsplit_meas]
        exact lintegral_congr fun ω ↦ by dsimp only; rw [hjoin_id]

private def shiftFin {N : ℕ} (s : Fin N → ℝ) (ω : ℕ → C(unitInterval, ℝ)) :
    ℕ → C(unitInterval, ℝ) :=
  fun k ↦ if hk : k < N then addLinear (s ⟨k, hk⟩) (ω k) else ω k

private lemma measurable_shiftFin {N : ℕ} (s : Fin N → ℝ) : Measurable (shiftFin s) := by
  refine measurable_pi_iff.mpr fun k ↦ ?_
  by_cases hk : k < N
  · simp only [shiftFin, hk, ↓reduceDIte]
    exact (measurable_addLinear _).comp (measurable_pi_apply k)
  · simp only [shiftFin, hk, ↓reduceDIte]; exact measurable_pi_apply k

private lemma lintegral_stdWienerInfinitePi_shiftFin :
    ∀ {N : ℕ} (s : Fin N → ℝ) {F : (ℕ → C(unitInterval, ℝ)) → ℝ≥0∞}, Measurable F →
      ∫⁻ ω, F ω ∂stdWienerInfinitePi =
        ∫⁻ ω, F (shiftFin s ω) *
            ENNReal.ofReal (Real.exp (-∑ k : Fin N, s k * (ω k.val 1) -
              (1 / 2 : ℝ) * ∑ k : Fin N, s k ^ 2))
          ∂stdWienerInfinitePi
  | 0, s, F, _ => by
      have h0 (ω : ℕ → C(unitInterval, ℝ)) : shiftFin s ω = ω := by ext k; simp [shiftFin]
      simp [h0]
  | N + 1, s, F, hF => by
      let s' : Fin N → ℝ := fun k ↦ s k.castSucc
      let sN : ℝ := s (Fin.last N)
      have hupd (ω : ℕ → C(unitInterval, ℝ)) :
          Function.update (shiftFin s' ω) N (addLinear sN (ω N)) = shiftFin s ω := by
        ext k
        by_cases hk : k = N
        · subst hk; simp [shiftFin, sN, Fin.last]
        · rw [Function.update_of_ne hk]
          by_cases hkN : k < N
          · simp [shiftFin, hkN, Nat.lt_succ_of_lt hkN, s']
          · have hk1 : ¬ k < N + 1 := by omega
            simp [shiftFin, hkN, hk1]
      let G : (ℕ → C(unitInterval, ℝ)) → ℝ≥0∞ := fun ω ↦
        F (Function.update ω N (addLinear sN (ω N))) *
          ENNReal.ofReal (Real.exp (-sN * (ω N 1) - sN ^ 2 / 2))
      have hG : Measurable G := by
        have hupd_m : Measurable (fun ω : ℕ → C(unitInterval, ℝ) ↦
            Function.update ω N (addLinear sN (ω N))) := by
          refine measurable_pi_iff.mpr fun k ↦ ?_
          by_cases hk : k = N
          · subst hk
            have hupd_eq : (fun ω : ℕ → C(unitInterval, ℝ) ↦
                Function.update ω k (addLinear sN (ω k)) k) =
                fun ω ↦ addLinear sN (ω k) := funext fun ω ↦ Function.update_self _ _ _
            rw [hupd_eq]
            exact (measurable_addLinear sN).comp (measurable_pi_apply k)
          · simp only [Function.update_of_ne hk]; exact measurable_pi_apply k
        exact (hF.comp hupd_m).mul (Measurable.ennreal_ofReal
          ((((ContinuousMap.measurable_eval 1).comp (measurable_pi_apply N)).const_mul _).sub
            measurable_const |>.exp))
      have h1 := lintegral_stdWienerInfinitePi_update_shift N sN hF
      change ∫⁻ ω, F ω ∂stdWienerInfinitePi = ∫⁻ ω, G ω ∂stdWienerInfinitePi at h1
      rw [h1, lintegral_stdWienerInfinitePi_shiftFin s' hG]
      refine lintegral_congr fun ω ↦ ?_
      have hN_eq : shiftFin s' ω N = ω N := by simp [shiftFin]
      dsimp only [G]
      rw [hN_eq, hupd, mul_assoc, ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
      congr 2
      rw [show ∑ k : Fin (N + 1), s k * (ω k.val 1) =
          (∑ k : Fin N, s' k * (ω k.val 1)) + sN * (ω N 1) by
        simpa [s', sN] using Fin.sum_univ_castSucc (fun k : Fin (N + 1) ↦ s k * (ω k.val 1)),
        show ∑ k : Fin (N + 1), s k ^ 2 = (∑ k : Fin N, s' k ^ 2) + sN ^ 2 by
        simpa [s', sN] using Fin.sum_univ_castSucc (fun k : Fin (N + 1) ↦ s k ^ 2)]
      ring

private def singleRamp (k : ℕ) (x : ℝ) : ℝ := max 0 (min (x - (k : ℝ)) 1)

private lemma singleRamp_eq_zero_of_le {k : ℕ} {x : ℝ} (hx : x ≤ (k : ℝ)) :
    singleRamp k x = 0 := by
  simp [singleRamp, min_le_iff.mpr (Or.inl (sub_nonpos.mpr hx))]

private lemma singleRamp_eq_one_of_ge {k : ℕ} {x : ℝ} (hx : (k : ℝ) + 1 ≤ x) :
    singleRamp k x = 1 := by
  have h1 : (1 : ℝ) ≤ x - (k : ℝ) := by linarith
  simp [singleRamp, min_eq_right h1]

private lemma singleRamp_on_Icc {k : ℕ} {x : ℝ} (hx1 : (k : ℝ) ≤ x) (hx2 : x ≤ (k : ℝ) + 1) :
    singleRamp k x = x - (k : ℝ) := by
  have h0 : 0 ≤ x - (k : ℝ) := sub_nonneg.mpr hx1
  have h1 : x - (k : ℝ) ≤ 1 := by linarith
  simp [singleRamp, min_eq_left h1, max_eq_right h0]

private lemma singleRamp_lipschitz (k : ℕ) (x y : ℝ) :
    |singleRamp k y - singleRamp k x| ≤ |y - x| := by
  have step (u v : ℝ) :
      max 0 (min (u - (k : ℝ)) 1) ≤ max 0 (min (v - (k : ℝ)) 1) + |u - v| := by
    have h1 : u - (k : ℝ) ≤ (v - (k : ℝ)) + |u - v| := by linarith [le_abs_self (u - v)]
    have h2 : (1 : ℝ) ≤ 1 + |u - v| := le_add_of_nonneg_right (abs_nonneg _)
    have hmin : min (u - (k : ℝ)) 1 ≤ min (v - (k : ℝ)) 1 + |u - v| := by
      rw [← min_add_add_right]; exact min_le_min h1 h2
    have hmax : max 0 (min (u - (k : ℝ)) 1) ≤
        max (0 + |u - v|) (min (v - (k : ℝ)) 1 + |u - v|) :=
      max_le_max (le_add_of_nonneg_right (abs_nonneg _)) hmin
    exact hmax.trans_eq (max_add_add_right 0 (min (v - (k : ℝ)) 1) |u - v|)
  dsimp only [singleRamp]
  rw [abs_le]
  exact ⟨by linarith [step x y, abs_sub_comm x y], by linarith [step y x]⟩

private lemma isAdmissibleNoise_sum_singleRamp {N : ℕ} (s : Fin N → ℝ) :
    IsAdmissibleNoise (fun x ↦ ∑ k : Fin N, s k * singleRamp k.val x) (∑ k : Fin N, |s k|) := by
  refine ⟨Continuous.continuousOn ?_, Finset.sum_nonneg fun k _ ↦ abs_nonneg _,
      fun x _ y hy ↦ ?_⟩
  · exact continuous_finsetSum Finset.univ fun k _ ↦
      continuous_const.mul (continuous_const.max ((continuous_id.sub continuous_const).min
        continuous_const))
  · calc |∑ k : Fin N, s k * singleRamp k.val y - ∑ k : Fin N, s k * singleRamp k.val x|
        = |∑ k : Fin N, s k * (singleRamp k.val y - singleRamp k.val x)| := by
          rw [← Finset.sum_sub_distrib]
          refine congrArg abs (Finset.sum_congr rfl fun k _ ↦ by ring)
      _ ≤ ∑ k : Fin N, |s k * (singleRamp k.val y - singleRamp k.val x)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ k : Fin N, |s k| * |singleRamp k.val y - singleRamp k.val x| := by simp_rw [abs_mul]
      _ ≤ ∑ k : Fin N, |s k| * 1 := by
          refine Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          have hxy : |y - x| ≤ 1 := by
            rw [abs_of_nonneg (sub_nonneg.mpr hy.1)]; linarith [hy.2]
          exact (singleRamp_lipschitz k.val x y).trans hxy
      _ ≤ (∑ k : Fin N, |s k|) * (1 + x) ^ ((1 : ℝ) / 4) := by
          simp_rw [mul_one]
          exact le_mul_of_one_le_right (Finset.sum_nonneg fun k _ ↦ abs_nonneg _)
            (Real.one_le_rpow (by linarith) (by norm_num))

private lemma airyWienerPath_shiftFin_eq {N : ℕ} (s : Fin N → ℝ) (ω : ℕ → C(unitInterval, ℝ))
    (x : ℝ) :
    airyWienerPath (shiftFin s ω) x =
      airyWienerPath ω x + ∑ k : Fin N, s k * singleRamp k.val x := by
  by_cases hx : x ≤ 0
  · rw [airyWienerPath_of_nonpos _ hx, airyWienerPath_of_nonpos _ hx, zero_add]
    symm
    exact Finset.sum_eq_zero fun k _ ↦ by
      rw [singleRamp_eq_zero_of_le (hx.trans (Nat.cast_nonneg k.val)), mul_zero]
  · have hx0 : 0 ≤ x := (not_le.mp hx).le
    rw [airyWienerPath_def, airyWienerPath_def, gluedWienerProcess_def, gluedWienerProcess_def]
    set t : ℝ≥0 := x.toNNReal
    have ht_coe : (t : ℝ) = x := Real.coe_toNNReal x hx0
    set n : ℕ := ⌊(t : ℝ)⌋₊
    have hn_le : (n : ℝ) ≤ x := ht_coe ▸ Nat.floor_le t.coe_nonneg
    have hlt_n1 : x < (n : ℝ) + 1 := ht_coe ▸ Nat.lt_floor_add_one (t : ℝ)
    let u : unitInterval := ⟨(t : ℝ) - (n : ℝ),
      ⟨sub_nonneg.mpr (Nat.floor_le t.coe_nonneg),
        sub_le_iff_le_add'.mpr (Nat.lt_floor_add_one (t : ℝ)).le⟩⟩
    have hsum_diff :
        ∑ k ∈ Finset.range n, (shiftFin s ω k 1 - shiftFin s ω k 0) =
          (∑ k ∈ Finset.range n, (ω k 1 - ω k 0)) +
            ∑ k : Fin N, (if k.val < n then s k else 0) := by
      have hterm (k : ℕ) :
          shiftFin s ω k 1 - shiftFin s ω k 0 =
            (ω k 1 - ω k 0) + if hk : k < N then s ⟨k, hk⟩ else 0 := by
        by_cases hk : k < N
        · simp [shiftFin, hk, addLinear]; ring
        · simp [shiftFin, hk]
      simp_rw [hterm, Finset.sum_add_distrib]
      congr 1
      let g : ℕ → ℝ := fun k ↦ if hk : k < N ∧ k < n then s ⟨k, hk.1⟩ else 0
      have hL : (∑ k ∈ Finset.range n, if hk : k < N then s ⟨k, hk⟩ else 0) =
          ∑ k ∈ Finset.range n, g k :=
        Finset.sum_congr rfl fun k hk ↦ by
          have hkn := Finset.mem_range.mp hk
          by_cases hN : k < N <;> simp [g, hN, hkn]
      have hR : (∑ k : Fin N, if k.val < n then s k else 0) = ∑ k ∈ Finset.range N, g k := by
        have h1 : (∑ k : Fin N, if k.val < n then s k else 0) = ∑ k : Fin N, g k.val :=
          Finset.sum_congr rfl fun k _ ↦ by
            by_cases hkn : k.val < n <;> simp [g, k.isLt, hkn]
        exact h1.trans (Fin.sum_univ_eq_sum_range g N)
      rw [hL, hR]
      rcases le_or_gt n N with hnN | hNn
      · have hzero : ∑ k ∈ Finset.Ico n N, g k = 0 :=
          Finset.sum_eq_zero fun k hk ↦ by
            have := (Finset.mem_Ico.mp hk).1
            simp [g, show ¬ k < n by omega]
        rw [← Finset.sum_range_add_sum_Ico g hnN, hzero, add_zero]
      · have hzero : ∑ k ∈ Finset.Ico N n, g k = 0 :=
          Finset.sum_eq_zero fun k hk ↦ by
            have := (Finset.mem_Ico.mp hk).1
            simp [g, show ¬ k < N by omega]
        rw [← Finset.sum_range_add_sum_Ico g hNn.le, hzero, add_zero]
    have hrem :
        shiftFin s ω n u - shiftFin s ω n 0 =
          (ω n u - ω n 0) + (if hn : n < N then s ⟨n, hn⟩ * (x - (n : ℝ)) else 0) := by
      by_cases hn : n < N
      · simp only [shiftFin, hn, ↓reduceDIte, addLinear, ContinuousMap.coe_mk,
          Set.Icc.coe_zero, mul_zero, add_zero]
        have hu : (u : ℝ) = x - (n : ℝ) := by dsimp only [u]; rw [ht_coe]
        rw [hu]; ring
      · simp [shiftFin, hn]
    have hramp_sum :
        ∑ k : Fin N, s k * singleRamp k.val x =
          (∑ k : Fin N, if k.val < n then s k else 0) +
            (if hn : n < N then s ⟨n, hn⟩ * (x - (n : ℝ)) else 0) := by
      have hterm (k : Fin N) :
          s k * singleRamp k.val x =
            (if k.val < n then s k else 0) +
              (if k.val = n then s k * (x - (n : ℝ)) else 0) := by
        rcases lt_trichotomy k.val n with hlt | heq | hgt
        · have hge : (k.val : ℝ) + 1 ≤ x := by
            have h1 : ((k.val + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hlt
            push_cast at h1; exact h1.trans hn_le
          rw [singleRamp_eq_one_of_ge hge, mul_one, ite_eq_left_iff.mpr (fun h ↦ (h hlt).elim),
            ite_eq_right_iff.mpr (fun h ↦ (hlt.ne h).elim), add_zero]
        · rw [heq, singleRamp_on_Icc hn_le hlt_n1.le,
            ite_eq_right_iff.mpr (fun h ↦ (lt_irrefl n h).elim),
            ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim), zero_add]
        · have hle : x ≤ (k.val : ℝ) := by
            have h1 : ((n + 1 : ℕ) : ℝ) ≤ (k.val : ℝ) := by exact_mod_cast hgt
            push_cast at h1; linarith
          rw [singleRamp_eq_zero_of_le hle, mul_zero,
            ite_eq_right_iff.mpr (fun h ↦ (not_lt.mpr hgt.le h).elim),
            ite_eq_right_iff.mpr (fun h ↦ (hgt.ne' h).elim), add_zero]
      simp_rw [hterm, Finset.sum_add_distrib]
      congr 1
      by_cases hn : n < N
      · rw [Finset.sum_eq_single ⟨n, hn⟩
          (fun k _ hne ↦ ite_eq_right_iff.mpr fun h ↦ (hne (Fin.ext h)).elim)
          (fun h ↦ (h (Finset.mem_univ _)).elim)]
        simp only [hn, ↓reduceDIte, ↓reduceIte]
      · rw [Finset.sum_eq_zero fun k _ ↦ ite_eq_right_iff.mpr fun h ↦ (hn (by omega)).elim]
        simp only [hn, ↓reduceDIte]
    change (∑ k ∈ Finset.range n, (shiftFin s ω k 1 - shiftFin s ω k 0)) +
        (shiftFin s ω n u - shiftFin s ω n 0) =
      (∑ k ∈ Finset.range n, (ω k 1 - ω k 0)) + (ω n u - ω n 0) +
        ∑ k : Fin N, s k * singleRamp k.val x
    rw [hsum_diff, hrem, hramp_sum]; ring

private lemma singleRamp_ftc (k : ℕ) {L t : ℝ} (htL : t ≤ L) :
    singleRamp k L - singleRamp k t =
      ∫ x in Ioc t L, Set.indicator (Ioc (k : ℝ) ((k : ℝ) + 1)) (fun _ ↦ (1 : ℝ)) x := by
  rw [integral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
    setIntegral_const, smul_eq_mul, mul_one, measureReal_def]
  have hinter :
      Ioc (k : ℝ) ((k : ℝ) + 1) ∩ Ioc t L = Ioc (max t (k : ℝ)) (min L ((k : ℝ) + 1)) := by
    ext x; simp only [mem_inter_iff, mem_Ioc, max_lt_iff, le_min_iff]; tauto
  rw [hinter, Real.volume_Ioc, ENNReal.toReal_ofReal']
  dsimp only [singleRamp]
  by_cases h1 : min (L - (k : ℝ)) 1 ≤ 0 <;>
    by_cases h2 : min (t - (k : ℝ)) 1 ≤ 0 <;>
    by_cases h3 : min L ((k : ℝ) + 1) - max t (k : ℝ) ≤ 0 <;>
    simp only [min_def, max_def] at * <;> split_ifs at * <;> linarith

private lemma betaAiryForm_add_ramps_eq (β : ℝ) (b : ℝ → ℝ) {C : ℝ}
    (hb : IsAdmissibleNoise b C) {N : ℕ} (s : Fin N → ℝ) (u : AiryFormSpace)
    (hu : u ∈ airyCompactSubspace) :
    let h_s : ℝ → ℝ := fun x ↦ ∑ k : Fin N, s k * singleRamp k.val x
    let h_s' : ℝ → ℝ := fun x ↦
      ∑ k : Fin N, s k * Set.indicator (Ioc (k.val : ℝ) ((k.val : ℝ) + 1)) (fun _ ↦ (1 : ℝ)) x
    betaAiryForm β (fun x ↦ b x + h_s x) (hb.add (isAdmissibleNoise_sum_singleRamp s)) u u =
      betaAiryForm β b hb u u +
        2 * (Real.sqrt β)⁻¹ * ∫ x, h_s' x * airyEval u x ^ 2 ∂airyMeasure := by
  intro h_s h_s'
  obtain ⟨L, hL0, huL⟩ := hasAiryCompactSupport_iff.mp (mem_airyCompactSubspace_iff.mp hu)
  let M : ℝ := max L (N : ℝ)
  have hM0 : 0 ≤ M := le_max_of_le_left hL0
  have huM : ∀ x ≥ M, airyEval u x = 0 := fun x hx ↦ huL x ((le_max_left L (N : ℝ)).trans hx)
  have h1 := betaAiryForm_compactSupport_eq β (fun x ↦ b x + h_s x)
    (hb.add (isAdmissibleNoise_sum_singleRamp s)) hM0 u u huM huM
  have h2 := betaAiryForm_compactSupport_eq β b hb hM0 u u huM huM
  have hev : ContinuousOn (airyEval u) (Icc 0 M) :=
    (continuousOn_airyEval u).mono fun _ hx ↦ hx.1
  obtain ⟨B_u, hBu⟩ := isCompact_Icc.exists_bound_of_continuousOn hev
  have hm1 : IntegrableOn (fun x ↦ airyEval u x * (airyDeriv u : ℝ → ℝ) x) (Ioc 0 M) volume :=
    (integrableOn_Ioc_of_airyL2 (airyDeriv u) le_rfl).bdd_mul
      ((hev.aestronglyMeasurable measurableSet_Icc).mono_measure
        (Measure.restrict_mono Ioc_subset_Icc_self le_rfl))
      (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
          exact hBu x (Ioc_subset_Icc_self hx))
  have hm2 : IntegrableOn (fun x ↦ (airyDeriv u : ℝ → ℝ) x * airyEval u x +
      airyEval u x * (airyDeriv u : ℝ → ℝ) x) (Ioc 0 M) volume :=
    (hm1.const_mul 2).congr (Eventually.of_forall fun _ ↦ by ring)
  have hint1 : IntegrableOn (fun x ↦
      airyDeriv u x * airyDeriv u x + x * airyEval u x * airyEval u x -
        2 * (Real.sqrt β)⁻¹ * b x *
          (airyDeriv u x * airyEval u x + airyEval u x * airyDeriv u x))
      (Ioc (0 : ℝ) M) volume := by
    have hdd : IntegrableOn (fun x ↦ (airyDeriv u : ℝ → ℝ) x * airyDeriv u x) (Ioc 0 M) volume :=
      ((Lp.memLp (airyDeriv u)).integrable_sq.mono_measure
        (restrict_le_airyMeasure fun x (hx : x ∈ Ioc 0 M) ↦ hx.1)).congr
        (Eventually.of_forall fun _ ↦ sq _)
    have hxu : IntegrableOn (fun x ↦ x * airyEval u x * airyEval u x) (Ioc 0 M) volume :=
      ((continuous_id.continuousOn.mul hev).mul hev).integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have hbc : ContinuousOn b (Icc 0 M) := hb.continuousOn.mono fun _ hx ↦ hx.1
    obtain ⟨B_b, hBb⟩ := isCompact_Icc.exists_bound_of_continuousOn hbc
    have hbu := hm2.bdd_mul ((hbc.aestronglyMeasurable measurableSet_Icc).mono_measure
      (Measure.restrict_mono Ioc_subset_Icc_self le_rfl))
      (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
          exact hBb x (Ioc_subset_Icc_self hx))
    exact ((hdd.add hxu).sub (hbu.const_mul (2 * (Real.sqrt β)⁻¹))).congr
      (Eventually.of_forall fun _ ↦ by dsimp only [Pi.add_apply, Pi.sub_apply]; ring)
  have hint_hs : IntegrableOn (fun x ↦ h_s x * (airyDeriv u x * airyEval u x +
      airyEval u x * airyDeriv u x)) (Ioc (0 : ℝ) M) volume := by
    have hcont : ContinuousOn h_s (Icc 0 M) :=
      (continuous_finsetSum Finset.univ fun k _ ↦
        continuous_const.mul (continuous_const.max ((continuous_id.sub continuous_const).min
          continuous_const))).continuousOn
    obtain ⟨B_s, hBs⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
    exact hm2.bdd_mul ((hcont.aestronglyMeasurable measurableSet_Icc).mono_measure
      (Measure.restrict_mono Ioc_subset_Icc_self le_rfl))
      (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
          exact hBs x (Ioc_subset_Icc_self hx))
  have hdiff_form :
      betaAiryForm β (fun x ↦ b x + h_s x) (hb.add (isAdmissibleNoise_sum_singleRamp s)) u u -
        betaAiryForm β b hb u u =
        - (2 * (Real.sqrt β)⁻¹) * ∫ x in Ioc (0 : ℝ) M,
            h_s x * (airyEval u x * airyDeriv u x + airyDeriv u x * airyEval u x) := by
    rw [h1, h2, ← integral_const_mul,
      ← integral_sub ((hint1.sub (hint_hs.const_mul (2 * (Real.sqrt β)⁻¹))).congr
        (Eventually.of_forall fun _ ↦ by dsimp only [Pi.sub_apply]; ring)) hint1]
    exact setIntegral_congr_fun measurableSet_Ioc fun _ _ ↦ by ring
  have hhs'_int : IntegrableOn h_s' (Ioc (0 : ℝ) M) volume :=
    integrable_finsetSum Finset.univ fun k _ ↦
      ((integrableOn_const (hs := by simp [Real.volume_Ioc])).indicator
        measurableSet_Ioc).const_mul (s k)
  have hftc : ∀ t ∈ Ioc (0 : ℝ) M, h_s M - h_s t = ∫ x in Ioc t M, h_s' x := by
    intro t ht; dsimp only [h_s, h_s']; rw [← Finset.sum_sub_distrib]
    rw [integral_finsetSum Finset.univ fun k _ ↦
      ((integrableOn_const (hs := by simp [Real.volume_Ioc])).indicator
        measurableSet_Ioc).const_mul (s k)]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [integral_const_mul, ← mul_sub, singleRamp_ftc k.val ht.2]
  have hibp := integral_mul_airyEval_mul_eq u u hM0 hhs'_int hftc
  rw [huM M le_rfl, mul_zero, mul_zero, zero_sub] at hibp
  simp_rw [← sq] at hibp
  have heq_int : ∫ x in Ioc (0 : ℝ) M, h_s' x * airyEval u x ^ 2 =
      ∫ x, h_s' x * airyEval u x ^ 2 ∂airyMeasure := by
    rw [airyMeasure_def,
      ← integral_indicator measurableSet_Ioc (f := fun x ↦ h_s' x * airyEval u x ^ 2),
      ← integral_indicator measurableSet_Ioi (f := fun x ↦ h_s' x * airyEval u x ^ 2)]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    by_cases hx0 : 0 < x
    · by_cases hxM : x ≤ M
      · rw [Set.indicator_of_mem (⟨hx0, hxM⟩ : x ∈ Ioc 0 M), Set.indicator_of_mem hx0]
      · rw [Set.indicator_of_notMem (fun h : x ∈ Ioc 0 M ↦ hxM h.2), Set.indicator_of_mem hx0,
          huM x (not_le.mp hxM).le, zero_pow two_ne_zero, mul_zero]
    · rw [Set.indicator_of_notMem (fun h : x ∈ Ioc 0 M ↦ hx0 h.1), Set.indicator_of_notMem hx0]
  rw [heq_int] at hibp
  have hpos_mul : -(2 * (Real.sqrt β)⁻¹) *
      ∫ x in Ioc (0 : ℝ) M,
        h_s x * (airyEval u x * airyDeriv u x + airyDeriv u x * airyEval u x) =
      2 * (Real.sqrt β)⁻¹ * ∫ x, h_s' x * airyEval u x ^ 2 ∂airyMeasure := by
    rw [hibp]; ring
  linarith [hdiff_form, hpos_mul]

private lemma exists_admissible_measure_ge_three_fourths :
    ∃ M₀ : ℕ, (3 / 4 : ℝ) ≤
      stdWienerInfinitePi.real {ω | IsAdmissibleNoise (airyWienerPath ω) ((M₀ + 1 : ℕ) : ℝ)} := by
  let A : ℕ → Set (ℕ → C(unitInterval, ℝ)) :=
    fun M ↦ {ω | IsAdmissibleNoise (airyWienerPath ω) (M : ℝ)}
  have hA_mono : Monotone A := fun m n hmn ω hω ↦ hω.mono (Nat.cast_le.mpr hmn)
  have hU : (⋃ M : ℕ, A M) = {ω | ∃ C : ℝ, IsAdmissibleNoise (airyWienerPath ω) C} := by
    ext ω; simp only [mem_iUnion, mem_ofPred_eq, A]
    exact ⟨fun ⟨M, hM⟩ ↦ ⟨M, hM⟩, fun ⟨C, hC⟩ ↦ let ⟨M, hM⟩ := exists_nat_ge C; ⟨M, hC.mono hM⟩⟩
  have hU_one : stdWienerInfinitePi (⋃ M : ℕ, A M) = 1 := by
    rw [hU]
    have hnull :
        stdWienerInfinitePi {ω | ∃ C : ℝ, IsAdmissibleNoise (airyWienerPath ω) C}ᶜ = 0 :=
      ae_iff.mp ae_admissible_airyWienerPath
    have hc := measure_compl measurableSet_admissible_airyWienerPath
      (measure_ne_top stdWienerInfinitePi _)
    rw [hnull, measure_univ] at hc
    exact le_antisymm prob_le_one (tsub_eq_zero_iff_le.mp hc.symm)
  have hlim : Tendsto (fun M : ℕ ↦ stdWienerInfinitePi (A M)) atTop (𝓝 1) := by
    rw [← hU_one]; exact tendsto_measure_iUnion_atTop hA_mono
  have hlim_real : Tendsto (fun M : ℕ ↦ stdWienerInfinitePi.real (A M)) atTop (𝓝 1) := by
    simp_rw [measureReal_def]
    simpa only [Function.comp_def, ENNReal.toReal_one] using
      (ENNReal.continuousAt_toReal ENNReal.one_ne_top).tendsto.comp hlim
  obtain ⟨M₀, hM₀⟩ := Metric.tendsto_atTop.mp hlim_real (1 / 4) (by norm_num)
  have := hM₀ (M₀ + 1) (Nat.le_succ M₀)
  rw [Real.dist_eq, abs_lt] at this
  exact ⟨M₀, by linarith⟩

private lemma symmetric_linear_comb_le_zero_measure_ge_half {N : ℕ} (s : Fin N → ℝ) :
    (1 / 2 : ℝ) ≤ stdWienerInfinitePi.real {ω | ∑ k : Fin N, s k * (ω k.val 1) ≤ 0} := by
  let S : (ℕ → C(unitInterval, ℝ)) → ℝ := fun ω ↦ ∑ k : Fin N, s k * (ω k.val 1)
  have hS_meas : Measurable S :=
    Finset.measurable_sum Finset.univ fun k _ ↦
      measurable_const.mul ((ContinuousMap.measurable_eval 1).comp (measurable_pi_apply k.val))
  have hind_k : iIndepFun (fun (k : Fin N) (ω : ℕ → C(unitInterval, ℝ)) ↦ ω k.val 1)
      stdWienerInfinitePi := by
    have hbase := (TauCeti.Probability.iIndepFun_eval_infinitePi
      fun _ : ℕ ↦ (stdWienerMeasure : Measure C(unitInterval, ℝ))).precomp
        (ι' := Fin N) Fin.val_injective
    rw [← stdWienerInfinitePi_def] at hbase
    exact hbase.comp (fun _ γ ↦ γ 1) fun _ ↦ ContinuousMap.measurable_eval 1
  have hlaw_k (k : Fin N) :
      HasLaw (fun ω : ℕ → C(unitInterval, ℝ) ↦ ω k.val 1) (gaussianReal 0 1)
        stdWienerInfinitePi := by
    refine ⟨(ContinuousMap.measurable_eval 1).comp (measurable_pi_apply k.val) |>.aemeasurable, ?_⟩
    rw [show (fun ω : ℕ → C(unitInterval, ℝ) ↦ ω k.val 1) =
        (fun γ : C(unitInterval, ℝ) ↦ γ 1) ∘ (fun ω ↦ ω k.val) from rfl,
      ← Measure.map_map (ContinuousMap.measurable_eval 1) (measurable_pi_apply k.val),
      stdWienerInfinitePi_def, (measurePreserving_eval_infinitePi _ k.val).map_eq]
    have h := map_eval_wienerMeasure 1 (1 : unitInterval)
    have hcoe : (1 : ℝ≥0) * ⟨((1 : unitInterval) : ℝ), (1 : unitInterval).property.1⟩ = 1 := by
      apply NNReal.coe_injective
      change (1 : ℝ) * ((1 : unitInterval) : ℝ) = 1
      rw [one_mul]; exact Set.Icc.coe_one
    rw [hcoe] at h; exact h
  have hpi_pos :
      HasLaw (fun (ω : ℕ → C(unitInterval, ℝ)) (k : Fin N) ↦ ω k.val 1)
        (Measure.pi fun _ : Fin N ↦ gaussianReal 0 1) stdWienerInfinitePi :=
    hind_k.hasLaw_pi hlaw_k
  have hlaw_neg_k (k : Fin N) :
      HasLaw (fun ω : ℕ → C(unitInterval, ℝ) ↦ -(ω k.val 1)) (gaussianReal 0 1)
        stdWienerInfinitePi := by
    have hf : Measurable (fun ω : ℕ → C(unitInterval, ℝ) ↦ ω k.val 1) :=
      (ContinuousMap.measurable_eval 1).comp (measurable_pi_apply k.val)
    refine ⟨hf.neg.aemeasurable, ?_⟩
    have hmul : (fun ω : ℕ → C(unitInterval, ℝ) ↦ -(ω k.val 1)) =
        (fun x : ℝ ↦ (-1 : ℝ) * x) ∘ (fun ω ↦ ω k.val 1) :=
      funext fun ω ↦ (neg_one_mul _).symm
    rw [hmul, ← Measure.map_map (measurable_const_mul (-1 : ℝ)) hf,
      (hlaw_k k).map_eq, gaussianReal_map_const_mul,
      show (-1 : ℝ) * 0 = 0 by ring,
      show NNReal.mk ((-1 : ℝ) ^ 2) (sq_nonneg _) * (1 : ℝ≥0) = 1 from
        NNReal.coe_injective (by norm_num)]
  have hpi_neg :
      HasLaw (fun (ω : ℕ → C(unitInterval, ℝ)) (k : Fin N) ↦ -(ω k.val 1))
        (Measure.pi fun _ : Fin N ↦ gaussianReal 0 1) stdWienerInfinitePi :=
    (hind_k.comp (fun _ x ↦ -x) fun _ ↦ measurable_neg).hasLaw_pi hlaw_neg_k
  let lin : (Fin N → ℝ) → ℝ := fun y ↦ ∑ k : Fin N, s k * y k
  have hlin_meas : Measurable lin :=
    Finset.measurable_sum Finset.univ fun k _ ↦ measurable_const.mul (measurable_pi_apply k)
  have hm_pos : Measurable (fun (ω : ℕ → C(unitInterval, ℝ)) (k : Fin N) ↦ ω k.val 1) :=
    measurable_pi_iff.mpr fun k ↦
      (ContinuousMap.measurable_eval 1).comp (measurable_pi_apply k.val)
  have hm_neg : Measurable (fun (ω : ℕ → C(unitInterval, ℝ)) (k : Fin N) ↦ -(ω k.val 1)) :=
    measurable_pi_iff.mpr fun k ↦
      ((ContinuousMap.measurable_eval 1).comp (measurable_pi_apply k.val)).neg
  have hS_eq : stdWienerInfinitePi.map S = stdWienerInfinitePi.map (-S) := by
    have h1 : S = lin ∘ fun ω k ↦ ω k.val 1 := rfl
    have h2 : (-S) = lin ∘ fun ω k ↦ -(ω k.val 1) := by
      ext ω; simp only [Pi.neg_apply, Function.comp_apply, lin, S, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    calc stdWienerInfinitePi.map S
        = stdWienerInfinitePi.map (lin ∘ fun ω k ↦ ω k.val 1) := by rw [h1]
      _ = (stdWienerInfinitePi.map fun ω k ↦ ω k.val 1).map lin :=
          (Measure.map_map hlin_meas hm_pos).symm
      _ = (stdWienerInfinitePi.map fun ω k ↦ -(ω k.val 1)).map lin := by
          rw [hpi_pos.map_eq, hpi_neg.map_eq]
      _ = stdWienerInfinitePi.map (lin ∘ fun ω k ↦ -(ω k.val 1)) :=
          Measure.map_map hlin_meas hm_neg
      _ = stdWienerInfinitePi.map (-S) := by rw [h2]
  have hAB_eq : stdWienerInfinitePi {ω | S ω ≤ 0} = stdWienerInfinitePi {ω | 0 ≤ S ω} := by
    have hB : {ω | 0 ≤ S ω} = (-S) ⁻¹' Iic 0 := by ext ω; simp
    rw [show {ω | S ω ≤ 0} = S ⁻¹' Iic 0 from rfl, hB,
      ← Measure.map_apply hS_meas measurableSet_Iic,
      ← Measure.map_apply hS_meas.neg measurableSet_Iic, hS_eq]
  have huniv : ({ω | S ω ≤ 0} ∪ {ω | 0 ≤ S ω}) = Set.univ := by
    ext ω; simp only [mem_union, mem_ofPred_eq, mem_univ, iff_true]; exact le_total (S ω) 0
  have hsum : (1 : ℝ) ≤ stdWienerInfinitePi.real {ω | S ω ≤ 0} +
      stdWienerInfinitePi.real {ω | 0 ≤ S ω} :=
    calc (1 : ℝ) = stdWienerInfinitePi.real Set.univ := by simp
      _ = stdWienerInfinitePi.real ({ω | S ω ≤ 0} ∪ {ω | 0 ≤ S ω}) := by rw [huniv]
      _ ≤ stdWienerInfinitePi.real {ω | S ω ≤ 0} + stdWienerInfinitePi.real {ω | 0 ≤ S ω} :=
          measureReal_union_le _ _
  have hreal_eq : stdWienerInfinitePi.real {ω | S ω ≤ 0} =
      stdWienerInfinitePi.real {ω | 0 ≤ S ω} := by simp only [measureReal_def, hAB_eq]
  linarith

private lemma twBetaLaw_Iio_lower_bound_of_eta {β η : ℝ} (hβ : 0 < β) (hη0 : 0 < η)
    (hη1 : η < 1 / 4) {M₀ : ℕ}
    (hM₀ : (3 / 4 : ℝ) ≤ stdWienerInfinitePi.real
      {ω | IsAdmissibleNoise (airyWienerPath ω) ((M₀ + 1 : ℕ) : ℝ)}) (a : ℝ) :
    let C₀ : ℝ := ((M₀ + 1 : ℕ) : ℝ)
    let K_const := η + 4 * C₀ ^ 2 / (β * η) + 64 * C₀ ^ 4 / (β ^ 2 * η)
    let A := a + K_const + 1
    let N := ⌈max A 0 / (1 - η)⌉₊
    let s : Fin N → ℝ := fun k ↦ (Real.sqrt β / 2) * max (A - (1 - η) * (k.val : ℝ)) 0
    (1 / 4 : ℝ) * Real.exp (-(1 / 2 : ℝ) * ∑ k : Fin N, s k ^ 2) ≤
      (twBetaLaw β).real (Iio (-a)) := by
  intro C₀ K_const A N s
  have h1mη : 0 < 1 - η := by linarith
  have hAN : A ≤ (1 - η) * (N : ℝ) := by
    calc A ≤ max A 0 := le_max_left A 0
      _ = (max A 0 / (1 - η)) * (1 - η) := by field_simp [h1mη.ne']
      _ ≤ (N : ℝ) * (1 - η) := mul_le_mul_of_nonneg_right (Nat.le_ceil _) h1mη.le
      _ = (1 - η) * (N : ℝ) := by ring
  let h_s : ℝ → ℝ := fun x ↦ ∑ k : Fin N, s k * singleRamp k.val x
  let h_s' : ℝ → ℝ := fun x ↦
    ∑ k : Fin N, s k * Set.indicator (Ioc (k.val : ℝ) ((k.val : ℝ) + 1)) (fun _ ↦ (1 : ℝ)) x
  have hs_nn (k : Fin N) : 0 ≤ s k := by positivity
  have hpot (x : ℝ) (hx : 0 < x) : A ≤ (1 - η) * x + 2 * (Real.sqrt β)⁻¹ * h_s' x := by
    have hhs'_nn : 0 ≤ h_s' x := Finset.sum_nonneg fun k _ ↦
      mul_nonneg (hs_nn k) (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
    by_cases hxN : (N : ℝ) < x
    · have := hAN.trans (mul_le_mul_of_nonneg_left hxN.le h1mη.le)
      linarith [show 0 ≤ 2 * (Real.sqrt β)⁻¹ * h_s' x by positivity]
    · have hceil_pos : 1 ≤ ⌈x⌉₊ := Nat.ceil_pos.mpr hx
      have hceil_le : ⌈x⌉₊ ≤ N := Nat.ceil_le.mpr (not_lt.mp hxN)
      let k₀ : Fin N := ⟨⌈x⌉₊ - 1, by omega⟩
      have hk₀_lt : (k₀.val : ℝ) < x := by
        by_cases hc : ⌈x⌉₊ = 1
        · simp [k₀, hc, hx]
        · exact Nat.lt_ceil.mp (by dsimp [k₀]; omega)
      have hk₀_le : x ≤ (k₀.val : ℝ) + 1 := by
        have h2 : ((k₀.val + 1 : ℕ) : ℝ) = (⌈x⌉₊ : ℝ) := by exact_mod_cast (by dsimp [k₀]; omega)
        push_cast at h2; exact h2 ▸ Nat.le_ceil x
      have hterm : s k₀ ≤ h_s' x := by
        have h1 := Finset.single_le_sum (f := fun k : Fin N ↦
            s k * Set.indicator (Ioc (k.val : ℝ) ((k.val : ℝ) + 1)) (fun _ ↦ (1 : ℝ)) x)
          (fun k _ ↦ mul_nonneg (hs_nn k) (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _))
          (Finset.mem_univ k₀)
        simpa [show x ∈ Ioc (k₀.val : ℝ) ((k₀.val : ℝ) + 1) from ⟨hk₀_lt, hk₀_le⟩] using h1
      have hmul_s : A - (1 - η) * (k₀.val : ℝ) ≤ 2 * (Real.sqrt β)⁻¹ * s k₀ := by
        have h2 : 2 * (Real.sqrt β)⁻¹ * s k₀ = max (A - (1 - η) * (k₀.val : ℝ)) 0 := by
          dsimp only [s]; field_simp [(Real.sqrt_pos.mpr hβ).ne']
        exact h2 ▸ le_max_left _ _
      linarith [mul_le_mul_of_nonneg_left hterm (by positivity : 0 ≤ 2 * (Real.sqrt β)⁻¹),
        mul_le_mul_of_nonneg_left hk₀_lt.le h1mη.le]
  let E₁ : Set (ℕ → C(unitInterval, ℝ)) := {ω | IsAdmissibleNoise (airyWienerPath ω) C₀}
  let E₂ : Set (ℕ → C(unitInterval, ℝ)) := {ω | ∑ k : Fin N, s k * (ω k.val 1) ≤ 0}
  let E : Set (ℕ → C(unitInterval, ℝ)) := E₁ ∩ E₂
  let T : Set (ℕ → C(unitInterval, ℝ)) := {ω | a < betaAiryPathEigenvalue β (airyWienerPath ω) 0}
  have hE₁_meas : MeasurableSet E₁ := measurableSet_isAdmissibleNoise_nat (M₀ + 1)
  have hE₂_meas : MeasurableSet E₂ := measurableSet_le (Finset.measurable_sum Finset.univ fun k _ ↦
    measurable_const.mul ((ContinuousMap.measurable_eval 1).comp (measurable_pi_apply k.val)))
    measurable_const
  have hT_meas : MeasurableSet T :=
    measurableSet_lt measurable_const (measurable_betaAiryPathEigenvalue_airyWienerPath β 0)
  have hE_meas : stdWienerInfinitePi.real E ≥ 1 / 4 := by
    have huniv : stdWienerInfinitePi.real Set.univ = 1 := by simp
    have hE₁_c : stdWienerInfinitePi.real E₁ᶜ ≤ 1 / 4 := by
      rw [measureReal_compl hE₁_meas]; linarith [hM₀]
    have hE₂_c : stdWienerInfinitePi.real E₂ᶜ ≤ 1 / 2 := by
      rw [measureReal_compl hE₂_meas]; linarith [symmetric_linear_comb_le_zero_measure_ge_half s]
    have hle : stdWienerInfinitePi.real Eᶜ ≤ 3 / 4 := by
      rw [Set.compl_inter E₁ E₂]
      exact (measureReal_union_le E₁ᶜ E₂ᶜ).trans (by linarith)
    rw [measureReal_compl (hE₁_meas.inter hE₂_meas)] at hle; linarith
  have hshift_mem : ∀ ω ∈ E, shiftFin s ω ∈ T := by
    intro ω ⟨hω_adm, _⟩
    change a < betaAiryPathEigenvalue β (airyWienerPath (shiftFin s ω)) 0
    rw [show airyWienerPath (shiftFin s ω) = fun x ↦ airyWienerPath ω x + h_s x from
      funext (airyWienerPath_shiftFin_eq s ω)]
    have hb' := hω_adm.add (isAdmissibleNoise_sum_singleRamp s)
    rw [betaAiryPathEigenvalue_of_admissible β hb' 0,
      betaAiryEigenvalue_zero_eq_csInf_compactSupport_norm_eq_one]
    obtain ⟨w₀, hw₀_c, hw₀_ne⟩ := nonempty_airyCompactSubspace_ne_zero
    have hw₀_pos : 0 < ‖airyFormInclusion w₀‖ := norm_airyFormInclusion_pos_iff.mpr hw₀_ne
    let u₀ : AiryFormSpace := (‖airyFormInclusion w₀‖)⁻¹ • w₀
    have hu₀_mem : u₀ ∈ {u : AiryFormSpace |
        u ∈ airyCompactSubspace ∧ ‖airyFormInclusion u‖ = 1} := by
      refine ⟨airyCompactSubspace.smul_mem _ hw₀_c, ?_⟩
      rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hw₀_pos),
        inv_mul_cancel₀ hw₀_pos.ne']
    have hinf_ge : a + 1 ≤
        sInf ((fun u : AiryFormSpace ↦ betaAiryForm β _ hb' u u) ''
          {u : AiryFormSpace | u ∈ airyCompactSubspace ∧ ‖airyFormInclusion u‖ = 1}) := by
      refine le_csInf ⟨_, u₀, hu₀_mem, rfl⟩ ?_
      rintro _ ⟨u, ⟨hu_c, hu_norm⟩, rfl⟩
      have hgard := le_betaAiryForm_of_garding_delta hβ hη0 (airyWienerPath ω) hω_adm u
      have hramps := betaAiryForm_add_ramps_eq β (airyWienerPath ω) hω_adm s u hu_c
      have hc_eq : betaAiryForm β (fun x ↦ airyWienerPath ω x + h_s x) hb' u u =
          betaAiryForm β (fun x ↦ airyWienerPath ω x + h_s x)
            (hω_adm.add (isAdmissibleNoise_sum_singleRamp s)) u u :=
        betaAiryForm_congr_C β _ _ _ u u
      dsimp only
      rw [hc_eq, hramps]
      have hint_j : Integrable (fun x ↦ airyEval u x ^ 2) airyMeasure :=
        (Lp.memLp (airyFormInclusion u)).integrable_sq.congr
          (by filter_upwards [airyFormInclusion_ae_eq u] with x hj; rw [hj])
      have hj_sq : ∫ x, airyEval u x ^ 2 ∂airyMeasure = 1 := by
        have h1 : ‖airyFormInclusion u‖ ^ 2 = ∫ x, airyEval u x ^ 2 ∂airyMeasure := by
          rw [← real_inner_self_eq_norm_sq, L2.inner_def]
          exact integral_congr_ae (by
            filter_upwards [airyFormInclusion_ae_eq u] with x hj
            rw [RCLike.inner_apply, conj_trivial, hj, sq])
        rw [← h1, hu_norm, one_pow]
      have hhs'_int : Integrable (fun x ↦ h_s' x * airyEval u x ^ 2) airyMeasure := by
        have hmeas_hs' : AEStronglyMeasurable h_s' airyMeasure :=
          (Finset.measurable_sum Finset.univ fun k _ ↦ measurable_const.mul
            (measurable_const.indicator measurableSet_Ioc)).aestronglyMeasurable
        have hbd_hs' (x : ℝ) : |h_s' x| ≤ ∑ k : Fin N, s k := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
          rw [abs_mul, abs_of_nonneg (hs_nn k)]
          by_cases hx : x ∈ Ioc (k.val : ℝ) ((k.val : ℝ) + 1) <;> simp [hx, hs_nn k]
        refine (hint_j.const_mul (∑ k : Fin N, s k)).mono'
          (hmeas_hs'.mul hint_j.aestronglyMeasurable) (Eventually.of_forall fun x ↦ ?_)
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg (airyEval u x))]
        exact mul_le_mul_of_nonneg_right (hbd_hs' x) (sq_nonneg _)
      have hint_x := integrable_mul_airyEval_sq u
      have hA_int : A = ∫ x, A * airyEval u x ^ 2 ∂airyMeasure := by
        rw [integral_const_mul, hj_sq, mul_one]
      have hcomb_int : A ≤
          (1 - η) * ∫ x, x * airyEval u x ^ 2 ∂airyMeasure +
            2 * (Real.sqrt β)⁻¹ * ∫ x, h_s' x * airyEval u x ^ 2 ∂airyMeasure := by
        rw [hA_int, ← integral_const_mul, ← integral_const_mul,
          ← integral_add (hint_x.const_mul (1 - η)) (hhs'_int.const_mul (2 * (Real.sqrt β)⁻¹))]
        refine integral_mono_ae (hint_j.const_mul A)
          ((hint_x.const_mul (1 - η)).add (hhs'_int.const_mul (2 * (Real.sqrt β)⁻¹))) ?_
        filter_upwards [ae_pos_airyMeasure] with x hx
        exact (mul_le_mul_of_nonneg_right (hpot x hx) (sq_nonneg (airyEval u x))).trans_eq
          (by ring)
      rw [hu_norm, one_pow, mul_one] at hgard
      dsimp only [A, K_const] at hcomb_int ⊢; linarith
    linarith
  have hshift_eq := lintegral_stdWienerInfinitePi_shiftFin s (F := T.indicator 1)
    (measurable_one.indicator hT_meas)
  have hT_eq_Iio : (twBetaLaw β).real (Iio (-a)) = stdWienerInfinitePi.real T := by
    rw [measureReal_def, measureReal_def, twBetaLaw_apply _ measurableSet_Iio]
    congr 2; ext ω; simp [T]
  let c_exp : ℝ := Real.exp (-(1 / 2 : ℝ) * ∑ k : Fin N, s k ^ 2)
  have h_enn : stdWienerInfinitePi E * ENNReal.ofReal c_exp ≤ stdWienerInfinitePi T :=
    calc stdWienerInfinitePi E * ENNReal.ofReal c_exp
        = ∫⁻ _ in E, ENNReal.ofReal c_exp ∂stdWienerInfinitePi := by
          rw [setLIntegral_const, mul_comm]
      _ ≤ ∫⁻ ω in E, T.indicator 1 (shiftFin s ω) *
            ENNReal.ofReal (Real.exp (-∑ k : Fin N, s k * (ω k.val 1) -
              (1 / 2 : ℝ) * ∑ k : Fin N, s k ^ 2)) ∂stdWienerInfinitePi := by
          have hm_exp : Measurable (fun ω : ℕ → C(unitInterval, ℝ) ↦
              Real.exp (-∑ k : Fin N, s k * (ω k.val 1) - (1 / 2 : ℝ) * ∑ k : Fin N, s k ^ 2)) :=
            ((Finset.measurable_sum Finset.univ fun k _ ↦ measurable_const.mul
              ((ContinuousMap.measurable_eval 1).comp
                (measurable_pi_apply k.val))).neg.sub measurable_const).exp
          refine setLIntegral_mono_ae
            (((measurable_one.indicator hT_meas).comp (measurable_shiftFin s)).mul
              (Measurable.ennreal_ofReal hm_exp)).aemeasurable
            (Eventually.of_forall fun ω hω ↦ ?_)
          rw [Set.indicator_of_mem (hshift_mem ω hω), Pi.one_apply, one_mul]
          have hS : ∑ k : Fin N, s k * (ω k.val 1) ≤ 0 := hω.2
          exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by linarith))
      _ ≤ ∫⁻ ω, T.indicator 1 (shiftFin s ω) *
            ENNReal.ofReal (Real.exp (-∑ k : Fin N, s k * (ω k.val 1) -
              (1 / 2 : ℝ) * ∑ k : Fin N, s k ^ 2)) ∂stdWienerInfinitePi :=
          setLIntegral_le_lintegral _ _
      _ = stdWienerInfinitePi T := by rw [← hshift_eq, lintegral_indicator_one hT_meas]
  have h_real := ENNReal.toReal_mono (measure_ne_top stdWienerInfinitePi T) h_enn
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_nonneg _), ← measureReal_def,
    ← measureReal_def, ← hT_eq_Iio] at h_real
  exact (mul_le_mul_of_nonneg_right hE_meas (Real.exp_nonneg _)).trans h_real

/-- Strict positivity of every non-empty left tail `(twBetaLaw β).real (Iio a)` for `β > 0`. -/
theorem twBetaLaw_Iio_pos {β : ℝ} (hβ : 0 < β) (a : ℝ) :
    0 < (twBetaLaw β).real (Iio a) := by
  obtain ⟨M₀, hM₀⟩ := exists_admissible_measure_ge_three_fourths
  have hbd := twBetaLaw_Iio_lower_bound_of_eta hβ (by norm_num : (0 : ℝ) < 1 / 8)
    (by norm_num : (1 / 8 : ℝ) < 1 / 4) hM₀ (-a)
  rw [neg_neg] at hbd
  exact lt_of_lt_of_le (by positivity) hbd

private lemma sum_max_sub_sq_le (A m : ℝ) (hm : 0 < m) (N : ℕ) :
    ∑ k : Fin N, (max (A - m * (k.val : ℝ)) 0) ^ 2 ≤
      (max A 0) ^ 3 / (3 * m) + (max A 0) ^ 2 := by
  rcases le_or_gt A 0 with hA0 | hA0
  · have hzero : ∑ k : Fin N, (max (A - m * (k.val : ℝ)) 0) ^ 2 = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by
        rw [max_eq_right (by linarith [mul_nonneg hm.le (Nat.cast_nonneg k.val)]), sq_eq_zero_iff]
    rw [hzero, max_eq_right hA0]; norm_num
  · rw [max_eq_left hA0.le]
    let K : ℕ := ⌊A / m⌋₊
    have hKm : (K : ℝ) * m ≤ A := (le_div_iff₀ hm).mp (Nat.floor_le (div_nonneg hA0.le hm.le))
    have hK1m : A < ((K + 1 : ℕ) : ℝ) * m := (div_lt_iff₀ hm).mp (by
      dsimp only [K]; push_cast; exact Nat.lt_floor_add_one (A / m))
    let f : ℕ → ℝ := fun k ↦ (max (A - m * (k : ℝ)) 0) ^ 2
    have hf_zero : ∀ k, K < k → f k = 0 := fun k hk ↦ by
      have hkle : ((K + 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have hlt : A < m * (k : ℝ) := hK1m.trans_le (by nlinarith [hm.le, hkle])
      dsimp only [f]; rw [max_eq_right (sub_nonpos.mpr hlt.le)]; norm_num
    have hsum_le_K : ∑ k : Fin N, f k.val ≤ ∑ k ∈ Finset.range (K + 1), f k := by
      rw [Fin.sum_univ_eq_sum_range f N]
      rcases le_or_gt N (K + 1) with hNK | hKN
      · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hNK)
          fun _ _ _ ↦ sq_nonneg _
      · have htail : ∑ k ∈ Finset.Ico (K + 1) N, f k = 0 :=
          Finset.sum_eq_zero fun k hk ↦ hf_zero k (Nat.lt_of_succ_le (Finset.mem_Ico.mp hk).1)
        linarith [Finset.sum_range_add_sum_Ico f hKN.le]
    have hsum_tail : ∑ j ∈ Finset.range K, f (j + 1) ≤ A ^ 3 / (3 * m) := by
      have hterm (j : ℕ) (hj : j ∈ Finset.range K) :
          3 * m * f (j + 1) ≤ (A - m * (j : ℝ)) ^ 3 - (A - m * ((j + 1 : ℕ) : ℝ)) ^ 3 := by
        have hj1m : m * ((j + 1 : ℕ) : ℝ) ≤ A := by
          have : ((j + 1 : ℕ) : ℝ) ≤ (K : ℝ) := by exact_mod_cast (Finset.mem_range.mp hj)
          nlinarith [hKm]
        have hu : 0 ≤ A - m * ((j + 1 : ℕ) : ℝ) := sub_nonneg.mpr hj1m
        rw [show f (j + 1) = (A - m * ((j + 1 : ℕ) : ℝ)) ^ 2 by
          dsimp only [f]; rw [max_eq_left hu],
          show A - m * (j : ℝ) = (A - m * ((j + 1 : ℕ) : ℝ)) + m by push_cast; ring]
        nlinarith [sq_nonneg m, mul_nonneg hm.le hu]
      have hsum_step : 3 * m * ∑ j ∈ Finset.range K, f (j + 1) ≤
          A ^ 3 - (A - m * (K : ℝ)) ^ 3 := by
        rw [Finset.mul_sum]
        refine (Finset.sum_le_sum hterm).trans_eq ?_
        simpa using Finset.sum_range_sub' (fun k : ℕ ↦ (A - m * (k : ℝ)) ^ 3) K
      have hAK_nn : 0 ≤ (A - m * (K : ℝ)) ^ 3 := pow_nonneg (by linarith) 3
      exact (le_div_iff₀ (by positivity)).mpr (by linarith)
    calc ∑ k : Fin N, (max (A - m * (k.val : ℝ)) 0) ^ 2
        ≤ ∑ k ∈ Finset.range (K + 1), f k := hsum_le_K
      _ = (∑ j ∈ Finset.range K, f (j + 1)) + A ^ 2 := by
          rw [Finset.sum_range_succ', show f 0 = A ^ 2 by simp [f, hA0.le]]
      _ ≤ A ^ 3 / (3 * m) + A ^ 2 := by linarith

/-- **Asymptotic left-tail lower bound**: for every `β > 0` and `ε > 0`, eventually as `a → ∞`,
`-(1 / 24) * β - ε ≤ a⁻³ log TW_β((-∞, -a))`. -/
theorem eventually_le_inv_pow_three_mul_log_twBetaLaw_Iio {β : ℝ} (hβ : 0 < β)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ a : ℝ in atTop,
      -((1 / 24 : ℝ) * β) - ε ≤ (a ^ 3)⁻¹ * Real.log ((twBetaLaw β).real (Iio (-a))) := by
  let η : ℝ := min (1 / 8 : ℝ) (3 * ε / (β + 1))
  have hη0 : 0 < η := lt_min (by norm_num) (by positivity)
  have hη1 : η < 1 / 4 := (min_le_left _ _).trans_lt (by norm_num)
  have h1mη_ge : 1 / 2 ≤ 1 - η := by linarith [min_le_left (1 / 8 : ℝ) (3 * ε / (β + 1))]
  have h1mη_pos : 0 < 1 - η := by linarith
  have hη_eps : η ≤ 3 * ε / (β + 1) := min_le_right _ _
  let c₁ : ℝ := (1 / 24 : ℝ) * β / (1 - η)
  have hc₁_lt : c₁ < (1 / 24 : ℝ) * β + ε / 2 := by
    have hdiff : c₁ - (1 / 24 : ℝ) * β = (1 / 24 : ℝ) * β * η / (1 - η) := by
      dsimp only [c₁]; field_simp [h1mη_pos.ne']; ring
    have hbd : (1 / 24 : ℝ) * β * η / (1 - η) ≤ (1 / 12 : ℝ) * β * η :=
      (div_le_iff₀ h1mη_pos).mpr (by nlinarith [h1mη_ge, mul_nonneg hβ.le hη0.le])
    have hbd2 : (1 / 12 : ℝ) * β * η ≤ (1 / 4 : ℝ) * (β / (β + 1)) * ε := by
      calc (1 / 12 : ℝ) * β * η ≤ (1 / 12 : ℝ) * β * (3 * ε / (β + 1)) :=
            mul_le_mul_of_nonneg_left hη_eps (by positivity)
        _ = (1 / 4 : ℝ) * (β / (β + 1)) * ε := by ring
    have hβ_lt : β / (β + 1) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    nlinarith
  obtain ⟨M₀, hM₀⟩ := exists_admissible_measure_ge_three_fourths
  let C₀ : ℝ := ((M₀ + 1 : ℕ) : ℝ)
  let K_const : ℝ := η + 4 * C₀ ^ 2 / (β * η) + 64 * C₀ ^ 4 / (β ^ 2 * η)
  let g : ℝ → ℝ := fun a ↦
    (a ^ 3)⁻¹ * Real.log (1 / 4 : ℝ) - c₁ * ((a + K_const + 1) / a) ^ 3 -
      (β / 8 : ℝ) * ((a + K_const + 1) ^ 2 / a ^ 3)
  have hratio : Tendsto (fun a : ℝ ↦ (a + K_const + 1) / a) atTop (𝓝 1) := by
    have h1 : Tendsto (fun a : ℝ ↦ 1 + (K_const + 1) * a⁻¹) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.add ((tendsto_const_nhds (x := K_const + 1)).mul
        tendsto_inv_atTop_zero)
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with a ha
    field_simp [ha.ne']; ring
  have hsq_div : Tendsto (fun a : ℝ ↦ (a + K_const + 1) ^ 2 / a ^ 3) atTop (𝓝 0) := by
    have h1 : Tendsto (fun a : ℝ ↦ ((a + K_const + 1) / a) ^ 2 * a⁻¹) atTop (𝓝 0) := by
      simpa using (hratio.pow 2).mul tendsto_inv_atTop_zero
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with a ha
    field_simp [ha.ne']
  have hinv3 : Tendsto (fun a : ℝ ↦ (a ^ 3)⁻¹ * Real.log (1 / 4 : ℝ)) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.pow 3).mul_const (Real.log (1 / 4 : ℝ))
  have hg_tend : Tendsto g atTop (𝓝 (-c₁)) := by
    simpa [g] using (hinv3.sub ((tendsto_const_nhds (x := c₁)).mul (hratio.pow 3))).sub
      ((tendsto_const_nhds (x := (β / 8 : ℝ))).mul hsq_div)
  filter_upwards [hg_tend.eventually (Ioi_mem_nhds
    (show -((1 / 24 : ℝ) * β) - ε < -c₁ by linarith)), eventually_gt_atTop (0 : ℝ)] with a hga ha
  have hbd := twBetaLaw_Iio_lower_bound_of_eta hβ hη0 hη1 hM₀ a
  dsimp only at hbd
  let A : ℝ := a + K_const + 1
  let N : ℕ := ⌈max A 0 / (1 - η)⌉₊
  let s : Fin N → ℝ := fun k ↦ (Real.sqrt β / 2) * max (A - (1 - η) * (k.val : ℝ)) 0
  have hA_pos : 0 < A := by dsimp [A, K_const]; positivity
  have hsum_s : (1 / 2 : ℝ) * ∑ k : Fin N, s k ^ 2 ≤ c₁ * A ^ 3 + (β / 8 : ℝ) * A ^ 2 := by
    have hsq : ∑ k : Fin N, s k ^ 2 =
        (β / 4 : ℝ) * ∑ k : Fin N, (max (A - (1 - η) * (k.val : ℝ)) 0) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      dsimp only [s]; rw [mul_pow, div_pow, Real.sq_sqrt hβ.le]; ring
    have hmax_bd := sum_max_sub_sq_le A (1 - η) h1mη_pos N
    rw [max_eq_left hA_pos.le] at hmax_bd
    have h1 : (1 / 2 : ℝ) * ∑ k : Fin N, s k ^ 2 ≤
        (β / 8 : ℝ) * (A ^ 3 / (3 * (1 - η)) + A ^ 2) := by rw [hsq]; nlinarith [hβ.le]
    refine h1.trans_eq ?_
    dsimp only [c₁]
    have h3 : (3 : ℝ) - η * 3 ≠ 0 := by linarith
    field_simp [h1mη_pos.ne', h3]; ring
  have hexp_le : (1 / 4 : ℝ) * Real.exp (-(c₁ * A ^ 3 + (β / 8 : ℝ) * A ^ 2)) ≤
      (twBetaLaw β).real (Iio (-a)) :=
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by norm_num)).trans hbd
  have hlog_le : Real.log (1 / 4 : ℝ) - (c₁ * A ^ 3 + (β / 8 : ℝ) * A ^ 2) ≤
      Real.log ((twBetaLaw β).real (Iio (-a))) := by
    have h1 := Real.log_le_log (mul_pos (by norm_num) (Real.exp_pos _)) hexp_le
    rw [Real.log_mul (by norm_num) (Real.exp_ne_zero _), Real.log_exp] at h1; linarith
  have hdiv := mul_le_mul_of_nonneg_left hlog_le (inv_pos.mpr (pow_pos ha 3)).le
  rw [show (a ^ 3)⁻¹ * (Real.log (1 / 4 : ℝ) - (c₁ * A ^ 3 + (β / 8 : ℝ) * A ^ 2)) = g a by
    dsimp only [g, A]; field_simp [ha.ne']; ring] at hdiv
  exact hga.le.trans hdiv

end ProbabilityTheory
