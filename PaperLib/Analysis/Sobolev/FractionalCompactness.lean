/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Sobolev.FractionalDirichlet
public import Mathlib.MeasureTheory.Function.LpSpace.Basic

import Mathlib.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.Lp.FrechetKolmogorov
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Integral.Exp.Decay
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Fractional Translation Continuity and Rellich–Kondrachov Precompactness

For a nontrivial finite-dimensional real normed space `E` (`d = Module.finrank ℝ E`) with Borel
`σ`-algebra and additive Haar measure `ν`, and `α ∈ (0, 2)`, this module establishes:
1. `integral_sub_translate_sq_le_fractionalDirichletForm`:
   `∫ (f(x + h) - f(x))² dν ≤ C_{d,α}(ν) ‖h‖^α D(f, f)` for `f ∈ MemFractionalDirichletDomain ν α`.
2. `totallyBounded_lp_two_of_fractionalDirichlet_bounded_support` and sharpness witness
   `not_totallyBounded_lp_two_translates_radialCutoff` in `Lp ℝ 2 ν`.
3. `exists_finset_weightedL1_cover_of_fractionalDirichlet`: finite `δ`-nets in weighted
   `L¹(e^{-‖x‖} W(x)⁻¹ dν)` inside every `M`-sublevel of `∫ f² dμ + D(f, f)`.

## Main declarations

* `MeasureTheory.integral_sub_translate_sq_le_fractionalDirichletForm`
* `MeasureTheory.totallyBounded_lp_two_of_fractionalDirichlet_bounded_support`
* `MeasureTheory.not_totallyBounded_lp_two_translates_radialCutoff`
* `MeasureTheory.exists_finset_weightedL1_cover_of_fractionalDirichlet`
-/

public section
noncomputable section
open Bornology Filter Metric Set
open scoped ENNReal Topology

namespace MeasureTheory

section Helpers
private lemma eLpNorm_two_le_of_integrable_sq {E : Type*} [MeasurableSpace E] {ν : Measure E}
    {g : E → ℝ} {C : ℝ} (hg_meas : AEStronglyMeasurable g ν)
    (hg_int : Integrable (fun x ↦ g x ^ 2) ν) (hle : ∫ x, g x ^ 2 ∂ν ≤ C) :
    eLpNorm g 2 ν ≤ ENNReal.ofReal (Real.sqrt C) := by
  have hg_lp : MemLp g 2 ν := (memLp_two_iff_integrable_sq hg_meas).mpr hg_int
  have hnorm_sq : ‖hg_lp.toLp g‖ ^ 2 ≤ C := by
    rw [MemLp.norm_toLp_sq]; simpa only [Real.norm_eq_abs, sq_abs] using hle
  have hnorm : ‖hg_lp.toLp g‖ ≤ Real.sqrt C :=
    (Real.sqrt_sq (norm_nonneg _)).symm.trans_le (Real.sqrt_le_sqrt hnorm_sq)
  rw [Lp.norm_toLp] at hnorm
  exact (ENNReal.ofReal_toReal hg_lp.eLpNorm_ne_top).symm.trans_le (ENNReal.ofReal_le_ofReal hnorm)

private lemma integral_withDensity_inv_eq {E : Type*} [MeasurableSpace E] {ν : Measure E}
    {W : E → ℝ} (hWm : AEMeasurable W ν) (hW1 : ∀ x, 1 ≤ W x) (g : E → ℝ) :
    ∫ x, g x ∂(ν.withDensity fun x ↦ ENNReal.ofReal (W x)⁻¹) = ∫ x, (W x)⁻¹ * g x ∂ν := by
  have hf_ae : AEMeasurable (fun x ↦ ENNReal.ofReal (W x)⁻¹) ν :=
    AEMeasurable.ennreal_ofReal (by fun_prop)
  rw [integral_withDensity_eq_integral_toReal_smul₀ hf_ae
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  exact integral_congr_ae (ae_of_all _ fun x ↦ by
    dsimp only
    rw [ENNReal.toReal_ofReal (inv_nonneg.mpr (zero_le_one.trans (hW1 x))), smul_eq_mul])

private lemma integrable_withDensity_inv_iff {E : Type*} [MeasurableSpace E] {ν : Measure E}
    {W : E → ℝ} (hWm : AEMeasurable W ν) (hW1 : ∀ x, 1 ≤ W x) {g : E → ℝ} :
    Integrable g (ν.withDensity fun x ↦ ENNReal.ofReal (W x)⁻¹) ↔
      Integrable (fun x ↦ (W x)⁻¹ * g x) ν := by
  have hf_ae : AEMeasurable (fun x ↦ ENNReal.ofReal (W x)⁻¹) ν :=
    AEMeasurable.ennreal_ofReal (by fun_prop)
  rw [integrable_withDensity_iff_integrable_smul₀' hf_ae
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  exact integrable_congr (ae_of_all _ fun x ↦ by
    dsimp only
    rw [ENNReal.toReal_ofReal (inv_nonneg.mpr (zero_le_one.trans (hW1 x))), smul_eq_mul])

private lemma setIntegral_mul_le_l2_norm_sq {E : Type*} [MeasurableSpace E] {μ : Measure E}
    {S : Set E} (hS : MeasurableSet S) {u v : E → ℝ} (hu : MemLp u 2 μ) (hv : MemLp v 2 μ) :
    ∫ x in S, |u x| * |v x| ∂μ ≤
      Real.sqrt (∫ x in S, u x ^ 2 ∂μ) * Real.sqrt (∫ x in S, v x ^ 2 ∂μ) := by
  have hu2 : MemLp u (ENNReal.ofReal 2) (μ.restrict S) := by simpa using hu.restrict S
  have hv2 : MemLp v (ENNReal.ofReal 2) (μ.restrict S) := by simpa using hv.restrict S
  have hcs := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two hu2 hv2
  have hlhs : ∫ x in S, |u x| * |v x| ∂μ = ∫ x in S, ‖u x‖ * ‖v x‖ ∂μ :=
    setIntegral_congr_fun hS fun x _ ↦ by rw [Real.norm_eq_abs, Real.norm_eq_abs]
  have hrpow : ∀ w : E → ℝ, (∫ x in S, ‖w x‖ ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) =
      Real.sqrt (∫ x in S, w x ^ 2 ∂μ) := fun w ↦ by
    rw [Real.sqrt_eq_rpow]; congr 1
    exact setIntegral_congr_fun hS fun x _ ↦ by rw [Real.rpow_two, Real.norm_eq_abs, sq_abs]
  rwa [hlhs, ← hrpow u, ← hrpow v]

private lemma integrableOn_sq_ball_of_memLp_inv_weight {E : Type*} [SeminormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] {ν : Measure E} {W f : E → ℝ} {r : ℝ}
    (hWm : AEMeasurable W ν) (hW1 : ∀ x, 1 ≤ W x) (hbdd : BddAbove (W '' closedBall 0 r))
    (hf_meas : AEStronglyMeasurable f ν)
    (hf_lp : MemLp f 2 (ν.withDensity fun x ↦ ENNReal.ofReal (W x)⁻¹)) :
    IntegrableOn (fun x ↦ f x ^ 2) (ball 0 r) ν ∧
      ∫ x in ball 0 r, f x ^ 2 ∂ν ≤ max 1 (sSup (W '' closedBall 0 r)) *
        ∫ x, f x ^ 2 ∂(ν.withDensity fun x ↦ ENNReal.ofReal (W x)⁻¹) := by
  have hsq_ν := (integrable_withDensity_inv_iff hWm hW1).mp hf_lp.integrable_sq
  set K : ℝ := max 1 (sSup (W '' closedBall 0 r))
  have hK0 : 0 ≤ K := zero_le_one.trans (le_max_left 1 _)
  have hpt : ∀ x ∈ ball (0 : E) r, f x ^ 2 ≤ K * ((W x)⁻¹ * f x ^ 2) := fun x hx ↦ by
    have hWpos : 0 < W x := zero_lt_one.trans_le (hW1 x)
    have hWx : W x ≤ K :=
      (le_csSup hbdd ⟨x, ball_subset_closedBall hx, rfl⟩).trans (le_max_right 1 _)
    calc f x ^ 2 = W x * ((W x)⁻¹ * f x ^ 2) := by field_simp [hWpos.ne']
      _ ≤ K * ((W x)⁻¹ * f x ^ 2) :=
          mul_le_mul_of_nonneg_right hWx (mul_nonneg (inv_nonneg.mpr hWpos.le) (sq_nonneg _))
  have hint_ball : IntegrableOn (fun x ↦ f x ^ 2) (ball 0 r) ν :=
    (hsq_ν.integrableOn.const_mul K).mono' (hf_meas.pow 2).restrict
      ((ae_restrict_mem measurableSet_ball).mono fun x hx ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpt x hx)
  refine ⟨hint_ball, (setIntegral_mono_on hint_ball (hsq_ν.integrableOn.const_mul K)
    measurableSet_ball hpt).trans ((setIntegral_le_integral (hsq_ν.const_mul K) (ae_of_all _
      fun x ↦ mul_nonneg hK0 (mul_nonneg (inv_nonneg.mpr (zero_le_one.trans (hW1 x)))
        (sq_nonneg _)))).trans_eq ?_)⟩
  rw [integral_const_mul, integral_withDensity_inv_eq hWm hW1]

private lemma shear_measurePreserving {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (ν : Measure E)
    [ν.IsAddHaarMeasure] :
    let e1 : E × E ≃ᵐ E × E :=
      { toFun := fun w ↦ (w.1, w.1 + w.2), invFun := fun w ↦ (w.1, w.2 - w.1),
        left_inv := fun ⟨x, z⟩ ↦ by simp, right_inv := fun ⟨x, y⟩ ↦ by simp,
        measurable_toFun := measurable_fst.prodMk (measurable_fst.add measurable_snd),
        measurable_invFun := measurable_fst.prodMk (measurable_snd.sub measurable_fst) }
    MeasurePreserving e1 (ν.prod ν) (ν.prod ν) := by
  intro e1; refine ⟨e1.measurable, (Measure.prod_eq fun s t hs ht ↦ ?_).symm⟩
  rw [Measure.map_apply e1.measurable (hs.prod ht), Measure.prod_apply (e1.measurable (hs.prod ht))]
  have hsec : ∀ x : E, ν (Prod.mk x ⁻¹' (e1 ⁻¹' (s ×ˢ t))) = s.indicator (fun _ ↦ ν t) x :=
    fun x ↦ by
      by_cases hx : x ∈ s
      · rw [indicator_of_mem hx, show Prod.mk x ⁻¹' (e1 ⁻¹' (s ×ˢ t)) = (x + ·) ⁻¹' t by
          ext z; simp [e1, hx], measure_preimage_add ν x t]
      · rw [indicator_of_notMem hx, show Prod.mk x ⁻¹' (e1 ⁻¹' (s ×ˢ t)) = ∅ by
          ext z; simp [e1, hx], measure_empty]
  simp_rw [hsec, lintegral_indicator hs, setLIntegral_const, mul_comm]
end Helpers

section Compactness
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Nontrivial E] {ν : Measure E} [ν.IsAddHaarMeasure]

/-- **Fractional `L²` translation-modulus estimate** (Gagliardo–Besov increment bound): for
`0 < α < 2`, `f ∈ MemFractionalDirichletDomain ν α`, and `h : E`, `x ↦ (f (x + h) - f x) ^ 2` is
integrable and bounded by `C * ‖h‖ ^ α * D(f, f)`. -/
theorem integral_sub_translate_sq_le_fractionalDirichletForm
    {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) {f : E → ℝ} (hf : MemFractionalDirichletDomain ν α f)
    (h : E) :
    let d : ℕ := Module.finrank ℝ E
    let C : ℝ := 8 * (3 : ℝ) ^ ((d : ℝ) + α) /
      ((2 : ℝ) ^ d * ν.real (ball (0 : E) 1) * fractionalKernelConst d α)
    Integrable (fun x ↦ (f (x + h) - f x) ^ 2) ν ∧
      ∫ x, (f (x + h) - f x) ^ 2 ∂ν ≤ C * ‖h‖ ^ α * fractionalDirichletForm ν α f f := by
  intro d C; rcases eq_or_ne h 0 with rfl | hh
  · simp [Real.zero_rpow hα0.ne']
  have hh0 : 0 < ‖h‖ := norm_pos_iff.mpr hh
  have hc0 := fractionalKernelConst_pos d hα0 hα2
  have hω : 0 < ν.real (ball (0 : E) 1) :=
    ENNReal.toReal_pos (measure_ball_pos ν 0 one_pos).ne' measure_ball_lt_top.ne
  let B : Set E := ball (0 : E) (2 * ‖h‖)
  have hB_pos : 0 < ν.real B := by rw [ν.addHaar_real_ball_of_pos 0 (by positivity)]; positivity
  have hB_eq : ν.real B = (2 : ℝ) ^ d * ‖h‖ ^ d * ν.real (ball (0 : E) 1) := by
    rw [ν.addHaar_real_ball_of_pos 0 (by positivity), mul_pow]
  let Φ : E × E → ℝ := fun z ↦ (f z.1 - f z.2) ^ 2 / ‖z.1 - z.2‖ ^ ((d : ℝ) + α)
  let e1 : E × E ≃ᵐ E × E :=
    { toFun := fun w ↦ (w.1, w.1 + w.2), invFun := fun w ↦ (w.1, w.2 - w.1),
      left_inv := fun ⟨x, z⟩ ↦ by simp, right_inv := fun ⟨x, y⟩ ↦ by simp,
      measurable_toFun := measurable_fst.prodMk (measurable_fst.add measurable_snd),
      measurable_invFun := measurable_fst.prodMk (measurable_snd.sub measurable_fst) }
  have hmp1 : MeasurePreserving e1 (ν.prod ν) (ν.prod ν) := shear_measurePreserving ν
  let e2 : E × E ≃ᵐ E × E :=
    e1.trans ((MeasurableEquiv.addRight h).prodCongr (MeasurableEquiv.refl E))
  have hmp2 : MeasurePreserving e2 (ν.prod ν) (ν.prod ν) :=
    ((measurePreserving_add_right ν h).prod (MeasurePreserving.id ν)).comp hmp1
  have hint1 : Integrable (Φ ∘ e1) (ν.prod ν) :=
    (hmp1.integrable_comp_emb e1.measurableEmbedding).mpr hf.integrable_energy
  have hint2 : Integrable (Φ ∘ e2) (ν.prod ν) :=
    (hmp2.integrable_comp_emb e2.measurableEmbedding).mpr hf.integrable_energy
  let R : ℝ := 2 * (3 * ‖h‖) ^ ((d : ℝ) + α); have hR0 : 0 < R := by positivity
  have hdom : ∀ᵐ w : E × E ∂(ν.prod (ν.restrict B)),
      (f (w.1 + h) - f w.1) ^ 2 ≤ R * ((Φ ∘ e2) w + (Φ ∘ e1) w) := by
    have hm : MeasurableSet {w : E × E | w.2 ∈ B ∧ w.2 ≠ 0 ∧ w.2 ≠ h} :=
      (measurableSet_ball.inter ((measurableSet_singleton (0 : E)).compl.inter
        (measurableSet_singleton h).compl)).preimage measurable_snd
    filter_upwards [(Measure.ae_prod_iff_ae_ae hm).mpr (ae_of_all _ fun _ ↦ by
      filter_upwards [ae_restrict_mem measurableSet_ball,
        ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton (μ := ν) (0 : E))),
        ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton (μ := ν) h))] with z h1 h2 h3
      exact ⟨h1, h2, h3⟩)] with ⟨x, z⟩ ⟨hzB, hz0, hzh⟩
    rw [mem_ball_zero_iff] at hzB
    have hnorm1 : 0 < ‖x - (x + z)‖ := by simpa [sub_add_cancel_left] using norm_pos_iff.mpr hz0
    have hnorm2 : 0 < ‖(x + h) - (x + z)‖ := by
      rw [add_sub_add_left_eq_sub]; exact norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hzh))
    have h1 : (f x - f (x + z)) ^ 2 ≤ (3 * ‖h‖) ^ ((d : ℝ) + α) * (Φ ∘ e1) (x, z) := by
      dsimp only [Function.comp_apply, e1, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk, Φ]
      rw [mul_div_assoc', le_div_iff₀ (Real.rpow_pos_of_pos hnorm1 _), mul_comm ((3 * ‖h‖) ^ _)]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hnorm1.le
        (by rw [sub_add_cancel_left, norm_neg]; linarith) (by positivity)) (sq_nonneg _)
    have h2 : (f (x + h) - f (x + z)) ^ 2 ≤ (3 * ‖h‖) ^ ((d : ℝ) + α) * (Φ ∘ e2) (x, z) := by
      change (f (x + h) - f (x + z)) ^ 2 ≤ (3 * ‖h‖) ^ ((d : ℝ) + α) * Φ (x + h, x + z)
      dsimp only [Φ]
      rw [mul_div_assoc', le_div_iff₀ (Real.rpow_pos_of_pos hnorm2 _), mul_comm ((3 * ‖h‖) ^ _)]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hnorm2.le
        (by rw [add_sub_add_left_eq_sub]; exact (norm_sub_le h z).trans (by linarith))
        (by positivity)) (sq_nonneg _)
    have hsq : (f (x + h) - f x) ^ 2 ≤ 2 * (f (x + h) - f (x + z)) ^ 2 +
        2 * (f x - f (x + z)) ^ 2 := by
      nlinarith [sq_nonneg ((f (x + h) - f (x + z)) + (f x - f (x + z)))]
    simp only [R]; linarith
  have hmeas_shift : AEStronglyMeasurable (fun x : E ↦ (f (x + h) - f x) ^ 2) ν :=
    ((hf.aestronglyMeasurable.comp_quasiMeasurePreserving
      (measurePreserving_add_right ν h).quasiMeasurePreserving).sub hf.aestronglyMeasurable).pow 2
  have hprod_rhs_int : Integrable (fun w : E × E ↦ R * ((Φ ∘ e2) w + (Φ ∘ e1) w))
      (ν.prod (ν.restrict B)) :=
    ((hint2.add hint1).const_mul R).mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self)
  have hprod_lhs_int : Integrable (fun w : E × E ↦ (f (w.1 + h) - f w.1) ^ 2)
      (ν.prod (ν.restrict B)) :=
    hprod_rhs_int.mono' hmeas_shift.comp_fst
      (hdom.mono fun w hw ↦ by rwa [Real.norm_of_nonneg (sq_nonneg _)])
  have hshift_int : Integrable (fun x : E ↦ (f (x + h) - f x) ^ 2) ν := by
    have : NeZero (ν.restrict B) := ⟨fun h0 ↦ (measure_ball_pos ν (0 : E)
      (by positivity : 0 < 2 * ‖h‖)).ne' (by
      simpa [Measure.restrict_apply_univ, B] using congrArg (fun μ : Measure E ↦ μ Set.univ) h0)⟩
    exact hprod_lhs_int.prod_left_ae.exists.choose_spec
  refine ⟨hshift_int, ?_⟩
  have hle_prod : ν.real B * ∫ x, (f (x + h) - f x) ^ 2 ∂ν ≤ R * (2 * ∫ w, Φ w ∂(ν.prod ν)) :=
    calc ν.real B * ∫ x, (f (x + h) - f x) ^ 2 ∂ν
        = ∫ w : E × E, (f (w.1 + h) - f w.1) ^ 2 ∂(ν.prod (ν.restrict B)) := by
          rw [integral_prod _ hprod_lhs_int]
          simp_rw [integral_const, smul_eq_mul, Measure.real_def, Measure.restrict_apply_univ,
            integral_const_mul]
      _ ≤ ∫ w : E × E, R * ((Φ ∘ e2) w + (Φ ∘ e1) w) ∂(ν.prod (ν.restrict B)) :=
          integral_mono_ae hprod_lhs_int hprod_rhs_int hdom
      _ ≤ ∫ w : E × E, R * ((Φ ∘ e2) w + (Φ ∘ e1) w) ∂(ν.prod ν) := by
          rw [show ν.prod (ν.restrict B) = (ν.prod ν).restrict (Set.univ ×ˢ B) by
            rw [← Measure.restrict_univ (μ := ν), Measure.prod_restrict, Measure.restrict_univ]]
          exact setIntegral_le_integral ((hint2.add hint1).const_mul R) (ae_of_all _ fun w ↦
            mul_nonneg hR0.le (add_nonneg (div_nonneg (sq_nonneg _)
              (Real.rpow_nonneg (norm_nonneg _) _)) (div_nonneg (sq_nonneg _)
              (Real.rpow_nonneg (norm_nonneg _) _))))
      _ = R * (2 * ∫ w, Φ w ∂(ν.prod ν)) := by
          rw [integral_const_mul, integral_add hint2 hint1]
          change R * (∫ w, Φ (e2 w) ∂(ν.prod ν) + ∫ w, Φ (e1 w) ∂(ν.prod ν)) = _
          rw [hmp2.integral_comp e2.measurableEmbedding Φ,
            hmp1.integral_comp e1.measurableEmbedding Φ]; ring
  rw [show fractionalDirichletForm ν α f f = (1 / 2) * fractionalKernelConst d α *
      ∫ w, Φ w ∂(ν.prod ν) from fractionalDirichletForm_self_eq ν α f,
    ← mul_le_mul_iff_right₀ hB_pos]
  refine hle_prod.trans_eq ?_
  rw [hB_eq]; simp only [C, R]
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 3) hh0.le, Real.rpow_add hh0, Real.rpow_natCast]
  field_simp [hc0.ne', hω.ne', hh0.ne']; ring

/-- **Fractional Rellich–Kondrachov precompactness on bounded support**: for `0 < α < 2`, `R : ℝ`,
and `M ≥ 0`, bounded-support fractional energy sublevels are `TotallyBounded` in `Lp ℝ 2 ν`. -/
theorem totallyBounded_lp_two_of_fractionalDirichlet_bounded_support
    {α M : ℝ} (hα0 : 0 < α) (hα2 : α < 2) (R : ℝ) (hM : 0 ≤ M) :
    TotallyBounded {u : Lp ℝ 2 ν | ∃ f, MemFractionalDirichletDomain ν α f ∧
      (∀ x ∉ ball (0 : E) R, f x = 0) ∧ ∃ hf : MemLp f 2 ν, hf.toLp f = u ∧
        ∫ x, f x ^ 2 ∂ν + fractionalDirichletForm ν α f f ≤ M} := by
  let d : ℕ := Module.finrank ℝ E
  let C : ℝ := 8 * (3 : ℝ) ^ ((d : ℝ) + α) /
    ((2 : ℝ) ^ d * ν.real (ball (0 : E) 1) * fractionalKernelConst d α)
  have hC0 : 0 < C := by
    have hc0 := fractionalKernelConst_pos d hα0 hα2
    have hω : 0 < ν.real (ball (0 : E) 1) :=
      ENNReal.toReal_pos (measure_ball_pos ν 0 one_pos).ne' measure_ball_lt_top.ne
    positivity
  refine TauCeti.totallyBounded_of_comp_add_sub_of_isBounded_of_ae_eq_zero_compl
    (p := 2) ENNReal.ofNat_ne_top (isBounded_ball (x := (0 : E)) (r := R)) ?_
    (M := ENNReal.ofReal (Real.sqrt M)) ENNReal.ofReal_ne_top ?_ ?_
  · rintro u ⟨f, -, hf_supp, hf_lp, rfl, -⟩
    filter_upwards [hf_lp.coeFn_toLp] with x hx hnot; rw [hx, hf_supp x hnot]
  · rintro u ⟨f, -, -, hf_lp, rfl, hEM⟩
    have hD0 := fractionalDirichletForm_self_nonneg ν hα0 hα2 f
    rw [eLpNorm_congr_ae hf_lp.coeFn_toLp]
    exact eLpNorm_two_le_of_integrable_sq hf_lp.aestronglyMeasurable hf_lp.integrable_sq
      (by linarith)
  · intro ε hε; rcases eq_or_ne ε ⊤ with rfl | hε_top
    · exact ⟨1, one_pos, fun _ _ _ _ ↦ le_top⟩
    have hε_pos : 0 < min (ε.toReal / 2) 1 :=
      lt_min (half_pos (ENNReal.toReal_pos hε.ne' hε_top)) zero_lt_one
    let η : ℝ := (min (ε.toReal / 2) 1) ^ 2 / (C * (M + 1))
    have hη_pos : 0 < η := div_pos (sq_pos_of_pos hε_pos) (by positivity)
    refine ⟨η ^ (1 / α), Real.rpow_pos_of_pos hη_pos _, ?_⟩
    rintro u ⟨f, hf_dom, -, hf_lp, rfl, hEM⟩ h hh
    rw [eLpNorm_congr_ae (by
      filter_upwards [(measurePreserving_add_right ν h).quasiMeasurePreserving.ae_eq_comp
        hf_lp.coeFn_toLp, hf_lp.coeFn_toLp] with x hx1 hx2
      dsimp only [Function.comp_apply] at hx1; rw [hx1, hx2])]
    obtain ⟨hint, hbound⟩ := integral_sub_translate_sq_le_fractionalDirichletForm hα0 hα2 hf_dom h
    have hD_le : fractionalDirichletForm ν α f f ≤ M + 1 := by
      linarith [integral_nonneg (μ := ν) fun x : E ↦ sq_nonneg (f x)]
    have hh_pow : ‖h‖ ^ α ≤ η := (Real.rpow_le_rpow (norm_nonneg h) hh.le hα0.le).trans_eq
      (by rw [← Real.rpow_mul hη_pos.le, one_div_mul_cancel hα0.ne', Real.rpow_one])
    have hsq_le : ∫ x, (f (x + h) - f x) ^ 2 ∂ν ≤ (min (ε.toReal / 2) 1) ^ 2 := by
      calc ∫ x, (f (x + h) - f x) ^ 2 ∂ν
          ≤ C * ‖h‖ ^ α * fractionalDirichletForm ν α f f := hbound
        _ ≤ C * η * (M + 1) := by gcongr; exact fractionalDirichletForm_self_nonneg ν hα0 hα2 f
        _ = (min (ε.toReal / 2) 1) ^ 2 := by
            simp only [η]; field_simp [hC0.ne', (by positivity : (0 : ℝ) < M + 1).ne']
    refine (eLpNorm_two_le_of_integrable_sq
      ((hf_lp.aestronglyMeasurable.comp_quasiMeasurePreserving
        (measurePreserving_add_right ν h).quasiMeasurePreserving).sub hf_lp.aestronglyMeasurable)
      hint hsq_le).trans ?_
    rw [Real.sqrt_sq hε_pos.le]
    exact (ENNReal.ofReal_le_ofReal ((min_le_left _ _).trans
      (half_le_self ENNReal.toReal_nonneg))).trans_eq (ENNReal.ofReal_toReal hε_top)

/-- **Sharpness of the bounded-support / tightness hypothesis**: separated translates of
`radialCutoff 1` have constant `L²(ν)` and fractional energy, yet fail `TotallyBounded`. -/
theorem not_totallyBounded_lp_two_translates_radialCutoff
    {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) :
    ∃ (f : ℕ → E → ℝ) (hf : ∀ n, MemLp (f n) 2 ν) (M : ℝ), 0 < M ∧
      (∀ n, MemFractionalDirichletDomain ν α (f n) ∧
        ∫ x, f n x ^ 2 ∂ν + fractionalDirichletForm ν α (f n) (f n) = M) ∧
      ¬ TotallyBounded (Set.range fun n ↦ (hf n).toLp (f n)) := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E); let e : E := ‖v‖⁻¹ • v
  have he_norm : ‖e‖ = 1 := by simp [e, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
  let f : ℕ → E → ℝ := fun n x ↦ radialCutoff 1 (x - (4 * (n : ℝ)) • e)
  have hf_lp : ∀ n, MemLp (f n) 2 ν := fun n ↦
    ((continuous_radialCutoff 1).memLp_of_hasCompactSupport
      (hasCompactSupport_radialCutoff one_pos)).comp_measurePreserving
      (measurePreserving_sub_right ν ((4 * (n : ℝ)) • e))
  let M : ℝ := ∫ x, radialCutoff (1 : ℝ) x ^ 2 ∂ν +
    fractionalDirichletForm ν α (radialCutoff 1) (radialCutoff 1)
  refine ⟨f, hf_lp, M, add_pos_of_nonneg_of_pos (integral_nonneg fun _ ↦ sq_nonneg _)
    (fractionalDirichletForm_radialCutoff_one_pos hα0 hα2), fun n ↦
      ⟨(memFractionalDirichletDomain_radialCutoff hα0 hα2 one_pos).comp_sub _, ?_⟩, ?_⟩
  · rw [fractionalDirichletForm_comp_sub]; congr 1
    exact (measurePreserving_sub_right ν ((4 * (n : ℝ)) • e)).integral_comp
      (MeasurableEquiv.subRight _).measurableEmbedding (fun y ↦ radialCutoff (1 : ℝ) y ^ 2)
  · intro htb
    have hω : 0 < ν.real (ball (0 : E) 1) :=
      ENNReal.toReal_pos (measure_ball_pos ν 0 one_pos).ne' measure_ball_lt_top.ne
    let r : ℝ := Real.sqrt (ν.real (ball (0 : E) 1)) / 2
    obtain ⟨t, htfin, hcov⟩ := Metric.totallyBounded_iff.mp htb r (by positivity)
    have hsep : ∀ m n : ℕ, m ≠ n → 2 * r ≤ dist ((hf_lp m).toLp (f m)) ((hf_lp n).toLp (f n)) := by
      intro m n hmn; let xm : E := (4 * (m : ℝ)) • e; let xn : E := (4 * (n : ℝ)) • e
      have hdist_mn : 4 ≤ ‖xm - xn‖ := by
        rw [← sub_smul, norm_smul, he_norm, mul_one, Real.norm_eq_abs,
          show (4 : ℝ) * m - 4 * n = 4 * ((m : ℝ) - n) by ring, abs_mul, abs_of_pos (by norm_num)]
        rcases lt_or_gt_of_ne hmn with hlt | hgt
        · have : (m : ℝ) + 1 ≤ n := by exact_mod_cast Nat.succ_le_of_lt hlt
          rw [abs_of_neg (by linarith)]; linarith
        · have : (n : ℝ) + 1 ≤ m := by exact_mod_cast Nat.succ_le_of_lt hgt
          rw [abs_of_pos (by linarith)]; linarith
      have hsq : ν.real (ball (0 : E) 1) ≤ ‖(hf_lp m).toLp (f m) - (hf_lp n).toLp (f n)‖ ^ 2 := by
        rw [← MemLp.toLp_sub, MemLp.norm_toLp_sq]
        have hint := ((hf_lp m).sub (hf_lp n)).integrable_sq
        calc ν.real (ball (0 : E) 1) = ∫ _ in ball xm 1, (1 : ℝ) ∂ν := by
              rw [setIntegral_const, smul_eq_mul, mul_one, ν.addHaar_real_ball_of_pos xm one_pos,
                one_pow, one_mul]
          _ ≤ ∫ x in ball xm 1, ‖(f m - f n) x‖ ^ 2 ∂ν :=
              setIntegral_mono_on (integrableOn_const measure_ball_lt_top.ne)
                (by simpa [Real.norm_eq_abs, sq_abs] using hint.integrableOn) measurableSet_ball
                fun x hx ↦ by
                  have hxm : ‖x - xm‖ < 1 := by simpa [mem_ball, dist_eq_norm] using hx
                  have hxn : 2 * 1 ≤ ‖x - xn‖ := by
                    have htri : ‖xm - xn‖ ≤ ‖xm - x‖ + ‖x - xn‖ := by
                      simpa [sub_add_sub_cancel] using norm_add_le (xm - x) (x - xn)
                    rw [norm_sub_rev xm x] at htri; linarith
                  rw [Pi.sub_apply]
                  change 1 ≤ ‖radialCutoff 1 (x - xm) - radialCutoff 1 (x - xn)‖ ^ 2
                  rw [radialCutoff_eq_one_of_norm_le one_pos hxm.le,
                    radialCutoff_eq_zero_of_le_norm one_pos hxn, sub_zero, norm_one, one_pow]
          _ ≤ ∫ x, ‖(f m - f n) x‖ ^ 2 ∂ν := setIntegral_le_integral
              (by simpa [Real.norm_eq_abs, sq_abs] using hint) (ae_of_all _ fun _ ↦ sq_nonneg _)
      have := (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (norm_nonneg _))
      rw [dist_eq_norm]; simp only [r]; linarith
    choose g hg_mem hg_dist using fun n : ℕ ↦ (by simpa using hcov (mem_range_self n) :
      ∃ y ∈ t, dist ((hf_lp n).toLp (f n)) y < r)
    have hinj : Function.Injective (fun n : ℕ ↦ (⟨g n, hg_mem n⟩ : t)) := by
      intro m n hmn; by_contra hne
      have hgm : g m = g n := congrArg Subtype.val hmn
      have hlt : dist ((hf_lp m).toLp (f m)) ((hf_lp n).toLp (f n)) < r + r := by
        calc dist ((hf_lp m).toLp (f m)) ((hf_lp n).toLp (f n))
            ≤ dist ((hf_lp m).toLp (f m)) (g m) + dist (g m) ((hf_lp n).toLp (f n)) :=
              dist_triangle _ _ _
          _ = dist ((hf_lp m).toLp (f m)) (g m) + dist ((hf_lp n).toLp (f n)) (g n) := by
              rw [hgm, dist_comm (g n)]
          _ < r + r := add_lt_add (hg_dist m) (hg_dist n)
      linarith [hsep m n hne]
    have : Finite t := htfin.to_subtype
    exact Infinite.not_finite (Finite.of_injective _ hinj)

private lemma integral_sub_translate_cutoff_sq_le
    {α R : ℝ} (hα0 : 0 < α) (hα2 : α < 2) (hR : 0 < R) {f : E → ℝ}
    (hf_dom : MemFractionalDirichletDomain ν α f)
    (hf_ball : IntegrableOn (fun x ↦ f x ^ 2) (ball (0 : E) (3 * R)) ν) {h : E} (hhR : ‖h‖ < R) :
    let d : ℕ := Module.finrank ℝ E
    let fR : E → ℝ := fun x ↦ f x * radialCutoff R x
    let C₁ : ℝ := 8 * (3 : ℝ) ^ ((d : ℝ) + α) /
      ((2 : ℝ) ^ d * ν.real (ball (0 : E) 1) * fractionalKernelConst d α)
    Integrable (fun x ↦ (fR (x + h) - fR x) ^ 2) ν ∧
      ∫ x, (fR (x + h) - fR x) ^ 2 ∂ν ≤ 2 * C₁ * ‖h‖ ^ α * fractionalDirichletForm ν α f f +
        (2 / R ^ 2 * ∫ x in ball (0 : E) (3 * R), f x ^ 2 ∂ν) * ‖h‖ ^ 2 := by
  intro d fR C₁
  have hfR_lp : MemLp fR 2 ν := by
    have hfR_meas : AEStronglyMeasurable fR ν :=
      hf_dom.aestronglyMeasurable.mul (continuous_radialCutoff R).aestronglyMeasurable
    rw [memLp_two_iff_integrable_sq hfR_meas]
    refine ((integrable_indicator_iff measurableSet_ball).mpr
      (hf_ball.mono_set (ball_subset_ball (by linarith : 2 * R ≤ 3 * R)))).mono' (hfR_meas.pow 2)
      (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    by_cases hx : x ∈ ball (0 : E) (2 * R)
    · rw [indicator_of_mem hx]; dsimp only [fR]; rw [mul_pow]
      exact mul_le_of_le_one_right (sq_nonneg _)
        (by nlinarith [radialCutoff_nonneg R x, radialCutoff_le_one R x])
    · rw [indicator_of_notMem hx]; simp [fR, radialCutoff_eq_zero_of_notMem_ball hR hx]
  have hshift_int : Integrable (fun x ↦ (fR (x + h) - fR x) ^ 2) ν :=
    ((hfR_lp.comp_measurePreserving (measurePreserving_add_right ν h)).sub hfR_lp).integrable_sq
  obtain ⟨hf_trans_int, hf_trans_le⟩ :=
    integral_sub_translate_sq_le_fractionalDirichletForm hα0 hα2 hf_dom h
  let g_ball : E → ℝ := (ball (0 : E) (3 * R)).indicator (fun x ↦ f x ^ 2)
  have hg_int : Integrable g_ball ν := (integrable_indicator_iff measurableSet_ball).mpr hf_ball
  have hpt : ∀ x : E, (fR (x + h) - fR x) ^ 2 ≤
      2 * (f (x + h) - f x) ^ 2 + (2 / R ^ 2 * ‖h‖ ^ 2) * g_ball x := fun x ↦ by
    have hsq : (fR (x + h) - fR x) ^ 2 ≤ 2 * ((f (x + h) - f x) * radialCutoff R (x + h)) ^ 2 +
        2 * (f x * (radialCutoff R (x + h) - radialCutoff R x)) ^ 2 := by
      rw [show fR (x + h) - fR x = (f (x + h) - f x) * radialCutoff R (x + h) +
        f x * (radialCutoff R (x + h) - radialCutoff R x) by dsimp only [fR]; ring]
      nlinarith [sq_nonneg ((f (x + h) - f x) * radialCutoff R (x + h) -
        f x * (radialCutoff R (x + h) - radialCutoff R x))]
    have ht1 : ((f (x + h) - f x) * radialCutoff R (x + h)) ^ 2 ≤ (f (x + h) - f x) ^ 2 := by
      rw [mul_pow]; exact mul_le_of_le_one_right (sq_nonneg _)
        (by nlinarith [radialCutoff_nonneg R (x + h), radialCutoff_le_one R (x + h)])
    have ht2 : 2 * (f x * (radialCutoff R (x + h) - radialCutoff R x)) ^ 2 ≤
        (2 / R ^ 2 * ‖h‖ ^ 2) * g_ball x := by
      by_cases hx : x ∈ ball (0 : E) (3 * R)
      · rw [show g_ball x = f x ^ 2 from indicator_of_mem hx _, mul_pow,
          ← sq_abs (radialCutoff R (x + h) - _)]
        have hlip : |radialCutoff R (x + h) - radialCutoff R x| ^ 2 ≤ (‖h‖ / R) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _)
            (by simpa [add_sub_cancel_left] using abs_radialCutoff_sub_le hR (x + h) x) 2
        exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlip (sq_nonneg _))
          zero_le_two).trans_eq (by rw [div_pow]; ring)
      · have hx_norm : 3 * R ≤ ‖x‖ := by rwa [mem_ball_zero_iff, not_lt] at hx
        have hxh_norm : 2 * R ≤ ‖x + h‖ := by
          have htri : ‖x‖ ≤ ‖x + h‖ + ‖-h‖ := by
            simpa [add_neg_cancel_right] using norm_add_le (x + h) (-h)
          rw [norm_neg] at htri; linarith
        rw [show g_ball x = 0 from indicator_of_notMem hx _,
          radialCutoff_eq_zero_of_le_norm hR hxh_norm,
          radialCutoff_eq_zero_of_le_norm hR (by linarith)]; simp
    linarith
  refine ⟨hshift_int, ?_⟩
  have h1 : ∫ x, (fR (x + h) - fR x) ^ 2 ∂ν ≤
      2 * ∫ x, (f (x + h) - f x) ^ 2 ∂ν +
        (2 / R ^ 2 * ‖h‖ ^ 2) * ∫ x in ball (0 : E) (3 * R), f x ^ 2 ∂ν := by
    calc ∫ x, (fR (x + h) - fR x) ^ 2 ∂ν
        ≤ ∫ x, (2 * (f (x + h) - f x) ^ 2 + (2 / R ^ 2 * ‖h‖ ^ 2) * g_ball x) ∂ν :=
          integral_mono hshift_int ((hf_trans_int.const_mul 2).add (hg_int.const_mul _)) hpt
      _ = 2 * ∫ x, (f (x + h) - f x) ^ 2 ∂ν +
            (2 / R ^ 2 * ‖h‖ ^ 2) * ∫ x in ball (0 : E) (3 * R), f x ^ 2 ∂ν := by
          rw [integral_add (hf_trans_int.const_mul 2) (hg_int.const_mul _), integral_const_mul,
            integral_const_mul, integral_indicator measurableSet_ball]
  have h2 : ∫ x, (f (x + h) - f x) ^ 2 ∂ν ≤ C₁ * ‖h‖ ^ α * fractionalDirichletForm ν α f f :=
    hf_trans_le
  nlinarith

omit [Nontrivial E] in
private lemma exterior_weightedL1_le {W h : E → ℝ} (hWm : AEMeasurable W ν) (hW1 : ∀ x, 1 ≤ W x)
    (hh_lp : MemLp h 2 (ν.withDensity fun x ↦ ENNReal.ofReal (W x)⁻¹)) (R : ℝ) :
    let μ := ν.withDensity fun x ↦ ENNReal.ofReal (W x)⁻¹
    Integrable (fun x ↦ |h x| * Real.exp (-‖x‖)) μ ∧
      ∫ x in (ball (0 : E) R)ᶜ, |h x| * Real.exp (-‖x‖) ∂μ ≤
        Real.sqrt (∫ x, h x ^ 2 ∂μ) * Real.exp (-R / 2) * Real.sqrt (∫ x, Real.exp (-‖x‖) ∂ν) := by
  intro μ
  have hexp_ν : Integrable (fun x : E ↦ Real.exp (-‖x‖)) ν := by
    simpa only [one_mul] using TauCeti.integrable_exp_neg_mul_norm ν one_pos
  have hexp_meas : AEStronglyMeasurable (fun x : E ↦ Real.exp (-‖x‖)) μ :=
    (Real.continuous_exp.comp continuous_norm.neg).aestronglyMeasurable
  have hexp_lp : MemLp (fun x : E ↦ Real.exp (-‖x‖)) 2 μ := by
    rw [memLp_two_iff_integrable_sq hexp_meas, integrable_withDensity_inv_iff hWm hW1]
    have hw_meas : AEStronglyMeasurable (fun x ↦ (W x)⁻¹) ν :=
      (show AEMeasurable (fun x ↦ (W x)⁻¹) ν by fun_prop).aestronglyMeasurable
    refine hexp_ν.mono' (hw_meas.mul
      ((Real.continuous_exp.comp continuous_norm.neg).pow 2).aestronglyMeasurable)
      (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr (zero_le_one.trans (hW1 x))) (sq_nonneg _)),
      sq, ← Real.exp_add]
    exact (mul_le_mul (inv_le_one_of_one_le₀ (hW1 x))
      (Real.exp_le_exp.mpr (by linarith [norm_nonneg x])) (Real.exp_pos _).le zero_le_one).trans_eq
      (one_mul _)
  refine ⟨hh_lp.norm.integrable_mul hexp_lp, ?_⟩
  let S : Set E := (ball (0 : E) R)ᶜ; have hS : MeasurableSet S := measurableSet_ball.compl
  have hcs := setIntegral_mul_le_l2_norm_sq hS hh_lp hexp_lp
  rw [← setIntegral_congr_fun hS fun x _ ↦ by rw [abs_of_pos (Real.exp_pos _)]] at hcs
  have h2 : Real.sqrt (∫ x in S, h x ^ 2 ∂μ) ≤ Real.sqrt (∫ x, h x ^ 2 ∂μ) :=
    Real.sqrt_le_sqrt
      (setIntegral_le_integral hh_lp.integrable_sq (ae_of_all _ fun _ ↦ sq_nonneg _))
  have hbound : ∫ x in S, Real.exp (-‖x‖) ^ 2 ∂μ ≤ Real.exp (-R) * ∫ x, Real.exp (-‖x‖) ∂ν := by
    have hdom : ∀ x ∈ S, (W x)⁻¹ * Real.exp (-‖x‖) ^ 2 ≤ Real.exp (-R) * Real.exp (-‖x‖) :=
      fun x hx ↦ by
        have hxR : R ≤ ‖x‖ := by rwa [mem_compl_iff, mem_ball_zero_iff, not_lt] at hx
        have hexp2 : Real.exp (-‖x‖) ^ 2 ≤ Real.exp (-R) * Real.exp (-‖x‖) := by
          rw [sq, ← Real.exp_add, ← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
        exact (mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ (hW1 x)) (sq_nonneg _)).trans
          (by linarith)
    calc ∫ x in S, Real.exp (-‖x‖) ^ 2 ∂μ
        = ∫ x in S, (W x)⁻¹ * Real.exp (-‖x‖) ^ 2 ∂ν := by
          rw [← integral_indicator hS, integral_withDensity_inv_eq hWm hW1, ← integral_indicator hS]
          exact integral_congr_ae (ae_of_all _ fun x ↦ by by_cases hx : x ∈ S <;> simp [hx])
      _ ≤ ∫ x in S, Real.exp (-R) * Real.exp (-‖x‖) ∂ν := setIntegral_mono_on
          (((integrable_withDensity_inv_iff hWm hW1).mp hexp_lp.integrable_sq).integrableOn)
          (hexp_ν.const_mul _).integrableOn hS hdom
      _ ≤ Real.exp (-R) * ∫ x, Real.exp (-‖x‖) ∂ν :=
          (setIntegral_le_integral (hexp_ν.const_mul _)
            (ae_of_all _ fun _ ↦ mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)).trans_eq
            (integral_const_mul _ _)
  have h3 : Real.sqrt (∫ x in S, Real.exp (-‖x‖) ^ 2 ∂μ) ≤
      Real.exp (-R / 2) * Real.sqrt (∫ x, Real.exp (-‖x‖) ∂ν) :=
    (Real.sqrt_le_sqrt hbound).trans_eq (by
      rw [Real.sqrt_mul (Real.exp_pos _).le,
        show Real.exp (-R) = Real.exp (-R / 2) ^ 2 by rw [sq, ← Real.exp_add]; congr 1; ring,
        Real.sqrt_sq (Real.exp_pos _).le])
  exact (hcs.trans (mul_le_mul h2 h3 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).trans_eq (by ring)

omit [FiniteDimensional ℝ E] [Nontrivial E] [ν.IsAddHaarMeasure] in
private lemma memLp_cutoff_of_mem_sublevel {α : ℝ} {W : E → ℝ} (hWm : AEMeasurable W ν)
    (hW1 : ∀ x, 1 ≤ W x) {R : ℝ} (hR0 : 0 < R) (hbdd3 : BddAbove (W '' closedBall 0 (3 * R)))
    {f : E → ℝ} (hf_dom : MemFractionalDirichletDomain ν α f)
    (hf_lp : MemLp f 2 (ν.withDensity fun x ↦ ENNReal.ofReal (W x)⁻¹)) :
    MemLp (fun x ↦ f x * radialCutoff R x) 2 ν := by
  obtain ⟨hf_b3, -⟩ := integrableOn_sq_ball_of_memLp_inv_weight hWm hW1 hbdd3
    hf_dom.aestronglyMeasurable hf_lp
  have hfR_meas : AEStronglyMeasurable (fun x ↦ f x * radialCutoff R x) ν :=
    hf_dom.aestronglyMeasurable.mul (continuous_radialCutoff R).aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq hfR_meas]
  refine ((integrable_indicator_iff measurableSet_ball).mpr
    (hf_b3.mono_set (ball_subset_ball (by linarith : 2 * R ≤ 3 * R)))).mono'
    (hfR_meas.pow 2) (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  by_cases hx : x ∈ ball (0 : E) (2 * R)
  · rw [indicator_of_mem hx, mul_pow]; exact mul_le_of_le_one_right (sq_nonneg _)
      (by nlinarith [radialCutoff_nonneg R x, radialCutoff_le_one R x])
  · rw [indicator_of_notMem hx]; simp [radialCutoff_eq_zero_of_notMem_ball hR0 hx]

private lemma totallyBounded_cutoff_sublevel {W : E → ℝ} (hWm : AEMeasurable W ν)
    (hW1 : ∀ x, 1 ≤ W x) {α R M : ℝ} (hα0 : 0 < α) (hα2 : α < 2) (hR0 : 0 < R) (hM : 0 < M)
    (hbdd3 : BddAbove (W '' closedBall 0 (3 * R))) {Sub : Set (E → ℝ)}
    (hSub_dom : ∀ f ∈ Sub, MemFractionalDirichletDomain ν α f ∧
      MemLp f 2 (ν.withDensity fun x ↦ ENNReal.ofReal (W x)⁻¹) ∧
      ∫ x, f x ^ 2 ∂(ν.withDensity fun x ↦ ENNReal.ofReal (W x)⁻¹) +
        fractionalDirichletForm ν α f f ≤ M)
    (hcut_lp : ∀ f ∈ Sub, MemLp (fun x ↦ f x * radialCutoff R x) 2 ν) :
    TotallyBounded {u : Lp ℝ 2 ν | ∃ f, ∃ hf : f ∈ Sub,
      (hcut_lp f hf).toLp (fun x ↦ f x * radialCutoff R x) = u} := by
  let K3 : ℝ := max 1 (sSup (W '' closedBall 0 (3 * R)))
  have hK3_pos : 0 < K3 := zero_lt_one.trans_le (le_max_left 1 _)
  let d : ℕ := Module.finrank ℝ E
  let C₁ : ℝ := 8 * (3 : ℝ) ^ ((d : ℝ) + α) /
    ((2 : ℝ) ^ d * ν.real (ball (0 : E) 1) * fractionalKernelConst d α)
  have hC₁_pos : 0 < C₁ := by
    have hc0 := fractionalKernelConst_pos d hα0 hα2
    have hω : 0 < ν.real (ball (0 : E) 1) :=
      ENNReal.toReal_pos (measure_ball_pos ν 0 one_pos).ne' measure_ball_lt_top.ne
    positivity
  refine TauCeti.totallyBounded_of_comp_add_sub_of_isBounded_of_ae_eq_zero_compl
    (p := 2) ENNReal.ofNat_ne_top (isBounded_ball (x := (0 : E)) (r := 2 * R)) ?_
    (M := ENNReal.ofReal (Real.sqrt (K3 * M))) ENNReal.ofReal_ne_top ?_ ?_
  · rintro u ⟨f, hf, rfl⟩
    filter_upwards [(hcut_lp f hf).coeFn_toLp] with x hx hnot
    rw [hx, radialCutoff_eq_zero_of_notMem_ball hR0 hnot, mul_zero]
  · rintro u ⟨f, hf, rfl⟩; obtain ⟨hf_dom, hf_lp, hEM⟩ := hSub_dom f hf
    obtain ⟨hf_b3, hf_b3_le⟩ := integrableOn_sq_ball_of_memLp_inv_weight hWm hW1 hbdd3
      hf_dom.aestronglyMeasurable hf_lp
    have hD0 := fractionalDirichletForm_self_nonneg ν hα0 hα2 f
    have hfR_le : ∫ x, (f x * radialCutoff R x) ^ 2 ∂ν ≤ K3 * M :=
      ((integral_mono (hcut_lp f hf).integrable_sq
        ((integrable_indicator_iff measurableSet_ball).mpr hf_b3) fun x ↦ by
          by_cases hx : x ∈ ball (0 : E) (2 * R)
          · rw [indicator_of_mem (ball_subset_ball (by linarith : 2 * R ≤ 3 * R) hx), mul_pow]
            exact mul_le_of_le_one_right (sq_nonneg _)
              (by nlinarith [radialCutoff_nonneg R x, radialCutoff_le_one R x])
          · simp [radialCutoff_eq_zero_of_notMem_ball hR0 hx,
              indicator_nonneg (fun _ _ ↦ sq_nonneg _)]).trans_eq
        (integral_indicator measurableSet_ball)).trans
        (hf_b3_le.trans (mul_le_mul_of_nonneg_left (by linarith) hK3_pos.le))
    rw [eLpNorm_congr_ae (hcut_lp f hf).coeFn_toLp]
    exact eLpNorm_two_le_of_integrable_sq (hcut_lp f hf).aestronglyMeasurable
      (hcut_lp f hf).integrable_sq hfR_le
  · intro ε hε; rcases eq_or_ne ε ⊤ with rfl | hε_top
    · exact ⟨1, one_pos, fun _ _ _ _ ↦ le_top⟩
    let Ktrans : ℝ := 2 * C₁ * M + 2 / R ^ 2 * (K3 * M); have hKt_pos : 0 < Ktrans := by positivity
    have hε_pos : 0 < min (ε.toReal / 2) 1 :=
      lt_min (half_pos (ENNReal.toReal_pos hε.ne' hε_top)) zero_lt_one
    let η : ℝ := min 1 ((min (ε.toReal / 2) 1) ^ 2 / Ktrans)
    have hη_pos : 0 < η := lt_min zero_lt_one (div_pos (sq_pos_of_pos hε_pos) hKt_pos)
    refine ⟨min (R / 2) (min (η ^ (1 / α)) (Real.sqrt η)), lt_min (half_pos hR0)
      (lt_min (Real.rpow_pos_of_pos hη_pos _) (Real.sqrt_pos.mpr hη_pos)), ?_⟩
    rintro u ⟨f, hf, rfl⟩ h hh; obtain ⟨hf_dom, hf_lp, hEM⟩ := hSub_dom f hf
    obtain ⟨hf_b3, hf_b3_le⟩ := integrableOn_sq_ball_of_memLp_inv_weight hWm hW1 hbdd3
      hf_dom.aestronglyMeasurable hf_lp
    obtain ⟨hint_inc, hle_inc⟩ := integral_sub_translate_cutoff_sq_le hα0 hα2 hR0 hf_dom hf_b3
      (hh.trans_le ((min_le_left _ _).trans (half_le_self hR0.le)))
    rw [eLpNorm_congr_ae (by
      filter_upwards [(measurePreserving_add_right ν h).quasiMeasurePreserving.ae_eq_comp
        (hcut_lp f hf).coeFn_toLp, (hcut_lp f hf).coeFn_toLp] with x hx1 hx2
      dsimp only [Function.comp_apply] at hx1; rw [hx1, hx2])]
    have hh_pow : ‖h‖ ^ α ≤ η :=
      (Real.rpow_le_rpow (norm_nonneg h) (hh.le.trans ((min_le_right _ _).trans (min_le_left _ _)))
        hα0.le).trans_eq (by rw [← Real.rpow_mul hη_pos.le, one_div_mul_cancel hα0.ne',
          Real.rpow_one])
    have hh_sq : ‖h‖ ^ 2 ≤ η :=
      (pow_le_pow_left₀ (norm_nonneg h)
        (hh.le.trans ((min_le_right _ _).trans (min_le_right _ _))) 2).trans_eq
        (Real.sq_sqrt hη_pos.le)
    have hD_le : fractionalDirichletForm ν α f f ≤ M := by
      have : 0 ≤ ∫ x, f x ^ 2 ∂(ν.withDensity fun x ↦ ENNReal.ofReal (W x)⁻¹) :=
        integral_nonneg fun _ ↦ sq_nonneg _
      linarith
    have hD0 := fractionalDirichletForm_self_nonneg ν hα0 hα2 f
    have hb3_M : ∫ x in ball (0 : E) (3 * R), f x ^ 2 ∂ν ≤ K3 * M :=
      hf_b3_le.trans (mul_le_mul_of_nonneg_left (by linarith) hK3_pos.le)
    have hb3_nn : 0 ≤ ∫ x in ball (0 : E) (3 * R), f x ^ 2 ∂ν := integral_nonneg fun _ ↦ sq_nonneg _
    have hinc_bound : ∫ x, (f (x + h) * radialCutoff R (x + h) - f x * radialCutoff R x) ^ 2 ∂ν ≤
        (min (ε.toReal / 2) 1) ^ 2 :=
      calc ∫ x, (f (x + h) * radialCutoff R (x + h) - f x * radialCutoff R x) ^ 2 ∂ν
          ≤ 2 * C₁ * ‖h‖ ^ α * fractionalDirichletForm ν α f f +
              (2 / R ^ 2 * ∫ x in ball (0 : E) (3 * R), f x ^ 2 ∂ν) * ‖h‖ ^ 2 := hle_inc
        _ ≤ 2 * C₁ * η * M + (2 / R ^ 2 * (K3 * M)) * η := by gcongr
        _ = Ktrans * η := by simp only [Ktrans]; ring
        _ ≤ Ktrans * ((min (ε.toReal / 2) 1) ^ 2 / Ktrans) :=
            mul_le_mul_of_nonneg_left (min_le_right _ _) hKt_pos.le
        _ = (min (ε.toReal / 2) 1) ^ 2 := mul_div_cancel₀ _ hKt_pos.ne'
    refine (eLpNorm_two_le_of_integrable_sq
      (((hcut_lp f hf).aestronglyMeasurable.comp_quasiMeasurePreserving
        (measurePreserving_add_right ν h).quasiMeasurePreserving).sub
        (hcut_lp f hf).aestronglyMeasurable) hint_inc hinc_bound).trans ?_
    rw [Real.sqrt_sq hε_pos.le]
    exact (ENNReal.ofReal_le_ofReal ((min_le_left _ _).trans
      (half_le_self ENNReal.toReal_nonneg))).trans_eq (ENNReal.ofReal_toReal hε_top)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
  [Nontrivial E] in
private lemma integral_sub_sq_le_four_mul {μ : Measure E} {f g : E → ℝ} {M : ℝ}
    (hf_lp : MemLp f 2 μ) (hg_lp : MemLp g 2 μ)
    (hf_sq : ∫ x, f x ^ 2 ∂μ ≤ M) (hg_sq : ∫ x, g x ^ 2 ∂μ ≤ M) :
    ∫ x, (f x - g x) ^ 2 ∂μ ≤ 4 * M := by
  have hf2 : Integrable (fun x ↦ f x ^ 2) μ := hf_lp.integrable_sq
  have hg2 : Integrable (fun x ↦ g x ^ 2) μ := hg_lp.integrable_sq
  have hfg2 : Integrable (fun x ↦ (f x - g x) ^ 2) μ := (hf_lp.sub hg_lp).integrable_sq
  calc ∫ x, (f x - g x) ^ 2 ∂μ
      ≤ ∫ x, (2 * f x ^ 2 + 2 * g x ^ 2) ∂μ :=
        integral_mono hfg2 ((hf2.const_mul 2).add (hg2.const_mul 2))
          (fun x ↦ by nlinarith [sq_nonneg (f x + g x)])
    _ = 2 * ∫ x, f x ^ 2 ∂μ + 2 * ∫ x, g x ^ 2 ∂μ := by
        rw [integral_add (hf2.const_mul 2) (hg2.const_mul 2), integral_const_mul,
          integral_const_mul]
    _ ≤ 4 * M := by linarith

omit [Nontrivial E] in
private lemma weightedL1_diff_lt_of_cutoff_dist {W : E → ℝ} (hWm : AEMeasurable W ν)
    (hW1 : ∀ x, 1 ≤ W x) {R M δ : ℝ} (hR0 : 0 < R) (hδ : 0 < δ)
    (hR_tail : Real.sqrt (4 * M) * Real.exp (-R / 2) *
      Real.sqrt (∫ x : E, Real.exp (-‖x‖) ∂ν) < δ / 2) {f g : E → ℝ}
    (hf_lp : MemLp f 2 (ν.withDensity fun x ↦ ENNReal.ofReal (W x)⁻¹))
    (hg_lp : MemLp g 2 (ν.withDensity fun x ↦ ENNReal.ofReal (W x)⁻¹))
    (hf_sq : ∫ x, f x ^ 2 ∂(ν.withDensity fun x ↦ ENNReal.ofReal (W x)⁻¹) ≤ M)
    (hg_sq : ∫ x, g x ^ 2 ∂(ν.withDensity fun x ↦ ENNReal.ofReal (W x)⁻¹) ≤ M)
    (hf_cut : MemLp (fun x ↦ f x * radialCutoff R x) 2 ν)
    (hg_cut : MemLp (fun x ↦ g x * radialCutoff R x) 2 ν)
    (hdist : dist (hf_cut.toLp (fun x ↦ f x * radialCutoff R x))
      (hg_cut.toLp (fun x ↦ g x * radialCutoff R x)) <
        δ / (4 * Real.sqrt (ν.real (ball (0 : E) R)))) :
    ∫ x, |f x - g x| * Real.exp (-‖x‖) ∂(ν.withDensity fun x ↦ ENNReal.ofReal (W x)⁻¹) < δ := by
  have hsub_lp : MemLp (fun x ↦ f x - g x) 2 (ν.withDensity fun x ↦ ENNReal.ofReal (W x)⁻¹) :=
    hf_lp.sub hg_lp
  obtain ⟨hint_diff, htail_le⟩ := exterior_weightedL1_le hWm hW1 hsub_lp R
  have hsq_diff_μ := integral_sub_sq_le_four_mul (E := E) hf_lp hg_lp hf_sq hg_sq
  have hext_lt : ∫ x in (ball (0 : E) R)ᶜ, |f x - g x| * Real.exp (-‖x‖)
      ∂(ν.withDensity fun x ↦ ENNReal.ofReal (W x)⁻¹) < δ / 2 :=
    (htail_le.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (Real.sqrt_le_sqrt hsq_diff_μ) (Real.exp_pos _).le) (Real.sqrt_nonneg _))).trans_lt hR_tail
  let V_R : ℝ := Real.sqrt (ν.real (ball (0 : E) R))
  have hVR_pos : 0 < V_R := Real.sqrt_pos.mpr
    (ENNReal.toReal_pos (measure_ball_pos ν 0 hR0).ne' measure_ball_lt_top.ne)
  have hint_ball_lt : ∫ x in ball (0 : E) R, |f x - g x| * Real.exp (-‖x‖)
      ∂(ν.withDensity fun x ↦ ENNReal.ofReal (W x)⁻¹) < δ / 2 := by
    let cutf : E → ℝ := fun x ↦ f x * radialCutoff R x
    let cutg : E → ℝ := fun x ↦ g x * radialCutoff R x
    have hcut_diff_lp : MemLp (cutf - cutg) 2 ν := hf_cut.sub hg_cut
    have : Fact (ν (ball (0 : E) R) < ∞) := ⟨measure_ball_lt_top⟩
    have hone_b : MemLp (fun _ : E ↦ (1 : ℝ)) 2 (ν.restrict (ball (0 : E) R)) := memLp_const 1
    have hcs' : ∫ x in ball (0 : E) R, |cutf x - cutg x| * |(1 : ℝ)| ∂ν ≤
        Real.sqrt (∫ x in ball (0 : E) R, (cutf x - cutg x) ^ 2 ∂ν) * V_R := by
      simpa [Measure.restrict_restrict measurableSet_ball, V_R] using
        setIntegral_mul_le_l2_norm_sq (S := ball (0 : E) R) measurableSet_ball
          (hcut_diff_lp.restrict (ball (0 : E) R)) hone_b
    have h1 : ∫ x in ball (0 : E) R, |f x - g x| * Real.exp (-‖x‖)
        ∂(ν.withDensity fun x ↦ ENNReal.ofReal (W x)⁻¹) ≤
        ∫ x in ball (0 : E) R, |cutf x - cutg x| * |(1 : ℝ)| ∂ν := by
      rw [← integral_indicator measurableSet_ball, integral_withDensity_inv_eq hWm hW1,
        show (fun x ↦ (W x)⁻¹ * (ball (0 : E) R).indicator
          (fun y ↦ |f y - g y| * Real.exp (-‖y‖)) x) = (ball (0 : E) R).indicator
          (fun y ↦ (W y)⁻¹ * (|f y - g y| * Real.exp (-‖y‖))) by
          ext x; by_cases hx : x ∈ ball (0 : E) R <;> simp [hx],
        integral_indicator measurableSet_ball]
      have hint_rhs : IntegrableOn (fun x ↦ |cutf x - cutg x| * |(1 : ℝ)|) (ball (0 : E) R) ν :=
        ((hcut_diff_lp.restrict (ball (0 : E) R)).norm.integrable_mul hone_b.norm).congr
          (ae_of_all _ fun x ↦ by simp [Pi.sub_apply])
      refine setIntegral_mono_on
        (((integrable_withDensity_inv_iff hWm hW1).mp hint_diff).integrableOn)
        hint_rhs measurableSet_ball fun x hx ↦ ?_
      dsimp only [cutf, cutg]
      rw [radialCutoff_eq_one_of_mem_ball hR0 hx, mul_one, mul_one, abs_one, mul_one]
      exact (mul_le_mul (inv_le_one_of_one_le₀ (hW1 x))
        (mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr (by linarith [norm_nonneg x]))
          (abs_nonneg _)) (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le) zero_le_one).trans_eq
        (by ring)
    have h2 : Real.sqrt (∫ x in ball (0 : E) R, (cutf x - cutg x) ^ 2 ∂ν) ≤
        dist (hf_cut.toLp cutf) (hg_cut.toLp cutg) := by
      rw [dist_eq_norm, ← MemLp.toLp_sub, ← Real.sqrt_sq (norm_nonneg _),
        MemLp.norm_toLp_sq hcut_diff_lp]
      have heq : ∫ x, ‖(cutf - cutg) x‖ ^ 2 ∂ν = ∫ x, (cutf x - cutg x) ^ 2 ∂ν :=
        integral_congr_ae (ae_of_all _ fun x ↦ by simp [Real.norm_eq_abs, sq_abs])
      rw [heq]
      exact Real.sqrt_le_sqrt
        (setIntegral_le_integral hcut_diff_lp.integrable_sq (ae_of_all _ fun _ ↦ sq_nonneg _))
    calc ∫ x in ball (0 : E) R, |f x - g x| * Real.exp (-‖x‖)
          ∂(ν.withDensity fun x ↦ ENNReal.ofReal (W x)⁻¹)
        ≤ dist (hf_cut.toLp cutf) (hg_cut.toLp cutg) * V_R :=
          (h1.trans hcs').trans (mul_le_mul_of_nonneg_right h2 hVR_pos.le)
      _ < (δ / (4 * V_R)) * V_R := mul_lt_mul_of_pos_right hdist hVR_pos
      _ = δ / 4 := by field_simp [hVR_pos.ne']
      _ < δ / 2 := by linarith
  rw [← integral_add_compl (s := ball (0 : E) R) measurableSet_ball hint_diff]; linarith

/-- **Weighted `L¹(e^{-‖x‖} W(x)⁻¹ dν)` finite-net precompactness on fractional energy sublevels**:
for any locally bounded weight `W ≥ 1`, `μ = ν.withDensity (fun x ↦ ENNReal.ofReal (W x)⁻¹)`,
`0 < α < 2`, `M > 0`, and `δ > 0`, the `M`-sublevel of `∫ f² dμ + D(f, f)` on `𝒟` admits a finite
`δ`-net `F ⊆ 𝒟` contained inside the `M`-sublevel. -/
theorem exists_finset_weightedL1_cover_of_fractionalDirichlet
    {W : E → ℝ} (hWm : AEMeasurable W ν) (hW1 : ∀ x, 1 ≤ W x)
    (hW_loc : ∀ R > 0, BddAbove (W '' closedBall 0 R))
    {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) {𝒟 : Set (E → ℝ)}
    (h𝒟 : ∀ f ∈ 𝒟, MemFractionalDirichletDomain ν α f ∧
      MemLp f 2 (ν.withDensity fun x ↦ ENNReal.ofReal (W x)⁻¹))
    {M δ : ℝ} (hM : 0 < M) (hδ : 0 < δ) :
    let μ := ν.withDensity fun x ↦ ENNReal.ofReal (W x)⁻¹
    ∃ F : Finset (E → ℝ),
      (∀ g ∈ F, g ∈ 𝒟 ∧ ∫ x, g x ^ 2 ∂μ + fractionalDirichletForm ν α g g ≤ M) ∧
      ∀ f ∈ 𝒟, ∫ x, f x ^ 2 ∂μ + fractionalDirichletForm ν α f f ≤ M →
        ∃ g ∈ F, ∫ x, |f x - g x| * Real.exp (-‖x‖) ∂μ < δ := by
  classical
  intro μ
  let Sub : Set (E → ℝ) := {f ∈ 𝒟 | ∫ x, f x ^ 2 ∂μ + fractionalDirichletForm ν α f f ≤ M}
  rcases Sub.eq_empty_or_nonempty with hSub_empty | hSub_ne
  · refine ⟨∅, by simp, fun f hf hEM ↦ False.elim ?_⟩
    rw [eq_empty_iff_forall_notMem] at hSub_empty; exact hSub_empty f ⟨hf, hEM⟩
  let Iexp : ℝ := Real.sqrt (∫ x : E, Real.exp (-‖x‖) ∂ν)
  obtain ⟨R, hR1, hR_tail⟩ :
      ∃ R : ℝ, 1 ≤ R ∧ Real.sqrt (4 * M) * Real.exp (-R / 2) * Iexp < δ / 2 := by
    have htend : Tendsto (fun R : ℝ ↦ Real.sqrt (4 * M) * Real.exp (-R / 2) * Iexp)
        atTop (𝓝 0) := by
      have hexp0 : Tendsto (fun R : ℝ ↦ Real.exp (-R / 2)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp ((tendsto_neg_atTop_atBot.comp tendsto_id).atBot_div_const
          two_pos)
      simpa using (hexp0.const_mul (Real.sqrt (4 * M))).mul_const Iexp
    exact ((eventually_ge_atTop (1 : ℝ)).and
      (htend.eventually (Iio_mem_nhds (half_pos hδ)))).exists
  have hR0 : 0 < R := zero_lt_one.trans_le hR1
  have hcut_lp : ∀ f ∈ Sub, MemLp (fun x ↦ f x * radialCutoff R x) 2 ν := fun f hf ↦
    memLp_cutoff_of_mem_sublevel hWm hW1 hR0 (hW_loc (3 * R) (by positivity))
      (h𝒟 f (mem_sep_iff.mp hf).1).1 (h𝒟 f (mem_sep_iff.mp hf).1).2
  have htb := totallyBounded_cutoff_sublevel hWm hW1 hα0 hα2 hR0 hM (hW_loc (3 * R) (by positivity))
    (fun f hf ↦ ⟨(h𝒟 f (mem_sep_iff.mp hf).1).1, (h𝒟 f (mem_sep_iff.mp hf).1).2,
      (mem_sep_iff.mp hf).2⟩) hcut_lp
  let V_R : ℝ := Real.sqrt (ν.real (ball (0 : E) R))
  have hVR_pos : 0 < V_R := Real.sqrt_pos.mpr
    (ENNReal.toReal_pos (measure_ball_pos ν 0 hR0).ne' measure_ball_lt_top.ne)
  let ε_net : ℝ := δ / (4 * V_R); have hε_net : 0 < ε_net := div_pos hδ (by positivity)
  obtain ⟨centers, hcenters_fin, hcov⟩ := Metric.totallyBounded_iff.mp htb (ε_net / 2)
    (half_pos hε_net)
  let C_active : Finset (Lp ℝ 2 ν) := hcenters_fin.toFinset.filter fun y ↦
    ∃ f, ∃ hf : f ∈ Sub, dist ((hcut_lp f hf).toLp (fun x ↦ f x * radialCutoff R x)) y < ε_net / 2
  let pick : {y // y ∈ C_active} → E → ℝ := fun y ↦ ((Finset.mem_filter.mp y.property).2).choose
  have hpick_spec : ∀ y : {y // y ∈ C_active}, ∃ hf : pick y ∈ Sub,
      dist ((hcut_lp (pick y) hf).toLp (fun x ↦ pick y x * radialCutoff R x)) y.val < ε_net / 2 :=
    fun y ↦ ((Finset.mem_filter.mp y.property).2).choose_spec
  refine ⟨Finset.univ.image pick, ?_, ?_⟩
  · intro g hg; obtain ⟨y, -, rfl⟩ := Finset.mem_image.mp hg
    exact mem_sep_iff.mp (hpick_spec y).1
  · intro f hf𝒟 hEM
    have hf_sub : f ∈ Sub := mem_sep_iff.mpr ⟨hf𝒟, hEM⟩
    obtain ⟨y, hy_mem, hy_dist⟩ : ∃ y ∈ centers,
        dist ((hcut_lp f hf_sub).toLp (fun x ↦ f x * radialCutoff R x)) y < ε_net / 2 := by
      simpa using hcov ⟨f, hf_sub, rfl⟩
    have hy_act : y ∈ C_active := Finset.mem_filter.mpr
      ⟨hcenters_fin.mem_toFinset.mpr hy_mem, f, hf_sub, hy_dist⟩
    let g : E → ℝ := pick ⟨y, hy_act⟩
    obtain ⟨hg_sub, hg_dist⟩ := hpick_spec ⟨y, hy_act⟩
    obtain ⟨hg𝒟, hgEM⟩ := mem_sep_iff.mp hg_sub
    have hdist_fg : dist ((hcut_lp f hf_sub).toLp (fun x ↦ f x * radialCutoff R x))
        ((hcut_lp g hg_sub).toLp (fun x ↦ g x * radialCutoff R x)) < ε_net :=
      ((dist_triangle _ y _).trans_lt
        (by rw [dist_comm y]; exact add_lt_add hy_dist hg_dist)).trans_eq (add_halves ε_net)
    have hDf := fractionalDirichletForm_self_nonneg ν hα0 hα2 f
    have hDg := fractionalDirichletForm_self_nonneg ν hα0 hα2 g
    exact ⟨g, Finset.mem_image.mpr ⟨⟨y, hy_act⟩, Finset.mem_univ _, rfl⟩,
      weightedL1_diff_lt_of_cutoff_dist hWm hW1 hR0 hδ hR_tail (h𝒟 f hf𝒟).2 (h𝒟 g hg𝒟).2
        (by linarith) (by linarith) (hcut_lp f hf_sub) (hcut_lp g hg_sub) hdist_fg⟩
end Compactness

end MeasureTheory
