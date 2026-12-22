module

public import PaperLib.Analysis.Sobolev.PeriodicEuclideanBox
public import PaperLib.Analysis.Sobolev.PeriodicIteratedDerivative
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2

import PaperLib.Analysis.Sobolev.CubeMorrey
import PaperLib.Analysis.Sobolev.PeriodicLogConvexity
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.FunctionalSpaces.SobolevInequality
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Three-Dimensional Periodic Sobolev and Supercritical Morrey Interpolations

This module establishes the three-dimensional zero-mean Poincaré inequality and `H¹ ↪ L⁶`
Sobolev embedding on `unitPeriodicBox 3`, rescaled cube Morrey–`L^q` estimates, and supercritical
`L^∞`–`L^4`–`H^2` and uniform-in-`m` `L^{2m}`–`L^4`–`H^2` interpolations on `unitPeriodicBox 3`.

## Main declarations

* `PeriodicBox.unitSobolevEnergy_zero_three_le_of_zeroMean`,
  `PeriodicBox.exists_unitLpNorm_six_three_le`,
  `PeriodicBox.exists_unitLpNorm_six_three_le_of_zeroMean`.
* `PeriodicBox.exists_unitSupNorm_sq_le_rescaled_lp`,
  `PeriodicBox.exists_unitSupNorm_three_le_h2_l4`,
  `PeriodicBox.exists_unitSupNorm_three_le_h2_l4_of_zeroMean`.
* `PeriodicBox.exists_unitLpNorm_two_mul_three_le_h2_l4_of_zeroMean`,
  `PeriodicBox.exists_unitLpNorm_two_mul_three_le_h2_l4`.

## References

* John D. Gibbon, Kolluru Venkata Kiran, Nadia Bihari Padhan, Rahul Pandit, *An analytical and
  computational study of the incompressible Toner-Tu Equations*, arXiv:2206.00414 (2022) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace PeriodicBox

open Filter InnerProductSpace MeasureTheory Metric Module Set Topology
open scoped ContDiff ENNReal InnerProductSpace NNReal Pointwise Real

/-! ### 1. Compact-Set Hölder and Coordinate Slice Helpers -/

section Helpers

private lemma setIntegral_rpow_mul_rpow_le_of_isCompact {α : Type*} [TopologicalSpace α]
    [T2Space α] [MeasurableSpace α] [OpensMeasurableSpace α] (μ : Measure α)
    [IsFiniteMeasureOnCompacts μ] {K : Set α} (hK : IsCompact K)
    {f g : α → ℝ} (hf_c : ContinuousOn f K) (hg_c : ContinuousOn g K)
    (hf_nn : ∀ x ∈ K, 0 ≤ f x) (hg_nn : ∀ x ∈ K, 0 ≤ g x)
    {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q = 1) :
    ∫ x in K, f x ^ p * g x ^ q ∂μ ≤
      (∫ x in K, f x ∂μ) ^ p * (∫ x in K, g x ∂μ) ^ q := by
  have hKm : MeasurableSet K := hK.isClosed.measurableSet
  have hf_int : IntegrableOn f K μ := hf_c.integrableOn_compact hK
  have hg_int : IntegrableOn g K μ := hg_c.integrableOn_compact hK
  have hfg_int : IntegrableOn (fun x ↦ f x ^ p * g x ^ q) K μ :=
    ((hf_c.rpow_const fun _ _ ↦ Or.inr hp).mul
      (hg_c.rpow_const fun _ _ ↦ Or.inr hq)).integrableOn_compact hK
  have hI_f_nn : 0 ≤ ∫ x in K, f x ∂μ := setIntegral_nonneg hKm hf_nn
  have hI_g_nn : 0 ≤ ∫ x in K, g x ∂μ := setIntegral_nonneg hKm hg_nn
  have hlhs : ENNReal.ofReal (∫ x in K, f x ^ p * g x ^ q ∂μ) =
      ∫⁻ x in K, ENNReal.ofReal (f x) ^ p * ENNReal.ofReal (g x) ^ q ∂μ := by
    rw [ofReal_integral_eq_lintegral_ofReal hfg_int (ae_restrict_of_forall_mem hKm fun x hx ↦
      mul_nonneg (Real.rpow_nonneg (hf_nn x hx) p) (Real.rpow_nonneg (hg_nn x hx) q))]
    exact setLIntegral_congr_fun hKm fun x hx ↦ by
      rw [ENNReal.ofReal_mul (Real.rpow_nonneg (hf_nn x hx) p),
        ENNReal.ofReal_rpow_of_nonneg (hf_nn x hx) hp,
        ENNReal.ofReal_rpow_of_nonneg (hg_nn x hx) hq]
  have hrhs : (∫⁻ x in K, ENNReal.ofReal (f x) ∂μ) ^ p *
        (∫⁻ x in K, ENNReal.ofReal (g x) ∂μ) ^ q =
      ENNReal.ofReal ((∫ x in K, f x ∂μ) ^ p * (∫ x in K, g x ∂μ) ^ q) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hf_int (ae_restrict_of_forall_mem hKm hf_nn),
      ← ofReal_integral_eq_lintegral_ofReal hg_int (ae_restrict_of_forall_mem hKm hg_nn),
      ENNReal.ofReal_mul (Real.rpow_nonneg hI_f_nn p),
      ENNReal.ofReal_rpow_of_nonneg hI_f_nn hp, ENNReal.ofReal_rpow_of_nonneg hI_g_nn hq]
  have hle := ENNReal.lintegral_mul_norm_pow_le (μ := μ.restrict K)
    hf_int.aestronglyMeasurable.aemeasurable.ennreal_ofReal
    hg_int.aestronglyMeasurable.aemeasurable.ennreal_ofReal hp hq hpq
  rw [← hlhs, hrhs] at hle
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hle

private lemma sq_norm_setIntegral_le_mul_volume {α : Type*} [TopologicalSpace α] [T2Space α]
    [MeasurableSpace α] [OpensMeasurableSpace α] (μ : Measure α) [IsFiniteMeasureOnCompacts μ]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Set α} (hK : IsCompact K)
    {f : α → E} (hf : ContinuousOn f K) :
    ‖∫ x in K, f x ∂μ‖ ^ 2 ≤ μ.real K * ∫ x in K, ‖f x‖ ^ 2 ∂μ := by
  have h1 : ‖∫ x in K, f x ∂μ‖ ≤ ∫ x in K, ‖f x‖ ∂μ := norm_integral_le_integral_norm _
  have hcs := setIntegral_rpow_mul_rpow_le_of_isCompact μ hK
    (f := fun _ ↦ 1) (g := fun x ↦ ‖f x‖ ^ 2) continuousOn_const (hf.norm.pow 2)
    (fun _ _ ↦ zero_le_one) (fun _ _ ↦ sq_nonneg _)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hc : ∫ x in K, (1 : ℝ) ^ (1 / 2 : ℝ) * (‖f x‖ ^ 2) ^ (1 / 2 : ℝ) ∂μ =
      ∫ x in K, ‖f x‖ ∂μ :=
    setIntegral_congr_fun hK.isClosed.measurableSet fun x _ ↦ by
      rw [Real.one_rpow, one_mul, ← Real.sqrt_eq_rpow, Real.sqrt_sq (norm_nonneg _)]
  rw [hc, setIntegral_const, smul_eq_mul, mul_one] at hcs
  refine (pow_le_pow_left₀ (norm_nonneg _) (h1.trans hcs) 2).trans_eq ?_
  rw [mul_pow, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow,
    Real.sq_sqrt (by positivity), Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)]

private lemma nonpos_of_le_mul_small {A B : ℝ} (hB : 0 ≤ B)
    (h : ∀ {R : ℝ}, 0 < R → R ≤ 1 / 2 → A ≤ B * R) : A ≤ 0 := by
  by_contra! hA
  let R : ℝ := min (1 / 2) (A / (2 * B + 1))
  have h1 : B * R ≤ B * (A / (2 * B + 1)) := mul_le_mul_of_nonneg_left (min_le_right _ _) hB
  have h2 : B * (A / (2 * B + 1)) < A := by
    rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith
  linarith [h (R := R) (by positivity) (min_le_left _ _)]

private lemma isCompact_boxIcc (d : ℕ) (a b : ℝ) :
    IsCompact {x : EuclideanSpace ℝ (Fin d) | ∀ j : Fin d, x j ∈ Set.Icc a b} := by
  have hpre : {x : EuclideanSpace ℝ (Fin d) | ∀ j : Fin d, x j ∈ Set.Icc a b} =
      (EuclideanSpace.equiv (Fin d) ℝ) ⁻¹' (Set.univ.pi fun _ : Fin d ↦ Set.Icc a b) := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_univ_pi]; rfl
  rw [hpre]
  exact (EuclideanSpace.equiv (Fin d) ℝ).toHomeomorph.isCompact_preimage.mpr
    (isCompact_univ_pi fun _ ↦ isCompact_Icc)

private lemma hasDerivAt_coord_line {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : EuclideanSpace ℝ (Fin d) → E} (hf : Differentiable ℝ f)
    (x₀ : EuclideanSpace ℝ (Fin d)) (j : Fin d) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ f (x₀ + s • EuclideanSpace.single j (1 : ℝ)))
      (coordPartial j f (x₀ + t • EuclideanSpace.single j (1 : ℝ))) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ x₀ + s • EuclideanSpace.single j (1 : ℝ))
      (EuclideanSpace.single j (1 : ℝ)) t := by
    simpa using ((hasDerivAt_id' t).smul_const (EuclideanSpace.single j (1 : ℝ))).const_add x₀
  simpa only [coordPartial_apply, Function.comp_def] using
    (hf _).hasFDerivAt.comp_hasDerivAt t hlin

private lemma setIntegral_slice_coord {d : ℕ} (a b : ℝ) (hab : a ≤ b) (j : Fin d) :
    ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : T2Space Y) (_ : MeasurableSpace Y)
      (_ : OpensMeasurableSpace Y) (ν : Measure Y) (_ : IsFiniteMeasureOnCompacts ν)
      (Q : Set Y) (emb : ℝ → Y → EuclideanSpace ℝ (Fin d)),
      IsCompact Q ∧
        (∀ y t, emb t y = emb 0 y + t • EuclideanSpace.single j (1 : ℝ)) ∧
        (∀ h : EuclideanSpace ℝ (Fin d) → ℝ, Continuous h →
          IntegrableOn (fun y ↦ ∫ t in Set.Icc a b, h (emb t y)) Q ν ∧
            ∫ x in {x : EuclideanSpace ℝ (Fin d) | ∀ i : Fin d, x i ∈ Set.Icc a b}, h x =
              ∫ y in Q, (∫ t in Set.Icc a b, h (emb t y)) ∂ν) := by
  cases d with
  | zero => exact Fin.elim0 j
  | succ n =>
    let e : EuclideanSpace ℝ (Fin (n + 1)) ≃ᵐ ℝ × (Fin n → ℝ) :=
      (MeasurableEquiv.toLp 2 (Fin (n + 1) → ℝ)).symm.trans
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) j)
    have hmp : MeasurePreserving e volume volume :=
      (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) j).comp
        (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin (n + 1)))
    let Q : Set (Fin n → ℝ) := Set.univ.pi fun _ : Fin n ↦ Set.Icc a b
    have hQ_comp : IsCompact Q := isCompact_univ_pi fun _ ↦ isCompact_Icc
    have hpre : e ⁻¹' (Set.Icc a b ×ˢ Q) =
        {x : EuclideanSpace ℝ (Fin (n + 1)) | ∀ i : Fin (n + 1), x i ∈ Set.Icc a b} := by
      ext x
      simp only [Set.mem_preimage, Set.mem_prod, Set.mem_univ_pi, Set.mem_ofPred_eq, Q, e,
        MeasurableEquiv.trans_apply, MeasurableEquiv.piFinSuccAbove_apply]
      refine ⟨fun ⟨hj, hrest⟩ i ↦ ?_, fun hx ↦ ⟨hx j, fun l ↦ hx (j.succAbove l)⟩⟩
      rcases eq_or_ne i j with rfl | hij
      · exact hj
      · obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hij; exact hrest l
    have hsymm_cont : Continuous (e.symm : ℝ × (Fin n → ℝ) → EuclideanSpace ℝ (Fin (n + 1))) := by
      have h1 : Continuous (fun p : ℝ × (Fin n → ℝ) ↦ j.insertNth (α := fun _ ↦ ℝ) p.1 p.2) :=
        continuous_pi fun i ↦ by
          rcases eq_or_ne i j with rfl | hij
          · simpa using continuous_fst
          · obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hij
            simp only [Fin.insertNth_apply_succAbove]
            exact (continuous_apply l).comp continuous_snd
      exact (EuclideanSpace.equiv (Fin (n + 1)) ℝ).symm.continuous.comp h1
    refine ⟨Fin n → ℝ, inferInstance, inferInstance, inferInstance, inferInstance, volume,
      inferInstance, Q, fun t y ↦ e.symm (t, y), hQ_comp, ?_, ?_⟩
    · intro y t; ext i
      change j.insertNth (α := fun _ ↦ ℝ) t y i =
        j.insertNth (α := fun _ ↦ ℝ) 0 y i + t * (EuclideanSpace.single j 1) i
      rcases eq_or_ne i j with rfl | hij
      · simp [EuclideanSpace.single]
      · obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hij
        simp [EuclideanSpace.single, Fin.succAbove_ne j l]
    · intro h hh
      refine ⟨?_, ?_⟩
      · have hcur : Continuous (fun p : (Fin n → ℝ) × ℝ ↦ h (e.symm (p.2, p.1))) :=
          hh.comp (hsymm_cont.comp (continuous_snd.prodMk continuous_fst))
        have hc : Continuous (fun y : Fin n → ℝ ↦ ∫ t in Set.Icc a b, h (e.symm (t, y))) := by
          simpa only [← setIntegral_congr_set Ioc_ae_eq_Icc,
            ← intervalIntegral.integral_of_le hab] using
            intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hcur a b
        exact hc.continuousOn.integrableOn_compact hQ_comp
      · have hcomp_eq :
            ∫ x in {x : EuclideanSpace ℝ (Fin (n + 1)) | ∀ i, x i ∈ Set.Icc a b}, h x =
              ∫ p in Set.Icc a b ×ˢ Q, h (e.symm p) := by
          simpa only [hpre, Function.comp_apply, MeasurableEquiv.symm_apply_apply] using
            hmp.setIntegral_preimage_emb e.measurableEmbedding (h ∘ e.symm) (Set.Icc a b ×ˢ Q)
        have hint : IntegrableOn (fun p ↦ h (e.symm p)) (Set.Icc a b ×ˢ Q) volume :=
          (hh.comp hsymm_cont).continuousOn.integrableOn_compact (isCompact_Icc.prod hQ_comp)
        rw [hcomp_eq, Measure.volume_eq_prod, ← Measure.prod_restrict]
        rw [Measure.volume_eq_prod, IntegrableOn, ← Measure.prod_restrict] at hint
        exact integral_prod_symm _ hint

end Helpers

/-! ### 2. 3D Periodic Poincaré and `H^1 ↪ L^6` Embedding -/

section ThreeDimH1L6

private lemma unitSobolevEnergy_zero_le_of_zeroMean {d k : ℕ}
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k)}
    (hu_zm : IsPeriodicZeroMean 1 u) (hu_cd : ContDiff ℝ 1 u) :
    unitSobolevEnergy 0 u ≤ (d : ℝ) * unitSobolevEnergy 1 u := by
  have hseg_pt : ∀ (x z : EuclideanSpace ℝ (Fin d)), z ∈ unitPeriodicBox d →
      ‖u x - u (x + z)‖ ^ 2 ≤
        (d : ℝ) * ∫ t in Set.Icc (0 : ℝ) 1, iteratedGradHSNormSq 1 u (x + t • z) := by
    intro x z hz
    have hz_sq : ‖z‖ ^ 2 ≤ d := by
      rw [EuclideanSpace.norm_sq_eq]
      refine (Finset.sum_le_sum (g := fun _ ↦ (1 : ℝ)) fun j _ ↦ ?_).trans_eq (by simp)
      rw [Real.norm_of_nonneg (hz j).1]; nlinarith [(hz j).1, (hz j).2]
    let g : ℝ → EuclideanSpace ℝ (Fin k) := fun t ↦ fderiv ℝ u (x + t • z) z
    have hg_c : Continuous g :=
      ((hu_cd.continuous_fderiv one_ne_zero).comp
        (continuous_const.add (continuous_id.smul continuous_const))).clm_apply continuous_const
    have hftc : u (x + z) - u x = ∫ t in Set.Icc (0 : ℝ) 1, g t := by
      have hderiv : ∀ t : ℝ, HasDerivAt (fun τ ↦ u (x + τ • z)) (g t) t := fun t ↦ by
        have hlin : HasDerivAt (fun τ : ℝ ↦ x + τ • z) z t := by
          simpa using ((hasDerivAt_id' t).smul_const z).const_add x
        exact (hu_cd.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt t hlin
      rw [← setIntegral_congr_set Ioc_ae_eq_Icc, ← intervalIntegral.integral_of_le zero_le_one]
      simpa using (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hderiv t)
        (hg_c.intervalIntegrable 0 1)).symm
    have hcs := sq_norm_setIntegral_le_mul_volume volume (K := Set.Icc (0 : ℝ) 1) isCompact_Icc
      hg_c.continuousOn
    rw [← hftc, norm_sub_rev, Real.volume_real_Icc_of_le zero_le_one, sub_zero, one_mul] at hcs
    have hpt_g : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖g t‖ ^ 2 ≤
        (d : ℝ) * iteratedGradHSNormSq 1 u (x + t • z) := fun t _ ↦ by
      have hdu : ‖fderiv ℝ u (x + t • z)‖ ≤ iteratedGradHSNorm 1 u (x + t • z) := by
        simpa only [norm_iteratedFDeriv_one] using
          norm_iteratedFDeriv_le_iteratedGradHSNorm hu_cd (x + t • z)
      have h1 : ‖g t‖ ≤ iteratedGradHSNorm 1 u (x + t • z) * ‖z‖ :=
        (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_right hdu (norm_nonneg z))
      have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      rw [mul_pow, sq_iteratedGradHSNorm] at h2
      exact h2.trans ((mul_comm _ _).trans_le
        (mul_le_mul_of_nonneg_right hz_sq (iteratedGradHSNormSq_nonneg 1 u _)))
    exact hcs.trans ((setIntegral_mono_on
      ((hg_c.norm.pow 2).continuousOn.integrableOn_compact isCompact_Icc)
      ((continuous_const.mul (hu_cd.continuous_iteratedGradHSNormSq.comp
        (continuous_const.add (continuous_id.smul continuous_const)))).continuousOn
          |>.integrableOn_compact isCompact_Icc)
      measurableSet_Icc hpt_g).trans_eq (integral_const_mul _ _))
  let G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ := fun x z ↦
    (d : ℝ) * ∫ t in Set.Icc (0 : ℝ) 1, iteratedGradHSNormSq 1 u (x + t • z)
  have hG_cur : Continuous (Function.uncurry G) := by
    have h3 : Continuous (fun p : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) × ℝ ↦
        iteratedGradHSNormSq 1 u (p.1.1 + p.2 • p.1.2)) :=
      hu_cd.continuous_iteratedGradHSNormSq.comp
        ((continuous_fst.comp continuous_fst).add
          (continuous_snd.smul (continuous_snd.comp continuous_fst)))
    have hi : Continuous (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        ∫ t in Set.Icc (0 : ℝ) 1, iteratedGradHSNormSq 1 u (q.1 + t • q.2)) := by
      simpa only [← setIntegral_congr_set Ioc_ae_eq_Icc,
        ← intervalIntegral.integral_of_le zero_le_one] using
        intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' h3 0 1
    exact continuous_const.mul hi
  have hx_le : ∀ x : EuclideanSpace ℝ (Fin d), ‖u x‖ ^ 2 ≤ ∫ z in unitPeriodicBox d, G x z := by
    intro x
    have hshift0 : ∫ z in unitPeriodicBox d, u (x + z) = 0 := by
      have h := hu_zm.isSpatiallyPeriodic.setIntegral_periodicBox_add_right zero_lt_one x
      rw [periodicBox_one] at h
      simpa [add_comm x, h, periodicBox_one] using hu_zm.setIntegral_eq_zero
    have hz_c : Continuous (fun z ↦ u x - u (x + z)) :=
      continuous_const.sub (hu_cd.continuous.comp (continuous_const.add continuous_id))
    have hz_int : IntegrableOn (fun z ↦ u (x + z)) (unitPeriodicBox d) volume :=
      (hu_cd.continuous.comp (continuous_const.add continuous_id)).continuousOn
        |>.integrableOn_compact (isCompact_unitPeriodicBox d)
    have hux_eq : ∫ z in unitPeriodicBox d, (u x - u (x + z)) = u x := by
      rw [integral_sub (integrableOn_const (by simp)) hz_int,
        setIntegral_const, volume_unitPeriodicBox, one_smul, hshift0, sub_zero]
    have hcs := sq_norm_setIntegral_le_mul_volume volume (isCompact_unitPeriodicBox d)
      hz_c.continuousOn
    rw [hux_eq, volume_unitPeriodicBox, one_mul] at hcs
    exact hcs.trans (setIntegral_mono_on
      ((hz_c.norm.pow 2).continuousOn.integrableOn_compact (isCompact_unitPeriodicBox d))
      ((hG_cur.comp (continuous_const.prodMk continuous_id)).continuousOn.integrableOn_compact
        (isCompact_unitPeriodicBox d))
      (measurableSet_unitPeriodicBox d) (hseg_pt x))
  have hint_prod : Integrable (Function.uncurry G)
      ((volume.restrict (unitPeriodicBox d)).prod (volume.restrict (unitPeriodicBox d))) := by
    rw [Measure.prod_restrict]
    exact hG_cur.continuousOn.integrableOn_compact
      ((isCompact_unitPeriodicBox d).prod (isCompact_unitPeriodicBox d))
  have hz_eval : ∀ z : EuclideanSpace ℝ (Fin d),
      ∫ x in unitPeriodicBox d, G x z = (d : ℝ) * unitSobolevEnergy 1 u := fun z ↦ by
    dsimp [G]; rw [integral_const_mul]; congr 1
    have hint_xt : Integrable (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦
        iteratedGradHSNormSq 1 u (p.1 + p.2 • z))
        ((volume.restrict (unitPeriodicBox d)).prod (volume.restrict (Set.Icc (0 : ℝ) 1))) := by
      rw [Measure.prod_restrict]
      exact (hu_cd.continuous_iteratedGradHSNormSq.comp
        (continuous_fst.add (continuous_snd.smul continuous_const))).continuousOn
          |>.integrableOn_compact ((isCompact_unitPeriodicBox d).prod isCompact_Icc)
    have ht_const : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        (∫ x in unitPeriodicBox d, iteratedGradHSNormSq 1 u (x + t • z)) =
          unitSobolevEnergy 1 u := fun t _ ↦ by
      have h := (hu_zm.isSpatiallyPeriodic.iteratedGradHSNormSq 1).setIntegral_periodicBox_add_right
        zero_lt_one (t • z)
      simpa [unitSobolevEnergy_def, periodicSobolevEnergy_def, periodicBox_one] using h
    rw [← integral_prod _ hint_xt, integral_prod_symm _ hint_xt,
      setIntegral_congr_fun measurableSet_Icc ht_const,
      setIntegral_const, Real.volume_real_Icc_of_le zero_le_one, sub_zero, one_smul]
  rw [unitSobolevEnergy_zero]
  calc ∫ x in unitPeriodicBox d, ‖u x‖ ^ 2
      ≤ ∫ x in unitPeriodicBox d, (∫ z in unitPeriodicBox d, G x z) :=
        setIntegral_mono_on
          ((hu_cd.continuous.norm.pow 2).continuousOn.integrableOn_compact
            (isCompact_unitPeriodicBox d))
          ((continuous_parametric_integral_of_continuous hG_cur
            (isCompact_unitPeriodicBox d)).continuousOn.integrableOn_compact
              (isCompact_unitPeriodicBox d))
          (measurableSet_unitPeriodicBox d) fun x _ ↦ hx_le x
    _ = ∫ z in unitPeriodicBox d, (∫ x in unitPeriodicBox d, G x z) :=
        (integral_prod _ hint_prod).symm.trans (integral_prod_symm _ hint_prod)
    _ = (d : ℝ) * unitSobolevEnergy 1 u := by
        simp_rw [hz_eval]; rw [setIntegral_const, volume_unitPeriodicBox, one_smul]

/-- Three-dimensional zero-mean periodic Poincaré inequality on `unitPeriodicBox 3`:
for every zero-mean spatially `1`-periodic `u ∈ C¹(ℝ³, ℝ^k)`,
`unitSobolevEnergy 0 u ≤ 3 * unitSobolevEnergy 1 u`. -/
theorem unitSobolevEnergy_zero_three_le_of_zeroMean {k : ℕ}
    {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin k)}
    (hu_zm : IsPeriodicZeroMean 1 u) (hu_cd : ContDiff ℝ 1 u) :
    unitSobolevEnergy 0 u ≤ 3 * unitSobolevEnergy 1 u := by
  simpa using unitSobolevEnergy_zero_le_of_zeroMean hu_zm hu_cd

private lemma eLpNorm_toReal_eq_integral_rpow {E : Type*} [NormedAddCommGroup E]
    {w : EuclideanSpace ℝ (Fin 3) → E} {n : ℕ} (hn : n ≠ 0) (hw : MemLp w (n : ℝ≥0) volume) :
    (eLpNorm w (n : ℝ≥0) volume).toReal = (∫ x, ‖w x‖ ^ n) ^ (1 / (n : ℝ)) := by
  rw [eLpNorm_nnreal_eq_lintegral (by exact_mod_cast hn) hw.aestronglyMeasurable,
    ← ENNReal.toReal_rpow, NNReal.coe_natCast]
  congr 1
  have hint : Integrable (fun x ↦ ‖w x‖ ^ n) volume := hw.integrable_norm_pow hn
  have hcongr : ∫⁻ x, ‖w x‖ₑ ^ (n : ℝ) = ∫⁻ x, ENNReal.ofReal (‖w x‖ ^ n) :=
    lintegral_congr fun x ↦ by
      rw [ENNReal.rpow_natCast, ← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]
  rw [hcongr, ← ofReal_integral_eq_lintegral_ofReal hint
    (Eventually.of_forall fun _ ↦ pow_nonneg (norm_nonneg _) _),
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ pow_nonneg (norm_nonneg _) _)]

/-- Three-dimensional periodic Sobolev embedding `H¹(V₃) ↪ L⁶(V₃)` for arbitrary spatial mean:
`unitLpNorm 6 u ≤ C * (√(unitSobolevEnergy 1 u) + √(unitSobolevEnergy 0 u))`. -/
theorem exists_unitLpNorm_six_three_le {k : ℕ} :
    ∃ C > 0, ∀ u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin k),
      IsSpatiallyPeriodic 1 u → ContDiff ℝ 1 u →
        unitLpNorm 6 u ≤
          C * (Real.sqrt (unitSobolevEnergy 1 u) + Real.sqrt (unitSobolevEnergy 0 u)) := by
  let c₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 (fun _ : Fin 3 ↦ (1 / 2 : ℝ))
  let χ : ContDiffBump c₀ := ⟨1, 3 / 2, zero_lt_one, by norm_num⟩
  let B : Set (EuclideanSpace ℝ (Fin 3)) :=
    {x : EuclideanSpace ℝ (Fin 3) | ∀ j : Fin 3, x j ∈ Set.Icc (-1 : ℝ) 2}
  have hV_sub : unitPeriodicBox 3 ⊆ closedBall c₀ χ.rIn := fun x hx ↦ by
    rw [mem_closedBall, dist_eq_norm, show χ.rIn = 1 from rfl]
    have hsq : ‖x - c₀‖ ^ 2 ≤ 3 / 4 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      rcases hx 0 with ⟨h0a, h0b⟩; rcases hx 1 with ⟨h1a, h1b⟩; rcases hx 2 with ⟨h2a, h2b⟩
      simp only [PiLp.sub_apply, c₀, Real.norm_eq_abs, sq_abs]
      nlinarith [sq_nonneg (x 0 - 1 / 2), sq_nonneg (x 1 - 1 / 2), sq_nonneg (x 2 - 1 / 2)]
    nlinarith [norm_nonneg (x - c₀)]
  have hsupp_sub : closedBall c₀ χ.rOut ⊆ B := fun x hx j ↦ by
    rw [mem_closedBall, dist_eq_norm, show χ.rOut = 3 / 2 from rfl] at hx
    have hj : |x j - 1 / 2| ≤ ‖x - c₀‖ := by
      have hsq : (x j - 1 / 2) ^ 2 ≤ ‖x - c₀‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        simpa [c₀, Real.norm_eq_abs, sq_abs] using
          Finset.single_le_sum (f := fun i : Fin 3 ↦ ‖(x - c₀) i‖ ^ 2)
            (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)
      simpa only [Real.sqrt_sq_eq_abs, Real.sqrt_sq (norm_nonneg _)] using Real.sqrt_le_sqrt hsq
    rw [abs_le] at hj; exact ⟨by linarith, by linarith⟩
  have hχ_cd : ContDiff ℝ 1 χ := χ.contDiff
  let Mχ : ℝ := sSup ((fun x ↦ ‖fderiv ℝ (χ : EuclideanSpace ℝ (Fin 3) → ℝ) x‖) ''
    closedBall c₀ χ.rOut)
  have hMχ_nn : 0 ≤ Mχ := Real.sSup_nonneg fun _ ⟨_, _, h⟩ ↦ h ▸ norm_nonneg _
  let Cgns : ℝ :=
    (eLpNormLESNormFDerivOfEqInnerConst (volume : Measure (EuclideanSpace ℝ (Fin 3))) 2 : ℝ)
  have hCgns_nn : 0 ≤ Cgns := NNReal.coe_nonneg _
  let C : ℝ := Cgns * Real.sqrt 54 * (1 + Mχ) + 1
  refine ⟨C, by positivity, fun u hu_per hu_cd ↦ ?_⟩
  let v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin k) := fun x ↦ χ x • u x
  have hv_cd : ContDiff ℝ 1 v := hχ_cd.smul hu_cd
  have hv_cs : HasCompactSupport v := χ.hasCompactSupport.smul_right
  have hgns := eLpNorm_le_eLpNorm_fderiv_of_eq_inner
    (μ := (volume : Measure (EuclideanSpace ℝ (Fin 3)))) hv_cd hv_cs
    (p := 2) (p' := 6) (by norm_num) (by simp) (by simp; norm_num)
  have hv6_mem : MemLp v (6 : ℝ≥0) volume := hv_cd.continuous.memLp_of_hasCompactSupport hv_cs
  have hfv2_mem : MemLp (fderiv ℝ v) (2 : ℝ≥0) volume :=
    (hv_cd.continuous_fderiv one_ne_zero).memLp_of_hasCompactSupport (hv_cs.fderiv ℝ)
  have hreal_gns : (∫ x, ‖v x‖ ^ 6) ^ (1 / 6 : ℝ) ≤
      Cgns * Real.sqrt (∫ x, ‖fderiv ℝ v x‖ ^ 2) := by
    have h := ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.coe_ne_top (by simpa using hfv2_mem.eLpNorm_lt_top.ne)) hgns
    have h6 : (eLpNorm v (6 : ℝ≥0) volume).toReal = (∫ x, ‖v x‖ ^ 6) ^ (1 / 6 : ℝ) := by
      simpa using eLpNorm_toReal_eq_integral_rpow (n := 6) (by norm_num) (by simpa using hv6_mem)
    have h2 : (eLpNorm (fderiv ℝ v) (2 : ℝ≥0) volume).toReal =
        Real.sqrt (∫ x, ‖fderiv ℝ v x‖ ^ 2) := by
      rw [Real.sqrt_eq_rpow]
      simpa using eLpNorm_toReal_eq_integral_rpow (n := 2) (by norm_num) (by simpa using hfv2_mem)
    rwa [h6, ENNReal.toReal_mul, ENNReal.coe_toReal, h2] at h
  have hu6_le : unitLpNorm 6 u ≤ (∫ x, ‖v x‖ ^ 6) ^ (1 / 6 : ℝ) := by
    rw [unitLpNorm_def, periodicLpNorm_def, periodicBox_one]
    refine Real.rpow_le_rpow (integral_nonneg fun _ ↦ by positivity) ?_ (by positivity)
    have heq_box : ∫ x in unitPeriodicBox 3, ‖u x‖ ^ (6 : ℝ) =
        ∫ x in unitPeriodicBox 3, ‖v x‖ ^ 6 :=
      setIntegral_congr_fun (measurableSet_unitPeriodicBox 3) fun x hx ↦ by
        simp [v, χ.one_of_mem_closedBall (hV_sub hx)]
    rw [heq_box]
    exact setIntegral_le_integral (hv6_mem.integrable_norm_pow (by norm_num))
      (Eventually.of_forall fun _ ↦ by positivity)
  have hfv_pt : ∀ x ∈ closedBall c₀ χ.rOut,
      ‖fderiv ℝ v x‖ ^ 2 ≤ 2 * iteratedGradHSNormSq 1 u x + 2 * Mχ ^ 2 * ‖u x‖ ^ 2 := by
    intro x hx
    have hfd := fderiv_fun_smul (hχ_cd.differentiable one_ne_zero x)
      (hu_cd.differentiable one_ne_zero x)
    have hχ_le : |χ x| ≤ 1 := by rw [abs_of_nonneg χ.nonneg]; exact χ.le_one
    have hdχ_le : ‖fderiv ℝ (χ : EuclideanSpace ℝ (Fin 3) → ℝ) x‖ ≤ Mχ :=
      le_csSup ((isCompact_closedBall c₀ χ.rOut).image
        (hχ_cd.continuous_fderiv one_ne_zero).norm).bddAbove ⟨x, hx, rfl⟩
    have hdu_le : ‖fderiv ℝ u x‖ ≤ iteratedGradHSNorm 1 u x := by
      simpa only [norm_iteratedFDeriv_one] using norm_iteratedFDeriv_le_iteratedGradHSNorm hu_cd x
    have hnorm : ‖fderiv ℝ v x‖ ≤ iteratedGradHSNorm 1 u x + Mχ * ‖u x‖ := by
      change ‖fderiv ℝ (fun y ↦ χ y • u y) x‖ ≤ _
      rw [hfd]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_smul, Real.norm_eq_abs]
        exact (mul_le_mul hχ_le hdu_le (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
      · rw [ContinuousLinearMap.norm_smulRight_apply]
        exact mul_le_mul_of_nonneg_right hdχ_le (norm_nonneg _)
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    have h2ab : (iteratedGradHSNorm 1 u x + Mχ * ‖u x‖) ^ 2 ≤
        2 * iteratedGradHSNorm 1 u x ^ 2 + 2 * (Mχ * ‖u x‖) ^ 2 := by
      nlinarith [sq_nonneg (iteratedGradHSNorm 1 u x - Mχ * ‖u x‖)]
    rw [sq_iteratedGradHSNorm, mul_pow] at h2ab; linarith
  have hfv_int_le : ∫ x, ‖fderiv ℝ v x‖ ^ 2 ≤
      54 * unitSobolevEnergy 1 u + 54 * Mχ ^ 2 * unitSobolevEnergy 0 u := by
    have heq_cb : ∫ x, ‖fderiv ℝ v x‖ ^ 2 = ∫ x in closedBall c₀ χ.rOut, ‖fderiv ℝ v x‖ ^ 2 := by
      rw [← integral_indicator measurableSet_closedBall]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      by_cases hx : x ∈ closedBall c₀ χ.rOut
      · simp [hx]
      · have hts : x ∉ tsupport v := fun h ↦ hx (χ.tsupport_eq ▸ tsupport_smul_subset_left χ u h)
        have hf0 := (hasFDerivAt_zero_of_eventually_const (𝕜 := ℝ) (0 : EuclideanSpace ℝ (Fin k))
          (notMem_tsupport_iff_eventuallyEq.mp hts)).fderiv
        simp [hx, hf0]
    let dom : EuclideanSpace ℝ (Fin 3) → ℝ :=
      fun x ↦ 2 * iteratedGradHSNormSq 1 u x + 2 * Mχ ^ 2 * ‖u x‖ ^ 2
    have hdom_cont : Continuous dom :=
      (continuous_const.mul hu_cd.continuous_iteratedGradHSNormSq).add
        (continuous_const.mul (hu_cd.continuous.norm.pow 2))
    have hdom_per : IsSpatiallyPeriodic 1 dom := fun x j ↦ by
      dsimp [dom]; rw [(hu_per.iteratedGradHSNormSq 1) x j, hu_per x j]
    have hdom_nn : ∀ x, 0 ≤ dom x := fun x ↦ by
      dsimp [dom]; positivity [iteratedGradHSNormSq_nonneg 1 u x]
    have hcb_le_B : ∫ x in closedBall c₀ χ.rOut, ‖fderiv ℝ v x‖ ^ 2 ≤ ∫ x in B, dom x :=
      (setIntegral_mono_on
        (((hv_cd.continuous_fderiv one_ne_zero).norm.pow 2).continuousOn.integrableOn_compact
          (isCompact_closedBall c₀ χ.rOut))
        (hdom_cont.continuousOn.integrableOn_compact (isCompact_closedBall c₀ χ.rOut))
        measurableSet_closedBall hfv_pt).trans
        (setIntegral_mono_set
          (hdom_cont.continuousOn.integrableOn_compact (isCompact_boxIcc 3 (-1) 2))
          (Eventually.of_forall hdom_nn) (Eventually.of_forall fun _ hx ↦ hsupp_sub hx))
    have hV_split : ∫ x in unitPeriodicBox 3, dom x =
        2 * unitSobolevEnergy 1 u + 2 * Mχ ^ 2 * unitSobolevEnergy 0 u := by
      have hi1 : IntegrableOn (fun x ↦ 2 * iteratedGradHSNormSq 1 u x)
          (unitPeriodicBox 3) volume :=
        (continuous_const.mul hu_cd.continuous_iteratedGradHSNormSq).continuousOn
          |>.integrableOn_compact (isCompact_unitPeriodicBox 3)
      have hi0 : IntegrableOn (fun x ↦ 2 * Mχ ^ 2 * ‖u x‖ ^ 2) (unitPeriodicBox 3) volume :=
        (continuous_const.mul (hu_cd.continuous.norm.pow 2)).continuousOn
          |>.integrableOn_compact (isCompact_unitPeriodicBox 3)
      dsimp [dom]
      rw [integral_add hi1 hi0, integral_const_mul, integral_const_mul,
        unitSobolevEnergy_def, periodicSobolevEnergy_def, periodicBox_one, unitSobolevEnergy_zero]
    rw [heq_cb]
    calc ∫ x in closedBall c₀ χ.rOut, ‖fderiv ℝ v x‖ ^ 2
        ≤ (3 : ℝ) ^ 3 * ∫ x in unitPeriodicBox 3, dom x :=
          hcb_le_B.trans (hdom_per.setIntegral_negOne_two_le_unitPeriodicBox hdom_cont hdom_nn)
      _ = 54 * unitSobolevEnergy 1 u + 54 * Mχ ^ 2 * unitSobolevEnergy 0 u := by
          rw [hV_split]; ring
  set A := Real.sqrt (unitSobolevEnergy 1 u)
  set E0 := Real.sqrt (unitSobolevEnergy 0 u)
  have hsqrt_le : Real.sqrt (∫ x, ‖fderiv ℝ v x‖ ^ 2) ≤
      Real.sqrt 54 * (1 + Mχ) * (A + E0) := by
    have hsq1 : 54 * unitSobolevEnergy 1 u + 54 * Mχ ^ 2 * unitSobolevEnergy 0 u ≤
        54 * (A + Mχ * E0) ^ 2 := by
      rw [← Real.sq_sqrt (unitSobolevEnergy_nonneg 1 u),
        ← Real.sq_sqrt (unitSobolevEnergy_nonneg 0 u)]
      nlinarith [mul_nonneg hMχ_nn (mul_nonneg (Real.sqrt_nonneg (unitSobolevEnergy 1 u))
        (Real.sqrt_nonneg (unitSobolevEnergy 0 u)))]
    have hsq2 : 54 * (A + Mχ * E0) ^ 2 ≤ (Real.sqrt 54 * (1 + Mχ) * (A + E0)) ^ 2 := by
      have hlin : A + Mχ * E0 ≤ (1 + Mχ) * (A + E0) := by
        nlinarith [Real.sqrt_nonneg (unitSobolevEnergy 1 u),
          Real.sqrt_nonneg (unitSobolevEnergy 0 u)]
      rw [mul_assoc (Real.sqrt 54), mul_pow, Real.sq_sqrt (by positivity)]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hlin 2) (by positivity)
    exact (Real.sqrt_le_sqrt hfv_int_le).trans
      (Real.sqrt_le_iff.mpr ⟨by positivity, hsq1.trans hsq2⟩)
  calc unitLpNorm 6 u
      ≤ Cgns * Real.sqrt (∫ x, ‖fderiv ℝ v x‖ ^ 2) := hu6_le.trans hreal_gns
    _ ≤ Cgns * (Real.sqrt 54 * (1 + Mχ) * (A + E0)) := mul_le_mul_of_nonneg_left hsqrt_le hCgns_nn
    _ ≤ C * (A + E0) := by
        dsimp [C]; nlinarith [Real.sqrt_nonneg (unitSobolevEnergy 1 u),
          Real.sqrt_nonneg (unitSobolevEnergy 0 u)]

/-- Homogeneous zero-mean three-dimensional periodic Sobolev embedding `H¹(V₃) ↪ L⁶(V₃)`:
`unitLpNorm 6 u ≤ C * √(unitSobolevEnergy 1 u)`. -/
theorem exists_unitLpNorm_six_three_le_of_zeroMean {k : ℕ} :
    ∃ C > 0, ∀ u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin k),
      IsPeriodicZeroMean 1 u → ContDiff ℝ 1 u →
        unitLpNorm 6 u ≤ C * Real.sqrt (unitSobolevEnergy 1 u) := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := exists_unitLpNorm_six_three_le (k := k)
  refine ⟨C₀ * (1 + Real.sqrt 3), by positivity, fun u hu_zm hu_cd ↦ ?_⟩
  have hsqrt0 : Real.sqrt (unitSobolevEnergy 0 u) ≤
      Real.sqrt 3 * Real.sqrt (unitSobolevEnergy 1 u) :=
    (Real.sqrt_le_sqrt (unitSobolevEnergy_zero_three_le_of_zeroMean hu_zm hu_cd)).trans_eq
      (Real.sqrt_mul (by positivity) _)
  calc unitLpNorm 6 u
      ≤ C₀ * (Real.sqrt (unitSobolevEnergy 1 u) + Real.sqrt (unitSobolevEnergy 0 u)) :=
        hC₀ u hu_zm.isSpatiallyPeriodic hu_cd
    _ ≤ C₀ * (Real.sqrt (unitSobolevEnergy 1 u) +
          Real.sqrt 3 * Real.sqrt (unitSobolevEnergy 1 u)) := by gcongr
    _ = C₀ * (1 + Real.sqrt 3) * Real.sqrt (unitSobolevEnergy 1 u) := by ring

end ThreeDimH1L6

/-! ### 3. Supercritical 3D `L^∞`–`L^4`–`H^2` and `L^{2m}`–`L^4`–`H^2` Interpolations -/

section ThreeDimMorreyInterp

private lemma setIntegral_deriv_sq_negOne_one_le {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g) :
    ∫ t in Set.Icc (-1 : ℝ) 1, (deriv g t) ^ 2 ≤
      128 * (∫ t in Set.Icc (-1 : ℝ) 1, g t ^ 2) +
        128 * (∫ t in Set.Icc (-1 : ℝ) 1, (deriv (deriv g) t) ^ 2) := by
  have hg1 : ContDiff ℝ 1 (deriv g) :=
    (contDiff_succ_iff_deriv.mp (hg : ContDiff ℝ ((1 : ℕ∞) + 1) g)).2.2
  have hg0_c : Continuous g := hg.continuous
  have hg1_c : Continuous (deriv g) := hg1.continuous
  have hg2_c : Continuous (deriv (deriv g)) := hg1.continuous_deriv le_rfl
  let I1 : ℝ := ∫ u in Set.Icc (-1 : ℝ) 1, |g u|
  let I2 : ℝ := ∫ u in Set.Icc (-1 : ℝ) 1, |deriv (deriv g) u|
  have hdiff_g1 : ∀ a ∈ Set.Icc (-1 : ℝ) 1, ∀ b ∈ Set.Icc (-1 : ℝ) 1,
      |deriv g a - deriv g b| ≤ I2 := by
    intro a ha b hb
    wlog hle : b ≤ a generalizing a b
    · rw [abs_sub_comm]; exact this b hb a ha (le_of_not_ge hle)
    rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun u _ ↦ (hg1.differentiable one_ne_zero u).hasDerivAt) (hg2_c.intervalIntegrable b a),
      intervalIntegral.integral_of_le hle, ← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ?_
    simp_rw [Real.norm_eq_abs]
    exact setIntegral_mono_set (hg2_c.abs.continuousOn.integrableOn_compact isCompact_Icc)
      (Eventually.of_forall fun _ ↦ abs_nonneg _)
      (Eventually.of_forall fun u hu ↦ ⟨hb.1.trans hu.1.le, hu.2.trans ha.2⟩)
  have hpt_sr : ∀ t ∈ Set.Icc (-1 : ℝ) 1, ∀ s ∈ Set.Icc (-1 : ℝ) (-1 / 2),
      ∀ r ∈ Set.Icc (1 / 2 : ℝ) 1, |deriv g t| ≤ |g r| + |g s| + 2 * I2 := by
    intro t ht s hs r hr
    have hftc : ∫ τ in s..r, (deriv g t - deriv g τ) = (r - s) * deriv g t - (g r - g s) := by
      rw [intervalIntegral.integral_sub intervalIntegrable_const (hg1_c.intervalIntegrable s r),
        intervalIntegral.integral_const, smul_eq_mul,
        intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun τ _ ↦ ((hg.of_le one_le_two).differentiable one_ne_zero τ).hasDerivAt)
          (hg1_c.intervalIntegrable s r)]
    have hint_le : |∫ τ in s..r, (deriv g t - deriv g τ)| ≤ 2 * I2 := by
      rw [intervalIntegral.integral_of_le (by linarith [hs.2, hr.1] : s ≤ r), ← Real.norm_eq_abs]
      refine (norm_integral_le_integral_norm _).trans ?_
      have hdom : ∫ τ in Set.Ioc s r, ‖deriv g t - deriv g τ‖ ≤ ∫ _τ in Set.Ioc s r, I2 :=
        setIntegral_mono_on
          ((continuous_const.sub hg1_c).norm.continuousOn.integrableOn_compact isCompact_Icc
            |>.mono_set Ioc_subset_Icc_self)
          (integrableOn_const (by simp)) measurableSet_Ioc fun τ hτ ↦ by
            rw [Real.norm_eq_abs]
            exact hdiff_g1 t ht τ ⟨hs.1.trans hτ.1.le, hτ.2.trans hr.2⟩
      rw [setIntegral_const, Real.volume_real_Ioc_of_le (by linarith [hs.2, hr.1]),
        smul_eq_mul] at hdom
      have hI2_nn : 0 ≤ I2 := integral_nonneg fun _ ↦ abs_nonneg _
      nlinarith [hs.1, hr.2]
    have htri : |(r - s) * deriv g t| ≤ |g r| + |g s| + 2 * I2 := by
      calc |(r - s) * deriv g t|
          ≤ |g r - g s| + |∫ τ in s..r, (deriv g t - deriv g τ)| :=
            (show (r - s) * deriv g t = (g r - g s) + ∫ τ in s..r, (deriv g t - deriv g τ) by
              linarith) ▸ abs_add_le _ _
        _ ≤ |g r| + |g s| + 2 * I2 := by linarith [abs_sub (g r) (g s)]
    rw [abs_mul, abs_of_nonneg (by linarith [hs.2, hr.1] : 0 ≤ r - s)] at htri
    nlinarith [hs.2, hr.1, abs_nonneg (deriv g t)]
  have havg_half : ∀ {a b C₀ K : ℝ}, b - a = 1 / 2 → Set.Icc a b ⊆ Set.Icc (-1 : ℝ) 1 →
      (∀ u ∈ Set.Icc a b, C₀ ≤ |g u| + K) → (1 / 2 : ℝ) * C₀ ≤ I1 + (1 / 2 : ℝ) * K := by
    intro a b C₀ K hab hsub hle
    have hi_g : IntegrableOn (fun u ↦ |g u|) (Set.Icc a b) volume :=
      hg0_c.abs.continuousOn.integrableOn_compact isCompact_Icc
    have hm : ∫ _u in Set.Icc a b, C₀ ≤ ∫ u in Set.Icc a b, (|g u| + K) :=
      setIntegral_mono_on (integrableOn_const (by simp))
        (hi_g.add (integrableOn_const (by simp))) measurableSet_Icc hle
    rw [setIntegral_const, integral_add hi_g (integrableOn_const (by simp)), setIntegral_const,
      Real.volume_real_Icc_of_le (by linarith), hab, smul_eq_mul, smul_eq_mul] at hm
    have hI1 : ∫ u in Set.Icc a b, |g u| ≤ I1 :=
      setIntegral_mono_set (hg0_c.abs.continuousOn.integrableOn_compact isCompact_Icc)
        (Eventually.of_forall fun _ ↦ abs_nonneg _) (Eventually.of_forall fun _ hu ↦ hsub hu)
    linarith
  have hpt_t : ∀ t ∈ Set.Icc (-1 : ℝ) 1, |deriv g t| ≤ 4 * I1 + 4 * I2 := fun t ht ↦ by
    have hs_step : ∀ r ∈ Set.Icc (1 / 2 : ℝ) 1,
        (1 / 2 : ℝ) * |deriv g t| ≤ I1 + (1 / 2 : ℝ) * (|g r| + 2 * I2) := fun r hr ↦
      havg_half (a := -1) (b := -1 / 2) (by norm_num)
        (fun u hu ↦ ⟨hu.1, by linarith [hu.2]⟩)
        fun s hs ↦ by linarith [hpt_sr t ht s hs r hr]
    have hr_step := havg_half (a := 1 / 2) (b := 1) (C₀ := |deriv g t|)
      (K := 2 * I1 + 2 * I2) (by norm_num) (fun u hu ↦ ⟨by linarith [hu.1], hu.2⟩)
      fun r hr ↦ by linarith [hs_step r hr]
    have hI2_nn : 0 ≤ I2 := integral_nonneg fun _ ↦ abs_nonneg _
    linarith
  have hcs1 : I1 ^ 2 ≤ 2 * ∫ u in Set.Icc (-1 : ℝ) 1, g u ^ 2 := by
    simpa [I1, Real.volume_real_Icc_of_le (by norm_num : (-1 : ℝ) ≤ 1),
      show (1 : ℝ) - -1 = 2 by norm_num] using
      sq_norm_setIntegral_le_mul_volume volume (K := Set.Icc (-1 : ℝ) 1) isCompact_Icc
        hg0_c.abs.continuousOn
  have hcs2 : I2 ^ 2 ≤ 2 * ∫ u in Set.Icc (-1 : ℝ) 1, (deriv (deriv g) u) ^ 2 := by
    simpa [I2, Real.volume_real_Icc_of_le (by norm_num : (-1 : ℝ) ≤ 1),
      show (1 : ℝ) - -1 = 2 by norm_num] using
      sq_norm_setIntegral_le_mul_volume volume (K := Set.Icc (-1 : ℝ) 1) isCompact_Icc
        hg2_c.abs.continuousOn
  have hm_all : ∫ t in Set.Icc (-1 : ℝ) 1, (deriv g t) ^ 2 ≤
      ∫ _t in Set.Icc (-1 : ℝ) 1, (32 * I1 ^ 2 + 32 * I2 ^ 2) :=
    setIntegral_mono_on ((hg1_c.pow 2).continuousOn.integrableOn_compact isCompact_Icc)
      (integrableOn_const (by simp)) measurableSet_Icc fun t ht ↦ by
        have h1 := pow_le_pow_left₀ (abs_nonneg _) (hpt_t t ht) 2
        rw [sq_abs] at h1
        exact h1.trans (by nlinarith [sq_nonneg (4 * I1 - 4 * I2)])
  rw [setIntegral_const, Real.volume_real_Icc_of_le (by norm_num), smul_eq_mul] at hm_all
  nlinarith

private lemma exists_origin_sq_le_cube_h0_h2 {k : ℕ} :
    ∃ C > 0, ∀ w : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin k), ContDiff ℝ 2 w →
      ‖w 0‖ ^ 2 ≤ C * ((∫ z in {z | ∀ j : Fin 3, z j ∈ Set.Icc (-1 : ℝ) 1}, ‖w z‖ ^ 2) +
        ∫ z in {z | ∀ j : Fin 3, z j ∈ Set.Icc (-1 : ℝ) 1}, iteratedGradHSNormSq 2 w z) := by
  let K : Set (EuclideanSpace ℝ (Fin 3)) :=
    {z : EuclideanSpace ℝ (Fin 3) | ∀ j : Fin 3, z j ∈ Set.Icc (-1 : ℝ) 1}
  have hK_comp : IsCompact K := isCompact_boxIcc 3 (-1) 1
  have hK_conv : Convex ℝ K := fun _ hx _ hy _ _ ha hb hab j ↦ by
    simpa using (convex_Icc (-1 : ℝ) 1) (hx j) (hy j) ha hb hab
  have hK_int : (interior K).Nonempty := ⟨0, mem_interior.mpr ⟨ball 0 1, fun z hz j ↦ by
    rw [mem_ball, dist_zero_right] at hz
    have hsq : (z j) ^ 2 ≤ ‖z‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simpa [Real.norm_eq_abs, sq_abs] using Finset.single_le_sum
        (f := fun i : Fin 3 ↦ ‖z i‖ ^ 2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)
    have hj : |z j| ≤ ‖z‖ := by
      simpa only [Real.sqrt_sq_eq_abs, Real.sqrt_sq (norm_nonneg z)] using Real.sqrt_le_sqrt hsq
    rw [abs_le] at hj; exact ⟨by linarith, by linarith⟩, isOpen_ball, mem_ball_self zero_lt_one⟩⟩
  obtain ⟨C₀, hC₀_pos, hC₀⟩ :=
    TauCeti.exists_norm_rpow_le_sum_setIntegral_iteratedFDeriv_of_isCompact_convex
      (E := EuclideanSpace ℝ (Fin 3)) (F := EuclideanSpace ℝ (Fin k)) (μ := volume)
      hK_comp hK_conv hK_int (l := 2) (p := 2) one_le_two (by simp; norm_num)
  refine ⟨C₀ * 400, by positivity, fun w hw ↦ ?_⟩
  have hmorrey := hC₀ w hw.contDiffOn 0 (fun _ ↦ by simp)
  rw [Real.rpow_two] at hmorrey
  have hterm_le : ∀ r ∈ Finset.range 3,
      ∫ z in K, ‖iteratedFDeriv ℝ r w z‖ ^ (2 : ℝ) ≤
        ∫ z in K, iteratedGradHSNormSq r w z := fun r hr ↦ by
    have hw_r : ContDiff ℝ r w := hw.of_le (Nat.cast_le.mpr (Nat.lt_succ_iff.mp
      (Finset.mem_range.mp hr)))
    exact setIntegral_mono_on
      (((hw_r.continuous_iteratedFDeriv le_rfl).norm.rpow_const fun _ ↦ Or.inr zero_le_two)
        |>.continuousOn.integrableOn_compact hK_comp)
      (hw_r.continuous_iteratedGradHSNormSq.continuousOn.integrableOn_compact hK_comp)
      hK_comp.isClosed.measurableSet fun z _ ↦ by
        rw [Real.rpow_two, ← sq_iteratedGradHSNorm]
        exact pow_le_pow_left₀ (norm_nonneg _) (norm_iteratedFDeriv_le_iteratedGradHSNorm hw_r z) 2
  have h1_le : ∫ z in K, iteratedGradHSNormSq 1 w z ≤
      384 * (∫ z in K, ‖w z‖ ^ 2) + 128 * (∫ z in K, iteratedGradHSNormSq 2 w z) := by
    have hw1 : ContDiff ℝ 1 w := hw.of_le one_le_two
    have hcoord_le : ∀ (j : Fin 3) (i : Fin k),
        ∫ z in K, (coordPartial j (fun y ↦ w y i) z) ^ 2 ≤
          128 * (∫ z in K, (w z i) ^ 2) +
            128 * (∫ z in K, (coordPartial j (coordPartial j (fun y ↦ w y i)) z) ^ 2) := by
      intro j i
      let wi : EuclideanSpace ℝ (Fin 3) → ℝ := fun y ↦ w y i
      have hwi : ContDiff ℝ 2 wi := (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hw
      have hwi1 : ContDiff ℝ 1 (coordPartial j wi) := hwi.coordPartial (by norm_num) j
      have hwi2 : ContDiff ℝ 0 (coordPartial j (coordPartial j wi)) := hwi1.coordPartial le_rfl j
      obtain ⟨Y, _, _, _, _, ν, _, Q, emb, hQ_comp, hemb_add, hFub⟩ :=
        setIntegral_slice_coord (-1 : ℝ) 1 (by norm_num) j
      have hd1_eq : ∀ y t, deriv (fun s ↦ wi (emb s y)) t = coordPartial j wi (emb t y) :=
        fun y t ↦ by
          simpa only [← hemb_add y] using
            (hasDerivAt_coord_line ((hwi.of_le one_le_two).differentiable one_ne_zero)
              (emb 0 y) j t).deriv
      have hd2_eq : ∀ y t, deriv (deriv (fun s ↦ wi (emb s y))) t =
          coordPartial j (coordPartial j wi) (emb t y) := fun y t ↦ by
        rw [funext (hd1_eq y)]
        simpa only [← hemb_add y] using
          (hasDerivAt_coord_line (hwi1.differentiable one_ne_zero) (emb 0 y) j t).deriv
      obtain ⟨hi0, hf0⟩ := hFub (fun z ↦ (wi z) ^ 2) (hwi.continuous.pow 2)
      obtain ⟨hi1, hf1⟩ := hFub (fun z ↦ (coordPartial j wi z) ^ 2) (hwi1.continuous.pow 2)
      obtain ⟨hi2, hf2⟩ := hFub (fun z ↦ (coordPartial j (coordPartial j wi) z) ^ 2)
        (hwi2.continuous.pow 2)
      change ∫ z in K, (coordPartial j wi z) ^ 2 ≤
        128 * (∫ z in K, (wi z) ^ 2) + 128 * (∫ z in K, (coordPartial j (coordPartial j wi) z) ^ 2)
      dsimp only [K]
      rw [hf1, hf0, hf2, ← integral_const_mul, ← integral_const_mul,
        ← integral_add (hi0.const_mul 128) (hi2.const_mul 128)]
      refine setIntegral_mono_on hi1 ((hi0.const_mul 128).add (hi2.const_mul 128))
        hQ_comp.isClosed.measurableSet fun y _ ↦ ?_
      have hslice_c2 : ContDiff ℝ 2 (fun s : ℝ ↦ wi (emb s y)) := by
        rw [show (fun s : ℝ ↦ wi (emb s y)) =
          fun s ↦ wi (emb 0 y + s • EuclideanSpace.single j 1) from
            funext fun s ↦ congrArg wi (hemb_add y s)]
        exact hwi.comp (contDiff_const.add (contDiff_id.smul contDiff_const))
      simpa only [hd1_eq y, hd2_eq y] using setIntegral_deriv_sq_negOne_one_le hslice_c2
    have hij_int : ∀ (j : Fin 3) (i : Fin k),
        IntegrableOn (fun z ↦ (coordPartial j (fun y ↦ w y i) z) ^ 2) K volume := fun j i ↦
      ((((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hw).coordPartial (m := 1) (by norm_num) j)
        |>.continuous.pow 2).continuousOn.integrableOn_compact hK_comp
    have h1_sum : ∫ z in K, iteratedGradHSNormSq 1 w z =
        ∑ j : Fin 3, ∑ i : Fin k, ∫ z in K, (coordPartial j (fun y ↦ w y i) z) ^ 2 := by
      have hpt : ∀ z, iteratedGradHSNormSq 1 w z =
          ∑ j : Fin 3, ∑ i : Fin k, (coordPartial j (fun y ↦ w y i) z) ^ 2 := fun z ↦ by
        rw [iteratedGradHSNormSq_one]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [EuclideanSpace.norm_sq_eq]
        exact Finset.sum_congr rfl fun i _ ↦ by
          rw [coordPartial_euclidean_apply (hw1.differentiable one_ne_zero z) j i,
            Real.norm_eq_abs, sq_abs]
      simp_rw [hpt]
      rw [integral_finsetSum Finset.univ fun j _ ↦
        integrable_finsetSum Finset.univ fun i _ ↦ hij_int j i]
      exact Finset.sum_congr rfl fun j _ ↦ integral_finsetSum Finset.univ fun i _ ↦ hij_int j i
    have h0_sum : ∫ z in K, ‖w z‖ ^ 2 = ∑ i : Fin k, ∫ z in K, (w z i) ^ 2 := by
      simp_rw [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
      exact integral_finsetSum Finset.univ fun i _ ↦
        (((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp hw.continuous).pow 2).continuousOn
          |>.integrableOn_compact hK_comp
    have h2_diag_le : ∑ j : Fin 3, ∑ i : Fin k,
          ∫ z in K, (coordPartial j (coordPartial j (fun y ↦ w y i)) z) ^ 2 ≤
        ∫ z in K, iteratedGradHSNormSq 2 w z := by
      have hi_ji : ∀ (j : Fin 3) (i : Fin k),
          IntegrableOn (fun z ↦ (coordPartial j (coordPartial j (fun y ↦ w y i)) z) ^ 2)
            K volume := fun j i ↦
        (((((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hw).coordPartial (m := 1) (by norm_num) j
          |>.coordPartial (m := 0) le_rfl j).continuous).pow 2).continuousOn.integrableOn_compact
            hK_comp
      have hsum_eq : ∑ j : Fin 3, ∑ i : Fin k,
            ∫ z in K, (coordPartial j (coordPartial j (fun y ↦ w y i)) z) ^ 2 =
          ∫ z in K, ∑ j : Fin 3, ∑ i : Fin k,
            (coordPartial j (coordPartial j (fun y ↦ w y i)) z) ^ 2 := by
        rw [integral_finsetSum Finset.univ fun j _ ↦
          integrable_finsetSum Finset.univ fun i _ ↦ hi_ji j i]
        exact Finset.sum_congr rfl fun j _ ↦
          (integral_finsetSum Finset.univ fun i _ ↦ hi_ji j i).symm
      rw [hsum_eq]
      refine setIntegral_mono_on
        (integrable_finsetSum Finset.univ fun j _ ↦
          integrable_finsetSum Finset.univ fun i _ ↦ hi_ji j i)
        (hw.continuous_iteratedGradHSNormSq.continuousOn.integrableOn_compact hK_comp)
        hK_comp.isClosed.measurableSet fun z _ ↦ ?_
      have hdiag : ∀ j : Fin 3,
          ∑ i : Fin k, (coordPartial j (coordPartial j (fun y ↦ w y i)) z) ^ 2 =
            ‖multiPartialDeriv (fun _ : Fin 2 ↦ j) w z‖ ^ 2 := fun j ↦ by
        rw [EuclideanSpace.norm_sq_eq]
        exact Finset.sum_congr rfl fun i _ ↦ by
          rw [multiPartialDeriv_euclidean_apply (fun _ : Fin 2 ↦ j) hw z i,
            Real.norm_eq_abs, sq_abs]; rfl
      simp_rw [hdiag, iteratedGradHSNormSq_def]
      let embDiag : Fin 3 ↪ (Fin 2 → Fin 3) := ⟨fun j _ ↦ j, fun a b h ↦ congrFun h 0⟩
      have hsub := Finset.sum_le_sum_of_subset_of_nonneg
        (f := fun α : Fin 2 → Fin 3 ↦ ‖multiPartialDeriv α w z‖ ^ 2)
        (Finset.subset_univ (Finset.univ.map embDiag)) fun _ _ _ ↦ sq_nonneg _
      rwa [Finset.sum_map] at hsub
    calc ∫ z in K, iteratedGradHSNormSq 1 w z
        ≤ ∑ j : Fin 3, ∑ i : Fin k,
            (128 * (∫ z in K, (w z i) ^ 2) +
              128 * (∫ z in K, (coordPartial j (coordPartial j (fun y ↦ w y i)) z) ^ 2)) :=
          h1_sum ▸ Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun i _ ↦ hcoord_le j i
      _ = 384 * (∑ i : Fin k, ∫ z in K, (w z i) ^ 2) +
            128 * ∑ j : Fin 3, ∑ i : Fin k,
              ∫ z in K, (coordPartial j (coordPartial j (fun y ↦ w y i)) z) ^ 2 := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul]; ring
      _ ≤ 384 * (∫ z in K, ‖w z‖ ^ 2) + 128 * (∫ z in K, iteratedGradHSNormSq 2 w z) := by
          rw [← h0_sum]; linarith [h2_diag_le]
  have hsum3 : ∑ r ∈ Finset.range 3, ∫ z in K, ‖iteratedFDeriv ℝ r w z‖ ^ (2 : ℝ) ≤
      (∫ z in K, ‖w z‖ ^ 2) + (∫ z in K, iteratedGradHSNormSq 1 w z) +
        (∫ z in K, iteratedGradHSNormSq 2 w z) := by
    have h0 := hterm_le 0 (by simp); simp only [iteratedGradHSNormSq_zero] at h0
    have h1 := hterm_le 1 (by simp); have h2 := hterm_le 2 (by simp)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]; linarith
  have hI0_nn : 0 ≤ ∫ z in K, ‖w z‖ ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
  have hI2_nn : 0 ≤ ∫ z in K, iteratedGradHSNormSq 2 w z :=
    integral_nonneg fun z ↦ iteratedGradHSNormSq_nonneg 2 w z
  change ‖w 0‖ ^ 2 ≤ C₀ * 400 * ((∫ z in K, ‖w z‖ ^ 2) + (∫ z in K, iteratedGradHSNormSq 2 w z))
  nlinarith [hmorrey, mul_le_mul_of_nonneg_left hsum3 hC₀_pos.le,
    mul_le_mul_of_nonneg_left h1_le hC₀_pos.le]

private lemma isCompact_and_volume_shifted_cube {R : ℝ} (hR : 0 < R)
    (x₀ : EuclideanSpace ℝ (Fin 3)) :
    let B := (fun v ↦ v + x₀) '' (R • {z : EuclideanSpace ℝ (Fin 3) |
      ∀ j : Fin 3, z j ∈ Set.Icc (-1 : ℝ) 1})
    IsCompact B ∧ volume.real B = 8 * R ^ 3 ∧
      (∀ {u : EuclideanSpace ℝ (Fin 3) → ℝ}, IsSpatiallyPeriodic 1 u → Continuous u →
        (∀ y, 0 ≤ u y) → R ≤ 1 / 2 →
          ∫ y in B, u y ≤ ∫ y in unitPeriodicBox 3, u y) := by
  let K : Set (EuclideanSpace ℝ (Fin 3)) :=
    {z : EuclideanSpace ℝ (Fin 3) | ∀ j : Fin 3, z j ∈ Set.Icc (-1 : ℝ) 1}
  let B := (fun v ↦ v + x₀) '' (R • K)
  have hB_comp : IsCompact B :=
    ((isCompact_boxIcc 3 (-1) 1).image (continuous_const_smul R)).image
      (continuous_id.add continuous_const)
  have hK_vol : volume K = 8 := by
    have hm : K = (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm ⁻¹'
        (Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-1 : ℝ) 1) := by
      ext z; simp only [K, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_univ_pi]; rfl
    rw [hm, (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)).measure_preimage
      (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc).nullMeasurableSet, volume_pi_pi]
    simp [Real.volume_Icc]; norm_num
  have hB_vol : volume.real B = 8 * R ^ 3 := by
    have hvadd : B = x₀ +ᵥ (R • K) := by ext y; simp [B, mem_vadd_set_iff_neg_vadd_mem, add_comm]
    rw [Measure.real, hvadd, measure_vadd, Measure.addHaar_smul volume R K,
      finrank_euclideanSpace_fin, abs_of_nonneg (pow_nonneg hR.le 3), hK_vol,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hR.le 3)]
    norm_num; ring
  refine ⟨hB_comp, hB_vol, fun {u} hu_per hu_c hu_nn hR_half ↦ ?_⟩
  let c₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 (fun _ : Fin 3 ↦ (1 / 2 : ℝ))
  have hsub : B ⊆ (fun y ↦ y + (x₀ - c₀)) '' unitPeriodicBox 3 := by
    rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    refine ⟨R • z + c₀, fun j ↦ ?_, by abel_nf⟩
    rcases hz j with ⟨hz1, hz2⟩
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, c₀, Set.mem_Icc]
    exact ⟨by nlinarith, by nlinarith⟩
  simpa only [periodicBox_one] using
    hu_per.setIntegral_le_periodicBox_of_subset_image_add zero_lt_one hu_c hu_nn hsub

/-- Rescaled three-dimensional cube Morrey–`L^q` bound on `unitPeriodicBox 3`:
for every `q > 2`, spatially `1`-periodic `u ∈ C²(ℝ³, ℝ^k)`, and scale `0 < R ≤ 1 / 2`,
`unitSupNorm u ^ 2 ≤ C * (8 ^ (1 - 2 / q) * R ^ (-6 / q) * unitLpNorm q u ^ 2 + R * H₂(u))`. -/
theorem exists_unitSupNorm_sq_le_rescaled_lp {k : ℕ} {q : ℝ} (hq : 2 < q) :
    ∃ C > 0, ∀ u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin k),
      IsSpatiallyPeriodic 1 u → ContDiff ℝ 2 u →
        ∀ {R : ℝ}, 0 < R → R ≤ 1 / 2 →
          unitSupNorm u ^ 2 ≤
            C * (8 ^ (1 - 2 / q) * R ^ (-6 / q) * unitLpNorm q u ^ 2 +
              R * unitSobolevEnergy 2 u) := by
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := exists_origin_sq_le_cube_h0_h2 (k := k)
  let K : Set (EuclideanSpace ℝ (Fin 3)) :=
    {z : EuclideanSpace ℝ (Fin 3) | ∀ j : Fin 3, z j ∈ Set.Icc (-1 : ℝ) 1}
  have hq0 : 0 < q := by linarith
  have hθ1 : 0 ≤ 1 - 2 / q := by rw [sub_nonneg, div_le_one hq0]; exact hq.le
  have hθ2 : 0 ≤ 2 / q := by positivity
  refine ⟨C₁, hC₁_pos, fun u hu_per hu_cd {R} hR hR_half ↦ ?_⟩
  have hpt : ∀ x₀ ∈ unitPeriodicBox 3,
      ‖u x₀‖ ≤ Real.sqrt (C₁ * (8 ^ (1 - 2 / q) * R ^ (-6 / q) * unitLpNorm q u ^ 2 +
        R * unitSobolevEnergy 2 u)) := by
    intro x₀ _
    let w : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin k) := fun z ↦ u (R • z + x₀)
    have hw_cd : ContDiff ℝ 2 w :=
      hu_cd.comp ((contDiff_id.const_smul R).add contDiff_const)
    have hcov : ∀ g : EuclideanSpace ℝ (Fin 3) → ℝ,
        ∫ z in K, g (R • z + x₀) = R⁻¹ ^ 3 * ∫ y in (fun v ↦ v + x₀) '' (R • K), g y := fun g ↦ by
      have h1 := Measure.setIntegral_comp_smul_of_pos (μ := volume) (fun v ↦ g (v + x₀)) K hR
      rw [finrank_euclideanSpace_fin, ← inv_pow, smul_eq_mul] at h1
      rw [h1, (measurePreserving_add_right volume x₀).setIntegral_image_emb
        (measurableEmbedding_addRight x₀) g (R • K)]
    have hw_d2 : ∀ z, iteratedGradHSNormSq 2 w z =
        R ^ 4 * iteratedGradHSNormSq 2 u (R • z + x₀) := fun z ↦ by
      have hd1 : ∀ j : Fin 3, coordPartial j w = fun y ↦ R • coordPartial j u (R • y + x₀) :=
        fun j ↦ by
          ext y i
          have hsc := coordPartial_comp_smul (L := R) (fun v ↦ u (v + x₀)) j y
          change (coordPartial j (fun v ↦ (fun q ↦ u (q + x₀)) (R • v)) y) i = _
          rw [hsc]; simp only [coordPartial_apply, fderiv_comp_add_right]
      have hd2 : ∀ i j : Fin 3, coordPartial i (coordPartial j w) z =
          (R ^ 2) • coordPartial i (coordPartial j u) (R • z + x₀) := fun i j ↦ by
        rw [hd1 j, coordPartial_const_smul]
        have hsc := coordPartial_comp_smul (L := R) (fun v ↦ coordPartial j u (v + x₀)) i z
        change R • coordPartial i (fun y ↦ (fun v ↦ coordPartial j u (v + x₀)) (R • y)) z = _
        rw [hsc, smul_smul, ← sq]
        congr 1
        rw [coordPartial_apply, coordPartial_apply, fderiv_comp_add_right]
      simp only [iteratedGradHSNormSq_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      change ‖coordPartial (α 0) (coordPartial (α 1) w) z‖ ^ 2 =
        R ^ 4 * ‖coordPartial (α 0) (coordPartial (α 1) u) (R • z + x₀)‖ ^ 2
      rw [hd2 (α 0) (α 1), norm_smul, Real.norm_of_nonneg (sq_nonneg R), mul_pow]; ring
    obtain ⟨hB_comp, hB_vol, hB_le⟩ := isCompact_and_volume_shifted_cube hR x₀
    let B := (fun v ↦ v + x₀) '' (R • K)
    have hI2 : ∫ z in K, iteratedGradHSNormSq 2 w z ≤ R * unitSobolevEnergy 2 u := by
      simp_rw [hw_d2]
      rw [integral_const_mul, hcov (iteratedGradHSNormSq 2 u), ← mul_assoc,
        show R ^ 4 * R⁻¹ ^ 3 = R by field_simp]
      have hB_int : ∫ y in B, iteratedGradHSNormSq 2 u y ≤ unitSobolevEnergy 2 u := by
        simpa only [unitSobolevEnergy_def, periodicSobolevEnergy_def, periodicBox_one] using
          hB_le (hu_per.iteratedGradHSNormSq 2) hu_cd.continuous_iteratedGradHSNormSq
            (iteratedGradHSNormSq_nonneg 2 u) hR_half
      exact mul_le_mul_of_nonneg_left hB_int hR.le
    have hcs := setIntegral_rpow_mul_rpow_le_of_isCompact volume (K := B) hB_comp
      (f := fun _ ↦ 1) (g := fun y ↦ ‖u y‖ ^ q) continuousOn_const
      ((hu_cd.continuous.norm.rpow_const fun _ ↦ Or.inr hq0.le).continuousOn)
      (fun _ _ ↦ zero_le_one) (fun _ _ ↦ by positivity) hθ1 hθ2 (by ring)
    have hc : ∫ y in B, (1 : ℝ) ^ (1 - 2 / q) * (‖u y‖ ^ q) ^ (2 / q) = ∫ y in B, ‖u y‖ ^ 2 :=
      setIntegral_congr_fun hB_comp.isClosed.measurableSet fun y _ ↦ by
        rw [Real.one_rpow, one_mul, ← Real.rpow_mul (norm_nonneg _),
          mul_div_cancel₀ _ hq0.ne', Real.rpow_two]
    rw [hc, setIntegral_const, hB_vol, smul_eq_mul, mul_one] at hcs
    have hq_le : ∫ y in B, ‖u y‖ ^ q ≤ unitLpNorm q u ^ q := by
      rw [unitLpNorm_rpow hq0]
      exact hB_le (fun y j ↦ by
        have hp := hu_per y j; simp only [one_smul] at hp ⊢; rw [hp])
        (hu_cd.continuous.norm.rpow_const fun _ ↦ Or.inr hq0.le)
        (fun _ ↦ by positivity) hR_half
    have hI0 : R⁻¹ ^ 3 * ∫ y in B, ‖u y‖ ^ 2 ≤
        8 ^ (1 - 2 / q) * R ^ (-6 / q) * unitLpNorm q u ^ 2 := by
      have hvol : (8 * R ^ 3) ^ (1 - 2 / q) = 8 ^ (1 - 2 / q) * R ^ (3 * (1 - 2 / q)) := by
        rw [Real.mul_rpow (by norm_num) (pow_nonneg hR.le 3), ← Real.rpow_natCast R 3,
          ← Real.rpow_mul hR.le]; norm_num
      have hq_rpow : (∫ y in B, ‖u y‖ ^ q) ^ (2 / q) ≤ unitLpNorm q u ^ 2 :=
        (Real.rpow_le_rpow (integral_nonneg fun _ ↦ by positivity) hq_le hθ2).trans_eq (by
          rw [← Real.rpow_mul (unitLpNorm_nonneg q u), mul_div_cancel₀ _ hq0.ne', Real.rpow_two])
      have hprod : ∫ y in B, ‖u y‖ ^ 2 ≤
          8 ^ (1 - 2 / q) * R ^ (3 * (1 - 2 / q)) * unitLpNorm q u ^ 2 :=
        (hvol ▸ hcs).trans (mul_le_mul_of_nonneg_left hq_rpow (by positivity))
      refine (mul_le_mul_of_nonneg_left hprod (by positivity : 0 ≤ R⁻¹ ^ 3)).trans_eq ?_
      have hR3 : R⁻¹ ^ 3 = R ^ (-3 : ℝ) := by
        rw [inv_pow, ← Real.rpow_natCast R 3, ← Real.rpow_neg hR.le]; norm_num
      rw [hR3, show R ^ (-3 : ℝ) * (8 ^ (1 - 2 / q) * R ^ (3 * (1 - 2 / q)) * unitLpNorm q u ^ 2) =
        8 ^ (1 - 2 / q) * (R ^ (-3 : ℝ) * R ^ (3 * (1 - 2 / q))) * unitLpNorm q u ^ 2 by ring,
        ← Real.rpow_add hR, show (-3 : ℝ) + 3 * (1 - 2 / q) = -6 / q by ring]
    have h0 := hC₁ w hw_cd
    rw [show w 0 = u x₀ by simp [w], hcov fun y ↦ ‖u y‖ ^ 2] at h0
    exact Real.le_sqrt_of_sq_le (h0.trans
      (mul_le_mul_of_nonneg_left (add_le_add hI0 hI2) hC₁_pos.le))
  have hnn : 0 ≤ C₁ * (8 ^ (1 - 2 / q) * R ^ (-6 / q) * unitLpNorm q u ^ 2 +
      R * unitSobolevEnergy 2 u) :=
    mul_nonneg hC₁_pos.le (add_nonneg (by positivity)
      (mul_nonneg hR.le (unitSobolevEnergy_nonneg 2 u)))
  exact (pow_le_pow_left₀ (unitSupNorm_nonneg u) (unitSupNorm_le hpt) 2).trans_eq (Real.sq_sqrt hnn)

private lemma unitSobolevEnergy_one_le_three_mul_two_of_zeroMean {k : ℕ}
    {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin k)}
    (hu_zm : IsPeriodicZeroMean 1 u) (hu_cd : ContDiff ℝ 2 u) :
    unitSobolevEnergy 1 u ≤ 3 * unitSobolevEnergy 2 u := by
  have hlog := periodicSobolevEnergy_sq_le_mul (L := 1) zero_lt_one (r := 1) le_rfl
    hu_zm.isSpatiallyPeriodic hu_cd
  simp only [Nat.sub_self, periodicSobolevEnergy_one] at hlog
  have hp := unitSobolevEnergy_zero_three_le_of_zeroMean hu_zm (hu_cd.of_le one_le_two)
  by_cases h10 : unitSobolevEnergy 1 u = 0
  · rw [h10]; positivity [unitSobolevEnergy_nonneg 2 u]
  · have h1_pos : 0 < unitSobolevEnergy 1 u :=
      lt_of_le_of_ne (unitSobolevEnergy_nonneg 1 u) (Ne.symm h10)
    nlinarith [mul_le_mul_of_nonneg_right hp (unitSobolevEnergy_nonneg 2 u)]

/-- Supercritical three-dimensional `L^∞`–`L^4`–`H^2` interpolation on `unitPeriodicBox 3` for
arbitrary spatial mean. -/
theorem exists_unitSupNorm_three_le_h2_l4 {k : ℕ} :
    ∃ C > 0, ∀ u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin k),
      IsSpatiallyPeriodic 1 u → ContDiff ℝ 2 u →
        unitSupNorm u ≤
          C * ((unitSobolevEnergy 2 u ^ (1 / 2 : ℝ)) ^ (3 / 5 : ℝ) *
            unitLpNorm 4 u ^ (2 / 5 : ℝ) + unitLpNorm 4 u) := by
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := exists_unitSupNorm_sq_le_rescaled_lp (k := k) (q := 4) (by norm_num)
  let C : ℝ := Real.sqrt (C₁ * 16) + 1
  refine ⟨C, by positivity, fun u hu_per hu_cd ↦ ?_⟩
  have hR_bound : ∀ {R : ℝ}, 0 < R → R ≤ 1 / 2 →
      unitSupNorm u ^ 2 ≤
        C₁ * (Real.sqrt 8 * R ^ (-3 / 2 : ℝ) * unitLpNorm 4 u ^ 2 +
          R * unitSobolevEnergy 2 u) := fun {R} hR hR_half ↦ by
    have h := hC₁ u hu_per hu_cd hR hR_half
    rwa [show (1 : ℝ) - 2 / 4 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow,
      show (-6 : ℝ) / 4 = -3 / 2 by norm_num] at h
  set L4 := unitLpNorm 4 u
  set H2 := unitSobolevEnergy 2 u ^ (1 / 2 : ℝ)
  have hL4_nn : 0 ≤ L4 := unitLpNorm_nonneg 4 u
  have hH2_nn : 0 ≤ H2 := Real.rpow_nonneg (unitSobolevEnergy_nonneg 2 u) _
  have hH2_sq : H2 ^ 2 = unitSobolevEnergy 2 u := by
    dsimp [H2]; rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (unitSobolevEnergy_nonneg 2 u)]
    norm_num
  have hsqrt8_le : Real.sqrt 8 ≤ 4 := by rw [Real.sqrt_le_iff]; norm_num
  by_cases hL4_zero : L4 = 0
  · have hsq0 : unitSupNorm u ^ 2 ≤ 0 :=
      nonpos_of_le_mul_small (B := C₁ * unitSobolevEnergy 2 u)
        (mul_nonneg hC₁_pos.le (unitSobolevEnergy_nonneg 2 u)) fun {R} hR hR_half ↦ by
          have hb := hR_bound hR hR_half
          simp only [L4, hL4_zero, zero_pow two_ne_zero, mul_zero, zero_add] at hb
          linarith
    have hsup0 : unitSupNorm u = 0 :=
      le_antisymm (by nlinarith [unitSupNorm_nonneg u]) (unitSupNorm_nonneg u)
    rw [hsup0]; positivity
  · have hL4_pos : 0 < L4 := lt_of_le_of_ne hL4_nn (Ne.symm hL4_zero)
    by_cases hH2_small : H2 ≤ 2 ^ (5 / 4 : ℝ) * L4
    · have hhalf := hR_bound (R := 1 / 2) (by norm_num) le_rfl
      have h1 : (1 / 2 : ℝ) ^ (-3 / 2 : ℝ) = 2 ^ (3 / 2 : ℝ) := by
        rw [one_div, ← Real.rpow_neg_one 2, ← Real.rpow_mul zero_le_two]; norm_num
      have h2_le : (2 : ℝ) ^ (3 / 2 : ℝ) ≤ 3 := by
        have hsq : ((2 : ℝ) ^ (3 / 2 : ℝ)) ^ 2 = 8 := by
          rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul zero_le_two]; norm_num
        nlinarith [Real.rpow_nonneg zero_le_two (3 / 2 : ℝ)]
      have hH2_sq_le : unitSobolevEnergy 2 u ≤ 2 ^ (5 / 2 : ℝ) * L4 ^ 2 := by
        rw [← hH2_sq]
        refine (pow_le_pow_left₀ hH2_nn hH2_small 2).trans_eq ?_
        rw [mul_pow, ← Real.rpow_natCast (2 ^ (5 / 4 : ℝ)) 2, ← Real.rpow_mul zero_le_two]; norm_num
      have h25_le : (1 / 2 : ℝ) * (2 : ℝ) ^ (5 / 2 : ℝ) ≤ 3 := by
        have : (1 / 2 : ℝ) * (2 : ℝ) ^ (5 / 2 : ℝ) = (2 : ℝ) ^ (3 / 2 : ℝ) := by
          rw [show (5 / 2 : ℝ) = 1 + 3 / 2 by norm_num, Real.rpow_add zero_lt_two, Real.rpow_one]
          ring
        linarith
      have hsq_le : unitSupNorm u ^ 2 ≤ C₁ * 16 * L4 ^ 2 := by
        rw [h1] at hhalf
        have hc12 : Real.sqrt 8 * (2 : ℝ) ^ (3 / 2 : ℝ) ≤ 12 :=
          (mul_le_mul hsqrt8_le h2_le (Real.rpow_nonneg zero_le_two _) (by norm_num)).trans_eq
            (by norm_num)
        have ht1 : Real.sqrt 8 * (2 : ℝ) ^ (3 / 2 : ℝ) * L4 ^ 2 ≤ 12 * L4 ^ 2 :=
          mul_le_mul_of_nonneg_right hc12 (sq_nonneg L4)
        have ht2 : (1 / 2 : ℝ) * unitSobolevEnergy 2 u ≤ 3 * L4 ^ 2 := by nlinarith [sq_nonneg L4]
        nlinarith [hhalf, hC₁_pos]
      have hsup_le : unitSupNorm u ≤ Real.sqrt (C₁ * 16) * L4 :=
        (Real.le_sqrt_of_sq_le hsq_le).trans_eq
          (by rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hL4_nn])
      have hterm_nn : 0 ≤ H2 ^ (3 / 5 : ℝ) * L4 ^ (2 / 5 : ℝ) := by positivity
      have hC_ge : Real.sqrt (C₁ * 16) ≤ C := by dsimp [C]; linarith
      calc unitSupNorm u ≤ Real.sqrt (C₁ * 16) * L4 := hsup_le
        _ ≤ C * (H2 ^ (3 / 5 : ℝ) * L4 ^ (2 / 5 : ℝ) + L4) :=
            mul_le_mul hC_ge (by linarith) hL4_nn (by positivity)
    · push Not at hH2_small
      have hH2_pos : 0 < H2 := lt_trans (by positivity) hH2_small
      let R : ℝ := (L4 / H2) ^ (4 / 5 : ℝ)
      have hR_pos : 0 < R := Real.rpow_pos_of_pos (div_pos hL4_pos hH2_pos) _
      have hR_half : R ≤ 1 / 2 := by
        have hdiv : L4 / H2 ≤ (2 : ℝ) ^ (-5 / 4 : ℝ) := by
          rw [div_le_iff₀ hH2_pos]
          have : (2 : ℝ) ^ (-5 / 4 : ℝ) * (2 : ℝ) ^ (5 / 4 : ℝ) = 1 := by
            rw [← Real.rpow_add zero_lt_two]; norm_num
          nlinarith [Real.rpow_pos_of_pos zero_lt_two (-5 / 4 : ℝ)]
        refine (Real.rpow_le_rpow (div_nonneg hL4_nn hH2_pos.le) hdiv (by norm_num)).trans_eq ?_
        rw [← Real.rpow_mul zero_le_two, show (-5 / 4 : ℝ) * (4 / 5) = -1 by norm_num,
          Real.rpow_neg_one, one_div]
      have hopt := hR_bound hR_pos hR_half
      have ht1 : R ^ (-3 / 2 : ℝ) * L4 ^ 2 = H2 ^ (6 / 5 : ℝ) * L4 ^ (4 / 5 : ℝ) := by
        dsimp [R]
        rw [← Real.rpow_mul (div_nonneg hL4_nn hH2_pos.le),
          show (4 / 5 : ℝ) * (-3 / 2) = -(6 / 5) by norm_num,
          Real.rpow_neg (div_nonneg hL4_nn hH2_pos.le), Real.div_rpow hL4_nn hH2_pos.le, inv_div,
          div_mul_eq_mul_div, mul_div_assoc]
        congr 1; rw [← Real.rpow_natCast L4 2, ← Real.rpow_sub hL4_pos]; norm_num
      have ht2 : R * unitSobolevEnergy 2 u = H2 ^ (6 / 5 : ℝ) * L4 ^ (4 / 5 : ℝ) := by
        rw [← hH2_sq]; dsimp [R]
        rw [Real.div_rpow hL4_nn hH2_pos.le, div_mul_eq_mul_div, mul_div_assoc, mul_comm (L4 ^ _)]
        congr 1; rw [← Real.rpow_natCast H2 2, ← Real.rpow_sub hH2_pos]; norm_num
      rw [mul_assoc (Real.sqrt 8), ht1, ht2] at hopt
      have hsq_le : unitSupNorm u ^ 2 ≤ C₁ * 16 * (H2 ^ (3 / 5 : ℝ) * L4 ^ (2 / 5 : ℝ)) ^ 2 := by
        have hP_sq : (H2 ^ (3 / 5 : ℝ) * L4 ^ (2 / 5 : ℝ)) ^ 2 =
            H2 ^ (6 / 5 : ℝ) * L4 ^ (4 / 5 : ℝ) := by
          rw [mul_pow, ← Real.rpow_natCast (H2 ^ _) 2, ← Real.rpow_natCast (L4 ^ _) 2,
            ← Real.rpow_mul hH2_nn, ← Real.rpow_mul hL4_nn]; norm_num
        rw [hP_sq]
        have hP_nn : 0 ≤ H2 ^ (6 / 5 : ℝ) * L4 ^ (4 / 5 : ℝ) := by positivity
        have hinner : Real.sqrt 8 * (H2 ^ (6 / 5 : ℝ) * L4 ^ (4 / 5 : ℝ)) +
            H2 ^ (6 / 5 : ℝ) * L4 ^ (4 / 5 : ℝ) ≤ 16 * (H2 ^ (6 / 5 : ℝ) * L4 ^ (4 / 5 : ℝ)) := by
          nlinarith
        exact hopt.trans ((mul_le_mul_of_nonneg_left hinner hC₁_pos.le).trans_eq (by ring))
      have hsup_le : unitSupNorm u ≤
          Real.sqrt (C₁ * 16) * (H2 ^ (3 / 5 : ℝ) * L4 ^ (2 / 5 : ℝ)) :=
        (Real.le_sqrt_of_sq_le hsq_le).trans_eq
          (by rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)])
      have hC_ge : Real.sqrt (C₁ * 16) ≤ C := by dsimp [C]; linarith
      calc unitSupNorm u ≤ Real.sqrt (C₁ * 16) * (H2 ^ (3 / 5 : ℝ) * L4 ^ (2 / 5 : ℝ)) := hsup_le
        _ ≤ C * (H2 ^ (3 / 5 : ℝ) * L4 ^ (2 / 5 : ℝ) + L4) :=
            mul_le_mul hC_ge (by linarith) (by positivity) (by positivity)

/-- Homogeneous zero-mean supercritical three-dimensional `L^∞`–`L^4`–`H^2` interpolation on
`unitPeriodicBox 3`. -/
theorem exists_unitSupNorm_three_le_h2_l4_of_zeroMean {k : ℕ} :
    ∃ C > 0, ∀ u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin k),
      IsPeriodicZeroMean 1 u → ContDiff ℝ 2 u →
        unitSupNorm u ≤
          C * (unitSobolevEnergy 2 u ^ (1 / 2 : ℝ)) ^ (3 / 5 : ℝ) *
            unitLpNorm 4 u ^ (2 / 5 : ℝ) := by
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := exists_unitSupNorm_three_le_h2_l4 (k := k)
  obtain ⟨C₆, hC₆_pos, hC₆⟩ := exists_unitLpNorm_six_three_le_of_zeroMean (k := k)
  let K : ℝ := 1 + (C₆ * Real.sqrt 3) ^ (3 / 5 : ℝ)
  refine ⟨C₁ * K, by positivity, fun u hu_zm hu_cd ↦ ?_⟩
  have hl4_le_l6 : unitLpNorm 4 u ≤ unitLpNorm 6 u := by
    have hcs := setIntegral_rpow_mul_rpow_le_of_isCompact volume
      (K := unitPeriodicBox 3) (isCompact_unitPeriodicBox 3)
      (f := fun y ↦ ‖u y‖ ^ (6 : ℝ)) (g := fun _ ↦ 1)
      ((hu_cd.continuous.norm.rpow_const fun _ ↦ Or.inr (by norm_num)).continuousOn)
      continuousOn_const (fun _ _ ↦ by positivity) (fun _ _ ↦ zero_le_one)
      (by norm_num : (0 : ℝ) ≤ 2 / 3) (by norm_num : (0 : ℝ) ≤ 1 / 3) (by norm_num)
    have hc : ∫ y in unitPeriodicBox 3, (‖u y‖ ^ (6 : ℝ)) ^ (2 / 3 : ℝ) * (1 : ℝ) ^ (1 / 3 : ℝ) =
        ∫ y in unitPeriodicBox 3, ‖u y‖ ^ (4 : ℝ) :=
      setIntegral_congr_fun (measurableSet_unitPeriodicBox 3) fun y _ ↦ by
        rw [Real.one_rpow, mul_one, ← Real.rpow_mul (norm_nonneg _)]; norm_num
    rw [hc, setIntegral_const, volume_unitPeriodicBox, smul_eq_mul, mul_one, Real.one_rpow,
      mul_one] at hcs
    rw [unitLpNorm_def, periodicLpNorm_def, unitLpNorm_def, periodicLpNorm_def, periodicBox_one]
    exact (Real.rpow_le_rpow (integral_nonneg fun _ ↦ by positivity) hcs (by norm_num)).trans_eq
      (by rw [← Real.rpow_mul (integral_nonneg fun _ ↦ by positivity)]; norm_num)
  have hl4_le_h2 : unitLpNorm 4 u ≤ C₆ * Real.sqrt 3 * (unitSobolevEnergy 2 u ^ (1 / 2 : ℝ)) := by
    calc unitLpNorm 4 u ≤ unitLpNorm 6 u := hl4_le_l6
      _ ≤ C₆ * Real.sqrt (unitSobolevEnergy 1 u) := hC₆ u hu_zm (hu_cd.of_le one_le_two)
      _ ≤ C₆ * (Real.sqrt 3 * Real.sqrt (unitSobolevEnergy 2 u)) :=
          mul_le_mul_of_nonneg_left
            ((Real.sqrt_le_sqrt (unitSobolevEnergy_one_le_three_mul_two_of_zeroMean hu_zm hu_cd))
              |>.trans_eq (Real.sqrt_mul (by positivity) _)) hC₆_pos.le
      _ = C₆ * Real.sqrt 3 * (unitSobolevEnergy 2 u ^ (1 / 2 : ℝ)) := by
          rw [Real.sqrt_eq_rpow (unitSobolevEnergy 2 u)]; ring
  have hH2_nn : 0 ≤ unitSobolevEnergy 2 u ^ (1 / 2 : ℝ) :=
    Real.rpow_nonneg (unitSobolevEnergy_nonneg 2 u) _
  have habs : unitLpNorm 4 u ≤
      (C₆ * Real.sqrt 3) ^ (3 / 5 : ℝ) *
        ((unitSobolevEnergy 2 u ^ (1 / 2 : ℝ)) ^ (3 / 5 : ℝ) * unitLpNorm 4 u ^ (2 / 5 : ℝ)) := by
    have hpow := Real.rpow_le_rpow (unitLpNorm_nonneg 4 u) hl4_le_h2 (by norm_num : (0 : ℝ) ≤ 3 / 5)
    rw [Real.mul_rpow (by positivity) hH2_nn] at hpow
    have hmul := mul_le_mul_of_nonneg_right hpow
      (Real.rpow_nonneg (unitLpNorm_nonneg 4 u) (2 / 5 : ℝ))
    rw [← Real.rpow_add_of_nonneg (unitLpNorm_nonneg 4 u) (by norm_num) (by norm_num),
      show (3 / 5 : ℝ) + 2 / 5 = 1 by norm_num, Real.rpow_one] at hmul
    exact hmul.trans_eq (by ring)
  calc unitSupNorm u
      ≤ C₁ * ((unitSobolevEnergy 2 u ^ (1 / 2 : ℝ)) ^ (3 / 5 : ℝ) *
          unitLpNorm 4 u ^ (2 / 5 : ℝ) + unitLpNorm 4 u) := hC₁ u hu_zm.isSpatiallyPeriodic hu_cd
    _ ≤ C₁ * K * (unitSobolevEnergy 2 u ^ (1 / 2 : ℝ)) ^ (3 / 5 : ℝ) *
          unitLpNorm 4 u ^ (2 / 5 : ℝ) := by dsimp [K]; nlinarith [hC₁_pos, habs]

private lemma unitLpNorm_two_mul_le_sup_l4 {k : ℕ} {m : ℝ} (hm : 2 < m)
    {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin k)} (hu_cd : Continuous u) :
    unitLpNorm (2 * m) u ≤ unitSupNorm u ^ (1 - 2 / m) * unitLpNorm 4 u ^ (2 / m) := by
  have hm_pos : 0 < m := by linarith
  have h2m_pos : 0 < 2 * m := by linarith
  have h2m4 : 0 < 2 * m - 4 := by linarith
  have hint : ∫ x in unitPeriodicBox 3, ‖u x‖ ^ (2 * m) ≤
      unitSupNorm u ^ (2 * m - 4) * unitLpNorm 4 u ^ (4 : ℝ) := by
    rw [unitLpNorm_rpow (by norm_num : (0 : ℝ) < 4), ← integral_const_mul]
    refine setIntegral_mono_on
      ((hu_cd.norm.rpow_const fun _ ↦ Or.inr h2m_pos.le).continuousOn.integrableOn_compact
        (isCompact_unitPeriodicBox 3))
      ((continuous_const.mul (hu_cd.norm.rpow_const fun _ ↦ Or.inr (by norm_num))).continuousOn
        |>.integrableOn_compact (isCompact_unitPeriodicBox 3))
      (measurableSet_unitPeriodicBox 3) fun x hx ↦ ?_
    have hsplit : ‖u x‖ ^ (2 * m) = ‖u x‖ ^ (2 * m - 4) * ‖u x‖ ^ (4 : ℝ) := by
      rw [← Real.rpow_add_of_nonneg (norm_nonneg _) h2m4.le (by norm_num),
        show 2 * m - 4 + 4 = 2 * m by ring]
    rw [hsplit]
    have hmem : ‖u x‖ ≤ unitSupNorm u := by
      simpa [periodicSupNorm_one, periodicBox_one] using norm_le_periodicSupNorm_of_mem hu_cd hx
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow (norm_nonneg _) hmem h2m4.le) (by positivity)
  rw [unitLpNorm_def, periodicLpNorm_def, periodicBox_one]
  refine (Real.rpow_le_rpow (integral_nonneg fun _ ↦ by positivity) hint
    (by positivity)).trans_eq ?_
  rw [Real.mul_rpow (Real.rpow_nonneg (unitSupNorm_nonneg u) _)
      (Real.rpow_nonneg (unitLpNorm_nonneg 4 u) _),
    ← Real.rpow_mul (unitSupNorm_nonneg u), ← Real.rpow_mul (unitLpNorm_nonneg 4 u)]
  congr 1 <;> (congr 1; field_simp; ring)

/-- Homogeneous zero-mean three-dimensional `L^{2m}`–`L^4`–`H^2` interpolation on
`unitPeriodicBox 3` for real `m > 2`, with constant `C` independent of `m`. -/
theorem exists_unitLpNorm_two_mul_three_le_h2_l4_of_zeroMean {k : ℕ} :
    ∃ C > 0, ∀ {m : ℝ}, 2 < m →
      ∀ u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin k),
        IsPeriodicZeroMean 1 u → ContDiff ℝ 2 u →
          let a : ℝ := 3 * (m - 2) / (5 * m)
          unitLpNorm (2 * m) u ≤
            C ^ (1 - 2 / m) * (unitSobolevEnergy 2 u ^ (1 / 2 : ℝ)) ^ a *
              unitLpNorm 4 u ^ (1 - a) := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := exists_unitSupNorm_three_le_h2_l4_of_zeroMean (k := k)
  refine ⟨C₀, hC₀_pos, fun {m} hm u hu_zm hu_cd ↦ ?_⟩
  intro a
  have hm_pos : 0 < m := by linarith
  have hθ : 0 ≤ 1 - 2 / m := by rw [sub_nonneg, div_le_one hm_pos]; exact hm.le
  have hsup := Real.rpow_le_rpow (unitSupNorm_nonneg u) (hC₀ u hu_zm hu_cd) hθ
  have hH2_nn : 0 ≤ unitSobolevEnergy 2 u ^ (1 / 2 : ℝ) :=
    Real.rpow_nonneg (unitSobolevEnergy_nonneg 2 u) _
  have hL4_nn : 0 ≤ unitLpNorm 4 u := unitLpNorm_nonneg 4 u
  calc unitLpNorm (2 * m) u
      ≤ unitSupNorm u ^ (1 - 2 / m) * unitLpNorm 4 u ^ (2 / m) :=
        unitLpNorm_two_mul_le_sup_l4 hm hu_cd.continuous
    _ ≤ (C₀ * (unitSobolevEnergy 2 u ^ (1 / 2 : ℝ)) ^ (3 / 5 : ℝ) *
          unitLpNorm 4 u ^ (2 / 5 : ℝ)) ^ (1 - 2 / m) * unitLpNorm 4 u ^ (2 / m) :=
        mul_le_mul_of_nonneg_right hsup (by positivity)
    _ = C₀ ^ (1 - 2 / m) * (unitSobolevEnergy 2 u ^ (1 / 2 : ℝ)) ^ a *
          unitLpNorm 4 u ^ (1 - a) := by
        rw [Real.mul_rpow (by positivity) (by positivity),
          Real.mul_rpow hC₀_pos.le (by positivity), ← Real.rpow_mul hH2_nn, ← Real.rpow_mul hL4_nn,
          mul_assoc, ← Real.rpow_add_of_nonneg hL4_nn (mul_nonneg (by norm_num) hθ) (by positivity)]
        have ha1 : (3 / 5 : ℝ) * (1 - 2 / m) = a := by dsimp [a]; field_simp
        have ha2 : (2 / 5 : ℝ) * (1 - 2 / m) + 2 / m = 1 - a := by dsimp [a]; field_simp; ring
        rw [ha1, ha2, mul_assoc]

/-- Arbitrary-mean three-dimensional `L^{2m}`–`L^4`–`H^2` interpolation on `unitPeriodicBox 3` for
real `m > 2`, with constant `C` independent of `m`. -/
theorem exists_unitLpNorm_two_mul_three_le_h2_l4 {k : ℕ} :
    ∃ C > 0, ∀ {m : ℝ}, 2 < m →
      ∀ u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin k),
        IsSpatiallyPeriodic 1 u → ContDiff ℝ 2 u →
          let a : ℝ := 3 * (m - 2) / (5 * m)
          unitLpNorm (2 * m) u ≤
            C ^ (1 - 2 / m) * ((unitSobolevEnergy 2 u ^ (1 / 2 : ℝ)) ^ a *
              unitLpNorm 4 u ^ (1 - a) + unitLpNorm 4 u) := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := exists_unitSupNorm_three_le_h2_l4 (k := k)
  let C : ℝ := max C₀ 1
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, fun {m} hm u hu_per hu_cd ↦ ?_⟩
  intro a
  have hm_pos : 0 < m := by linarith
  have hθ0 : 0 ≤ 1 - 2 / m := by rw [sub_nonneg, div_le_one hm_pos]; exact hm.le
  have hθ1 : 1 - 2 / m ≤ 1 := by linarith [div_pos zero_lt_two hm_pos]
  have hH2_nn : 0 ≤ unitSobolevEnergy 2 u ^ (1 / 2 : ℝ) :=
    Real.rpow_nonneg (unitSobolevEnergy_nonneg 2 u) _
  have hL4_nn : 0 ≤ unitLpNorm 4 u := unitLpNorm_nonneg 4 u
  have hsup_le : unitSupNorm u ≤
      C * ((unitSobolevEnergy 2 u ^ (1 / 2 : ℝ)) ^ (3 / 5 : ℝ) *
        unitLpNorm 4 u ^ (2 / 5 : ℝ) + unitLpNorm 4 u) :=
    (hC₀ u hu_per hu_cd).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  have hpow : unitSupNorm u ^ (1 - 2 / m) ≤
      C ^ (1 - 2 / m) * (((unitSobolevEnergy 2 u ^ (1 / 2 : ℝ)) ^ (3 / 5 : ℝ) *
        unitLpNorm 4 u ^ (2 / 5 : ℝ)) ^ (1 - 2 / m) + unitLpNorm 4 u ^ (1 - 2 / m)) := by
    refine (Real.rpow_le_rpow (unitSupNorm_nonneg u) hsup_le hθ0).trans ?_
    rw [Real.mul_rpow hC_pos.le (by positivity)]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_add_le_add_rpow (by positivity) hL4_nn hθ0 hθ1) (by positivity)
  calc unitLpNorm (2 * m) u
      ≤ unitSupNorm u ^ (1 - 2 / m) * unitLpNorm 4 u ^ (2 / m) :=
        unitLpNorm_two_mul_le_sup_l4 hm hu_cd.continuous
    _ ≤ (C ^ (1 - 2 / m) * (((unitSobolevEnergy 2 u ^ (1 / 2 : ℝ)) ^ (3 / 5 : ℝ) *
          unitLpNorm 4 u ^ (2 / 5 : ℝ)) ^ (1 - 2 / m) +
          unitLpNorm 4 u ^ (1 - 2 / m))) * unitLpNorm 4 u ^ (2 / m) :=
        mul_le_mul_of_nonneg_right hpow (by positivity)
    _ = C ^ (1 - 2 / m) * ((unitSobolevEnergy 2 u ^ (1 / 2 : ℝ)) ^ a *
          unitLpNorm 4 u ^ (1 - a) + unitLpNorm 4 u) := by
        rw [mul_assoc, add_mul, Real.mul_rpow (by positivity) (by positivity),
          ← Real.rpow_mul hH2_nn, ← Real.rpow_mul hL4_nn, mul_assoc,
          ← Real.rpow_add_of_nonneg hL4_nn (mul_nonneg (by norm_num) hθ0) (by positivity),
          ← Real.rpow_add_of_nonneg hL4_nn hθ0 (by positivity)]
        have ha1 : (3 / 5 : ℝ) * (1 - 2 / m) = a := by dsimp [a]; field_simp
        have ha2 : (2 / 5 : ℝ) * (1 - 2 / m) + 2 / m = 1 - a := by dsimp [a]; field_simp; ring
        rw [ha1, ha2, show 1 - 2 / m + 2 / m = 1 by ring, Real.rpow_one]

end ThreeDimMorreyInterp

end PeriodicBox
