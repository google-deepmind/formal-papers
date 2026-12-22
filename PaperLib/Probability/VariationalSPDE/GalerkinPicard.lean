module

public import PaperLib.Probability.VariationalSPDE.CylindricalIto

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-!
# Globally Lipschitz Hilbert-Space SDEs via Picard Iteration

Establishes `ProbabilityTheory.exists_globalLipschitz_hilbert_sde`: strong existence via Picard
iteration for globally bounded, globally Lipschitz Hilbert-space SDEs driven by a normal
cylindrical Brownian motion.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped NNReal ENNReal InnerProductSpace Topology Interval

namespace ProbabilityTheory

/-! ### Elementary integral and continuity helpers -/

section Helpers

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω} [NormedAddCommGroup E]

private lemma isCompact_Iic_nnreal (T : ℝ≥0) : IsCompact (Iic T) := by
  rw [← Set.Icc_bot]; exact isCompact_Icc

private lemma sSup_norm_image_Iic_nonneg {T : ℝ≥0} (f : ℝ≥0 → E) :
    0 ≤ sSup ((fun t : ℝ≥0 ↦ ‖f t‖) '' Iic T) :=
  Real.sSup_nonneg fun _ ⟨_, _, hr⟩ ↦ hr ▸ norm_nonneg _

private lemma continuousOn_setIntegral_Icc_nnreal [NormedSpace ℝ E] {T : ℝ≥0} {g : ℝ → E}
    (hg : IntegrableOn g (Icc (0 : ℝ) T)) :
    ContinuousOn (fun t : ℝ≥0 ↦ ∫ s in Icc (0 : ℝ) t, g s) (Iic T) := by
  have hInt : IntervalIntegrable g volume (0 : ℝ) (T : ℝ) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le T.val_nonneg).mpr hg
  have hcontR : ContinuousOn (fun x : ℝ ↦ ∫ s in (0 : ℝ)..x, g s) (Icc (0 : ℝ) T) := by
    have h := intervalIntegral.continuousOn_primitive_interval' hInt
      (left_mem_uIcc (a := (0 : ℝ)) (b := (T : ℝ)))
    rwa [uIcc_of_le (NNReal.coe_nonneg T)] at h
  have hcomp : ContinuousOn (fun t : ℝ≥0 ↦ ∫ s in (0 : ℝ)..(t : ℝ), g s) (Iic T) :=
    hcontR.comp NNReal.continuous_coe.continuousOn fun t ht ↦ ⟨t.val_nonneg, by exact_mod_cast ht⟩
  refine hcomp.congr fun t _ ↦ ?_
  dsimp only
  rw [integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le (NNReal.coe_nonneg t)]

private lemma stronglyMeasurable_eval_of_progressive {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0}
    {f : ℝ≥0 → Ω → E} (hf : IsStronglyProgressiveOn ℱ T f) (ω : Ω) :
    AEStronglyMeasurable (fun s : ℝ ↦ f s.toNNReal ω) (volume.restrict (Icc (0 : ℝ) T)) := by
  let φ : ℝ → Iic T × Ω := fun s ↦ (⟨min s.toNNReal T, min_le_right _ _⟩, ω)
  have hφ : @Measurable ℝ (Iic T × Ω) inferInstance
      (Subtype.instMeasurableSpace.prod (ℱ T)) φ :=
    ((continuous_real_toNNReal.measurable.min measurable_const).subtype_mk).prodMk
      measurable_const
  have hsm : StronglyMeasurable (fun s : ℝ ↦ f (min s.toNNReal T) ω) :=
    (hf T le_rfl).comp_measurable hφ
  refine hsm.aestronglyMeasurable.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  rw [min_eq_left (Real.toNNReal_le_iff_le_coe.mpr hs.2)]

private lemma integrableOn_of_progressive_bound {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0}
    {f : ℝ≥0 → Ω → E} (hf : IsStronglyProgressiveOn ℱ T f) {C : ℝ}
    (hbd : ∀ s ≤ T, ∀ ω, ‖f s ω‖ ≤ C) (ω : Ω) :
    IntegrableOn (fun s : ℝ ↦ f s.toNNReal ω) (Icc (0 : ℝ) T) := by
  refine (integrableOn_const (C := C) measure_Icc_lt_top.ne).mono'
    (stronglyMeasurable_eval_of_progressive hf ω) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  exact hbd s.toNNReal (Real.toNNReal_le_iff_le_coe.mpr hs.2) ω

private lemma isStronglyProgressiveOn_comp_caratheodory
    {F : Type*} [NormedAddCommGroup F] {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0}
    {G : ℝ≥0 → Ω → E → F} {X : ℝ≥0 → Ω → E}
    (hG_prog : ∀ x : E, IsStronglyProgressiveOn ℱ T (fun t ω ↦ G t ω x))
    (hG_cont : ∀ t ≤ T, ∀ ω, Continuous (G t ω))
    (hX_prog : IsStronglyProgressiveOn ℱ T X) :
    IsStronglyProgressiveOn ℱ T (fun t ω ↦ G t ω (X t ω)) := by
  intro t ht
  let _ : MeasurableSpace (Iic t × Ω) := Subtype.instMeasurableSpace.prod (ℱ t)
  have hX : StronglyMeasurable (fun p : Iic t × Ω ↦ X p.1 p.2) := hX_prog t ht
  refine stronglyMeasurable_of_tendsto atTop
    (f := fun n (p : Iic t × Ω) ↦ G p.1 p.2 (hX.approx n p)) (fun n ↦ ?_) ?_
  · have heq : (fun p : Iic t × Ω ↦ G p.1 p.2 (hX.approx n p)) =
        fun p ↦ ∑ x ∈ (hX.approx n).range,
          ((hX.approx n) ⁻¹' {x}).indicator (fun q : Iic t × Ω ↦ G q.1 q.2 x) p := by
      funext p
      rw [Finset.sum_eq_single (hX.approx n p)]
      · rw [Set.indicator_of_mem (Set.mem_preimage.mpr (Set.mem_singleton _))]
      · intro x _ hne
        exact Set.indicator_of_notMem (by simp [Ne.symm hne]) _
      · intro hnm
        exact (hnm ((hX.approx n).mem_range_self p)).elim
    rw [heq]
    exact Finset.stronglyMeasurable_fun_sum _ fun x _ ↦
      (hG_prog x t ht).indicator ((hX.approx n).measurableSet_fiber x)
  · rw [tendsto_pi_nhds]
    intro p
    exact (hG_cont p.1 (p.1.property.trans ht) p.2).continuousAt.tendsto.comp (hX.tendsto_approx p)

private lemma sq_setIntegral_Icc_le_mul {t : ℝ≥0} {g : ℝ → ℝ}
    (hg : IntegrableOn g (Icc (0 : ℝ) t)) (hg2 : IntegrableOn (fun s ↦ g s ^ 2) (Icc (0 : ℝ) t)) :
    (∫ s in Icc (0 : ℝ) t, g s) ^ 2 ≤ (t : ℝ) * ∫ s in Icc (0 : ℝ) t, g s ^ 2 := by
  rcases eq_or_lt_of_le (NNReal.coe_nonneg t) with ht0 | htpos
  · have hvol : volume (Icc (0 : ℝ) t) = 0 := by rw [← ht0, Real.volume_Icc, sub_self]; simp
    simp [Measure.restrict_eq_zero.mpr hvol]
  · let c : ℝ := (∫ s in Icc (0 : ℝ) t, g s) / (t : ℝ)
    have hnn : 0 ≤ ∫ s in Icc (0 : ℝ) t, (g s - c) ^ 2 :=
      setIntegral_nonneg measurableSet_Icc fun _ _ ↦ sq_nonneg _
    have hexp : (fun s : ℝ ↦ (g s - c) ^ 2) =
        fun s ↦ g s ^ 2 - (2 * c) * g s + c ^ 2 := by
      funext s; ring
    have hconst : IntegrableOn (fun _ : ℝ ↦ c ^ 2) (Icc (0 : ℝ) t) :=
      integrableOn_const measure_Icc_lt_top.ne
    have hval : ∫ s in Icc (0 : ℝ) t, (g s - c) ^ 2 =
        (∫ s in Icc (0 : ℝ) t, g s ^ 2) - (2 * c) * (∫ s in Icc (0 : ℝ) t, g s) +
          (t : ℝ) * c ^ 2 := by
      rw [hexp, integral_add (hg2.fun_sub (hg.const_mul (2 * c))) hconst,
        integral_sub hg2 (hg.const_mul (2 * c)), integral_const_mul,
        setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc, sub_zero,
        ENNReal.toReal_ofReal (NNReal.coe_nonneg t)]
    rw [hval] at hnn
    have hmul : (t : ℝ) * c = ∫ s in Icc (0 : ℝ) t, g s := mul_div_cancel₀ _ htpos.ne'
    have hcalc : (t : ℝ) * ((∫ s in Icc (0 : ℝ) t, g s ^ 2) -
        (2 * c) * (∫ s in Icc (0 : ℝ) t, g s) + (t : ℝ) * c ^ 2) =
        (t : ℝ) * (∫ s in Icc (0 : ℝ) t, g s ^ 2) - (∫ s in Icc (0 : ℝ) t, g s) ^ 2 := by
      have hsq : ((t : ℝ) * c) ^ 2 = (∫ s in Icc (0 : ℝ) t, g s) ^ 2 := by rw [hmul]
      nlinarith
    have hprod : 0 ≤ (t : ℝ) * ((∫ s in Icc (0 : ℝ) t, g s ^ 2) -
        (2 * c) * (∫ s in Icc (0 : ℝ) t, g s) + (t : ℝ) * c ^ 2) :=
      mul_nonneg htpos.le hnn
    linarith

private lemma sum_sq_le_two_mul_sum_pow_two_mul_sq (m : ℕ) (a : ℕ → ℝ) :
    (∑ k ∈ Finset.range m, a k) ^ 2 ≤
      2 * ∑ k ∈ Finset.range m, (2 : ℝ) ^ k * a k ^ 2 := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range m)
    (fun k ↦ (1 / Real.sqrt 2) ^ k) (fun k ↦ (Real.sqrt 2) ^ k * a k)
  have hprod : ∑ k ∈ Finset.range m, (1 / Real.sqrt 2) ^ k * ((Real.sqrt 2) ^ k * a k) =
      ∑ k ∈ Finset.range m, a k := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← mul_assoc, ← mul_pow, one_div_mul_cancel (Real.sqrt_ne_zero'.mpr two_pos), one_pow,
      one_mul]
  have hsq1 : ∑ k ∈ Finset.range m, ((1 / Real.sqrt 2) ^ k) ^ 2 =
      ∑ k ∈ Finset.range m, (1 / 2 : ℝ) ^ k := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← pow_mul, mul_comm k 2, pow_mul, div_pow, one_pow, Real.sq_sqrt zero_le_two]
  have hsq2 : ∑ k ∈ Finset.range m, ((Real.sqrt 2) ^ k * a k) ^ 2 =
      ∑ k ∈ Finset.range m, (2 : ℝ) ^ k * a k ^ 2 := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mul_pow, ← pow_mul, mul_comm k 2, pow_mul, Real.sq_sqrt zero_le_two]
  have hgeom : ∑ k ∈ Finset.range m, (1 / 2 : ℝ) ^ k ≤ 2 := by
    rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
    have hnn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ m := by positivity
    have hdiv : ((1 / 2 : ℝ) ^ m - 1) / (1 / 2 - 1) = 2 - 2 * (1 / 2 : ℝ) ^ m := by ring
    linarith
  rw [hprod, hsq1, hsq2] at hcs
  exact hcs.trans (mul_le_mul_of_nonneg_right hgeom
    (Finset.sum_nonneg fun k _ ↦ by positivity))

private lemma integral_pow_Icc (t : ℝ≥0) (k : ℕ) :
    ∫ s in Icc (0 : ℝ) t, s ^ k = (t : ℝ) ^ (k + 1) / (k + 1 : ℝ) := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (NNReal.coe_nonneg t),
    integral_pow, zero_pow (Nat.succ_ne_zero k), sub_zero]

private lemma integral_setIntegral_swap_progressive_nonneg {ℱ : Filtration ℝ≥0 mΩ}
    {P : Measure Ω} [IsProbabilityMeasure P] {T t : ℝ≥0} (ht : t ≤ T)
    {g : ℝ≥0 → Ω → ℝ} (hg_prog : IsStronglyProgressiveOn ℱ T g)
    (hg_nn : ∀ s ≤ T, ∀ ω, 0 ≤ g s ω)
    {G : Ω → ℝ} (hG_int : Integrable G P) (hG_bd : ∀ s ≤ T, ∀ ω, g s ω ≤ G ω) :
    (∫ ω, (∫ s in Icc (0 : ℝ) t, g s.toNNReal ω) ∂P) =
      ∫ s in Icc (0 : ℝ) t, (∫ ω, g s.toNNReal ω ∂P) := by
  have hsub : Icc (0 : ℝ) t ⊆ Icc (0 : ℝ) T := Icc_subset_Icc_right (NNReal.coe_le_coe.mpr ht)
  let F : Ω × ℝ → ℝ := fun q ↦ (Icc (0 : ℝ) T).indicator (fun s ↦ g s.toNNReal q.1) q.2
  have hF_sm : StronglyMeasurable F :=
    hg_prog.stronglyMeasurable_indicator_Icc.comp_measurable measurable_swap
  have hF_int : Integrable F (P.prod (volume.restrict (Icc (0 : ℝ) t))) := by
    rw [integrable_prod_iff hF_sm.aestronglyMeasurable]
    refine ⟨Eventually.of_forall fun ω ↦ ?_, ?_⟩
    · refine (integrableOn_const (C := G ω) measure_Icc_lt_top.ne).mono'
        ((hF_sm.comp_measurable (measurable_const.prodMk measurable_id)).aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      have hsT : s.toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.mpr (hsub hs).2
      dsimp only [F]
      rw [Set.indicator_of_mem (hsub hs), Real.norm_of_nonneg (hg_nn s.toNNReal hsT ω)]
      exact hG_bd s.toNNReal hsT ω
    · have hmeas_n : AEStronglyMeasurable
          (fun ω ↦ ∫ s in Icc (0 : ℝ) t, ‖F (ω, s)‖) P :=
        hF_sm.norm.aestronglyMeasurable.integral_prod_right'
      refine (hG_int.const_mul (t : ℝ)).mono' hmeas_n ?_
      filter_upwards with ω
      have hle : ∫ s in Icc (0 : ℝ) t, ‖F (ω, s)‖ ≤ ∫ _ in Icc (0 : ℝ) t, G ω := by
        refine setIntegral_mono_on ?_ (integrableOn_const measure_Icc_lt_top.ne)
          measurableSet_Icc fun s hs ↦ ?_
        · refine (integrableOn_const (C := G ω) measure_Icc_lt_top.ne).mono'
            ((hF_sm.norm.comp_measurable
              (measurable_const.prodMk measurable_id)).aestronglyMeasurable) ?_
          filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
          have hsT : s.toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.mpr (hsub hs).2
          rw [norm_norm]
          dsimp only [F]
          rw [Set.indicator_of_mem (hsub hs), Real.norm_of_nonneg (hg_nn s.toNNReal hsT ω)]
          exact hG_bd s.toNNReal hsT ω
        · have hsT : s.toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.mpr (hsub hs).2
          dsimp only [F]
          rw [Set.indicator_of_mem (hsub hs), Real.norm_of_nonneg (hg_nn s.toNNReal hsT ω)]
          exact hG_bd s.toNNReal hsT ω
      rw [Real.norm_of_nonneg (setIntegral_nonneg measurableSet_Icc fun _ _ ↦ norm_nonneg _)]
      refine hle.trans_eq ?_
      rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc, sub_zero,
        ENNReal.toReal_ofReal (NNReal.coe_nonneg t)]
  have hswap := integral_integral_swap (f := fun ω s ↦ F (ω, s)) hF_int
  have hlhs : (∫ ω, (∫ s in Icc (0 : ℝ) t, F (ω, s)) ∂P) =
      ∫ ω, (∫ s in Icc (0 : ℝ) t, g s.toNNReal ω) ∂P :=
    integral_congr_ae (Eventually.of_forall fun ω ↦
      setIntegral_congr_fun measurableSet_Icc fun s hs ↦ Set.indicator_of_mem (hsub hs) _)
  have hrhs : (∫ s in Icc (0 : ℝ) t, (∫ ω, F (ω, s) ∂P)) =
      ∫ s in Icc (0 : ℝ) t, (∫ ω, g s.toNNReal ω ∂P) :=
    setIntegral_congr_fun measurableSet_Icc fun s hs ↦
      integral_congr_ae (Eventually.of_forall fun _ ↦ Set.indicator_of_mem (hsub hs) _)
  exact hlhs.symm.trans (hswap.trans hrhs)

end Helpers

/-! ### Section 1: Globally Lipschitz Hilbert-space SDEs via Picard iteration -/

section GlobalLipschitzSDE

variable {Ω κ U E : Type*} {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [TopologicalSpace.SeparableSpace U]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

private theorem exists_picard_step
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : κ → ℝ≥0 → Ω → ℝ}
    (hβ : IsNormalCylindricalBrownian ℱ β P) (e : HilbertBasis κ ℝ U) (T : ℝ≥0)
    {ξ : Ω → E} (hξ_meas : StronglyMeasurable[ℱ 0] ξ) (hξ_lp : MemLp ξ 2 P)
    {b : ℝ≥0 → Ω → E → E} {σ : ℝ≥0 → Ω → E → (U →L[ℝ] E)}
    {C0 L : ℝ} (hC0 : 0 ≤ C0) (hL : 0 ≤ L)
    (hb_prog : ∀ x : E, IsStronglyProgressiveOn ℱ T (fun t ω ↦ b t ω x))
    (hσ_prog : ∀ x : E, IsStronglyProgressiveOn ℱ T (fun t ω ↦ σ t ω x))
    (hσ_hs : ∀ t ≤ T, ∀ ω x, (σ t ω x).IsHilbertSchmidt)
    (hb_bd : ∀ t ≤ T, ∀ ω x, ‖b t ω x‖ ≤ C0)
    (hσ_bd : ∀ t ≤ T, ∀ ω x, (σ t ω x).hilbertSchmidtNorm ≤ C0)
    (hb_lip : ∀ t ≤ T, ∀ ω x y, ‖b t ω x - b t ω y‖ ≤ L * ‖x - y‖)
    (hσ_lip : ∀ t ≤ T, ∀ ω x y, (σ t ω x - σ t ω y).hilbertSchmidtNorm ≤ L * ‖x - y‖)
    {X : ℝ≥0 → Ω → E} (hX : HasContinuousSupMoment ℱ P T 2 X) :
    ∃ (X' I : ℝ≥0 → Ω → E),
      HasContinuousSupMoment ℱ P T 2 X' ∧
      IsCylindricalHSWienerIntegral ℱ P β e T (fun s ω ↦ σ s ω (X s ω)) I ∧
      (∀ t ≤ T, ∀ ω,
        X' t ω = ξ ω + (∫ s in Icc (0 : ℝ) t, b s.toNNReal ω (X s.toNNReal ω)) + I t ω) := by
  let _ : IsProbabilityMeasure P := hβ.isProbabilityMeasure
  have hb_cont : ∀ t ≤ T, ∀ ω, Continuous (b t ω) := fun t ht ω ↦
    (LipschitzWith.of_dist_le_mul (K := Real.toNNReal L) fun x y ↦ by
      rw [dist_eq_norm, dist_eq_norm]
      simpa [Real.coe_toNNReal L hL] using hb_lip t ht ω x y).continuous
  have hσ_cont : ∀ t ≤ T, ∀ ω, Continuous (σ t ω) := fun t ht ω ↦
    (LipschitzWith.of_dist_le_mul (K := Real.toNNReal L) fun x y ↦ by
      rw [dist_eq_norm, dist_eq_norm]
      have h1 := ((σ t ω x - σ t ω y).norm_le_hilbertSchmidtNorm e
        (((hσ_hs t ht ω x).sub (hσ_hs t ht ω y)).hilbertSchmidtEnergy_ne_top e)).trans
        (hσ_lip t ht ω x y)
      simpa [Real.coe_toNNReal L hL] using h1).continuous
  have hbX_prog : IsStronglyProgressiveOn ℱ T (fun s ω ↦ b s ω (X s ω)) :=
    isStronglyProgressiveOn_comp_caratheodory hb_prog hb_cont hX.isStronglyProgressiveOn
  have hσX_prog : IsStronglyProgressiveOn ℱ T (fun s ω ↦ σ s ω (X s ω)) :=
    isStronglyProgressiveOn_comp_caratheodory hσ_prog hσ_cont hX.isStronglyProgressiveOn
  have hσX_hs : ∀ s ≤ T, ∀ ω, (σ s ω (X s ω)).IsHilbertSchmidt :=
    fun s hs ω ↦ hσ_hs s hs ω (X s ω)
  have hσX_sq_prog : IsStronglyProgressiveOn ℱ T
      (fun s ω ↦ (σ s ω (X s ω)).hilbertSchmidtNorm ^ 2) :=
    isStronglyProgressiveOn_hilbertSchmidtNorm_sq e hσX_prog hσX_hs
  have hσX_ae : ∀ᵐ ω ∂P,
      IntegrableOn (fun s : ℝ ↦ (σ s.toNNReal ω (X s.toNNReal ω)).hilbertSchmidtNorm ^ 2)
        (Icc (0 : ℝ) T) :=
    Eventually.of_forall fun ω ↦ integrableOn_of_progressive_bound hσX_sq_prog (C := C0 ^ 2)
      (fun s hs ω' ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _)
          (hσ_bd s hs ω' (X s ω')) 2) ω
  have hσX_int : Integrable (fun ω ↦
      ∫ s in Icc (0 : ℝ) T, (σ s.toNNReal ω (X s.toNNReal ω)).hilbertSchmidtNorm ^ 2) P := by
    have hsm := (hσX_sq_prog.stronglyMeasurable_setIntegral_Icc le_rfl).mono (ℱ.le T)
    refine (integrable_const ((T : ℝ) * C0 ^ 2)).mono' hsm.aestronglyMeasurable ?_
    filter_upwards [hσX_ae] with ω hω
    rw [Real.norm_of_nonneg (setIntegral_nonneg measurableSet_Icc fun _ _ ↦ sq_nonneg _)]
    have hle : ∫ s in Icc (0 : ℝ) T, (σ s.toNNReal ω (X s.toNNReal ω)).hilbertSchmidtNorm ^ 2 ≤
        ∫ _ in Icc (0 : ℝ) T, C0 ^ 2 :=
      setIntegral_mono_on hω (integrableOn_const measure_Icc_lt_top.ne) measurableSet_Icc
        fun s hs ↦ pow_le_pow_left₀ (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _)
          (hσ_bd s.toNNReal (Real.toNNReal_le_iff_le_coe.mpr hs.2) ω (X s.toNNReal ω)) 2
    refine hle.trans_eq ?_
    rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc, sub_zero,
      ENNReal.toReal_ofReal (NNReal.coe_nonneg T)]
  obtain ⟨I, hI, _, _, _⟩ :=
    hβ.exists_isCylindricalHSWienerIntegral e T hσX_prog hσX_hs hσX_ae hσX_int
  let B : ℝ≥0 → Ω → E := fun t ω ↦ ∫ s in Icc (0 : ℝ) t, b s.toNNReal ω (X s.toNNReal ω)
  have hB_sup : HasContinuousSupMoment ℱ P T 2 B := by
    refine ⟨fun t ht ↦ hbX_prog.stronglyMeasurable_setIntegral_Icc ht, fun ω ↦ ?_, ?_⟩
    · exact continuousOn_setIntegral_Icc_nnreal
        (integrableOn_of_progressive_bound hbX_prog (fun s hs ω' ↦ hb_bd s hs ω' (X s ω')) ω)
    · have hmeas : AEStronglyMeasurable
          (fun ω ↦ sSup ((fun t : ℝ≥0 ↦ ‖B t ω‖) '' Iic T)) P :=
        (measurable_sSup_norm_image_Iic
          (fun t ht ↦ (hbX_prog.stronglyMeasurable_setIntegral_Icc ht).mono (ℱ.le t))
          (fun ω ↦ continuousOn_setIntegral_Icc_nnreal
            (integrableOn_of_progressive_bound hbX_prog
              (fun s hs ω' ↦ hb_bd s hs ω' (X s ω')) ω))).aestronglyMeasurable
      refine (memLp_const ((T : ℝ) * C0)).mono' hmeas (Eventually.of_forall fun ω ↦ ?_)
      rw [Real.norm_of_nonneg (sSup_norm_image_Iic_nonneg _)]
      refine csSup_le ((nonempty_Iic (a := T)).image _) ?_
      rintro _ ⟨t, ht, rfl⟩
      have hnt : ‖B t ω‖ ≤ ∫ _ in Icc (0 : ℝ) t, C0 := by
        calc ‖∫ s in Icc (0 : ℝ) t, b s.toNNReal ω (X s.toNNReal ω)‖
            ≤ ∫ s in Icc (0 : ℝ) t, ‖b s.toNNReal ω (X s.toNNReal ω)‖ :=
              norm_integral_le_integral_norm _
          _ ≤ ∫ _ in Icc (0 : ℝ) t, C0 :=
              setIntegral_mono_on
                ((integrableOn_of_progressive_bound hbX_prog
                  (fun s hs ω' ↦ hb_bd s hs ω' (X s ω')) ω).mono_set
                  (Icc_subset_Icc_right (NNReal.coe_le_coe.mpr ht))).norm
                (integrableOn_const measure_Icc_lt_top.ne) measurableSet_Icc fun s hs ↦
                hb_bd s.toNNReal ((Real.toNNReal_le_iff_le_coe.mpr hs.2).trans ht) ω _
      refine hnt.trans ?_
      rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc, sub_zero,
        ENNReal.toReal_ofReal (NNReal.coe_nonneg t)]
      exact mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr ht) hC0
  have hξ_sup : HasContinuousSupMoment ℱ P T 2 (fun _ ω ↦ ξ ω) := by
    refine ⟨fun t _ ↦ hξ_meas.mono (ℱ.mono (bot_le : (0 : ℝ≥0) ≤ t)),
      fun _ ↦ continuousOn_const, ?_⟩
    have heq : (fun ω ↦ sSup ((fun _ : ℝ≥0 ↦ ‖ξ ω‖) '' Iic T)) = fun ω ↦ ‖ξ ω‖ := by
      funext ω
      rw [(nonempty_Iic (a := T)).image_const ‖ξ ω‖, csSup_singleton]
    rw [heq]; exact hξ_lp.norm
  exact ⟨fun t ω ↦ ξ ω + B t ω + I t ω, I,
    (hξ_sup.add hB_sup).add hI.hasContinuousSupMoment, hI, fun _ _ _ ↦ rfl⟩

private lemma picard_diff_step_bound
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : κ → ℝ≥0 → Ω → ℝ}
    (hβ : IsNormalCylindricalBrownian ℱ β P) {e : HilbertBasis κ ℝ U} {T t : ℝ≥0} (ht : t ≤ T)
    {b : ℝ≥0 → Ω → E → E} {σ : ℝ≥0 → Ω → E → (U →L[ℝ] E)}
    {C0 L : ℝ} (hL : 0 ≤ L)
    (hb_prog : ∀ x : E, IsStronglyProgressiveOn ℱ T (fun r ω ↦ b r ω x))
    (hb_bd : ∀ r ≤ T, ∀ ω x, ‖b r ω x‖ ≤ C0)
    (hb_lip : ∀ r ≤ T, ∀ ω x y, ‖b r ω x - b r ω y‖ ≤ L * ‖x - y‖)
    (hσ_lip : ∀ r ≤ T, ∀ ω x y, (σ r ω x - σ r ω y).hilbertSchmidtNorm ≤ L * ‖x - y‖)
    {X₁ X₂ Y₁ Y₂ I₁ I₂ : ℝ≥0 → Ω → E}
    (hX₁ : HasContinuousSupMoment ℱ P T 2 X₁) (hX₂ : HasContinuousSupMoment ℱ P T 2 X₂)
    (hY₁ : HasContinuousSupMoment ℱ P T 2 Y₁) (hY₂ : HasContinuousSupMoment ℱ P T 2 Y₂)
    (hI₁ : IsCylindricalHSWienerIntegral ℱ P β e T (fun s ω ↦ σ s ω (X₁ s ω)) I₁)
    (hI₂ : IsCylindricalHSWienerIntegral ℱ P β e T (fun s ω ↦ σ s ω (X₂ s ω)) I₂)
    {ξ : Ω → E}
    (hrep₁ : ∀ r ≤ T, ∀ ω,
      Y₁ r ω = ξ ω + (∫ s in Icc (0 : ℝ) r, b s.toNNReal ω (X₁ s.toNNReal ω)) + I₁ r ω)
    (hrep₂ : ∀ r ≤ T, ∀ ω,
      Y₂ r ω = ξ ω + (∫ s in Icc (0 : ℝ) r, b s.toNNReal ω (X₂ s.toNNReal ω)) + I₂ r ω) :
    ∫ ω, (sSup ((fun r : ℝ≥0 ↦ ‖Y₂ r ω - Y₁ r ω‖) '' Iic t)) ^ 2 ∂P ≤
      (2 * (T : ℝ) + 8) * L ^ 2 *
        ∫ s in Icc (0 : ℝ) t, (∫ ω,
          (sSup ((fun r : ℝ≥0 ↦ ‖X₂ r ω - X₁ r ω‖) '' Iic s.toNNReal)) ^ 2 ∂P) := by
  let _ : IsProbabilityMeasure P := hβ.isProbabilityMeasure
  have hb_cont : ∀ r ≤ T, ∀ ω, Continuous (b r ω) := fun r hr ω ↦
    (LipschitzWith.of_dist_le_mul (K := Real.toNNReal L) fun x y ↦ by
      rw [dist_eq_norm, dist_eq_norm]
      simpa [Real.coe_toNNReal L hL] using hb_lip r hr ω x y).continuous
  let ΔX : ℝ≥0 → Ω → E := fun r ω ↦ X₂ r ω - X₁ r ω
  let ΔY : ℝ≥0 → Ω → E := fun r ω ↦ Y₂ r ω - Y₁ r ω
  let ΔI : ℝ≥0 → Ω → E := fun r ω ↦ I₂ r ω - I₁ r ω
  let Δσ : ℝ≥0 → Ω → (U →L[ℝ] E) := fun r ω ↦ σ r ω (X₂ r ω) - σ r ω (X₁ r ω)
  have hΔX : HasContinuousSupMoment ℱ P T 2 ΔX := hX₂.sub hX₁
  have hΔY : HasContinuousSupMoment ℱ P T 2 ΔY := hY₂.sub hY₁
  have hΔI : IsCylindricalHSWienerIntegral ℱ P β e T Δσ ΔI := hI₂.wSub hβ hI₁
  let J : ℝ≥0 → Ω → E := fun r ω ↦ ΔI (min r t) ω
  have hJ : IsCylindricalHSWienerIntegral ℱ P β e T
      (fun s ω ↦ if s ∈ Ioc 0 t then Δσ s ω else 0) J := by
    have h0t : (0 : ℝ≥0) ≤ t := bot_le
    have hbase := hΔI.indicator_Ioc_comp_left hβ h0t ht
      (L := fun _ ↦ ContinuousLinearMap.id ℝ E) stronglyMeasurable_const zero_le_one
      (fun _ ↦ ContinuousLinearMap.norm_id_le)
    have hJe : (fun r ω ↦ ContinuousLinearMap.id ℝ E (ΔI (min (max r 0) t) ω - ΔI 0 ω)) = J := by
      funext r ω
      simp [J, ΔI, hI₁.eval_zero ω, hI₂.eval_zero ω]
    have hΦe : (fun s ω ↦ if s ∈ Ioc 0 t then (ContinuousLinearMap.id ℝ E).comp (Δσ s ω) else 0) =
        fun s ω ↦ if s ∈ Ioc 0 t then Δσ s ω else 0 := by
      funext s ω; by_cases h : s ∈ Ioc 0 t <;> simp [h]
    rwa [hJe, hΦe] at hbase
  have hdoob : ∫ ω, (sSup ((fun r : ℝ≥0 ↦ ‖J r ω‖) '' Iic T)) ^ 2 ∂P ≤
      4 * ∫ ω, (∫ s in Icc (0 : ℝ) t, (Δσ s.toNNReal ω).hilbertSchmidtNorm ^ 2) ∂P := by
    refine (hJ.integral_sq_sSup_norm_le hβ).trans_eq ?_
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
    dsimp only
    rw [integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc]
    have hcongr : EqOn
        (fun s : ℝ ↦ (if s.toNNReal ∈ Ioc 0 t then Δσ s.toNNReal ω else 0).hilbertSchmidtNorm ^ 2)
        ((Ioc (0 : ℝ) t).indicator (fun s ↦ (Δσ s.toNNReal ω).hilbertSchmidtNorm ^ 2))
        (Ioc (0 : ℝ) T) := by
      intro s hs
      dsimp only
      have hiff : s.toNNReal ∈ Ioc 0 t ↔ s ∈ Ioc (0 : ℝ) t := by
        simp [mem_Ioc, Real.toNNReal_pos, hs.1, Real.toNNReal_le_iff_le_coe]
      by_cases hm : s ∈ Ioc (0 : ℝ) t
      · simp only [hiff.mpr hm, ↓reduceIte, Set.indicator_of_mem hm]
      · simp only [show ¬ s.toNNReal ∈ Ioc 0 t from fun h ↦ hm (hiff.mp h), ↓reduceIte,
          Set.indicator_of_notMem hm, ContinuousLinearMap.hilbertSchmidtNorm_zero,
          zero_pow two_ne_zero]
    rw [setIntegral_congr_fun measurableSet_Ioc hcongr, setIntegral_indicator measurableSet_Ioc,
      Set.inter_eq_right.mpr (Ioc_subset_Ioc_right (NNReal.coe_le_coe.mpr ht))]
  have hΔX_sq_prog : IsStronglyProgressiveOn ℱ T (fun r ω ↦ ‖ΔX r ω‖ ^ 2) :=
    fun r hr ↦ (hΔX.isStronglyProgressiveOn r hr).norm.pow 2
  have hΔX_sq_int : ∀ ω, IntegrableOn (fun s : ℝ ↦ ‖ΔX s.toNNReal ω‖ ^ 2) (Icc (0 : ℝ) t) := by
    intro ω
    have hcont : ContinuousOn (fun s : ℝ ↦ ‖ΔX s.toNNReal ω‖ ^ 2) (Icc (0 : ℝ) t) :=
      (((hΔX.continuousOn_path ω).comp continuous_real_toNNReal.continuousOn
        fun s (hs : s ∈ Icc (0 : ℝ) t) ↦
          (Real.toNNReal_le_iff_le_coe.mpr hs.2).trans ht).norm).pow 2
    exact hcont.integrableOn_Icc
  have hΔX_int : ∀ ω, IntegrableOn (fun s : ℝ ↦ ‖ΔX s.toNNReal ω‖) (Icc (0 : ℝ) t) := by
    intro ω
    have hcont : ContinuousOn (fun s : ℝ ↦ ‖ΔX s.toNNReal ω‖) (Icc (0 : ℝ) t) :=
      ((hΔX.continuousOn_path ω).comp continuous_real_toNNReal.continuousOn
        fun s (hs : s ∈ Icc (0 : ℝ) t) ↦
          (Real.toNNReal_le_iff_le_coe.mpr hs.2).trans ht).norm
    exact hcont.integrableOn_Icc
  have hpt (ω : Ω) :
      (sSup ((fun r : ℝ≥0 ↦ ‖ΔY r ω‖) '' Iic t)) ^ 2 ≤
        2 * (T : ℝ) * L ^ 2 * (∫ s in Icc (0 : ℝ) t, ‖ΔX s.toNNReal ω‖ ^ 2) +
          2 * (sSup ((fun r : ℝ≥0 ↦ ‖J r ω‖) '' Iic T)) ^ 2 := by
    have hsup_le : sSup ((fun r : ℝ≥0 ↦ ‖ΔY r ω‖) '' Iic t) ≤
        L * (∫ s in Icc (0 : ℝ) t, ‖ΔX s.toNNReal ω‖) +
          sSup ((fun r : ℝ≥0 ↦ ‖J r ω‖) '' Iic T) := by
      refine csSup_le ((nonempty_Iic (a := t)).image _) ?_
      rintro _ ⟨r, hr, rfl⟩
      have hrT : r ≤ T := hr.trans ht
      have hdiff : ΔY r ω =
          (∫ s in Icc (0 : ℝ) r, (b s.toNNReal ω (X₂ s.toNNReal ω) -
            b s.toNNReal ω (X₁ s.toNNReal ω))) + ΔI r ω := by
        dsimp only [ΔY, ΔI]
        rw [hrep₂ r hrT ω, hrep₁ r hrT ω]
        have hi1 := (integrableOn_of_progressive_bound
          (isStronglyProgressiveOn_comp_caratheodory hb_prog hb_cont hX₁.isStronglyProgressiveOn)
          (fun s hs ω' ↦ hb_bd s hs ω' (X₁ s ω')) ω).mono_set
          (Icc_subset_Icc_right (NNReal.coe_le_coe.mpr hrT))
        have hi2 := (integrableOn_of_progressive_bound
          (isStronglyProgressiveOn_comp_caratheodory hb_prog hb_cont hX₂.isStronglyProgressiveOn)
          (fun s hs ω' ↦ hb_bd s hs ω' (X₂ s ω')) ω).mono_set
          (Icc_subset_Icc_right (NNReal.coe_le_coe.mpr hrT))
        rw [integral_sub hi2 hi1]
        abel
      have hdrift : ‖∫ s in Icc (0 : ℝ) r,
          (b s.toNNReal ω (X₂ s.toNNReal ω) - b s.toNNReal ω (X₁ s.toNNReal ω))‖ ≤
          L * ∫ s in Icc (0 : ℝ) t, ‖ΔX s.toNNReal ω‖ := by
        have hi_sub : IntegrableOn
            (fun s : ℝ ↦ b s.toNNReal ω (X₂ s.toNNReal ω) - b s.toNNReal ω (X₁ s.toNNReal ω))
            (Icc (0 : ℝ) r) :=
          ((integrableOn_of_progressive_bound
            (isStronglyProgressiveOn_comp_caratheodory hb_prog hb_cont hX₂.isStronglyProgressiveOn)
            (fun s hs ω' ↦ hb_bd s hs ω' (X₂ s ω')) ω).sub
           (integrableOn_of_progressive_bound
            (isStronglyProgressiveOn_comp_caratheodory hb_prog hb_cont hX₁.isStronglyProgressiveOn)
            (fun s hs ω' ↦ hb_bd s hs ω' (X₁ s ω')) ω)).mono_set
            (Icc_subset_Icc_right (NNReal.coe_le_coe.mpr hrT))
        calc ‖∫ s in Icc (0 : ℝ) r,
              (b s.toNNReal ω (X₂ s.toNNReal ω) - b s.toNNReal ω (X₁ s.toNNReal ω))‖
            ≤ ∫ s in Icc (0 : ℝ) r,
              ‖b s.toNNReal ω (X₂ s.toNNReal ω) - b s.toNNReal ω (X₁ s.toNNReal ω)‖ :=
              norm_integral_le_integral_norm _
          _ ≤ ∫ s in Icc (0 : ℝ) r, L * ‖ΔX s.toNNReal ω‖ :=
              setIntegral_mono_on hi_sub.norm
                (((hΔX_int ω).mono_set (Icc_subset_Icc_right (NNReal.coe_le_coe.mpr hr))).const_mul
                  L) measurableSet_Icc fun s hs ↦
                hb_lip s.toNNReal ((Real.toNNReal_le_iff_le_coe.mpr hs.2).trans hrT) ω _ _
          _ ≤ ∫ s in Icc (0 : ℝ) t, L * ‖ΔX s.toNNReal ω‖ :=
              setIntegral_mono_set ((hΔX_int ω).const_mul L)
                (Eventually.of_forall fun s ↦ mul_nonneg hL (norm_nonneg _))
                (Eventually.of_forall (Icc_subset_Icc_right (NNReal.coe_le_coe.mpr hr)))
          _ = L * ∫ s in Icc (0 : ℝ) t, ‖ΔX s.toNNReal ω‖ := integral_const_mul _ _
      have hJle : ‖ΔI r ω‖ ≤ sSup ((fun u : ℝ≥0 ↦ ‖J u ω‖) '' Iic T) := by
        have hJe : J r ω = ΔI r ω := by simp [J, min_eq_left (mem_Iic.mp hr)]
        rw [← hJe]
        exact norm_le_sSup_image_Iic hrT (hJ.hasContinuousSupMoment.continuousOn_path ω)
      dsimp only
      rw [hdiff]
      exact (norm_add_le _ _).trans (add_le_add hdrift hJle)
    have hsq_int := sq_setIntegral_Icc_le_mul (hΔX_int ω) (hΔX_sq_int ω)
    have hA_sq : (L * ∫ s in Icc (0 : ℝ) t, ‖ΔX s.toNNReal ω‖) ^ 2 ≤
        (T : ℝ) * L ^ 2 * ∫ s in Icc (0 : ℝ) t, ‖ΔX s.toNNReal ω‖ ^ 2 := by
      rw [mul_pow]
      have htT : (t : ℝ) ≤ (T : ℝ) := NNReal.coe_le_coe.mpr ht
      have hnn_int : 0 ≤ ∫ s in Icc (0 : ℝ) t, ‖ΔX s.toNNReal ω‖ ^ 2 :=
        setIntegral_nonneg measurableSet_Icc fun _ _ ↦ sq_nonneg _
      have h1 : L ^ 2 * (∫ s in Icc (0 : ℝ) t, ‖ΔX s.toNNReal ω‖) ^ 2 ≤
          L ^ 2 * ((t : ℝ) * ∫ s in Icc (0 : ℝ) t, ‖ΔX s.toNNReal ω‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hsq_int (sq_nonneg L)
      have h2 : L ^ 2 * ((t : ℝ) * ∫ s in Icc (0 : ℝ) t, ‖ΔX s.toNNReal ω‖ ^ 2) ≤
          L ^ 2 * ((T : ℝ) * ∫ s in Icc (0 : ℝ) t, ‖ΔX s.toNNReal ω‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right htT hnn_int) (sq_nonneg L)
      linarith
    have hnn_lhs := sSup_norm_image_Iic_nonneg (T := t) (fun r ↦ ΔY r ω)
    have hsq_tri : (sSup ((fun r : ℝ≥0 ↦ ‖ΔY r ω‖) '' Iic t)) ^ 2 ≤
        2 * (L * ∫ s in Icc (0 : ℝ) t, ‖ΔX s.toNNReal ω‖) ^ 2 +
          2 * (sSup ((fun r : ℝ≥0 ↦ ‖J r ω‖) '' Iic T)) ^ 2 := by
      nlinarith [sq_nonneg (L * (∫ s in Icc (0 : ℝ) t, ‖ΔX s.toNNReal ω‖) -
        sSup ((fun r : ℝ≥0 ↦ ‖J r ω‖) '' Iic T))]
    linarith
  have hY_int : Integrable (fun ω ↦ (sSup ((fun r : ℝ≥0 ↦ ‖ΔY r ω‖) '' Iic t)) ^ 2) P := by
    have hsm : AEStronglyMeasurable
        (fun ω ↦ (sSup ((fun r : ℝ≥0 ↦ ‖ΔY r ω‖) '' Iic t)) ^ 2) P :=
      ((measurable_sSup_norm_image_Iic
        (fun r hr ↦ (hΔY.stronglyAdapted (hr.trans ht)).mono (ℱ.le r))
        (fun ω ↦ (hΔY.continuousOn_path ω).mono (Iic_subset_Iic.mpr ht))).pow_const 2
        ).aestronglyMeasurable
    refine hΔY.memLp_sSup_norm.integrable_sq.mono' hsm (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hle : sSup ((fun r : ℝ≥0 ↦ ‖ΔY r ω‖) '' Iic t) ≤
        sSup ((fun r : ℝ≥0 ↦ ‖ΔY r ω‖) '' Iic T) :=
      csSup_le ((nonempty_Iic (a := t)).image _) fun _ ⟨r, hr, hr'⟩ ↦
        hr' ▸ norm_le_sSup_image_Iic (hr.trans ht) (hΔY.continuousOn_path ω)
    exact sq_le_sq' (by linarith [sSup_norm_image_Iic_nonneg (T := t) (fun r ↦ ΔY r ω),
      sSup_norm_image_Iic_nonneg (T := T) (fun r ↦ ΔY r ω)]) hle
  have hX_int : Integrable (fun ω ↦ ∫ s in Icc (0 : ℝ) t, ‖ΔX s.toNNReal ω‖ ^ 2) P := by
    have hsm := (hΔX_sq_prog.stronglyMeasurable_setIntegral_Icc ht).mono (ℱ.le t)
    refine (hΔX.memLp_sSup_norm.integrable_sq.const_mul (t : ℝ)).mono' hsm.aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (setIntegral_nonneg measurableSet_Icc fun _ _ ↦ sq_nonneg _)]
    have hle : ∫ s in Icc (0 : ℝ) t, ‖ΔX s.toNNReal ω‖ ^ 2 ≤
        ∫ _ in Icc (0 : ℝ) t, (sSup ((fun r : ℝ≥0 ↦ ‖ΔX r ω‖) '' Iic T)) ^ 2 :=
      setIntegral_mono_on (hΔX_sq_int ω) (integrableOn_const measure_Icc_lt_top.ne)
        measurableSet_Icc fun s hs ↦
        sq_le_sq' (by linarith [norm_nonneg (ΔX s.toNNReal ω),
          sSup_norm_image_Iic_nonneg (T := T) (fun r ↦ ΔX r ω)])
          (norm_le_sSup_image_Iic ((Real.toNNReal_le_iff_le_coe.mpr hs.2).trans ht)
            (hΔX.continuousOn_path ω))
    refine hle.trans_eq ?_
    rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc, sub_zero,
      ENNReal.toReal_ofReal (NNReal.coe_nonneg t)]
  have hJ_int : Integrable (fun ω ↦ (sSup ((fun r : ℝ≥0 ↦ ‖J r ω‖) '' Iic T)) ^ 2) P :=
    hJ.hasContinuousSupMoment.memLp_sSup_norm.integrable_sq
  have hσ_int_le :
      ∫ ω, (∫ s in Icc (0 : ℝ) t, (Δσ s.toNNReal ω).hilbertSchmidtNorm ^ 2) ∂P ≤
        L ^ 2 * ∫ ω, (∫ s in Icc (0 : ℝ) t, ‖ΔX s.toNNReal ω‖ ^ 2) ∂P := by
    rw [← integral_const_mul]
    have hΔσ_int : Integrable
        (fun ω ↦ ∫ s in Icc (0 : ℝ) t, (Δσ s.toNNReal ω).hilbertSchmidtNorm ^ 2) P := by
      have hsm := ((isStronglyProgressiveOn_hilbertSchmidtNorm_sq e hΔI.isStronglyProgressiveOn
        (fun r hr ω ↦ hΔI.isHilbertSchmidt hr ω)).stronglyMeasurable_setIntegral_Icc ht).mono
        (ℱ.le t)
      refine hΔI.integrable_integral_hilbertSchmidtNorm_sq.mono' hsm.aestronglyMeasurable ?_
      filter_upwards [hΔI.ae_integrableOn_hilbertSchmidtNorm_sq] with ω hω
      rw [Real.norm_of_nonneg (setIntegral_nonneg measurableSet_Icc fun _ _ ↦ sq_nonneg _)]
      exact setIntegral_mono_set hω (Eventually.of_forall fun _ ↦ sq_nonneg _)
        (Eventually.of_forall (Icc_subset_Icc_right (NNReal.coe_le_coe.mpr ht)))
    refine integral_mono_ae hΔσ_int (hX_int.const_mul (L ^ 2)) ?_
    filter_upwards [hΔI.ae_integrableOn_hilbertSchmidtNorm_sq] with ω hω
    rw [← integral_const_mul]
    refine setIntegral_mono_on
      (hω.mono_set (Icc_subset_Icc_right (NNReal.coe_le_coe.mpr ht)))
      ((hΔX_sq_int ω).const_mul (L ^ 2)) measurableSet_Icc fun s hs ↦ ?_
    have h1 := hσ_lip s.toNNReal ((Real.toNNReal_le_iff_le_coe.mpr hs.2).trans ht) ω
      (X₂ s.toNNReal ω) (X₁ s.toNNReal ω)
    have hsq := pow_le_pow_left₀ (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _) h1 2
    simpa [mul_pow] using hsq
  have hmain : ∫ ω, (sSup ((fun r : ℝ≥0 ↦ ‖ΔY r ω‖) '' Iic t)) ^ 2 ∂P ≤
      (2 * (T : ℝ) + 8) * L ^ 2 * ∫ ω, (∫ s in Icc (0 : ℝ) t, ‖ΔX s.toNNReal ω‖ ^ 2) ∂P := by
    have hint_le := integral_mono hY_int
      ((hX_int.const_mul (2 * (T : ℝ) * L ^ 2)).fun_add (hJ_int.const_mul 2)) hpt
    rw [integral_add (hX_int.const_mul _) (hJ_int.const_mul _), integral_const_mul,
      integral_const_mul] at hint_le
    nlinarith
  refine hmain.trans ?_
  have hswap := integral_setIntegral_swap_progressive_nonneg ht hΔX_sq_prog
    (fun _ _ _ ↦ sq_nonneg _) hΔX.memLp_sSup_norm.integrable_sq
    (fun s hs ω ↦ sq_le_sq' (by linarith [norm_nonneg (ΔX s ω),
      sSup_norm_image_Iic_nonneg (T := T) (fun r ↦ ΔX r ω)])
      (norm_le_sSup_image_Iic hs (hΔX.continuousOn_path ω)))
  rw [hswap]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hmono_D : MonotoneOn
      (fun s : ℝ ↦ ∫ ω, (sSup ((fun r : ℝ≥0 ↦ ‖ΔX r ω‖) '' Iic s.toNNReal)) ^ 2 ∂P)
      (Icc (0 : ℝ) t) := by
    intro s₁ hs₁ s₂ hs₂ h12
    have hnn12 : s₁.toNNReal ≤ s₂.toNNReal := Real.toNNReal_le_toNNReal h12
    have hs1T : s₁.toNNReal ≤ T := (Real.toNNReal_le_iff_le_coe.mpr hs₁.2).trans ht
    have hs2T : s₂.toNNReal ≤ T := (Real.toNNReal_le_iff_le_coe.mpr hs₂.2).trans ht
    have hint_s (u : ℝ≥0) (hu : u ≤ T) :
        Integrable (fun ω ↦ (sSup ((fun r : ℝ≥0 ↦ ‖ΔX r ω‖) '' Iic u)) ^ 2) P := by
      have hsm : AEStronglyMeasurable
          (fun ω ↦ (sSup ((fun r : ℝ≥0 ↦ ‖ΔX r ω‖) '' Iic u)) ^ 2) P :=
        ((measurable_sSup_norm_image_Iic
          (fun r hr ↦ (hΔX.stronglyAdapted (hr.trans hu)).mono (ℱ.le r))
          (fun ω ↦ (hΔX.continuousOn_path ω).mono (Iic_subset_Iic.mpr hu))).pow_const 2
          ).aestronglyMeasurable
      refine hΔX.memLp_sSup_norm.integrable_sq.mono' hsm (Eventually.of_forall fun ω ↦ ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact sq_le_sq' (by linarith [sSup_norm_image_Iic_nonneg (T := u) (fun r ↦ ΔX r ω),
        sSup_norm_image_Iic_nonneg (T := T) (fun r ↦ ΔX r ω)])
        (csSup_le ((nonempty_Iic (a := u)).image _) fun _ ⟨r, hr, hr'⟩ ↦
          hr' ▸ norm_le_sSup_image_Iic (hr.trans hu) (hΔX.continuousOn_path ω))
    refine integral_mono (hint_s _ hs1T) (hint_s _ hs2T) fun ω ↦ ?_
    exact sq_le_sq' (by linarith [sSup_norm_image_Iic_nonneg (T := s₁.toNNReal) (fun r ↦ ΔX r ω),
      sSup_norm_image_Iic_nonneg (T := s₂.toNNReal) (fun r ↦ ΔX r ω)])
      (csSup_le ((nonempty_Iic (a := s₁.toNNReal)).image _) fun _ ⟨r, hr, hr'⟩ ↦
        hr' ▸ norm_le_sSup_image_Iic (hr.trans hnn12)
          ((hΔX.continuousOn_path ω).mono (Iic_subset_Iic.mpr hs2T)))
  have hint_lhs : IntegrableOn (fun s : ℝ ↦ ∫ ω, ‖ΔX s.toNNReal ω‖ ^ 2 ∂P) (Icc (0 : ℝ) t) := by
    have hF_int : Integrable
        (fun q : Ω × ℝ ↦ (Icc (0 : ℝ) T).indicator (fun s ↦ ‖ΔX s.toNNReal q.1‖ ^ 2) q.2)
        (P.prod (volume.restrict (Icc (0 : ℝ) t))) := by
      have hF_sm : StronglyMeasurable
          (fun q : Ω × ℝ ↦ (Icc (0 : ℝ) T).indicator (fun s ↦ ‖ΔX s.toNNReal q.1‖ ^ 2) q.2) :=
        hΔX_sq_prog.stronglyMeasurable_indicator_Icc.comp_measurable measurable_swap
      rw [integrable_prod_iff hF_sm.aestronglyMeasurable]
      have hsub : Icc (0 : ℝ) t ⊆ Icc (0 : ℝ) T := Icc_subset_Icc_right (NNReal.coe_le_coe.mpr ht)
      refine ⟨Eventually.of_forall fun ω ↦ (hΔX_sq_int ω).congr
        ((ae_restrict_mem measurableSet_Icc).mono fun s hs ↦
          (Set.indicator_of_mem (hsub hs) (fun r : ℝ ↦ ‖ΔX r.toNNReal ω‖ ^ 2)).symm), ?_⟩
      refine hX_int.congr (Eventually.of_forall fun ω ↦
        setIntegral_congr_fun measurableSet_Icc fun s hs ↦ ?_)
      rw [Set.indicator_of_mem (hsub hs), Real.norm_of_nonneg (sq_nonneg _)]
    exact (hF_int.integral_prod_right).congr
      ((ae_restrict_mem measurableSet_Icc).mono fun s hs ↦
        integral_congr_ae (Eventually.of_forall fun ω ↦
          Set.indicator_of_mem (Icc_subset_Icc_right (NNReal.coe_le_coe.mpr ht) hs) _))
  refine setIntegral_mono_on hint_lhs (hmono_D.integrableOn_isCompact isCompact_Icc)
    measurableSet_Icc fun s hs ↦ ?_
  have hsT : s.toNNReal ≤ T := (Real.toNNReal_le_iff_le_coe.mpr hs.2).trans ht
  have hint_s : Integrable
      (fun ω ↦ (sSup ((fun r : ℝ≥0 ↦ ‖ΔX r ω‖) '' Iic s.toNNReal)) ^ 2) P := by
    have hsm : AEStronglyMeasurable
        (fun ω ↦ (sSup ((fun r : ℝ≥0 ↦ ‖ΔX r ω‖) '' Iic s.toNNReal)) ^ 2) P :=
      ((measurable_sSup_norm_image_Iic
        (fun r hr ↦ (hΔX.stronglyAdapted (hr.trans hsT)).mono (ℱ.le r))
        (fun ω ↦ (hΔX.continuousOn_path ω).mono (Iic_subset_Iic.mpr hsT))).pow_const 2
        ).aestronglyMeasurable
    refine hΔX.memLp_sSup_norm.integrable_sq.mono' hsm (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact sq_le_sq' (by linarith [sSup_norm_image_Iic_nonneg (T := s.toNNReal) (fun r ↦ ΔX r ω),
      sSup_norm_image_Iic_nonneg (T := T) (fun r ↦ ΔX r ω)])
      (csSup_le ((nonempty_Iic (a := s.toNNReal)).image _) fun _ ⟨r, hr, hr'⟩ ↦
        hr' ▸ norm_le_sSup_image_Iic (hr.trans hsT) (hΔX.continuousOn_path ω))
  refine integral_mono (hΔX.memLp_eval hsT).norm.integrable_sq hint_s fun ω ↦ ?_
  exact sq_le_sq' (by linarith [norm_nonneg (ΔX s.toNNReal ω),
    sSup_norm_image_Iic_nonneg (T := s.toNNReal) (fun r ↦ ΔX r ω)])
    (norm_le_sSup_image_Iic le_rfl ((hΔX.continuousOn_path ω).mono (Iic_subset_Iic.mpr hsT)))

omit [InnerProductSpace ℝ E] [CompleteSpace E] in
private lemma integral_sq_sSup_sub_le_tail
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {T : ℝ≥0}
    {Xseq : ℕ → ℝ≥0 → Ω → E} {X : ℝ≥0 → Ω → E}
    (hXseq : ∀ k, HasContinuousSupMoment ℱ P T 2 (Xseq k))
    (hX_adapt : ∀ t ≤ T, StronglyMeasurable[ℱ t] (X t))
    (hX_cont : ∀ ω, ContinuousOn (fun t ↦ X t ω) (Iic T))
    {bad : Set Ω} (hPbad : P bad = 0)
    (hunif : ∀ ω, ω ∉ bad →
      Tendsto (fun m ↦ sSup ((fun t : ℝ≥0 ↦ ‖X t ω - Xseq m t ω‖) '' Iic T)) atTop (𝓝 0))
    {A0 c : ℝ} (hA0 : 0 ≤ A0) (hc : 0 ≤ c)
    (hD_bd : ∀ k, ∫ ω, (sSup ((fun t : ℝ≥0 ↦ ‖Xseq (k + 1) t ω - Xseq k t ω‖) '' Iic T)) ^ 2 ∂P ≤
      A0 * c ^ k / (k.factorial : ℝ)) (N : ℕ) :
    MemLp (fun ω ↦ sSup ((fun t : ℝ≥0 ↦ ‖X t ω - Xseq N t ω‖) '' Iic T)) 2 P ∧
      ∫ ω, (sSup ((fun t : ℝ≥0 ↦ ‖X t ω - Xseq N t ω‖) '' Iic T)) ^ 2 ∂P ≤
        2 * A0 * ∑' k : ℕ, (2 * c) ^ (N + k) / ((N + k).factorial : ℝ) := by
  let S : ℕ → Ω → ℝ := fun k ω ↦ sSup ((fun t : ℝ≥0 ↦ ‖Xseq (k + 1) t ω - Xseq k t ω‖) '' Iic T)
  let R : Ω → ℝ := fun ω ↦ sSup ((fun t : ℝ≥0 ↦ ‖X t ω - Xseq N t ω‖) '' Iic T)
  let Rm : ℕ → Ω → ℝ := fun m ω ↦ sSup ((fun t : ℝ≥0 ↦ ‖Xseq (N + m) t ω - Xseq N t ω‖) '' Iic T)
  have hR_meas : Measurable R :=
    measurable_sSup_norm_image_Iic
      (fun t ht ↦ ((hX_adapt t ht).sub ((hXseq N).stronglyAdapted ht)).mono (ℱ.le t))
      (fun ω ↦ (hX_cont ω).sub ((hXseq N).continuousOn_path ω))
  have hRm_meas (m : ℕ) : Measurable (Rm m) :=
    measurable_sSup_norm_image_Iic
      (fun t ht ↦ (((hXseq (N + m)).stronglyAdapted ht).sub
        ((hXseq N).stronglyAdapted ht)).mono (ℱ.le t))
      (fun ω ↦ ((hXseq (N + m)).continuousOn_path ω).sub ((hXseq N).continuousOn_path ω))
  have hRm_lim : ∀ᵐ ω ∂P, Tendsto (fun m ↦ ENNReal.ofReal (Rm m ω ^ 2)) atTop
      (𝓝 (ENNReal.ofReal (R ω ^ 2))) := by
    have hae_nbad : ∀ᵐ ω ∂P, ω ∉ bad := by
      rw [ae_iff]; simpa using hPbad
    filter_upwards [hae_nbad] with ω hω
    refine (ENNReal.continuous_ofReal.tendsto _).comp ?_
    refine ((continuous_pow 2).tendsto _).comp ?_
    have habs : ∀ m, |Rm m ω - R ω| ≤
        sSup ((fun t : ℝ≥0 ↦ ‖X t ω - Xseq (N + m) t ω‖) '' Iic T) := by
      intro m
      have hsub1 : Rm m ω ≤ R ω + sSup ((fun t : ℝ≥0 ↦ ‖X t ω - Xseq (N + m) t ω‖) '' Iic T) := by
        refine csSup_le ((nonempty_Iic (a := T)).image _) ?_
        rintro _ ⟨t, ht, rfl⟩
        have htri : ‖Xseq (N + m) t ω - Xseq N t ω‖ ≤
            ‖X t ω - Xseq N t ω‖ + ‖X t ω - Xseq (N + m) t ω‖ := by
          have : Xseq (N + m) t ω - Xseq N t ω =
              (X t ω - Xseq N t ω) - (X t ω - Xseq (N + m) t ω) := by abel
          rw [this]; exact norm_sub_le _ _
        exact htri.trans (add_le_add
          (norm_le_sSup_image_Iic ht ((hX_cont ω).sub ((hXseq N).continuousOn_path ω)))
          (norm_le_sSup_image_Iic ht ((hX_cont ω).sub ((hXseq (N + m)).continuousOn_path ω))))
      have hsub2 : R ω ≤ Rm m ω + sSup ((fun t : ℝ≥0 ↦ ‖X t ω - Xseq (N + m) t ω‖) '' Iic T) := by
        refine csSup_le ((nonempty_Iic (a := T)).image _) ?_
        rintro _ ⟨t, ht, rfl⟩
        have htri : ‖X t ω - Xseq N t ω‖ ≤
            ‖Xseq (N + m) t ω - Xseq N t ω‖ + ‖X t ω - Xseq (N + m) t ω‖ := by
          have : X t ω - Xseq N t ω =
              (Xseq (N + m) t ω - Xseq N t ω) + (X t ω - Xseq (N + m) t ω) := by abel
          rw [this]; exact norm_add_le _ _
        exact htri.trans (add_le_add
          (norm_le_sSup_image_Iic ht
            (((hXseq (N + m)).continuousOn_path ω).sub ((hXseq N).continuousOn_path ω)))
          (norm_le_sSup_image_Iic ht ((hX_cont ω).sub ((hXseq (N + m)).continuousOn_path ω))))
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hshift : Tendsto (fun m ↦ sSup ((fun t : ℝ≥0 ↦ ‖X t ω - Xseq (N + m) t ω‖) '' Iic T))
        atTop (𝓝 0) :=
      by simpa only [Function.comp_def, add_comm] using (hunif ω hω).comp (tendsto_add_atTop_nat N)
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun m ↦ by
      simpa [Real.norm_eq_abs] using habs m) hshift
  have hsum : Summable (fun k : ℕ ↦ (2 * c) ^ (N + k) / ((N + k).factorial : ℝ)) :=
    (Real.summable_pow_div_factorial (2 * c)).comp_injective (add_right_injective N)
  let B : ℝ := 2 * A0 * ∑' k : ℕ, (2 * c) ^ (N + k) / ((N + k).factorial : ℝ)
  have hRm_lint (m : ℕ) : ∫⁻ ω, ENNReal.ofReal (Rm m ω ^ 2) ∂P ≤ ENNReal.ofReal B := by
    have hpt (ω : Ω) : Rm m ω ^ 2 ≤ 2 * ∑ k ∈ Finset.range m, (2 : ℝ) ^ k * S (N + k) ω ^ 2 := by
      have htele : Rm m ω ≤ ∑ k ∈ Finset.range m, S (N + k) ω := by
        refine csSup_le ((nonempty_Iic (a := T)).image _) ?_
        rintro _ ⟨t, ht, rfl⟩
        have hsum_eq : Xseq (N + m) t ω - Xseq N t ω =
            ∑ k ∈ Finset.range m, (Xseq (N + k + 1) t ω - Xseq (N + k) t ω) := by
          induction m with
          | zero => simp
          | succ m ihm =>
            rw [Finset.sum_range_succ, ← ihm, show N + (m + 1) = N + m + 1 by omega]
            abel
        dsimp only
        rw [hsum_eq]
        exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦
          norm_le_sSup_image_Iic ht
            (((hXseq (N + k + 1)).continuousOn_path ω).sub ((hXseq (N + k)).continuousOn_path ω)))
      have hnn := sSup_norm_image_Iic_nonneg (T := T) (fun t ↦ Xseq (N + m) t ω - Xseq N t ω)
      exact (pow_le_pow_left₀ hnn htele 2).trans
        (sum_sq_le_two_mul_sum_pow_two_mul_sq m (fun k ↦ S (N + k) ω))
    have hRm_int : Integrable (fun ω ↦ Rm m ω ^ 2) P :=
      ((hXseq (N + m)).sub (hXseq N)).memLp_sSup_norm.integrable_sq
    have hS_int (k : ℕ) : Integrable (fun ω ↦ S (N + k) ω ^ 2) P :=
      ((hXseq (N + k + 1)).sub (hXseq (N + k))).memLp_sSup_norm.integrable_sq
    have h_int_le : ∫ ω, Rm m ω ^ 2 ∂P ≤ B := by
      calc ∫ ω, Rm m ω ^ 2 ∂P
          ≤ ∫ ω, 2 * ∑ k ∈ Finset.range m, (2 : ℝ) ^ k * S (N + k) ω ^ 2 ∂P :=
            integral_mono hRm_int
              ((integrable_finsetSum _ fun k _ ↦ (hS_int k).const_mul _).const_mul 2) hpt
        _ = 2 * ∑ k ∈ Finset.range m, (2 : ℝ) ^ k * ∫ ω, S (N + k) ω ^ 2 ∂P := by
            rw [integral_const_mul, integral_finsetSum _ fun k _ ↦ (hS_int k).const_mul _]
            congr 1; exact Finset.sum_congr rfl fun k _ ↦ integral_const_mul _ _
        _ ≤ 2 * ∑ k ∈ Finset.range m,
              (2 : ℝ) ^ k * (A0 * c ^ (N + k) / ((N + k).factorial : ℝ)) :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum fun k _ ↦
                mul_le_mul_of_nonneg_left (hD_bd (N + k)) (by positivity))
              zero_le_two
        _ ≤ 2 * ∑ k ∈ Finset.range m, A0 * ((2 * c) ^ (N + k) / ((N + k).factorial : ℝ)) := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ ?_) zero_le_two
            have hpow : (2 : ℝ) ^ k * c ^ (N + k) ≤ (2 * c) ^ (N + k) := by
              rw [mul_pow, mul_comm ((2 : ℝ) ^ (N + k)) (c ^ (N + k)), mul_comm ((2 : ℝ) ^ k)]
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              exact pow_le_pow_right₀ one_le_two (Nat.le_add_left k N)
            have hfact : (0 : ℝ) < ((N + k).factorial : ℝ) := by positivity
            have h1 : (2 : ℝ) ^ k * (A0 * c ^ (N + k) / ((N + k).factorial : ℝ)) =
                A0 * ((2 : ℝ) ^ k * c ^ (N + k)) / ((N + k).factorial : ℝ) := by ring
            rw [h1, ← mul_div_assoc]
            exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hA0) hfact.le
        _ = 2 * A0 * ∑ k ∈ Finset.range m, (2 * c) ^ (N + k) / ((N + k).factorial : ℝ) := by
            rw [← Finset.mul_sum]; ring
        _ ≤ B := mul_le_mul_of_nonneg_left
            (hsum.sum_le_tsum (Finset.range m) fun k _ ↦ by positivity) (by positivity)
    rw [← ofReal_integral_eq_lintegral_ofReal hRm_int (Eventually.of_forall fun _ ↦ sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal h_int_le
  have hfatou : ∫⁻ ω, ENNReal.ofReal (R ω ^ 2) ∂P ≤ ENNReal.ofReal B := by
    have heq : ∫⁻ ω, ENNReal.ofReal (R ω ^ 2) ∂P =
        ∫⁻ ω, liminf (fun m ↦ ENNReal.ofReal (Rm m ω ^ 2)) atTop ∂P :=
      lintegral_congr_ae (hRm_lim.mono fun ω hω ↦ hω.liminf_eq.symm)
    rw [heq]
    exact (lintegral_liminf_le fun m ↦ ((hRm_meas m).pow_const 2).ennreal_ofReal).trans
      (liminf_le_of_frequently_le' (Eventually.of_forall hRm_lint).frequently)
  have hR_int : Integrable (fun ω ↦ R ω ^ 2) P :=
    ⟨(hR_meas.pow_const 2).aestronglyMeasurable, by
      rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ ↦ sq_nonneg _)]
      exact hfatou.trans_lt ENNReal.ofReal_lt_top⟩
  have hR_mem : MemLp R 2 P :=
    (memLp_two_iff_integrable_sq_norm hR_meas.aestronglyMeasurable).mpr
      (hR_int.congr (Eventually.of_forall fun ω ↦ by
        dsimp only
        rw [Real.norm_of_nonneg (sSup_norm_image_Iic_nonneg (T := T)
          (fun t ↦ X t ω - Xseq N t ω))]))
  refine ⟨hR_mem, ?_⟩
  rw [← ENNReal.ofReal_le_ofReal_iff
      (mul_nonneg (by positivity) (tsum_nonneg fun _ ↦ by positivity)),
    ofReal_integral_eq_lintegral_ofReal hR_int (Eventually.of_forall fun _ ↦ sq_nonneg _)]
  exact hfatou

/-- **Strong existence for globally bounded, globally Lipschitz Hilbert-space SDEs** via Picard
iteration: under a normal cylindrical Brownian motion `(ℱ, β, P)`, any `L^2(ℱ 0)` initial condition
and globally bounded, globally Lipschitz strongly progressive coefficients `(b, σ)` admit a strong
continuous `L^2`-supremum solution `(X, I)`. -/
theorem exists_globalLipschitz_hilbert_sde
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : κ → ℝ≥0 → Ω → ℝ}
    (hβ : IsNormalCylindricalBrownian ℱ β P) (e : HilbertBasis κ ℝ U) (T : ℝ≥0)
    {ξ : Ω → E} (hξ_meas : StronglyMeasurable[ℱ 0] ξ) (hξ_lp : MemLp ξ 2 P)
    {b : ℝ≥0 → Ω → E → E} {σ : ℝ≥0 → Ω → E → (U →L[ℝ] E)}
    {C0 L : ℝ} (hC0 : 0 ≤ C0) (hL : 0 ≤ L)
    (hb_prog : ∀ x : E, IsStronglyProgressiveOn ℱ T (fun t ω ↦ b t ω x))
    (hσ_prog : ∀ x : E, IsStronglyProgressiveOn ℱ T (fun t ω ↦ σ t ω x))
    (hσ_hs : ∀ t ≤ T, ∀ ω x, (σ t ω x).IsHilbertSchmidt)
    (hb_bd : ∀ t ≤ T, ∀ ω x, ‖b t ω x‖ ≤ C0)
    (hσ_bd : ∀ t ≤ T, ∀ ω x, (σ t ω x).hilbertSchmidtNorm ≤ C0)
    (hb_lip : ∀ t ≤ T, ∀ ω x y, ‖b t ω x - b t ω y‖ ≤ L * ‖x - y‖)
    (hσ_lip : ∀ t ≤ T, ∀ ω x y, (σ t ω x - σ t ω y).hilbertSchmidtNorm ≤ L * ‖x - y‖) :
    ∃ (X I : ℝ≥0 → Ω → E),
      HasContinuousSupMoment ℱ P T 2 X ∧
      IsCylindricalHSWienerIntegral ℱ P β e T (fun s ω ↦ σ s ω (X s ω)) I ∧
      (∀ᵐ ω ∂P, ∀ t ≤ T,
        X t ω = ξ ω + (∫ s in Icc (0 : ℝ) t, b s.toNNReal ω (X s.toNNReal ω)) + I t ω) := by
  classical
  let _ : IsProbabilityMeasure P := hβ.isProbabilityMeasure
  have hb_cont : ∀ t ≤ T, ∀ ω, Continuous (b t ω) := fun t ht ω ↦
    (LipschitzWith.of_dist_le_mul (K := Real.toNNReal L) fun x y ↦ by
      rw [dist_eq_norm, dist_eq_norm]
      simpa [Real.coe_toNNReal L hL] using hb_lip t ht ω x y).continuous
  have hξ_sup : HasContinuousSupMoment ℱ P T 2 (fun _ ω ↦ ξ ω) := by
    refine ⟨fun t _ ↦ hξ_meas.mono (ℱ.mono (bot_le : (0 : ℝ≥0) ≤ t)),
      fun _ ↦ continuousOn_const, ?_⟩
    have heq : (fun ω ↦ sSup ((fun _ : ℝ≥0 ↦ ‖ξ ω‖) '' Iic T)) = fun ω ↦ ‖ξ ω‖ := by
      funext ω
      rw [(nonempty_Iic (a := T)).image_const ‖ξ ω‖, csSup_singleton]
    rw [heq]; exact hξ_lp.norm
  let step : {X : ℝ≥0 → Ω → E // HasContinuousSupMoment ℱ P T 2 X} →
      {X : ℝ≥0 → Ω → E // HasContinuousSupMoment ℱ P T 2 X} := fun s ↦
    let hex := exists_picard_step hβ e T hξ_meas hξ_lp hC0 hL hb_prog hσ_prog hσ_hs hb_bd hσ_bd
      hb_lip hσ_lip s.property
    ⟨hex.choose, hex.choose_spec.choose_spec.1⟩
  let seq : ℕ → {X : ℝ≥0 → Ω → E // HasContinuousSupMoment ℱ P T 2 X} :=
    Nat.rec ⟨fun _ ω ↦ ξ ω, hξ_sup⟩ (fun _ s ↦ step s)
  let Xseq : ℕ → ℝ≥0 → Ω → E := fun k ↦ (seq k).val
  have hXseq (k : ℕ) : HasContinuousSupMoment ℱ P T 2 (Xseq k) := (seq k).property
  let Iseq : ℕ → ℝ≥0 → Ω → E := fun k ↦
    (exists_picard_step hβ e T hξ_meas hξ_lp hC0 hL hb_prog hσ_prog hσ_hs hb_bd hσ_bd
      hb_lip hσ_lip (hXseq k)).choose_spec.choose
  have hIseq (k : ℕ) :
      IsCylindricalHSWienerIntegral ℱ P β e T (fun s ω ↦ σ s ω (Xseq k s ω)) (Iseq k) :=
    (exists_picard_step hβ e T hξ_meas hξ_lp hC0 hL hb_prog hσ_prog hσ_hs hb_bd hσ_bd
      hb_lip hσ_lip (hXseq k)).choose_spec.choose_spec.2.1
  have hrep_seq (k : ℕ) : ∀ t ≤ T, ∀ ω,
      Xseq (k + 1) t ω =
        ξ ω + (∫ s in Icc (0 : ℝ) t, b s.toNNReal ω (Xseq k s.toNNReal ω)) + Iseq k t ω :=
    (exists_picard_step hβ e T hξ_meas hξ_lp hC0 hL hb_prog hσ_prog hσ_hs hb_bd hσ_bd
      hb_lip hσ_lip (hXseq k)).choose_spec.choose_spec.2.2
  let D : ℕ → ℝ≥0 → ℝ := fun k t ↦
    ∫ ω, (sSup ((fun r : ℝ≥0 ↦ ‖Xseq (k + 1) r ω - Xseq k r ω‖) '' Iic t)) ^ 2 ∂P
  let A0 : ℝ := 2 * ((T : ℝ) * C0) ^ 2 + 8 * (T : ℝ) * C0 ^ 2
  let α : ℝ := (2 * (T : ℝ) + 8) * L ^ 2
  have hA0 : 0 ≤ A0 := by positivity
  have hα : 0 ≤ α := by positivity
  have hD0 (t : ℝ≥0) (ht : t ≤ T) : D 0 t ≤ A0 := by
    have hpt (ω : Ω) :
        (sSup ((fun r : ℝ≥0 ↦ ‖Xseq 1 r ω - Xseq 0 r ω‖) '' Iic t)) ^ 2 ≤
          2 * ((T : ℝ) * C0) ^ 2 + 2 * (sSup ((fun r : ℝ≥0 ↦ ‖Iseq 0 r ω‖) '' Iic T)) ^ 2 := by
      have hsup : sSup ((fun r : ℝ≥0 ↦ ‖Xseq 1 r ω - Xseq 0 r ω‖) '' Iic t) ≤
          (T : ℝ) * C0 + sSup ((fun r : ℝ≥0 ↦ ‖Iseq 0 r ω‖) '' Iic T) := by
        refine csSup_le ((nonempty_Iic (a := t)).image _) ?_
        rintro _ ⟨r, hr, rfl⟩
        have hrT : r ≤ T := hr.trans ht
        have heq : Xseq 1 r ω - Xseq 0 r ω =
            (∫ s in Icc (0 : ℝ) r, b s.toNNReal ω (Xseq 0 s.toNNReal ω)) + Iseq 0 r ω := by
          have h1 := hrep_seq 0 r hrT ω
          change Xseq 1 r ω = _ at h1
          rw [h1]; change ξ ω + _ + Iseq 0 r ω - ξ ω = _; abel
        dsimp only
        rw [heq]
        have hbi : ‖∫ s in Icc (0 : ℝ) r, b s.toNNReal ω (Xseq 0 s.toNNReal ω)‖ ≤ (T : ℝ) * C0 := by
          have hb_int := (integrableOn_of_progressive_bound
            (isStronglyProgressiveOn_comp_caratheodory hb_prog hb_cont
              (hXseq 0).isStronglyProgressiveOn)
            (fun s hs ω' ↦ hb_bd s hs ω' (Xseq 0 s ω')) ω).mono_set
            (Icc_subset_Icc_right (NNReal.coe_le_coe.mpr hrT))
          calc ‖∫ s in Icc (0 : ℝ) r, b s.toNNReal ω (Xseq 0 s.toNNReal ω)‖
              ≤ ∫ s in Icc (0 : ℝ) r, ‖b s.toNNReal ω (Xseq 0 s.toNNReal ω)‖ :=
                norm_integral_le_integral_norm _
            _ ≤ ∫ _ in Icc (0 : ℝ) r, C0 :=
                setIntegral_mono_on hb_int.norm (integrableOn_const measure_Icc_lt_top.ne)
                  measurableSet_Icc fun s hs ↦
                  hb_bd s.toNNReal ((Real.toNNReal_le_iff_le_coe.mpr hs.2).trans hrT) ω _
            _ = (r : ℝ) * C0 := by
                rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc, sub_zero,
                  ENNReal.toReal_ofReal (NNReal.coe_nonneg r)]
            _ ≤ (T : ℝ) * C0 := mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr hrT) hC0
        exact (norm_add_le _ _).trans
          (add_le_add hbi (norm_le_sSup_image_Iic hrT
            ((hIseq 0).hasContinuousSupMoment.continuousOn_path ω)))
      have hnn := sSup_norm_image_Iic_nonneg (T := t) (fun r ↦ Xseq 1 r ω - Xseq 0 r ω)
      nlinarith [sq_nonneg ((T : ℝ) * C0 - sSup ((fun r : ℝ≥0 ↦ ‖Iseq 0 r ω‖) '' Iic T))]
    have hD0_int : Integrable
        (fun ω ↦ (sSup ((fun r : ℝ≥0 ↦ ‖Xseq 1 r ω - Xseq 0 r ω‖) '' Iic t)) ^ 2) P := by
      have hΔ := (hXseq 1).sub (hXseq 0)
      have hsm : AEStronglyMeasurable
          (fun ω ↦ (sSup ((fun r : ℝ≥0 ↦ ‖Xseq 1 r ω - Xseq 0 r ω‖) '' Iic t)) ^ 2) P :=
        ((measurable_sSup_norm_image_Iic
          (fun r hr ↦ (hΔ.stronglyAdapted (hr.trans ht)).mono (ℱ.le r))
          (fun ω ↦ (hΔ.continuousOn_path ω).mono (Iic_subset_Iic.mpr ht))).pow_const 2
          ).aestronglyMeasurable
      refine hΔ.memLp_sSup_norm.integrable_sq.mono' hsm (Eventually.of_forall fun ω ↦ ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀
        (sSup_norm_image_Iic_nonneg (T := t) (fun r ↦ Xseq 1 r ω - Xseq 0 r ω))
        (csSup_le ((nonempty_Iic (a := t)).image _) fun _ ⟨r, hr, hr'⟩ ↦
          hr' ▸ norm_le_sSup_image_Iic (hr.trans ht) (hΔ.continuousOn_path ω)) 2
    have hI0_int := (hIseq 0).hasContinuousSupMoment.memLp_sSup_norm.integrable_sq
    have h1 := integral_mono hD0_int
      ((integrable_const (2 * ((T : ℝ) * C0) ^ 2)).fun_add (hI0_int.const_mul 2)) hpt
    rw [integral_add (integrable_const _) (hI0_int.const_mul 2), integral_const, probReal_univ,
      one_smul, integral_const_mul] at h1
    have hdoob := (hIseq 0).integral_sq_sSup_norm_le hβ
    have hhs_bd : ∫ ω, (∫ s in Icc (0 : ℝ) T,
        (σ s.toNNReal ω (Xseq 0 s.toNNReal ω)).hilbertSchmidtNorm ^ 2) ∂P ≤ (T : ℝ) * C0 ^ 2 := by
      have hpt2 : ∀ᵐ ω ∂P,
          ∫ s in Icc (0 : ℝ) T, (σ s.toNNReal ω (Xseq 0 s.toNNReal ω)).hilbertSchmidtNorm ^ 2 ≤
            (T : ℝ) * C0 ^ 2 :=
        (hIseq 0).ae_integrableOn_hilbertSchmidtNorm_sq.mono fun ω hω ↦ by
          calc ∫ s in Icc (0 : ℝ) T, (σ s.toNNReal ω (Xseq 0 s.toNNReal ω)).hilbertSchmidtNorm ^ 2
              ≤ ∫ _ in Icc (0 : ℝ) T, C0 ^ 2 :=
                setIntegral_mono_on hω (integrableOn_const measure_Icc_lt_top.ne)
                  measurableSet_Icc fun s hs ↦
                  pow_le_pow_left₀ (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _)
                    (hσ_bd s.toNNReal (Real.toNNReal_le_iff_le_coe.mpr hs.2) ω _) 2
            _ = (T : ℝ) * C0 ^ 2 := by
                rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc, sub_zero,
                  ENNReal.toReal_ofReal (NNReal.coe_nonneg T)]
      exact (integral_mono_ae (hIseq 0).integrable_integral_hilbertSchmidtNorm_sq
        (integrable_const _) hpt2).trans_eq (by rw [integral_const, probReal_univ, one_smul])
    simp only [D, A0, zero_add]; linarith
  have hD_ind : ∀ k, ∀ t ≤ T, D k t ≤ A0 * (α * (t : ℝ)) ^ k / (k.factorial : ℝ) := by
    intro k
    induction k with
    | zero =>
      intro t ht
      simpa using hD0 t ht
    | succ k ih =>
      intro t ht
      have hstep := picard_diff_step_bound hβ ht hL hb_prog hb_bd hb_lip hσ_lip
        (hXseq k) (hXseq (k + 1)) (hXseq (k + 1)) (hXseq (k + 2))
        (hIseq k) (hIseq (k + 1)) (hrep_seq k) (hrep_seq (k + 1))
      have hmono : MonotoneOn (fun s : ℝ ↦ D k s.toNNReal) (Icc (0 : ℝ) t) := by
        intro s₁ hs₁ s₂ hs₂ h12
        have hs1T : s₁.toNNReal ≤ T := (Real.toNNReal_le_iff_le_coe.mpr hs₁.2).trans ht
        have hs2T : s₂.toNNReal ≤ T := (Real.toNNReal_le_iff_le_coe.mpr hs₂.2).trans ht
        have hΔ := (hXseq (k + 1)).sub (hXseq k)
        have hint_u (u : ℝ≥0) (hu : u ≤ T) :
            Integrable (fun ω ↦ (sSup ((fun r : ℝ≥0 ↦ ‖Xseq (k + 1) r ω - Xseq k r ω‖) ''
              Iic u)) ^ 2) P := by
          have hsm : AEStronglyMeasurable
              (fun ω ↦ (sSup ((fun r : ℝ≥0 ↦ ‖Xseq (k + 1) r ω - Xseq k r ω‖) ''
                Iic u)) ^ 2) P :=
            ((measurable_sSup_norm_image_Iic
              (fun r hr ↦ (hΔ.stronglyAdapted (hr.trans hu)).mono (ℱ.le r))
              (fun ω ↦ (hΔ.continuousOn_path ω).mono (Iic_subset_Iic.mpr hu))).pow_const 2
              ).aestronglyMeasurable
          refine hΔ.memLp_sSup_norm.integrable_sq.mono' hsm (Eventually.of_forall fun ω ↦ ?_)
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          exact pow_le_pow_left₀
            (sSup_norm_image_Iic_nonneg (T := u) (fun r ↦ Xseq (k + 1) r ω - Xseq k r ω))
            (csSup_le ((nonempty_Iic (a := u)).image _) fun _ ⟨r, hr, hr'⟩ ↦
              hr' ▸ norm_le_sSup_image_Iic (hr.trans hu) (hΔ.continuousOn_path ω)) 2
        refine integral_mono (hint_u _ hs1T) (hint_u _ hs2T) fun ω ↦ ?_
        exact pow_le_pow_left₀
          (sSup_norm_image_Iic_nonneg (T := s₁.toNNReal) (fun r ↦ Xseq (k + 1) r ω - Xseq k r ω))
          (csSup_le ((nonempty_Iic (a := s₁.toNNReal)).image _) fun _ ⟨r, hr, hr'⟩ ↦
            hr' ▸ norm_le_sSup_image_Iic (hr.trans (Real.toNNReal_le_toNNReal h12))
              ((hΔ.continuousOn_path ω).mono (Iic_subset_Iic.mpr hs2T))) 2
      have hrhs_int : IntegrableOn
          (fun s : ℝ ↦ (A0 * α ^ k / (k.factorial : ℝ)) * s ^ k) (Icc (0 : ℝ) t) :=
        (continuous_const.mul (continuous_pow k)).continuousOn.integrableOn_Icc
      have hint_le : ∫ s in Icc (0 : ℝ) t, D k s.toNNReal ≤
          ∫ s in Icc (0 : ℝ) t, (A0 * α ^ k / (k.factorial : ℝ)) * s ^ k :=
        setIntegral_mono_on (hmono.integrableOn_isCompact isCompact_Icc) hrhs_int
          measurableSet_Icc fun s hs ↦ by
          have hsT : s.toNNReal ≤ T := (Real.toNNReal_le_iff_le_coe.mpr hs.2).trans ht
          have hih := ih s.toNNReal hsT
          rw [Real.coe_toNNReal s hs.1, mul_pow] at hih
          linarith [show (A0 * α ^ k / (k.factorial : ℝ)) * s ^ k =
            A0 * (α ^ k * s ^ k) / (k.factorial : ℝ) by ring]
      refine hstep.trans ((mul_le_mul_of_nonneg_left hint_le hα).trans_eq ?_)
      have hfk : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
      change α * ∫ s in Icc (0 : ℝ) t, (A0 * α ^ k / (k.factorial : ℝ)) * s ^ k =
        A0 * (α * (t : ℝ)) ^ (k + 1) / ((k + 1).factorial : ℝ)
      rw [integral_const_mul, integral_pow_Icc t k, Nat.factorial_succ, Nat.cast_mul,
        Nat.cast_succ, mul_pow α (t : ℝ) (k + 1), pow_succ α k, pow_succ (t : ℝ) k]
      field_simp
  let S : ℕ → Ω → ℝ := fun k ω ↦
    sSup ((fun r : ℝ≥0 ↦ ‖Xseq (k + 1) r ω - Xseq k r ω‖) '' Iic T)
  let Eset : ℕ → Set Ω := fun k ↦ {ω | (1 / 2 : ℝ) ^ k ≤ S k ω}
  have hsum_P : ∑' k : ℕ, P (Eset k) ≠ ⊤ := by
    have hE_le (k : ℕ) : P (Eset k) ≤
        ENNReal.ofReal (A0 * (4 * α * (T : ℝ)) ^ k / (k.factorial : ℝ)) := by
      have hS_int : Integrable (fun ω ↦ S k ω ^ 2) P :=
        ((hXseq (k + 1)).sub (hXseq k)).memLp_sSup_norm.integrable_sq
      have hsub : Eset k ⊆ {ω | (1 / 4 : ℝ) ^ k ≤ S k ω ^ 2} := by
        intro ω hω
        have hsq : ((1 / 2 : ℝ) ^ k) ^ 2 ≤ S k ω ^ 2 :=
          pow_le_pow_left₀ (by positivity) hω 2
        have h14 : ((1 / 2 : ℝ) ^ k) ^ 2 = (1 / 4 : ℝ) ^ k := by
          rw [← pow_mul, mul_comm k 2, pow_mul]; norm_num
        rwa [h14] at hsq
      have hmarkov := mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall fun _ ↦ sq_nonneg _)
        hS_int ((1 / 4 : ℝ) ^ k)
      have hpos : (0 : ℝ) < (1 / 4 : ℝ) ^ k := by positivity
      have hreal : P.real (Eset k) ≤ A0 * (4 * α * (T : ℝ)) ^ k / (k.factorial : ℝ) := by
        have h1 : P.real (Eset k) ≤ P.real {ω | (1 / 4 : ℝ) ^ k ≤ S k ω ^ 2} :=
          measureReal_mono hsub
        have h2 : (1 / 4 : ℝ) ^ k * P.real {ω | (1 / 4 : ℝ) ^ k ≤ S k ω ^ 2} ≤
            A0 * (α * (T : ℝ)) ^ k / (k.factorial : ℝ) :=
          hmarkov.trans (hD_ind k T le_rfl)
        have h3 : P.real {ω | (1 / 4 : ℝ) ^ k ≤ S k ω ^ 2} ≤
            (A0 * (α * (T : ℝ)) ^ k / (k.factorial : ℝ)) / (1 / 4 : ℝ) ^ k :=
          (le_div_iff₀' hpos).mpr h2
        refine h1.trans (h3.trans_eq ?_)
        have hfk : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
        have h4k : (1 / 4 : ℝ) ^ k ≠ 0 := by positivity
        have h4mul : (4 * α * (T : ℝ)) ^ k * (1 / 4 : ℝ) ^ k = (α * (T : ℝ)) ^ k := by
          rw [← mul_pow]; congr 1; ring
        field_simp
        rw [← h4mul]
        ring
      rw [← ENNReal.ofReal_toReal (measure_ne_top P (Eset k))]
      exact ENNReal.ofReal_le_ofReal hreal
    have hsumR : Summable (fun k : ℕ ↦ A0 * (4 * α * (T : ℝ)) ^ k / (k.factorial : ℝ)) := by
      simpa only [mul_div_assoc] using
        (Real.summable_pow_div_factorial (4 * α * (T : ℝ))).mul_left A0
    have htsum_ne : ∑' k : ℕ,
        ENNReal.ofReal (A0 * (4 * α * (T : ℝ)) ^ k / (k.factorial : ℝ)) ≠ ⊤ := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by positivity) hsumR]
      exact ENNReal.ofReal_ne_top
    exact ne_top_of_le_ne_top htsum_ne (tsum_le_tsum hE_le)
  have hbc : ∀ᵐ ω ∂P, ∀ᶠ k in atTop, ω ∉ Eset k := ae_eventually_notMem hsum_P
  let good : Set Ω := {ω | ∃ N : ℕ, ∀ k ≥ N, S k ω < (1 / 2 : ℝ) ^ k}
  have hPgoodc : P goodᶜ = 0 := by
    change P {ω | ¬ (∃ N : ℕ, ∀ k ≥ N, S k ω < (1 / 2 : ℝ) ^ k)} = 0
    rw [← ae_iff]
    refine hbc.mono fun ω hω ↦ ?_
    obtain ⟨N, hN⟩ := eventually_atTop.mp hω
    exact ⟨N, fun k hk ↦ lt_of_not_ge (hN k hk)⟩
  let bad : Set Ω := toMeasurable P goodᶜ
  have hbad_meas : MeasurableSet bad := measurableSet_toMeasurable P goodᶜ
  have hPbad : P bad = 0 := by rw [measure_toMeasurable, hPgoodc]
  have hbad_F0 : MeasurableSet[ℱ 0] bad := hβ.measurableSet_zero_of_null hbad_meas hPbad
  let X : ℝ≥0 → Ω → E := fun t ω ↦
    if ω ∈ bad then 0 else limUnder atTop (fun k ↦ Xseq k t ω)
  have hgood_of_nbad {ω : Ω} (hω : ω ∉ bad) : ∃ N : ℕ, ∀ k ≥ N, S k ω < (1 / 2 : ℝ) ^ k :=
    not_not.mp fun hng ↦ hω (subset_toMeasurable P goodᶜ hng)
  have htail_dist {ω : Ω} (hω : ω ∉ bad) :
      ∃ N : ℕ, ∀ n ≥ N, ∀ m ≥ n, ∀ t ≤ T,
        ‖Xseq m t ω - Xseq n t ω‖ ≤ 2 * (1 / 2 : ℝ) ^ n := by
    obtain ⟨N, hN⟩ := hgood_of_nbad hω
    refine ⟨N, fun n hn m hnm t ht ↦ ?_⟩
    have htele : Xseq m t ω - Xseq n t ω =
        ∑ j ∈ Finset.Ico n m, (Xseq (j + 1) t ω - Xseq j t ω) := by
      rw [Finset.sum_Ico_eq_sum_range]
      have hm_eq : n + (m - n) = m := Nat.add_sub_cancel' hnm
      conv_lhs => rw [← hm_eq]
      generalize m - n = d
      induction d with
      | zero => simp
      | succ d ihd =>
        rw [Finset.sum_range_succ, ← ihd, show n + (d + 1) = n + d + 1 by omega]
        abel
    rw [htele]
    calc ‖∑ j ∈ Finset.Ico n m, (Xseq (j + 1) t ω - Xseq j t ω)‖
        ≤ ∑ j ∈ Finset.Ico n m, ‖Xseq (j + 1) t ω - Xseq j t ω‖ := norm_sum_le _ _
      _ ≤ ∑ j ∈ Finset.Ico n m, (1 / 2 : ℝ) ^ j := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          have h1 : ‖Xseq (j + 1) t ω - Xseq j t ω‖ ≤ S j ω :=
            norm_le_sSup_image_Iic ht
              (((hXseq (j + 1)).continuousOn_path ω).sub ((hXseq j).continuousOn_path ω))
          exact h1.trans (hN j (hn.trans (Finset.mem_Ico.mp hj).1)).le
      _ ≤ 2 * (1 / 2 : ℝ) ^ n := by
          rw [Finset.sum_Ico_eq_sum_range]
          have hfac : ∑ k ∈ Finset.range (m - n), (1 / 2 : ℝ) ^ (n + k) =
              (1 / 2 : ℝ) ^ n * ∑ k ∈ Finset.range (m - n), (1 / 2 : ℝ) ^ k := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ pow_add _ n k
          rw [hfac, geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
          have hdiv : ((1 / 2 : ℝ) ^ (m - n) - 1) / (1 / 2 - 1) =
              2 - 2 * (1 / 2 : ℝ) ^ (m - n) := by ring
          rw [hdiv]
          have hnn1 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ n := by positivity
          have hnn2 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (m - n) := by positivity
          nlinarith
  have hlim_pt {ω : Ω} (hω : ω ∉ bad) {t : ℝ≥0} (ht : t ≤ T) :
      Tendsto (fun k ↦ Xseq k t ω) atTop (𝓝 (X t ω)) := by
    have hcauchy : CauchySeq (fun k ↦ Xseq k t ω) := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      obtain ⟨N₁, hN₁⟩ := htail_dist hω
      obtain ⟨N₂, hN₂⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num) :
        Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) atTop (𝓝 0)).const_mul 2).eventually
        (Iio_mem_nhds (by simpa using hε)) |>.exists_forall_of_atTop
      refine ⟨max N₁ N₂, fun m hm n hn ↦ ?_⟩
      rcases le_total n m with hnm | hmn
      · rw [dist_eq_norm]
        exact (hN₁ n ((le_max_left _ _).trans hn) m hnm t ht).trans_lt
          (hN₂ n ((le_max_right _ _).trans hn))
      · rw [dist_comm, dist_eq_norm]
        exact (hN₁ m ((le_max_left _ _).trans hm) n hmn t ht).trans_lt
          (hN₂ m ((le_max_right _ _).trans hm))
    obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete hcauchy
    have hXeq : X t ω = y := by simp only [X, hω, ↓reduceIte, hy.limUnder_eq]
    rwa [hXeq]
  have hunif (ω : Ω) (hω : ω ∉ bad) :
      Tendsto (fun n ↦ sSup ((fun t : ℝ≥0 ↦ ‖X t ω - Xseq n t ω‖) '' Iic T)) atTop (𝓝 0) := by
    obtain ⟨N, hN⟩ := htail_dist hω
    have hbd_ev : ∀ n ≥ N, sSup ((fun t : ℝ≥0 ↦ ‖X t ω - Xseq n t ω‖) '' Iic T) ≤
        2 * (1 / 2 : ℝ) ^ n := by
      intro n hn
      refine csSup_le ((nonempty_Iic (a := T)).image _) ?_
      rintro _ ⟨t, ht, rfl⟩
      have hlim_norm : Tendsto (fun m ↦ ‖Xseq m t ω - Xseq n t ω‖) atTop
          (𝓝 ‖X t ω - Xseq n t ω‖) :=
        (((hlim_pt hω ht).sub tendsto_const_nhds).norm)
      refine le_of_tendsto hlim_norm ?_
      exact eventually_atTop.mpr ⟨n, fun m hnm ↦ hN n hn m hnm t ht⟩
    have hzero : Tendsto (fun n : ℕ ↦ 2 * (1 / 2 : ℝ) ^ n) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num) :
        Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) atTop (𝓝 0)).const_mul 2
    refine squeeze_zero' (Eventually.of_forall fun n ↦
      sSup_norm_image_Iic_nonneg (T := T) (fun t ↦ X t ω - Xseq n t ω))
      (eventually_atTop.mpr ⟨N, hbd_ev⟩) hzero
  have hX_cont (ω : Ω) : ContinuousOn (fun t ↦ X t ω) (Iic T) := by
    by_cases hω : ω ∈ bad
    · have : (fun t : ℝ≥0 ↦ X t ω) = fun _ ↦ 0 := funext fun t ↦ by simp [X, hω]
      rw [this]; exact continuousOn_const
    · have htunif : TendstoUniformlyOn (fun k t ↦ Xseq k t ω) (fun t ↦ X t ω) atTop (Iic T) := by
        rw [Metric.tendstoUniformlyOn_iff]
        intro ε hε
        obtain ⟨N, hN⟩ := htail_dist hω
        obtain ⟨N₂, hN₂⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num) :
          Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) atTop (𝓝 0)).const_mul 2).eventually
          (Iio_mem_nhds (by simpa using hε)) |>.exists_forall_of_atTop
        refine eventually_atTop.mpr ⟨max N N₂, fun n hn t ht ↦ ?_⟩
        rw [dist_eq_norm]
        have hlim_norm : Tendsto (fun m ↦ ‖Xseq m t ω - Xseq n t ω‖) atTop
            (𝓝 ‖X t ω - Xseq n t ω‖) :=
          ((hlim_pt hω ht).sub tendsto_const_nhds).norm
        have hle : ‖X t ω - Xseq n t ω‖ ≤ 2 * (1 / 2 : ℝ) ^ n :=
          le_of_tendsto hlim_norm (eventually_atTop.mpr ⟨n, fun m hnm ↦
            hN n ((le_max_left _ _).trans hn) m hnm t ht⟩)
        exact hle.trans_lt (hN₂ n ((le_max_right _ _).trans hn))
      exact htunif.continuousOn
        (Eventually.of_forall fun k ↦ (hXseq k).continuousOn_path ω).frequently
  have hX_adapt (t : ℝ≥0) (ht : t ≤ T) : StronglyMeasurable[ℱ t] (X t) := by
    let Yk : ℕ → Ω → E := fun k ω ↦ if ω ∈ bad then 0 else Xseq k t ω
    have hYk_sm (k : ℕ) : StronglyMeasurable[ℱ t] (Yk k) := by
      have heq : Yk k = badᶜ.indicator (Xseq k t) := by
        funext ω; by_cases h : ω ∈ bad <;> simp [Yk, h]
      rw [heq]
      exact ((hXseq k).stronglyAdapted ht).indicator
        (ℱ.mono (bot_le : (0 : ℝ≥0) ≤ t) _ hbad_F0).compl
    refine @stronglyMeasurable_of_tendsto Ω E ℕ (ℱ t) _ _ atTop _ _ Yk (X t) hYk_sm ?_
    rw [tendsto_pi_nhds]
    intro ω
    by_cases hω : ω ∈ bad
    · simp only [Yk, X, hω, ↓reduceIte]; exact tendsto_const_nhds
    · simpa only [Yk, hω, ↓reduceIte] using hlim_pt hω ht
  have htail (N : ℕ) := integral_sq_sSup_sub_le_tail hXseq hX_adapt hX_cont hPbad hunif
    hA0 (mul_nonneg hα (NNReal.coe_nonneg T)) (fun k ↦ hD_ind k T le_rfl) N
  have hX_sup : HasContinuousSupMoment ℱ P T 2 X := by
    refine ⟨hX_adapt, hX_cont, ?_⟩
    have hmeas : AEStronglyMeasurable (fun ω ↦ sSup ((fun t : ℝ≥0 ↦ ‖X t ω‖) '' Iic T)) P :=
      (measurable_sSup_norm_image_Iic
        (fun t ht ↦ (hX_adapt t ht).mono (ℱ.le t)) hX_cont).aestronglyMeasurable
    refine ((htail 0).1.add (hXseq 0).memLp_sSup_norm).mono' hmeas (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (sSup_norm_image_Iic_nonneg (T := T) (fun t ↦ X t ω))]
    refine csSup_le ((nonempty_Iic (a := T)).image _) ?_
    rintro _ ⟨t, ht, rfl⟩
    have htri : ‖X t ω‖ ≤ ‖X t ω - Xseq 0 t ω‖ + ‖Xseq 0 t ω‖ := by
      simpa [sub_add_cancel] using norm_add_le (X t ω - Xseq 0 t ω) (Xseq 0 t ω)
    exact htri.trans (add_le_add
      (norm_le_sSup_image_Iic ht ((hX_cont ω).sub ((hXseq 0).continuousOn_path ω)))
      (norm_le_sSup_image_Iic ht ((hXseq 0).continuousOn_path ω)))
  obtain ⟨X_aux, I, hX_aux, hI, hrep_aux⟩ := exists_picard_step hβ e T hξ_meas hξ_lp hC0 hL
    hb_prog hσ_prog hσ_hs hb_bd hσ_bd hb_lip hσ_lip hX_sup
  have hL2_X : Tendsto (fun N ↦
      ∫ ω, (sSup ((fun t : ℝ≥0 ↦ ‖X t ω - Xseq N t ω‖) '' Iic T)) ^ 2 ∂P) atTop (𝓝 0) := by
    have hsum := Real.summable_pow_div_factorial (2 * (α * (T : ℝ)))
    have htail_zero : Tendsto (fun N ↦ ∑' k : ℕ, (2 * (α * (T : ℝ))) ^ (N + k) /
        ((N + k).factorial : ℝ)) atTop (𝓝 0) := by
      have h1 := hsum.hasSum.tendsto_sum_nat
      have heq : (fun N ↦ ∑' k : ℕ, (2 * (α * (T : ℝ))) ^ (N + k) /
          ((N + k).factorial : ℝ)) =
          fun N ↦ (∑' j : ℕ, (2 * (α * (T : ℝ))) ^ j / (j.factorial : ℝ)) -
            ∑ j ∈ Finset.range N, (2 * (α * (T : ℝ))) ^ j / (j.factorial : ℝ) := by
        funext N
        have hshift : ∑' k : ℕ, (2 * (α * (T : ℝ))) ^ (N + k) / ((N + k).factorial : ℝ) =
            ∑' i : ℕ, (2 * (α * (T : ℝ))) ^ (i + N) / ((i + N).factorial : ℝ) :=
          tsum_congr fun i ↦ by rw [add_comm]
        have hsplit := hsum.sum_add_tsum_nat_add N
        linarith
      rw [heq]
      simpa using (tendsto_const_nhds
        (x := ∑' j : ℕ, (2 * (α * (T : ℝ))) ^ j / (j.factorial : ℝ))).sub h1
    refine squeeze_zero (fun N ↦ integral_nonneg fun _ ↦ sq_nonneg _)
      (fun N ↦ (htail N).2) ?_
    simpa using htail_zero.const_mul (2 * A0)
  have hL2_I : Tendsto (fun N ↦
      ∫ ω, (sSup ((fun t : ℝ≥0 ↦ ‖I t ω - Iseq N t ω‖) '' Iic T)) ^ 2 ∂P) atTop (𝓝 0) := by
    refine squeeze_zero (fun N ↦ integral_nonneg fun _ ↦ sq_nonneg _) (fun N ↦ ?_)
      (by simpa using hL2_X.const_mul (4 * (T : ℝ) * L ^ 2))
    have hsubI := hI.wSub hβ (hIseq N)
    refine (hsubI.integral_sq_sSup_norm_le hβ).trans ?_
    have hpt : ∀ᵐ ω ∂P,
        ∫ s in Icc (0 : ℝ) T,
          (σ s.toNNReal ω (X s.toNNReal ω) -
            σ s.toNNReal ω (Xseq N s.toNNReal ω)).hilbertSchmidtNorm ^ 2 ≤
          (T : ℝ) * L ^ 2 * (sSup ((fun t : ℝ≥0 ↦ ‖X t ω - Xseq N t ω‖) '' Iic T)) ^ 2 :=
      hsubI.ae_integrableOn_hilbertSchmidtNorm_sq.mono fun ω hω ↦ by
        calc ∫ s in Icc (0 : ℝ) T,
              (σ s.toNNReal ω (X s.toNNReal ω) -
                σ s.toNNReal ω (Xseq N s.toNNReal ω)).hilbertSchmidtNorm ^ 2
            ≤ ∫ _ in Icc (0 : ℝ) T,
              L ^ 2 * (sSup ((fun t : ℝ≥0 ↦ ‖X t ω - Xseq N t ω‖) '' Iic T)) ^ 2 :=
              setIntegral_mono_on hω (integrableOn_const measure_Icc_lt_top.ne)
                measurableSet_Icc fun s hs ↦ by
                have h1 := (hσ_lip s.toNNReal (Real.toNNReal_le_iff_le_coe.mpr hs.2) ω
                  (X s.toNNReal ω) (Xseq N s.toNNReal ω)).trans
                  (mul_le_mul_of_nonneg_left
                    (norm_le_sSup_image_Iic (Real.toNNReal_le_iff_le_coe.mpr hs.2)
                      ((hX_cont ω).sub ((hXseq N).continuousOn_path ω))) hL)
                have hsq := pow_le_pow_left₀ (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _) h1 2
                simpa [mul_pow] using hsq
          _ = (T : ℝ) * L ^ 2 * (sSup ((fun t : ℝ≥0 ↦ ‖X t ω - Xseq N t ω‖) '' Iic T)) ^ 2 := by
              rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc, sub_zero,
                ENNReal.toReal_ofReal (NNReal.coe_nonneg T)]; ring
    have hint_rhs := ((htail N).1.integrable_sq).const_mul ((T : ℝ) * L ^ 2)
    have hle := integral_mono_ae hsubI.integrable_integral_hilbertSchmidtNorm_sq hint_rhs hpt
    rw [integral_const_mul] at hle
    linarith
  have hdiff_zero :
      ∫ ω, (sSup ((fun t : ℝ≥0 ↦ ‖X t ω - X_aux t ω‖) '' Iic T)) ^ 2 ∂P = 0 := by
    have hle_N (N : ℕ) :
        ∫ ω, (sSup ((fun t : ℝ≥0 ↦ ‖X t ω - X_aux t ω‖) '' Iic T)) ^ 2 ∂P ≤
          3 * (∫ ω, (sSup ((fun t : ℝ≥0 ↦ ‖X t ω - Xseq (N + 1) t ω‖) '' Iic T)) ^ 2 ∂P) +
            3 * ((L * (T : ℝ)) ^ 2 *
              ∫ ω, (sSup ((fun t : ℝ≥0 ↦ ‖X t ω - Xseq N t ω‖) '' Iic T)) ^ 2 ∂P) +
            3 * ∫ ω, (sSup ((fun t : ℝ≥0 ↦ ‖I t ω - Iseq N t ω‖) '' Iic T)) ^ 2 ∂P := by
      have hpt (ω : Ω) :
          (sSup ((fun t : ℝ≥0 ↦ ‖X t ω - X_aux t ω‖) '' Iic T)) ^ 2 ≤
            3 * (sSup ((fun t : ℝ≥0 ↦ ‖X t ω - Xseq (N + 1) t ω‖) '' Iic T)) ^ 2 +
              3 * ((L * (T : ℝ)) ^ 2 *
                (sSup ((fun t : ℝ≥0 ↦ ‖X t ω - Xseq N t ω‖) '' Iic T)) ^ 2) +
              3 * (sSup ((fun t : ℝ≥0 ↦ ‖I t ω - Iseq N t ω‖) '' Iic T)) ^ 2 := by
        have hsup : sSup ((fun t : ℝ≥0 ↦ ‖X t ω - X_aux t ω‖) '' Iic T) ≤
            sSup ((fun t : ℝ≥0 ↦ ‖X t ω - Xseq (N + 1) t ω‖) '' Iic T) +
              L * (T : ℝ) * sSup ((fun t : ℝ≥0 ↦ ‖X t ω - Xseq N t ω‖) '' Iic T) +
              sSup ((fun t : ℝ≥0 ↦ ‖I t ω - Iseq N t ω‖) '' Iic T) := by
          refine csSup_le ((nonempty_Iic (a := T)).image _) ?_
          rintro _ ⟨t, ht, rfl⟩
          have hdecomp : X t ω - X_aux t ω =
              (X t ω - Xseq (N + 1) t ω) +
                ((∫ s in Icc (0 : ℝ) t, b s.toNNReal ω (Xseq N s.toNNReal ω)) -
                  (∫ s in Icc (0 : ℝ) t, b s.toNNReal ω (X s.toNNReal ω))) +
                (Iseq N t ω - I t ω) := by
            rw [hrep_aux t ht ω, hrep_seq N t ht ω]; abel
          dsimp only
          rw [hdecomp]
          have h1 := norm_le_sSup_image_Iic ht
            ((hX_cont ω).sub ((hXseq (N + 1)).continuousOn_path ω))
          have h3 : ‖Iseq N t ω - I t ω‖ ≤
              sSup ((fun r : ℝ≥0 ↦ ‖I r ω - Iseq N r ω‖) '' Iic T) := by
            rw [norm_sub_rev]
            exact norm_le_sSup_image_Iic ht
              ((hI.hasContinuousSupMoment.continuousOn_path ω).sub
                ((hIseq N).hasContinuousSupMoment.continuousOn_path ω))
          have h2 : ‖(∫ s in Icc (0 : ℝ) t, b s.toNNReal ω (Xseq N s.toNNReal ω)) -
              (∫ s in Icc (0 : ℝ) t, b s.toNNReal ω (X s.toNNReal ω))‖ ≤
              L * (T : ℝ) * sSup ((fun r : ℝ≥0 ↦ ‖X r ω - Xseq N r ω‖) '' Iic T) := by
            have hiN := (integrableOn_of_progressive_bound
              (isStronglyProgressiveOn_comp_caratheodory hb_prog hb_cont
                (hXseq N).isStronglyProgressiveOn)
              (fun s hs ω' ↦ hb_bd s hs ω' (Xseq N s ω')) ω).mono_set
              (Icc_subset_Icc_right (NNReal.coe_le_coe.mpr ht))
            have hiX := (integrableOn_of_progressive_bound
              (isStronglyProgressiveOn_comp_caratheodory hb_prog hb_cont
                hX_sup.isStronglyProgressiveOn)
              (fun s hs ω' ↦ hb_bd s hs ω' (X s ω')) ω).mono_set
              (Icc_subset_Icc_right (NNReal.coe_le_coe.mpr ht))
            rw [← integral_sub hiN hiX]
            calc ‖∫ s in Icc (0 : ℝ) t,
                  (b s.toNNReal ω (Xseq N s.toNNReal ω) - b s.toNNReal ω (X s.toNNReal ω))‖
                ≤ ∫ s in Icc (0 : ℝ) t,
                  ‖b s.toNNReal ω (Xseq N s.toNNReal ω) - b s.toNNReal ω (X s.toNNReal ω)‖ :=
                  norm_integral_le_integral_norm _
              _ ≤ ∫ _ in Icc (0 : ℝ) t,
                  L * sSup ((fun r : ℝ≥0 ↦ ‖X r ω - Xseq N r ω‖) '' Iic T) :=
                  setIntegral_mono_on (hiN.sub hiX).norm (integrableOn_const measure_Icc_lt_top.ne)
                    measurableSet_Icc fun s hs ↦ by
                    have hsT : s.toNNReal ≤ T := (Real.toNNReal_le_iff_le_coe.mpr hs.2).trans ht
                    rw [norm_sub_rev]
                    exact (hb_lip s.toNNReal hsT ω (X s.toNNReal ω) (Xseq N s.toNNReal ω)).trans
                      (mul_le_mul_of_nonneg_left
                        (norm_le_sSup_image_Iic hsT
                          ((hX_cont ω).sub ((hXseq N).continuousOn_path ω))) hL)
              _ = (t : ℝ) * (L * sSup ((fun r : ℝ≥0 ↦ ‖X r ω - Xseq N r ω‖) '' Iic T)) := by
                  rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc, sub_zero,
                    ENNReal.toReal_ofReal (NNReal.coe_nonneg t)]
              _ ≤ (T : ℝ) * (L * sSup ((fun r : ℝ≥0 ↦ ‖X r ω - Xseq N r ω‖) '' Iic T)) :=
                  mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr ht)
                    (mul_nonneg hL (sSup_norm_image_Iic_nonneg (T := T)
                      (fun r ↦ X r ω - Xseq N r ω)))
              _ = L * (T : ℝ) * sSup ((fun r : ℝ≥0 ↦ ‖X r ω - Xseq N r ω‖) '' Iic T) := by ring
          exact ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) h3)).trans
            (add_le_add (add_le_add h1 h2) le_rfl)
        have hnn := sSup_norm_image_Iic_nonneg (T := T) (fun t ↦ X t ω - X_aux t ω)
        have ha : (sSup ((fun t : ℝ≥0 ↦ ‖X t ω - X_aux t ω‖) '' Iic T)) ^ 2 ≤
            (sSup ((fun t : ℝ≥0 ↦ ‖X t ω - Xseq (N + 1) t ω‖) '' Iic T) +
              L * (T : ℝ) * sSup ((fun t : ℝ≥0 ↦ ‖X t ω - Xseq N t ω‖) '' Iic T) +
              sSup ((fun t : ℝ≥0 ↦ ‖I t ω - Iseq N t ω‖) '' Iic T)) ^ 2 :=
          pow_le_pow_left₀ hnn hsup 2
        set a := sSup ((fun t : ℝ≥0 ↦ ‖X t ω - Xseq (N + 1) t ω‖) '' Iic T)
        set d := L * (T : ℝ) * sSup ((fun t : ℝ≥0 ↦ ‖X t ω - Xseq N t ω‖) '' Iic T)
        set c := sSup ((fun t : ℝ≥0 ↦ ‖I t ω - Iseq N t ω‖) '' Iic T)
        have h3sq : (a + d + c) ^ 2 ≤ 3 * a ^ 2 + 3 * d ^ 2 + 3 * c ^ 2 := by
          nlinarith [sq_nonneg (a - d), sq_nonneg (d - c), sq_nonneg (c - a)]
        have hd2 : d ^ 2 = (L * (T : ℝ)) ^ 2 *
            (sSup ((fun t : ℝ≥0 ↦ ‖X t ω - Xseq N t ω‖) '' Iic T)) ^ 2 := by
          dsimp only [d]; ring
        linarith
      have h1_int := (htail (N + 1)).1.integrable_sq
      have h2_int := (htail N).1.integrable_sq
      have h3_int := (hI.hasContinuousSupMoment.sub (hIseq N).hasContinuousSupMoment
        ).memLp_sSup_norm.integrable_sq
      have hlhs_int := (hX_sup.sub hX_aux).memLp_sSup_norm.integrable_sq
      have h_int := integral_mono hlhs_int
        (((h1_int.const_mul 3).fun_add ((h2_int.const_mul ((L * (T : ℝ)) ^ 2)).const_mul 3)).fun_add
          (h3_int.const_mul 3)) hpt
      rw [integral_add ((h1_int.const_mul 3).fun_add
          ((h2_int.const_mul ((L * (T : ℝ)) ^ 2)).const_mul 3)) (h3_int.const_mul 3),
        integral_add (h1_int.const_mul 3) ((h2_int.const_mul ((L * (T : ℝ)) ^ 2)).const_mul 3),
        integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul] at h_int
      exact h_int
    have hrhs_zero : Tendsto (fun N : ℕ ↦
        3 * (∫ ω, (sSup ((fun t : ℝ≥0 ↦ ‖X t ω - Xseq (N + 1) t ω‖) '' Iic T)) ^ 2 ∂P) +
          3 * ((L * (T : ℝ)) ^ 2 *
            ∫ ω, (sSup ((fun t : ℝ≥0 ↦ ‖X t ω - Xseq N t ω‖) '' Iic T)) ^ 2 ∂P) +
          3 * ∫ ω, (sSup ((fun t : ℝ≥0 ↦ ‖I t ω - Iseq N t ω‖) '' Iic T)) ^ 2 ∂P)
        atTop (𝓝 0) := by
      have h1 := (hL2_X.comp (tendsto_add_atTop_nat 1)).const_mul 3
      have h2 := (hL2_X.const_mul ((L * (T : ℝ)) ^ 2)).const_mul 3
      have h3 := hL2_I.const_mul 3
      simpa using (h1.add h2).add h3
    exact le_antisymm (ge_of_tendsto hrhs_zero (Eventually.of_forall hle_N))
      (integral_nonneg fun _ ↦ sq_nonneg _)
  have hae_eq : ∀ᵐ ω ∂P, ∀ t ≤ T, X t ω = X_aux t ω := by
    have hae0 := (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _)
      (hX_sup.sub hX_aux).memLp_sSup_norm.integrable_sq).mp hdiff_zero
    filter_upwards [hae0] with ω hω t ht
    have hsup0 : sSup ((fun r : ℝ≥0 ↦ ‖X r ω - X_aux r ω‖) '' Iic T) = 0 := by
      simpa [sq_eq_zero_iff] using hω
    have hle : ‖X t ω - X_aux t ω‖ ≤ 0 :=
      hsup0 ▸ norm_le_sSup_image_Iic ht ((hX_cont ω).sub (hX_aux.continuousOn_path ω))
    exact sub_eq_zero.mp (norm_le_zero_iff.mp hle)
  exact ⟨X, I, hX_sup, hI, hae_eq.mono fun ω hω t ht ↦ (hω t ht).trans (hrep_aux t ht ω)⟩

end GlobalLipschitzSDE

end ProbabilityTheory
