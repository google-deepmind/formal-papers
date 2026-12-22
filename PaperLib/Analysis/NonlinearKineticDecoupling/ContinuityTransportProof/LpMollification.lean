module

public import PaperLib.Analysis.NonlinearKineticDecoupling.ContinuityTransportProof.SobolevSlice

import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.Analysis.Convolution.Young
import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity.Basic
import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity.Bilinear

/-!
# Spatial $L^{p'}$ Bounds, Spatial Mollification, and Flux Integrability

Provides a.e.-$t$ spatial $L^{p'}$ slice finiteness, spatial mollification $L^{p'}$ bounds and
convergence (`mollifySpace_eLpNorm_le`, `tendsto_mollifySpace_eLpNorm_sub`,
`tendsto_mollifySpace_setLIntegral_sub`), and local spacetime integrability of renormalized fluxes
`β(u) • b` and divergence defect terms `div(b) * (u β'(u) - β(u))`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set TopologicalSpace Metric
open scoped ENNReal NNReal ContDiff Convolution Distributions InnerProductSpace Topology

namespace MeasureTheory.ContinuityTransportProof

section LpMollification

lemma ae_slice_memLp_and_eLpNorm_le {d : ℕ} {T : ℝ} {p' : ℝ≥0∞} (hp' : p' ≠ 0)
    {u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hM : ∃ M : ℝ, 0 ≤ M ∧ ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T),
      eLpNorm (u t) p' volume ≤ ENNReal.ofReal M) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T),
      MemLp (u t) p' volume ∧ eLpNorm (u t) p' volume ≤ ENNReal.ofReal M := by
  obtain ⟨M, hM0, hMt⟩ := hM
  refine ⟨M, hM0, hMt.mono fun t ht ↦ ?_⟩
  exact ⟨(memLp_iff_eLpNorm_of_ne_zero hp').mpr (ht.trans_lt ENNReal.ofReal_lt_top), ht⟩

lemma ae_slice_locallyIntegrable_of_memLp {d : ℕ} {T : ℝ} {p' : ℝ≥0∞} (hp' : 1 ≤ p')
    {u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hM : ∃ M : ℝ, 0 ≤ M ∧ ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T),
      eLpNorm (u t) p' volume ≤ ENNReal.ofReal M) :
    ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T), LocallyIntegrable (u t) volume := by
  obtain ⟨_, _, hmem⟩ := ae_slice_memLp_and_eLpNorm_le (zero_lt_one.trans_le hp').ne' hM
  exact hmem.mono fun t ht ↦ ht.1.locallyIntegrable hp'

lemma mollifySpace_eLpNorm_le {d : ℕ} (ε : ℝ) (hε : 0 < ε) (q : ℝ≥0∞) (hq : 1 ≤ q)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : AEStronglyMeasurable f volume) :
    eLpNorm (mollifySpace (volume : Measure (EuclideanSpace ℝ (Fin d))) ε hε f) q volume ≤
      eLpNorm f q volume := by
  rw [MeasureTheory.mollifySpace_eq_convolution]
  have hρ_int : Integrable
      ((mollifierBump (E := EuclideanSpace ℝ (Fin d)) ε hε).normed volume) volume :=
    ContDiffBump.integrable_normed _
  have h1 : eLpNorm
      ((mollifierBump (E := EuclideanSpace ℝ (Fin d)) ε hε).normed volume) 1 volume = 1 := by
    rw [eLpNorm_one_eq_lintegral_eNorm hρ_int.aestronglyMeasurable]
    have hnn : ∀ x, ‖(mollifierBump (E := EuclideanSpace ℝ (Fin d)) ε hε).normed volume x‖ₑ =
        ENNReal.ofReal ((mollifierBump (E := EuclideanSpace ℝ (Fin d)) ε hε).normed volume x) :=
      fun x ↦ by
        rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (ContDiffBump.nonneg_normed _ _)]
    simp_rw [hnn]
    rw [← ofReal_integral_eq_lintegral_ofReal hρ_int
      (ae_of_all _ fun x ↦ ContDiffBump.nonneg_normed _ x),
      ContDiffBump.integral_normed, ENNReal.ofReal_one]
  have hconv := MeasureTheory.eLpNorm_convolution_le
    (L := ContinuousLinearMap.lsmul ℝ ℝ) hρ_int.aestronglyMeasurable hf hq
  have hL : ‖(ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ)‖ₑ ≤ 1 := by
    rw [eNorm_eq_nnNorm, ← ENNReal.coe_one, ENNReal.coe_le_coe, ← NNReal.coe_le_coe]
    exact ContinuousLinearMap.opNorm_lsmul_le
  have hbound : eLpNorm
      ((mollifierBump (E := EuclideanSpace ℝ (Fin d)) ε hε).normed volume ⋆[
        ContinuousLinearMap.lsmul ℝ ℝ, volume] f) q volume ≤
      1 * 1 * eLpNorm f q volume := by
    refine hconv.trans ?_
    gcongr
    exact h1.le
  simpa using hbound

lemma mollifySpace_memLp {d : ℕ} (ε : ℝ) (hε : 0 < ε) (q : ℝ≥0∞) (hq : 1 ≤ q)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : MemLp f q volume) :
    MemLp (mollifySpace (volume : Measure (EuclideanSpace ℝ (Fin d))) ε hε f) q volume :=
  (memLp_iff_eLpNorm_of_pos (zero_lt_one.trans_le hq)).mpr <|
    (mollifySpace_eLpNorm_le ε hε q hq hf.aestronglyMeasurable).trans_lt hf.eLpNorm_lt_top

lemma tendsto_mollifySpace_eLpNorm_sub {d : ℕ} {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq : q ≠ ⊤)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : MemLp f q volume) :
    Tendsto (fun n : ℕ ↦
        eLpNorm (mollifySpace (volume : Measure (EuclideanSpace ℝ (Fin d)))
          (mollifierScale n) (mollifierScale_pos n) f - f) q volume)
      atTop (𝓝 0) := by
  have heq : ∀ n : ℕ,
      mollifySpace (volume : Measure (EuclideanSpace ℝ (Fin d)))
        (mollifierScale n) (mollifierScale_pos n) f - f =
      ((mollifierBump (E := EuclideanSpace ℝ (Fin d))
          (mollifierScale n) (mollifierScale_pos n)).normed volume ⋆[
          ContinuousLinearMap.lsmul ℝ ℝ, volume] f - f) :=
    fun n ↦ by rw [MeasureTheory.mollifySpace_eq_convolution]
  simp_rw [heq]
  exact TauCeti.tendsto_eLpNorm_normed_convolution_sub hq
    (tendsto_mollifierScale.congr fun n ↦ (mollifierBump_rOut _ _).symm) hf

lemma tendsto_mollifySpace_setLIntegral_sub {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : LocallyIntegrable f volume)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K) :
    Tendsto (fun n : ℕ ↦ ∫⁻ x in K,
        ‖mollifySpace (volume : Measure (EuclideanSpace ℝ (Fin d)))
          (mollifierScale n) (mollifierScale_pos n) f x - f x‖ₑ)
      atTop (𝓝 0) := by
  have heq : ∀ n x,
      mollifySpace (volume : Measure (EuclideanSpace ℝ (Fin d)))
        (mollifierScale n) (mollifierScale_pos n) f x - f x =
      ((mollifierBump (E := EuclideanSpace ℝ (Fin d))
          (mollifierScale n) (mollifierScale_pos n)).normed volume ⋆[
          ContinuousLinearMap.lsmul ℝ ℝ, volume] f) x - f x :=
    fun n x ↦ by rw [MeasureTheory.mollifySpace_eq_convolution]
  simp_rw [heq]
  exact TauCeti.tendsto_setLIntegral_enorm_normed_convolution_sub
    (tendsto_mollifierScale.congr fun n ↦ (mollifierBump_rOut _ _).symm) hf hK

lemma integrableOn_comp_renorm_mul_b {d : ℕ} {T : ℝ} {p p' : ℝ≥0∞}
    (hpp' : p.HolderConjugate p')
    {b : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hb_meas : Measurable (Function.uncurry b))
    (hb_lp : ∀ K : Set (EuclideanSpace ℝ (Fin d)), IsCompact K →
      ∫⁻ t in Set.Ioo 0 T, eLpNorm (b t) p (volume.restrict K) < ⊤)
    {u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} (hu : Measurable (Function.uncurry u))
    (hM : ∃ M : ℝ, 0 ≤ M ∧ ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T),
      eLpNorm (u t) p' volume ≤ ENNReal.ofReal M)
    {β : ℝ → ℝ} (hβ_c1 : ContDiff ℝ 1 β)
    (hβ_bd : p' ≠ ⊤ → ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℝ, |deriv β s| ≤ C)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K) :
    IntegrableOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ β (u q.1 q.2) • b q.1 q.2)
      (Set.Ioo 0 T ×ˢ K) volume := by
  obtain ⟨M, hM0, hMt⟩ := hM
  rw [IntegrableOn, volume_prod_restrict_Ioo_compact]
  have hm_prod : Measurable (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ β (u q.1 q.2) • b q.1 q.2) :=
    (hβ_c1.continuous.measurable.comp hu).smul hb_meas
  refine ⟨hm_prod.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  have heq : ∫⁻ q : ℝ × EuclideanSpace ℝ (Fin d),
      ‖β (u q.1 q.2) • b q.1 q.2‖ₑ ∂((volume.restrict (Set.Ioo 0 T)).prod (volume.restrict K)) =
      ∫⁻ t in Set.Ioo 0 T, ∫⁻ x in K, ‖β (u t x)‖ₑ * ‖b t x‖ₑ := by
    rw [lintegral_prod _ hm_prod.eNorm.aemeasurable]
    refine lintegral_congr fun t ↦ lintegral_congr fun x ↦ ?_
    exact eNorm_smul (β (u t x)) (b t x)
  rw [heq]
  by_cases htop : p' = ⊤
  · subst htop
    have hp1 : p = 1 :=
      let _ := hpp'.symm
      (ENNReal.HolderConjugate.eq_top_iff_eq_one ⊤ p).mp rfl
    subst hp1
    obtain ⟨B, hB⟩ := (isCompact_Icc (a := -M) (b := M)).exists_bound_of_continuousOn
      hβ_c1.continuous.continuousOn
    have h_ae : ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T),
        ∫⁻ x in K, ‖β (u t x)‖ₑ * ‖b t x‖ₑ ≤
          ENNReal.ofReal (max B 0) * eLpNorm (b t) 1 (volume.restrict K) := by
      filter_upwards [hMt] with t ht
      have hm_ut : AEStronglyMeasurable (u t) volume :=
        (hu.comp measurable_prodMk_left).aestronglyMeasurable
      have hule : ∀ᵐ x ∂volume.restrict K, |u t x| ≤ M := by
        refine ae_mono Measure.restrict_le_self ?_
        have h1 : ∀ᵐ x ∂volume, ‖u t x‖ₑ ≤ ENNReal.ofReal M :=
          (eNorm_ae_le_eLpNormEssSup (u t) volume).mono fun _ hx ↦
            hx.trans (eLpNorm_exponent_top hm_ut ▸ ht)
        refine h1.mono fun x hx ↦ ?_
        rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_le_ofReal_iff hM0] at hx
        exact hx
      have heLp_bt : eLpNorm (b t) 1 (volume.restrict K) = ∫⁻ x in K, ‖b t x‖ₑ :=
        eLpNorm_one_eq_lintegral_eNorm (hb_meas.comp measurable_prodMk_left).aestronglyMeasurable
      rw [heLp_bt]
      calc ∫⁻ x in K, ‖β (u t x)‖ₑ * ‖b t x‖ₑ
          ≤ ∫⁻ x in K, ENNReal.ofReal (max B 0) * ‖b t x‖ₑ := by
            refine lintegral_mono_ae (hule.mono fun x hx ↦ ?_)
            refine mul_le_mul_left ?_ _
            rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_le_ofReal_iff (le_max_right _ _)]
            exact (hB (u t x) (abs_le.mp hx)).trans (le_max_left _ _)
        _ = ENNReal.ofReal (max B 0) * ∫⁻ x in K, ‖b t x‖ₑ := lintegral_const_mul _
            (hb_meas.comp measurable_prodMk_left).eNorm
    calc ∫⁻ t in Set.Ioo 0 T, ∫⁻ x in K, ‖β (u t x)‖ₑ * ‖b t x‖ₑ
        ≤ ∫⁻ t in Set.Ioo 0 T,
            ENNReal.ofReal (max B 0) * eLpNorm (b t) 1 (volume.restrict K) :=
          lintegral_mono_ae h_ae
      _ = ENNReal.ofReal (max B 0) *
            ∫⁻ t in Set.Ioo 0 T, eLpNorm (b t) 1 (volume.restrict K) := by
          rw [lintegral_const_mul _ (measurable_eLpNorm_of_measurable 1 hb_meas)]
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hb_lp K hK)
  · obtain ⟨C, hC0, hC⟩ := hβ_bd htop
    have hβ_lin : ∀ s : ℝ, |β s| ≤ |β 0| + C * |s| := fun s ↦ by
      have hdiff : ∀ x : ℝ, DifferentiableAt ℝ β x :=
        fun x ↦ hβ_c1.differentiable one_ne_zero x
      have hdist : ‖β s - β 0‖ ≤ C * ‖s - 0‖ :=
        Convex.norm_image_sub_le_of_norm_deriv_le (fun x _ ↦ hdiff x)
          (fun x _ ↦ by simpa [Real.norm_eq_abs] using hC x) convex_univ trivial trivial
      simp only [sub_zero, Real.norm_eq_abs] at hdist
      have htri : |β s| ≤ |β 0| + |β s - β 0| := by
        calc |β s| = |β 0 + (β s - β 0)| := by ring_nf
          _ ≤ |β 0| + |β s - β 0| := abs_add_le _ _
      exact htri.trans (by linarith)
    have hp'1 : 1 ≤ p' := hpp'.symm.one_le
    have hp'0 : p' ≠ 0 := (zero_lt_one.trans_le hp'1).ne'
    have hK_fin : volume K < ⊤ := hK.measure_lt_top
    have h_ae : ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T),
        ∫⁻ x in K, ‖β (u t x)‖ₑ * ‖b t x‖ₑ ≤
          (ENNReal.ofReal |β 0| * (volume K) ^ (1 / p'.toReal) +
            ENNReal.ofReal C * ENNReal.ofReal M) *
            eLpNorm (b t) p (volume.restrict K) := by
      filter_upwards [hMt] with t ht
      have hbt_m : AEStronglyMeasurable (b t) (volume.restrict K) :=
        (hb_meas.comp measurable_prodMk_left).aestronglyMeasurable
      have hβu_m : AEStronglyMeasurable (fun x ↦ β (u t x)) (volume.restrict K) :=
        (hβ_c1.continuous.measurable.comp (hu.comp measurable_prodMk_left)).aestronglyMeasurable
      have hbound : ∫⁻ x in K, ‖β (u t x)‖ₑ * ‖b t x‖ₑ ≤
          eLpNorm (fun x ↦ β (u t x)) p' (volume.restrict K) *
            eLpNorm (b t) p (volume.restrict K) := by
        have hm1 : AEStronglyMeasurable (fun x ↦ ‖β (u t x)‖ * ‖b t x‖) (volume.restrict K) :=
          hβu_m.norm.mul hbt_m.norm
        have h1 : eLpNorm (fun x ↦ ‖β (u t x)‖ * ‖b t x‖) 1 (volume.restrict K) ≤
            eLpNorm (fun x ↦ β (u t x)) p' (volume.restrict K) *
              eLpNorm (b t) p (volume.restrict K) := by
          have hle := eLpNorm_le_eLpNorm_mul_eLpNorm_of_eNorm (fun a b ↦ ‖a‖ * ‖b‖) 1
            (μ := volume.restrict K) (p := p') (q := p) (r := 1)
            (fun _ _ ↦ hm1) hβu_m hbt_m (ae_of_all _ fun x ↦ by
              rw [Real.eNorm_eq_ofReal (mul_nonneg (norm_nonneg _) (norm_nonneg _)),
                ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm, ofReal_norm, one_mul])
          simpa using hle
        rw [eLpNorm_one_eq_lintegral_eNorm hm1] at h1
        refine le_trans ?_ h1
        refine lintegral_mono fun x ↦ le_of_eq ?_
        rw [Real.eNorm_eq_ofReal (mul_nonneg (norm_nonneg _) (norm_nonneg _)),
          ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm, ofReal_norm]
      have h_eLp_uK : eLpNorm (u t) p' (volume.restrict K) ≤ ENNReal.ofReal M :=
        (eLpNorm_mono_measure _ Measure.restrict_le_self).trans ht
      have h_eLp_const : eLpNorm (fun _ : EuclideanSpace ℝ (Fin d) ↦ |β 0|) p'
            (volume.restrict K) ≤
          ENNReal.ofReal |β 0| * (volume K) ^ (1 / p'.toReal) := by
        rw [eLpNorm_const' |β 0| hp'0 htop, Real.eNorm_eq_ofReal_abs, abs_abs,
          Measure.restrict_apply_univ]
      have h_eLp_βu : eLpNorm (fun x ↦ β (u t x)) p' (volume.restrict K) ≤
          ENNReal.ofReal |β 0| * (volume K) ^ (1 / p'.toReal) +
            ENNReal.ofReal C * ENNReal.ofReal M := by
        have hmono : eLpNorm (fun x ↦ β (u t x)) p' (volume.restrict K) ≤
            eLpNorm (fun x ↦ |β 0| + C * |u t x|) p' (volume.restrict K) := by
          refine eLpNorm_mono_real hβu_m fun x ↦ ?_
          exact hβ_lin (u t x)
        have hadd := eLpNorm_add_le (p := p') (μ := volume.restrict K)
          (f := fun _ ↦ |β 0|) (g := fun x ↦ C * |u t x|) hp'1
        have hsmul : eLpNorm (fun x ↦ C * |u t x|) p' (volume.restrict K) =
            ENNReal.ofReal C * eLpNorm (u t) p' (volume.restrict K) := by
          rw [show (fun x ↦ C * |u t x|) = C • fun x ↦ ‖u t x‖ from rfl, eLpNorm_const_smul,
            eLpNorm_norm (f := u t) (hu.comp measurable_prodMk_left).aestronglyMeasurable,
            Real.eNorm_eq_ofReal hC0]
        calc eLpNorm (fun x ↦ β (u t x)) p' (volume.restrict K)
            ≤ eLpNorm (fun x ↦ |β 0| + C * |u t x|) p' (volume.restrict K) := hmono
          _ ≤ eLpNorm (fun _ ↦ |β 0|) p' (volume.restrict K) +
                eLpNorm (fun x ↦ C * |u t x|) p' (volume.restrict K) := hadd
          _ ≤ ENNReal.ofReal |β 0| * (volume K) ^ (1 / p'.toReal) +
                ENNReal.ofReal C * eLpNorm (u t) p' (volume.restrict K) := by
              rw [← hsmul]; exact add_le_add_left h_eLp_const _
          _ ≤ ENNReal.ofReal |β 0| * (volume K) ^ (1 / p'.toReal) +
                ENNReal.ofReal C * ENNReal.ofReal M := by gcongr
      exact hbound.trans (mul_le_mul_left h_eLp_βu _)
    have hfinK : (volume K) ^ (1 / p'.toReal) < ⊤ :=
      ENNReal.rpow_lt_top_of_nonneg (by positivity) hK_fin.ne
    calc ∫⁻ t in Set.Ioo 0 T, ∫⁻ x in K, ‖β (u t x)‖ₑ * ‖b t x‖ₑ
        ≤ ∫⁻ t in Set.Ioo 0 T,
            (ENNReal.ofReal |β 0| * (volume K) ^ (1 / p'.toReal) +
              ENNReal.ofReal C * ENNReal.ofReal M) *
              eLpNorm (b t) p (volume.restrict K) := lintegral_mono_ae h_ae
      _ = (ENNReal.ofReal |β 0| * (volume K) ^ (1 / p'.toReal) +
            ENNReal.ofReal C * ENNReal.ofReal M) *
            ∫⁻ t in Set.Ioo 0 T, eLpNorm (b t) p (volume.restrict K) := by
          rw [lintegral_const_mul _ (measurable_eLpNorm_of_measurable p hb_meas)]
      _ < ⊤ := ENNReal.mul_lt_top
          (ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfinK,
            ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top⟩)
          (hb_lp K hK)

lemma integrableOn_div_mul_defect {d : ℕ} {T : ℝ} {p p' : ℝ≥0∞}
    (hpp' : p.HolderConjugate p')
    {Db : ℝ → EuclideanSpace ℝ (Fin d) →
      (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))}
    (hDb_meas : Measurable (Function.uncurry Db))
    (hdiv_lp : ∫⁻ t in Set.Ioo 0 T,
      eLpNorm (fun x ↦ ∑ i : Fin d, Db t x (EuclideanSpace.single i 1) i) ⊤ volume < ⊤)
    {u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} (hu : Measurable (Function.uncurry u))
    (hM : ∃ M : ℝ, 0 ≤ M ∧ ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T),
      eLpNorm (u t) p' volume ≤ ENNReal.ofReal M)
    {β : ℝ → ℝ} (hβ_c1 : ContDiff ℝ 1 β)
    (hβ_bd : p' ≠ ⊤ → ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℝ, |deriv β s| ≤ C)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K) :
    IntegrableOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
        (∑ i : Fin d, Db q.1 q.2 (EuclideanSpace.single i 1) i) *
          (u q.1 q.2 * deriv β (u q.1 q.2) - β (u q.1 q.2)))
      (Set.Ioo 0 T ×ˢ K) volume := by
  obtain ⟨M, hM0, hMt⟩ := hM
  set divb : ℝ → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun t x ↦ ∑ i : Fin d, Db t x (EuclideanSpace.single i 1) i
  have hdiv_meas : Measurable (Function.uncurry divb) :=
    Finset.measurable_sum Finset.univ fun i _ ↦
      (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).measurable.comp
        ((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin d))
          (EuclideanSpace.single i 1)).continuous.measurable.comp hDb_meas)
  set defb : ℝ → ℝ := fun s ↦ s * deriv β s - β s
  have hdef_cont : Continuous defb :=
    (continuous_id.mul (hβ_c1.continuous_deriv le_rfl)).sub hβ_c1.continuous
  rw [IntegrableOn, volume_prod_restrict_Ioo_compact]
  have hm_prod :
      Measurable (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ divb q.1 q.2 * defb (u q.1 q.2)) :=
    hdiv_meas.mul (hdef_cont.measurable.comp hu)
  refine ⟨hm_prod.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  have heq : ∫⁻ q : ℝ × EuclideanSpace ℝ (Fin d),
      ‖divb q.1 q.2 * defb (u q.1 q.2)‖ₑ
        ∂((volume.restrict (Set.Ioo 0 T)).prod (volume.restrict K)) =
      ∫⁻ t in Set.Ioo 0 T, ∫⁻ x in K, ‖divb t x‖ₑ * ‖defb (u t x)‖ₑ := by
    rw [lintegral_prod _ hm_prod.eNorm.aemeasurable]
    refine lintegral_congr fun t ↦ lintegral_congr fun x ↦ ?_
    dsimp only; rw [eNorm_mul]
  rw [heq]
  have hK_fin : volume K < ⊤ := hK.measure_lt_top
  by_cases htop : p' = ⊤
  · subst htop
    obtain ⟨B, hB⟩ := (isCompact_Icc (a := -M) (b := M)).exists_bound_of_continuousOn
      hdef_cont.continuousOn
    have h_ae : ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T),
        ∫⁻ x in K, ‖divb t x‖ₑ * ‖defb (u t x)‖ₑ ≤
          ENNReal.ofReal (max B 0) * volume K * eLpNorm (divb t) ⊤ volume := by
      filter_upwards [hMt] with t ht
      have hm_ut : AEStronglyMeasurable (u t) volume :=
        (hu.comp measurable_prodMk_left).aestronglyMeasurable
      have hule : ∀ᵐ x ∂volume.restrict K, |u t x| ≤ M := by
        refine ae_mono Measure.restrict_le_self ?_
        have h1 : ∀ᵐ x ∂volume, ‖u t x‖ₑ ≤ ENNReal.ofReal M :=
          (eNorm_ae_le_eLpNormEssSup (u t) volume).mono fun _ hx ↦
            hx.trans (eLpNorm_exponent_top hm_ut ▸ ht)
        refine h1.mono fun x hx ↦ ?_
        rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_le_ofReal_iff hM0] at hx
        exact hx
      have hdiv_le : ∀ᵐ x ∂volume.restrict K, ‖divb t x‖ₑ ≤ eLpNorm (divb t) ⊤ volume := by
        refine ae_mono Measure.restrict_le_self ?_
        have hm_d : AEStronglyMeasurable (divb t) volume :=
          (hdiv_meas.comp measurable_prodMk_left).aestronglyMeasurable
        exact (eNorm_ae_le_eLpNormEssSup (divb t) volume).mono fun _ hx ↦
          hx.trans (eLpNorm_exponent_top hm_d).ge
      calc ∫⁻ x in K, ‖divb t x‖ₑ * ‖defb (u t x)‖ₑ
          ≤ ∫⁻ _ in K, eLpNorm (divb t) ⊤ volume * ENNReal.ofReal (max B 0) := by
            refine lintegral_mono_ae ((hdiv_le.and hule).mono fun x ⟨hd, hu⟩ ↦ ?_)
            refine mul_le_mul' hd ?_
            rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_le_ofReal_iff (le_max_right _ _)]
            exact (hB (u t x) (abs_le.mp hu)).trans (le_max_left _ _)
        _ = ENNReal.ofReal (max B 0) * volume K * eLpNorm (divb t) ⊤ volume := by
            rw [setLIntegral_const]
            ac_rfl
    calc ∫⁻ t in Set.Ioo 0 T, ∫⁻ x in K, ‖divb t x‖ₑ * ‖defb (u t x)‖ₑ
        ≤ ∫⁻ t in Set.Ioo 0 T,
            ENNReal.ofReal (max B 0) * volume K * eLpNorm (divb t) ⊤ volume :=
          lintegral_mono_ae h_ae
      _ = ENNReal.ofReal (max B 0) * volume K *
            ∫⁻ t in Set.Ioo 0 T, eLpNorm (divb t) ⊤ volume := by
          rw [lintegral_const_mul _ (measurable_eLpNorm_of_measurable ⊤ hdiv_meas)]
      _ < ⊤ := ENNReal.mul_lt_top
          (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hK_fin) hdiv_lp
  · obtain ⟨C, hC0, hC⟩ := hβ_bd htop
    have hβ_lin : ∀ s : ℝ, |β s| ≤ |β 0| + C * |s| := fun s ↦ by
      have hdiff : ∀ x : ℝ, DifferentiableAt ℝ β x :=
        fun x ↦ hβ_c1.differentiable one_ne_zero x
      have hdist : ‖β s - β 0‖ ≤ C * ‖s - 0‖ :=
        Convex.norm_image_sub_le_of_norm_deriv_le (fun x _ ↦ hdiff x)
          (fun x _ ↦ by simpa [Real.norm_eq_abs] using hC x) convex_univ trivial trivial
      simp only [sub_zero, Real.norm_eq_abs] at hdist
      have htri : |β s| ≤ |β 0| + |β s - β 0| := by
        calc |β s| = |β 0 + (β s - β 0)| := by ring_nf
          _ ≤ |β 0| + |β s - β 0| := abs_add_le _ _
      exact htri.trans (by linarith)
    have hdef_lin : ∀ s : ℝ, |defb s| ≤ |β 0| + (2 * C) * |s| := fun s ↦ by
      have h1 : |defb s| ≤ |s| * |deriv β s| + |β s| := by
        dsimp only [defb]
        exact (abs_sub _ _).trans (by rw [abs_mul])
      have h2 : |s| * |deriv β s| ≤ C * |s| :=
        (mul_le_mul_of_nonneg_left (hC s) (abs_nonneg s)).trans_eq (mul_comm _ _)
      linarith [hβ_lin s]
    set C1 : ℝ≥0∞ := eLpNorm (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ)) p (volume.restrict K)
    have hC1_fin : C1 < ⊤ := by
      dsimp only [C1]
      have : IsFiniteMeasure (volume.restrict K) := ⟨by simpa using hK_fin⟩
      exact (memLp_const (1 : ℝ) (μ := volume.restrict K) (p := p)).eLpNorm_lt_top
    have h_ae : ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T),
        ∫⁻ x in K, ‖divb t x‖ₑ * ‖defb (u t x)‖ₑ ≤
          (ENNReal.ofReal |β 0| * volume K +
            ENNReal.ofReal (2 * C) * ENNReal.ofReal M * C1) *
            eLpNorm (divb t) ⊤ volume := by
      filter_upwards [hMt] with t ht
      have hm_d : AEStronglyMeasurable (divb t) volume :=
        (hdiv_meas.comp measurable_prodMk_left).aestronglyMeasurable
      have hdiv_le : ∀ᵐ x ∂volume.restrict K, ‖divb t x‖ₑ ≤ eLpNorm (divb t) ⊤ volume := by
        refine ae_mono Measure.restrict_le_self ?_
        exact (eNorm_ae_le_eLpNormEssSup (divb t) volume).mono fun _ hx ↦
          hx.trans (eLpNorm_exponent_top hm_d).ge
      have hut_m : AEStronglyMeasurable (u t) (volume.restrict K) :=
        (hu.comp measurable_prodMk_left).aestronglyMeasurable
      have h_u_L1 : ∫⁻ x in K, ‖u t x‖ₑ ≤ ENNReal.ofReal M * C1 := by
        have hm1 : AEStronglyMeasurable (fun x ↦ ‖u t x‖ * ‖(1 : ℝ)‖) (volume.restrict K) :=
          hut_m.norm.mul aestronglyMeasurable_const
        have hH : eLpNorm (fun x ↦ ‖u t x‖ * ‖(1 : ℝ)‖) 1 (volume.restrict K) ≤
            eLpNorm (u t) p' (volume.restrict K) * C1 := by
          have hle := eLpNorm_le_eLpNorm_mul_eLpNorm_of_eNorm (fun a b ↦ ‖a‖ * ‖b‖) 1
            (μ := volume.restrict K) (p := p') (q := p) (r := 1)
            (fun _ _ ↦ hm1) hut_m aestronglyMeasurable_const (ae_of_all _ fun x ↦ by
              rw [Real.eNorm_eq_ofReal (mul_nonneg (norm_nonneg _) (norm_nonneg _)),
                ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm, ofReal_norm, one_mul])
          simpa using hle
        rw [eLpNorm_one_eq_lintegral_eNorm hm1] at hH
        have h_eq : ∫⁻ x in K, ‖u t x‖ₑ = ∫⁻ x in K, ‖‖u t x‖ * ‖(1 : ℝ)‖‖ₑ := by
          refine lintegral_congr fun x ↦ ?_
          rw [norm_one, mul_one, Real.eNorm_eq_ofReal (norm_nonneg _), ofReal_norm]
        have hle_u : eLpNorm (u t) p' (volume.restrict K) ≤ ENNReal.ofReal M :=
          (eLpNorm_mono_measure _ Measure.restrict_le_self).trans ht
        exact h_eq ▸ hH.trans (mul_le_mul_left hle_u _)
      have h_def_L1 : ∫⁻ x in K, ‖defb (u t x)‖ₑ ≤
          ENNReal.ofReal |β 0| * volume K + ENNReal.ofReal (2 * C) * ENNReal.ofReal M * C1 := by
        have hpt : ∀ x, ‖defb (u t x)‖ₑ ≤
            ENNReal.ofReal |β 0| + ENNReal.ofReal (2 * C) * ‖u t x‖ₑ := fun x ↦ by
          rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs,
            ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_add (abs_nonneg _) (by positivity)]
          exact ENNReal.ofReal_le_ofReal (hdef_lin (u t x))
        have hcm : (∫⁻ x in K, ENNReal.ofReal (2 * C) * ‖u t x‖ₑ) =
            ENNReal.ofReal (2 * C) * ∫⁻ x in K, ‖u t x‖ₑ :=
          lintegral_const_mul _ (hu.comp measurable_prodMk_left).eNorm
        calc ∫⁻ x in K, ‖defb (u t x)‖ₑ
            ≤ ∫⁻ x in K, (ENNReal.ofReal |β 0| + ENNReal.ofReal (2 * C) * ‖u t x‖ₑ) :=
                lintegral_mono hpt
          _ = (∫⁻ _ in K, ENNReal.ofReal |β 0|) +
                (∫⁻ x in K, ENNReal.ofReal (2 * C) * ‖u t x‖ₑ) :=
                lintegral_add_left measurable_const _
          _ = ENNReal.ofReal |β 0| * volume K +
                ENNReal.ofReal (2 * C) * ∫⁻ x in K, ‖u t x‖ₑ := by
                rw [setLIntegral_const, hcm]
          _ ≤ ENNReal.ofReal |β 0| * volume K +
                ENNReal.ofReal (2 * C) * (ENNReal.ofReal M * C1) := by gcongr
          _ = ENNReal.ofReal |β 0| * volume K +
                ENNReal.ofReal (2 * C) * ENNReal.ofReal M * C1 := by ring
      calc ∫⁻ x in K, ‖divb t x‖ₑ * ‖defb (u t x)‖ₑ
          ≤ ∫⁻ x in K, eLpNorm (divb t) ⊤ volume * ‖defb (u t x)‖ₑ := by
            refine lintegral_mono_ae (hdiv_le.mono fun x hx ↦ mul_le_mul_left hx _)
        _ = eLpNorm (divb t) ⊤ volume * ∫⁻ x in K, ‖defb (u t x)‖ₑ :=
            lintegral_const_mul _ (hdef_cont.measurable.comp (hu.comp measurable_prodMk_left)).eNorm
        _ ≤ eLpNorm (divb t) ⊤ volume *
              (ENNReal.ofReal |β 0| * volume K +
                ENNReal.ofReal (2 * C) * ENNReal.ofReal M * C1) := mul_le_mul_right h_def_L1 _
        _ = (ENNReal.ofReal |β 0| * volume K +
              ENNReal.ofReal (2 * C) * ENNReal.ofReal M * C1) *
              eLpNorm (divb t) ⊤ volume := mul_comm _ _
    calc ∫⁻ t in Set.Ioo 0 T, ∫⁻ x in K, ‖divb t x‖ₑ * ‖defb (u t x)‖ₑ
        ≤ ∫⁻ t in Set.Ioo 0 T,
            (ENNReal.ofReal |β 0| * volume K +
              ENNReal.ofReal (2 * C) * ENNReal.ofReal M * C1) *
              eLpNorm (divb t) ⊤ volume := lintegral_mono_ae h_ae
      _ = (ENNReal.ofReal |β 0| * volume K +
            ENNReal.ofReal (2 * C) * ENNReal.ofReal M * C1) *
            ∫⁻ t in Set.Ioo 0 T, eLpNorm (divb t) ⊤ volume := by
          rw [lintegral_const_mul _ (measurable_eLpNorm_of_measurable ⊤ hdiv_meas)]
      _ < ⊤ := ENNReal.mul_lt_top
          (ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top hK_fin,
            ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
              hC1_fin⟩)
          hdiv_lp

end LpMollification

end MeasureTheory.ContinuityTransportProof
