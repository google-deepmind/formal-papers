module

public import PaperLib.Analysis.SeveralComplexVariables.Plurisubharmonic.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import TauCeti.Analysis.Complex.Wirtinger.Weak

import PaperLib.Analysis.Complex.PlanarHormander.Mollification
import PaperLib.Analysis.Complex.SubharmonicApproximation.Order
import PaperLib.Analysis.SeveralComplexVariables.LeviCriterion
import PaperLib.Analysis.SeveralComplexVariablesDbar.PseudoconvexHormander
import PaperLib.Analysis.SeveralComplexVariablesDbar.WeylRegularity
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Analysis.Complex.QuadraticLeviForm
import TauCeti.Analysis.Complex.Wirtinger.Weyl
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
import TauCeti.MeasureTheory.Function.Lp.UniformConvex
import TauCeti.Topology.Algebra.Module.WeakSpace.Basic
import TauCeti.Topology.Algebra.Module.WeakSpace.DiagonalNet
import TauCeti.Topology.Algebra.Module.WeakSpace.GammaConvergence
import TauCeti.Topology.Algebra.Module.WeakSpace.Semicontinuity

/-!
# One-Dimensional Hörmander Weighted `L²` `∂̄`-Existence Theorem

Establishes the planar (`ℂ`) Hörmander weighted `L²` `∂̄`-existence theorem for `C²` and arbitrary
real-valued subharmonic weights `u : ℂ → ℝ`, proved in Lean with standard axioms.

## Main declarations

* `Complex.exists_hasWeakConjWirtingerDerivOn_hormander_l2_of_contDiff`:
  weighted `L²` `∂̄`-existence theorem for `C²` planar subharmonic weights.
* `Complex.exists_hasWeakConjWirtingerDerivOn_hormander_l2`:
  weighted `L²` `∂̄`-existence theorem for arbitrary real-valued planar subharmonic weights, via
  radial smooth mollification and weak compactness in weighted `L²`.

## References

* Adi Glücksam, Leticia Pardo-Simón, *Simply Connected Wandering Domains of Small Order Entire
  Functions*, arXiv:2511.23343 (2025) (source licensed under CC BY 4.0).
-/

public section

open ComplexConjugate Filter MeasureTheory Metric Set TauCeti TopologicalSpace
open scoped ContDiff ENNReal InnerProductSpace NNReal Real Topology

namespace Complex

private lemma exists_upper_bound_on_compact {u : ℂ → ℝ} (hu : UpperSemicontinuous u)
    {K : Set ℂ} (hK : IsCompact K) : ∃ M : ℝ, ∀ z ∈ K, u z ≤ M := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, by simp⟩
  · obtain ⟨z₀, _, hz₀⟩ := (hu.upperSemicontinuousOn K).exists_isMaxOn hne hK
    exact ⟨u z₀, fun z hz ↦ isMaxOn_iff.1 hz₀ z hz⟩

section PlanarHormanderL2

private noncomputable def finOneComplexCLE : (Fin 1 → ℂ) ≃L[ℂ] ℂ :=
  ContinuousLinearEquiv.funUnique (Fin 1) ℂ ℂ

private noncomputable def finOneComplexIso : (Fin 1 → ℂ) ≃ₗᵢ[ℝ] ℂ where
  toLinearEquiv := finOneComplexCLE.toLinearEquiv.restrictScalars ℝ
  norm_map' z := by simp [finOneComplexCLE, Pi.norm_def]

private lemma finOneComplexIso_mp :
    MeasurePreserving finOneComplexIso (volume : Measure (Fin 1 → ℂ)) (volume : Measure ℂ) := by
  have h1 : MeasurePreserving (MeasurableEquiv.funUnique (Fin 1) ℂ)
      (volume : Measure (Fin 1 → ℂ)) (volume : Measure ℂ) :=
    MeasureTheory.volume_preserving_funUnique (Fin 1) ℂ
  have heq : (finOneComplexIso : (Fin 1 → ℂ) → ℂ) = MeasurableEquiv.funUnique (Fin 1) ℂ := rfl
  rwa [heq]

private lemma hasWeakConjWirtingerDerivOn_of_hasWeakDelBarOn_finOne
    {u g : ℂ → ℂ} (h : HasWeakDelBarOn volume Set.univ (u ∘ finOneComplexIso)
      (fun _ z ↦ g (finOneComplexIso z))) :
    HasWeakConjWirtingerDerivOn volume ⊤ u g := by
  have hmp := finOneComplexIso_mp
  let hme : (Fin 1 → ℂ) ≃ᵐ ℂ := finOneComplexIso.toHomeomorph.toMeasurableEquiv
  have hloc : ∀ (f : ℂ → ℂ),
      LocallyIntegrableOn (f ∘ finOneComplexIso) Set.univ volume →
      LocallyIntegrableOn f (⊤ : Opens ℂ) volume := fun f hf z _ ↦ by
    obtain ⟨t, ht_nhds, hft⟩ := hf (finOneComplexIso.symm z) (mem_univ _)
    rw [nhdsWithin_univ] at ht_nhds
    obtain ⟨U, hU_sub, hU_open, hzU⟩ := _root_.mem_nhds_iff.1 ht_nhds
    let s : Set ℂ := finOneComplexIso.symm ⁻¹' U
    have hs_open : IsOpen s := hU_open.preimage finOneComplexIso.symm.continuous
    have hzs : z ∈ s := hzU
    refine ⟨s, mem_nhdsWithin_of_mem_nhds (hs_open.mem_nhds hzs), ?_⟩
    rw [IntegrableOn, ← hmp.map_eq]
    have hpre : hme ⁻¹' s = U := by
      ext x
      change (finOneComplexIso.symm (finOneComplexIso x) ∈ U) ↔ x ∈ U
      rw [finOneComplexIso.symm_apply_apply]
    change IntegrableOn f s (Measure.map hme volume)
    rw [integrableOn_map_equiv hme, hpre]
    exact hft.mono_set hU_sub
  refine (TauCeti.hasWeakConjWirtingerDerivOn_iff).2
    ⟨inferInstance, hloc u h.locallyIntegrableOn, hloc g (h.locallyIntegrableOn_deriv 0),
      fun φ ↦ ?_⟩
  let ψ : (Fin 1 → ℂ) → ℂ := fun z ↦ ((φ (finOneComplexIso z) : ℝ) : ℂ)
  have hψ_sm : ContDiff ℝ ∞ ψ := ofRealCLM.contDiff.comp
    (φ.contDiff.comp finOneComplexIso.toContinuousLinearEquiv.toContinuousLinearMap.contDiff)
  have hψ_cpt : HasCompactSupport ψ :=
    (φ.hasCompactSupport.comp_homeomorph finOneComplexIso.toHomeomorph).comp_left ofReal_zero
  have hibp := h.integral_mul_conjWirtingerDeriv_eq_neg hψ_sm hψ_cpt (subset_univ _) 0
  have h_e0 : finOneComplexIso (Pi.single 0 (1 : ℂ)) = 1 := by
    simp [finOneComplexIso, finOneComplexCLE]
  have h_eI : finOneComplexIso (I • Pi.single 0 (1 : ℂ)) = I := by
    simp [finOneComplexIso, finOneComplexCLE]
  have hd_psi : ∀ z : Fin 1 → ℂ,
      TauCeti.conjWirtingerDeriv ψ z (Pi.single 0 1) =
        (2 : ℂ)⁻¹ * (((lineDeriv ℝ (φ : ℂ → ℝ) (finOneComplexIso z) 1 : ℝ) : ℂ) +
          I * ((lineDeriv ℝ (φ : ℂ → ℝ) (finOneComplexIso z) I : ℝ) : ℂ)) := fun z ↦ by
    have hfd : HasFDerivAt ψ
        ((ofRealCLM.comp (fderiv ℝ (φ : ℂ → ℝ) (finOneComplexIso z))).comp
          finOneComplexIso.toContinuousLinearEquiv.toContinuousLinearMap) z :=
      (ofRealCLM.hasFDerivAt.comp (finOneComplexIso z)
        ((φ.contDiff.differentiable (by simp) (finOneComplexIso z)).hasFDerivAt)).comp z
        finOneComplexIso.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt
    have hld1 : lineDeriv ℝ (φ : ℂ → ℝ) (finOneComplexIso z) 1 =
        fderiv ℝ (φ : ℂ → ℝ) (finOneComplexIso z) 1 :=
      (φ.contDiff.differentiable (by simp) _).lineDeriv_eq_fderiv
    have hldI : lineDeriv ℝ (φ : ℂ → ℝ) (finOneComplexIso z) I =
        fderiv ℝ (φ : ℂ → ℝ) (finOneComplexIso z) I :=
      (φ.contDiff.differentiable (by simp) _).lineDeriv_eq_fderiv
    have h_iso_eq : ∀ x : Fin 1 → ℂ,
        (finOneComplexIso.toContinuousLinearEquiv.toContinuousLinearMap :
          (Fin 1 → ℂ) →L[ℝ] ℂ) x = finOneComplexIso x := fun _ ↦ rfl
    rw [TauCeti.conjWirtingerDeriv_apply, hfd.fderiv]
    simp only [ContinuousLinearMap.comp_apply, h_iso_eq, ofRealCLM_apply, h_e0, h_eI, ← hld1,
      ← hldI, smul_eq_mul]
  simp_rw [hd_psi] at hibp
  dsimp only [ψ, Function.comp_apply] at hibp
  have hL : (∫ z : Fin 1 → ℂ, u (finOneComplexIso z) *
      ((2 : ℂ)⁻¹ * (((lineDeriv ℝ (φ : ℂ → ℝ) (finOneComplexIso z) 1 : ℝ) : ℂ) +
        I * ((lineDeriv ℝ (φ : ℂ → ℝ) (finOneComplexIso z) I : ℝ) : ℂ)))) =
      ∫ w : ℂ, u w * ((2 : ℂ)⁻¹ * (((lineDeriv ℝ (φ : ℂ → ℝ) w 1 : ℝ) : ℂ) +
        I * ((lineDeriv ℝ (φ : ℂ → ℝ) w I : ℝ) : ℂ))) :=
    hmp.integral_comp hme.measurableEmbedding (fun w : ℂ ↦ u w * ((2 : ℂ)⁻¹ *
      (((lineDeriv ℝ (φ : ℂ → ℝ) w 1 : ℝ) : ℂ) +
        I * ((lineDeriv ℝ (φ : ℂ → ℝ) w I : ℝ) : ℂ))))
  have hR : (∫ z : Fin 1 → ℂ, g (finOneComplexIso z) * ((φ (finOneComplexIso z) : ℝ) : ℂ)) =
      ∫ w : ℂ, g w * (φ w : ℂ) :=
    hmp.integral_comp hme.measurableEmbedding (fun w : ℂ ↦ g w * (φ w : ℂ))
  rw [hL, hR] at hibp
  have hu_loc' := hloc u h.locallyIntegrableOn
  have hi1 : Integrable (fun w : ℂ ↦ lineDeriv ℝ (φ : ℂ → ℝ) w 1 • u w) volume := by
    have := ((LineDeriv.lineDerivOp (1 : ℂ) φ)).integrable_smul hu_loc'
    simpa [TestFunction.lineDerivOp_apply] using this
  have hiI : Integrable (fun w : ℂ ↦ lineDeriv ℝ (φ : ℂ → ℝ) w I • u w) volume := by
    have := ((LineDeriv.lineDerivOp I φ)).integrable_smul hu_loc'
    simpa [TestFunction.lineDerivOp_apply] using this
  have hi_eq : (fun w : ℂ ↦ u w * ((2 : ℂ)⁻¹ * (((lineDeriv ℝ (φ : ℂ → ℝ) w 1 : ℝ) : ℂ) +
      I * ((lineDeriv ℝ (φ : ℂ → ℝ) w I : ℝ) : ℂ)))) =
      fun w : ℂ ↦ (2 : ℂ)⁻¹ • (lineDeriv ℝ (φ : ℂ → ℝ) w 1 • u w +
        I • (lineDeriv ℝ (φ : ℂ → ℝ) w I • u w)) := by
    ext w
    simp only [smul_eq_mul, Complex.real_smul]
    ring
  rw [hi_eq, integral_smul,
    integral_add hi1 (hiI.smul I : Integrable (fun w ↦ I • _) _), integral_smul] at hibp
  have hmul2 := congrArg ((2 : ℂ) * ·) hibp
  rw [← smul_eq_mul, smul_smul, show (2 : ℂ) * (2 : ℂ)⁻¹ = 1 by norm_num, one_smul] at hmul2
  have hrhs : (2 : ℂ) * -∫ w : ℂ, g w * (φ w : ℂ) =
      -(2 : ℂ) • ∫ w : ℂ, (φ w : ℝ) • g w := by
    rw [neg_smul, ← integral_smul]
    simp only [smul_eq_mul, Complex.real_smul, mul_neg, mul_comm (g _), ← integral_const_mul]
  simpa [hrhs] using hmul2

/-- **One-dimensional Hörmander weighted `L²` `∂̄`-existence theorem for `C²` planar
subharmonic weights.** -/
theorem exists_hasWeakConjWirtingerDerivOn_hormander_l2_of_contDiff
    {u : ℂ → ℝ} (hu_c2 : ContDiff ℝ 2 u)
    (hu_psh : IsPlurisubharmonicOn (fun z ↦ (u z : EReal)) Set.univ)
    {g : ℂ → ℂ} (hg_meas : AEStronglyMeasurable g volume)
    (hg_int : Integrable (fun z ↦ ‖g z‖ ^ 2 * Real.exp (-u z)) volume) :
    ∃ β : ℂ → ℂ,
      AEStronglyMeasurable β volume ∧
      (∀ K : Set ℂ, IsCompact K → IntegrableOn (fun z ↦ ‖β z‖ ^ 2) K volume) ∧
      HasWeakConjWirtingerDerivOn volume ⊤ β g ∧
      Integrable (fun z ↦ ‖β z‖ ^ 2 / (1 + ‖z‖ ^ 2) ^ 2 * Real.exp (-u z)) volume ∧
      ∫ z, ‖β z‖ ^ 2 / (1 + ‖z‖ ^ 2) ^ 2 * Real.exp (-u z) ≤
        2⁻¹ * ∫ z, ‖g z‖ ^ 2 * Real.exp (-u z) := by
  have hmp := finOneComplexIso_mp
  let φ : (Fin 1 → ℂ) → ℝ := u ∘ finOneComplexIso
  have hφ_c2 : ContDiffOn ℝ 2 φ Set.univ :=
    (hu_c2.comp finOneComplexIso.toContinuousLinearEquiv.toContinuousLinearMap.contDiff).contDiffOn
  have hφ_psh : IsPlurisubharmonicOn (fun z ↦ (φ z : EReal)) Set.univ := by
    simpa [φ, finOneComplexIso] using
      hu_psh.comp_continuousLinearMap finOneComplexCLE.toContinuousLinearMap
  let f : Fin 1 → (Fin 1 → ℂ) → ℂ := fun _ z ↦ g (finOneComplexIso z)
  have hf_int : ∀ j : Fin 1,
      IntegrableOn (fun z ↦ ‖f j z‖ ^ 2 * Real.exp (-φ z)) Set.univ volume :=
    fun _ ↦ by
      rw [integrableOn_univ]
      exact (hmp.integrable_comp_emb
        finOneComplexIso.toHomeomorph.toMeasurableEquiv.measurableEmbedding |>.2 hg_int)
  have hg_loc_fin : LocallyIntegrable (f 0) volume := by
    intro x
    refine ⟨ball x 1, ball_mem_nhds x one_pos, ?_⟩
    have hc : Continuous φ := hu_c2.continuous.comp finOneComplexIso.continuous
    obtain ⟨M, hM⟩ := (isCompact_closedBall x 1).exists_bound_of_continuousOn hc.continuousOn
    have hmeas : AEStronglyMeasurable (f 0) (volume.restrict (ball x 1)) :=
      ((hmp.aestronglyMeasurable_comp_iff
        finOneComplexIso.toHomeomorph.toMeasurableEquiv.measurableEmbedding).2
          hg_meas).mono_measure Measure.restrict_le_self
    refine ((integrableOn_const (C := (1 : ℝ)) measure_ball_lt_top.ne).add
      ((hf_int 0).mono_set (subset_univ _) |>.const_mul (Real.exp M))).mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
    have hMz : φ z ≤ M := (le_abs_self (φ z)).trans (hM z (ball_subset_closedBall hz))
    have hexp : 1 ≤ Real.exp M * Real.exp (-φ z) :=
      Real.exp_add M (-φ z) ▸ Real.one_le_exp (by linarith)
    dsimp only [Pi.add_apply]
    nlinarith [sq_nonneg (‖f 0 z‖ - 1), sq_nonneg ‖f 0 z‖]
  have hf_closed : IsWeakDelBarClosedOn volume Set.univ f :=
    isWeakDelBarClosedOn_of_subsingleton fun _ ↦ hg_loc_fin.locallyIntegrableOn _
  obtain ⟨v, hv_weak, hv_int, hv_le⟩ :=
    exists_hasWeakDelBarOn_hormander_l2_psh_weight_of_isPseudoconvex
      (μ := (volume : Measure (Fin 1 → ℂ))) isPseudoconvex_univ hφ_c2 hφ_psh hf_closed hf_int
  let β : ℂ → ℂ := v ∘ finOneComplexIso.symm
  have hβ_weak : HasWeakConjWirtingerDerivOn volume ⊤ β g := by
    refine hasWeakConjWirtingerDerivOn_of_hasWeakDelBarOn_finOne ?_
    convert hv_weak using 1
    ext z; simp [β]
  have hβ_meas : AEStronglyMeasurable β volume := by
    simpa [Measure.restrict_univ] using hβ_weak.locallyIntegrableOn.aestronglyMeasurable
  have heq_w : (fun z : Fin 1 → ℂ ↦ ‖v z‖ ^ 2 / (1 + ∑ j : Fin 1, ‖z j‖ ^ 2) ^ 2 *
      Real.exp (-φ z)) =
      fun z : Fin 1 → ℂ ↦ ‖β (finOneComplexIso z)‖ ^ 2 /
        (1 + ‖finOneComplexIso z‖ ^ 2) ^ 2 * Real.exp (-u (finOneComplexIso z)) := by
    ext z
    have hnorm : ‖finOneComplexIso z‖ = ‖z 0‖ := by simp [finOneComplexIso, finOneComplexCLE]
    simp [β, φ, hnorm, finOneComplexIso.symm_apply_apply]
  rw [integrableOn_univ, heq_w] at hv_int
  have hβ_int : Integrable (fun z ↦ ‖β z‖ ^ 2 / (1 + ‖z‖ ^ 2) ^ 2 * Real.exp (-u z)) volume :=
    (hmp.integrable_comp_emb
      finOneComplexIso.toHomeomorph.toMeasurableEquiv.measurableEmbedding).1 hv_int
  have hβ_l2loc : ∀ K : Set ℂ, IsCompact K → IntegrableOn (fun z ↦ ‖β z‖ ^ 2) K volume :=
    fun K hK ↦ by
      obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
      obtain ⟨M, hM⟩ := exists_upper_bound_on_compact hu_c2.continuous.upperSemicontinuous hK
      refine (hβ_int.integrableOn.const_mul ((1 + max 0 R ^ 2) ^ 2 * Real.exp M)).mono'
        ((hβ_meas.norm.pow 2).mono_measure Measure.restrict_le_self) ?_
      filter_upwards [ae_restrict_mem hK.measurableSet] with z hz
      have hz_norm : ‖z‖ ≤ max 0 R := (mem_closedBall_zero_iff.1 (hR hz)).trans (le_max_right _ _)
      have h1 : (1 + ‖z‖ ^ 2) ^ 2 ≤ (1 + max 0 R ^ 2) ^ 2 := by gcongr
      have h2 : 1 ≤ Real.exp M * Real.exp (-u z) :=
        Real.exp_add M (-u z) ▸ Real.one_le_exp (by linarith [hM z hz])
      rw [Real.norm_of_nonneg (sq_nonneg _), mul_comm ((1 + max 0 R ^ 2) ^ 2 * Real.exp M)]
      calc ‖β z‖ ^ 2
          = ‖β z‖ ^ 2 * 1 := (mul_one _).symm
        _ ≤ ‖β z‖ ^ 2 * (((1 + ‖z‖ ^ 2) ^ 2)⁻¹ * (1 + max 0 R ^ 2) ^ 2 *
              (Real.exp (-u z) * Real.exp M)) := by
            refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
            calc (1 : ℝ) ≤ ((1 + ‖z‖ ^ 2) ^ 2)⁻¹ * (1 + max 0 R ^ 2) ^ 2 := by
                  rw [← div_eq_inv_mul, one_le_div (by positivity)]; exact h1
              _ ≤ ((1 + ‖z‖ ^ 2) ^ 2)⁻¹ * (1 + max 0 R ^ 2) ^ 2 *
                    (Real.exp (-u z) * Real.exp M) :=
                  le_mul_of_one_le_right (by positivity)
                    (by rw [mul_comm]; exact h2)
        _ = ‖β z‖ ^ 2 / (1 + ‖z‖ ^ 2) ^ 2 * Real.exp (-u z) *
              ((1 + max 0 R ^ 2) ^ 2 * Real.exp M) := by rw [div_eq_mul_inv]; ring
  refine ⟨β, hβ_meas, hβ_l2loc, hβ_weak, hβ_int, ?_⟩
  rw [setIntegral_univ, heq_w, hmp.integral_comp
    finOneComplexIso.toHomeomorph.toMeasurableEquiv.measurableEmbedding
    (fun z : ℂ ↦ ‖β z‖ ^ 2 / (1 + ‖z‖ ^ 2) ^ 2 * Real.exp (-u z))] at hv_le
  have hrhs_eq : (∑ j : Fin 1, ∫ z : Fin 1 → ℂ in Set.univ, ‖f j z‖ ^ 2 * Real.exp (-φ z)) =
      ∫ z : ℂ, ‖g z‖ ^ 2 * Real.exp (-u z) := by
    rw [Fin.sum_univ_one, setIntegral_univ]
    exact hmp.integral_comp finOneComplexIso.toHomeomorph.toMeasurableEquiv.measurableEmbedding
      (fun z : ℂ ↦ ‖g z‖ ^ 2 * Real.exp (-u z))
  rwa [hrhs_eq] at hv_le

private lemma memLp_two_norm_toLp_sq {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] {f : α → E} (hf : MemLp f 2 μ) :
    ‖hf.toLp f‖ ^ 2 = ∫ a, ‖f a‖ ^ 2 ∂μ := by
  have hn := Lp.norm_toLp f hf
  rw [hn, hf.eLpNorm_eq_integral_rpow_norm (by simp) (by simp)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  rw [ENNReal.toReal_ofReal (by positivity), ← Real.rpow_two,
    ← Real.rpow_mul (integral_nonneg fun _ ↦ sq_nonneg _)]
  norm_num

/-- **One-dimensional Hörmander weighted `L²` `∂̄`-existence theorem** for arbitrary real-valued
subharmonic weights `u : ℂ → ℝ` on `ℂ`. Every `g ∈ L²_loc(ℂ)` with
`∫ z, ‖g z‖ ^ 2 * Real.exp (-u z) < ∞` admits a distributional solution `β ∈ L²_loc(ℂ)` to
`∂̄ β = g` satisfying
`∫ z, ‖β z‖ ^ 2 / (1 + ‖z‖ ^ 2) ^ 2 * Real.exp (-u z) ≤ 2⁻¹ * ∫ z, ‖g z‖ ^ 2 * Real.exp (-u z)`. -/
theorem exists_hasWeakConjWirtingerDerivOn_hormander_l2
    {u : ℂ → ℝ} (hu : IsPlurisubharmonicOn (fun z ↦ (u z : EReal)) Set.univ)
    {g : ℂ → ℂ} (hg_meas : AEStronglyMeasurable g volume)
    (hg_int : Integrable (fun z ↦ ‖g z‖ ^ 2 * Real.exp (-u z)) volume) :
    ∃ β : ℂ → ℂ,
      AEStronglyMeasurable β volume ∧
      (∀ K : Set ℂ, IsCompact K → IntegrableOn (fun z ↦ ‖β z‖ ^ 2) K volume) ∧
      HasWeakConjWirtingerDerivOn volume ⊤ β g ∧
      Integrable (fun z ↦ ‖β z‖ ^ 2 / (1 + ‖z‖ ^ 2) ^ 2 * Real.exp (-u z)) volume ∧
      ∫ z, ‖β z‖ ^ 2 / (1 + ‖z‖ ^ 2) ^ 2 * Real.exp (-u z) ≤
        2⁻¹ * ∫ z, ‖g z‖ ^ 2 * Real.exp (-u z) := by
  have hu_loc := hu.locallyIntegrable_of_coe
  have hu_usc := hu.upperSemicontinuous_of_coe
  let δ : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  have hδ_pos : ∀ n : ℕ, 0 < δ n := fun n ↦ by positivity
  have hδ_le_one : ∀ n : ℕ, δ n ≤ 1 := fun n ↦
    div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)
  let u_seq : ℕ → ℂ → ℝ := fun n ↦ planarRadialMollify u (δ n)
  have hu_c2 : ∀ n : ℕ, ContDiff ℝ 2 (u_seq n) := fun n ↦
    (contDiff_planarRadialMollify hu_loc (hδ_pos n)).of_le (by simp)
  have hu_psh : ∀ n : ℕ, IsPlurisubharmonicOn (fun z ↦ (u_seq n z : EReal)) Set.univ := fun n ↦
    hu.isPlurisubharmonicOn_planarRadialMollify (hδ_pos n)
  have hu_le_seq : ∀ n : ℕ, ∀ z : ℂ, u z ≤ u_seq n z := fun n z ↦
    hu.le_planarRadialMollify (hδ_pos n) z
  have hu_lim : ∀ z : ℂ, Tendsto (fun n : ℕ ↦ u_seq n z) atTop (𝓝 (u z)) :=
    hu.tendsto_planarRadialMollify
  have hstep : ∀ n : ℕ, ∃ β : ℂ → ℂ,
      AEStronglyMeasurable β volume ∧
      HasWeakConjWirtingerDerivOn volume ⊤ β g ∧
      Integrable (fun z ↦ ‖β z‖ ^ 2 / (1 + ‖z‖ ^ 2) ^ 2 * Real.exp (-u_seq n z)) volume ∧
      ∫ z, ‖β z‖ ^ 2 / (1 + ‖z‖ ^ 2) ^ 2 * Real.exp (-u_seq n z) ≤
        2⁻¹ * ∫ z, ‖g z‖ ^ 2 * Real.exp (-u z) := fun n ↦ by
    have hg_int_n : Integrable (fun z ↦ ‖g z‖ ^ 2 * Real.exp (-u_seq n z)) volume := by
      refine hg_int.mono' ((hg_meas.norm.pow 2).mul (Real.continuous_exp.comp
        (hu_c2 n).continuous.neg).aestronglyMeasurable) (ae_of_all _ fun z ↦ ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_nonneg _))]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg (hu_le_seq n z)))
        (sq_nonneg _)
    obtain ⟨β, hβ_m, _, hβ_w, hβ_i, hβ_le⟩ :=
      exists_hasWeakConjWirtingerDerivOn_hormander_l2_of_contDiff (hu_c2 n) (hu_psh n)
        hg_meas hg_int_n
    have hg_mono : ∫ z, ‖g z‖ ^ 2 * Real.exp (-u_seq n z) ≤
        ∫ z, ‖g z‖ ^ 2 * Real.exp (-u z) :=
      integral_mono hg_int_n hg_int fun z ↦
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg (hu_le_seq n z))) (sq_nonneg _)
    exact ⟨β, hβ_m, hβ_w, hβ_i, hβ_le.trans (mul_le_mul_of_nonneg_left hg_mono (by norm_num))⟩
  choose β_seq hβ_seq_meas hβ_weak hβ_int hβ_le using hstep
  have hC : ∀ k : ℕ, ∃ C : ℝ, ∀ z ∈ closedBall (0 : ℂ) ((k : ℝ) + 2), u z ≤ C := fun k ↦
    exists_upper_bound_on_compact hu_usc (isCompact_closedBall 0 ((k : ℝ) + 2))
  choose C hC_le using hC
  let b : ℕ → ℝ := Nat.rec (max 0 (C 0)) fun k prev ↦ max prev (C (k + 1))
  have hb_mono : Monotone b := monotone_nat_of_le_succ fun k ↦ le_max_left _ _
  have hb_ge : ∀ k : ℕ, C k ≤ b k := fun k ↦ by
    cases k with
    | zero => exact le_max_right _ _
    | succ k => exact le_max_right _ _
  let M : ℂ → ℝ := fun z ↦ b ⌊‖z‖⌋₊
  have hM_meas : Measurable M :=
    (measurable_from_nat (f := b)).comp (Nat.measurable_floor.comp continuous_norm.measurable)
  have hM_bound_ball : ∀ R : ℝ, ∀ z ∈ closedBall (0 : ℂ) R, M z ≤ b ⌈max 0 R⌉₊ := fun R z hz ↦ by
    apply hb_mono
    have h1 : ‖z‖ ≤ max 0 R := (mem_closedBall_zero_iff.1 hz).trans (le_max_right 0 R)
    exact Nat.floor_le_of_le (h1.trans (Nat.le_ceil (max 0 R)))
  have hu_seq_le_M : ∀ n : ℕ, ∀ z : ℂ, u_seq n z ≤ M z := fun n z ↦ by
    refine planarRadialMollify_le_of_forall_closedBall_le hu_loc (hδ_pos n) fun w hw ↦ ?_
    have hfl : ‖z‖ < (⌊‖z‖⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one ‖z‖
    have hw_norm : ‖w‖ ≤ (⌊‖z‖⌋₊ : ℝ) + 2 := by
      have hdist : ‖w - z‖ ≤ δ n := by simpa [mem_closedBall, dist_eq_norm] using hw
      calc ‖w‖ ≤ ‖z‖ + ‖w - z‖ := norm_le_norm_add_norm_sub' w z
        _ ≤ ((⌊‖z‖⌋₊ : ℝ) + 1) + 1 := add_le_add hfl.le (hdist.trans (hδ_le_one n))
        _ = (⌊‖z‖⌋₊ : ℝ) + 2 := by ring
    exact (hC_le ⌊‖z‖⌋₊ w (mem_closedBall_zero_iff.2 hw_norm)).trans (hb_ge _)
  let w₀ : ℂ → ℝ := fun z ↦ ((1 + ‖z‖ ^ 2) ^ 2)⁻¹ * Real.exp (-M z)
  have hw₀_pos : ∀ z : ℂ, 0 < w₀ z := fun z ↦ by positivity
  have hw₀_meas : Measurable w₀ :=
    (((continuous_const.add (continuous_norm.pow 2)).pow 2).measurable.inv).mul
      (Real.continuous_exp.measurable.comp hM_meas.neg)
  have hw₀_enn_meas : Measurable (fun z ↦ ENNReal.ofReal (w₀ z)) :=
    ENNReal.continuous_ofReal.measurable.comp hw₀_meas
  let ν₀ : Measure ℂ := volume.withDensity fun z ↦ ENNReal.ofReal (w₀ z)
  have hasm_ν₀ : ∀ {f : ℂ → ℂ}, AEStronglyMeasurable f ν₀ ↔ AEStronglyMeasurable f volume :=
    fun {f} ↦ by
      let wn : ℂ → ℝ≥0 := fun z ↦ Real.toNNReal (w₀ z)
      have hwn_m : Measurable wn := continuous_real_toNNReal.measurable.comp hw₀_meas
      rw [show ν₀ = volume.withDensity fun z ↦ (wn z : ℝ≥0∞) from rfl,
        aestronglyMeasurable_withDensity_iff hwn_m]
      refine ⟨fun h ↦ (hwn_m.coe_nnreal_real.inv.aestronglyMeasurable.smul h).congr
        (ae_of_all _ fun z ↦ ?_), fun h ↦ hwn_m.coe_nnreal_real.aestronglyMeasurable.smul h⟩
      change (wn z : ℝ)⁻¹ • (wn z : ℝ) • f z = f z
      rw [Real.coe_toNNReal _ (hw₀_pos z).le, smul_smul, inv_mul_cancel₀ (hw₀_pos z).ne', one_smul]
  have hint_ν₀ : ∀ {f : ℂ → ℝ},
      Integrable f ν₀ ↔ Integrable (fun z ↦ w₀ z * f z) volume := fun {f} ↦ by
    dsimp only [ν₀]
    rw [integrable_withDensity_iff_integrable_smul' hw₀_enn_meas
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    simp_rw [ENNReal.toReal_ofReal (hw₀_pos _).le, smul_eq_mul]
  have hmem_ν₀ : ∀ {f : ℂ → ℂ},
      MemLp f 2 ν₀ ↔ AEStronglyMeasurable f volume ∧
        Integrable (fun z ↦ ‖f z‖ ^ 2 * w₀ z) volume := fun {f} ↦ by
    by_cases hf : AEStronglyMeasurable f volume
    · rw [memLp_two_iff_integrable_sq_norm (hasm_ν₀.2 hf), hint_ν₀]
      simp only [hf, true_and]
      exact integrable_congr (ae_of_all _ fun z ↦ mul_comm _ _)
    · exact ⟨fun h ↦ False.elim (hf (hasm_ν₀.1 h.aestronglyMeasurable)),
        fun h ↦ False.elim (hf h.1)⟩
  let I_sq : ℝ := 2⁻¹ * ∫ z, ‖g z‖ ^ 2 * Real.exp (-u z)
  have hI_nn : 0 ≤ I_sq := mul_nonneg (by norm_num) (integral_nonneg fun z ↦
    mul_nonneg (sq_nonneg _) (Real.exp_nonneg _))
  have hB_mem : ∀ n : ℕ, MemLp (β_seq n) 2 ν₀ := fun n ↦ hmem_ν₀.2 ⟨hβ_seq_meas n, by
    refine (hβ_int n).mono' ((hβ_seq_meas n).norm.pow 2 |>.mul hw₀_meas.aestronglyMeasurable)
      (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hw₀_pos z).le), div_eq_mul_inv, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.2 (neg_le_neg (hu_seq_le_M n z))) (by positivity)) (sq_nonneg _)⟩
  let H₀ := Lp ℂ 2 ν₀
  let B_seq : ℕ → H₀ := fun n ↦ (hB_mem n).toLp (β_seq n)
  have hB_norm : ∀ n : ℕ, ‖B_seq n‖ ≤ √I_sq := fun n ↦ by
    have hsq : ‖B_seq n‖ ^ 2 ≤ I_sq := by
      rw [memLp_two_norm_toLp_sq (hB_mem n)]
      dsimp only [ν₀]
      rw [integral_withDensity_eq_integral_toReal_smul hw₀_enn_meas
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
      simp_rw [ENNReal.toReal_ofReal (hw₀_pos _).le, smul_eq_mul]
      calc ∫ z, w₀ z * ‖β_seq n z‖ ^ 2
          = ∫ z, ‖β_seq n z‖ ^ 2 * w₀ z := integral_congr_ae (ae_of_all _ fun z ↦ mul_comm _ _)
        _ ≤ ∫ z, ‖β_seq n z‖ ^ 2 / (1 + ‖z‖ ^ 2) ^ 2 * Real.exp (-u_seq n z) := by
            refine integral_mono (hmem_ν₀.1 (hB_mem n)).2 (hβ_int n) fun z ↦ ?_
            rw [div_eq_mul_inv, mul_assoc]
            exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
              (Real.exp_le_exp.2 (neg_le_neg (hu_seq_le_M n z))) (by positivity)) (sq_nonneg _)
        _ ≤ I_sq := hβ_le n
    calc ‖B_seq n‖ = √(‖B_seq n‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ √I_sq := Real.sqrt_le_sqrt hsq
  have hRefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℂ H₀) :=
    MeasureTheory.Lp.surjective_inclusionInDoubleDual (by norm_num) (by norm_num)
  have hBall_cpt : IsCompact (toWeakSpace ℂ H₀ '' closedBall 0 √I_sq) :=
    TauCeti.isCompact_toWeakSpace_closedBall hRefl 0 √I_sq
  have hSeq_cpt : IsSeqCompact (toWeakSpace ℂ H₀ '' closedBall 0 √I_sq) :=
    TauCeti.isSeqCompact_toWeakSpace_of_isCompact hBall_cpt
  obtain ⟨y_w, hy_mem, sub, hsub_mono, hsub_lim⟩ :=
    hSeq_cpt (fun n ↦ ⟨B_seq n, mem_closedBall_zero_iff.2 (hB_norm n), rfl⟩)
  obtain ⟨B, -, hBy⟩ := hy_mem
  rw [← hBy] at hsub_lim
  let β : ℂ → ℂ := (B : ℂ → ℂ)
  have hB_memLp : MemLp β 2 ν₀ := Lp.memLp B
  have hβ_meas : AEStronglyMeasurable β volume := hasm_ν₀.1 hB_memLp.aestronglyMeasurable
  have hβ_w₀_int : Integrable (fun z ↦ ‖β z‖ ^ 2 * w₀ z) volume :=
    (hmem_ν₀.1 hB_memLp).2
  have hβ_l2loc : ∀ K : Set ℂ, IsCompact K → IntegrableOn (fun z ↦ ‖β z‖ ^ 2) K volume :=
    fun K hK ↦ by
      obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
      let M_K : ℝ := b ⌈max 0 R⌉₊
      refine (hβ_w₀_int.integrableOn.const_mul ((1 + max 0 R ^ 2) ^ 2 * Real.exp M_K)).mono'
        ((hβ_meas.norm.pow 2).mono_measure Measure.restrict_le_self) ?_
      filter_upwards [ae_restrict_mem hK.measurableSet] with z hz
      have hz_norm : ‖z‖ ≤ max 0 R := (mem_closedBall_zero_iff.1 (hR hz)).trans (le_max_right _ _)
      have h1 : (1 + ‖z‖ ^ 2) ^ 2 ≤ (1 + max 0 R ^ 2) ^ 2 := by gcongr
      have hM_z : M z ≤ M_K := by
        simpa [M_K, max_eq_right (le_max_left 0 R)] using
          hM_bound_ball (max 0 R) z (mem_closedBall_zero_iff.2 hz_norm)
      have h2 : 1 ≤ Real.exp M_K * Real.exp (-M z) :=
        Real.exp_add M_K (-M z) ▸ Real.one_le_exp (by linarith)
      rw [Real.norm_of_nonneg (sq_nonneg _), mul_comm ((1 + max 0 R ^ 2) ^ 2 * Real.exp M_K)]
      calc ‖β z‖ ^ 2 = ‖β z‖ ^ 2 * 1 := (mul_one _).symm
        _ ≤ ‖β z‖ ^ 2 * (((1 + ‖z‖ ^ 2) ^ 2)⁻¹ * (1 + max 0 R ^ 2) ^ 2 *
              (Real.exp (-M z) * Real.exp M_K)) := by
            refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
            calc (1 : ℝ) ≤ ((1 + ‖z‖ ^ 2) ^ 2)⁻¹ * (1 + max 0 R ^ 2) ^ 2 := by
                  rw [← div_eq_inv_mul, one_le_div (by positivity)]; exact h1
              _ ≤ ((1 + ‖z‖ ^ 2) ^ 2)⁻¹ * (1 + max 0 R ^ 2) ^ 2 *
                    (Real.exp (-M z) * Real.exp M_K) :=
                  le_mul_of_one_le_right (by positivity) (by rw [mul_comm]; exact h2)
        _ = ‖β z‖ ^ 2 * w₀ z * ((1 + max 0 R ^ 2) ^ 2 * Real.exp M_K) := by
            simp only [w₀]; ring
  have hβ_loc : LocallyIntegrableOn β (⊤ : Opens ℂ) volume := fun z _ ↦ by
    refine ⟨closedBall z 1, nhdsWithin_le_nhds (closedBall_mem_nhds z one_pos), ?_⟩
    have hl2 := hβ_l2loc (closedBall z 1) (isCompact_closedBall z 1)
    refine ((integrableOn_const (C := (1 : ℝ)) (by simp [Complex.volume_closedBall])).add hl2).mono'
      (hβ_meas.mono_measure Measure.restrict_le_self) ?_
    filter_upwards [ae_restrict_mem measurableSet_closedBall] with w _
    dsimp only [Pi.add_apply]
    nlinarith [sq_nonneg (‖β w‖ - 1), sq_nonneg ‖β w‖]
  have hβ_weak : HasWeakConjWirtingerDerivOn volume ⊤ β g := by
    have hg_loc : LocallyIntegrableOn g (⊤ : Opens ℂ) volume :=
      (hβ_weak 0).locallyIntegrableOn_deriv
    refine (TauCeti.hasWeakConjWirtingerDerivOn_iff).2 ⟨inferInstance, hβ_loc, hg_loc, fun φ ↦ ?_⟩
    let Dψ : ℂ → ℂ := fun z ↦ (((lineDeriv ℝ (φ : ℂ → ℝ) z 1 : ℝ) : ℂ) +
      I * ((lineDeriv ℝ (φ : ℂ → ℝ) z I : ℝ) : ℂ))
    have hDψ_cont : Continuous Dψ := by
      have h1 : Continuous (⇑(LineDeriv.lineDerivOp (1 : ℂ) φ) : ℂ → ℝ) :=
        (LineDeriv.lineDerivOp (1 : ℂ) φ).continuous
      have hI : Continuous (⇑(LineDeriv.lineDerivOp I φ) : ℂ → ℝ) :=
        (LineDeriv.lineDerivOp I φ).continuous
      simp only [Dψ, ← TestFunction.lineDerivOp_apply]
      exact (continuous_ofReal.comp h1).add (continuous_const.mul (continuous_ofReal.comp hI))
    have hDψ_cpt : HasCompactSupport Dψ := by
      refine HasCompactSupport.of_support_subset_isCompact φ.hasCompactSupport.isCompact
        fun z hz ↦ ?_
      by_contra h0
      have hev : (φ : ℂ → ℝ) =ᶠ[𝓝 z] 0 := notMem_tsupport_iff_eventuallyEq.1 h0
      have h1 : lineDeriv ℝ (φ : ℂ → ℝ) z 1 = 0 := by
        rw [(φ.contDiff.differentiable (by simp) z).lineDeriv_eq_fderiv]
        simpa using DFunLike.congr_fun hev.fderiv_eq 1
      have hI : lineDeriv ℝ (φ : ℂ → ℝ) z I = 0 := by
        rw [(φ.contDiff.differentiable (by simp) z).lineDeriv_eq_fderiv]
        simpa using DFunLike.congr_fun hev.fderiv_eq I
      exact hz (by simp [Dψ, h1, hI])
    let ψ_dual : ℂ → ℂ := fun z ↦ (w₀ z : ℂ)⁻¹ * conj (Dψ z)
    have hψ_dual_meas : AEStronglyMeasurable ψ_dual volume :=
      ((continuous_ofReal.measurable.comp hw₀_meas).inv.mul
        (continuous_conj.comp hDψ_cont).measurable).aestronglyMeasurable
    have hψ_dual_mem : MemLp ψ_dual 2 ν₀ := by
      refine hmem_ν₀.2 ⟨hψ_dual_meas, ?_⟩
      obtain ⟨R, hR⟩ := hDψ_cpt.isCompact.isBounded.subset_closedBall (0 : ℂ)
      let K : Set ℂ := closedBall (0 : ℂ) R
      let C_D : ℝ := (1 + max 0 R ^ 2) ^ 2 * Real.exp (b ⌈max 0 R⌉₊)
      have hC_D_pos : 0 < C_D := by positivity
      have h_int_D : Integrable (fun z ↦ C_D * ‖Dψ z‖ ^ 2) volume := by
        have hcs : HasCompactSupport (fun z : ℂ ↦ ‖Dψ z‖ ^ 2) :=
          hDψ_cpt.norm.comp_left (g := fun r : ℝ ↦ r ^ 2) (by norm_num)
        exact ((hDψ_cont.norm.pow 2 :
          Continuous fun z : ℂ ↦ ‖Dψ z‖ ^ 2).integrable_of_hasCompactSupport hcs).const_mul C_D
      refine h_int_D.mono' ((hψ_dual_meas.norm.pow 2).mul hw₀_meas.aestronglyMeasurable)
        (ae_of_all _ fun z ↦ ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hw₀_pos z).le)]
      by_cases hz : z ∈ tsupport Dψ
      · have hzK : z ∈ K := hR hz
        have hz_norm : ‖z‖ ≤ max 0 R := (mem_closedBall_zero_iff.1 hzK).trans (le_max_right _ _)
        have h1 : (1 + ‖z‖ ^ 2) ^ 2 ≤ (1 + max 0 R ^ 2) ^ 2 := by gcongr
        have hM_z : M z ≤ b ⌈max 0 R⌉₊ := by
          simpa [max_eq_right (le_max_left 0 R)] using
            hM_bound_ball (max 0 R) z (mem_closedBall_zero_iff.2 hz_norm)
        have h_inv_w : (w₀ z)⁻¹ ≤ C_D := by
          rw [show w₀ z = ((1 + ‖z‖ ^ 2) ^ 2)⁻¹ * Real.exp (-M z) from rfl, mul_inv,
            inv_inv, ← Real.exp_neg, neg_neg]
          exact mul_le_mul h1 (Real.exp_le_exp.2 hM_z) (Real.exp_nonneg _) (by positivity)
        have h_eq : ‖ψ_dual z‖ ^ 2 * w₀ z = (w₀ z)⁻¹ * ‖Dψ z‖ ^ 2 := by
          simp only [ψ_dual, norm_mul, norm_inv, Complex.norm_real,
            Real.norm_of_nonneg (hw₀_pos z).le, Complex.norm_conj, mul_pow, inv_pow]
          have hne : w₀ z ≠ 0 := (hw₀_pos z).ne'
          field_simp [hne]
        rw [h_eq]
        exact mul_le_mul_of_nonneg_right h_inv_w (sq_nonneg _)
      · have h0 : Dψ z = 0 := image_eq_zero_of_notMem_tsupport hz
        simp [ψ_dual, h0]
    let φ_dual : StrongDual ℂ H₀ := innerSL ℂ (hψ_dual_mem.toLp ψ_dual)
    have htend : Tendsto (fun k : ℕ ↦ φ_dual (B_seq (sub k))) atTop (𝓝 (φ_dual B)) := by
      have hweak := (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.1 hsub_lim) φ_dual
      simpa using hweak
    have h_inner_eq : ∀ f : ℂ → ℂ, (hf : MemLp f 2 ν₀) →
        φ_dual (hf.toLp f) = ∫ z, f z * Dψ z ∂volume := fun f hf ↦ by
      have h1 : φ_dual (hf.toLp f) =
          ∫ z, conj (ψ_dual z) * f z ∂ν₀ := by
        change ⟪hψ_dual_mem.toLp ψ_dual, hf.toLp f⟫_ℂ = _
        rw [L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [hψ_dual_mem.coeFn_toLp, hf.coeFn_toLp] with z h1 h2
        rw [h1, h2, RCLike.inner_apply, starRingEnd_apply, mul_comm]
      dsimp only [ν₀] at h1
      rw [h1, integral_withDensity_eq_integral_toReal_smul hw₀_enn_meas
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
      refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
      simp_rw [ENNReal.toReal_ofReal (hw₀_pos z).le, Complex.real_smul, ψ_dual, map_mul,
        map_inv₀, conj_ofReal, conj_conj]
      have hne : (w₀ z : ℂ) ≠ 0 := ofReal_ne_zero.2 (hw₀_pos z).ne'
      field_simp [hne]
    have hconst : ∀ n : ℕ, φ_dual (B_seq n) = -(2 : ℂ) • ∫ z, (φ z : ℝ) • g z ∂volume :=
      fun n ↦ by
        rw [h_inner_eq (β_seq n) (hB_mem n)]
        have hloc_n := (hβ_weak n).locallyIntegrableOn
        have hi1 : Integrable (fun z ↦ lineDeriv ℝ (φ : ℂ → ℝ) z 1 • β_seq n z) volume := by
          simpa [TestFunction.lineDerivOp_apply] using
            (LineDeriv.lineDerivOp (1 : ℂ) φ).integrable_smul hloc_n
        have hiI : Integrable (fun z ↦ lineDeriv ℝ (φ : ℂ → ℝ) z I • β_seq n z) volume := by
          simpa [TestFunction.lineDerivOp_apply] using
            (LineDeriv.lineDerivOp I φ).integrable_smul hloc_n
        have hsp : (fun z ↦ β_seq n z * Dψ z) = fun z ↦
            lineDeriv ℝ (φ : ℂ → ℝ) z 1 • β_seq n z +
              I • (lineDeriv ℝ (φ : ℂ → ℝ) z I • β_seq n z) := by
          ext z; simp [Dψ, Complex.real_smul]; ring
        rw [hsp, integral_add hi1 (hiI.smul I : Integrable (fun z ↦ I • _) _), integral_smul]
        exact (hβ_weak n).integral_lineDeriv_smul_add_I_smul_eq_neg_two_smul_integral_smul φ
    have hB_eq : φ_dual B = ∫ z, β z * Dψ z ∂volume := by
      have hrep : B = hB_memLp.toLp β := Lp.ext hB_memLp.coeFn_toLp.symm
      conv_lhs => rw [hrep]
      exact h_inner_eq β hB_memLp
    have hconst_lim : φ_dual B = -(2 : ℂ) • ∫ z, (φ z : ℝ) • g z ∂volume :=
      tendsto_nhds_unique htend (tendsto_const_nhds.congr fun k ↦ (hconst (sub k)).symm)
    rw [hB_eq] at hconst_lim
    have hi1 : Integrable (fun z ↦ lineDeriv ℝ (φ : ℂ → ℝ) z 1 • β z) volume := by
      simpa [TestFunction.lineDerivOp_apply] using
        (LineDeriv.lineDerivOp (1 : ℂ) φ).integrable_smul hβ_loc
    have hiI : Integrable (fun z ↦ lineDeriv ℝ (φ : ℂ → ℝ) z I • β z) volume := by
      simpa [TestFunction.lineDerivOp_apply] using
        (LineDeriv.lineDerivOp I φ).integrable_smul hβ_loc
    have hsp : (fun z ↦ β z * Dψ z) = fun z ↦
        lineDeriv ℝ (φ : ℂ → ℝ) z 1 • β z + I • (lineDeriv ℝ (φ : ℂ → ℝ) z I • β z) := by
      ext z; simp [Dψ, Complex.real_smul]; ring
    rw [hsp, integral_add hi1 (hiI.smul I : Integrable (fun z ↦ I • _) _), integral_smul]
      at hconst_lim
    exact hconst_lim
  have hweighted_bound :
      Integrable (fun z ↦ ‖β z‖ ^ 2 / (1 + ‖z‖ ^ 2) ^ 2 * Real.exp (-u z)) volume ∧
      ∫ z, ‖β z‖ ^ 2 / (1 + ‖z‖ ^ 2) ^ 2 * Real.exp (-u z) ≤ I_sq := by
    let F : ℂ → ℝ := fun z ↦ ‖β z‖ ^ 2 / (1 + ‖z‖ ^ 2) ^ 2 * Real.exp (-u z)
    have hF_nn : ∀ z : ℂ, 0 ≤ F z := fun z ↦ by positivity
    have hcont_den : Continuous fun z : ℂ ↦ (1 + ‖z‖ ^ 2) ^ 2 := by fun_prop
    have hF_meas : AEStronglyMeasurable F volume :=
      ((hβ_meas.norm.pow 2).mul
        ((hcont_den.inv₀ (fun _ ↦ by positivity)).aestronglyMeasurable)).congr
        (ae_of_all _ fun z ↦ (div_eq_mul_inv _ _).symm) |>.mul
        (Real.continuous_exp.measurable.comp hu.measurable_of_coe.neg).aestronglyMeasurable
    have h_lint_ball : ∀ k : ℕ,
        (∫⁻ z in closedBall (0 : ℂ) ((k : ℝ) + 1), ENNReal.ofReal (F z)) ≤ ENNReal.ofReal I_sq := by
      intro k
      let K : Set ℂ := closedBall (0 : ℂ) ((k : ℝ) + 1)
      have hK_cpt : IsCompact K := isCompact_closedBall 0 ((k : ℝ) + 1)
      have hK_meas : MeasurableSet K := measurableSet_closedBall
      let R : ℝ := (k : ℝ) + 1
      let C_K : ℝ := (1 + R ^ 2) ^ 2 * Real.exp (b ⌈max 0 R⌉₊)
      have hC_K_pos : 0 < C_K := by positivity
      have hK_l2_seq : ∀ n : ℕ, IntegrableOn (fun z ↦ ‖β_seq n z‖ ^ 2) K volume := fun n ↦ by
        refine ((hβ_int n).integrableOn.const_mul C_K).mono'
          (((hβ_seq_meas n).norm.pow 2).mono_measure Measure.restrict_le_self) ?_
        filter_upwards [ae_restrict_mem hK_meas] with z hz
        have hz_norm : ‖z‖ ≤ R := mem_closedBall_zero_iff.1 hz
        have h1 : (1 + ‖z‖ ^ 2) ^ 2 ≤ (1 + R ^ 2) ^ 2 := by gcongr
        have h2 : u_seq n z ≤ b ⌈max 0 R⌉₊ := (hu_seq_le_M n z).trans (hM_bound_ball R z hz)
        rw [Real.norm_of_nonneg (sq_nonneg _), mul_comm C_K, div_eq_mul_inv]
        calc ‖β_seq n z‖ ^ 2 = ‖β_seq n z‖ ^ 2 * 1 := (mul_one _).symm
          _ ≤ ‖β_seq n z‖ ^ 2 * (((1 + ‖z‖ ^ 2) ^ 2)⁻¹ * (1 + R ^ 2) ^ 2 *
                (Real.exp (-u_seq n z) * Real.exp (b ⌈max 0 R⌉₊))) := by
              refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
              calc (1 : ℝ) ≤ ((1 + ‖z‖ ^ 2) ^ 2)⁻¹ * (1 + R ^ 2) ^ 2 := by
                    rw [← div_eq_inv_mul, one_le_div (by positivity)]; exact h1
                _ ≤ ((1 + ‖z‖ ^ 2) ^ 2)⁻¹ * (1 + R ^ 2) ^ 2 *
                      (Real.exp (-u_seq n z) * Real.exp (b ⌈max 0 R⌉₊)) :=
                    le_mul_of_one_le_right (by positivity)
                      (by rw [mul_comm, ← Real.exp_add]; exact Real.one_le_exp (by linarith))
          _ = ‖β_seq n z‖ ^ 2 * ((1 + ‖z‖ ^ 2) ^ 2)⁻¹ * Real.exp (-u_seq n z) * C_K := by
              dsimp only [C_K]; ring
      let H_K := Lp ℂ 2 (volume.restrict K)
      let B_K_mem : ∀ n : ℕ, MemLp (β_seq n) 2 (volume.restrict K) := fun n ↦
        (memLp_two_iff_integrable_sq_norm
          ((hβ_seq_meas n).mono_measure Measure.restrict_le_self)).2 (hK_l2_seq n)
      let B_K_seq : ℕ → H_K := fun n ↦ (B_K_mem n).toLp (β_seq n)
      let B_K_lim_mem : MemLp β 2 (volume.restrict K) :=
        (memLp_two_iff_integrable_sq_norm
          (hβ_meas.mono_measure Measure.restrict_le_self)).2 (hβ_l2loc K hK_cpt)
      let B_K : H_K := B_K_lim_mem.toLp β
      have hweak_K : Tendsto (fun m ↦ toWeakSpace ℂ H_K (B_K_seq (sub m))) atTop
          (𝓝 (toWeakSpace ℂ H_K B_K)) := by
        rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto]
        intro Λ
        obtain ⟨Φ, hΦ_eq⟩ : ∃ Φ : H_K, (InnerProductSpace.toDual ℂ H_K) Φ = Λ :=
          ⟨(InnerProductSpace.toDual ℂ H_K).symm Λ,
            (InnerProductSpace.toDual ℂ H_K).apply_symm_apply Λ⟩
        let φ_fn : ℂ → ℂ := (Φ : ℂ → ℂ)
        have hφ_memK : MemLp φ_fn 2 (volume.restrict K) := Lp.memLp Φ
        let ψ_K : ℂ → ℂ := fun z ↦ K.indicator (fun y ↦ (w₀ y : ℂ)⁻¹ * φ_fn y) z
        have hψ_K_meas : AEStronglyMeasurable ψ_K volume := by
          have h1 : AEStronglyMeasurable (fun y ↦ (w₀ y : ℂ)⁻¹ * φ_fn y) (volume.restrict K) :=
            ((continuous_ofReal.measurable.comp hw₀_meas).inv.aestronglyMeasurable.mono_measure
              Measure.restrict_le_self).mul hφ_memK.aestronglyMeasurable
          exact (aestronglyMeasurable_indicator_iff hK_meas).2 h1
        have hψ_K_mem : MemLp ψ_K 2 ν₀ := by
          refine hmem_ν₀.2 ⟨hψ_K_meas, ?_⟩
          have h_l2_φ : IntegrableOn (fun y ↦ C_K * ‖φ_fn y‖ ^ 2) K volume :=
            ((memLp_two_iff_integrable_sq_norm
              hφ_memK.aestronglyMeasurable).1 hφ_memK).const_mul C_K
          refine ((integrable_indicator_iff hK_meas).2 h_l2_φ).mono'
            ((hψ_K_meas.norm.pow 2).mul hw₀_meas.aestronglyMeasurable) (ae_of_all _ fun z ↦ ?_)
          rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hw₀_pos z).le)]
          by_cases hz : z ∈ K
          · dsimp only [ψ_K]
            rw [indicator_of_mem hz, indicator_of_mem hz]
            have hz_norm : ‖z‖ ≤ R := mem_closedBall_zero_iff.1 hz
            have h1 : (1 + ‖z‖ ^ 2) ^ 2 ≤ (1 + R ^ 2) ^ 2 := by gcongr
            have hM_z : M z ≤ b ⌈max 0 R⌉₊ := hM_bound_ball R z hz
            have h_inv_w : (w₀ z)⁻¹ ≤ C_K := by
              rw [show w₀ z = ((1 + ‖z‖ ^ 2) ^ 2)⁻¹ * Real.exp (-M z) from rfl, mul_inv,
                inv_inv, ← Real.exp_neg, neg_neg]
              exact mul_le_mul h1 (Real.exp_le_exp.2 hM_z) (Real.exp_nonneg _) (by positivity)
            have h_eq : ‖(w₀ z : ℂ)⁻¹ * φ_fn z‖ ^ 2 * w₀ z = (w₀ z)⁻¹ * ‖φ_fn z‖ ^ 2 := by
              rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (hw₀_pos z).le,
                mul_pow, inv_pow]
              have hne : w₀ z ≠ 0 := (hw₀_pos z).ne'
              field_simp [hne]
            rw [h_eq]
            exact mul_le_mul_of_nonneg_right h_inv_w (sq_nonneg _)
          · simp [ψ_K, hz]
        let Λ₀ : StrongDual ℂ H₀ := innerSL ℂ (hψ_K_mem.toLp ψ_K)
        have h_ac_vol : volume ≪ ν₀ := by
          intro s hs
          obtain ⟨t, hst, ht_meas, ht0⟩ := exists_measurable_superset_of_null hs
          rw [withDensity_apply _ ht_meas] at ht0
          have h_ae0 : ∀ᵐ z ∂volume, z ∈ t → ENNReal.ofReal (w₀ z) = 0 :=
            (setLIntegral_eq_zero_iff ht_meas hw₀_enn_meas).1 ht0
          have ht_vol0 : volume t = 0 := by
            have hsub : t ⊆ {z | ¬ (z ∈ t → ENNReal.ofReal (w₀ z) = 0)} := fun z hzt h ↦
              (ENNReal.ofReal_pos.2 (hw₀_pos z)).ne' (h hzt)
            exact measure_mono_null hsub (ae_iff.1 h_ae0)
          exact measure_mono_null hst ht_vol0
        have h_eval_K : ∀ (f : ℂ → ℂ) (hfK : MemLp f 2 (volume.restrict K)) (hf0 : MemLp f 2 ν₀),
            Λ (hfK.toLp f) = Λ₀ (hf0.toLp f) := fun f hfK hf0 ↦ by
          rw [← hΦ_eq]
          change ⟪Φ, hfK.toLp f⟫_ℂ = ⟪hψ_K_mem.toLp ψ_K, hf0.toLp f⟫_ℂ
          have hPhi_eq : Φ = hφ_memK.toLp φ_fn := Lp.ext hφ_memK.coeFn_toLp.symm
          conv_lhs => rw [hPhi_eq]
          dsimp only [ν₀]
          rw [L2.inner_def, L2.inner_def,
            integral_withDensity_eq_integral_toReal_smul hw₀_enn_meas
              (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
          have hL : (∫ z in K, ⟪(hφ_memK.toLp φ_fn) z, (hfK.toLp f) z⟫_ℂ) =
              ∫ z in K, conj (φ_fn z) * f z := by
            refine integral_congr_ae ?_
            filter_upwards [hφ_memK.coeFn_toLp, hfK.coeFn_toLp] with z hz1 hz2
            rw [hz1, hz2, RCLike.inner_apply, starRingEnd_apply, mul_comm]
          have hR : (∫ z, ENNReal.toReal (ENNReal.ofReal (w₀ z)) •
              ⟪(hψ_K_mem.toLp ψ_K) z, (hf0.toLp f) z⟫_ℂ) =
              ∫ z in K, conj (φ_fn z) * f z := by
            have h_ae : (fun z ↦ ENNReal.toReal (ENNReal.ofReal (w₀ z)) •
                ⟪(hψ_K_mem.toLp ψ_K) z, (hf0.toLp f) z⟫_ℂ) =ᵐ[volume]
                K.indicator (fun z ↦ conj (φ_fn z) * f z) := by
              have h_psi_ae : (hψ_K_mem.toLp ψ_K : ℂ → ℂ) =ᵐ[volume] ψ_K :=
                h_ac_vol hψ_K_mem.coeFn_toLp
              have h_f_ae : (hf0.toLp f : ℂ → ℂ) =ᵐ[volume] f :=
                h_ac_vol hf0.coeFn_toLp
              filter_upwards [h_psi_ae, h_f_ae] with z hz1 hz2
              rw [ENNReal.toReal_ofReal (hw₀_pos z).le, hz1, hz2, Complex.real_smul,
                RCLike.inner_apply]
              by_cases hzK : z ∈ K
              · simp only [ψ_K, indicator_of_mem hzK, map_mul, conj_ofReal, map_inv₀]
                have hne : (w₀ z : ℂ) ≠ 0 := ofReal_ne_zero.2 (hw₀_pos z).ne'
                field_simp [hne]
              · simp [ψ_K, hzK]
            rw [integral_congr_ae h_ae, integral_indicator hK_meas]
          rw [hL, hR]
        have h_main := (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.1 hsub_lim) Λ₀
        have h_lim_eq : Λ₀ B = Λ B_K := by
          have hB_eq : B = hB_memLp.toLp β := Lp.ext hB_memLp.coeFn_toLp.symm
          conv_lhs => rw [hB_eq]
          exact (h_eval_K β B_K_lim_mem hB_memLp).symm
        rw [h_lim_eq] at h_main
        exact h_main.congr fun m ↦
          (h_eval_K (β_seq (sub m)) (B_K_mem (sub m)) (hB_mem (sub m))).symm
      have h_trunc : ∀ N : ℕ,
          ∫ z in K,
            (min (N : ℝ) (((1 + ‖z‖ ^ 2) ^ 2)⁻¹ * Real.exp (-u z))) * ‖β z‖ ^ 2 ≤ I_sq := by
        intro N
        let a : ℂ → ℝ := fun z ↦ √(min (N : ℝ) (((1 + ‖z‖ ^ 2) ^ 2)⁻¹ * Real.exp (-u z)))
        let a_seq : ℕ → ℂ → ℝ := fun n z ↦
          √(min (N : ℝ) (((1 + ‖z‖ ^ 2) ^ 2)⁻¹ * Real.exp (-u_seq n z)))
        have ha_nn : ∀ z, 0 ≤ a z := fun z ↦ Real.sqrt_nonneg _
        have ha_seq_nn : ∀ n z, 0 ≤ a_seq n z := fun n z ↦ Real.sqrt_nonneg _
        have ha_le : ∀ z, a z ≤ √(N : ℝ) := fun z ↦ Real.sqrt_le_sqrt (min_le_left _ _)
        have ha_seq_le : ∀ n z, a_seq n z ≤ √(N : ℝ) :=
          fun n z ↦ Real.sqrt_le_sqrt (min_le_left _ _)
        have ha_meas : Measurable a :=
          (measurable_const.min (((continuous_const.add
            (continuous_norm.pow 2)).pow 2).measurable.inv.mul
              (Real.continuous_exp.measurable.comp hu.measurable_of_coe.neg))).sqrt
        have ha_seq_meas : ∀ n : ℕ, Measurable (a_seq n) := fun n ↦
          (measurable_const.min (((continuous_const.add
            (continuous_norm.pow 2)).pow 2).measurable.inv.mul
              (Real.continuous_exp.measurable.comp (hu_c2 n).continuous.measurable.neg))).sqrt
        have ha_tendsto : ∀ z : ℂ, Tendsto (fun n : ℕ ↦ a_seq n z) atTop (𝓝 (a z)) := fun z ↦ by
          refine Real.continuous_sqrt.continuousAt.tendsto.comp ?_
          refine (continuous_const.min continuous_id).continuousAt.tendsto.comp ?_
          refine tendsto_const_nhds.mul ?_
          exact Real.continuous_exp.continuousAt.tendsto.comp (hu_lim z).neg
        have h_mul_mem : ∀ (w : ℂ → ℝ) (hw_meas : Measurable w) (hw_bd : ∀ z, |w z| ≤ √(N : ℝ))
            (f : ℂ → ℂ) (hf : MemLp f 2 (volume.restrict K)),
            MemLp (fun z ↦ w z • f z) 2 (volume.restrict K) := fun w hw_meas hw_bd f hf ↦ by
          refine MemLp.of_le_mul (c := √(N : ℝ)) hf
            ((hw_meas.aestronglyMeasurable.mono_measure Measure.restrict_le_self).smul
              hf.aestronglyMeasurable) (ae_of_all _ fun z ↦ ?_)
          rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right (hw_bd z) (norm_nonneg _)
        let S_mem : MemLp (fun z ↦ a z • β z) 2 (volume.restrict K) :=
          h_mul_mem a ha_meas (fun z ↦ by rw [abs_of_nonneg (ha_nn z)]; exact ha_le z) β B_K_lim_mem
        let S : H_K := S_mem.toLp (fun z ↦ a z • β z)
        let S_seq_mem : ∀ n : ℕ, MemLp (fun z ↦ a_seq n z • β_seq n z) 2 (volume.restrict K) :=
          fun n ↦ h_mul_mem (a_seq n) (ha_seq_meas n)
            (fun z ↦ by rw [abs_of_nonneg (ha_seq_nn n z)]; exact ha_seq_le n z)
            (β_seq n) (B_K_mem n)
        let S_seq : ℕ → H_K := fun n ↦ (S_seq_mem n).toLp (fun z ↦ a_seq n z • β_seq n z)
        have hS_norm_sq : ‖S‖ ^ 2 =
            ∫ z in K, (min (N : ℝ) (((1 + ‖z‖ ^ 2) ^ 2)⁻¹ * Real.exp (-u z))) * ‖β z‖ ^ 2 := by
          rw [memLp_two_norm_toLp_sq S_mem]
          refine setIntegral_congr_fun hK_meas fun z _ ↦ ?_
          rw [norm_smul, Real.norm_of_nonneg (ha_nn z), mul_pow, Real.sq_sqrt
            (le_min (Nat.cast_nonneg N) (by positivity))]
        have hS_seq_norm_sq : ∀ n : ℕ, ‖S_seq n‖ ^ 2 ≤ I_sq := fun n ↦ by
          rw [memLp_two_norm_toLp_sq (S_seq_mem n)]
          refine (setIntegral_mono_on ?_ (hβ_int n).integrableOn hK_meas fun z _ ↦ ?_).trans
            (setIntegral_le_integral (hβ_int n) (ae_of_all _ fun z ↦ by positivity) |>.trans
              (hβ_le n))
          · exact (memLp_two_iff_integrable_sq_norm (S_seq_mem n).aestronglyMeasurable).1
              (S_seq_mem n)
          · rw [norm_smul, Real.norm_of_nonneg (ha_seq_nn n z), mul_pow,
              Real.sq_sqrt (le_min (Nat.cast_nonneg N) (by positivity)), div_eq_mul_inv, mul_comm]
            exact (mul_le_mul_of_nonneg_left (min_le_right _ _) (sq_nonneg _)).trans_eq
              (mul_assoc _ _ _).symm
        have hBK_bound : ∀ n : ℕ, ‖B_K_seq n‖ ≤ √(C_K * I_sq) := fun n ↦ by
          have hsq : ‖B_K_seq n‖ ^ 2 ≤ C_K * I_sq := by
            rw [memLp_two_norm_toLp_sq (B_K_mem n)]
            have h_int_K := hK_l2_seq n
            have h1 : ∫ z in K, ‖β_seq n z‖ ^ 2 ≤ C_K * ∫ z in K,
                ‖β_seq n z‖ ^ 2 / (1 + ‖z‖ ^ 2) ^ 2 * Real.exp (-u_seq n z) := by
              rw [← integral_const_mul]
              refine setIntegral_mono_on h_int_K ((hβ_int n).integrableOn.const_mul C_K) hK_meas
                fun z hz ↦ ?_
              have hz_norm : ‖z‖ ≤ R := mem_closedBall_zero_iff.1 hz
              have h11 : (1 + ‖z‖ ^ 2) ^ 2 ≤ (1 + R ^ 2) ^ 2 := by gcongr
              have h12 : u_seq n z ≤ b ⌈max 0 R⌉₊ :=
                (hu_seq_le_M n z).trans (hM_bound_ball R z hz)
              rw [div_eq_mul_inv, mul_comm C_K, mul_assoc]
              calc ‖β_seq n z‖ ^ 2 = ‖β_seq n z‖ ^ 2 * 1 := (mul_one _).symm
                _ ≤ ‖β_seq n z‖ ^ 2 * (((1 + ‖z‖ ^ 2) ^ 2)⁻¹ * (1 + R ^ 2) ^ 2 *
                      (Real.exp (-u_seq n z) * Real.exp (b ⌈max 0 R⌉₊))) := by
                    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
                    calc (1 : ℝ) ≤ ((1 + ‖z‖ ^ 2) ^ 2)⁻¹ * (1 + R ^ 2) ^ 2 := by
                          rw [← div_eq_inv_mul, one_le_div (by positivity)]; exact h11
                      _ ≤ ((1 + ‖z‖ ^ 2) ^ 2)⁻¹ * (1 + R ^ 2) ^ 2 *
                            (Real.exp (-u_seq n z) * Real.exp (b ⌈max 0 R⌉₊)) :=
                          le_mul_of_one_le_right (by positivity)
                            (by rw [mul_comm, ← Real.exp_add]; exact Real.one_le_exp (by linarith))
                _ = ‖β_seq n z‖ ^ 2 * ((1 + ‖z‖ ^ 2) ^ 2)⁻¹ *
                      (Real.exp (-u_seq n z) * C_K) := by
                    dsimp only [C_K]; ring
            exact h1.trans (mul_le_mul_of_nonneg_left
              ((setIntegral_le_integral (hβ_int n) (ae_of_all _ fun _ ↦ by positivity)).trans
                (hβ_le n)) hC_K_pos.le)
          calc ‖B_K_seq n‖ = √(‖B_K_seq n‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
            _ ≤ √(C_K * I_sq) := Real.sqrt_le_sqrt hsq
        have h_inner_lim : Tendsto (fun m : ℕ ↦ ⟪S, S_seq (sub m)⟫_ℂ) atTop (𝓝 ⟪S, S⟫_ℂ) := by
          have haS_mem : MemLp (fun z ↦ a z • (S : ℂ → ℂ) z) 2 (volume.restrict K) :=
            h_mul_mem a ha_meas (fun z ↦ by rw [abs_of_nonneg (ha_nn z)]; exact ha_le z)
              (S : ℂ → ℂ) (Lp.memLp S)
          let Λ_aS : StrongDual ℂ H_K := innerSL ℂ (haS_mem.toLp (fun z ↦ a z • (S : ℂ → ℂ) z))
          have h_term2 : Tendsto (fun m : ℕ ↦ Λ_aS (B_K_seq (sub m))) atTop (𝓝 (Λ_aS B_K)) := by
            simpa using (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.1 hweak_K) Λ_aS
          have h_term2_eq : Λ_aS B_K = ⟪S, S⟫_ℂ := by
            change ⟪haS_mem.toLp (fun z ↦ a z • (S : ℂ → ℂ) z), B_K⟫_ℂ = ⟪S, S⟫_ℂ
            rw [L2.inner_def, L2.inner_def]
            refine integral_congr_ae ?_
            filter_upwards [haS_mem.coeFn_toLp, S_mem.coeFn_toLp, B_K_lim_mem.coeFn_toLp] with
              z hz1 hz2 hz3
            rw [hz1, RCLike.inner_apply, RCLike.inner_apply, hz2, hz3]
            simp only [Complex.real_smul, map_mul, conj_ofReal]
            ring
          have h_diff_fn_mem : ∀ m : ℕ,
              MemLp (fun z ↦ (a_seq (sub m) z - a z) • (S : ℂ → ℂ) z) 2 (volume.restrict K) :=
            fun m ↦ h_mul_mem (fun z ↦ a_seq (sub m) z - a z)
              ((ha_seq_meas (sub m)).sub ha_meas)
              (fun z ↦ abs_sub_le_iff.2
                ⟨by linarith [ha_seq_le (sub m) z, ha_nn z],
                  by linarith [ha_le z, ha_seq_nn (sub m) z]⟩)
              (S : ℂ → ℂ) (Lp.memLp S)
          have h_diff_norm_sq : Tendsto (fun m : ℕ ↦
              ∫ z in K, ‖(a_seq (sub m) z - a z) • (S : ℂ → ℂ) z‖ ^ 2) atTop (𝓝 0) := by
            have h_dom : IntegrableOn (fun z : ℂ ↦ (4 * (N : ℝ)) * ‖(S : ℂ → ℂ) z‖ ^ 2) K volume :=
              ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable S)).1
                (Lp.memLp S)).const_mul (4 * (N : ℝ))
            simpa using tendsto_integral_of_dominated_convergence (f := fun _ ↦ (0 : ℝ))
              (fun z ↦ (4 * (N : ℝ)) * ‖(S : ℂ → ℂ) z‖ ^ 2)
              (fun m ↦ ((memLp_two_iff_integrable_sq_norm
                (h_diff_fn_mem m).aestronglyMeasurable).1 (h_diff_fn_mem m)).aestronglyMeasurable)
              h_dom
              (fun m ↦ ae_of_all _ fun z ↦ by
                rw [Real.norm_of_nonneg (sq_nonneg _), norm_smul, Real.norm_eq_abs, mul_pow]
                have h_sq_abs : |a_seq (sub m) z - a z| ^ 2 ≤ 4 * (N : ℝ) := by
                  have h_ab : |a_seq (sub m) z - a z| ≤ 2 * √(N : ℝ) := by
                    have h1 := abs_sub (a_seq (sub m) z) (a z)
                    rw [abs_of_nonneg (ha_seq_nn (sub m) z), abs_of_nonneg (ha_nn z)] at h1
                    linarith [ha_seq_le (sub m) z, ha_le z]
                  calc |a_seq (sub m) z - a z| ^ 2 ≤ (2 * √(N : ℝ)) ^ 2 :=
                        pow_le_pow_left₀ (abs_nonneg _) h_ab 2
                    _ = 4 * (√(N : ℝ)) ^ 2 := by ring
                    _ = 4 * (N : ℝ) := by rw [Real.sq_sqrt (Nat.cast_nonneg N)]
                exact mul_le_mul_of_nonneg_right h_sq_abs (sq_nonneg _))
              (ae_of_all _ fun z ↦ by
                have hpt : Tendsto (fun m : ℕ ↦ a_seq (sub m) z - a z) atTop (𝓝 0) := by
                  have h0 : a z - a z = 0 := sub_self _
                  rw [← h0]
                  exact ((ha_tendsto z).comp hsub_mono.tendsto_atTop).sub
                    (tendsto_const_nhds (x := a z))
                have hpt2 : Tendsto (fun m : ℕ ↦
                    (‖a_seq (sub m) z - a z‖ * ‖(S : ℂ → ℂ) z‖) ^ 2) atTop (𝓝 0) := by
                  simpa using ((hpt.norm.mul (tendsto_const_nhds (x := ‖(S : ℂ → ℂ) z‖))).pow 2)
                simpa [norm_smul, ← Complex.ofReal_sub, Complex.norm_real] using hpt2)
          have h_diff_norm : Tendsto (fun m : ℕ ↦
              ‖(h_diff_fn_mem m).toLp (fun z ↦ (a_seq (sub m) z - a z) • (S : ℂ → ℂ) z)‖)
              atTop (𝓝 0) := by
            have h_sq_lim : Tendsto (fun m : ℕ ↦
                ‖(h_diff_fn_mem m).toLp (fun z ↦ (a_seq (sub m) z - a z) • (S : ℂ → ℂ) z)‖ ^ 2)
                atTop (𝓝 0) := by
              simpa only [memLp_two_norm_toLp_sq (h_diff_fn_mem _)] using h_diff_norm_sq
            simpa only [Real.sqrt_zero] using
              (Real.continuous_sqrt.continuousAt.tendsto.comp h_sq_lim).congr fun m ↦
                Real.sqrt_sq (norm_nonneg _)
          have h_term1 : Tendsto (fun m : ℕ ↦
              ⟪(h_diff_fn_mem m).toLp (fun z ↦ (a_seq (sub m) z - a z) • (S : ℂ → ℂ) z),
                B_K_seq (sub m)⟫_ℂ) atTop (𝓝 0) := by
            rw [tendsto_zero_iff_norm_tendsto_zero]
            refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
              (by simpa only [zero_mul] using h_diff_norm.mul_const (√(C_K * I_sq)))
            have h1 := norm_inner_le_norm (𝕜 := ℂ)
              ((h_diff_fn_mem m).toLp (fun z ↦ (a_seq (sub m) z - a z) • (S : ℂ → ℂ) z))
              (B_K_seq (sub m))
            exact h1.trans (mul_le_mul_of_nonneg_left (hBK_bound (sub m)) (norm_nonneg _))
          have h_decomp : ∀ m : ℕ, ⟪S, S_seq (sub m)⟫_ℂ =
              ⟪(h_diff_fn_mem m).toLp (fun z ↦ (a_seq (sub m) z - a z) • (S : ℂ → ℂ) z),
                B_K_seq (sub m)⟫_ℂ + Λ_aS (B_K_seq (sub m)) := fun m ↦ by
            change ⟪S, S_seq (sub m)⟫_ℂ =
              ⟪(h_diff_fn_mem m).toLp _, B_K_seq (sub m)⟫_ℂ +
              ⟪haS_mem.toLp _, B_K_seq (sub m)⟫_ℂ
            rw [← inner_add_left, L2.inner_def, L2.inner_def]
            refine integral_congr_ae ?_
            filter_upwards [(S_seq_mem (sub m)).coeFn_toLp, (B_K_mem (sub m)).coeFn_toLp,
              Lp.coeFn_add ((h_diff_fn_mem m).toLp _) (haS_mem.toLp _),
              (h_diff_fn_mem m).coeFn_toLp, haS_mem.coeFn_toLp] with z h1 h2 h3 h4 h5
            rw [h1, h3, Pi.add_apply, h4, h5, RCLike.inner_apply, RCLike.inner_apply, h2]
            simp only [Complex.real_smul, Complex.ofReal_sub, map_add, map_sub, map_mul,
              conj_ofReal]
            ring
          simpa [h_term2_eq] using (h_term1.add h_term2).congr fun m ↦ (h_decomp m).symm
        rw [← hS_norm_sq]
        by_cases hS0 : ‖S‖ = 0
        · rw [hS0, sq, mul_zero]; exact hI_nn
        · have h_norm_le : ‖S‖ ≤ √I_sq := by
            have h_re_lim : Tendsto (fun m : ℕ ↦ (⟪S, S_seq (sub m)⟫_ℂ).re) atTop
                (𝓝 (⟪S, S⟫_ℂ).re) :=
              Complex.continuous_re.continuousAt.tendsto.comp h_inner_lim
            have h_re_self : (⟪S, S⟫_ℂ).re = ‖S‖ ^ 2 := by
              rw [inner_self_eq_norm_sq_to_K]
              norm_cast
            have h_re_le : ∀ m : ℕ, (⟪S, S_seq (sub m)⟫_ℂ).re ≤ ‖S‖ * √I_sq := fun m ↦ by
              have h_snorm : ‖S_seq (sub m)‖ ≤ √I_sq := by
                rw [← Real.sqrt_sq (norm_nonneg _)]
                exact Real.sqrt_le_sqrt (hS_seq_norm_sq (sub m))
              calc (⟪S, S_seq (sub m)⟫_ℂ).re ≤ ‖⟪S, S_seq (sub m)⟫_ℂ‖ := Complex.re_le_norm _
                _ ≤ ‖S‖ * ‖S_seq (sub m)‖ := norm_inner_le_norm _ _
                _ ≤ ‖S‖ * √I_sq := mul_le_mul_of_nonneg_left h_snorm (norm_nonneg _)
            have h_sq_le := le_of_tendsto h_re_lim (Eventually.of_forall h_re_le)
            rw [h_re_self] at h_sq_le
            have hS_pos : 0 < ‖S‖ := lt_of_le_of_ne (norm_nonneg S) (Ne.symm hS0)
            exact (mul_le_mul_iff_right₀ hS_pos).1 (by simpa [sq] using h_sq_le)
          calc ‖S‖ ^ 2 ≤ (√I_sq) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h_norm_le 2
            _ = I_sq := Real.sq_sqrt hI_nn
      have h_sup : (fun z : ℂ ↦ ENNReal.ofReal (F z)) =
          fun z : ℂ ↦ ⨆ N : ℕ,
            ENNReal.ofReal ((min (N : ℝ) (((1 + ‖z‖ ^ 2) ^ 2)⁻¹ * Real.exp (-u z))) *
              ‖β z‖ ^ 2) := by
        ext z
        apply le_antisymm
        · obtain ⟨N, hN⟩ := exists_nat_ge (((1 + ‖z‖ ^ 2) ^ 2)⁻¹ * Real.exp (-u z))
          refine le_iSup_of_le N (ENNReal.ofReal_le_ofReal ?_)
          dsimp only [F]
          rw [min_eq_right hN, div_eq_mul_inv]
          exact le_of_eq (by ring)
        · refine iSup_le fun N ↦ ENNReal.ofReal_le_ofReal ?_
          dsimp only [F]
          calc min (N : ℝ) (((1 + ‖z‖ ^ 2) ^ 2)⁻¹ * Real.exp (-u z)) * ‖β z‖ ^ 2
              ≤ (((1 + ‖z‖ ^ 2) ^ 2)⁻¹ * Real.exp (-u z)) * ‖β z‖ ^ 2 :=
                mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)
            _ = ‖β z‖ ^ 2 / (1 + ‖z‖ ^ 2) ^ 2 * Real.exp (-u z) := by
                rw [div_eq_mul_inv]; ring
      rw [h_sup, lintegral_iSup']
      · refine iSup_le fun N ↦ ?_
        have hint_N : IntegrableOn (fun z : ℂ ↦
            (min (N : ℝ) (((1 + ‖z‖ ^ 2) ^ 2)⁻¹ * Real.exp (-u z))) * ‖β z‖ ^ 2) K volume := by
          refine ((hβ_l2loc K hK_cpt).const_mul (N : ℝ)).mono'
            ((measurable_const.min (((continuous_const.add
              (continuous_norm.pow 2)).pow 2).measurable.inv.mul
                (Real.continuous_exp.measurable.comp hu.measurable_of_coe.neg))
                ).aestronglyMeasurable.mono_measure Measure.restrict_le_self
              |>.mul (hβ_meas.norm.pow 2 |>.mono_measure Measure.restrict_le_self))
            (ae_of_all _ fun z ↦ ?_)
          rw [Real.norm_of_nonneg (mul_nonneg (le_min (Nat.cast_nonneg N) (by positivity))
            (sq_nonneg _))]
          exact mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)
        have h_eq_ofReal : (∫⁻ z in K, ENNReal.ofReal
            ((min (N : ℝ) (((1 + ‖z‖ ^ 2) ^ 2)⁻¹ * Real.exp (-u z))) * ‖β z‖ ^ 2)) =
            ENNReal.ofReal (∫ z in K,
              (min (N : ℝ) (((1 + ‖z‖ ^ 2) ^ 2)⁻¹ * Real.exp (-u z))) * ‖β z‖ ^ 2) :=
          (ofReal_integral_eq_lintegral_ofReal hint_N
            (ae_of_all _ fun z ↦ mul_nonneg (le_min (Nat.cast_nonneg N) (by positivity))
              (sq_nonneg _))).symm
        rw [h_eq_ofReal]
        exact ENNReal.ofReal_le_ofReal (h_trunc N)
      · intro N
        exact (ENNReal.continuous_ofReal.measurable.comp_aemeasurable
          (((measurable_const.min (((continuous_const.add
            (continuous_norm.pow 2)).pow 2).measurable.inv.mul
              (Real.continuous_exp.measurable.comp
                hu.measurable_of_coe.neg))).aemeasurable).mul
            (hβ_meas.norm.pow 2).aemeasurable)).restrict
      · exact ae_of_all _ fun z N M hNM ↦ ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
          (min_le_min_right _ (Nat.cast_le.2 hNM)) (sq_nonneg _))
    have hF_lint : (∫⁻ z, ENNReal.ofReal (F z)) ≤ ENNReal.ofReal I_sq := by
      let F_m : ℂ → ℝ := fun z ↦ ‖hβ_meas.mk β z‖ ^ 2 / (1 + ‖z‖ ^ 2) ^ 2 * Real.exp (-u z)
      have hF_m_meas : Measurable F_m :=
        ((hβ_meas.stronglyMeasurable_mk.measurable.norm.pow_const 2).div
          ((continuous_const.add (continuous_norm.pow 2)).pow 2).measurable).mul
          (Real.continuous_exp.measurable.comp hu.measurable_of_coe.neg)
      have hF_ae : F =ᵐ[volume] F_m := by
        filter_upwards [hβ_meas.ae_eq_mk] with z hz
        simp [F, F_m, hz]
      rw [lintegral_congr_ae (hF_ae.mono fun z hz ↦ congrArg ENNReal.ofReal hz)]
      have h_sup : (fun z : ℂ ↦ ENNReal.ofReal (F_m z)) =
          fun z : ℂ ↦ ⨆ k : ℕ, (closedBall (0 : ℂ) ((k : ℝ) + 1)).indicator
            (fun w ↦ ENNReal.ofReal (F_m w)) z := by
        ext z
        apply le_antisymm
        · obtain ⟨k, hk⟩ := exists_nat_ge ‖z‖
          refine le_iSup_of_le k ?_
          rw [indicator_of_mem (mem_closedBall_zero_iff.2 (by linarith))]
        · refine iSup_le fun k ↦ ?_
          by_cases hz : z ∈ closedBall (0 : ℂ) ((k : ℝ) + 1)
          · simp [hz]
          · simp [hz]
      rw [h_sup, lintegral_iSup]
      · refine iSup_le fun k ↦ ?_
        rw [lintegral_indicator measurableSet_closedBall]
        have h_ae_k : (fun z ↦ ENNReal.ofReal (F_m z)) =ᵐ[
            volume.restrict (closedBall (0 : ℂ) ((k : ℝ) + 1))]
            fun z ↦ ENNReal.ofReal (F z) :=
          ae_restrict_of_ae (hF_ae.mono fun z hz ↦ congrArg ENNReal.ofReal hz.symm)
        rw [lintegral_congr_ae h_ae_k]
        exact h_lint_ball k
      · intro k
        exact (ENNReal.continuous_ofReal.measurable.comp hF_m_meas).indicator
          measurableSet_closedBall
      · intro k₁ k₂ hk z
        by_cases hz₁ : z ∈ closedBall (0 : ℂ) ((k₁ : ℝ) + 1)
        · have hz₂ : z ∈ closedBall (0 : ℂ) ((k₂ : ℝ) + 1) :=
            closedBall_subset_closedBall (by gcongr) hz₁
          simp [hz₁, hz₂]
        · simp [hz₁]
    have hF_int : Integrable F volume := by
      refine ⟨hF_meas, ?_⟩
      have hlin : (∫⁻ z, ‖F z‖ₑ) = ∫⁻ z, ENNReal.ofReal (F z) :=
        lintegral_congr_ae (ae_of_all _ fun z ↦ Real.eNorm_eq_ofReal (hF_nn z))
      dsimp only [HasFiniteIntegral]
      rw [hlin]
      exact hF_lint.trans_lt ENNReal.ofReal_lt_top
    refine ⟨hF_int, ?_⟩
    rw [← ENNReal.ofReal_le_ofReal_iff hI_nn, ofReal_integral_eq_lintegral_ofReal hF_int
      (ae_of_all _ hF_nn)]
    exact hF_lint
  exact ⟨β, hβ_meas, hβ_l2loc, hβ_weak, hweighted_bound.1, hweighted_bound.2⟩

end PlanarHormanderL2

end Complex
