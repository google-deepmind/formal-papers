module

public import TauCeti.GroupTheory.Amenable.LocallyCompact
public import TauCeti.MeasureTheory.Function.Lp.Duality

import TauCeti.MeasureTheory.Function.Lp.Dual
import TauCeti.MeasureTheory.Function.Lp.LocallyCompact

/-!
# The Compact Reiter Condition

Reiter's $L^1$-invariance condition for locally compact Hausdorff amenable topological groups
together with the convolution-duality preliminaries needed for Emerson–Greenleaf Følner existence.

## Main declarations

- `MeasureTheory.exists_compact_reiter_of_amenable`: on a locally compact Hausdorff amenable group
  with regular left Haar measure `μ`, every compact `K` admits a nonnegative compactly supported
  continuous unit-integral function that is `ε`-almost invariant in `L¹(μ)` under left shifts from
  `K`.
- `MeasureTheory.exists_compact_two_sided_reiter_of_amenable`: unimodular strengthening giving
  simultaneous left and right `L¹(μ)` `ε`-almost invariance on `K`.
-/

@[expose] public section

open scoped BoundedContinuousFunction CompactlySupported ENNReal NNReal Pointwise Topology
open Filter MeasureTheory Set TauCeti

namespace MeasureTheory

/-! ### 1. Convolution duality -/

section ConvolutionDuality

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G] {μ : Measure G}
  [μ.IsHaarMeasure] [μ.Regular]

private lemma toDual_convolutionL_eq [SigmaFinite μ] (k f : Lp ℝ 1 μ) (ψ : Lp ℝ ∞ μ) :
    Lp.toDual ℝ μ ∞ 1 ψ (Lp.convolutionL μ 1 ENNReal.one_ne_top k f) =
      ∫ z, (Lp.convolutionUCB (Lp.modularInversion μ 1 ℝ k) ψ : G →ᵇ ℝ) z * f z ∂μ := by
  have h1 : Continuous fun q : Lp ℝ 1 μ × Lp ℝ 1 μ ↦
      Lp.toDual ℝ μ ∞ 1 ψ (Lp.convolutionL μ 1 ENNReal.one_ne_top q.1 q.2) :=
    (Lp.toDual ℝ μ ∞ 1 ψ).continuous.comp
      (Lp.convolutionL (𝕜 := ℝ) (E := ℝ) μ 1 ENNReal.one_ne_top).continuous₂
  let Φ : Lp ℝ 1 μ →L[ℝ] Lp ℝ ∞ μ :=
    (BoundedContinuousFunction.toLpTop μ ℝ).comp
      (((ucb G).toSubmodule.subtypeL.comp
        ((Lp.convolutionUCBL (μ := μ)).flip ψ)).comp
          (Lp.modularInversion μ 1 ℝ).toContinuousLinearEquiv.toContinuousLinearMap)
  have h2_fn : Continuous fun q : Lp ℝ 1 μ × Lp ℝ 1 μ ↦ Lp.toDual ℝ μ ∞ 1 (Φ q.1) q.2 :=
    Continuous.clm_apply
      (((Lp.toDual ℝ μ ∞ 1).toContinuousLinearMap.comp Φ).continuous.comp continuous_fst)
      continuous_snd
  have h2_eq : ∀ q : Lp ℝ 1 μ × Lp ℝ 1 μ,
      Lp.toDual ℝ μ ∞ 1 (Φ q.1) q.2 =
        ∫ z, (Lp.convolutionUCB (Lp.modularInversion μ 1 ℝ q.1) ψ : G →ᵇ ℝ) z * q.2 z ∂μ :=
    fun q ↦ by
      rw [Lp.toDual_apply]
      have hcoe : (Φ q.1 : G → ℝ) =ᵐ[μ]
          (Lp.convolutionUCB (Lp.modularInversion μ 1 ℝ q.1) ψ : G →ᵇ ℝ) := by
        have h1' : Φ q.1 = BoundedContinuousFunction.toLpTop μ ℝ
            (Lp.convolutionUCB (Lp.modularInversion μ 1 ℝ q.1) ψ : G →ᵇ ℝ) := by
          simp only [Φ, ContinuousLinearMap.comp_apply, Submodule.coe_subtypeL,
            ContinuousLinearMap.flip_apply, Lp.convolutionUCBL_apply]
          congr 1
        rw [h1']
        exact BoundedContinuousFunction.coeFn_toLpTop μ (𝕜 := ℝ) _
      refine integral_congr_ae (hcoe.mono fun z hz ↦ ?_)
      dsimp only; rw [hz]
  have hD := Lp.dense_setOf_continuous_hasCompactSupport (E := ℝ) (μ := μ) ENNReal.one_ne_top
  refine (congrFun (Continuous.ext_on (hD.prod hD) h1 h2_fn ?_) (k, f)).trans (h2_eq (k, f))
  rintro ⟨u, v⟩ ⟨⟨k₀, hk₀c, hk₀s, hu⟩, ⟨f₀, hf₀c, hf₀s, hv⟩⟩
  let hk₀i := hk₀c.integrable_of_hasCompactSupport (μ := μ) hk₀s
  let hf₀i := hf₀c.integrable_of_hasCompactSupport (μ := μ) hf₀s
  obtain rfl : u = hk₀i.toL1 k₀ := Lp.ext (hu.trans hk₀i.coeFn_toL1.symm)
  obtain rfl : v = hf₀i.toL1 f₀ := Lp.ext (hv.trans hf₀i.coeFn_toL1.symm)
  dsimp only
  rw [h2_eq (hk₀i.toL1 k₀, hf₀i.toL1 f₀)]
  let M₀ : Set G := tsupport k₀ * tsupport f₀
  have hM₀_comp : IsCompact M₀ := hk₀s.mul hf₀s
  have hM₀_meas : MeasurableSet M₀ := hM₀_comp.isClosed.measurableSet
  have hψ_ind_int : Integrable (M₀.indicator (ψ : G → ℝ)) μ := by
    have : IsFiniteMeasure (μ.restrict M₀) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact hM₀_comp.measure_lt_top⟩
    exact (integrable_indicator_iff hM₀_meas).mpr
      (((Lp.memLp ψ).mono_measure Measure.restrict_le_self).integrable le_top)
  have hψ_ind_mem : MemLp (M₀.indicator (ψ : G → ℝ)) 1 μ := memLp_one_iff_integrable.mpr hψ_ind_int
  have hk₀_bdd : ∃ Mk : ℝ, 0 ≤ Mk ∧ ∀ y, |k₀ y| ≤ Mk := by
    obtain ⟨Mk, hMk⟩ := hk₀c.bounded_above_of_compact_support hk₀s
    exact ⟨max Mk 0, le_max_right _ _, fun y ↦ (hMk y).trans (le_max_left _ _)⟩
  obtain ⟨Mk, hMk_nonneg, hMk⟩ := hk₀_bdd
  have hf₀_bdd : ∃ Mf : ℝ, 0 ≤ Mf ∧ ∀ z, |f₀ z| ≤ Mf := by
    obtain ⟨Mf, hMf⟩ := hf₀c.bounded_above_of_compact_support hf₀s
    exact ⟨max Mf 0, le_max_right _ _, fun z ↦ (hMf z).trans (le_max_left _ _)⟩
  obtain ⟨Mf, hMf_nonneg, hMf⟩ := hf₀_bdd
  have hc_bdd : ∃ Mc : ℝ, 0 ≤ Mc ∧
      (∀ y ∈ (tsupport k₀)⁻¹, (Measure.modularCharacter y : ℝ) ≤ Mc) ∧
      ∀ u ∈ M₀, (Measure.modularCharacter u : ℝ) ≤ Mc := by
    have hcomp : IsCompact ((tsupport k₀)⁻¹ ∪ M₀) := hk₀s.inv.union hM₀_comp
    rcases ((tsupport k₀)⁻¹ ∪ M₀).eq_empty_or_nonempty with h_empty | hne
    · exact ⟨1, zero_le_one,
        fun y hy ↦ ((Set.eq_empty_iff_forall_notMem.mp h_empty) y (Or.inl hy)).elim,
        fun u hu ↦ ((Set.eq_empty_iff_forall_notMem.mp h_empty) u (Or.inr hu)).elim⟩
    · obtain ⟨x₀, _, hx₀⟩ := hcomp.exists_isMaxOn hne
        (NNReal.continuous_coe.comp continuous_modularCharacter).continuousOn
      exact ⟨max (Measure.modularCharacter x₀ : ℝ) 0, le_max_right _ _,
        fun y hy ↦ (hx₀ (Or.inl hy)).trans (le_max_left _ _),
        fun u hu ↦ (hx₀ (Or.inr hu)).trans (le_max_left _ _)⟩
  obtain ⟨Mc, hMc_nonneg, hMc_k, hMc_M⟩ := hc_bdd
  let Ctot : ℝ := Mk * Mf * Mc ^ 2 * (μ (tsupport f₀)).toReal + (∫ y, |k₀ y| ∂μ) * Mf
  have hCtot_nonneg : 0 ≤ Ctot := by positivity
  have happrox : ∀ ε : ℝ, 0 < ε →
      |Lp.toDual ℝ μ ∞ 1 ψ (Lp.convolutionL μ 1 ENNReal.one_ne_top (hk₀i.toL1 k₀) (hf₀i.toL1 f₀)) -
        ∫ z, (Lp.convolutionUCB (Lp.modularInversion μ 1 ℝ (hk₀i.toL1 k₀)) ψ : G →ᵇ ℝ) z *
          (hf₀i.toL1 f₀) z ∂μ| ≤ ε * Ctot := fun ε hε ↦ by
    obtain ⟨ug, hug_mem, hug_dist⟩ := Metric.mem_closure_iff.mp
      (hD.closure_eq ▸ mem_univ (hψ_ind_mem.toLp (M₀.indicator (ψ : G → ℝ)))) ε hε
    obtain ⟨g, hgc, hgs, hug_ae⟩ := hug_mem
    have hgi := hgc.integrable_of_hasCompactSupport (μ := μ) hgs
    have hug_eq : ug = hgi.toL1 g := Lp.ext (hug_ae.trans hgi.coeFn_toL1.symm)
    subst hug_eq
    have hg_L1 : ∫ x, |M₀.indicator (ψ : G → ℝ) x - g x| ∂μ < ε := by
      rw [dist_eq_norm] at hug_dist
      have hnorm_eq : ‖hψ_ind_mem.toLp (M₀.indicator (ψ : G → ℝ)) - hgi.toL1 g‖ =
          ∫ x, |M₀.indicator (ψ : G → ℝ) x - g x| ∂μ := by
        rw [L1.norm_eq_integral_norm]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_sub (hψ_ind_mem.toLp _) (hgi.toL1 g),
          hψ_ind_mem.coeFn_toLp, hgi.coeFn_toL1] with x hx1 hx2 hx3
        rw [hx1, Pi.sub_apply, hx2, hx3, Real.norm_eq_abs]
      rwa [← hnorm_eq]
    -- Step A: exact equality for `g ∈ C_c(G)` via `integral_integral_swap_of_hasCompactSupport`.
    have hg_exact :
        ∫ x, g x * (∫ y, k₀ y * f₀ (y⁻¹ * x) ∂μ) ∂μ =
          ∫ z, (∫ y, (Measure.modularCharacter y : ℝ) * k₀ y⁻¹ * g (y⁻¹ * z) ∂μ) *
            f₀ z ∂μ := by
      have hFc1 : Continuous fun p : G × G ↦ g p.1 * (k₀ p.2 * f₀ (p.2⁻¹ * p.1)) :=
        (hgc.comp continuous_fst).mul
          ((hk₀c.comp continuous_snd).mul (hf₀c.comp (continuous_snd.inv.mul continuous_fst)))
      have hFs1 : HasCompactSupport fun p : G × G ↦ g p.1 * (k₀ p.2 * f₀ (p.2⁻¹ * p.1)) :=
        HasCompactSupport.of_support_subset_isCompact (hgs.prod hk₀s) fun ⟨x, y⟩ hxy ↦
          ⟨subset_tsupport _ (left_ne_zero_of_mul hxy),
            subset_tsupport _ (left_ne_zero_of_mul (right_ne_zero_of_mul hxy))⟩
      have hswap1 := integral_integral_swap_of_hasCompactSupport (μ := μ) (ν := μ)
        (f := fun x y ↦ g x * (k₀ y * f₀ (y⁻¹ * x))) hFc1 hFs1
      have hmul_left : ∀ y : G,
          ∫ x, g x * (k₀ y * f₀ (y⁻¹ * x)) ∂μ = k₀ y * ∫ z, g (y * z) * f₀ z ∂μ := fun y ↦ by
        simp_rw [mul_left_comm (g _) (k₀ y), integral_const_mul]
        congr 1
        rw [← integral_mul_left_eq_self (fun z ↦ g z * f₀ (y⁻¹ * z)) y]
        refine integral_congr_ae (.of_forall fun z ↦ by simp)
      have hFc2 : Continuous fun p : G × G ↦ k₀ p.1 * (g (p.1 * p.2) * f₀ p.2) :=
        (hk₀c.comp continuous_fst).mul
          ((hgc.comp (continuous_fst.mul continuous_snd)).mul (hf₀c.comp continuous_snd))
      have hFs2 : HasCompactSupport fun p : G × G ↦ k₀ p.1 * (g (p.1 * p.2) * f₀ p.2) :=
        HasCompactSupport.of_support_subset_isCompact (hk₀s.prod hf₀s) fun ⟨y, z⟩ hyz ↦
          ⟨subset_tsupport _ (left_ne_zero_of_mul hyz),
            subset_tsupport _ (right_ne_zero_of_mul (right_ne_zero_of_mul hyz))⟩
      have hswap2 := integral_integral_swap_of_hasCompactSupport (μ := μ) (ν := μ)
        (f := fun y z ↦ k₀ y * (g (y * z) * f₀ z)) hFc2 hFs2
      simp_rw [integral_const_mul] at hswap1
      rw [hswap1]
      simp_rw [hmul_left, ← integral_const_mul, ← mul_assoc]
      simp_rw [mul_assoc]
      rw [hswap2]
      refine integral_congr_ae (.of_forall fun z ↦ ?_)
      simp_rw [← mul_assoc, integral_mul_const]
      congr 1
      simpa [mul_assoc, smul_eq_mul] using
        integral_inv_eq_integral_modularCharacter_smul_of_regular (μ := μ)
          (f := fun y ↦ k₀ y⁻¹ * g (y⁻¹ * z))
    -- Step B: bound the LHS error `|LHS(ψ) - LHS(g)|`.
    have hconv_ae := Lp.convolutionL_toL1_ae_eq (μ := μ) hk₀c hk₀s hf₀c hf₀s
    simp only [smul_eq_mul] at hconv_ae
    have hconv_bdd : ∀ x, |∫ y, k₀ y * f₀ (y⁻¹ * x) ∂μ| ≤ (∫ y, |k₀ y| ∂μ) * Mf := fun x ↦ by
      calc |∫ y, k₀ y * f₀ (y⁻¹ * x) ∂μ|
          ≤ ∫ y, |k₀ y * f₀ (y⁻¹ * x)| ∂μ := by
            rw [← Real.norm_eq_abs]
            exact (norm_integral_le_integral_norm _).trans_eq
              (integral_congr_ae (.of_forall fun y ↦ Real.norm_eq_abs _))
        _ ≤ ∫ y, |k₀ y| * Mf ∂μ := by
            refine integral_mono_of_nonneg (.of_forall fun _ ↦ abs_nonneg _)
              (hk₀i.abs.mul_const Mf) (.of_forall fun y ↦ ?_)
            dsimp only; rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hMf _) (abs_nonneg _)
        _ = (∫ y, |k₀ y| ∂μ) * Mf := integral_mul_const _ _
    have hconv_supp : ∀ x, x ∉ M₀ → ∫ y, k₀ y * f₀ (y⁻¹ * x) ∂μ = 0 := fun x hxM ↦ by
      refine integral_eq_zero_of_ae (.of_forall fun y ↦ ?_)
      change k₀ y * f₀ (y⁻¹ * x) = 0
      by_cases hy : y ∈ tsupport k₀
      · have hyx : y⁻¹ * x ∉ tsupport f₀ :=
          fun h ↦ hxM (Set.mem_mul.mpr ⟨y, hy, y⁻¹ * x, h, by simp⟩)
        rw [image_eq_zero_of_notMem_tsupport hyx, mul_zero]
      · rw [image_eq_zero_of_notMem_tsupport hy, zero_mul]
    have hLHS_err :
        |Lp.toDual ℝ μ ∞ 1 ψ
            (Lp.convolutionL μ 1 ENNReal.one_ne_top (hk₀i.toL1 k₀) (hf₀i.toL1 f₀)) -
          ∫ x, g x * (∫ y, k₀ y * f₀ (y⁻¹ * x) ∂μ) ∂μ| ≤ ((∫ y, |k₀ y| ∂μ) * Mf) * ε := by
      have hdual :
          Lp.toDual ℝ μ ∞ 1 ψ
              (Lp.convolutionL μ 1 ENNReal.one_ne_top (hk₀i.toL1 k₀) (hf₀i.toL1 f₀)) =
          ∫ x, M₀.indicator (ψ : G → ℝ) x * (∫ y, k₀ y * f₀ (y⁻¹ * x) ∂μ) ∂μ := by
        rw [Lp.toDual_apply]
        refine integral_congr_ae ?_
        filter_upwards [hconv_ae] with x hx
        rw [hx]
        by_cases hxM : x ∈ M₀
        · rw [indicator_of_mem hxM]
        · rw [indicator_of_notMem hxM, hconv_supp x hxM, mul_zero, mul_zero]
      rw [hdual, ← integral_sub]
      · calc |∫ x, (M₀.indicator (ψ : G → ℝ) x * (∫ y, k₀ y * f₀ (y⁻¹ * x) ∂μ) -
              g x * (∫ y, k₀ y * f₀ (y⁻¹ * x) ∂μ)) ∂μ|
            ≤ ∫ x, |M₀.indicator (ψ : G → ℝ) x - g x| * |∫ y, k₀ y * f₀ (y⁻¹ * x) ∂μ| ∂μ := by
              rw [← Real.norm_eq_abs]
              refine (norm_integral_le_integral_norm _).trans_eq ?_
              refine integral_congr_ae (.of_forall fun x ↦ ?_)
              dsimp only; rw [Real.norm_eq_abs, ← sub_mul, abs_mul]
          _ ≤ ∫ x, |M₀.indicator (ψ : G → ℝ) x - g x| * ((∫ y, |k₀ y| ∂μ) * Mf) ∂μ := by
              refine integral_mono_of_nonneg (.of_forall fun _ ↦ by positivity)
                ((hψ_ind_int.sub hgi).abs.mul_const _) (.of_forall fun x ↦
                  mul_le_mul_of_nonneg_left (hconv_bdd x) (abs_nonneg _))
          _ = ((∫ y, |k₀ y| ∂μ) * Mf) * ∫ x, |M₀.indicator (ψ : G → ℝ) x - g x| ∂μ := by
              rw [integral_mul_const, mul_comm]
          _ ≤ ((∫ y, |k₀ y| ∂μ) * Mf) * ε :=
              mul_le_mul_of_nonneg_left hg_L1.le (by positivity)
      · exact (hψ_ind_int.bdd_mul ((Lp.aestronglyMeasurable _).congr hconv_ae)
          (.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hconv_bdd x)).congr
          (.of_forall fun x ↦ mul_comm _ _)
      · exact (hgi.bdd_mul ((Lp.aestronglyMeasurable _).congr hconv_ae)
          (.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hconv_bdd x)).congr
          (.of_forall fun x ↦ mul_comm _ _)
    -- Step C: bound the RHS error `|RHS(ψ) - RHS(g)|`.
    have hRHS_err :
        |∫ z, (Lp.convolutionUCB (Lp.modularInversion μ 1 ℝ (hk₀i.toL1 k₀)) ψ : G →ᵇ ℝ) z *
            (hf₀i.toL1 f₀) z ∂μ -
          ∫ z, (∫ y, (Measure.modularCharacter y : ℝ) * k₀ y⁻¹ * g (y⁻¹ * z) ∂μ) *
            f₀ z ∂μ| ≤ (Mk * Mf * Mc ^ 2 * (μ (tsupport f₀)).toReal) * ε := by
      let Jk := Lp.modularInversion μ 1 ℝ (hk₀i.toL1 k₀)
      have hJk_ae : (Jk : G → ℝ) =ᵐ[μ] fun y ↦ (Measure.modularCharacter y : ℝ) * k₀ y⁻¹ := by
        filter_upwards [Lp.coeFn_modularInversion (𝕜 := ℝ) (hk₀i.toL1 k₀),
          (Measure.quasiMeasurePreserving_inv_of_regular μ).ae hk₀i.coeFn_toL1] with y hy1 hy2
        dsimp only [Jk]; rw [hy1, hy2, ENNReal.toReal_one, inv_one, Real.rpow_one, smul_eq_mul]
      let F_err : G → ℝ≥0∞ := M₀.indicator fun u ↦ ENNReal.ofReal |M₀.indicator (ψ : G → ℝ) u - g u|
      have hF_err_int : ∫⁻ u, F_err u ∂μ ≤ ENNReal.ofReal ε := by
        calc ∫⁻ u, F_err u ∂μ
            ≤ ∫⁻ u, ENNReal.ofReal |M₀.indicator (ψ : G → ℝ) u - g u| ∂μ :=
              lintegral_mono fun u ↦ by
                by_cases hu : u ∈ M₀ <;> simp [F_err, hu]
          _ = ENNReal.ofReal (∫ u, |M₀.indicator (ψ : G → ℝ) u - g u| ∂μ) := by
              simpa [Pi.sub_apply] using (ofReal_integral_eq_lintegral_ofReal
                (hψ_ind_int.sub hgi).abs (.of_forall fun _ ↦ abs_nonneg _)).symm
          _ ≤ ENNReal.ofReal ε := ENNReal.ofReal_le_ofReal hg_L1.le
      have hF_err_inv : ∀ z : G,
          ∫⁻ y, F_err (y⁻¹ * z) ∂μ ≤ ENNReal.ofReal (Mc * ε) := fun z ↦ by
        calc ∫⁻ y, F_err (y⁻¹ * z) ∂μ
            = ∫⁻ y, F_err ((z * y)⁻¹ * z) ∂μ :=
              (lintegral_mul_left_eq_self (fun y ↦ F_err (y⁻¹ * z)) z).symm
          _ = ∫⁻ x, F_err x⁻¹ ∂μ := by
              refine lintegral_congr_ae (.of_forall fun x ↦ ?_)
              simp only [mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]
          _ = ∫⁻ x, (Measure.modularCharacter x : ℝ≥0∞) * F_err x ∂μ :=
              lintegral_inv_eq_lintegral_modularCharacter_mul_of_regular _
          _ ≤ ∫⁻ x, ENNReal.ofReal Mc * F_err x ∂μ := by
              refine lintegral_mono fun x ↦ ?_
              by_cases hxM : x ∈ M₀
              · gcongr
                rw [← ENNReal.ofReal_coe_nnreal]
                exact ENNReal.ofReal_le_ofReal (hMc_M x hxM)
              · simp [F_err, hxM]
          _ = ENNReal.ofReal Mc * ∫⁻ x, F_err x ∂μ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
          _ ≤ ENNReal.ofReal Mc * ENNReal.ofReal ε := by gcongr
          _ = ENNReal.ofReal (Mc * ε) := (ENNReal.ofReal_mul hMc_nonneg).symm
      have hpoint : ∀ z ∈ tsupport f₀,
          |(Lp.convolutionUCB Jk ψ : G →ᵇ ℝ) z -
            ∫ y, (Measure.modularCharacter y : ℝ) * k₀ y⁻¹ * g (y⁻¹ * z) ∂μ| ≤
            Mc * Mk * (Mc * ε) := fun z hz ↦ by
        rw [Lp.convolutionUCB_apply_of_ae_eq hJk_ae (ae_eq_refl _)]
        have hJk_int : Integrable (fun y ↦ (Measure.modularCharacter y : ℝ) * k₀ y⁻¹) μ :=
          ((NNReal.continuous_coe.comp continuous_modularCharacter).mul
            (hk₀c.comp continuous_inv)).integrable_of_hasCompactSupport
            (HasCompactSupport.of_support_subset_isCompact hk₀s.inv fun y hy ↦
              subset_tsupport _ (right_ne_zero_of_mul hy))
        have hint1 : Integrable
            (fun y ↦ (Measure.modularCharacter y : ℝ) * k₀ y⁻¹ * ψ (y⁻¹ * z)) μ :=
          (hJk_int.bdd_mul
            ((Lp.aestronglyMeasurable ψ).comp_quasiMeasurePreserving
              (Measure.quasiMeasurePreserving_inv_mul_of_regular μ z))
            ((Measure.quasiMeasurePreserving_inv_mul_of_regular μ z).ae
              (Lp.ae_norm_le_norm_top ψ))).congr (.of_forall fun y ↦ mul_comm _ _)
        have hint2 : Integrable
            (fun y ↦ (Measure.modularCharacter y : ℝ) * k₀ y⁻¹ * g (y⁻¹ * z)) μ :=
          (((NNReal.continuous_coe.comp continuous_modularCharacter).mul
            (hk₀c.comp continuous_inv)).mul
            (hgc.comp (continuous_inv.mul continuous_const))).integrable_of_hasCompactSupport
            (HasCompactSupport.of_support_subset_isCompact hk₀s.inv fun y hy ↦
              subset_tsupport _ (right_ne_zero_of_mul (left_ne_zero_of_mul hy)))
        rw [← integral_sub hint1 hint2, ← Real.norm_eq_abs,
          ← ENNReal.ofReal_le_ofReal_iff (by positivity), ofReal_norm]
        refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
        calc ∫⁻ y, ‖(Measure.modularCharacter y : ℝ) * k₀ y⁻¹ * ψ (y⁻¹ * z) -
                (Measure.modularCharacter y : ℝ) * k₀ y⁻¹ * g (y⁻¹ * z)‖ₑ ∂μ
            ≤ ∫⁻ y, ENNReal.ofReal (Mc * Mk) * F_err (y⁻¹ * z) ∂μ := by
              refine lintegral_mono fun y ↦ ?_
              rw [← mul_sub, eNorm_mul]
              by_cases hy : y ∈ (tsupport k₀)⁻¹
              · have hyz : y⁻¹ * z ∈ M₀ := Set.mem_mul.mpr ⟨y⁻¹, hy, z, hz, rfl⟩
                have h1 : ‖(Measure.modularCharacter y : ℝ) * k₀ y⁻¹‖ₑ ≤
                    ENNReal.ofReal (Mc * Mk) := by
                  rw [← ofReal_norm, Real.norm_eq_abs, abs_mul,
                    abs_of_nonneg (NNReal.coe_nonneg _)]
                  exact ENNReal.ofReal_le_ofReal
                    (mul_le_mul (hMc_k y hy) (hMk _) (abs_nonneg _) hMc_nonneg)
                have h2 : ‖ψ (y⁻¹ * z) - g (y⁻¹ * z)‖ₑ = F_err (y⁻¹ * z) := by
                  simp [F_err, hyz, ← ofReal_norm, Real.norm_eq_abs]
                rw [h2]; gcongr
              · have hy' : k₀ y⁻¹ = 0 := image_eq_zero_of_notMem_tsupport hy
                simp [hy']
          _ = ENNReal.ofReal (Mc * Mk) * ∫⁻ y, F_err (y⁻¹ * z) ∂μ :=
              lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
          _ ≤ ENNReal.ofReal (Mc * Mk) * ENNReal.ofReal (Mc * ε) := by gcongr; exact hF_err_inv z
          _ = ENNReal.ofReal (Mc * Mk * (Mc * ε)) :=
              (ENNReal.ofReal_mul (mul_nonneg hMc_nonneg hMk_nonneg)).symm
      have hRHS_eq1 :
          ∫ z, (Lp.convolutionUCB Jk ψ : G →ᵇ ℝ) z * (hf₀i.toL1 f₀) z ∂μ =
            ∫ z, (Lp.convolutionUCB Jk ψ : G →ᵇ ℝ) z * f₀ z ∂μ :=
        integral_congr_ae (hf₀i.coeFn_toL1.mono fun z hz ↦ by dsimp only; rw [hz])
      have hRHS_int1 : Integrable (fun z ↦ (Lp.convolutionUCB Jk ψ : G →ᵇ ℝ) z * f₀ z) μ :=
        hf₀i.bdd_mul (Lp.convolutionUCB Jk ψ : G →ᵇ ℝ).continuous.aestronglyMeasurable
          (.of_forall fun z ↦ (Lp.convolutionUCB Jk ψ : G →ᵇ ℝ).norm_coe_le_norm z)
      have hRHS_cont2 : Continuous
          (fun z ↦ ∫ y, (Measure.modularCharacter y : ℝ) * k₀ y⁻¹ * g (y⁻¹ * z) ∂μ) := by
        refine continuousOn_univ.mp <| continuousOn_integral_of_compact_support hk₀s.inv ?_
          fun z y _ hy ↦ ?_
        · exact (((NNReal.continuous_coe.comp (continuous_modularCharacter.comp continuous_snd)).mul
            (hk₀c.comp continuous_snd.inv)).mul
            (hgc.comp (continuous_snd.inv.mul continuous_fst))).continuousOn
        · rw [image_eq_zero_of_notMem_tsupport hy, mul_zero, zero_mul]
      have hRHS_int2 : Integrable
          (fun z ↦ (∫ y, (Measure.modularCharacter y : ℝ) * k₀ y⁻¹ * g (y⁻¹ * z) ∂μ) * f₀ z) μ :=
        (hRHS_cont2.mul hf₀c).integrable_of_hasCompactSupport
          (HasCompactSupport.of_support_subset_isCompact hf₀s fun z hz ↦
            subset_tsupport _ (right_ne_zero_of_mul hz))
      rw [hRHS_eq1, ← integral_sub hRHS_int1 hRHS_int2]
      calc |∫ z, ((Lp.convolutionUCB Jk ψ : G →ᵇ ℝ) z * f₀ z -
              (∫ y, (Measure.modularCharacter y : ℝ) * k₀ y⁻¹ * g (y⁻¹ * z) ∂μ) * f₀ z) ∂μ|
          ≤ ∫ z, |(Lp.convolutionUCB Jk ψ : G →ᵇ ℝ) z -
                ∫ y, (Measure.modularCharacter y : ℝ) * k₀ y⁻¹ * g (y⁻¹ * z) ∂μ| * |f₀ z| ∂μ := by
            rw [← Real.norm_eq_abs]
            refine (norm_integral_le_integral_norm _).trans_eq
              (integral_congr_ae (.of_forall fun z ↦ ?_))
            dsimp only; rw [Real.norm_eq_abs, ← sub_mul, abs_mul]
        _ ≤ ∫ z, (tsupport f₀).indicator (fun _ ↦ Mc * Mk * (Mc * ε) * Mf) z ∂μ := by
            refine integral_mono_of_nonneg (.of_forall fun _ ↦ by positivity)
              ((integrable_indicator_iff (isClosed_tsupport f₀).measurableSet).mpr ?_)
              (.of_forall fun z ↦ ?_)
            · exact integrableOn_const hf₀s.measure_lt_top.ne
            · by_cases hz : z ∈ tsupport f₀
              · rw [indicator_of_mem hz]
                exact mul_le_mul (hpoint z hz) (hMf z) (abs_nonneg _) (by positivity)
              · simp [hz, image_eq_zero_of_notMem_tsupport hz]
        _ = (μ (tsupport f₀)).toReal * (Mc * Mk * (Mc * ε) * Mf) := by
            rw [integral_indicator (isClosed_tsupport f₀).measurableSet, setIntegral_const,
              smul_eq_mul, Measure.real_def]
        _ = (Mk * Mf * Mc ^ 2 * (μ (tsupport f₀)).toReal) * ε := by ring
    calc |Lp.toDual ℝ μ ∞ 1 ψ
            (Lp.convolutionL μ 1 ENNReal.one_ne_top (hk₀i.toL1 k₀) (hf₀i.toL1 f₀)) -
          ∫ z, (Lp.convolutionUCB (Lp.modularInversion μ 1 ℝ (hk₀i.toL1 k₀)) ψ : G →ᵇ ℝ) z *
            (hf₀i.toL1 f₀) z ∂μ|
        ≤ |Lp.toDual ℝ μ ∞ 1 ψ
              (Lp.convolutionL μ 1 ENNReal.one_ne_top (hk₀i.toL1 k₀) (hf₀i.toL1 f₀)) -
            ∫ x, g x * (∫ y, k₀ y * f₀ (y⁻¹ * x) ∂μ) ∂μ| +
          |∫ x, g x * (∫ y, k₀ y * f₀ (y⁻¹ * x) ∂μ) ∂μ -
            ∫ z, (Lp.convolutionUCB (Lp.modularInversion μ 1 ℝ (hk₀i.toL1 k₀)) ψ : G →ᵇ ℝ) z *
              (hf₀i.toL1 f₀) z ∂μ| := abs_sub_le _ _ _
      _ = |Lp.toDual ℝ μ ∞ 1 ψ
              (Lp.convolutionL μ 1 ENNReal.one_ne_top (hk₀i.toL1 k₀) (hf₀i.toL1 f₀)) -
            ∫ x, g x * (∫ y, k₀ y * f₀ (y⁻¹ * x) ∂μ) ∂μ| +
          |∫ z, (Lp.convolutionUCB (Lp.modularInversion μ 1 ℝ (hk₀i.toL1 k₀)) ψ : G →ᵇ ℝ) z *
              (hf₀i.toL1 f₀) z ∂μ -
            ∫ z, (∫ y, (Measure.modularCharacter y : ℝ) * k₀ y⁻¹ * g (y⁻¹ * z) ∂μ) *
              f₀ z ∂μ| := by
          rw [hg_exact, abs_sub_comm (∫ z, (∫ y, (Measure.modularCharacter y : ℝ) * k₀ y⁻¹ *
            g (y⁻¹ * z) ∂μ) * f₀ z ∂μ)]
      _ ≤ ((∫ y, |k₀ y| ∂μ) * Mf) * ε + (Mk * Mf * Mc ^ 2 * (μ (tsupport f₀)).toReal) * ε :=
          add_le_add hLHS_err hRHS_err
      _ = ε * Ctot := by simp only [Ctot]; ring
  refine sub_eq_zero.mp (abs_nonpos_iff.mp (le_of_forall_pos_le_add fun δ hδ ↦ ?_))
  by_cases hC : Ctot = 0
  · simpa [hC] using (happrox 1 zero_lt_one).trans (by linarith)
  · have hCpos : 0 < Ctot := lt_of_le_of_ne hCtot_nonneg (Ne.symm hC)
    exact (happrox (δ / Ctot) (div_pos hδ hCpos)).trans_eq (by field_simp; ring)

end ConvolutionDuality

/-! ### 2. Compact Reiter condition from amenability -/

section CompactReiter

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [SigmaCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [Amenable G] {μ : Measure G} [μ.IsHaarMeasure] [μ.Regular]

/-- **Compact Reiter condition**: on a locally compact Hausdorff amenable group with a
regular left Haar measure `μ`, every compact set `K` admits a nonnegative `f ∈ C_c(G)` of
unit integral that is `ε`-almost invariant in `L¹(μ)` under left translation by `g ∈ K`. -/
theorem exists_compact_reiter_of_amenable {K : Set G} (hK : IsCompact K) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ h : G → ℝ, Continuous h ∧ HasCompactSupport h ∧ (∀ x, 0 ≤ h x) ∧
      (∫ x, h x ∂μ = 1) ∧ ∀ g ∈ K, ∫ x, |h (g⁻¹ * x) - h x| ∂μ < ε := by
  classical
  -- Step 1: approximate `K` by finitely many left translates of a neighborhood `V` where `u` is
  -- `L¹`-almost invariant.
  obtain ⟨u, hu_nonneg, hu_int, -, -⟩ :=
    exists_nonneg_integral_eq_one_norm_eq_one μ (x₀ := (1 : G)) univ_mem
  have hcont_u : Continuous fun g : G ↦ Lp.leftTranslation μ 1 ℝ g u :=
    Lp.continuous_leftTranslation_apply ENNReal.one_ne_top u
  have hV_mem : {v : G | ‖Lp.leftTranslation μ 1 ℝ v u - u‖ < ε / 4} ∈ 𝓝 (1 : G) := by
    have hlim := Metric.tendsto_nhds.mp (hcont_u.tendsto 1) (ε / 4) (by linarith)
    filter_upwards [hlim] with v hv
    simpa [dist_eq_norm] using hv
  obtain ⟨V, hV_sub, hV_open, h1V⟩ := mem_nhds_iff.mp hV_mem
  obtain ⟨S0, hS0_sub, hS0_fin, hS0_cov⟩ := hK.elim_finite_subcover_image
    (fun s _ ↦ (Homeomorph.mulRight s).isOpenMap V hV_open)
    (fun k hk ↦ mem_iUnion₂.mpr ⟨k, hk, 1, h1V, one_mul k⟩)
  let S : Finset G := hS0_fin.toFinset
  -- Step 2: show `0` lies in the closure of `{s ↦ L_s(u ⋆ f) - (u ⋆ f) : f ∈ P}`.
  let P : Set (Lp ℝ 1 μ) := {f | 0 ≤ f ∧ ∫ x, f x ∂μ = 1}
  have hP_conv : Convex ℝ P := by
    intro f hf g hg a b ha hb hab
    have hnonneg : 0 ≤ a • f + b • g := (Lp.coeFn_nonneg _).mp <| by
      filter_upwards [Lp.coeFn_add (a • f) (b • g), Lp.coeFn_smul a f, Lp.coeFn_smul b g,
        (Lp.coeFn_nonneg f).2 hf.1, (Lp.coeFn_nonneg g).2 hg.1] with x h1 h2 h3 h4 h5
      rw [h1, Pi.add_apply, h2, h3, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
      exact add_nonneg (mul_nonneg ha h4) (mul_nonneg hb h5)
    refine ⟨hnonneg, ?_⟩
    have hadd : (a • f + b • g : Lp ℝ 1 μ) =ᵐ[μ] fun x ↦ a * f x + b * g x := by
      filter_upwards [Lp.coeFn_add (a • f) (b • g), Lp.coeFn_smul a f, Lp.coeFn_smul b g]
        with x h1 h2 h3
      rw [h1, Pi.add_apply, h2, h3, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    rw [integral_congr_ae hadd, integral_add ((L1.integrable_coeFn f).const_mul a)
      ((L1.integrable_coeFn g).const_mul b), integral_const_mul, integral_const_mul,
      hf.2, hg.2, mul_one, mul_one, hab]
  let T : Lp ℝ 1 μ →L[ℝ] (S → Lp ℝ 1 μ) :=
    ContinuousLinearMap.pi fun s ↦
      ((Lp.leftTranslation μ 1 ℝ (s : G)).toContinuousLinearEquiv.toContinuousLinearMap -
        ContinuousLinearMap.id ℝ (Lp ℝ 1 μ)).comp
        (Lp.convolutionL μ 1 ENNReal.one_ne_top u)
  have h0_mem_closure : (0 : S → Lp ℝ 1 μ) ∈ closure (T '' P) := by
    by_contra h0_not
    obtain ⟨Λ, u₀, hΛ0, hΛP⟩ := geometric_hahn_banach_point_closed
      (hP_conv.linear_image T.toLinearMap).closure isClosed_closure h0_not
    rw [map_zero] at hΛ0
    -- Decompose `Λ` as a finite sum over `s ∈ S` of `L¹` dual functionals.
    let inc (s : S) : Lp ℝ 1 μ →L[ℝ] (S → Lp ℝ 1 μ) :=
      ContinuousLinearMap.single ℝ (fun _ ↦ Lp ℝ 1 μ) s
    have hΛ_decomp : ∀ ξ : S → Lp ℝ 1 μ, Λ ξ = ∑ s : S, Λ (inc s (ξ s)) := fun ξ ↦ by
      have hξ : ξ = ∑ s : S, inc s (ξ s) := by
        ext s; simp [inc, Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hξ, map_sum]
    let ψ : S → Lp ℝ ∞ μ := fun s ↦
      Classical.choose (Lp.toDual_surjective (𝕜 := ℝ) (μ := μ) (p := ∞) (q := 1)
        ENNReal.one_ne_top (Λ.comp (inc s)))
    have hψ_spec : ∀ s : S, Lp.toDual ℝ μ ∞ 1 (ψ s) = Λ.comp (inc s) := fun s ↦
      Classical.choose_spec (Lp.toDual_surjective (𝕜 := ℝ) (μ := μ) (p := ∞) (q := 1)
        ENNReal.one_ne_top (Λ.comp (inc s)))
    let J := Lp.modularInversion (E := ℝ) μ 1 ℝ
    let Ψ : UCB G := ∑ s : S,
      (Lp.convolutionUCB (J (Lp.leftTranslation μ 1 ℝ (s : G) u)) (ψ s) -
       Lp.convolutionUCB (J u) (ψ s))
    have hΛ_T : ∀ f : Lp ℝ 1 μ, Λ (T f) = ∫ z, (Ψ : G →ᵇ ℝ) z * f z ∂μ := fun f ↦ by
      rw [hΛ_decomp (T f)]
      have hterm : ∀ s : S, Λ (inc s (T f s)) =
          ∫ z, ((Lp.convolutionUCB (J (Lp.leftTranslation μ 1 ℝ (s : G) u)) (ψ s) -
            Lp.convolutionUCB (J u) (ψ s) : UCB G) : G →ᵇ ℝ) z * f z ∂μ := fun s ↦ by
        have h1 : Λ (inc s (T f s)) =
            Lp.toDual ℝ μ ∞ 1 (ψ s)
              (Lp.convolutionL μ 1 ENNReal.one_ne_top (Lp.leftTranslation μ 1 ℝ (s : G) u) f) -
            Lp.toDual ℝ μ ∞ 1 (ψ s) (Lp.convolutionL μ 1 ENNReal.one_ne_top u f) := by
          change (Λ.comp (inc s)) (T f s) = _
          rw [← hψ_spec s]
          have hT : T f s =
              Lp.leftTranslation μ 1 ℝ (s : G) (Lp.convolutionL μ 1 ENNReal.one_ne_top u f) -
                Lp.convolutionL μ 1 ENNReal.one_ne_top u f := rfl
          rw [hT, Lp.leftTranslation_convolutionL, map_sub]
        rw [h1, toDual_convolutionL_eq, toDual_convolutionL_eq, ← integral_sub]
        · refine integral_congr_ae (.of_forall fun z ↦ ?_)
          dsimp only [J]
          change (Lp.convolutionUCB (Lp.modularInversion μ 1 ℝ
              (Lp.leftTranslation μ 1 ℝ (s : G) u)) (ψ s) : G →ᵇ ℝ) z * f z -
            (Lp.convolutionUCB (Lp.modularInversion μ 1 ℝ u) (ψ s) : G →ᵇ ℝ) z * f z =
            ((Lp.convolutionUCB (Lp.modularInversion μ 1 ℝ
              (Lp.leftTranslation μ 1 ℝ (s : G) u)) (ψ s) : G →ᵇ ℝ) z -
            (Lp.convolutionUCB (Lp.modularInversion μ 1 ℝ u) (ψ s) : G →ᵇ ℝ) z) * f z
          ring
        · exact (L1.integrable_coeFn f).bdd_mul
            ((Lp.convolutionUCB (J (Lp.leftTranslation μ 1 ℝ (s : G) u))
              (ψ s) : G →ᵇ ℝ).continuous.aestronglyMeasurable)
            (.of_forall fun z ↦
              (Lp.convolutionUCB (J (Lp.leftTranslation μ 1 ℝ (s : G) u))
                (ψ s) : G →ᵇ ℝ).norm_coe_le_norm z)
        · exact (L1.integrable_coeFn f).bdd_mul
            ((Lp.convolutionUCB (J u) (ψ s) : G →ᵇ ℝ).continuous.aestronglyMeasurable)
            (.of_forall fun z ↦ (Lp.convolutionUCB (J u) (ψ s) : G →ᵇ ℝ).norm_coe_le_norm z)
      simp_rw [hterm]
      rw [← integral_finsetSum]
      · refine integral_congr_ae (.of_forall fun z ↦ ?_)
        have hsum_apply : ((Ψ : UCB G) : G →ᵇ ℝ) z =
            ∑ s : S, ((Lp.convolutionUCB (J (Lp.leftTranslation μ 1 ℝ (s : G) u)) (ψ s) -
              Lp.convolutionUCB (J u) (ψ s) : UCB G) : G →ᵇ ℝ) z := by
          simp [Ψ]
        dsimp only
        rw [hsum_apply, Finset.sum_mul]
      · intro s _
        exact (L1.integrable_coeFn f).bdd_mul
          (((Lp.convolutionUCB (J (Lp.leftTranslation μ 1 ℝ (s : G) u)) (ψ s) -
            Lp.convolutionUCB (J u) (ψ s) : UCB G) : G →ᵇ ℝ).continuous.aestronglyMeasurable)
          (.of_forall fun z ↦
            ((Lp.convolutionUCB (J (Lp.leftTranslation μ 1 ℝ (s : G) u)) (ψ s) -
              Lp.convolutionUCB (J u) (ψ s) : UCB G) : G →ᵇ ℝ).norm_coe_le_norm z)
    have hΨ_ge : ∀ x : G, u₀ ≤ (Ψ : G →ᵇ ℝ) x := by
      intro x₀
      by_contra hlt; push Not at hlt
      let U : Set G := {z | (Ψ : G →ᵇ ℝ) z < u₀}
      have hU_mem : U ∈ 𝓝 x₀ :=
        ((Ψ : G →ᵇ ℝ).continuous.isOpen_preimage _ isOpen_Iio).mem_nhds hlt
      obtain ⟨f, hf0, hf1, -, hfU⟩ := exists_nonneg_integral_eq_one_norm_eq_one μ hU_mem
      have hfP : f ∈ P := ⟨hf0, hf1⟩
      have hu0_lt := hΛP (T f) (subset_closure (mem_image_of_mem T hfP))
      rw [hΛ_T f] at hu0_lt
      have hnonpos : ∫ z, ((Ψ : G →ᵇ ℝ) z - u₀) * f z ∂μ ≤ 0 := by
        refine integral_nonpos_of_ae ?_
        filter_upwards [(Lp.coeFn_nonneg f).2 hf0, hfU] with z hz0 hzU
        by_cases hzu : z ∈ U
        · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (le_of_lt hzu)) hz0
        · simp [hzU hzu]
      have hint1 : Integrable (fun z ↦ (Ψ : G →ᵇ ℝ) z * f z) μ :=
        (L1.integrable_coeFn f).bdd_mul (Ψ : G →ᵇ ℝ).continuous.aestronglyMeasurable
          (.of_forall fun z ↦ (Ψ : G →ᵇ ℝ).norm_coe_le_norm z)
      have hint2 : Integrable (fun z ↦ u₀ * f z) μ := (L1.integrable_coeFn f).const_mul u₀
      have hsub_eq : ∫ z, ((Ψ : G →ᵇ ℝ) z - u₀) * f z ∂μ =
          ∫ z, (Ψ : G →ᵇ ℝ) z * f z ∂μ - u₀ := by
        simp_rw [sub_mul]
        rw [integral_sub hint1 hint2, integral_const_mul, hf1, mul_one]
      linarith
    obtain ⟨m, hm⟩ := (amenable_iff G).1 ‹_›
    have hm_ge : u₀ ≤ m Ψ := m.le_apply_of_forall_le hΨ_ge
    have hm_zero : m Ψ = 0 := by
      simp only [Ψ, map_sum, map_sub]
      refine Finset.sum_eq_zero fun s _ ↦ sub_eq_zero.mpr ?_
      refine hm.apply_convolutionUCB_eq_of_integral_eq ?_ (ψ s)
      rw [Lp.integral_modularInversion, Lp.integral_modularInversion, Lp.integral_leftTranslation]
    linarith
  -- Step 3: pick `f ∈ P` with `‖T f‖ < ε / 4`, set `v := u ⋆ f`, then approximate by `C_c(G)`.
  obtain ⟨ξ, hξP, hξ_dist⟩ := Metric.mem_closure_iff.mp h0_mem_closure (ε / 4) (by linarith)
  obtain ⟨f, hfP, rfl⟩ := hξP
  let v : Lp ℝ 1 μ := Lp.convolutionL μ 1 ENNReal.one_ne_top u f
  have hv_nonneg : 0 ≤ v := Lp.convolutionL_nonneg hu_nonneg hfP.1
  have hv_int : ∫ x, v x ∂μ = 1 := by
    rw [Lp.integral_convolutionL, smul_eq_mul, hu_int, hfP.2, mul_one]
  have hv_norm_S : ∀ s ∈ S, ‖Lp.leftTranslation μ 1 ℝ s v - v‖ < ε / 4 := fun s hs ↦ by
    have hnorm_le : ‖T f ⟨s, hs⟩‖ ≤ ‖T f‖ := norm_le_pi_norm (T f) ⟨s, hs⟩
    have hT_lt : ‖T f‖ < ε / 4 := by simpa [dist_eq_norm] using hξ_dist
    have hs_eq : T f ⟨s, hs⟩ = Lp.leftTranslation μ 1 ℝ s v - v := by
      simp [T, v, Lp.leftTranslation_convolutionL]
    exact hs_eq ▸ hnorm_le.trans_lt hT_lt
  have hv_K : ∀ g ∈ K, ‖Lp.leftTranslation μ 1 ℝ g v - v‖ < ε / 2 := fun g hg ↦ by
    obtain ⟨s, hs0, v₀, hv₀, rfl⟩ := mem_iUnion₂.mp (hS0_cov hg)
    have hs : s ∈ S := hS0_fin.mem_toFinset.mpr hs0
    have h_v0 : ‖Lp.leftTranslation μ 1 ℝ v₀ v - v‖ < ε / 4 := by
      have : Lp.leftTranslation μ 1 ℝ v₀ v - v =
          Lp.convolutionL μ 1 ENNReal.one_ne_top (Lp.leftTranslation μ 1 ℝ v₀ u - u) f := by
        simp [v, Lp.leftTranslation_convolutionL, map_sub]
      rw [this]
      calc ‖Lp.convolutionL μ 1 ENNReal.one_ne_top (Lp.leftTranslation μ 1 ℝ v₀ u - u) f‖
          ≤ ‖Lp.leftTranslation μ 1 ℝ v₀ u - u‖ * ‖f‖ := Lp.norm_convolutionL_apply_le _ _
        _ = ‖Lp.leftTranslation μ 1 ℝ v₀ u - u‖ * 1 := by
            rw [L1.norm_eq_integral_of_nonneg hfP.1, hfP.2]
        _ < ε / 4 := by rw [mul_one]; exact hV_sub hv₀
    calc ‖Lp.leftTranslation μ 1 ℝ (v₀ * s) v - v‖
        = ‖Lp.leftTranslation μ 1 ℝ v₀ (Lp.leftTranslation μ 1 ℝ s v - v) +
            (Lp.leftTranslation μ 1 ℝ v₀ v - v)‖ := by simp [map_sub, map_mul]
      _ ≤ ‖Lp.leftTranslation μ 1 ℝ v₀ (Lp.leftTranslation μ 1 ℝ s v - v)‖ +
            ‖Lp.leftTranslation μ 1 ℝ v₀ v - v‖ := norm_add_le _ _
      _ = ‖Lp.leftTranslation μ 1 ℝ s v - v‖ + ‖Lp.leftTranslation μ 1 ℝ v₀ v - v‖ := by
          rw [LinearIsometryEquiv.norm_map]
      _ < ε / 4 + ε / 4 := add_lt_add (hv_norm_S s hs) h_v0
      _ = ε / 2 := by ring
  -- Step 4: approximate `v` by a nonnegative compactly supported continuous function `h`
  -- of integral 1.
  let δ := ε / 16
  have hD := Lp.dense_setOf_continuous_hasCompactSupport (E := ℝ) (μ := μ) ENNReal.one_ne_top
  obtain ⟨uh, huh_mem, huh_dist⟩ := Metric.mem_closure_iff.mp
    (hD.closure_eq ▸ mem_univ v) (min δ (1 / 4)) (lt_min (by positivity) (by norm_num))
  obtain ⟨h₀, hh₀c, hh₀s, huh_ae⟩ := huh_mem
  have hh₀i := hh₀c.integrable_of_hasCompactSupport (μ := μ) hh₀s
  have huh_eq : uh = hh₀i.toL1 h₀ := Lp.ext (huh_ae.trans hh₀i.coeFn_toL1.symm)
  subst huh_eq
  let h₁ : G → ℝ := fun x ↦ max (h₀ x) 0
  have hh₁c : Continuous h₁ := hh₀c.max continuous_const
  have hh₁s : HasCompactSupport h₁ :=
    HasCompactSupport.of_support_subset_isCompact hh₀s fun x hx ↦
      subset_tsupport _ (fun h0 ↦ hx (by simp [h₁, h0]))
  have hh₁i := hh₁c.integrable_of_hasCompactSupport (μ := μ) hh₁s
  have hh₁_dist : ‖hh₁i.toL1 h₁ - v‖ < min δ (1 / 4) := by
    refine lt_of_le_of_lt ?_ (by simpa [dist_comm, dist_eq_norm] using huh_dist)
    rw [L1.norm_eq_integral_norm, L1.norm_eq_integral_norm]
    refine integral_mono_ae ?_ (L1.integrable_coeFn _).norm ?_
    · exact (L1.integrable_coeFn _).norm
    · filter_upwards [Lp.coeFn_sub (hh₁i.toL1 h₁) v, Lp.coeFn_sub (hh₀i.toL1 h₀) v,
        hh₁i.coeFn_toL1, hh₀i.coeFn_toL1, (Lp.coeFn_nonneg v).2 hv_nonneg]
        with x hx1 hx2 hx3 hx4 hxv
      rw [hx1, hx2, Pi.sub_apply, Pi.sub_apply, hx3, hx4, Real.norm_eq_abs, Real.norm_eq_abs]
      dsimp only [h₁]
      rcases le_total 0 (h₀ x) with h0 | h0
      · rw [max_eq_left h0]
      · rw [max_eq_right h0, zero_sub, abs_neg, abs_of_nonneg hxv]
        linarith [neg_abs_le (h₀ x - v x), abs_nonneg (h₀ x - v x),
          le_abs_self (v x - h₀ x), abs_sub_comm (h₀ x) (v x)]
  have hh₁_int_pos : 0 < ∫ x, h₁ x ∂μ := by
    have hdiff : |∫ x, h₁ x ∂μ - 1| ≤ ‖hh₁i.toL1 h₁ - v‖ := by
      rw [← hv_int, ← integral_congr_ae hh₁i.coeFn_toL1, ← integral_sub
        (L1.integrable_coeFn (hh₁i.toL1 h₁)) (L1.integrable_coeFn v), ← Real.norm_eq_abs]
      refine (norm_integral_le_integral_norm _).trans_eq ?_
      rw [L1.norm_eq_integral_norm]
      refine integral_congr_ae ((Lp.coeFn_sub (hh₁i.toL1 h₁) v).symm.mono fun x hx ↦ ?_)
      dsimp only; rw [← hx, Pi.sub_apply]
    have hlt : |∫ x, h₁ x ∂μ - 1| < 1 / 4 := hdiff.trans_lt (lt_min_iff.mp hh₁_dist).2
    linarith [(abs_lt.mp hlt).1]
  let c : ℝ := (∫ x, h₁ x ∂μ)⁻¹
  have hc_pos : 0 < c := inv_pos.mpr hh₁_int_pos
  let h : G → ℝ := fun x ↦ c * h₁ x
  have hhc : Continuous h := continuous_const.mul hh₁c
  have hhs : HasCompactSupport h := hh₁s.comp_left (mul_zero c)
  have hhi := hhc.integrable_of_hasCompactSupport (μ := μ) hhs
  have hh_int : ∫ x, h x ∂μ = 1 := by
    simp [h, integral_const_mul, c, inv_mul_cancel₀ hh₁_int_pos.ne']
  have hh_v_dist : ‖hhi.toL1 h - v‖ < ε / 4 := by
    have hnorm_h1 : ‖hh₁i.toL1 h₁‖ = ∫ x, h₁ x ∂μ := by
      rw [L1.norm_eq_integral_of_nonneg]
      · exact integral_congr_ae hh₁i.coeFn_toL1
      · rw [← Lp.coeFn_nonneg (hh₁i.toL1 h₁)]
        filter_upwards [hh₁i.coeFn_toL1] with x hx; exact hx ▸ le_max_right _ _
    have hscale : hhi.toL1 h - hh₁i.toL1 h₁ = (c - 1) • hh₁i.toL1 h₁ := by
      refine Lp.ext ?_
      filter_upwards [Lp.coeFn_sub (hhi.toL1 h) (hh₁i.toL1 h₁),
        Lp.coeFn_smul (c - 1) (hh₁i.toL1 h₁), hhi.coeFn_toL1, hh₁i.coeFn_toL1]
        with x h1 h2 h3 h4
      rw [h1, Pi.sub_apply, h2, Pi.smul_apply, smul_eq_mul, h3, h4, sub_mul, one_mul]
    have hnorm_scale : ‖hhi.toL1 h - hh₁i.toL1 h₁‖ = |1 - ∫ x, h₁ x ∂μ| := by
      rw [hscale, norm_smul, Real.norm_eq_abs, hnorm_h1]
      have hcalc : |c - 1| * |∫ x, h₁ x ∂μ| = |1 - ∫ x, h₁ x ∂μ| := by
        rw [← abs_mul, sub_mul]
        dsimp only [c]
        rw [inv_mul_cancel₀ hh₁_int_pos.ne', one_mul, abs_sub_comm]
      rwa [abs_of_pos hh₁_int_pos] at hcalc
    have hdiff_le : |1 - ∫ x, h₁ x ∂μ| ≤ ‖hh₁i.toL1 h₁ - v‖ := by
      rw [← hv_int, ← integral_congr_ae hh₁i.coeFn_toL1, ← integral_sub
        (L1.integrable_coeFn v) (L1.integrable_coeFn (hh₁i.toL1 h₁)), ← Real.norm_eq_abs]
      refine (norm_integral_le_integral_norm _).trans_eq ?_
      rw [norm_sub_rev, L1.norm_eq_integral_norm]
      refine integral_congr_ae ((Lp.coeFn_sub v (hh₁i.toL1 h₁)).symm.mono fun x hx ↦ ?_)
      dsimp only; rw [← hx, Pi.sub_apply, norm_sub_rev]
    calc ‖hhi.toL1 h - v‖
        ≤ ‖hhi.toL1 h - hh₁i.toL1 h₁‖ + ‖hh₁i.toL1 h₁ - v‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ 2 * ‖hh₁i.toL1 h₁ - v‖ := by linarith [hnorm_scale, hdiff_le]
      _ < 2 * δ := by linarith [(lt_min_iff.mp hh₁_dist).1]
      _ < ε / 4 := by dsimp [δ]; linarith
  refine ⟨h, hhc, hhs, fun x ↦ mul_nonneg hc_pos.le (le_max_right _ _), hh_int, fun g hg ↦ ?_⟩
  have hnorm_eq :
      ∫ x, |h (g⁻¹ * x) - h x| ∂μ = ‖Lp.leftTranslation μ 1 ℝ g (hhi.toL1 h) - hhi.toL1 h‖ := by
    rw [L1.norm_eq_integral_norm]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (Lp.leftTranslation μ 1 ℝ g (hhi.toL1 h)) (hhi.toL1 h),
      Lp.coeFn_leftTranslation (𝕜 := ℝ) g (hhi.toL1 h),
      (measurePreserving_mul_left μ g⁻¹).quasiMeasurePreserving.ae hhi.coeFn_toL1,
      hhi.coeFn_toL1] with x h1 h2 h3 h4
    rw [h1, Pi.sub_apply, h2, h3, h4, Real.norm_eq_abs]
  rw [hnorm_eq]
  calc ‖Lp.leftTranslation μ 1 ℝ g (hhi.toL1 h) - hhi.toL1 h‖
      ≤ ‖Lp.leftTranslation μ 1 ℝ g (hhi.toL1 h - v)‖ +
          ‖Lp.leftTranslation μ 1 ℝ g v - v‖ + ‖v - hhi.toL1 h‖ := by
        have htri : Lp.leftTranslation μ 1 ℝ g (hhi.toL1 h) - hhi.toL1 h =
            Lp.leftTranslation μ 1 ℝ g (hhi.toL1 h - v) +
              (Lp.leftTranslation μ 1 ℝ g v - v) + (v - hhi.toL1 h) := by
          simp [map_sub]
        rw [htri]
        exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ = ‖hhi.toL1 h - v‖ + ‖Lp.leftTranslation μ 1 ℝ g v - v‖ + ‖hhi.toL1 h - v‖ := by
        rw [LinearIsometryEquiv.norm_map, norm_sub_rev]
    _ < ε / 4 + ε / 2 + ε / 4 := add_lt_add (add_lt_add hh_v_dist (hv_K g hg)) hh_v_dist
    _ = ε := by ring

/-- **Two-sided compact Reiter condition**: on a locally compact Hausdorff amenable group with a
regular bi-invariant Haar measure `μ`, every compact set `K` admits a nonnegative `h ∈ C_c(G)` of
unit integral that is simultaneously `ε`-almost invariant in `L¹(μ)` under both left and right
translations by `g ∈ K`. -/
theorem exists_compact_two_sided_reiter_of_amenable [μ.IsMulRightInvariant] {K : Set G}
    (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∃ h : G → ℝ, Continuous h ∧ HasCompactSupport h ∧ (∀ x, 0 ≤ h x) ∧
      (∫ x, h x ∂μ = 1) ∧
      (∀ g ∈ K, ∫ x, |h (g⁻¹ * x) - h x| ∂μ < ε) ∧
      (∀ g ∈ K, ∫ x, |h (x * g⁻¹) - h x| ∂μ < ε) := by
  obtain ⟨f, hfc, hfs, hf0, hf1, hfK⟩ :=
    exists_compact_reiter_of_amenable (μ := μ) (hK.union hK.inv) hε
  have hmod : ∀ g : G, Measure.modularCharacter g = 1 := fun g ↦ by
    apply NNReal.coe_injective
    rw [modularCharacter_eq_integral_div hfc hfs (by rw [hf1]; exact one_ne_zero) g,
      integral_mul_right_eq_self, hf1, div_one, NNReal.coe_one]
  have hint_inv : ∀ (ψ : G → ℝ), ∫ x, ψ x⁻¹ ∂μ = ∫ x, ψ x ∂μ := fun ψ ↦ by
    rw [integral_inv_eq_integral_modularCharacter_smul_of_regular]
    simp [hmod]
  let h : G → ℝ := fun x ↦ ∫ y, f y * f (x⁻¹ * y) ∂μ
  have hhc : Continuous h := by
    refine continuousOn_univ.mp <| continuousOn_integral_of_compact_support hfs ?_
      fun x y _ hy ↦ ?_
    · exact ((hfc.comp continuous_snd).mul
        (hfc.comp (continuous_fst.inv.mul continuous_snd))).continuousOn
    · rw [image_eq_zero_of_notMem_tsupport hy, zero_mul]
  have hhs : HasCompactSupport h := by
    refine HasCompactSupport.of_support_subset_isCompact (hfs.mul hfs.inv) fun x hx ↦ ?_
    by_contra hx_not
    apply hx
    refine integral_eq_zero_of_ae (.of_forall fun y ↦ ?_)
    change f y * f (x⁻¹ * y) = 0
    by_cases hy : y ∈ tsupport f
    · have hxy : x⁻¹ * y ∉ tsupport f := fun hmem ↦
        hx_not (Set.mem_mul.mpr ⟨y, hy, (x⁻¹ * y)⁻¹, Set.mem_inv.mpr (by simpa using hmem),
          by simp⟩)
      rw [image_eq_zero_of_notMem_tsupport hxy, mul_zero]
    · rw [image_eq_zero_of_notMem_tsupport hy, zero_mul]
  have hh0 : ∀ x, 0 ≤ h x := fun x ↦ integral_nonneg fun y ↦ mul_nonneg (hf0 y) (hf0 _)
  have hinner_int : ∀ z : G, ∫ x, f (x⁻¹ * z) ∂μ = 1 := fun z ↦ by
    rw [← integral_mul_left_eq_self (fun x ↦ f (x⁻¹ * z)) z]
    have hinv : (fun x ↦ f ((z * x)⁻¹ * z)) = fun x ↦ f x⁻¹ := by
      ext x; simp [mul_assoc]
    rw [hinv, hint_inv f, hf1]
  have hh1 : ∫ x, h x ∂μ = 1 := by
    have hFc : Continuous fun p : G × G ↦ f p.2 * f (p.1⁻¹ * p.2) :=
      (hfc.comp continuous_snd).mul (hfc.comp (continuous_fst.inv.mul continuous_snd))
    have hFs : HasCompactSupport fun p : G × G ↦ f p.2 * f (p.1⁻¹ * p.2) :=
      HasCompactSupport.of_support_subset_isCompact ((hfs.mul hfs.inv).prod hfs) fun ⟨x, y⟩ hxy ↦ by
        have hxy' : f y * f (x⁻¹ * y) ≠ 0 := hxy
        exact ⟨Set.mem_mul.mpr ⟨y, subset_tsupport _ (left_ne_zero_of_mul hxy'), (x⁻¹ * y)⁻¹,
          Set.mem_inv.mpr (by simpa using subset_tsupport _ (right_ne_zero_of_mul hxy')), by simp⟩,
          subset_tsupport _ (left_ne_zero_of_mul hxy')⟩
    rw [integral_integral_swap_of_hasCompactSupport (μ := μ) (ν := μ) hFc hFs]
    simp_rw [integral_const_mul, hinner_int, mul_one, hf1]
  have hleft : ∀ g ∈ K, ∫ x, |h (g⁻¹ * x) - h x| ∂μ < ε := fun g hg ↦ by
    have hshift : ∀ x, h (g⁻¹ * x) - h x = ∫ z, (f (g⁻¹ * z) - f z) * f (x⁻¹ * z) ∂μ := fun x ↦ by
      have heq : h (g⁻¹ * x) = ∫ z, f (g⁻¹ * z) * f (x⁻¹ * z) ∂μ := by
        dsimp only [h]
        rw [← integral_mul_left_eq_self (fun y ↦ f y * f ((g⁻¹ * x)⁻¹ * y)) g⁻¹]
        refine integral_congr_ae (.of_forall fun z ↦ ?_)
        simp [mul_assoc]
      have hi1 : Integrable (fun z ↦ f (g⁻¹ * z) * f (x⁻¹ * z)) μ :=
        ((hfc.comp (continuous_const.mul continuous_id)).mul
          (hfc.comp (continuous_const.mul continuous_id))).integrable_of_hasCompactSupport
          (HasCompactSupport.of_support_subset_isCompact (hfs.smul g) fun z hz ↦ by
            have hz' : f (g⁻¹ * z) * f (x⁻¹ * z) ≠ 0 := hz
            exact Set.mem_smul_set.mpr ⟨g⁻¹ * z, subset_tsupport f (left_ne_zero_of_mul hz'),
              by simp⟩)
      have hi2 : Integrable (fun z ↦ f z * f (x⁻¹ * z)) μ :=
        (hfc.mul (hfc.comp (continuous_const.mul continuous_id))).integrable_of_hasCompactSupport
          (HasCompactSupport.of_support_subset_isCompact hfs fun z hz ↦
            subset_tsupport _ (left_ne_zero_of_mul (by simpa using hz)))
      rw [heq, ← integral_sub hi1 hi2]
      simp_rw [sub_mul]
    have hKc : IsCompact ((g • tsupport f) ∪ tsupport f) := (hfs.smul g).union hfs
    have hFc : Continuous fun p : G × G ↦ |f (g⁻¹ * p.2) - f p.2| * f (p.1⁻¹ * p.2) :=
      (((hfc.comp (continuous_const.mul continuous_snd)).sub
        (hfc.comp continuous_snd)).abs).mul (hfc.comp (continuous_fst.inv.mul continuous_snd))
    have hFs : HasCompactSupport
        fun p : G × G ↦ |f (g⁻¹ * p.2) - f p.2| * f (p.1⁻¹ * p.2) :=
      HasCompactSupport.of_support_subset_isCompact ((hKc.mul hfs.inv).prod hKc)
        fun ⟨x, z⟩ hxz ↦ by
        have hxz' : |f (g⁻¹ * z) - f z| * f (x⁻¹ * z) ≠ 0 := hxz
        have hz_ne : f (g⁻¹ * z) - f z ≠ 0 := fun h0 ↦
          left_ne_zero_of_mul hxz' (by simp [h0])
        have hz : z ∈ (g • tsupport f) ∪ tsupport f := by
          by_cases h1 : g⁻¹ * z ∈ tsupport f
          · exact Or.inl (Set.mem_smul_set.mpr ⟨g⁻¹ * z, h1, by simp⟩)
          · by_cases h2 : z ∈ tsupport f
            · exact Or.inr h2
            · exact (hz_ne (by
                rw [image_eq_zero_of_notMem_tsupport h1, image_eq_zero_of_notMem_tsupport h2,
                  sub_zero])).elim
        exact ⟨Set.mem_mul.mpr ⟨z, hz, (x⁻¹ * z)⁻¹,
          Set.mem_inv.mpr (by simpa using subset_tsupport _ (right_ne_zero_of_mul hxz')),
          by simp⟩, hz⟩
    have hint_cont : Continuous fun x ↦ ∫ z, |f (g⁻¹ * z) - f z| * f (x⁻¹ * z) ∂μ := by
      refine continuousOn_univ.mp <| continuousOn_integral_of_compact_support hKc ?_
        fun x z _ hz ↦ ?_
      · exact ((((hfc.comp (continuous_const.mul continuous_snd)).sub
          (hfc.comp continuous_snd)).abs).mul
          (hfc.comp (continuous_fst.inv.mul continuous_snd))).continuousOn
      · have h1 : g⁻¹ * z ∉ tsupport f := fun hmem ↦
          hz (Or.inl (Set.mem_smul_set.mpr ⟨g⁻¹ * z, hmem, by simp⟩))
        have h2 : z ∉ tsupport f := fun hmem ↦ hz (Or.inr hmem)
        rw [image_eq_zero_of_notMem_tsupport h1, image_eq_zero_of_notMem_tsupport h2,
          sub_zero, abs_zero, zero_mul]
    have hint_dom : Integrable (fun x ↦ ∫ z, |f (g⁻¹ * z) - f z| * f (x⁻¹ * z) ∂μ) μ :=
      hint_cont.integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact (hKc.mul hfs.inv) fun x hx ↦ by
          by_contra hx_not
          apply hx
          refine integral_eq_zero_of_ae (.of_forall fun z ↦ ?_)
          change |f (g⁻¹ * z) - f z| * f (x⁻¹ * z) = 0
          by_cases hz : z ∈ (g • tsupport f) ∪ tsupport f
          · have hxz : x⁻¹ * z ∉ tsupport f := fun hmem ↦
              hx_not (Set.mem_mul.mpr ⟨z, hz, (x⁻¹ * z)⁻¹,
                Set.mem_inv.mpr (by simpa using hmem), by simp⟩)
            rw [image_eq_zero_of_notMem_tsupport hxz, mul_zero]
          · have h1 : g⁻¹ * z ∉ tsupport f := fun hmem ↦
              hz (Or.inl (Set.mem_smul_set.mpr ⟨g⁻¹ * z, hmem, by simp⟩))
            have h2 : z ∉ tsupport f := fun hmem ↦ hz (Or.inr hmem)
            rw [image_eq_zero_of_notMem_tsupport h1, image_eq_zero_of_notMem_tsupport h2,
              sub_zero, abs_zero, zero_mul])
    calc ∫ x, |h (g⁻¹ * x) - h x| ∂μ
        ≤ ∫ x, ∫ z, |f (g⁻¹ * z) - f z| * f (x⁻¹ * z) ∂μ ∂μ := by
          refine integral_mono_of_nonneg (.of_forall fun _ ↦ abs_nonneg _) hint_dom
            (.of_forall fun x ↦ ?_)
          dsimp only; rw [hshift x, ← Real.norm_eq_abs]
          refine (norm_integral_le_integral_norm _).trans_eq
            (integral_congr_ae (.of_forall fun z ↦ ?_))
          dsimp only; rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hf0 _)]
      _ = ∫ z, ∫ x, |f (g⁻¹ * z) - f z| * f (x⁻¹ * z) ∂μ ∂μ :=
          integral_integral_swap_of_hasCompactSupport (μ := μ) (ν := μ) hFc hFs
      _ = ∫ z, |f (g⁻¹ * z) - f z| ∂μ := by
          refine integral_congr_ae (.of_forall fun z ↦ ?_)
          dsimp only; rw [integral_const_mul, hinner_int, mul_one]
      _ < ε := hfK g (Or.inl hg)
  have hright : ∀ g ∈ K, ∫ x, |h (x * g⁻¹) - h x| ∂μ < ε := fun g hg ↦ by
    have hshift : ∀ x, h (x * g⁻¹) - h x =
        ∫ y, f y * (f ((g⁻¹)⁻¹ * (x⁻¹ * y)) - f (x⁻¹ * y)) ∂μ := fun x ↦ by
      have heq : h (x * g⁻¹) = ∫ y, f y * f ((g⁻¹)⁻¹ * (x⁻¹ * y)) ∂μ := by
        dsimp only [h]; refine integral_congr_ae (.of_forall fun y ↦ ?_)
        simp [mul_inv_rev, mul_assoc]
      have hi1 : Integrable (fun y ↦ f y * f ((g⁻¹)⁻¹ * (x⁻¹ * y))) μ :=
        (hfc.mul (hfc.comp
          (continuous_const.mul (continuous_const.mul
            continuous_id)))).integrable_of_hasCompactSupport
          (HasCompactSupport.of_support_subset_isCompact hfs fun y hy ↦
            subset_tsupport _ (left_ne_zero_of_mul (by simpa using hy)))
      have hi2 : Integrable (fun y ↦ f y * f (x⁻¹ * y)) μ :=
        (hfc.mul (hfc.comp (continuous_const.mul continuous_id))).integrable_of_hasCompactSupport
          (HasCompactSupport.of_support_subset_isCompact hfs fun y hy ↦
            subset_tsupport _ (left_ne_zero_of_mul (by simpa using hy)))
      rw [heq, ← integral_sub hi1 hi2]
      simp_rw [mul_sub]
    have hFc : Continuous
        fun p : G × G ↦ f p.2 * |f ((g⁻¹)⁻¹ * (p.1⁻¹ * p.2)) - f (p.1⁻¹ * p.2)| :=
      (hfc.comp continuous_snd).mul
        (((hfc.comp (continuous_const.mul (continuous_fst.inv.mul continuous_snd))).sub
          (hfc.comp (continuous_fst.inv.mul continuous_snd))).abs)
    have hKc : IsCompact ((g⁻¹ • tsupport f) ∪ tsupport f) := (hfs.smul g⁻¹).union hfs
    have hFs : HasCompactSupport
        fun p : G × G ↦ f p.2 * |f ((g⁻¹)⁻¹ * (p.1⁻¹ * p.2)) - f (p.1⁻¹ * p.2)| :=
      HasCompactSupport.of_support_subset_isCompact ((hfs.mul hKc.inv).prod hfs)
        fun ⟨x, y⟩ hxy ↦ by
        have hxy' : f y * |f ((g⁻¹)⁻¹ * (x⁻¹ * y)) - f (x⁻¹ * y)| ≠ 0 := hxy
        have hy : y ∈ tsupport f := subset_tsupport _ (left_ne_zero_of_mul hxy')
        have hdiff_ne : f ((g⁻¹)⁻¹ * (x⁻¹ * y)) - f (x⁻¹ * y) ≠ 0 := fun h0 ↦
          right_ne_zero_of_mul hxy' (by rw [h0, abs_zero])
        have hxy_mem : x⁻¹ * y ∈ (g⁻¹ • tsupport f) ∪ tsupport f := by
          by_cases h1 : (g⁻¹)⁻¹ * (x⁻¹ * y) ∈ tsupport f
          · exact Or.inl (Set.mem_smul_set.mpr ⟨(g⁻¹)⁻¹ * (x⁻¹ * y), h1, by simp⟩)
          · by_cases h2 : x⁻¹ * y ∈ tsupport f
            · exact Or.inr h2
            · exact (hdiff_ne (by
                rw [image_eq_zero_of_notMem_tsupport h1, image_eq_zero_of_notMem_tsupport h2,
                  sub_zero])).elim
        exact ⟨Set.mem_mul.mpr ⟨y, hy, (x⁻¹ * y)⁻¹,
          Set.mem_inv.mpr (by simpa using hxy_mem), by simp⟩, hy⟩
    have hint_cont :
        Continuous fun x ↦ ∫ y, f y * |f ((g⁻¹)⁻¹ * (x⁻¹ * y)) - f (x⁻¹ * y)| ∂μ := by
      refine continuousOn_univ.mp <| continuousOn_integral_of_compact_support hfs ?_
        fun x y _ hy ↦ ?_
      · exact ((hfc.comp continuous_snd).mul
          (((hfc.comp (continuous_const.mul (continuous_fst.inv.mul continuous_snd))).sub
            (hfc.comp (continuous_fst.inv.mul continuous_snd))).abs)).continuousOn
      · rw [image_eq_zero_of_notMem_tsupport hy, zero_mul]
    have hint_dom :
        Integrable (fun x ↦ ∫ y, f y * |f ((g⁻¹)⁻¹ * (x⁻¹ * y)) - f (x⁻¹ * y)| ∂μ) μ :=
      hint_cont.integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact (hfs.mul hKc.inv) fun x hx ↦ by
          by_contra hx_not
          apply hx
          refine integral_eq_zero_of_ae (.of_forall fun y ↦ ?_)
          change f y * |f ((g⁻¹)⁻¹ * (x⁻¹ * y)) - f (x⁻¹ * y)| = 0
          by_cases hy : y ∈ tsupport f
          · have h1 : (g⁻¹)⁻¹ * (x⁻¹ * y) ∉ tsupport f := fun hmem ↦
              hx_not (Set.mem_mul.mpr ⟨y, hy, (x⁻¹ * y)⁻¹,
                Set.mem_inv.mpr (by
                  simpa using Or.inl (Set.mem_smul_set.mpr
                    ⟨(g⁻¹)⁻¹ * (x⁻¹ * y), hmem, by simp⟩)), by simp⟩)
            have h2 : x⁻¹ * y ∉ tsupport f := fun hmem ↦
              hx_not (Set.mem_mul.mpr ⟨y, hy, (x⁻¹ * y)⁻¹,
                Set.mem_inv.mpr (by simpa using Or.inr (by exact hmem)), by simp⟩)
            rw [image_eq_zero_of_notMem_tsupport h1, image_eq_zero_of_notMem_tsupport h2,
              sub_zero, abs_zero, mul_zero]
          · rw [image_eq_zero_of_notMem_tsupport hy, zero_mul])
    have hinner_right : ∀ y : G,
        ∫ x, |f ((g⁻¹)⁻¹ * (x⁻¹ * y)) - f (x⁻¹ * y)| ∂μ =
          ∫ z, |f ((g⁻¹)⁻¹ * z) - f z| ∂μ := fun y ↦ by
      rw [← integral_mul_left_eq_self (fun x ↦ |f ((g⁻¹)⁻¹ * (x⁻¹ * y)) - f (x⁻¹ * y)|) y]
      have hinv : (fun x ↦ |f ((g⁻¹)⁻¹ * ((y * x)⁻¹ * y)) - f ((y * x)⁻¹ * y)|) =
          fun x ↦ |f ((g⁻¹)⁻¹ * x⁻¹) - f x⁻¹| := by
        ext x; simp [mul_assoc]
      rw [hinv, hint_inv (fun z ↦ |f ((g⁻¹)⁻¹ * z) - f z|)]
    calc ∫ x, |h (x * g⁻¹) - h x| ∂μ
        ≤ ∫ x, ∫ y, f y * |f ((g⁻¹)⁻¹ * (x⁻¹ * y)) - f (x⁻¹ * y)| ∂μ ∂μ := by
          refine integral_mono_of_nonneg (.of_forall fun _ ↦ abs_nonneg _) hint_dom
            (.of_forall fun x ↦ ?_)
          dsimp only; rw [hshift x, ← Real.norm_eq_abs]
          refine (norm_integral_le_integral_norm _).trans_eq
            (integral_congr_ae (.of_forall fun y ↦ ?_))
          dsimp only; rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hf0 y)]
      _ = ∫ y, ∫ x, f y * |f ((g⁻¹)⁻¹ * (x⁻¹ * y)) - f (x⁻¹ * y)| ∂μ ∂μ :=
          integral_integral_swap_of_hasCompactSupport (μ := μ) (ν := μ) hFc hFs
      _ = ∫ y, f y * ∫ z, |f ((g⁻¹)⁻¹ * z) - f z| ∂μ ∂μ := by
          refine integral_congr_ae (.of_forall fun y ↦ ?_)
          dsimp only; rw [integral_const_mul, hinner_right y]
      _ = ∫ z, |f ((g⁻¹)⁻¹ * z) - f z| ∂μ := by
          rw [integral_mul_const, hf1, one_mul]
      _ < ε := hfK g⁻¹ (Or.inr (Set.mem_inv.mpr (by simpa using hg)))
  exact ⟨h, hhc, hhs, hh0, hh1, hleft, hright⟩

end CompactReiter

end MeasureTheory
