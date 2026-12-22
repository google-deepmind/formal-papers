module

public import PaperLib.Analysis.CoronaCauchyBeltrami.BeurlingNorm
public import PaperLib.Analysis.CoronaCauchyBeltrami.WirtingerCalculus

import Mathlib.Topology.UniformSpace.HeineCantor
import TauCeti.Analysis.Complex.Pompeiu.Holder.Higher
import TauCeti.Analysis.Sobolev.DifferenceQuotient
import TauCeti.Analysis.Sobolev.W1p.HolderEmbedding
import TauCeti.Analysis.Sobolev.WeakDeriv.Coordinates

/-!
# `W^{1,p}` Regularity and Global `C¹` Solutions for Smooth Compactly Supported Beltrami Data

For a compactly supported `C¹` Beltrami coefficient `μ : ℂ → ℂ` with `‖μ z‖ ≤ k` and
`p ∈ (2, ∞)` satisfying `k * ‖B‖_{Lᵖ} < 1`, this module establishes `W^{1,p}` regularity of the
`Lᵖ` Beltrami source `h = (I - μ B)⁻¹ μ` via difference quotients, extracts its global Morrey
Hölder representative `h*`, and proves that `f z = z + T h* z` is a global `C¹` solution of
`∂_{\bar z} f = μ ∂_z f` holomorphic off `closedBall 0 R` with `T h* z → 0` at infinity.

## Main results

- `Complex.exists_smoothCompactBeltrami_contDiff`: constructs the `Lᵖ` source `hLp`, its
  continuous compactly supported Morrey representative `h`, and proves global `C¹` regularity and
  the pointwise Beltrami equation for `z ↦ z + T h z`.
-/

public section

namespace Complex

noncomputable section

open MeasureTheory Metric Set Filter Topology TopologicalSpace Bornology
open scoped ENNReal NNReal ComplexConjugate Distributions

/-- Strong `Lᵖ` convergence of difference quotients yields a weak directional derivative on `ℂ`. -/
private theorem hasWeakLineDerivOn_of_tendsto_differenceQuotient_lp
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hptop : p ≠ ⊤)
    {u g : Lp ℂ p (volume : Measure ℂ)} {v : ℂ}
    (htend : Tendsto (fun t : ℝ ↦ t⁻¹ • ((volume : Measure ℂ).translateLp p (t • v) u - u))
      (𝓝[≠] (0 : ℝ)) (𝓝 g)) :
    TauCeti.HasWeakLineDerivOn (volume : Measure ℂ) ⊤ u g v := by
  have hu_loc : LocallyIntegrableOn (u : ℂ → ℂ) (⊤ : Opens ℂ) volume :=
    (Lp.memLp u).locallyIntegrable Fact.out |>.locallyIntegrableOn _
  have hg_loc : LocallyIntegrableOn (g : ℂ → ℂ) (⊤ : Opens ℂ) volume :=
    (Lp.memLp g).locallyIntegrable Fact.out |>.locallyIntegrableOn _
  refine TauCeti.hasWeakLineDerivOn_of_forall_strongDual hu_loc hg_loc fun ℓ ↦ ?_
  let uR : Lp ℝ p (volume : Measure ℂ) := ℓ.compLpL p volume u
  let gR : Lp ℝ p (volume : Measure ℂ) := ℓ.compLpL p volume g
  have huR_ae : (uR : ℂ → ℝ) =ᵐ[volume] fun x ↦ ℓ (u x) := ℓ.coeFn_compLpL u
  have hgR_ae : (gR : ℂ → ℝ) =ᵐ[volume] fun x ↦ ℓ (g x) := ℓ.coeFn_compLpL g
  have hweak_R : TauCeti.HasWeakLineDerivOn (volume : Measure ℂ) ⊤ uR gR v := by
    have huR_loc : LocallyIntegrableOn (uR : ℂ → ℝ) (⊤ : Opens ℂ) volume :=
      (Lp.memLp uR).locallyIntegrable Fact.out |>.locallyIntegrableOn _
    have hgR_loc : LocallyIntegrableOn (gR : ℂ → ℝ) (⊤ : Opens ℂ) volume :=
      (Lp.memLp gR).locallyIntegrable Fact.out |>.locallyIntegrableOn _
    rw [TauCeti.hasWeakLineDerivOn_iff_testFunction]
    refine ⟨inferInstance, huR_loc, hgR_loc, fun φ ↦ ?_⟩
    have hlim1 :=
      TauCeti.integral_inv_mul_sub_mul_tendsto_neg_integral_lineDeriv_mul huR_loc φ v
    have htend_R : Tendsto
        (fun t : ℝ ↦ t⁻¹ • ((volume : Measure ℂ).translateLp p (t • v) uR - uR))
        (𝓝[≠] (0 : ℝ)) (𝓝 gR) := by
      have hcomp := ((ℓ.compLpL p (volume : Measure ℂ)).continuous.tendsto g).comp htend
      refine hcomp.congr fun t ↦ ?_
      change (ℓ.compLpL p volume)
        (t⁻¹ • ((volume : Measure ℂ).translateLp p (t • v) u - u)) = _
      rw [map_smul, map_sub, ContinuousLinearMap.compLpL_translateLp]
    obtain ⟨M, hM⟩ := φ.hasCompactSupport.isCompact.isBounded.subset_ball (0 : ℂ)
    obtain ⟨Cφ, hCφ⟩ := φ.continuous.bounded_above_of_compact_support φ.hasCompactSupport
    have hCφ_nn : 0 ≤ Cφ := le_trans (norm_nonneg (φ 0)) (hCφ 0)
    have hlim2 : Tendsto
        (fun t : ℝ ↦ ∫ x, t⁻¹ * (uR (x + t • v) - uR x) * (φ : ℂ → ℝ) x ∂volume)
        (𝓝[≠] (0 : ℝ)) (𝓝 (∫ x, (φ : ℂ → ℝ) x • gR x ∂volume)) := by
      have hvol_fin : volume (ball (0 : ℂ) M) < ⊤ := measure_ball_lt_top
      have hp1_real : (1 : ℝ) ≤ p.toReal := by
        simpa using ENNReal.toReal_mono hptop hp1.le
      have hfactor_ne : volume (ball (0 : ℂ) M) ^ (1 - 1 / p.toReal) ≠ ⊤ :=
        ENNReal.rpow_ne_top_of_nonneg
          (sub_nonneg.2 (div_le_one_of_le₀ hp1_real ENNReal.toReal_nonneg)) hvol_fin.ne
      let K : ℝ := Cφ * (volume (ball (0 : ℂ) M) ^ (1 - 1 / p.toReal)).toReal
      have hK_nn : 0 ≤ K := mul_nonneg hCφ_nn ENNReal.toReal_nonneg
      rw [Metric.tendsto_nhds]
      intro ε hε
      have hnorm0 : Tendsto
          (fun t : ℝ ↦
            ‖t⁻¹ • ((volume : Measure ℂ).translateLp p (t • v) uR - uR) - gR‖)
          (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
        have hsub : Tendsto
            (fun t : ℝ ↦ t⁻¹ • ((volume : Measure ℂ).translateLp p (t • v) uR - uR) - gR)
            (𝓝[≠] (0 : ℝ)) (𝓝 (0 : Lp ℝ p (volume : Measure ℂ))) := by
          simpa [sub_self] using htend_R.sub_const gR
        simpa only [Function.comp_def, norm_zero] using
          (continuous_norm.tendsto (0 : Lp ℝ p (volume : Measure ℂ))).comp hsub
      have hmul0 : Tendsto
          (fun t : ℝ ↦ K *
            ‖t⁻¹ • ((volume : Measure ℂ).translateLp p (t • v) uR - uR) - gR‖)
          (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
        simpa using hnorm0.const_mul K
      filter_upwards [hmul0.eventually (Iio_mem_nhds hε)] with t ht
      set D : Lp ℝ p (volume : Measure ℂ) :=
        t⁻¹ • ((volume : Measure ℂ).translateLp p (t • v) uR - uR)
      have hD_ae : (D : ℂ → ℝ) =ᵐ[volume] fun x ↦ t⁻¹ * (uR (x + t • v) - uR x) := by
        filter_upwards [Lp.coeFn_smul t⁻¹ ((volume : Measure ℂ).translateLp p (t • v) uR - uR),
          Lp.coeFn_sub ((volume : Measure ℂ).translateLp p (t • v) uR) uR,
          Measure.coeFn_translateLp (mu := (volume : Measure ℂ)) (t • v) uR]
          with x hsm hsb htr
        rw [hsm, Pi.smul_apply, smul_eq_mul, hsb, Pi.sub_apply, htr, Function.comp_apply]
      have h1 : (∫ x, t⁻¹ * (uR (x + t • v) - uR x) * (φ : ℂ → ℝ) x ∂volume) =
          ∫ x, (φ : ℂ → ℝ) x • D x ∂volume := by
        refine integral_congr_ae (hD_ae.mono fun x hx ↦ ?_)
        dsimp only at hx ⊢
        rw [hx, smul_eq_mul, mul_comm]
      have hintD : Integrable (fun x ↦ (φ : ℂ → ℝ) x • D x) volume :=
        φ.integrable_smul ((Lp.memLp D).locallyIntegrable Fact.out |>.locallyIntegrableOn _)
      have hintG : Integrable (fun x ↦ (φ : ℂ → ℝ) x • gR x) volume :=
        φ.integrable_smul hgR_loc
      rw [Real.dist_eq, h1, ← integral_sub hintD hintG]
      have hsub_eq : (fun x ↦ (φ : ℂ → ℝ) x • D x - (φ : ℂ → ℝ) x • gR x) =
          fun x ↦ (φ : ℂ → ℝ) x * (D x - gR x) := by
        funext x; simp [smul_eq_mul, mul_sub]
      rw [hsub_eq]
      have hsub_int : Integrable (fun x ↦ (φ : ℂ → ℝ) x * (D x - gR x)) volume :=
        (hintD.sub hintG).congr (Eventually.of_forall fun x ↦ by simp [smul_eq_mul, mul_sub])
      have hle_lint : |∫ x, (φ : ℂ → ℝ) x * (D x - gR x) ∂volume| ≤
          Cφ * (∫⁻ x in ball (0 : ℂ) M, ‖(D - gR : Lp ℝ p volume) x‖ₑ ∂volume).toReal := by
        have h1' : |∫ x, (φ : ℂ → ℝ) x * (D x - gR x) ∂volume| ≤
            ∫ x, ‖(φ : ℂ → ℝ) x * (D x - gR x)‖ ∂volume := by
          rw [← Real.norm_eq_abs]
          exact norm_integral_le_integral_norm _
        have h2' : (∫ x, ‖(φ : ℂ → ℝ) x * (D x - gR x)‖ ∂volume) =
            (∫⁻ x, ‖(φ : ℂ → ℝ) x * (D x - gR x)‖ₑ ∂volume).toReal := by
          rw [integral_eq_lintegral_of_nonneg_ae
            (Eventually.of_forall fun _ ↦ norm_nonneg _) hsub_int.norm.aestronglyMeasurable]
          congr 1
          refine lintegral_congr_ae (Eventually.of_forall fun x ↦ ?_)
          exact ofReal_norm _
        have h3' : ∫⁻ x, ‖(φ : ℂ → ℝ) x * (D x - gR x)‖ₑ ∂volume ≤
            ENNReal.ofReal Cφ * ∫⁻ x in ball (0 : ℂ) M, ‖(D - gR : Lp ℝ p volume) x‖ₑ ∂volume := by
          calc ∫⁻ x, ‖(φ : ℂ → ℝ) x * (D x - gR x)‖ₑ ∂volume
              = ∫⁻ x in ball (0 : ℂ) M, ‖(φ : ℂ → ℝ) x * (D x - gR x)‖ₑ ∂volume := by
                symm
                refine setLIntegral_eq_of_support_subset fun x hx ↦ hM ?_
                by_contra hnot
                exact hx (by simp [image_eq_zero_of_notMem_tsupport hnot])
            _ ≤ ∫⁻ x in ball (0 : ℂ) M,
                  ENNReal.ofReal Cφ * ‖(D - gR : Lp ℝ p volume) x‖ₑ ∂volume := by
                refine lintegral_mono_ae (ae_restrict_of_ae ?_)
                filter_upwards [Lp.coeFn_sub D gR] with x hx
                rw [hx, Pi.sub_apply, eNorm_mul]
                exact mul_le_mul_of_nonneg_right
                  (by rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hCφ x)) zero_le
            _ = ENNReal.ofReal Cφ *
                  ∫⁻ x in ball (0 : ℂ) M, ‖(D - gR : Lp ℝ p volume) x‖ₑ ∂volume :=
                lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        have hlt_top : ∫⁻ x in ball (0 : ℂ) M, ‖(D - gR : Lp ℝ p volume) x‖ₑ ∂volume < ⊤ := by
          have hmeas := (Lp.aestronglyMeasurable (D - gR)).restrict (s := ball (0 : ℂ) M)
          rw [← eLpNorm_one_eq_lintegral_eNorm hmeas]
          have hhol := eLpNorm_le_eLpNorm_mul_rpow_measure_univ hp1.le hmeas
          rw [Measure.restrict_apply_univ, ENNReal.toReal_one, div_one] at hhol
          exact hhol.trans_lt (ENNReal.mul_lt_top
            ((eLpNorm_mono_measure _ Measure.restrict_le_self).trans_lt (Lp.eLpNorm_lt_top _))
            hfactor_ne.lt_top)
        refine h1'.trans ?_
        rw [h2']
        have h4' := ENNReal.toReal_mono
          (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hlt_top.ne) h3'
        rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hCφ_nn] at h4'
      have hhol : (∫⁻ x in ball (0 : ℂ) M, ‖(D - gR : Lp ℝ p volume) x‖ₑ ∂volume).toReal ≤
          ‖D - gR‖ * (volume (ball (0 : ℂ) M) ^ (1 - 1 / p.toReal)).toReal := by
        have hmeas := (Lp.aestronglyMeasurable (D - gR)).restrict (s := ball (0 : ℂ) M)
        rw [← eLpNorm_one_eq_lintegral_eNorm hmeas]
        have h1' := eLpNorm_le_eLpNorm_mul_rpow_measure_univ hp1.le hmeas
        rw [Measure.restrict_apply_univ, ENNReal.toReal_one, div_one] at h1'
        have h2' := h1'.trans
          (mul_le_mul_of_nonneg_right (eLpNorm_mono_measure _ Measure.restrict_le_self) zero_le)
        have h3' := ENNReal.toReal_mono
          (ENNReal.mul_ne_top (Lp.eLpNorm_lt_top _).ne hfactor_ne) h2'
        rwa [ENNReal.toReal_mul, ← Lp.norm_def] at h3'
      calc |∫ x, (φ : ℂ → ℝ) x * (D x - gR x) ∂volume|
          ≤ Cφ * (∫⁻ x in ball (0 : ℂ) M, ‖(D - gR : Lp ℝ p volume) x‖ₑ ∂volume).toReal :=
            hle_lint
        _ ≤ Cφ * (‖D - gR‖ * (volume (ball (0 : ℂ) M) ^ (1 - 1 / p.toReal)).toReal) := by
            gcongr
        _ = K * ‖D - gR‖ := by simp only [K]; ring
        _ < ε := ht
    have heq := tendsto_nhds_unique hlim1 hlim2
    have hmul_comm : (∫ x, lineDeriv ℝ (φ : ℂ → ℝ) x v • uR x ∂volume) =
        ∫ x, lineDeriv ℝ (φ : ℂ → ℝ) x v * uR x ∂volume := rfl
    rw [hmul_comm]
    linarith
  exact (hweak_R.congr_ae (ae_restrict_of_ae huR_ae)).congr_ae_deriv (ae_restrict_of_ae hgR_ae)

/-- Uniform convergence of finite difference quotients `t⁻¹ • (μ (z + t • v) - μ z)` to
`fderiv ℝ μ z v` for a compactly supported `C¹` function `μ : ℂ → ℂ`. -/
private theorem tendsto_uniform_diffQuot_of_contDiff_hasCompactSupport
    {μ : ℂ → ℂ} (hμ_cd : ContDiff ℝ 1 μ) (hμ_cs : HasCompactSupport μ) (v : ℂ) :
    ∀ ε > 0, ∃ δ > 0, ∀ t : ℝ, t ≠ 0 → |t| < δ →
      ∀ z : ℂ, ‖t⁻¹ • (μ (z + t • v) - μ z) - fderiv ℝ μ z v‖ ≤ ε := by
  have hfd_cont : Continuous (fun z : ℂ ↦ fderiv ℝ μ z v) :=
    (hμ_cd.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hfd_cs : HasCompactSupport (fun z : ℂ ↦ fderiv ℝ μ z v) :=
    (hμ_cs.fderiv ℝ).comp_left (g := fun L : ℂ →L[ℝ] ℂ ↦ L v) rfl
  have huc : UniformContinuous (fun z : ℂ ↦ fderiv ℝ μ z v) :=
    hfd_cs.uniformContinuous_of_continuous hfd_cont
  intro ε hε
  obtain ⟨η, hη_pos, hη⟩ := Metric.uniformContinuous_iff.1 huc ε hε
  refine ⟨η / (‖v‖ + 1), by positivity, fun t ht htd z ↦ ?_⟩
  have htv_lt : |t| * ‖v‖ < η := by
    calc |t| * ‖v‖ ≤ |t| * (‖v‖ + 1) := by gcongr; linarith
      _ < (η / (‖v‖ + 1)) * (‖v‖ + 1) := by gcongr
      _ = η := div_mul_cancel₀ η (by positivity)
  let γ : ℝ → ℂ := fun s ↦ μ (z + s • v) - s • fderiv ℝ μ z v
  have hγ_deriv : ∀ s : ℝ, HasDerivAt γ (fderiv ℝ μ (z + s • v) v - fderiv ℝ μ z v) s := fun s ↦ by
    have h1 : HasDerivAt (fun r : ℝ ↦ z + r • v) v s := by
      simpa using ((hasDerivAt_id s).smul_const v).const_add z
    have h2 : HasDerivAt (fun r : ℝ ↦ μ (z + r • v)) (fderiv ℝ μ (z + s • v) v) s :=
      (hμ_cd.differentiable one_ne_zero (z + s • v)).hasFDerivAt.comp_hasDerivAt s h1
    have h3 : HasDerivAt (fun r : ℝ ↦ r • fderiv ℝ μ z v) (fderiv ℝ μ z v) s := by
      simpa using (hasDerivAt_id s).smul_const (fderiv ℝ μ z v)
    exact h2.sub h3
  have hbound_seg : ∀ s ∈ uIcc (0 : ℝ) t, ‖fderiv ℝ μ (z + s • v) v - fderiv ℝ μ z v‖ ≤ ε := by
    intro s hs
    have habs_s : |s| ≤ |t| := by
      rw [Set.mem_uIcc] at hs
      rcases hs with ⟨h0, hst⟩ | ⟨hts, h0⟩
      · rw [abs_of_nonneg h0, abs_of_nonneg (h0.trans hst)]; exact hst
      · rw [abs_of_nonpos h0, abs_of_nonpos (hts.trans h0)]; linarith
    have hdist : dist (z + s • v) z < η := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_right habs_s (norm_nonneg v)).trans_lt htv_lt
    have hdist_f := hη hdist
    rw [dist_eq_norm] at hdist_f
    exact hdist_f.le
  have hmvt : ‖γ t - γ 0‖ ≤ ε * ‖t - 0‖ :=
    Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun s _ ↦ (hγ_deriv s).hasDerivWithinAt) hbound_seg (convex_uIcc 0 t)
      Set.left_mem_uIcc Set.right_mem_uIcc
  have hγ_diff : γ t - γ 0 = μ (z + t • v) - μ z - t • fderiv ℝ μ z v := by
    simp only [γ, zero_smul, add_zero, sub_zero]; abel
  rw [hγ_diff, sub_zero, Real.norm_eq_abs] at hmvt
  have hrew : t⁻¹ • (μ (z + t • v) - μ z) - fderiv ℝ μ z v =
      t⁻¹ • (μ (z + t • v) - μ z - t • fderiv ℝ μ z v) := by
    symm
    rw [smul_sub, smul_smul, inv_mul_cancel₀ ht, one_smul]
  rw [hrew, norm_smul, Real.norm_eq_abs, abs_inv]
  calc |t|⁻¹ * ‖μ (z + t • v) - μ z - t • fderiv ℝ μ z v‖
      ≤ |t|⁻¹ * (ε * |t|) := mul_le_mul_of_nonneg_left hmvt (inv_nonneg.2 (abs_nonneg t))
    _ = ε := by field_simp [abs_ne_zero.2 ht]

/-- Weak directional derivative of the `Lᵖ` Beltrami source `h = (I - μ B)⁻¹ μ` when `μ` is
`C¹_c`. -/
private theorem exists_hasWeakLineDerivOn_beltramiSource
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hptop : p ≠ ⊤)
    {k R : ℝ} (hk : 0 ≤ k) {μ : ℂ → ℂ} (hμ_cd : ContDiff ℝ 1 μ)
    (hμ_b : ∀ z, ‖μ z‖ ≤ k) (hμ_supp : Function.support μ ⊆ closedBall 0 R)
    (hcontr : k * ‖TauCeti.beurlingLp (F := ℂ) p hp1 hptop‖ < 1)
    {h : Lp ℂ p (volume : Measure ℂ)}
    (hh : (h : ℂ → ℂ) =ᵐ[volume] fun z ↦ μ z * (1 + TauCeti.beurlingLp p hp1 hptop h z))
    (v : ℂ) :
    ∃ g : Lp ℂ p (volume : Measure ℂ), TauCeti.HasWeakLineDerivOn (volume : Measure ℂ) ⊤ h g v := by
  have hμ_m : AEStronglyMeasurable μ volume := hμ_cd.continuous.aestronglyMeasurable
  have hμ_ae : ∀ᵐ z ∂volume, ‖μ z‖ ≤ k := Eventually.of_forall hμ_b
  have hμ_cs : HasCompactSupport μ :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℂ) R) hμ_supp
  obtain ⟨E, hE, _⟩ := exists_beltramiResolvent hp1 hptop hk hμ_m hμ_ae hcontr
  set dμ : ℂ → ℂ := fun z ↦ fderiv ℝ μ z v
  have hdμ_cont : Continuous dμ :=
    (hμ_cd.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hdμ_cs : HasCompactSupport dμ :=
    (hμ_cs.fderiv ℝ).comp_left (g := fun L : ℂ →L[ℝ] ℂ ↦ L v) rfl
  obtain ⟨Mdμ, hMdμ⟩ := hdμ_cont.bounded_above_of_compact_support hdμ_cs
  have hMdμ_nn : 0 ≤ Mdμ := le_trans (norm_nonneg (dμ 0)) (hMdμ 0)
  have hdμ_supp : Function.support dμ ⊆ closedBall 0 R :=
    (Function.support_subset_iff.2 fun z hz ↦ by
      change fderiv ℝ μ z v ≠ 0 at hz
      by_contra hmem
      have h0 : μ =ᶠ[𝓝 z] 0 := by
        filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hmem] with y hy
        by_contra hne
        exact hy (hμ_supp hne)
      exact hz (by simp [h0.fderiv_eq]))
  set Bh : Lp ℂ p (volume : Measure ℂ) := TauCeti.beurlingLp p hp1 hptop h
  have hrhs0_mem : MemLp (fun z ↦ dμ z * (1 + Bh z)) p volume := by
    have h1 : MemLp dμ p volume := by
      have hind : MemLp ((closedBall (0 : ℂ) R).indicator (fun _ : ℂ ↦ (Mdμ : ℂ))) p volume :=
        memLp_indicator_const p (measurableSet_closedBall (x := (0 : ℂ))).nullMeasurableSet
          (Mdμ : ℂ) (Or.inr (measure_closedBall_lt_top (x := (0 : ℂ)) (r := R)).ne)
      refine hind.mono hdμ_cont.aestronglyMeasurable (Eventually.of_forall fun z ↦ ?_)
      by_cases hz : z ∈ closedBall (0 : ℂ) R
      · simpa [indicator_of_mem hz, abs_of_nonneg hMdμ_nn] using hMdμ z
      · have : dμ z = 0 := by
          by_contra hne
          exact hz (hdμ_supp hne)
        simp [this]
    have h2 : MemLp (fun z ↦ dμ z * Bh z) p volume :=
      memLp_beltramiMul hdμ_cont.aestronglyMeasurable (Eventually.of_forall hMdμ) Bh
    have heq : (fun z ↦ dμ z * (1 + Bh z)) = fun z ↦ dμ z + dμ z * Bh z := by
      funext z; ring
    rw [heq]
    exact h1.add h2
  set rhs0 : Lp ℂ p (volume : Measure ℂ) := hrhs0_mem.toLp _
  refine ⟨E.symm rhs0, hasWeakLineDerivOn_of_tendsto_differenceQuotient_lp hp1 hptop ?_⟩
  suffices hE_tend : Tendsto
      (fun t : ℝ ↦ E (t⁻¹ • ((volume : Measure ℂ).translateLp p (t • v) h - h)))
      (𝓝[≠] (0 : ℝ)) (𝓝 rhs0) by
    have := (E.symm.continuous.tendsto rhs0).comp hE_tend
    exact this.congr fun t ↦ E.symm_apply_apply _
  have hE_eq : ∀ t : ℝ, t ≠ 0 →
      (E (t⁻¹ • ((volume : Measure ℂ).translateLp p (t • v) h - h)) : ℂ → ℂ) =ᵐ[volume]
        fun z ↦ (t⁻¹ • (μ (z + t • v) - μ z)) *
          (1 + ((volume : Measure ℂ).translateLp p (t • v) Bh) z) := by
    intro t _
    set ht : Lp ℂ p (volume : Measure ℂ) := (volume : Measure ℂ).translateLp p (t • v) h
    set Dt : Lp ℂ p (volume : Measure ℂ) := t⁻¹ • (ht - h)
    have hB_tr : TauCeti.beurlingLp p hp1 hptop ht =
        (volume : Measure ℂ).translateLp p (t • v) Bh :=
      mr_beurlingLp_transLp hp1 hptop (t • v) h
    have hB_Dt : TauCeti.beurlingLp p hp1 hptop Dt =
        t⁻¹ • ((volume : Measure ℂ).translateLp p (t • v) Bh - Bh) := by
      change TauCeti.beurlingLp p hp1 hptop (t⁻¹ • (ht - h)) = _
      rw [RCLike.real_smul_eq_coe_smul (K := ℂ), map_smul, map_sub, hB_tr,
        ← RCLike.real_smul_eq_coe_smul (K := ℂ)]
    have hht_ae : (ht : ℂ → ℂ) =ᵐ[volume]
        fun z ↦ μ (z + t • v) * (1 + ((volume : Measure ℂ).translateLp p (t • v) Bh) z) := by
      have h1 := (measurePreserving_add_right (volume : Measure ℂ)
        (t • v)).quasiMeasurePreserving.ae_eq_comp hh
      filter_upwards [Measure.coeFn_translateLp (mu := (volume : Measure ℂ)) (t • v) h, h1,
        Measure.coeFn_translateLp (mu := (volume : Measure ℂ)) (t • v) Bh] with z htr hcomp hBtr
      rw [htr, hcomp, Function.comp_apply, hBtr, Function.comp_apply]
    have hsmB_ae : (TauCeti.beurlingLp p hp1 hptop Dt : ℂ → ℂ) =ᵐ[volume]
        fun z ↦ t⁻¹ • ((volume : Measure ℂ).translateLp p (t • v) Bh - Bh : Lp ℂ p volume) z := by
      rw [hB_Dt]
      exact Lp.coeFn_smul t⁻¹ ((volume : Measure ℂ).translateLp p (t • v) Bh - Bh)
    rw [hE Dt]
    filter_upwards
      [Lp.coeFn_sub Dt (beltramiMulLp p hμ_m hμ_ae (TauCeti.beurlingLp p hp1 hptop Dt)),
      coeFn_beltramiMulLp hμ_m hμ_ae (TauCeti.beurlingLp p hp1 hptop Dt),
      Lp.coeFn_smul t⁻¹ (ht - h), Lp.coeFn_sub ht h, hht_ae, hh, hsmB_ae,
      Lp.coeFn_sub ((volume : Measure ℂ).translateLp p (t • v) Bh) Bh]
      with z hsubE hmul hsmD hsubD hhtz hhz hsmB hsubB
    rw [hsubE, Pi.sub_apply, hmul, hsmD, Pi.smul_apply, hsubD, Pi.sub_apply,
      hhtz, hhz, hsmB, hsubB, Pi.sub_apply]
    simp only [Complex.real_smul]
    ring
  rw [Metric.tendsto_nhds]
  intro ε hε
  set R₁ : ℝ := max R 0 + ‖v‖ + 1
  have hvol_fin : (volume (closedBall (0 : ℂ) R₁)) ^ (1 / p.toReal) ≠ ⊤ := by
    have hp_pos : 0 < p.toReal := by
      have := ENNReal.toReal_strict_mono hptop (zero_lt_one.trans hp1)
      simpa using this
    exact ENNReal.rpow_ne_top_of_nonneg (by positivity) measure_closedBall_lt_top.ne
  set C₁ : ℝ := (volume (closedBall (0 : ℂ) R₁) ^ (1 / p.toReal)).toReal + ‖Bh‖ + 1
  have hC₁_pos : 0 < C₁ := by positivity
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ :=
    tendsto_uniform_diffQuot_of_contDiff_hasCompactSupport hμ_cd hμ_cs v (ε / (2 * C₁))
      (by positivity)
  have htr_cont : Continuous (fun t : ℝ ↦ (volume : Measure ℂ).translateLp p (t • v) Bh) :=
    (Measure.continuous_translateLp hptop Bh).comp (continuous_id.smul continuous_const)
  have htr_tend : Tendsto
      (fun t : ℝ ↦ Mdμ * ‖(volume : Measure ℂ).translateLp p (t • v) Bh - Bh‖)
      (𝓝 (0 : ℝ)) (𝓝 0) := by
    have h1 := (htr_cont.tendsto 0).sub_const Bh
    simp only [zero_smul, Measure.translateLp_zero, sub_self] at h1
    simpa [norm_zero] using
      ((continuous_norm.tendsto (0 : Lp ℂ p (volume : Measure ℂ))).comp h1).const_mul Mdμ
  have hsmall_tr : ∀ᶠ t in 𝓝[≠] (0 : ℝ),
      Mdμ * ‖(volume : Measure ℂ).translateLp p (t • v) Bh - Bh‖ < ε / 2 :=
    (htr_tend.eventually (Iio_mem_nhds (half_pos hε))).filter_mono nhdsWithin_le_nhds
  have hsmall_t : ∀ᶠ t in 𝓝[≠] (0 : ℝ), |t| < min 1 δ₁ := by
    have hball : ∀ᶠ t in 𝓝 (0 : ℝ), |t| < min 1 δ₁ := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (lt_min one_pos hδ₁_pos)] with t ht
      simpa [Metric.mem_ball, Real.dist_eq] using ht
    exact hball.filter_mono nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin, hsmall_t, hsmall_tr] with t ht_ne ht_abs ht_tr
  have ht1 : |t| < 1 := ht_abs.trans_le (min_le_left _ _)
  have htδ : |t| < δ₁ := ht_abs.trans_le (min_le_right _ _)
  set Bht : Lp ℂ p (volume : Measure ℂ) := (volume : Measure ℂ).translateLp p (t • v) Bh
  set μt : ℂ → ℂ := fun z ↦ t⁻¹ • (μ (z + t • v) - μ z)
  have hμt_diff_le : ∀ z : ℂ, ‖μt z - dμ z‖ ≤ ε / (2 * C₁) := hδ₁ t ht_ne htδ
  have hμt_diff_supp : Function.support (fun z ↦ μt z - dμ z) ⊆ closedBall 0 R₁ := by
    intro z hz
    by_contra hnot
    have hnorm_gt : R₁ < ‖z‖ := by
      simpa [mem_closedBall, dist_zero_right, not_le] using hnot
    have hz_not : z ∉ closedBall (0 : ℂ) R := by
      rw [mem_closedBall, dist_zero_right, not_le]
      have : R ≤ max R 0 := le_max_left _ _
      have : 0 ≤ ‖v‖ := norm_nonneg v
      linarith
    have hzt_not : z + t • v ∉ closedBall (0 : ℂ) R := by
      rw [mem_closedBall, dist_zero_right, not_le]
      have htri : ‖z‖ - |t| * ‖v‖ ≤ ‖z + t • v‖ := by
        have := norm_sub_norm_le z (-(t • v))
        rw [sub_neg_eq_add, norm_neg, norm_smul, Real.norm_eq_abs] at this
        exact this
      have : |t| * ‖v‖ ≤ ‖v‖ := by nlinarith [norm_nonneg v]
      have : R ≤ max R 0 := le_max_left _ _
      linarith
    have hμz0 : μ z = 0 := by by_contra hne; exact hz_not (hμ_supp hne)
    have hμzt0 : μ (z + t • v) = 0 := by by_contra hne; exact hzt_not (hμ_supp hne)
    have hdμz0 : dμ z = 0 := by by_contra hne; exact hz_not (hdμ_supp hne)
    have hval0 : μt z - dμ z = 0 := by
      simp only [μt, hμz0, hμzt0, hdμz0, sub_self, smul_zero]
    exact hz hval0
  have hdiff_ae :
      ((E (t⁻¹ • ((volume : Measure ℂ).translateLp p (t • v) h - h)) - rhs0 :
        Lp ℂ p volume) : ℂ → ℂ) =ᵐ[volume]
      fun z ↦ (μt z - dμ z) * (1 + Bht z) + dμ z * (Bht z - Bh z) := by
    filter_upwards [Lp.coeFn_sub _ rhs0, hE_eq t ht_ne, hrhs0_mem.coeFn_toLp] with z hsub hEz hr0
    rw [hsub, Pi.sub_apply, hEz, hr0]
    ring
  have hp_pos : 0 < p.toReal := by
    have := ENNReal.toReal_strict_mono hptop (zero_lt_one.trans hp1)
    simpa using this
  have hterm1 : eLpNorm (fun z ↦ (μt z - dμ z) * (1 + Bht z)) p volume ≤
      ENNReal.ofReal (ε / (2 * C₁)) *
        (volume (closedBall (0 : ℂ) R₁) ^ (1 / p.toReal) + ‖Bht‖ₑ) := by
    have hμt_cont : Continuous (fun z ↦ μt z - dμ z) :=
      (((hμ_cd.continuous.comp (continuous_id.add continuous_const)).sub
        hμ_cd.continuous).const_smul t⁻¹).sub hdμ_cont
    have hm1 : AEStronglyMeasurable (fun z ↦ (μt z - dμ z) * (1 + Bht z)) volume :=
      hμt_cont.aestronglyMeasurable.mul
        (aestronglyMeasurable_const.add (Lp.aestronglyMeasurable Bht))
    have hpt : ∀ z : ℂ, ‖(μt z - dμ z) * (1 + Bht z)‖ₑ ≤
        ENNReal.ofReal (ε / (2 * C₁)) *
          (‖(closedBall (0 : ℂ) R₁).indicator (fun _ : ℂ ↦ (1 : ℂ)) z‖ₑ + ‖Bht z‖ₑ) := fun z ↦ by
      rw [eNorm_mul]
      by_cases hz : z ∈ closedBall (0 : ℂ) R₁
      · rw [indicator_of_mem hz, eNorm_one]
        refine mul_le_mul' (by rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hμt_diff_le z))
          ?_
        simpa [eNorm_one] using eNorm_add_le (1 : ℂ) (Bht z)
      · have h0 : μt z - dμ z = 0 := by
          by_contra hne; exact hz (hμt_diff_supp hne)
        simp [h0]
    have hmono : eLpNorm (fun z ↦ (μt z - dμ z) * (1 + Bht z)) p volume ≤
        eLpNorm ((ε / (2 * C₁)) • fun z : ℂ ↦
          ‖(closedBall (0 : ℂ) R₁).indicator (fun _ : ℂ ↦ (1 : ℂ)) z‖ + ‖Bht z‖) p volume := by
      refine eLpNorm_mono_eNorm hm1 fun z ↦ ?_
      refine (hpt z).trans_eq ?_
      change _ = ‖(ε / (2 * C₁)) * (‖(closedBall (0 : ℂ) R₁).indicator (fun _ : ℂ ↦ (1 : ℂ)) z‖ +
        ‖Bht z‖)‖ₑ
      rw [Real.eNorm_eq_ofReal (by positivity), ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _), ofReal_norm, ofReal_norm]
    refine hmono.trans ?_
    rw [eLpNorm_const_smul (c := ε / (2 * C₁))]
    have hc_enorm : ‖ε / (2 * C₁)‖ₑ = ENNReal.ofReal (ε / (2 * C₁)) :=
      Real.eNorm_eq_ofReal (by positivity)
    rw [hc_enorm]
    refine mul_le_mul_of_nonneg_left ?_ zero_le
    refine (eLpNorm_add_le hp1.le).trans ?_
    refine add_le_add ?_ ?_
    · rw [eLpNorm_norm _ (aestronglyMeasurable_const.indicator measurableSet_closedBall)]
      have hp0 : p ≠ 0 := (zero_lt_one.trans hp1).ne'
      rw [eLpNorm_indicator_const
        (measurableSet_closedBall (x := (0 : ℂ))).nullMeasurableSet hp0 hptop]
      simp [one_div]
    · rw [eLpNorm_norm _ (Lp.aestronglyMeasurable Bht), ← Lp.eNorm_def]
  have hterm2 : eLpNorm (fun z ↦ dμ z * (Bht z - Bh z)) p volume ≤
      ENNReal.ofReal Mdμ * ‖Bht - Bh‖ₑ := by
    have hm2 : AEStronglyMeasurable (fun z ↦ dμ z * (Bht z - Bh z)) volume :=
      hdμ_cont.aestronglyMeasurable.mul
        ((Lp.aestronglyMeasurable Bht).sub (Lp.aestronglyMeasurable Bh))
    have hmono : eLpNorm (fun z ↦ dμ z * (Bht z - Bh z)) p volume ≤
        eLpNorm (Mdμ • fun z : ℂ ↦ ‖(Bht - Bh : Lp ℂ p volume) z‖) p volume := by
      refine eLpNorm_mono_ae_real hm2 ?_
      filter_upwards [Lp.coeFn_sub Bht Bh] with z hz
      change ‖dμ z * (Bht z - Bh z)‖ ≤ Mdμ * ‖(Bht - Bh : Lp ℂ p volume) z‖
      rw [hz, Pi.sub_apply, norm_mul]
      exact mul_le_mul_of_nonneg_right (hMdμ z) (norm_nonneg _)
    refine hmono.trans ?_
    rw [eLpNorm_const_smul (c := Mdμ), Real.eNorm_eq_ofReal hMdμ_nn,
      eLpNorm_norm _ (Lp.aestronglyMeasurable (Bht - Bh)), ← Lp.eNorm_def]
  have hBht_norm : ‖Bht‖ₑ = ‖Bh‖ₑ :=
    (Measure.translateLp (volume : Measure ℂ) p (t • v)).eNorm_map Bh
  have htot : eLpNorm
      ((E (t⁻¹ • ((volume : Measure ℂ).translateLp p (t • v) h - h)) - rhs0 :
        Lp ℂ p volume) : ℂ → ℂ) p volume ≤
      ENNReal.ofReal (ε / (2 * C₁)) *
        (volume (closedBall (0 : ℂ) R₁) ^ (1 / p.toReal) + ‖Bh‖ₑ) +
      ENNReal.ofReal Mdμ * ‖Bht - Bh‖ₑ := by
    rw [eLpNorm_congr_ae hdiff_ae]
    refine (eLpNorm_add_le hp1.le).trans ?_
    rw [← hBht_norm]
    exact add_le_add hterm1 hterm2
  rw [dist_eq_norm, Lp.norm_def]
  have hfin_rhs :
      ENNReal.ofReal (ε / (2 * C₁)) *
          (volume (closedBall (0 : ℂ) R₁) ^ (1 / p.toReal) + ‖Bh‖ₑ) +
        ENNReal.ofReal Mdμ * ‖Bht - Bh‖ₑ ≠ ⊤ :=
    ENNReal.add_ne_top.2
      ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.add_ne_top.2 ⟨hvol_fin, eNorm_ne_top⟩),
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top eNorm_ne_top⟩
  have hle_real := ENNReal.toReal_mono hfin_rhs htot
  rw [ENNReal.toReal_add
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.add_ne_top.2 ⟨hvol_fin, eNorm_ne_top⟩))
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top eNorm_ne_top),
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_add hvol_fin eNorm_ne_top, toReal_eNorm,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal hMdμ_nn, toReal_eNorm] at hle_real
  have hpart1 : ε / (2 * C₁) *
      ((volume (closedBall (0 : ℂ) R₁) ^ (1 / p.toReal)).toReal + ‖Bh‖) < ε / 2 := by
    have hlt_C : (volume (closedBall (0 : ℂ) R₁) ^ (1 / p.toReal)).toReal + ‖Bh‖ < C₁ := by
      simp only [C₁]; linarith
    calc ε / (2 * C₁) * ((volume (closedBall (0 : ℂ) R₁) ^ (1 / p.toReal)).toReal + ‖Bh‖)
        < ε / (2 * C₁) * C₁ := mul_lt_mul_of_pos_left hlt_C (by positivity)
      _ = ε / 2 := by field_simp [hC₁_pos.ne']
  linarith

/-- For a compactly supported `C¹` Beltrami coefficient `μ`, the `Lᵖ` Beltrami source `h` (`p > 2`)
admits a globally `(1 - 2 / p)`-Hölder continuous representative `h*` supported in `closedBall 0 R`,
and `f z = z + T h* z` is a global `C¹` solution of `∂_{\bar z} f = μ ∂_z f` holomorphic off
`closedBall 0 R` with `f z - z → 0` at infinity. -/
theorem exists_smoothCompactBeltrami_contDiff
    {p : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))] (hp2 : (2 : ℝ≥0) < p)
    {k R : ℝ} (hk : 0 ≤ k) {μ : ℂ → ℂ} (hμ_cd : ContDiff ℝ 1 μ)
    (hμ_b : ∀ z, ‖μ z‖ ≤ k) (hμ_supp : Function.support μ ⊆ closedBall 0 R)
    (hcontr : k * ‖TauCeti.beurlingLp (F := ℂ) (p : ℝ≥0∞)
      (by exact_mod_cast (by norm_num : (1 : ℝ≥0) < 2).trans hp2) ENNReal.coe_ne_top‖ < 1) :
    ∃ (hLp : Lp ℂ (p : ℝ≥0∞) (volume : Measure ℂ)) (h : ℂ → ℂ),
      Continuous h ∧
      Function.support h ⊆ closedBall 0 R ∧
      (hLp : ℂ → ℂ) =ᵐ[volume] h ∧
      (hLp : ℂ → ℂ) =ᵐ[volume]
        (fun z ↦ μ z * (1 + TauCeti.beurlingLp (F := ℂ) (p : ℝ≥0∞)
          (by exact_mod_cast (by norm_num : (1 : ℝ≥0) < 2).trans hp2) ENNReal.coe_ne_top hLp z)) ∧
      ContDiff ℝ 1 (fun z ↦ z + TauCeti.cauchyTransform h z) ∧
      (∀ z, planarWirtingerDerivBar (fun w ↦ w + TauCeti.cauchyTransform h w) z = h z) ∧
      (∀ z, planarWirtingerDerivBar (fun w ↦ w + TauCeti.cauchyTransform h w) z =
        μ z * planarWirtingerDeriv (fun w ↦ w + TauCeti.cauchyTransform h w) z) ∧
      DifferentiableOn ℂ (fun w ↦ w + TauCeti.cauchyTransform h w) (closedBall 0 R)ᶜ ∧
      Tendsto (TauCeti.cauchyTransform h) (cobounded ℂ) (𝓝 0) := by
  have hp1 : (1 : ℝ≥0∞) < (p : ℝ≥0∞) := by
    exact_mod_cast (by norm_num : (1 : ℝ≥0) < 2).trans hp2
  have hp2' : (2 : ℝ≥0∞) < (p : ℝ≥0∞) := by exact_mod_cast hp2
  have hμ_m : AEStronglyMeasurable μ volume := hμ_cd.continuous.aestronglyMeasurable
  have hμ_ae : ∀ᵐ z ∂volume, ‖μ z‖ ≤ k := Eventually.of_forall hμ_b
  obtain ⟨hLp, hh_eq, hh_supp, _⟩ :=
    exists_compactBeltrami_source hp1 ENNReal.coe_ne_top hk hμ_m hμ_ae hμ_supp hcontr
  obtain ⟨g₁, hg₁⟩ := exists_hasWeakLineDerivOn_beltramiSource hp1 ENNReal.coe_ne_top hk hμ_cd
    hμ_b hμ_supp hcontr hh_eq (1 : ℂ)
  obtain ⟨gI, hgI⟩ := exists_hasWeakLineDerivOn_beltramiSource hp1 ENNReal.coe_ne_top hk hμ_cd
    hμ_b hμ_supp hcontr hh_eq Complex.I
  -- Assemble the full weak Fréchet derivative `U z v = v.re • g₁ z + v.im • gI z`.
  let U : ℂ → ℂ →L[ℝ] ℂ := fun z ↦
    Complex.reCLM.smulRight (g₁ z) + Complex.imCLM.smulRight (gI z)
  have hU_mem : MemLp U (p : ℝ≥0∞) volume := by
    have h1 : MemLp (fun z ↦ Complex.reCLM.smulRight (g₁ z)) (p : ℝ≥0∞) volume :=
      (ContinuousLinearMap.smulRightL ℝ ℝ ℝ ℂ ℂ Complex.reCLM).comp_memLp' (Lp.memLp g₁)
    have h2 : MemLp (fun z ↦ Complex.imCLM.smulRight (gI z)) (p : ℝ≥0∞) volume :=
      (ContinuousLinearMap.smulRightL ℝ ℝ ℝ ℂ ℂ Complex.imCLM).comp_memLp' (Lp.memLp gI)
    exact h1.add h2
  have hweak_h : TauCeti.HasWeakFDerivOn (volume : Measure ℂ) ⊤ (hLp : ℂ → ℂ) U := by
    rw [TauCeti.hasWeakFDerivOn_iff]
    intro v
    have hU_v_loc : LocallyIntegrableOn (fun z ↦ U z v) (⊤ : Opens ℂ) volume := by
      have hm : MemLp (fun z ↦ U z v) (p : ℝ≥0∞) volume :=
        (ContinuousLinearMap.apply ℝ ℂ v).comp_memLp' hU_mem
      exact (hm.locallyIntegrable Fact.out).locallyIntegrableOn _
    rw [TauCeti.hasWeakLineDerivOn_iff_testFunction]
    refine ⟨inferInstance, hg₁.locallyIntegrableOn, hU_v_loc, fun φ ↦ ?_⟩
    have hv_decomp : v = v.re • (1 : ℂ) + v.im • Complex.I := by
      simp [Complex.real_smul]
    have hld : ∀ x : ℂ, lineDeriv ℝ (φ : ℂ → ℝ) x v =
        v.re * lineDeriv ℝ (φ : ℂ → ℝ) x 1 + v.im * lineDeriv ℝ (φ : ℂ → ℝ) x Complex.I := by
      intro x
      have hd := φ.contDiff.differentiable (by simp) x
      rw [hd.lineDeriv_eq_fderiv, hd.lineDeriv_eq_fderiv, hd.lineDeriv_eq_fderiv]
      calc fderiv ℝ (φ : ℂ → ℝ) x v
          = fderiv ℝ (φ : ℂ → ℝ) x (v.re • (1 : ℂ) + v.im • Complex.I) := by rw [← hv_decomp]
        _ = v.re * fderiv ℝ (φ : ℂ → ℝ) x 1 + v.im * fderiv ℝ (φ : ℂ → ℝ) x Complex.I := by
            rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    have hint1 := TauCeti.integrable_lineDeriv_smul_of_locallyIntegrableOn
      hg₁.locallyIntegrableOn φ (1 : ℂ)
    have hintI := TauCeti.integrable_lineDeriv_smul_of_locallyIntegrableOn
      hgI.locallyIntegrableOn φ Complex.I
    have hintg1 := φ.integrable_smul hg₁.locallyIntegrableOn_deriv
    have hintgI := φ.integrable_smul hgI.locallyIntegrableOn_deriv
    have hlhs : (∫ x, lineDeriv ℝ (φ : ℂ → ℝ) x v • (hLp : ℂ → ℂ) x ∂volume) =
        v.re • (∫ x, lineDeriv ℝ (φ : ℂ → ℝ) x 1 • (hLp : ℂ → ℂ) x ∂volume) +
        v.im • (∫ x, lineDeriv ℝ (φ : ℂ → ℝ) x Complex.I • (hLp : ℂ → ℂ) x ∂volume) := by
      calc (∫ x, lineDeriv ℝ (φ : ℂ → ℝ) x v • (hLp : ℂ → ℂ) x ∂volume)
          = ∫ x, (v.re • (lineDeriv ℝ (φ : ℂ → ℝ) x 1 • (hLp : ℂ → ℂ) x) +
              v.im • (lineDeriv ℝ (φ : ℂ → ℝ) x Complex.I • (hLp : ℂ → ℂ) x)) ∂volume := by
            congr 1 with x
            rw [hld x, add_smul, mul_smul, mul_smul]
        _ = _ := by
            have h1s : Integrable
                (fun x ↦ v.re • (lineDeriv ℝ (φ : ℂ → ℝ) x 1 • (hLp : ℂ → ℂ) x)) volume :=
              hint1.smul v.re
            have hIs : Integrable
                (fun x ↦ v.im • (lineDeriv ℝ (φ : ℂ → ℝ) x Complex.I • (hLp : ℂ → ℂ) x))
                volume :=
              hintI.smul v.im
            rw [integral_add h1s hIs, integral_smul, integral_smul]
    have hrhs : (∫ x, (φ : ℂ → ℝ) x • U x v ∂volume) =
        v.re • (∫ x, (φ : ℂ → ℝ) x • g₁ x ∂volume) +
        v.im • (∫ x, (φ : ℂ → ℝ) x • gI x ∂volume) := by
      calc (∫ x, (φ : ℂ → ℝ) x • U x v ∂volume)
          = ∫ x, (v.re • ((φ : ℂ → ℝ) x • g₁ x) + v.im • ((φ : ℂ → ℝ) x • gI x)) ∂volume := by
            congr 1 with x
            simp only [U, add_apply, ContinuousLinearMap.smulRight_apply,
              Complex.reCLM_apply, Complex.imCLM_apply, smul_add]
            rw [smul_comm ((φ : ℂ → ℝ) x) v.re (g₁ x), smul_comm ((φ : ℂ → ℝ) x) v.im (gI x)]
        _ = _ := by
            have hg1s : Integrable (fun x ↦ v.re • ((φ : ℂ → ℝ) x • g₁ x)) volume :=
              hintg1.smul v.re
            have hgIs : Integrable (fun x ↦ v.im • ((φ : ℂ → ℝ) x • gI x)) volume :=
              hintgI.smul v.im
            rw [integral_add hg1s hgIs, integral_smul, integral_smul]
    rw [hlhs, hrhs, hg₁.integral_lineDeriv_smul_eq_neg_integral_smul φ,
      hgI.integral_lineDeriv_smul_eq_neg_integral_smul φ, smul_neg, smul_neg, neg_add]
  -- Extract Morrey Hölder representatives for real and imaginary parts of `hLp`.
  have hdim : (Module.finrank ℝ ℂ : ℝ≥0) < p := by
    simpa [Complex.finrank_real_complex] using hp2
  have hre_mem :
      MemLp (fun z ↦ Complex.reCLM (hLp z)) (p : ℝ≥0∞) (volume.restrict (⊤ : Opens ℂ)) := by
    rw [Opens.coe_top, Measure.restrict_univ]
    exact Complex.reCLM.comp_memLp' (Lp.memLp hLp)
  have hre_U :
      MemLp (fun z ↦ Complex.reCLM.comp (U z)) (p : ℝ≥0∞) (volume.restrict (⊤ : Opens ℂ)) := by
    rw [Opens.coe_top, Measure.restrict_univ]
    exact (ContinuousLinearMap.compL ℝ ℂ ℂ ℝ Complex.reCLM).comp_memLp' hU_mem
  have him_mem :
      MemLp (fun z ↦ Complex.imCLM (hLp z)) (p : ℝ≥0∞) (volume.restrict (⊤ : Opens ℂ)) := by
    rw [Opens.coe_top, Measure.restrict_univ]
    exact Complex.imCLM.comp_memLp' (Lp.memLp hLp)
  have him_U :
      MemLp (fun z ↦ Complex.imCLM.comp (U z)) (p : ℝ≥0∞) (volume.restrict (⊤ : Opens ℂ)) := by
    rw [Opens.coe_top, Measure.restrict_univ]
    exact (ContinuousLinearMap.compL ℝ ℂ ℂ ℝ Complex.imCLM).comp_memLp' hU_mem
  obtain ⟨wRe, hwRe_val, _⟩ := TauCeti.W1p.exists_value_gradient_ae_eq_of_hasWeakFDerivOn
    hre_mem hre_U (hweak_h.clm_comp Complex.reCLM)
  obtain ⟨wIm, hwIm_val, _⟩ := TauCeti.W1p.exists_value_gradient_ae_eq_of_hasWeakFDerivOn
    him_mem him_U (hweak_h.clm_comp Complex.imCLM)
  set α : ℝ≥0 := 1 - (Module.finrank ℝ ℂ : ℝ≥0) / p
  have hα_pos : 0 < α := tsub_pos_of_lt ((div_lt_one (zero_le.trans_lt hdim)).2 hdim)
  have hα_lt1 : α < 1 := by
    have hpos : (0 : ℝ≥0) < (Module.finrank ℝ ℂ : ℝ≥0) / p := by
      rw [Complex.finrank_real_complex]
      exact div_pos two_pos (zero_le.trans_lt hp2)
    exact tsub_lt_self zero_lt_one hpos
  let hRe : ℂ → ℝ := TauCeti.W1p.morreyRepresentative wRe hdim
  let hIm : ℂ → ℝ := TauCeti.W1p.morreyRepresentative wIm hdim
  let h : ℂ → ℂ := fun z ↦ (hRe z : ℂ) + (hIm z : ℂ) * Complex.I
  have hh_cont : Continuous h :=
    (Complex.continuous_ofReal.comp (TauCeti.W1p.continuous_morreyRepresentative wRe hdim)).add
      ((Complex.continuous_ofReal.comp (TauCeti.W1p.continuous_morreyRepresentative wIm hdim)).mul
        continuous_const)
  have hh_ae : (hLp : ℂ → ℂ) =ᵐ[volume] h := by
    have h1 : (fun z ↦ Complex.reCLM (hLp z)) =ᵐ[volume] hRe := by
      have hv : (TauCeti.W1p.value wRe : ℂ → ℝ) =ᵐ[volume] fun z ↦ Complex.reCLM (hLp z) := by
        simpa only [Opens.coe_top, Measure.restrict_univ] using hwRe_val
      exact hv.symm.trans (TauCeti.W1p.value_ae_eq_morreyRepresentative wRe hdim)
    have h2 : (fun z ↦ Complex.imCLM (hLp z)) =ᵐ[volume] hIm := by
      have hv : (TauCeti.W1p.value wIm : ℂ → ℝ) =ᵐ[volume] fun z ↦ Complex.imCLM (hLp z) := by
        simpa only [Opens.coe_top, Measure.restrict_univ] using hwIm_val
      exact hv.symm.trans (TauCeti.W1p.value_ae_eq_morreyRepresentative wIm hdim)
    filter_upwards [h1, h2] with z hrz hiz
    apply Complex.ext
    · simp only [h, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
        Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero]
      exact hrz
    · simp only [h, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, mul_zero,
        Complex.ofReal_re, Complex.I_im, mul_one, zero_add, add_zero]
      exact hiz
  have hh_supp_exact : Function.support h ⊆ closedBall 0 R := by
    intro z hz
    by_contra hnot
    have hopen : IsOpen ((closedBall (0 : ℂ) R)ᶜ ∩ {x : ℂ | h x ≠ 0}) :=
      isClosed_closedBall.isOpen_compl.inter (isOpen_ne_fun hh_cont continuous_const)
    have hpos : 0 < volume ((closedBall (0 : ℂ) R)ᶜ ∩ {x : ℂ | h x ≠ 0}) :=
      hopen.measure_pos volume ⟨z, hnot, hz⟩
    have hzero : volume ((closedBall (0 : ℂ) R)ᶜ ∩ {x : ℂ | h x ≠ 0}) = 0 := by
      have hae0 : ∀ᵐ x ∂volume, x ∉ closedBall (0 : ℂ) R → h x = 0 := by
        filter_upwards [hh_ae, hh_supp] with x hx h0 hxnot
        rw [← hx, h0 hxnot]
      refine measure_mono_null (fun x ⟨hx1, hx2⟩ ↦ ?_) (ae_iff.1 hae0)
      intro himp; exact hx2 (himp hx1)
    exact hpos.ne' hzero
  have hh_cs : HasCompactSupport h :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℂ) R) hh_supp_exact
  -- `h` is globally `α`-Hölder, so `cauchyTransform h` is globally `C¹`.
  have hh_hol : ∃ H : ℝ≥0, HolderWith H α h := by
    have hReH := TauCeti.W1p.holderWith_morreyRepresentative wRe hdim
    have hImH := TauCeti.W1p.holderWith_morreyRepresentative wIm hdim
    set CRe : ℝ≥0 := Real.toNNReal (2 ^ (Module.finrank ℝ ℂ + 1) /
      (Module.finrank ℝ ℂ * volume.real (ball (0 : ℂ) 1)) *
      (Module.finrank ℝ ℂ * volume.real (ball (0 : ℂ) 1) * (p - 1) / (p - Module.finrank ℝ ℂ)) ^
        (1 - 1 / (p : ℝ)) * 2 ^ (1 - Module.finrank ℝ ℂ / (p : ℝ))) * ‖TauCeti.W1p.gradient wRe‖₊
    set CIm : ℝ≥0 := Real.toNNReal (2 ^ (Module.finrank ℝ ℂ + 1) /
      (Module.finrank ℝ ℂ * volume.real (ball (0 : ℂ) 1)) *
      (Module.finrank ℝ ℂ * volume.real (ball (0 : ℂ) 1) * (p - 1) / (p - Module.finrank ℝ ℂ)) ^
        (1 - 1 / (p : ℝ)) * 2 ^ (1 - Module.finrank ℝ ℂ / (p : ℝ))) * ‖TauCeti.W1p.gradient wIm‖₊
    refine ⟨CRe + CIm, fun x y ↦ ?_⟩
    rw [edist_dist, edist_dist,
      ENNReal.ofReal_rpow_of_nonneg dist_nonneg (NNReal.coe_nonneg α),
      ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : ‖(hRe x : ℂ) - (hRe y : ℂ)‖ ≤ (CRe : ℝ) * dist x y ^ (α : ℝ) := by
      have := hReH.dist_le x y
      simpa [hRe, α, Complex.finrank_real_complex, dist_eq_norm, ← Complex.ofReal_sub,
        Complex.norm_real] using this
    have h2 : ‖((hIm x : ℂ) - (hIm y : ℂ)) * Complex.I‖ ≤ (CIm : ℝ) * dist x y ^ (α : ℝ) := by
      have := hImH.dist_le x y
      rw [norm_mul, Complex.norm_I, mul_one]
      simpa [hIm, α, Complex.finrank_real_complex, dist_eq_norm, ← Complex.ofReal_sub,
        Complex.norm_real] using this
    have hsub : h x - h y =
        ((hRe x : ℂ) - (hRe y : ℂ)) + ((hIm x : ℂ) - (hIm y : ℂ)) * Complex.I := by
      simp only [h]; ring
    rw [dist_eq_norm, hsub]
    calc ‖((hRe x : ℂ) - (hRe y : ℂ)) + ((hIm x : ℂ) - (hIm y : ℂ)) * Complex.I‖
        ≤ ‖(hRe x : ℂ) - (hRe y : ℂ)‖ + ‖((hIm x : ℂ) - (hIm y : ℂ)) * Complex.I‖ :=
          norm_add_le _ _
      _ ≤ (CRe : ℝ) * dist x y ^ (α : ℝ) + (CIm : ℝ) * dist x y ^ (α : ℝ) := add_le_add h1 h2
      _ = ((CRe + CIm : ℝ≥0) : ℝ) * dist x y ^ (α : ℝ) := by push_cast; ring
  obtain ⟨H, hH⟩ := hh_hol
  have hT_cd : ContDiff ℝ 1 (TauCeti.cauchyTransform h) := by
    have h0 : ContDiff ℝ (0 : ℕ) h := contDiff_zero.2 hh_cont
    have hH0 : HolderWith H α (iteratedFDeriv ℝ 0 h) := by
      have heq : iteratedFDeriv ℝ 0 h =
          (continuousMultilinearCurryFin0 ℝ ℂ ℂ).symm ∘ h := by
        funext z
        rw [iteratedFDeriv_zero_eq_comp, Function.comp_apply]
      rw [heq]
      exact (continuousMultilinearCurryFin0 ℝ ℂ ℂ).symm.isometry.comp_holderWith hH
    simpa using hh_cs.contDiff_cauchyTransform_of_holderWith_iteratedFDeriv hα_pos hα_lt1 h0 hH0
  have hf_cd : ContDiff ℝ 1 (fun w ↦ w + TauCeti.cauchyTransform h w) := contDiff_id.add hT_cd
  -- Identify `∂̄ f = h` and `∂̄ f = μ ∂ f` everywhere by continuity + a.e. equality.
  have hh_mem : MemLp h (p : ℝ≥0∞) volume := (Lp.memLp hLp).ae_eq hh_ae
  have hT_ae := cauchyTransform_ae_hasFDerivAt hp2' ENNReal.coe_ne_top hh_mem hh_supp_exact
  have hB_eq : TauCeti.beurlingLp (F := ℂ) (p : ℝ≥0∞) hp1 ENNReal.coe_ne_top (hh_mem.toLp h) =
      TauCeti.beurlingLp (F := ℂ) (p : ℝ≥0∞) hp1 ENNReal.coe_ne_top hLp := by
    congr 1
    apply Lp.ext
    exact hh_mem.coeFn_toLp.trans hh_ae.symm
  have hf_ae_fderiv : ∀ᵐ z ∂volume,
      HasFDerivAt (fun w ↦ w + TauCeti.cauchyTransform h w)
        (mrWirtCLM
          (1 + TauCeti.beurlingLp (F := ℂ) (p : ℝ≥0∞) hp1 ENNReal.coe_ne_top (hh_mem.toLp h) z)
          (h z)) z := by
    filter_upwards [hT_ae] with z hz
    have hL_eq : ContinuousLinearMap.id ℝ ℂ +
        mrWirtCLM
          (TauCeti.beurlingLp (F := ℂ) (p : ℝ≥0∞) hp1 ENNReal.coe_ne_top (hh_mem.toLp h) z)
          (h z) =
        mrWirtCLM
          (1 + TauCeti.beurlingLp (F := ℂ) (p : ℝ≥0∞) hp1 ENNReal.coe_ne_top (hh_mem.toLp h) z)
          (h z) := by
      ext v
      simp only [add_apply, ContinuousLinearMap.id_apply, mr_wirtCLM_apply]
      ring
    exact hL_eq ▸ (hasFDerivAt_id z).add hz
  have hf_bar_ae :
      (fun z ↦ planarWirtingerDerivBar (fun w ↦ w + TauCeti.cauchyTransform h w) z) =ᵐ[volume]
      h :=
    hf_ae_fderiv.mono fun _ hfd ↦ (beurling_wirtingerDeriv_of_hasFDerivAt hfd).2
  have hf_bar_cont : Continuous
      (fun z ↦ planarWirtingerDerivBar (fun w ↦ w + TauCeti.cauchyTransform h w) z) := by
    have hfd_cont := hf_cd.continuous_fderiv one_ne_zero
    have heq : (fun z ↦ planarWirtingerDerivBar (fun w ↦ w + TauCeti.cauchyTransform h w) z) =
        fun z ↦ (2 : ℂ)⁻¹ * (fderiv ℝ (fun w ↦ w + TauCeti.cauchyTransform h w) z 1 +
          Complex.I * fderiv ℝ (fun w ↦ w + TauCeti.cauchyTransform h w) z Complex.I) :=
      funext fun z ↦ planarWirtingerDerivBar_eq_fderiv _ z
    rw [heq]
    exact continuous_const.mul ((hfd_cont.clm_apply continuous_const).add
      (continuous_const.mul (hfd_cont.clm_apply continuous_const)))
  have hf_dz_cont : Continuous
      (fun z ↦ planarWirtingerDeriv (fun w ↦ w + TauCeti.cauchyTransform h w) z) := by
    have hfd_cont := hf_cd.continuous_fderiv one_ne_zero
    have heq : (fun z ↦ planarWirtingerDeriv (fun w ↦ w + TauCeti.cauchyTransform h w) z) =
        fun z ↦ (2 : ℂ)⁻¹ * (fderiv ℝ (fun w ↦ w + TauCeti.cauchyTransform h w) z 1 -
          Complex.I * fderiv ℝ (fun w ↦ w + TauCeti.cauchyTransform h w) z Complex.I) :=
      funext fun z ↦ planarWirtingerDeriv_eq_fderiv _ z
    rw [heq]
    exact continuous_const.mul ((hfd_cont.clm_apply continuous_const).sub
      (continuous_const.mul (hfd_cont.clm_apply continuous_const)))
  have hf_bar_all : ∀ z,
      planarWirtingerDerivBar (fun w ↦ w + TauCeti.cauchyTransform h w) z = h z :=
    fun z ↦ congrFun ((hf_bar_cont.ae_eq_iff_eq volume hh_cont).1 hf_bar_ae) z
  have hf_belt_ae :
      (fun z ↦ planarWirtingerDerivBar (fun w ↦ w + TauCeti.cauchyTransform h w) z) =ᵐ[volume]
      (fun z ↦ μ z * planarWirtingerDeriv (fun w ↦ w + TauCeti.cauchyTransform h w) z) := by
    filter_upwards [hf_ae_fderiv, hh_ae, hh_eq] with z hfd hhae hheq
    have ⟨hdz, hdbar⟩ := beurling_wirtingerDeriv_of_hasFDerivAt hfd
    rw [hdbar, hdz, hB_eq, ← hhae, hheq]
  have hf_belt_all : ∀ z,
      planarWirtingerDerivBar (fun w ↦ w + TauCeti.cauchyTransform h w) z =
        μ z * planarWirtingerDeriv (fun w ↦ w + TauCeti.cauchyTransform h w) z :=
    fun z ↦ congrFun
      ((hf_bar_cont.ae_eq_iff_eq volume (hμ_cd.continuous.mul hf_dz_cont)).1 hf_belt_ae) z
  have hf_hol : DifferentiableOn ℂ (fun w ↦ w + TauCeti.cauchyTransform h w) (closedBall 0 R)ᶜ := by
    intro z hz
    have hdiffR : DifferentiableAt ℝ (fun w ↦ w + TauCeti.cauchyTransform h w) z :=
      hf_cd.differentiable one_ne_zero z
    have hμ0 : μ z = 0 := by
      by_contra hne
      exact hz (hμ_supp hne)
    have hbar0 : planarWirtingerDerivBar (fun w ↦ w + TauCeti.cauchyTransform h w) z = 0 := by
      rw [hf_belt_all z, hμ0, zero_mul]
    exact ((differentiableAt_iff_planarWirtingerDerivBar_eq_zero hdiffR).2
      hbar0).differentiableWithinAt
  have hT_tend : Tendsto (TauCeti.cauchyTransform h) (cobounded ℂ) (𝓝 0) :=
    hh_cs.tendsto_cauchyTransform_cobounded (hh_cont.integrable_of_hasCompactSupport hh_cs)
  exact ⟨hLp, h, hh_cont, hh_supp_exact, hh_ae, hh_eq, hf_cd, hf_bar_all, hf_belt_all,
    hf_hol, hT_tend⟩

end

end Complex
