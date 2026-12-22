/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.ConformalGreen
public import PaperLib.Analysis.Complex.UnivalentDistortion.HardySpace
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

import PaperLib.Analysis.Complex.DomainHardy.SubharmonicPullback
import PaperLib.Analysis.Complex.PlanarHarmonicCritical
import PaperLib.Analysis.Complex.UnivalentDistortion.Prawitz
import Mathlib.Analysis.Complex.Harmonic.MeanValue
import Mathlib.Analysis.Complex.Harmonic.Poisson
import Mathlib.Analysis.Complex.Poisson
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.CircleAverage
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.Analysis.Complex.Conformal.Inverse.Function
import TauCeti.Analysis.Complex.Conformal.RiemannMapping.Existence
import TauCeti.Analysis.Complex.Conformal.RiemannMapping.Normalization
import TauCeti.Analysis.Complex.Conformal.RiemannMapping.Uniqueness
import TauCeti.Analysis.PDE.PoissonIntegral.Ball

/-!
# Conformal Domain Hardy Norms, Invariance, and Sharp Sector Thresholds

Develops the conformal domain Hardy $p$-norm power `Complex.domainHardyNormPow`, the basepoint
conformal domain Hardy $p$-norm power `Complex.basedDomainHardyNormPow`, and the domain Hardy
space predicate `Complex.InDomainHardySpace` on planar domains under standard Lean axioms.

## Main declarations

* `Complex.hardyNormPow_comp_rotation`, `Complex.inHardySpace_comp_rotation_iff`: rotational
  invariance of `Complex.hardyNormPow` and `Complex.InHardySpace`.
* `Complex.hardyNormPow_comp_unitDiscAutomorphism_le`,
  `Complex.inHardySpace_comp_unitDiscAutomorphism`: Harnack distortion bound and Möbius invariance
  of `Complex.InHardySpace` for holomorphic functions on the open unit disc.
* `Complex.domainHardyNormPow`, `Complex.domainHardyNormPow_def`,
  `Complex.basedDomainHardyNormPow`, `Complex.basedDomainHardyNormPow_def`,
  `Complex.basedDomainHardyNormPow_eq_hardyNormPow_of_riemannMap`: unbased and basepoint conformal
  domain Hardy $p$-norm powers and independence of the chosen normalized Riemann map.
* `Complex.InDomainHardySpace`, `Complex.inDomainHardySpace_iff`,
  `Complex.inDomainHardySpace_iff_forall_riemannMap`,
  `Complex.inDomainHardySpace_iff_basedDomainHardyNormPow_lt_top`: domain Hardy space membership,
  equivalence across all Riemann maps, and independence of basepoint finiteness.
* `Complex.inDomainHardySpace_of_bounded`, `Complex.inDomainHardySpace_translate_iff`,
  `Complex.inDomainHardySpace_of_lt_half`: membership of bounded simply connected domains,
  unconditional translation invariance, and Prawitz's $p < 1 / 2$ criterion.
* `Complex.inDomainHardySpace_openAngleSector_iff`,
  `Complex.not_inDomainHardySpace_slitPlane_half`, `Complex.koebeFun_image_eq`: exact Hardy
  exponent threshold $p < \pi / \alpha$ on angular sectors, slit-plane sharpness at $p = 1 / 2$,
  and explicit slit-plane image of the Koebe function.

## References

* Greg Markowsky, Clayton McDonald, *Complex analytic proofs of two probabilistic theorems*,
  arXiv:2511.03872 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter InnerProductSpace MeasureTheory Metric Set Topology
open scoped ENNReal Real

namespace Complex

/-! ### Section 1: Rotational and Möbius Invariance of Disc Hardy Spaces -/

section MobiusInvariance

private lemma hardyNormPow_congr_ball {p : ℝ} {f g : ℂ → ℂ}
    (h : EqOn f g (ball (0 : ℂ) 1)) : hardyNormPow p f = hardyNormPow p g := by
  rw [hardyNormPow_def, hardyNormPow_def]
  refine iSup_congr fun r ↦ setLIntegral_congr_fun measurableSet_Ioc fun θ _ ↦ ?_
  have hmem : circleMap 0 r.val θ ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_circleMap_zero, abs_of_pos r.property.1]
    exact r.property.2
  rw [h hmem]

/-- **Rotational invariance of `Complex.hardyNormPow`**: precomposing any function `f : ℂ → ℂ`
with multiplication by a unit complex number `u` (`‖u‖ = 1`) preserves `hardyNormPow p f`. -/
theorem hardyNormPow_comp_rotation {p : ℝ} {f : ℂ → ℂ} {u : ℂ} (hu : ‖u‖ = 1) :
    hardyNormPow p (fun z ↦ f (u * z)) = hardyNormPow p f := by
  let k : ℤ := ⌊u.arg / (2 * π)⌋
  let α : ℝ := u.arg - (k : ℝ) * (2 * π)
  have hα0 : 0 ≤ α := by
    have hfl : (k : ℝ) ≤ u.arg / (2 * π) := Int.floor_le _
    have hmul := (le_div_iff₀ Real.two_pi_pos).mp hfl
    dsimp [α]; linarith
  have hα2pi : α < 2 * π := by
    have hfl : u.arg / (2 * π) < (k : ℝ) + 1 := Int.lt_floor_add_one _
    have hmul := (div_lt_iff₀ Real.two_pi_pos).mp hfl
    dsimp [α]; linarith
  have hu_exp : Complex.exp ((α : ℂ) * I) = u := by
    have h1 := Complex.norm_mul_exp_arg_mul_I u
    rw [hu, Complex.ofReal_one, one_mul] at h1
    rw [← h1]
    have harg : (u.arg : ℂ) * I = (α : ℂ) * I + (k : ℂ) * (2 * π * I) := by
      dsimp [α]; push_cast; ring
    rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  rw [hardyNormPow_def, hardyNormPow_def]
  refine iSup_congr fun r ↦ ?_
  let g : ℝ → ℝ≥0∞ := fun θ ↦ ‖f (circleMap 0 r.val θ)‖ₑ ^ p
  have hg_per : ∀ θ : ℝ, g (θ + 2 * π) = g θ := fun θ ↦ by
    dsimp [g]; rw [periodic_circleMap]
  have hcm : ∀ θ : ℝ, u * circleMap 0 r.val θ = circleMap 0 r.val (θ + α) := fun θ ↦ by
    rw [circleMap, circleMap, zero_add, zero_add, ← hu_exp, Complex.ofReal_add, add_mul,
      Complex.exp_add]
    ring
  have hrew : (∫⁻ θ in Ioc (0 : ℝ) (2 * π), ‖f (u * circleMap 0 r.val θ)‖ₑ ^ p) =
      ∫⁻ θ in Ioc (0 : ℝ) (2 * π), g (θ + α) :=
    setLIntegral_congr_fun measurableSet_Ioc fun θ _ ↦ by dsimp [g]; rw [hcm]
  rw [hrew]
  have hsplit1 : Ioc (0 : ℝ) (2 * π) = Ioc 0 (2 * π - α) ∪ Ioc (2 * π - α) (2 * π) :=
    (Ioc_union_Ioc_eq_Ioc (by linarith) (by linarith)).symm
  have hsplit2 : Ioc (0 : ℝ) (2 * π) = Ioc 0 α ∪ Ioc α (2 * π) :=
    (Ioc_union_Ioc_eq_Ioc hα0 hα2pi.le).symm
  have h1 : (∫⁻ θ in Ioc (0 : ℝ) (2 * π - α), g (θ + α)) = ∫⁻ θ in Ioc α (2 * π), g θ := by
    have hpre : (· + α) ⁻¹' Ioc α (2 * π) = Ioc 0 (2 * π - α) := by
      ext θ
      simp only [mem_preimage, mem_Ioc]
      constructor <;> intro ⟨a, b⟩ <;> exact ⟨by linarith, by linarith⟩
    rw [← hpre]
    exact (measurePreserving_add_right volume α).setLIntegral_comp_preimage_emb
      (Homeomorph.addRight α).measurableEmbedding g (Ioc α (2 * π))
  have h2 : (∫⁻ θ in Ioc (2 * π - α) (2 * π), g (θ + α)) = ∫⁻ θ in Ioc 0 α, g θ := by
    have hshift : (∫⁻ θ in Ioc (2 * π - α) (2 * π), g (θ + α)) =
        ∫⁻ θ in Ioc (2 * π - α) (2 * π), g (θ + (α - 2 * π)) :=
      setLIntegral_congr_fun measurableSet_Ioc fun θ _ ↦ by
        rw [← hg_per (θ + (α - 2 * π))]
        congr 1; ring
    have hpre : (· + (α - 2 * π)) ⁻¹' Ioc 0 α = Ioc (2 * π - α) (2 * π) := by
      ext θ
      simp only [mem_preimage, mem_Ioc]
      constructor <;> intro ⟨a, b⟩ <;> exact ⟨by linarith, by linarith⟩
    rw [hshift, ← hpre]
    exact (measurePreserving_add_right volume (α - 2 * π)).setLIntegral_comp_preimage_emb
      (Homeomorph.addRight (α - 2 * π)).measurableEmbedding g (Ioc 0 α)
  calc
    ∫⁻ θ in Ioc (0 : ℝ) (2 * π), g (θ + α)
      = (∫⁻ θ in Ioc 0 (2 * π - α), g (θ + α)) +
          ∫⁻ θ in Ioc (2 * π - α) (2 * π), g (θ + α) := by
        rw [hsplit1, lintegral_union measurableSet_Ioc (Ioc_disjoint_Ioc_of_le le_rfl)]
    _ = (∫⁻ θ in Ioc 0 α, g θ) + ∫⁻ θ in Ioc α (2 * π), g θ := by rw [h1, h2, add_comm]
    _ = ∫⁻ θ in Ioc (0 : ℝ) (2 * π), g θ := by
        rw [hsplit2, lintegral_union measurableSet_Ioc (Ioc_disjoint_Ioc_of_le le_rfl)]

/-- **Rotational invariance of `Complex.InHardySpace`**: for `‖u‖ = 1`, `z ↦ f (u * z)` lies in
`InHardySpace p` if and only if `f` does. -/
theorem inHardySpace_comp_rotation_iff {p : ℝ} {f : ℂ → ℂ} {u : ℂ} (hu : ‖u‖ = 1) :
    InHardySpace p (fun z ↦ f (u * z)) ↔ InHardySpace p f := by
  rw [inHardySpace_iff, inHardySpace_iff, hardyNormPow_comp_rotation hu]

private lemma circleAverage_norm_rpow_comp_mapsTo_ball_le {f Φ : ℂ → ℂ} {p M r : ℝ}
    (hp : 0 < p) (hf_diff : DifferentiableOn ℂ f (ball 0 1)) (hf : InHardySpace p f)
    (hΦ_diff : DifferentiableOn ℂ Φ (ball 0 1)) (hΦ_maps : MapsTo Φ (ball 0 1) (ball 0 1))
    (hM : ‖Φ 0‖ ≤ M) (hM1 : M < 1) (hr : r ∈ Ioo (0 : ℝ) 1) :
    Real.circleAverage (fun z ↦ ‖f (Φ z)‖ ^ p) 0 r ≤
      ((1 + M) / (1 - M)) * ((2 * π)⁻¹ * (hardyNormPow p f).toReal) := by
  let s : ℂ → ℝ := fun w ↦ ‖f w‖ ^ p
  have hs_sub : TauCeti.SubharmonicOn s (ball 0 1) :=
    subharmonicOn_norm_rpow isOpen_ball hf_diff hp
  have hcb_sub : closedBall (0 : ℂ) r ⊆ ball 0 1 := closedBall_subset_ball hr.2
  obtain ⟨z₁, hz₁, hz₁_max⟩ := (isCompact_closedBall (0 : ℂ) r).exists_isMaxOn
    ⟨0, mem_closedBall_self hr.1.le⟩ (hΦ_diff.continuousOn.norm.mono hcb_sub)
  let m : ℝ := max M ‖Φ z₁‖
  have hm_lt : m < 1 := max_lt hM1 (mem_ball_zero_iff.mp (hΦ_maps (hcb_sub hz₁)))
  have hm_ge : ‖Φ 0‖ ≤ m := hM.trans (le_max_left _ _)
  have hR_bound : ∀ R : ℝ, R ∈ Ioo m 1 →
      Real.circleAverage (fun z ↦ ‖f (Φ z)‖ ^ p) 0 r ≤
        ((R + M) / (R - M)) * ((2 * π)⁻¹ * (hardyNormPow p f).toReal) := fun R hR ↦ by
    have hR_pos : 0 < R := (norm_nonneg (Φ 0)).trans_lt (hm_ge.trans_lt hR.1)
    have hcbR_sub : closedBall (0 : ℂ) R ⊆ ball 0 1 := closedBall_subset_ball hR.2
    obtain ⟨H, hH_harm, hH_cont, hH_eq⟩ :=
      TauCeti.exists_harmonicOnNhd_ball_continuousOn_closedBall_eqOn_sphere
        (hs_sub.continuousOn.mono (sphere_subset_closedBall.trans hcbR_sub))
    have hs_le_H : ∀ w ∈ closedBall (0 : ℂ) R, s w ≤ H w :=
      (hs_sub.mono (ball_subset_closedBall.trans hcbR_sub)).le_of_le_sphere
        (hs_sub.continuousOn.mono hcbR_sub) hH_harm hH_cont (fun w hw ↦ (hH_eq hw).ge)
    let U : Set ℂ := ball (0 : ℂ) 1 ∩ {z : ℂ | ‖Φ z‖ < R}
    have hU_open : IsOpen U :=
      hΦ_diff.continuousOn.norm.isOpen_inter_preimage isOpen_ball isOpen_Iio
    have hcb_U : closedBall (0 : ℂ) r ⊆ U := fun z hz ↦
      ⟨hcb_sub hz, (hz₁_max hz).trans_lt ((le_max_right M ‖Φ z₁‖).trans_lt hR.1)⟩
    have hU_maps : MapsTo Φ U (ball 0 R) := fun z hz ↦ mem_ball_zero_iff.mpr hz.2
    have hHΦ_harm : HarmonicOnNhd (H ∘ Φ) U :=
      Complex.harmonicOnNhd_comp_differentiableOn hU_open (hΦ_diff.mono inter_subset_left)
        hU_maps hH_harm
    have hci_lhs : CircleIntegrable (fun z ↦ ‖f (Φ z)‖ ^ p) 0 r :=
      (((hs_sub.continuousOn.comp hΦ_diff.continuousOn hΦ_maps).mono hcb_sub).mono
        sphere_subset_closedBall).circleIntegrable hr.1.le
    have hci_rhs : CircleIntegrable (H ∘ Φ) 0 r :=
      ((hHΦ_harm.mono hcb_U).contDiffOn.continuousOn.mono
        sphere_subset_closedBall).circleIntegrable hr.1.le
    have havg1 : Real.circleAverage (fun z ↦ ‖f (Φ z)‖ ^ p) 0 r ≤
        Real.circleAverage (H ∘ Φ) 0 r :=
      Real.circleAverage_mono hci_lhs hci_rhs fun z hz ↦
        hs_le_H (Φ z) (ball_subset_closedBall (hU_maps (hcb_U (sphere_subset_closedBall
          (by simpa [abs_of_pos hr.1] using hz)))))
    have hΦ0_ball : Φ 0 ∈ ball (0 : ℂ) R := mem_ball_zero_iff.mpr (hm_ge.trans_lt hR.1)
    have hpois : H (Φ 0) =
        Real.circleAverage ((Complex.re ∘ herglotzRieszKernel 0 (Φ 0)) • H) 0 R :=
      ((HarmonicContOnCl.mk_ball hH_harm hH_cont).circleAverage_re_herglotzRieszKernel_smul
        hΦ0_ball).symm
    have hci_H : CircleIntegrable H 0 R :=
      (hH_cont.mono sphere_subset_closedBall).circleIntegrable hR_pos.le
    have hci_pois : CircleIntegrable ((Complex.re ∘ herglotzRieszKernel 0 (Φ 0)) • H) 0 R := by
      have hker_eq : (Complex.re ∘ herglotzRieszKernel 0 (Φ 0)) =
          fun ζ : ℂ ↦ ((ζ + Φ 0) / (ζ - Φ 0)).re := by
        ext ζ; simp [herglotzRieszKernel_fun_def]
      rw [hker_eq]
      refine hci_H.continuousOn_smul (Complex.continuous_re.comp_continuousOn
        ((continuous_id.add continuous_const).continuousOn.div
          (continuous_id.sub continuous_const).continuousOn fun ζ hζ ↦ ?_))
      have hζn : ‖ζ‖ = R := by
        simpa [abs_of_pos hR_pos] using mem_sphere_zero_iff_norm.mp hζ
      have hΦn : ‖Φ 0‖ < R := mem_ball_zero_iff.mp hΦ0_ball
      exact sub_ne_zero.mpr fun heq ↦ by linarith [heq ▸ hζn]
    have havg3 : Real.circleAverage ((Complex.re ∘ herglotzRieszKernel 0 (Φ 0)) • H) 0 R ≤
        ((R + M) / (R - M)) * Real.circleAverage H 0 R := by
      rw [← smul_eq_mul, ← Real.circleAverage_smul]
      refine Real.circleAverage_mono hci_pois (hci_H.smul _) fun ζ hζ ↦ ?_
      rw [abs_of_pos hR_pos] at hζ
      have hpk_le : ((ζ + Φ 0) / (ζ - Φ 0)).re ≤ (R + M) / (R - M) := by
        have h1 : ((ζ + Φ 0) / (ζ - Φ 0)).re ≤ (R + ‖Φ 0‖) / (R - ‖Φ 0‖) := by
          simpa using re_herglotzRieszKernel_le hζ hΦ0_ball
        have hRM_pos : 0 < R - M := sub_pos.mpr ((le_max_left M ‖Φ z₁‖).trans_lt hR.1)
        have hnum_nn : 0 ≤ R + M := by linarith [hR_pos, norm_nonneg (Φ 0), hM]
        exact h1.trans (div_le_div₀ hnum_nn (by linarith) hRM_pos (by linarith))
      have hH_nn : 0 ≤ H ζ := by rw [hH_eq hζ]; exact Real.rpow_nonneg (norm_nonneg _) p
      simpa [herglotzRieszKernel_fun_def] using mul_le_mul_of_nonneg_right hpk_le hH_nn
    have havg4 : Real.circleAverage H 0 R ≤ (2 * π)⁻¹ * (hardyNormPow p f).toReal := by
      have hcongr : Real.circleAverage H 0 R = Real.circleAverage s 0 R :=
        Real.circleAverage_congr_sphere fun ζ hζ ↦
          hH_eq (by simpa [abs_of_pos hR_pos] using hζ)
      rw [hcongr, Real.circleAverage_def, smul_eq_mul]
      have hdim := diskIntegralMeanPow_eq_ofReal_integral hR_pos.le hp
        (hf_diff.continuousOn.mono (sphere_subset_closedBall.trans hcbR_sub))
      have hint_nn : 0 ≤ (2 * π)⁻¹ * ∫ θ in (0 : ℝ)..(2 * π), ‖f (circleMap 0 R θ)‖ ^ p :=
        mul_nonneg (inv_nonneg.mpr Real.two_pi_pos.le)
          (intervalIntegral.integral_nonneg Real.two_pi_pos.le fun _ _ ↦
            Real.rpow_nonneg (norm_nonneg _) p)
      have hdim_le : ENNReal.ofReal (2 * π) * diskIntegralMeanPow f p R ≤ hardyNormPow p f := by
        rw [two_pi_mul_diskIntegralMeanPow, hardyNormPow_def]
        exact le_iSup (fun x : Ioo (0 : ℝ) 1 ↦
          ∫⁻ θ in Ioc (0 : ℝ) (2 * π), ‖f (circleMap 0 x.val θ)‖ₑ ^ p) ⟨R, ⟨hR_pos, hR.2⟩⟩
      have htoReal := ENNReal.toReal_mono hf.hardyNormPow_lt_top.ne hdim_le
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal Real.two_pi_pos.le, hdim,
        ENNReal.toReal_ofReal hint_nn] at htoReal
      have h2pi_inv : (2 * π)⁻¹ * ((2 * π) * ((2 * π)⁻¹ * ∫ θ in (0 : ℝ)..(2 * π),
          ‖f (circleMap 0 R θ)‖ ^ p)) ≤ (2 * π)⁻¹ * (hardyNormPow p f).toReal :=
        mul_le_mul_of_nonneg_left htoReal (inv_nonneg.mpr Real.two_pi_pos.le)
      rwa [inv_mul_cancel_left₀ Real.two_pi_pos.ne'] at h2pi_inv
    have hRM_nn : 0 ≤ (R + M) / (R - M) := by
      have h1 : 0 ≤ M := (norm_nonneg (Φ 0)).trans hM
      have h2 : M < R := (le_max_left M ‖Φ z₁‖).trans_lt hR.1
      positivity
    have hcb_U_abs : closedBall (0 : ℂ) |r| ⊆ U := by rwa [abs_of_pos hr.1]
    calc Real.circleAverage (fun z ↦ ‖f (Φ z)‖ ^ p) 0 r
        ≤ Real.circleAverage (H ∘ Φ) 0 r := havg1
      _ = H (Φ 0) := (hHΦ_harm.mono hcb_U_abs).circleAverage_eq
      _ = Real.circleAverage ((Complex.re ∘ herglotzRieszKernel 0 (Φ 0)) • H) 0 R := hpois
      _ ≤ ((R + M) / (R - M)) * Real.circleAverage H 0 R := havg3
      _ ≤ ((R + M) / (R - M)) * ((2 * π)⁻¹ * (hardyNormPow p f).toReal) :=
        mul_le_mul_of_nonneg_left havg4 hRM_nn
  have h1M_ne : (1 : ℝ) - M ≠ 0 := sub_ne_zero.mpr hM1.ne'
  have hid : Tendsto (fun R : ℝ ↦ R) (𝓝[<] (1 : ℝ)) (𝓝 (1 : ℝ)) :=
    continuous_id.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have htend : Tendsto
      (fun R : ℝ ↦ ((R + M) / (R - M)) * ((2 * π)⁻¹ * (hardyNormPow p f).toReal))
      (𝓝[<] (1 : ℝ))
      (𝓝 (((1 + M) / (1 - M)) * ((2 * π)⁻¹ * (hardyNormPow p f).toReal))) :=
    ((hid.add_const M).div (hid.sub_const M) h1M_ne).mul_const _
  exact ge_of_tendsto htend (eventually_of_mem (Ioo_mem_nhdsLT hm_lt) fun R hR ↦ hR_bound R hR)

/-- **Harnack distortion bound for `Complex.hardyNormPow` under unit-disc automorphisms**: for
holomorphic `f` on `Metric.ball 0 1`, `0 < p`, `‖u‖ = 1`, and `‖a‖ < 1`, precomposing with
`z ↦ u * (z - a) / (1 - starRingEnd ℂ a * z)` scales `hardyNormPow p f` by at most
`(1 + ‖a‖) / (1 - ‖a‖)`. -/
theorem hardyNormPow_comp_unitDiscAutomorphism_le {f : ℂ → ℂ} {p : ℝ} (hp : 0 < p)
    (hf_diff : DifferentiableOn ℂ f (Metric.ball 0 1))
    {u a : ℂ} (hu : ‖u‖ = 1) (ha : ‖a‖ < 1) :
    hardyNormPow p (fun z ↦ f (u * (z - a) / (1 - starRingEnd ℂ a * z))) ≤
      ENNReal.ofReal ((1 + ‖a‖) / (1 - ‖a‖)) * hardyNormPow p f := by
  have hfac_pos : 0 < (1 + ‖a‖) / (1 - ‖a‖) := div_pos (by positivity) (sub_pos.mpr ha)
  by_cases htop : hardyNormPow p f = ⊤
  · rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hfac_pos).ne']
    exact le_top
  have hf : InHardySpace p f := inHardySpace_iff.mpr ⟨hp, lt_top_iff_ne_top.mpr htop⟩
  let Φ : ℂ → ℂ := fun z ↦ u * (z - a) / (1 - starRingEnd ℂ a * z)
  have hden_ne : ∀ z ∈ ball (0 : ℂ) 1, 1 - starRingEnd ℂ a * z ≠ 0 := fun z hz ↦
    TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one (mem_ball_zero_iff.mp hz).le ha
  have hΦ_diff : DifferentiableOn ℂ Φ (ball 0 1) :=
    ((differentiableOn_id.sub_const a).const_mul u).div
      ((differentiableOn_const 1).sub (differentiableOn_id.const_mul (starRingEnd ℂ a))) hden_ne
  have hΦ_maps : MapsTo Φ (ball 0 1) (ball 0 1) := fun z hz ↦ by
    rw [mem_ball_zero_iff]
    have hph := TauCeti.pseudoHyperbolicExpr_lt_one_of_mem_ball hz (mem_ball_zero_iff.mpr ha)
    have heq : ‖Φ z‖ = TauCeti.pseudoHyperbolicExpr z a := by
      dsimp [Φ]
      rw [norm_div, norm_mul, hu, one_mul, TauCeti.pseudoHyperbolicExpr_eq_norm_div_norm]
    rwa [heq]
  have hΦ0 : ‖Φ 0‖ ≤ ‖a‖ := by simp [Φ, hu]
  rw [hardyNormPow_def]
  refine iSup_le fun r ↦ ?_
  have havg :=
    circleAverage_norm_rpow_comp_mapsTo_ball_le hp hf_diff hf hΦ_diff hΦ_maps hΦ0 ha r.property
  have hcont : Continuous (fun θ : ℝ ↦ ‖f (Φ (circleMap 0 r.val θ))‖ ^ p) := by
    have hmem : ∀ θ : ℝ, circleMap 0 r.val θ ∈ ball (0 : ℂ) 1 := fun θ ↦ by
      rw [mem_ball_zero_iff, norm_circleMap_zero, abs_of_pos r.property.1]; exact r.property.2
    exact ((hf_diff.continuousOn.comp hΦ_diff.continuousOn hΦ_maps).comp_continuous
      (continuous_circleMap 0 r.val) hmem).norm.rpow_const fun _ ↦ Or.inr hp.le
  have hint :
      IntegrableOn (fun θ : ℝ ↦ ‖f (Φ (circleMap 0 r.val θ))‖ ^ p) (Ioc 0 (2 * π)) volume :=
    (hcont.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  rw [Real.circleAverage_def, smul_eq_mul, inv_mul_le_iff₀ Real.two_pi_pos] at havg
  have hcancel : 2 * π * (((1 + ‖a‖) / (1 - ‖a‖)) * ((2 * π)⁻¹ * (hardyNormPow p f).toReal)) =
      ((1 + ‖a‖) / (1 - ‖a‖)) * (hardyNormPow p f).toReal := by
    field_simp [Real.two_pi_pos.ne']
  rw [hcancel] at havg
  have hlint : ∫⁻ θ in Ioc (0 : ℝ) (2 * π), ‖f (Φ (circleMap 0 r.val θ))‖ₑ ^ p =
      ENNReal.ofReal (∫ θ in (0 : ℝ)..(2 * π), ‖f (Φ (circleMap 0 r.val θ))‖ ^ p) := by
    rw [intervalIntegral.integral_of_le Real.two_pi_pos.le,
      ofReal_integral_eq_lintegral_ofReal hint
        (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p)]
    refine setLIntegral_congr_fun measurableSet_Ioc fun θ _ ↦ ?_
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le]
  rw [hlint, ← ENNReal.ofReal_toReal htop, ← ENNReal.ofReal_mul hfac_pos.le]
  exact ENNReal.ofReal_le_ofReal havg

/-- **Möbius invariance of $H^p(\mathbb{D})$**: if `f ∈ InHardySpace p` is holomorphic on
`Metric.ball 0 1`, `‖u‖ = 1`, and `‖a‖ < 1`, then
`z ↦ f (u * (z - a) / (1 - starRingEnd ℂ a * z))` also lies in `InHardySpace p`. -/
theorem inHardySpace_comp_unitDiscAutomorphism {f : ℂ → ℂ} {p : ℝ}
    (hf_diff : DifferentiableOn ℂ f (Metric.ball 0 1)) (hf : InHardySpace p f)
    {u a : ℂ} (hu : ‖u‖ = 1) (ha : ‖a‖ < 1) :
    InHardySpace p (fun z ↦ f (u * (z - a) / (1 - starRingEnd ℂ a * z))) :=
  inHardySpace_iff.mpr ⟨hf.pos,
    (hardyNormPow_comp_unitDiscAutomorphism_le hf.pos hf_diff hu ha).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.hardyNormPow_lt_top)⟩

end MobiusInvariance

/-! ### Section 2: Conformal Domain Hardy Norms and Basepoint Independence -/

section DomainHardy

/-- Unbased conformal domain Hardy $p$-norm power: the infimum of `hardyNormPow p φ` over all
holomorphic bijections `φ : Metric.ball 0 1 → W` (returning `⊤` if no such map exists or none
lies in $H^p(\mathbb{D})$). -/
def domainHardyNormPow (p : ℝ) (W : Set ℂ) : ℝ≥0∞ :=
  ⨅ (φ : ℂ → ℂ) (_ : DifferentiableOn ℂ φ (Metric.ball 0 1))
    (_ : Set.InjOn φ (Metric.ball 0 1)) (_ : φ '' Metric.ball 0 1 = W),
    hardyNormPow p φ

/-- Definitional expansion of `Complex.domainHardyNormPow`. -/
theorem domainHardyNormPow_def (p : ℝ) (W : Set ℂ) :
    domainHardyNormPow p W =
      ⨅ (φ : ℂ → ℂ) (_ : DifferentiableOn ℂ φ (Metric.ball 0 1))
        (_ : Set.InjOn φ (Metric.ball 0 1)) (_ : φ '' Metric.ball 0 1 = W),
        hardyNormPow p φ := by
  rfl

/-- Basepoint conformal domain Hardy $p$-norm power at `a`: the infimum of `hardyNormPow p φ` over
all holomorphic bijections `φ : Metric.ball 0 1 → W` satisfying `φ 0 = a`. -/
def basedDomainHardyNormPow (p : ℝ) (W : Set ℂ) (a : ℂ) : ℝ≥0∞ :=
  ⨅ (φ : ℂ → ℂ) (_ : DifferentiableOn ℂ φ (Metric.ball 0 1))
    (_ : Set.InjOn φ (Metric.ball 0 1)) (_ : φ '' Metric.ball 0 1 = W) (_ : φ 0 = a),
    hardyNormPow p φ

/-- Definitional expansion of `Complex.basedDomainHardyNormPow`. -/
theorem basedDomainHardyNormPow_def (p : ℝ) (W : Set ℂ) (a : ℂ) :
    basedDomainHardyNormPow p W a =
      ⨅ (φ : ℂ → ℂ) (_ : DifferentiableOn ℂ φ (Metric.ball 0 1))
        (_ : Set.InjOn φ (Metric.ball 0 1)) (_ : φ '' Metric.ball 0 1 = W) (_ : φ 0 = a),
        hardyNormPow p φ := by
  rfl

private lemma invFunOn_riemannMap_props {W : Set ℂ} {φ : ℂ → ℂ}
    (hφ : DifferentiableOn ℂ φ (ball 0 1)) (hinj : InjOn φ (ball 0 1))
    (him : φ '' ball 0 1 = W) :
    DifferentiableOn ℂ (Function.invFunOn φ (ball 0 1)) W ∧
      BijOn φ (ball 0 1) W ∧ BijOn (Function.invFunOn φ (ball 0 1)) W (ball 0 1) := by
  have hdiff : DifferentiableOn ℂ (Function.invFunOn φ (ball 0 1)) W := by
    have h := DifferentiableOn.invFunOn hφ isOpen_ball hinj
    rwa [him] at h
  have hbij : BijOn φ (ball 0 1) W :=
    ⟨him ▸ mapsTo_image φ (ball 0 1), hinj, him ▸ surjOn_image _ _⟩
  exact ⟨hdiff, hbij, hbij.symm ⟨hbij.surjOn.rightInvOn_invFunOn, hinj.leftInvOn_invFunOn⟩⟩

/-- **Independence of the chosen basepoint Riemann map**: if `φ : Metric.ball 0 1 → W` is a
holomorphic bijection onto an open set `W ⊆ ℂ` with `φ 0 = a`, then
`basedDomainHardyNormPow p W a = hardyNormPow p φ`. -/
theorem basedDomainHardyNormPow_eq_hardyNormPow_of_riemannMap {p : ℝ} {W : Set ℂ} {a : ℂ}
    {φ : ℂ → ℂ} (hW_open : IsOpen W) (hφ : DifferentiableOn ℂ φ (Metric.ball 0 1))
    (hinj : Set.InjOn φ (Metric.ball 0 1)) (him : φ '' Metric.ball 0 1 = W) (hφ0 : φ 0 = a) :
    basedDomainHardyNormPow p W a = hardyNormPow p φ := by
  refine le_antisymm ?_ ?_
  · rw [basedDomainHardyNormPow_def]
    exact iInf_le_of_le φ (iInf_le_of_le hφ (iInf_le_of_le hinj
      (iInf_le_of_le him (iInf_le _ hφ0))))
  · rw [basedDomainHardyNormPow_def]
    refine le_iInf fun ψ ↦ le_iInf fun hψ ↦ le_iInf fun hψ_inj ↦
      le_iInf fun hψ_im ↦ le_iInf fun hψ0 ↦ ?_
    obtain ⟨hf_diff, _, hfbij_inv⟩ := invFunOn_riemannMap_props hφ hinj him
    obtain ⟨hg_diff, hbij_ψ, hgbij_inv⟩ := invFunOn_riemannMap_props hψ hψ_inj hψ_im
    have h0_ball : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self zero_lt_one
    have ha_mem : a ∈ W := him ▸ hφ0 ▸ mem_image_of_mem φ h0_ball
    have hf0 : Function.invFunOn φ (ball 0 1) a = 0 := by
      rw [← hφ0]; exact hinj.leftInvOn_invFunOn h0_ball
    have hg0 : Function.invFunOn ψ (ball 0 1) a = 0 := by
      rw [← hψ0]; exact hψ_inj.leftInvOn_invFunOn h0_ball
    obtain ⟨u, heq⟩ := TauCeti.exists_eqOn_const_mul_of_image_eq_ball_of_apply_eq_zero
      hW_open hf_diff hg_diff hfbij_inv.injOn hgbij_inv.injOn
      hfbij_inv.image_eq hgbij_inv.image_eq ha_mem hf0 hg0
    let uℂ : ℂ := (u : ℂ)
    have hφ_eq : EqOn φ (fun z ↦ ψ (uℂ * z)) (ball 0 1) := fun z hz ↦ by
      have hw : φ z ∈ W := him ▸ mem_image_of_mem φ hz
      have hgw : Function.invFunOn ψ (ball 0 1) (φ z) = uℂ * z := by
        have h1 := heq hw
        dsimp only at h1
        rwa [hinj.leftInvOn_invFunOn hz] at h1
      dsimp only
      rw [← hgw, hbij_ψ.surjOn.rightInvOn_invFunOn hw]
    rw [hardyNormPow_congr_ball hφ_eq, hardyNormPow_comp_rotation (Circle.norm_coe u)]

/-- Membership in the domain Hardy space $H^p(W)$ (`0 < p ∧ domainHardyNormPow p W < ⊤`). -/
def InDomainHardySpace (p : ℝ) (W : Set ℂ) : Prop :=
  0 < p ∧ domainHardyNormPow p W < ⊤

/-- Membership characterization for `Complex.InDomainHardySpace`. -/
@[simp, grind =]
theorem inDomainHardySpace_iff {p : ℝ} {W : Set ℂ} :
    InDomainHardySpace p W ↔ 0 < p ∧ domainHardyNormPow p W < ⊤ := by
  rfl

private lemma domainHardyNormPow_le_of_riemannMap {p : ℝ} {W : Set ℂ} {φ : ℂ → ℂ}
    (hφ : DifferentiableOn ℂ φ (Metric.ball 0 1)) (hinj : Set.InjOn φ (Metric.ball 0 1))
    (him : φ '' Metric.ball 0 1 = W) :
    domainHardyNormPow p W ≤ hardyNormPow p φ := by
  rw [domainHardyNormPow_def]
  exact iInf_le_of_le φ (iInf_le_of_le hφ (iInf_le_of_le hinj (iInf_le _ him)))

private lemma exists_riemannMap_hardyNormPow_lt_top {p : ℝ} {W : Set ℂ}
    (hlt : domainHardyNormPow p W < ⊤) :
    ∃ (φ : ℂ → ℂ) (_ : DifferentiableOn ℂ φ (ball 0 1)) (_ : InjOn φ (ball 0 1))
      (_ : φ '' ball 0 1 = W), hardyNormPow p φ < ⊤ := by
  by_contra hnot
  push Not at hnot
  have htop : domainHardyNormPow p W = ⊤ := by
    rw [domainHardyNormPow_def]
    exact le_antisymm le_top (le_iInf fun ψ ↦ le_iInf fun h1 ↦ le_iInf fun h2 ↦
      le_iInf fun h3 ↦ hnot ψ h1 h2 h3)
  exact hlt.ne htop

/-- **Equivalence across Riemann maps**: on a simply connected proper open domain `W ⊂ ℂ`,
`InDomainHardySpace p W` holds if and only if *every* conformal map `φ : Metric.ball 0 1 → W`
belongs to `InHardySpace p`. -/
theorem inDomainHardySpace_iff_forall_riemannMap {p : ℝ} {W : Set ℂ} (hp : 0 < p)
    (hW_open : IsOpen W) (hW_sc : IsSimplyConnected W) (hW_ne_univ : W ≠ Set.univ) :
    InDomainHardySpace p W ↔
      ∀ {φ : ℂ → ℂ}, DifferentiableOn ℂ φ (Metric.ball 0 1) →
        Set.InjOn φ (Metric.ball 0 1) → φ '' Metric.ball 0 1 = W → InHardySpace p φ := by
  constructor
  · intro hWp φ hφ hinj him
    obtain ⟨φ₀, hφ₀, hinj₀, him₀, hlt₀⟩ := exists_riemannMap_hardyNormPow_lt_top hWp.2
    have hφ₀_in : InHardySpace p φ₀ := inHardySpace_iff.mpr ⟨hp, hlt₀⟩
    obtain ⟨hf_diff, _, hfbij_inv⟩ := invFunOn_riemannMap_props hφ hinj him
    obtain ⟨hg_diff, hbij₀, hgbij_inv⟩ := invFunOn_riemannMap_props hφ₀ hinj₀ him₀
    obtain ⟨u, a, heq⟩ := TauCeti.exists_eqOn_unitDiscStandardAutomorphismFormula_comp
      hW_open hf_diff hg_diff hfbij_inv.injOn hgbij_inv.injOn
      hfbij_inv.image_eq hgbij_inv.image_eq
    let Φ₀ : ℂ → ℂ := fun z ↦ (u : ℂ) * ((z - (a : ℂ)) / (1 - starRingEnd ℂ (a : ℂ) * z))
    have hcomp_in : InHardySpace p (fun z ↦ φ₀ (Φ₀ z)) := by
      have h := inHardySpace_comp_unitDiscAutomorphism hφ₀ hφ₀_in
        (Circle.norm_coe u) a.norm_lt_one
      refine (inHardySpace_iff_of_norm_eq fun z _ ↦ ?_).mp h
      dsimp [Φ₀]; rw [mul_div_assoc]
    refine (inHardySpace_iff_of_norm_eq fun z hz ↦ ?_).mp hcomp_in
    have hw : φ z ∈ W := him ▸ mem_image_of_mem φ hz
    have hgw : Function.invFunOn φ₀ (ball 0 1) (φ z) = Φ₀ z := by
      simpa [Φ₀, hinj.leftInvOn_invFunOn hz] using heq hw
    rw [← hgw, hbij₀.surjOn.rightInvOn_invFunOn hw]
  · intro hall
    obtain ⟨f, hfbij, _, hinvd, hleft, hright⟩ :=
      TauCeti.exists_bijOn_ball_differentiableOn_invFunOn hW_open hW_sc hW_ne_univ
    have hφ_bij : BijOn (Function.invFunOn f W) (ball 0 1) W := hfbij.symm ⟨hright, hleft⟩
    have hφ_in : InHardySpace p (Function.invFunOn f W) :=
      hall hinvd hφ_bij.injOn hφ_bij.image_eq
    exact ⟨hp, (domainHardyNormPow_le_of_riemannMap hinvd hφ_bij.injOn hφ_bij.image_eq).trans_lt
      hφ_in.hardyNormPow_lt_top⟩

/-- **Basepoint finiteness independence**: on a simply connected proper open domain `W ⊂ ℂ` and
for any basepoint `a ∈ W`, `InDomainHardySpace p W` holds if and only if `0 < p` and
`basedDomainHardyNormPow p W a < ⊤`. -/
theorem inDomainHardySpace_iff_basedDomainHardyNormPow_lt_top {p : ℝ} {W : Set ℂ} {a : ℂ}
    (hW_open : IsOpen W) (hW_sc : IsSimplyConnected W) (hW_ne_univ : W ≠ Set.univ)
    (ha : a ∈ W) :
    InDomainHardySpace p W ↔ 0 < p ∧ basedDomainHardyNormPow p W a < ⊤ := by
  obtain ⟨f, hf⟩ := TauCeti.exists_isNormalizedRiemannMapOn hW_open hW_sc hW_ne_univ ha
  let φ : ℂ → ℂ := Function.invFunOn f W
  have hφ_bij : BijOn φ (ball 0 1) W :=
    hf.bijOn.symm ⟨hf.surjOn.rightInvOn_invFunOn, hf.injOn.leftInvOn_invFunOn⟩
  have hφ_diff : DifferentiableOn ℂ φ (ball 0 1) := by
    have h := DifferentiableOn.invFunOn hf.differentiableOn hW_open hf.injOn
    rwa [hf.image_eq] at h
  have hφ0 : φ 0 = a := by
    dsimp [φ]; rw [← hf.map_base]; exact hf.injOn.leftInvOn_invFunOn ha
  have hbased_eq : basedDomainHardyNormPow p W a = hardyNormPow p φ :=
    basedDomainHardyNormPow_eq_hardyNormPow_of_riemannMap hW_open hφ_diff hφ_bij.injOn
      hφ_bij.image_eq hφ0
  rw [hbased_eq]
  constructor
  · intro hWp
    exact ⟨hWp.1, ((inDomainHardySpace_iff_forall_riemannMap hWp.1 hW_open hW_sc hW_ne_univ).mp
      hWp hφ_diff hφ_bij.injOn hφ_bij.image_eq).hardyNormPow_lt_top⟩
  · rintro ⟨hp, hlt⟩
    exact ⟨hp, (domainHardyNormPow_le_of_riemannMap hφ_diff hφ_bij.injOn
      hφ_bij.image_eq).trans_lt hlt⟩

/-- **Bounded simply connected domains**: every bounded, open, simply connected domain `W ⊆ ℂ`
belongs to `InDomainHardySpace p W` for all `0 < p`. -/
theorem inDomainHardySpace_of_bounded {p : ℝ} {W : Set ℂ} (hp : 0 < p)
    (hW_open : IsOpen W) (hW_sc : IsSimplyConnected W) (hW_bdd : Bornology.IsBounded W) :
    InDomainHardySpace p W := by
  obtain ⟨C, hC⟩ := hW_bdd.subset_closedBall (0 : ℂ)
  have hW_ne_univ : W ≠ Set.univ := fun h ↦ by
    have hmem : ((max C 0 + 1 : ℝ) : ℂ) ∈ closedBall (0 : ℂ) C :=
      hC (h.symm ▸ mem_univ _)
    rw [mem_closedBall_zero_iff, Complex.norm_of_nonneg (by positivity)] at hmem
    linarith [le_max_left C 0]
  obtain ⟨f, hfbij, _, hinvd, hleft, hright⟩ :=
    TauCeti.exists_bijOn_ball_differentiableOn_invFunOn hW_open hW_sc hW_ne_univ
  have hφ_bij : BijOn (Function.invFunOn f W) (ball 0 1) W := hfbij.symm ⟨hright, hleft⟩
  have hφ_in : InHardySpace p (Function.invFunOn f W) :=
    inHardySpace_of_bounded (C := C) hp fun z hz ↦
      mem_closedBall_zero_iff.mp (hC (hφ_bij.mapsTo hz))
  exact ⟨hp, (domainHardyNormPow_le_of_riemannMap hinvd hφ_bij.injOn hφ_bij.image_eq).trans_lt
    hφ_in.hardyNormPow_lt_top⟩

private lemma inDomainHardySpace_translate {p : ℝ} {W : Set ℂ} (a : ℂ)
    (hWp : InDomainHardySpace p W) : InDomainHardySpace p ((· + a) '' W) := by
  obtain ⟨φ, hφ, hinj, him, hlt⟩ := exists_riemannMap_hardyNormPow_lt_top hWp.2
  let ψ : ℂ → ℂ := fun z ↦ φ z + a
  have hψ_diff : DifferentiableOn ℂ ψ (ball 0 1) := hφ.add_const a
  have hψ_inj : InjOn ψ (ball 0 1) := fun z₁ hz₁ z₂ hz₂ heq ↦
    hinj hz₁ hz₂ (add_right_cancel heq)
  have hψ_im : ψ '' ball 0 1 = (· + a) '' W := by rw [← him, image_image]
  have hψ_in : InHardySpace p ψ := (inHardySpace_iff.mpr ⟨hWp.1, hlt⟩).add_const a
  exact ⟨hWp.1, (domainHardyNormPow_le_of_riemannMap hψ_diff hψ_inj hψ_im).trans_lt
    hψ_in.hardyNormPow_lt_top⟩

/-- **Translation invariance of `Complex.InDomainHardySpace`**: shifting a planar set `W` by any
complex constant `a` preserves membership in `InDomainHardySpace p`. -/
theorem inDomainHardySpace_translate_iff {p : ℝ} {W : Set ℂ} (a : ℂ) :
    InDomainHardySpace p ((· + a) '' W) ↔ InDomainHardySpace p W := by
  refine ⟨fun h ↦ ?_, inDomainHardySpace_translate a⟩
  have hback : (· + (-a)) '' ((· + a) '' W) = W := by
    rw [image_image]; simp
  simpa only [hback] using inDomainHardySpace_translate (-a) h

/-- **Prawitz's $p < 1 / 2$ domain Hardy criterion**: every simply connected proper open domain
`W ⊂ ℂ` belongs to `InDomainHardySpace p W` for all `0 < p < 1 / 2`. -/
theorem inDomainHardySpace_of_lt_half {p : ℝ} {W : Set ℂ} (hp0 : 0 < p) (hp : p < 1 / 2)
    (hW_open : IsOpen W) (hW_sc : IsSimplyConnected W) (hW_ne_univ : W ≠ Set.univ) :
    InDomainHardySpace p W := by
  obtain ⟨f, hfbij, _, hinvd, hleft, hright⟩ :=
    TauCeti.exists_bijOn_ball_differentiableOn_invFunOn hW_open hW_sc hW_ne_univ
  have hφ_bij : BijOn (Function.invFunOn f W) (ball 0 1) W := hfbij.symm ⟨hright, hleft⟩
  have hφ_in : InHardySpace p (Function.invFunOn f W) :=
    inHardySpace_of_differentiableOn_injOn hinvd hφ_bij.injOn hp0 hp
  exact ⟨hp0, (domainHardyNormPow_le_of_riemannMap hinvd hφ_bij.injOn hφ_bij.image_eq).trans_lt
    hφ_in.hardyNormPow_lt_top⟩

end DomainHardy

/-! ### Section 3: Angular Sectors, Slit-Plane Sharpness, and Koebe Image -/

section AngularSectors

private lemma norm_cpow_ofReal_of_ne_zero {u : ℂ} (hu : u ≠ 0) (r : ℝ) :
    ‖u ^ (r : ℂ)‖ = ‖u‖ ^ r := by
  rw [Complex.cpow_def_of_ne_zero hu, Complex.norm_exp, Complex.mul_re, Complex.log_re,
    Complex.ofReal_re, Complex.log_im, Complex.ofReal_im, mul_zero, sub_zero,
    Real.rpow_def_of_pos (norm_pos_iff.mpr hu)]

private lemma norm_one_sub_circleMap_ge_of_Ioc_pi {r θ : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hθ : θ ∈ Ioc (0 : ℝ) π) :
    θ / (2 * π) ≤ ‖(1 : ℂ) - circleMap 0 r θ‖ := by
  have hnn : 0 ≤ θ / (2 * π) := div_nonneg hθ.1.le Real.two_pi_pos.le
  rw [← sq_le_sq₀ hnn (norm_nonneg _)]
  by_cases hr_half : r ≤ 1 / 2
  · have h1 : θ / (2 * π) ≤ 1 - r := by
      have h2 := div_le_div_of_nonneg_right hθ.2 Real.two_pi_pos.le
      have h3 : π / (2 * π) = 1 / 2 := by field_simp [Real.pi_ne_zero]
      linarith
    have h2 : 1 - r ≤ ‖(1 : ℂ) - circleMap 0 r θ‖ := by
      have htri := norm_sub_norm_le (1 : ℂ) (circleMap 0 r θ)
      rwa [norm_one, norm_circleMap_zero, abs_of_pos hr0] at htri
    exact (sq_le_sq₀ hnn (by linarith)).mpr (h1.trans h2)
  · push Not at hr_half
    have hjord : θ / π ≤ Real.sin (θ / 2) := by
      have h := Real.mul_le_sin (show 0 ≤ θ / 2 by linarith [hθ.1])
        (show θ / 2 ≤ π / 2 by linarith [hθ.2])
      rwa [show 2 / π * (θ / 2) = θ / π by ring] at h
    have hsq : ‖(1 : ℂ) - circleMap 0 r θ‖ ^ 2 =
        (1 - r) ^ 2 + 4 * r * Real.sin (θ / 2) ^ 2 := by
      rw [circleMap, zero_add, Complex.sq_norm, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
        Complex.exp_ofReal_mul_I_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_im, zero_mul,
        sub_zero, Complex.sub_im, Complex.one_im, zero_sub, Complex.mul_im, add_zero, ← sq]
      have hcos : 1 - Real.cos θ = 2 * Real.sin (θ / 2) ^ 2 := by
        have := Real.cos_sq_add_sin_sq (θ / 2)
        rw [show Real.cos θ = Real.cos (2 * (θ / 2)) by ring_nf, Real.cos_two_mul]
        linarith
      calc (1 - r * Real.cos θ) ^ 2 + (-(r * Real.sin θ)) ^ 2
          = 1 - 2 * r * Real.cos θ + r ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
        _ = 1 - 2 * r * Real.cos θ + r ^ 2 * 1 := by rw [Real.cos_sq_add_sin_sq]
        _ = (1 - r) ^ 2 + 2 * r * (1 - Real.cos θ) := by ring
        _ = (1 - r) ^ 2 + 4 * r * Real.sin (θ / 2) ^ 2 := by rw [hcos]; ring
    have hθpi_nn : 0 ≤ θ / π := div_nonneg hθ.1.le Real.pi_pos.le
    have hsin_sq := (sq_le_sq₀ hθpi_nn (hθpi_nn.trans hjord)).mpr hjord
    rw [hsq]
    have h1 : (θ / (2 * π)) ^ 2 = (1 / 4 : ℝ) * (θ / π) ^ 2 := by ring
    have h2 : (1 / 4 : ℝ) * (θ / π) ^ 2 ≤ 4 * r * Real.sin (θ / 2) ^ 2 := by
      nlinarith [sq_nonneg (θ / π)]
    nlinarith [sq_nonneg (1 - r)]

private lemma norm_one_sub_circleMap_le_of_pos_le {r θ : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hθ0 : 0 < θ) (hθpi : θ ≤ π) :
    ‖(1 : ℂ) - circleMap 0 r θ‖ ≤ (1 - r) + θ := by
  have heq : (1 : ℂ) - circleMap 0 r θ =
      (1 - r : ℂ) + (r : ℂ) * (1 - Complex.exp (θ * I)) := by
    simp [circleMap]; ring
  have h1 : ‖(1 - r : ℂ)‖ = 1 - r := by
    rw [show (1 - r : ℂ) = ((1 - r : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_of_nonneg (by linarith)]
  have hexp : ‖1 - Complex.exp (θ * I)‖ ≤ θ := by
    have hident : (1 : ℂ) - Complex.exp (θ * I) =
        -Complex.I * Complex.exp ((θ / 2 : ℝ) * I) * (2 * Real.sin (θ / 2)) := by
      have hcos : 1 - Real.cos θ = 2 * Real.sin (θ / 2) ^ 2 := by
        have h1 : Real.cos θ = Real.cos (2 * (θ / 2)) := by ring_nf
        have h2 := Real.cos_sq_add_sin_sq (θ / 2)
        rw [h1, Real.cos_two_mul]
        linarith
      have hsin : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
        have h1 : Real.sin θ = Real.sin (2 * (θ / 2)) := by ring_nf
        rw [h1, Real.sin_two_mul]
      apply Complex.ext
      · simp only [Complex.sub_re, Complex.one_re, Complex.exp_ofReal_mul_I_re, Complex.mul_re,
          Complex.mul_im, Complex.neg_re, Complex.I_re, Complex.I_im, Complex.exp_ofReal_mul_I_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat,
          Complex.neg_im, mul_zero, zero_mul, sub_zero, add_zero, neg_zero]
        nlinarith
      · simp only [Complex.sub_im, Complex.one_im, Complex.exp_ofReal_mul_I_im, Complex.mul_im,
          Complex.mul_re, Complex.neg_im, Complex.I_re, Complex.I_im, Complex.exp_ofReal_mul_I_re,
          Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat,
          Complex.neg_re, mul_zero, zero_mul, sub_zero, add_zero, neg_zero]
        nlinarith
    have hsin_nn : 0 ≤ Real.sin (θ / 2) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
    rw [hident, norm_mul, norm_mul, norm_neg, norm_I, one_mul, norm_exp_ofReal_mul_I, one_mul,
      show (2 * Real.sin (θ / 2) : ℂ) = ((2 * Real.sin (θ / 2) : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    linarith [Real.sin_le (by linarith : 0 ≤ θ / 2)]
  calc ‖(1 : ℂ) - circleMap 0 r θ‖
      ≤ ‖(1 - r : ℂ)‖ + ‖(r : ℂ) * (1 - Complex.exp (θ * I))‖ := heq ▸ norm_add_le _ _
    _ = (1 - r) + r * ‖1 - Complex.exp (θ * I)‖ := by
        rw [h1, norm_mul, Complex.norm_of_nonneg hr0.le]
    _ ≤ (1 - r) + 1 * θ := by nlinarith
    _ = (1 - r) + θ := by ring

private lemma lt_one_of_inHardySpace_cayley {β : ℝ} (hβ : 0 < β)
    (hψ_in : InHardySpace β (fun z : ℂ ↦ (1 + z) / (1 - z))) : β < 1 := by
  let ψ : ℂ → ℂ := fun z ↦ (1 + z) / (1 - z)
  have h1z_ne : ∀ z ∈ ball (0 : ℂ) 1, 1 - z ≠ 0 := fun z hz ↦
    sub_ne_zero.mpr fun h ↦ by
      have hzn := mem_ball_zero_iff.mp hz
      rw [← h, norm_one] at hzn
      exact lt_irrefl 1 hzn
  by_contra! hβ_ge
  obtain ⟨C, hC_nn, hC⟩ := (inHardySpace_iff_exists_bound hβ).mp hψ_in
  let δ : ℝ := (1 / 2 : ℝ) * Real.exp (-(C + 2))
  have hδ_pos : 0 < δ := by positivity
  have hδ_lt : δ < 1 / 2 := by
    have hexp_lt : Real.exp (-(C + 2)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    dsimp [δ]; linarith
  let r : ℝ := 1 - δ
  have hr_mem : r ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hpt : ∀ θ ∈ Ioc (0 : ℝ) (1 / 2),
      ENNReal.ofReal ((δ + θ)⁻¹) ≤ ‖ψ (circleMap 0 r θ)‖ₑ ^ β := fun θ hθ ↦ by
    have hθ_pi : θ ≤ π := hθ.2.trans (by linarith [Real.two_le_pi])
    have hcos : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc
      ⟨by linarith [hθ.1, Real.pi_pos], hθ.2.trans (by linarith [Real.two_le_pi])⟩
    have hnum_ge : (1 : ℝ) ≤ ‖1 + circleMap 0 r θ‖ := by
      have hre : 1 ≤ (1 + circleMap 0 r θ).re := by
        simp only [circleMap, zero_add, Complex.add_re, Complex.one_re, Complex.mul_re,
          Complex.ofReal_re, Complex.exp_ofReal_mul_I_re, Complex.ofReal_im,
          Complex.exp_ofReal_mul_I_im, zero_mul, sub_zero]
        nlinarith [hr_mem.1]
      exact hre.trans (Complex.re_le_norm _)
    have hden_pos : 0 < ‖1 - circleMap 0 r θ‖ := norm_pos_iff.mpr (h1z_ne _ (by
      rw [mem_ball_zero_iff, norm_circleMap_zero, abs_of_pos hr_mem.1]; exact hr_mem.2))
    have hden_le : ‖1 - circleMap 0 r θ‖ ≤ δ + θ := by
      have h := norm_one_sub_circleMap_le_of_pos_le hr_mem.1 hr_mem.2 hθ.1 hθ_pi
      rwa [show 1 - r = δ by simp [r]] at h
    have hδθ_pos : 0 < δ + θ := add_pos hδ_pos hθ.1
    have hinv_ge1 : 1 ≤ (δ + θ)⁻¹ := (one_le_inv₀ hδθ_pos).mpr (by linarith [hθ.2])
    have hψ_ge : (δ + θ)⁻¹ ≤ ‖ψ (circleMap 0 r θ)‖ := by
      dsimp [ψ]; rw [norm_div, inv_eq_one_div, le_div_iff₀ hden_pos]
      calc 1 / (δ + θ) * ‖1 - circleMap 0 r θ‖
          ≤ 1 / (δ + θ) * (δ + θ) := mul_le_mul_of_nonneg_left hden_le (by positivity)
        _ = 1 := one_div_mul_cancel hδθ_pos.ne'
        _ ≤ ‖1 + circleMap 0 r θ‖ := hnum_ge
    have hpow_ge : (δ + θ)⁻¹ ≤ ‖ψ (circleMap 0 r θ)‖ ^ β := by
      have h1 := Real.rpow_le_rpow_of_exponent_le hinv_ge1 hβ_ge
      rw [Real.rpow_one] at h1
      exact h1.trans (Real.rpow_le_rpow (inv_nonneg.mpr hδθ_pos.le) hψ_ge hβ.le)
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hβ.le]
    exact ENNReal.ofReal_le_ofReal hpow_ge
  have hint_inv : IntervalIntegrable (fun θ : ℝ ↦ (δ + θ)⁻¹) volume 0 (1 / 2) :=
    ContinuousOn.intervalIntegrable_of_Icc (by norm_num) fun θ hθ ↦
      ((continuousAt_const.add continuousAt_id).inv₀
        (add_pos_of_pos_of_nonneg hδ_pos hθ.1).ne').continuousWithinAt
  have hlog_eq : ∫ θ in (0 : ℝ)..(1 / 2), (δ + θ)⁻¹ = Real.log (δ + 1 / 2) - Real.log δ := by
    have hderiv : ∀ θ ∈ uIcc (0 : ℝ) (1 / 2),
        HasDerivAt (fun x : ℝ ↦ Real.log (δ + x)) (δ + θ)⁻¹ θ := fun θ hθ ↦ by
      rw [uIcc_of_le (by norm_num)] at hθ
      simpa using ((hasDerivAt_id θ).const_add δ).log
        (add_pos_of_pos_of_nonneg hδ_pos hθ.1).ne'
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_inv, add_zero]
  have hlint_ge : ENNReal.ofReal (Real.log (δ + 1 / 2) - Real.log δ) ≤
      ∫⁻ θ in Ioc (0 : ℝ) (2 * π), ‖ψ (circleMap 0 r θ)‖ₑ ^ β := by
    have h3 : ∫⁻ θ in Ioc (0 : ℝ) (1 / 2), ENNReal.ofReal ((δ + θ)⁻¹) =
        ENNReal.ofReal (Real.log (δ + 1 / 2) - Real.log δ) := by
      rw [← hlog_eq, intervalIntegral.integral_of_le (by norm_num),
        ofReal_integral_eq_lintegral_ofReal
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mp hint_inv)
          (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ
              exact inv_nonneg.mpr (by linarith [hθ.1]))]
    calc ENNReal.ofReal (Real.log (δ + 1 / 2) - Real.log δ)
        = ∫⁻ θ in Ioc (0 : ℝ) (1 / 2), ENNReal.ofReal ((δ + θ)⁻¹) := h3.symm
      _ ≤ ∫⁻ θ in Ioc (0 : ℝ) (1 / 2), ‖ψ (circleMap 0 r θ)‖ₑ ^ β :=
          setLIntegral_mono' measurableSet_Ioc hpt
      _ ≤ ∫⁻ θ in Ioc (0 : ℝ) (2 * π), ‖ψ (circleMap 0 r θ)‖ₑ ^ β :=
          lintegral_mono_set (Ioc_subset_Ioc_right (by linarith [Real.two_le_pi]))
  have hlog_gt : C < Real.log (δ + 1 / 2) - Real.log δ := by
    have hlog2_lt : Real.log 2 < 1 := by
      rw [← Real.log_exp 1]
      exact Real.log_lt_log two_pos (by linarith [Real.add_one_lt_exp one_ne_zero])
    have h1 : -Real.log 2 < Real.log (δ + 1 / 2) := by
      rw [← Real.log_inv, show (2 : ℝ)⁻¹ = 1 / 2 by norm_num]
      exact Real.log_lt_log (by norm_num) (by linarith)
    have h2 : Real.log δ = -Real.log 2 - (C + 2) := by
      dsimp [δ]
      rw [Real.log_mul (by norm_num) (Real.exp_ne_zero _), Real.log_exp,
        show (1 / 2 : ℝ) = 2⁻¹ by norm_num, Real.log_inv]
      ring
    linarith
  have hle_C' := (ENNReal.ofReal_le_ofReal_iff hC_nn).mp (hlint_ge.trans (hC r hr_mem))
  linarith

private lemma inHardySpace_cayley_of_lt_one {β : ℝ} (hβ : 0 < β) (hβ_lt : β < 1) :
    InHardySpace β (fun z : ℂ ↦ (1 + z) / (1 - z)) := by
  let ψ : ℂ → ℂ := fun z ↦ (1 + z) / (1 - z)
  have h1z_ne : ∀ z ∈ ball (0 : ℂ) 1, 1 - z ≠ 0 := fun z hz ↦
    sub_ne_zero.mpr fun h ↦ by
      have hzn := mem_ball_zero_iff.mp hz
      rw [← h, norm_one] at hzn
      exact lt_irrefl 1 hzn
  have hψ_diff : DifferentiableOn ℂ ψ (ball 0 1) :=
    ((differentiableOn_const 1).add differentiableOn_id).div
      ((differentiableOn_const 1).sub differentiableOn_id) h1z_ne
  let B : ℝ := 2 * (4 * π) ^ β * (π ^ (1 - β) / (1 - β))
  have hB_nn : 0 ≤ B := by
    have h1 : 0 ≤ (4 * π) ^ β := Real.rpow_nonneg (by positivity) β
    have h2 : 0 ≤ π ^ (1 - β) / (1 - β) :=
      div_nonneg (Real.rpow_nonneg Real.pi_pos.le _) (by linarith)
    positivity
  refine (inHardySpace_iff_exists_bound hβ).mpr ⟨B, hB_nn, fun r hr ↦ ?_⟩
  have hcont : Continuous (fun θ : ℝ ↦ ‖ψ (circleMap 0 r θ)‖ ^ β) := by
    have hmem : ∀ θ : ℝ, circleMap 0 r θ ∈ ball (0 : ℂ) 1 := fun θ ↦ by
      rw [mem_ball_zero_iff, norm_circleMap_zero, abs_of_pos hr.1]; exact hr.2
    exact (hψ_diff.continuousOn.comp_continuous (continuous_circleMap 0 r) hmem).norm.rpow_const
      fun _ ↦ Or.inr hβ.le
  have hper : Function.Periodic (fun θ : ℝ ↦ ‖ψ (circleMap 0 r θ)‖ ^ β) (2 * π) := fun θ ↦ by
    have hexp : Complex.exp ((θ + 2 * π : ℝ) * I) = Complex.exp ((θ : ℂ) * I) := by
      rw [Complex.ofReal_add, add_mul, Complex.exp_add, Complex.ofReal_mul, Complex.ofReal_ofNat,
        Complex.exp_two_pi_mul_I, mul_one]
    simp only [circleMap, zero_add, hexp]
  have hint_eq : ∫ θ in (0 : ℝ)..(2 * π), ‖ψ (circleMap 0 r θ)‖ ^ β =
      (∫ θ in (0 : ℝ)..π, ‖ψ (circleMap 0 r (-θ))‖ ^ β) +
        (∫ θ in (0 : ℝ)..π, ‖ψ (circleMap 0 r θ)‖ ^ β) := by
    have h1 : ∫ θ in (0 : ℝ)..(2 * π), ‖ψ (circleMap 0 r θ)‖ ^ β =
        ∫ θ in (-π)..π, ‖ψ (circleMap 0 r θ)‖ ^ β := by
      have h := hper.intervalIntegral_add_eq (-π) 0
      rw [zero_add, show -π + 2 * π = π by ring] at h
      exact h.symm
    have h2 := (intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (μ := volume) (-π) 0)
      (hcont.intervalIntegrable (μ := volume) 0 π)).symm
    have h3 : ∫ θ in (-π)..0, ‖ψ (circleMap 0 r θ)‖ ^ β =
        ∫ θ in (0 : ℝ)..π, ‖ψ (circleMap 0 r (-θ))‖ ^ β := by
      simpa using (intervalIntegral.integral_comp_neg
        (a := (0 : ℝ)) (b := π) (f := fun θ : ℝ ↦ ‖ψ (circleMap 0 r θ)‖ ^ β)).symm
    rw [h1, h2, h3]
  have hpt_bound : ∀ θ ∈ Ioc (0 : ℝ) π,
      ‖ψ (circleMap 0 r θ)‖ ^ β ≤ (4 * π) ^ β * θ ^ (-β) := fun θ hθ ↦ by
    have hnum : ‖1 + circleMap 0 r θ‖ ≤ 2 := by
      calc ‖1 + circleMap 0 r θ‖ ≤ ‖(1 : ℂ)‖ + ‖circleMap 0 r θ‖ := norm_add_le _ _
        _ = 1 + r := by rw [norm_one, norm_circleMap_zero, abs_of_pos hr.1]
        _ ≤ 2 := by linarith [hr.2]
    have hden := norm_one_sub_circleMap_ge_of_Ioc_pi hr.1 hr.2 hθ
    have hden_pos : 0 < θ / (2 * π) := div_pos hθ.1 Real.two_pi_pos
    have hψ_le : ‖ψ (circleMap 0 r θ)‖ ≤ (4 * π) * θ⁻¹ := by
      dsimp [ψ]; rw [norm_div]
      calc ‖1 + circleMap 0 r θ‖ / ‖1 - circleMap 0 r θ‖
          ≤ 2 / (θ / (2 * π)) := div_le_div₀ (by positivity) hnum hden_pos hden
        _ = (4 * π) * θ⁻¹ := by field_simp [Real.pi_ne_zero, hθ.1.ne']; ring
    calc ‖ψ (circleMap 0 r θ)‖ ^ β
        ≤ ((4 * π) * θ⁻¹) ^ β := Real.rpow_le_rpow (norm_nonneg _) hψ_le hβ.le
      _ = (4 * π) ^ β * (θ⁻¹) ^ β := Real.mul_rpow (by positivity) (inv_nonneg.mpr hθ.1.le)
      _ = (4 * π) ^ β * θ ^ (-β) := by rw [Real.inv_rpow hθ.1.le, Real.rpow_neg hθ.1.le]
  have hpt_neg : ∀ θ ∈ Ioc (0 : ℝ) π,
      ‖ψ (circleMap 0 r (-θ))‖ ^ β ≤ (4 * π) ^ β * θ ^ (-β) := fun θ hθ ↦ by
    have hconj : ‖ψ (circleMap 0 r (-θ))‖ = ‖ψ (circleMap 0 r θ)‖ := by
      have hcm : circleMap 0 r (-θ) = starRingEnd ℂ (circleMap 0 r θ) := by
        simp only [circleMap, zero_add, map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
        congr 2; simp
      have hψc : ψ (starRingEnd ℂ (circleMap 0 r θ)) = starRingEnd ℂ (ψ (circleMap 0 r θ)) := by
        simp [ψ]
      rw [hcm, hψc, Complex.norm_conj]
    rw [hconj]
    exact hpt_bound θ hθ
  have hint_rpow : IntervalIntegrable (fun θ : ℝ ↦ (4 * π) ^ β * θ ^ (-β)) volume 0 π :=
    (intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul _
  have hint_val : ∫ θ in (0 : ℝ)..π, (4 * π) ^ β * θ ^ (-β) =
      (4 * π) ^ β * (π ^ (1 - β) / (1 - β)) := by
    rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith)),
      Real.zero_rpow (by linarith), sub_zero, show -β + 1 = 1 - β by ring]
  have hi1 : ∫ θ in (0 : ℝ)..π, ‖ψ (circleMap 0 r θ)‖ ^ β ≤
      (4 * π) ^ β * (π ^ (1 - β) / (1 - β)) := by
    rw [← hint_val]
    exact intervalIntegral.integral_mono_on_of_le_Ioo Real.pi_pos.le
      (hcont.intervalIntegrable 0 π) hint_rpow fun θ hθ ↦ hpt_bound θ (Ioo_subset_Ioc_self hθ)
  have hi2 : ∫ θ in (0 : ℝ)..π, ‖ψ (circleMap 0 r (-θ))‖ ^ β ≤
      (4 * π) ^ β * (π ^ (1 - β) / (1 - β)) := by
    rw [← hint_val]
    exact intervalIntegral.integral_mono_on_of_le_Ioo Real.pi_pos.le
      ((hcont.comp continuous_neg).intervalIntegrable 0 π) hint_rpow
      fun θ hθ ↦ hpt_neg θ (Ioo_subset_Ioc_self hθ)
  have hint_ioc : IntegrableOn (fun θ : ℝ ↦ ‖ψ (circleMap 0 r θ)‖ ^ β)
      (Ioc 0 (2 * π)) volume :=
    (hcont.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hlint : ∫⁻ θ in Ioc (0 : ℝ) (2 * π), ‖ψ (circleMap 0 r θ)‖ₑ ^ β =
      ENNReal.ofReal (∫ θ in (0 : ℝ)..(2 * π), ‖ψ (circleMap 0 r θ)‖ ^ β) := by
    rw [intervalIntegral.integral_of_le Real.two_pi_pos.le,
      ofReal_integral_eq_lintegral_ofReal hint_ioc
        (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) β)]
    refine setLIntegral_congr_fun measurableSet_Ioc fun θ _ ↦ ?_
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hβ.le]
  rw [hlint]
  exact ENNReal.ofReal_le_ofReal (by rw [hint_eq]; dsimp [B]; linarith)

private lemma inHardySpace_cayley_iff {β : ℝ} (hβ : 0 < β) :
    InHardySpace β (fun z : ℂ ↦ (1 + z) / (1 - z)) ↔ β < 1 :=
  ⟨lt_one_of_inHardySpace_cayley hβ, inHardySpace_cayley_of_lt_one hβ⟩

/-- **Exact Hardy exponent for angular sectors**: for `0 < α ≤ 2 * Real.pi` and `0 < p`,
`InDomainHardySpace p (openAngleSector (-(α / 2)) (α / 2)) ↔ p < Real.pi / α`. -/
theorem inDomainHardySpace_openAngleSector_iff {α p : ℝ} (hα0 : 0 < α) (hα : α ≤ 2 * Real.pi)
    (hp : 0 < p) :
    InDomainHardySpace p (openAngleSector (-(α / 2)) (α / 2)) ↔ p < Real.pi / α := by
  let W : Set ℂ := openAngleSector (-(α / 2)) (α / 2)
  have hW_open : IsOpen W := isOpen_openAngleSector (by linarith)
  have hW_sc : IsSimplyConnected W :=
    isSimplyConnected_openAngleSector (by linarith) (by linarith) (by linarith)
  have hW_ne_univ : W ≠ Set.univ := openAngleSector_ne_univ _ _
  let γ : ℝ := Real.pi / α
  have hγ : 1 / 2 ≤ γ := (le_div_iff₀ hα0).mpr (by linarith)
  have hW_eq : W = openAngleSector (-(Real.pi / (2 * γ))) (Real.pi / (2 * γ)) := by
    dsimp [W, γ]; rw [show Real.pi / (2 * (Real.pi / α)) = α / 2 by
      field_simp [Real.pi_ne_zero, hα0.ne']]
  let f : ℂ → ℂ := fun w ↦ (w ^ (γ : ℂ) - 1) / (w ^ (γ : ℂ) + 1)
  have hfbij : BijOn f W (ball 0 1) := hW_eq ▸ bijOn_cpow_cayley_openAngleSector hγ
  have hf_diff : DifferentiableOn ℂ f W := hW_eq ▸ differentiableOn_cpow_cayley_openAngleSector hγ
  let φ : ℂ → ℂ := fun w ↦ Function.invFunOn f W w
  have hφ_bij : BijOn φ (ball 0 1) W :=
    hfbij.symm ⟨hfbij.surjOn.rightInvOn_invFunOn, hfbij.injOn.leftInvOn_invFunOn⟩
  have hφ_diff : DifferentiableOn ℂ φ (ball 0 1) := by
    have h := DifferentiableOn.invFunOn hf_diff hW_open hfbij.injOn
    rwa [hfbij.image_eq] at h
  rw [inDomainHardySpace_iff_forall_riemannMap hp hW_open hW_sc hW_ne_univ]
  have hiff_φ : (∀ {ψ : ℂ → ℂ}, DifferentiableOn ℂ ψ (ball 0 1) →
      InjOn ψ (ball 0 1) → ψ '' ball 0 1 = W → InHardySpace p ψ) ↔ InHardySpace p φ := by
    refine ⟨fun hall ↦ hall hφ_diff hφ_bij.injOn hφ_bij.image_eq, fun hφ_in ψ hψ hψ_inj hψ_im ↦ ?_⟩
    have hWp : InDomainHardySpace p W :=
      ⟨hp, (domainHardyNormPow_le_of_riemannMap hφ_diff hφ_bij.injOn hφ_bij.image_eq).trans_lt
        hφ_in.hardyNormPow_lt_top⟩
    exact (inDomainHardySpace_iff_forall_riemannMap hp hW_open hW_sc hW_ne_univ).mp
      hWp hψ hψ_inj hψ_im
  rw [hiff_φ]
  have hnorm_eq : ∀ z ∈ ball (0 : ℂ) 1, ‖φ z‖ = ‖(1 + z) / (1 - z)‖ ^ (α / Real.pi) :=
    fun z hz ↦ by
      have hφz_mem : φ z ∈ W := hφ_bij.mapsTo hz
      obtain ⟨hφz_ne, harg_lo, harg_hi⟩ := mem_openAngleSector_iff.mp hφz_mem
      have hfφ : f (φ z) = z := hfbij.surjOn.rightInvOn_invFunOn hz
      have hγ_pos : 0 < γ := by positivity
      have hadd_ne : (φ z) ^ (γ : ℂ) + 1 ≠ 0 := by
        have hmul_lo : -(Real.pi / 2) < Complex.arg (φ z) * γ := by
          have h1 : -(Real.pi / 2) = -(α / 2) * γ := by
            dsimp [γ]; field_simp [Real.pi_ne_zero, hα0.ne']
          rw [h1]
          exact mul_lt_mul_of_pos_right harg_lo hγ_pos
        have hmul_hi : Complex.arg (φ z) * γ < Real.pi / 2 := by
          have h1 : Real.pi / 2 = (α / 2) * γ := by
            dsimp [γ]; field_simp [Real.pi_ne_zero, hα0.ne']
          rw [h1]
          exact mul_lt_mul_of_pos_right harg_hi hγ_pos
        have hcos_pos : 0 < Real.cos (Complex.arg (φ z) * γ) :=
          Real.cos_pos_of_mem_Ioo ⟨hmul_lo, hmul_hi⟩
        have hre_pos : 0 < ((φ z) ^ (γ : ℂ)).re := by
          rw [Complex.cpow_ofReal_re]
          exact mul_pos (Real.rpow_pos_of_pos (norm_pos_iff.mpr hφz_ne) γ) hcos_pos
        intro h
        have hre : ((φ z) ^ (γ : ℂ) + 1).re = 0 := by rw [h, Complex.zero_re]
        simp only [Complex.add_re, Complex.one_re] at hre
        linarith
      have h1z_ne : 1 - z ≠ 0 := sub_ne_zero.mpr fun h ↦ by
        have hzn := mem_ball_zero_iff.mp hz; rw [← h, norm_one] at hzn; exact lt_irrefl 1 hzn
      have hpow_eq : (φ z) ^ (γ : ℂ) = (1 + z) / (1 - z) := by
        conv_rhs => rw [← hfφ]
        dsimp [f]
        field_simp [hadd_ne, h1z_ne]
        ring
      have hnorm_pow : ‖φ z‖ ^ γ = ‖(1 + z) / (1 - z)‖ := by
        rw [← norm_cpow_ofReal_of_ne_zero hφz_ne γ, hpow_eq]
      calc ‖φ z‖ = (‖φ z‖ ^ γ) ^ γ⁻¹ := by
            rw [← Real.rpow_mul (norm_nonneg _), mul_inv_cancel₀ hγ_pos.ne', Real.rpow_one]
        _ = ‖(1 + z) / (1 - z)‖ ^ (α / Real.pi) := by
            rw [hnorm_pow, show γ⁻¹ = α / Real.pi by dsimp [γ]; rw [inv_div]]
  rw [inHardySpace_iff_of_norm_eq_rpow (div_pos hα0 Real.pi_pos) hnorm_eq,
    inHardySpace_cayley_iff (by positivity)]
  rw [mul_div_assoc', div_lt_one Real.pi_pos, lt_div_iff₀ hα0]

/-- **Slit-plane sharpness at $p = 1 / 2$**: `Complex.slitPlane` does not belong to
`InDomainHardySpace (1 / 2) Complex.slitPlane`. -/
theorem not_inDomainHardySpace_slitPlane_half :
    ¬ InDomainHardySpace (1 / 2) Complex.slitPlane := by
  have hslit : Complex.slitPlane = openAngleSector (-Real.pi) Real.pi := by
    ext w
    rw [Complex.mem_slitPlane_iff_arg, mem_openAngleSector_iff]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h2, Complex.neg_pi_lt_arg w, lt_of_le_of_ne (Complex.arg_le_pi w) h1⟩,
      fun ⟨h1, _, h3⟩ ↦ ⟨h3.ne, h1⟩⟩
  have hiff := inDomainHardySpace_openAngleSector_iff Real.two_pi_pos le_rfl
    (by norm_num : (0 : ℝ) < 1 / 2)
  have hpi2 : (2 * Real.pi) / 2 = Real.pi := by ring
  rw [hpi2] at hiff
  rw [hslit, hiff]
  have hdiv : Real.pi / (2 * Real.pi) = 1 / 2 := by field_simp [Real.pi_ne_zero]
  rw [hdiv]
  exact lt_irrefl (1 / 2)

/-- **Image of the Koebe function**: `koebeFun` maps `Metric.ball (0 : ℂ) 1` onto the slit plane
$\mathbb{C} \setminus (-\infty, -1/4]$. -/
theorem koebeFun_image_eq :
    koebeFun '' Metric.ball (0 : ℂ) 1 = {w : ℂ | ¬ (w.im = 0 ∧ w.re ≤ -(1 / 4 : ℝ))} := by
  ext w
  simp only [mem_image, mem_ball_zero_iff, mem_ofPred_eq]
  constructor
  · rintro ⟨z, hz, rfl⟩
    have h1z_ne : 1 - z ≠ 0 := sub_ne_zero.mpr fun h ↦ by
      rw [← h, norm_one] at hz; exact lt_irrefl 1 hz
    let ζ : ℂ := (1 + z) / (1 - z)
    have hζ_re : 0 < ζ.re := by
      have hden_pos : 0 < Complex.normSq (1 - z) := Complex.normSq_pos.mpr h1z_ne
      have hns : Complex.normSq z < 1 := by
        rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg z]
      have hcalc : ζ.re = (1 - Complex.normSq z) / Complex.normSq (1 - z) := by
        dsimp [ζ]
        rw [Complex.div_re, Complex.normSq_apply, Complex.normSq_apply]
        simp only [Complex.add_re, Complex.one_re, Complex.sub_re, Complex.add_im, Complex.one_im,
          Complex.sub_im, zero_add, zero_sub]
        ring
      rw [hcalc]
      exact div_pos (by linarith) hden_pos
    have hkoebe : koebeFun z = ζ ^ 2 / 4 - 1 / 4 := by
      dsimp [ζ]; rw [koebeFun_apply]; field_simp [h1z_ne]; ring
    rw [hkoebe]
    rintro ⟨him, hre⟩
    have him' : (ζ ^ 2).im = 0 := by
      simp only [Complex.sub_im, Complex.div_ofNat_im, Complex.one_im, zero_div, sub_zero] at him
      linarith
    have hre' : (ζ ^ 2).re ≤ 0 := by
      simp only [Complex.sub_re, Complex.div_ofNat_re, Complex.one_re] at hre
      linarith
    have hζim : ζ.im = 0 := by
      rw [sq, Complex.mul_im] at him'
      have h2re : 2 * ζ.re ≠ 0 := by linarith
      nlinarith
    rw [sq, Complex.mul_re, hζim] at hre'
    nlinarith
  · intro hw
    let u : ℂ := 4 * w + 1
    have hu_slit : u ∈ Complex.slitPlane := by
      rw [Complex.mem_slitPlane_iff]
      by_cases him : w.im = 0
      · left
        have hgt : -(1 / 4 : ℝ) < w.re := by
          by_contra hle; push Not at hle; exact hw ⟨him, hle⟩
        simp only [u, Complex.add_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
          zero_mul, sub_zero, Complex.one_re]
        linarith
      · right
        simp only [u, Complex.add_im, Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat,
          zero_mul, add_zero, Complex.one_im]
        exact mul_ne_zero (by norm_num) him
    obtain ⟨hu_arg, hu_ne⟩ := Complex.mem_slitPlane_iff_arg.mp hu_slit
    let ζ : ℂ := u ^ ((1 / 2 : ℝ) : ℂ)
    have hζ_sq : ζ ^ 2 = u := by
      dsimp [ζ]
      rw [sq, ← Complex.cpow_add _ _ hu_ne]
      have h1 : (((1 / 2 : ℝ) : ℂ) + ((1 / 2 : ℝ) : ℂ)) = 1 := by norm_num
      rw [h1, Complex.cpow_one]
    have hζ_re : 0 < ζ.re := by
      dsimp [ζ]
      rw [Complex.cpow_ofReal_re]
      have harg_lt : u.arg < π := lt_of_le_of_ne (Complex.arg_le_pi u) hu_arg
      have harg_gt : -π < u.arg := Complex.neg_pi_lt_arg u
      have hcos : 0 < Real.cos (u.arg * (1 / 2)) :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
      exact mul_pos (Real.rpow_pos_of_pos (norm_pos_iff.mpr hu_ne) _) hcos
    have hζ1_ne : ζ + 1 ≠ 0 := fun h ↦ by
      have hre : (ζ + 1).re = 0 := by rw [h, Complex.zero_re]
      simp only [Complex.add_re, Complex.one_re] at hre
      linarith
    let z : ℂ := (ζ - 1) / (ζ + 1)
    refine ⟨z, ?_, ?_⟩
    · have hns_lt : Complex.normSq (ζ - 1) < Complex.normSq (ζ + 1) := by
        simp only [Complex.normSq_apply, Complex.sub_re, Complex.one_re, Complex.sub_im,
          Complex.one_im, Complex.add_re, Complex.add_im]
        linarith
      have hns_pos : 0 < Complex.normSq (ζ + 1) := Complex.normSq_pos.mpr hζ1_ne
      have hsq : ‖z‖ ^ 2 < 1 := by
        dsimp [z]
        rw [norm_div, div_pow, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
          div_lt_one hns_pos]
        exact hns_lt
      nlinarith [norm_nonneg z]
    · have h1z : 1 - z = 2 / (ζ + 1) := by dsimp [z]; field_simp [hζ1_ne]; ring
      have hkoebe_eq : koebeFun z = (ζ ^ 2 - 1) / 4 := by
        rw [koebeFun_apply, h1z]
        dsimp [z]
        field_simp [hζ1_ne]
        ring
      rw [hkoebe_eq, hζ_sq]
      dsimp [u]
      ring

end AngularSectors

end Complex
