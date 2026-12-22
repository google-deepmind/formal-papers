module

public import PaperLib.Geometry.HypersurfaceRigidity.TorsionDeficit

import PaperLib.Geometry.Euclidean.HypersurfaceRigidity.EuclideanChartJacobian
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts
import TauCeti.MeasureTheory.Function.AreaFormula.Graph
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Variable-Curvature Heintze–Karcher–Ros Inequality and Euclidean Ball Rigidity

Establishes the variable-mean-curvature Heintze–Karcher–Ros volume inequality
`(n + 1) |Ω| ≤ ∫_{∂Ω} (n / H(x)) dℋ^n` on any `C^2` bounded open set `Ω ⊆ ℝ^{n+1}` (`1 ≤ n`) with
strictly positive unnormalized mean curvature `H > 0`, together with the `C^2` connected-domain
equality characterization (`IsOpenBall Ω`), proved entirely under standard Lean axioms.

## Main declarations

* `PaperLib.HypersurfaceRigidity.heintze_karcher_ros_core`:
  the Heintze–Karcher–Ros inequality and connected Euclidean ball equality rigidity under standard
  Lean axioms.

*:
.

## References

* E. Heintze and H. Karcher, *A general comparison theorem with applications to volume estimates
  for submanifolds*, Ann. Sci. Éc. Norm. Supér. (4) 11 (1978), 451–470.
  DOI: `10.24033/asens.1354`.
* A. Ros, *Compact hypersurfaces with constant higher order mean curvatures*,
  Rev. Mat. Iberoam. 3 (1987), 447–453.
  DOI: `10.4171/rmi/58`.
-/

public section

namespace PaperLib.HypersurfaceRigidity

open Filter Function _root_.HypersurfaceRigidity MeasureTheory Metric Module Set
open scoped ContDiff ENNReal NNReal Pointwise Topology

local notation "Euc[" d "]" => EuclideanSpace ℝ (Fin d)

/-! ### 1. Inward Euclidean Ball Contact Representation (Variable `H > 0`, Unconnected OK) -/

section InwardContact

private lemma exists_inward_ball_contact {n : ℕ} (hn : 1 ≤ n)
    {Ω : Set Euc[n + 1]} (hΩ : IsC2BoundedOpen n Ω)
    {ν N : Euc[n + 1] → Euc[n + 1]} {H : Euc[n + 1] → ℝ}
    (hH : HasMeanCurvature Ω ν H) (hH_pos : ∀ x ∈ frontier Ω, 0 < H x)
    (hN_cd : ContDiff ℝ 1 N) (hN_eq : ∀ x ∈ frontier Ω, N x = ν x)
    (hne_fr : (frontier Ω).Nonempty) {z : Euc[n + 1]} (hz : z ∈ Ω) :
    ∃ x ∈ frontier Ω, ∃ s ∈ Ioc (0 : ℝ) ((n : ℝ) / H x),
      (∀ y ∈ Ωᶜ, s ≤ ‖y - (x - s • N x)‖) ∧ x - s • N x = z := by
  obtain ⟨x, hx_fr, hx_min⟩ :=
    hΩ.isCompact_frontier.exists_isMinOn (f := fun y ↦ ‖y - z‖) hne_fr
      (continuous_id.sub (continuous_const (y := z))).norm.continuousOn
  let s : ℝ := ‖x - z‖
  have hxz : x - z ≠ 0 := sub_ne_zero.mpr fun h ↦ by
    subst h
    exact hx_fr.2 (hΩ.1.interior_eq.symm ▸ hz)
  have hs_pos : 0 < s := norm_pos_iff.mpr hxz
  have hBz_sub : Metric.ball z s ⊆ Ω := by
    refine subset_of_isPreconnected_disjoint_frontier hΩ.1
      (convex_ball z s).isPreconnected ⟨z, mem_ball_self hs_pos, hz⟩ ?_
    refine disjoint_left.mpr fun y hyB hyfr ↦ ?_
    have hle : s ≤ ‖y - z‖ := hx_min hyfr
    have hlt : ‖y - z‖ < s := by simpa [Metric.mem_ball, dist_eq_norm] using hyB
    linarith
  let g₁ : Euc[n + 1] := s⁻¹ • (x - z)
  have hg₁_norm : ‖g₁‖ = 1 := by
    dsimp [g₁]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hs_pos), inv_mul_cancel₀ hs_pos.ne']
  rcases hH.1 x hx_fr with ⟨hν1, U, hU, hxU, φ, hφcd, hφΩ, hφfr, hgφ_ne, hν_eq⟩
  have hgφ_pos : 0 < ‖gradient φ x‖ := norm_pos_iff.mpr hgφ_ne
  have hφ_fd : HasFDerivAt φ (InnerProductSpace.toDual ℝ Euc[n + 1] (gradient φ x)) x :=
    hasGradientAt_iff_hasFDerivAt.mp
      (((hφcd.contDiffAt (hU.mem_nhds hxU)).differentiableAt (by norm_num)).hasGradientAt)
  have hhalf : ∀ w : Euc[n + 1], inner ℝ g₁ w < 0 → inner ℝ (ν x) w ≤ 0 := fun w hw ↦ by
    have hxw : inner ℝ (x - z) w < 0 := by
      dsimp [g₁] at hw; rw [real_inner_smul_left] at hw
      by_contra hge; push Not at hge
      exact (not_le_of_gt hw) (mul_nonneg (inv_nonneg.mpr hs_pos.le) hge)
    have hlin : HasDerivAt (fun r : ℝ ↦ x + r • w) w 0 :=
      (((hasDerivAt_id (0 : ℝ)).smul_const w).const_add x).congr_deriv (one_smul ℝ w)
    have hd_sq : HasDerivAt (fun r : ℝ ↦ ‖(x + r • w) - z‖ ^ 2)
        (2 * inner ℝ (x - z) w) 0 := by
      have hrew : (fun r : ℝ ↦ ‖(x + r • w) - z‖ ^ 2) =
          fun r : ℝ ↦ s ^ 2 + 2 * r * inner ℝ (x - z) w + r ^ 2 * ‖w‖ ^ 2 := by
        funext r
        rw [show (x + r • w) - z = (x - z) + r • w by abel, norm_add_sq_real,
          real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
        dsimp [s]; ring
      rw [hrew]
      have hd1 : HasDerivAt (fun r : ℝ ↦ s ^ 2 + 2 * r * inner ℝ (x - z) w)
          (2 * inner ℝ (x - z) w) 0 := by
        have h0 := (((hasDerivAt_id (0 : ℝ)).const_mul (2 : ℝ)).mul_const
          (inner ℝ (x - z) w)).const_add (s ^ 2)
        exact h0.congr_deriv (by ring)
      have hd2 : HasDerivAt (fun r : ℝ ↦ r ^ 2 * ‖w‖ ^ 2) 0 0 := by
        have h0 := ((hasDerivAt_id (0 : ℝ)).pow 2).mul_const (‖w‖ ^ 2)
        exact h0.congr_deriv (by simp)
      exact (hd1.add hd2).congr_deriv (by ring)
    have hd_φ : HasDerivAt (fun r : ℝ ↦ φ (x + r • w)) (inner ℝ (gradient φ x) w) 0 := by
      have hfd0 : HasFDerivAt φ
          (InnerProductSpace.toDual ℝ Euc[n + 1] (gradient φ x)) (x + (0 : ℝ) • w) := by
        simpa using hφ_fd
      exact (hfd0.comp_hasDerivAt 0 hlin).congr_deriv InnerProductSpace.toDual_apply_apply
    have ht_sq := (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).mp hd_sq.hasDerivWithinAt
    have ht_φ := (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).mp hd_φ.hasDerivWithinAt
    have hφx0 : φ (x + (0 : ℝ) • w) = 0 := by simp [(hφfr x hxU).mp hx_fr]
    have hsq0 : ‖(x + (0 : ℝ) • w) - z‖ ^ 2 = s ^ 2 := by simp [s]
    have hev_φ : ∀ᶠ r in 𝓝[>] (0 : ℝ), slope (fun r' ↦ φ (x + r' • w)) 0 r ≤ 0 := by
      have hcont_lin : ContinuousAt (fun r : ℝ ↦ x + r • w) 0 :=
        (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
      have hU_nhds : (fun r : ℝ ↦ x + r • w) ⁻¹' U ∈ 𝓝 (0 : ℝ) :=
        hcont_lin.preimage_mem_nhds (by simpa using hU.mem_nhds hxU)
      filter_upwards [ht_sq.eventually (gt_mem_nhds (by linarith : 2 * inner ℝ (x - z) w < 0)),
        self_mem_nhdsWithin, nhdsWithin_le_nhds hU_nhds] with r hr_sq hr_pos hr_U
      rw [slope_def_field, hsq0, sub_zero, div_lt_iff₀ hr_pos, zero_mul, sub_lt_iff_lt_add,
        zero_add] at hr_sq
      have hr_norm : ‖(x + r • w) - z‖ < s := by
        nlinarith [norm_nonneg ((x + r • w) - z), hs_pos]
      have hr_Ω : x + r • w ∈ Ω := hBz_sub (by simpa [Metric.mem_ball, dist_eq_norm] using hr_norm)
      have hr_φlt : φ (x + r • w) < 0 := (hφΩ (x + r • w) hr_U).mp hr_Ω
      rw [slope_def_field, hφx0, sub_zero, sub_zero]
      exact div_nonpos_of_nonpos_of_nonneg hr_φlt.le hr_pos.le
    have hgrad_le : inner ℝ (gradient φ x) w ≤ 0 :=
      le_of_tendsto ht_φ hev_φ
    rw [hν_eq, real_inner_smul_left]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hgφ_pos.le) hgrad_le
  have hν_eq_g₁ : ν x = g₁ := unitNormal_eq_of_halfspace_le hg₁_norm hν1 hhalf
  have hzx : x - s • N x = z := by
    rw [hN_eq x hx_fr, hν_eq_g₁]
    dsimp [g₁]
    rw [smul_smul, mul_inv_cancel₀ hs_pos.ne', one_smul]
    abel
  have hinsc_wulff :
      {w : Euc[n + 1] | dualNorm (norm : Euc[n + 1] → ℝ)
        (w - (x - s • gradient (norm : Euc[n + 1] → ℝ) (ν x))) < s} ⊆ Ω := by
    intro w hw
    have hw' : ‖w - z‖ < s := by
      change dualNorm (norm : Euc[n + 1] → ℝ)
        (w - (x - s • gradient (norm : Euc[n + 1] → ℝ) (ν x))) < s at hw
      rw [dualNorm_norm, gradient_norm_eq_self_of_norm_eq_one hν1, ← hN_eq x hx_fr, hzx] at hw
      exact hw
    exact hBz_sub (by simpa [Metric.mem_ball, dist_eq_norm] using hw')
  have hMC := hasAnisotropicMeanCurvature_norm_of_hasMeanCurvature hH
  have hN_grad : ∀ w ∈ univ ∩ frontier Ω, N w = gradient (norm : Euc[n + 1] → ℝ) (ν w) :=
    fun w hw ↦ by
      rw [hN_eq w hw.2, gradient_norm_eq_self_of_norm_eq_one (hH.1 w hw.2).1]
  have hbnd := inscribed_wulff_det_bound hn isAnisotropicNorm_norm isUniformlyConvexSq_norm hMC
    hx_fr isOpen_univ (mem_univ x) hN_cd.contDiffOn hN_grad hs_pos hinsc_wulff
  have hs_le : s ≤ (n : ℝ) / H x := (le_div_iff₀ (hH_pos x hx_fr)).mpr hbnd.1
  refine ⟨x, hx_fr, s, ⟨hs_pos, hs_le⟩, fun y hyc ↦ ?_, hzx⟩
  rw [hzx]
  by_contra hlt
  push Not at hlt
  exact hyc (hBz_sub (by simpa [Metric.mem_ball, dist_eq_norm] using hlt))

end InwardContact

/-! ### 2. Variable-Curvature Volume Squeeze and Pointwise Equality Rigidity -/

section VolumeSqueeze

private lemma heintze_karcher_package {n : ℕ} (hn : 1 ≤ n)
    {Ω : Set Euc[n + 1]} (hΩ : IsC2BoundedOpen n Ω)
    {ν N : Euc[n + 1] → Euc[n + 1]} {H : Euc[n + 1] → ℝ}
    (hH : HasMeanCurvature Ω ν H) (hH_pos : ∀ x ∈ frontier Ω, 0 < H x)
    (hN_cd : ContDiff ℝ 1 N) (hN_eq : ∀ x ∈ frontier Ω, N x = ν x)
    {x₁ : Euc[n + 1]} (hx₁ : x₁ ∈ frontier Ω) :
    ((n : ℝ) + 1) * euclideanVolume n Ω ≤ heintzeKarcherIntegral n Ω H ∧
      (((n : ℝ) + 1) * euclideanVolume n Ω = heintzeKarcherIntegral n Ω H →
        let T₁ : ℝ := (n : ℝ) / H x₁
        Metric.ball (x₁ - T₁ • ν x₁) T₁ ⊆ Ω ∧
          ∀ v ∈ (ℝ ∙ ν x₁)ᗮ, fderiv ℝ N x₁ v = (H x₁ / (n : ℝ)) • v) := by
  classical
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hH_cont : ContinuousOn H (frontier Ω) := hH.continuousOn_frontier hΩ
  have hMC := hasAnisotropicMeanCurvature_norm_of_hasMeanCurvature hH
  have hN_grad : ∀ w ∈ univ ∩ frontier Ω, N w = gradient (norm : Euc[n + 1] → ℝ) (ν w) :=
    fun w hw ↦ by
      rw [hN_eq w hw.2, gradient_norm_eq_self_of_norm_eq_one (hH.1 w hw.2).1]
  -- Global upper radius bound `T_hi ≥ n / H x` on compact `frontier Ω`.
  obtain ⟨x_min, hx_min_fr, hx_min⟩ :=
    hΩ.isCompact_frontier.exists_isMinOn ⟨x₁, hx₁⟩ hH_cont
  let H_min : ℝ := H x_min
  have hH_min_pos : 0 < H_min := hH_pos x_min hx_min_fr
  let T_hi : ℝ := (n : ℝ) / H_min
  have hT_hi_pos : 0 < T_hi := div_pos hn_pos hH_min_pos
  have hT_le : ∀ x ∈ frontier Ω, (n : ℝ) / H x ≤ T_hi := fun x hx ↦
    div_le_div_of_nonneg_left hn_pos.le hH_min_pos (hx_min hx)
  -- Closedness of the contact condition `S_closed`.
  let Φg : Euc[n + 1] × ℝ → Euc[n + 1] := fun q ↦ q.1 - q.2 • N q.1
  have hΦg_cont : Continuous Φg :=
    continuous_fst.sub (continuous_snd.smul (hN_cd.continuous.comp continuous_fst))
  let S_closed : Set (Euc[n + 1] × ℝ) :=
    ⋂ y ∈ Ωᶜ, {q : Euc[n + 1] × ℝ | q.2 ≤ ‖y - Φg q‖}
  have hS_closed : IsClosed S_closed :=
    isClosed_biInter fun y _ ↦
      isClosed_le continuous_snd (continuous_const.sub hΦg_cont).norm
  have hinsc_of_S : ∀ {x : Euc[n + 1]} {s : ℝ}, x ∈ frontier Ω → 0 < s → (x, s) ∈ S_closed →
      Metric.ball (x - s • ν x) s ⊆ Ω := by
    intro x s hx _ hmem w hw
    by_contra hwc
    have hle : s ≤ ‖w - Φg (x, s)‖ := mem_iInter₂.mp hmem w hwc
    dsimp [Φg] at hle
    rw [hN_eq x hx] at hle
    have hlt : ‖w - (x - s • ν x)‖ < s := by simpa [Metric.mem_ball, dist_eq_norm] using hw
    linarith
  let detF : Euc[n + 1] → ℝ → ℝ := ambWeingartenDet N (fderiv ℝ N)
  have hdetF_cont : Continuous (fun q : Euc[n + 1] × ℝ ↦ detF q.1 q.2) :=
    continuous_ambWeingartenDet hN_cd.continuous (hN_cd.continuous_fderiv one_ne_zero)
  have hdetF_bound : ∀ {x : Euc[n + 1]} {s : ℝ},
      x ∈ frontier Ω → 0 < s → (x, s) ∈ S_closed →
      s ≤ (n : ℝ) / H x ∧ 0 ≤ detF x s ∧ detF x s ≤ (1 - s * H x / (n : ℝ)) ^ n := by
    intro x s hx hs hmem
    have hν1 : ‖ν x‖ = 1 := (hH.1 x hx).1
    have hmem_W := fderiv_cahnHoffman_mem_orth isAnisotropicNorm_norm isUniformlyConvexSq_norm
      hH.1 hx isOpen_univ (mem_univ x) hN_cd.contDiffOn hN_grad
    have hinsc_w :
        {w : Euc[n + 1] | dualNorm (norm : Euc[n + 1] → ℝ)
          (w - (x - s • gradient (norm : Euc[n + 1] → ℝ) (ν x))) < s} ⊆ Ω := by
      intro w hw
      change dualNorm (norm : Euc[n + 1] → ℝ)
        (w - (x - s • gradient (norm : Euc[n + 1] → ℝ) (ν x))) < s at hw
      rw [dualNorm_norm, gradient_norm_eq_self_of_norm_eq_one hν1] at hw
      exact hinsc_of_S hx hs hmem (by simpa [Metric.mem_ball, dist_eq_norm] using hw)
    have hbnd := inscribed_wulff_det_bound hn isAnisotropicNorm_norm isUniformlyConvexSq_norm
      hMC hx isOpen_univ (mem_univ x) hN_cd.contDiffOn hN_grad hs hinsc_w
    dsimp [detF]
    rw [ambWeingartenDet_eq_det_restrict (hN_eq x hx) hν1 hmem_W s]
    exact ⟨(le_div_iff₀ (hH_pos x hx)).mpr hbnd.1, hbnd.2.1, hbnd.2.2⟩
  -- Finite adapted chart cover with `x₁` at index `0`.
  have hchart_all : ∀ x : frontier Ω,
      ∃ (e : Euc[n + 1] ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × Euc[n])) (g : Euc[n] → ℝ) (a b : ℝ),
        e x.val = 0 ∧ 0 < a ∧ 0 < b ∧ ContDiff ℝ 2 g ∧ g 0 = 0 ∧
        (∀ z ∈ TauCeti.normalCylinder a b,
          e.symm z ∈ frontier Ω ↔ (WithLp.ofLp z).1 = g (WithLp.ofLp z).2) ∧
        (∀ y ∈ TauCeti.normalGraphEmbedding g ⁻¹' TauCeti.normalCylinder a b,
          e.linear (ν (e.symm (TauCeti.normalGraphEmbedding g y))) =
            -(Real.sqrt (1 + ‖fderiv ℝ g y‖ ^ 2))⁻¹ • WithLp.toLp 2 (1, -gradient g y)) := by
    intro x
    obtain ⟨e, g, a, b, hex, -, ha, hb, hg_cd, -, hg0, -, -, hmem_fr, -, hnorm_f⟩ :=
      exists_c2GraphChart_of_isC2BoundedOpen hn hΩ hH.1 x.property
    exact ⟨e, g, a, b, hex, ha, hb, hg_cd, hg0, hmem_fr, hnorm_f⟩
  choose e_ch g_ch a_ch b_ch hex_ch ha_ch hb_ch hg_cd_ch hg0_ch hmem_fr_ch hnorm_ch using hchart_all
  let cyl_ch : frontier Ω → Set Euc[n + 1] :=
    fun x ↦ (e_ch x).symm '' TauCeti.normalCylinder (a_ch x) (b_ch x)
  have hcyl_open : ∀ x : frontier Ω, IsOpen (cyl_ch x) := fun x ↦
    (e_ch x).symm.toHomeomorph.isOpenMap _ (TauCeti.isOpen_normalCylinder _ _)
  have hx_in_cyl : ∀ x : frontier Ω, x.val ∈ cyl_ch x := fun x ↦
    ⟨0, TauCeti.zero_mem_normalCylinder (ha_ch x) (hb_ch x),
      by rw [← hex_ch x, (e_ch x).symm_apply_apply]⟩
  obtain ⟨t_sub, ht_sub⟩ := hΩ.isCompact_frontier.elim_finite_subcover
    cyl_ch hcyl_open (fun x hx ↦ mem_iUnion.mpr ⟨⟨x, hx⟩, hx_in_cyl ⟨x, hx⟩⟩)
  let L : List (frontier Ω) := ⟨x₁, hx₁⟩ :: t_sub.toList
  let m : ℕ := t_sub.toList.length
  have hL_len : L.length = m + 1 := rfl
  let pt : Fin (m + 1) → frontier Ω := fun i ↦ L.get (i.cast hL_len.symm)
  have hpt0 : pt 0 = ⟨x₁, hx₁⟩ := rfl
  let e : Fin (m + 1) → Euc[n + 1] ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × Euc[n]) := fun i ↦ e_ch (pt i)
  let g : Fin (m + 1) → Euc[n] → ℝ := fun i ↦ g_ch (pt i)
  let a : Fin (m + 1) → ℝ := fun i ↦ a_ch (pt i)
  let b : Fin (m + 1) → ℝ := fun i ↦ b_ch (pt i)
  let C : Fin (m + 1) → Set Euc[n + 1] := fun i ↦ cyl_ch (pt i)
  have hC_cov : frontier Ω ⊆ ⋃ i : Fin (m + 1), C i := fun x hx ↦ by
    obtain ⟨p, hp_mem, hxp⟩ := mem_iUnion₂.mp (ht_sub hx)
    have hp_list : p ∈ t_sub.toList := Finset.mem_toList.mpr hp_mem
    obtain ⟨k, hk⟩ := List.mem_iff_get.mp hp_list
    refine mem_iUnion.mpr ⟨⟨(k : ℕ) + 1, by omega⟩, ?_⟩
    have hget : pt ⟨(k : ℕ) + 1, by omega⟩ = p := by dsimp [pt, L]; simpa using hk
    simpa [C, hget] using hxp
  let B : Fin (m + 1) → Set Euc[n + 1] := fun i ↦
    (frontier Ω ∩ C i) \ ⋃ j ∈ Finset.Iio i, C j
  have hB_meas : ∀ i, MeasurableSet (B i) := fun i ↦
    (isClosed_frontier.measurableSet.inter (hcyl_open (pt i)).measurableSet).diff
      (Finset.measurableSet_biUnion _ fun j _ ↦ (hcyl_open (pt j)).measurableSet)
  have hB0 : B 0 = frontier Ω ∩ C 0 := by simp [B]
  have hB_disj : Pairwise (Disjoint on B) := fun i j hij ↦ by
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · refine disjoint_left.mpr fun x hxi hxj ↦ hxj.2 ?_
      exact mem_biUnion (Finset.mem_Iio.mpr hlt) hxi.1.2
    · refine disjoint_left.mpr fun x hxi hxj ↦ hxi.2 ?_
      exact mem_biUnion (Finset.mem_Iio.mpr hgt) hxj.1.2
  have hB_union : (⋃ i : Fin (m + 1), B i) = frontier Ω := by
    refine Subset.antisymm (iUnion_subset fun i x hx ↦ hx.1.1) fun x hx ↦ ?_
    obtain ⟨i₀, hxi₀⟩ := mem_iUnion.mp (hC_cov hx)
    let Sx : Finset (Fin (m + 1)) := Finset.univ.filter (fun i ↦ x ∈ C i)
    have hSx_ne : Sx.Nonempty := ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxi₀⟩⟩
    let imin := Sx.min' hSx_ne
    have himin_in : x ∈ C imin := (Finset.mem_filter.mp (Sx.min'_mem hSx_ne)).2
    refine mem_iUnion.mpr ⟨imin, ⟨hx, himin_in⟩, ?_⟩
    intro hprev
    obtain ⟨j, hj_lt, hxj⟩ := mem_iUnion₂.mp hprev
    have hj_mem : j ∈ Sx := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxj⟩
    exact (not_le_of_gt (Finset.mem_Iio.mp hj_lt)) (Sx.min'_le j hj_mem)
  let ψ : Fin (m + 1) → Euc[n] → Euc[n + 1] :=
    fun i y ↦ (e i).symm (TauCeti.normalGraphEmbedding (g i) y)
  have hψ_cont : ∀ i, Continuous (ψ i) := fun i ↦
    (e i).symm.continuous.comp (continuous_normalGraphEmbedding (hg_cd_ch (pt i)).continuous)
  let U_cyl : Fin (m + 1) → Set Euc[n] :=
    fun i ↦ TauCeti.normalGraphEmbedding (g i) ⁻¹' TauCeti.normalCylinder (a i) (b i)
  have hU_cyl_open : ∀ i, IsOpen (U_cyl i) := fun i ↦
    (TauCeti.isOpen_normalCylinder _ _).preimage
      (continuous_normalGraphEmbedding (hg_cd_ch (pt i)).continuous)
  let S_param : Fin (m + 1) → Set Euc[n] :=
    fun i ↦ {y ∈ U_cyl i | ψ i y ∈ B i}
  have hS_param_meas : ∀ i, MeasurableSet (S_param i) := fun i ↦
    (hU_cyl_open i).measurableSet.inter ((hB_meas i).preimage (hψ_cont i).measurable)
  have hS_param0 : S_param 0 = U_cyl 0 := by
    ext y; simp only [S_param, mem_sep_iff, hB0, mem_inter_iff, and_iff_left_iff_imp]
    intro hy
    exact ⟨(hmem_fr_ch (pt 0) _ hy).mpr (by simp; rfl), ⟨_, hy, rfl⟩⟩
  have h0_in_U0 : (0 : Euc[n]) ∈ U_cyl 0 := by
    change TauCeti.normalGraphEmbedding (g 0) 0 ∈ TauCeti.normalCylinder (a 0) (b 0)
    have hng0 : TauCeti.normalGraphEmbedding (g 0) 0 = 0 := by
      rw [normalGraphEmbedding_eq]; dsimp [g]; rw [hg0_ch (pt 0)]; rfl
    rw [hng0]
    exact TauCeti.zero_mem_normalCylinder (ha_ch (pt 0)) (hb_ch (pt 0))
  have hψ0_zero : ψ 0 0 = x₁ := by
    dsimp [ψ]
    have hng0 : TauCeti.normalGraphEmbedding (g 0) 0 = 0 := by
      rw [normalGraphEmbedding_eq]; dsimp [g]; rw [hg0_ch (pt 0)]; rfl
    rw [hng0, ← hex_ch (pt 0), (e 0).symm_apply_apply, hpt0]
  have himg_S_param : ∀ i,
      TauCeti.normalGraphEmbedding (g i) '' S_param i = (e i).symm ⁻¹' B i := fun i ↦ by
    ext z; constructor
    · rintro ⟨y, hy, rfl⟩; exact hy.2
    · intro hzB
      have hzBi : (e i).symm z ∈ B i := hzB
      rcases hzBi.1.2 with ⟨w, hw, hwz⟩
      have hzw : z = w := (e i).symm.injective hwz.symm; subst hzw
      have hfst : (WithLp.ofLp z).1 = g i (WithLp.ofLp z).2 :=
        (hmem_fr_ch (pt i) z hw).mp hzBi.1.1
      have hng : TauCeti.normalGraphEmbedding (g i) z.snd = z := by
        rw [normalGraphEmbedding_eq]
        exact WithLp.ofLp_injective 2 (Prod.ext hfst.symm rfl)
      refine ⟨z.snd, ⟨?_, ?_⟩, hng⟩
      · rwa [mem_preimage, hng]
      · dsimp [ψ]; rwa [hng]
  -- Parametrize `Ω` by chart pieces `Φ_chart i '' A_chart i`.
  let Φ_chart : Fin (m + 1) → WithLp 2 (ℝ × Euc[n]) → Euc[n + 1] :=
    fun i p ↦ ψ i p.snd - p.fst • N (ψ i p.snd)
  let A_chart : Fin (m + 1) → Set (WithLp 2 (ℝ × Euc[n])) := fun i ↦
    {p : WithLp 2 (ℝ × Euc[n]) |
      p.fst ∈ Ioc 0 T_hi ∧ p.snd ∈ S_param i ∧ (ψ i p.snd, p.fst) ∈ S_closed}
  have hA_meas : ∀ i, MeasurableSet (A_chart i) := fun i ↦ by
    have hm1 : MeasurableSet {p : WithLp 2 (ℝ × Euc[n]) | p.fst ∈ Ioc 0 T_hi} :=
      measurableSet_Ioc.preimage (WithLp.continuous_fst 2 ℝ Euc[n]).measurable
    have hm2 : MeasurableSet {p : WithLp 2 (ℝ × Euc[n]) | p.snd ∈ S_param i} :=
      (hS_param_meas i).preimage (WithLp.continuous_snd 2 ℝ Euc[n]).measurable
    have hm3 : MeasurableSet {p : WithLp 2 (ℝ × Euc[n]) | (ψ i p.snd, p.fst) ∈ S_closed} :=
      hS_closed.measurableSet.preimage
        (((hψ_cont i).comp (WithLp.continuous_snd 2 ℝ Euc[n])).prodMk
          (WithLp.continuous_fst 2 ℝ Euc[n])).measurable
    exact hm1.inter (hm2.inter hm3)
  have hΩ_sub : Ω ⊆ ⋃ i : Fin (m + 1), Φ_chart i '' A_chart i := fun z hz ↦ by
    obtain ⟨x, hx_fr, s, hs_Ioc, hS_mem, hzx⟩ :=
      exists_inward_ball_contact hn hΩ hH hH_pos hN_cd hN_eq ⟨x₁, hx₁⟩ hz
    obtain ⟨i, hxi⟩ := mem_iUnion.mp (hB_union.symm ▸ hx_fr)
    have hpre : e i x ∈ (e i).symm ⁻¹' B i := by simpa using hxi
    rw [← himg_S_param i] at hpre
    rcases hpre with ⟨y, hyS, hng_y⟩
    have hψy : ψ i y = x := by dsimp [ψ]; rw [hng_y, (e i).symm_apply_apply]
    refine mem_iUnion.mpr ⟨i, ⟨WithLp.toLp 2 (s, y),
      ⟨⟨hs_Ioc.1, hs_Ioc.2.trans (hT_le x hx_fr)⟩, hyS, ?_⟩, ?_⟩⟩
    · change (ψ i y, s) ∈ S_closed; rw [hψy]; exact mem_iInter₂.mpr hS_mem
    · dsimp [Φ_chart]; rwa [hψy]
  -- Evaluate chart Jacobian integrals via Tonelli and normal-graph area formula.
  let indS : Euc[n + 1] → ℝ → ℝ≥0∞ :=
    fun x s ↦ S_closed.indicator (fun q ↦ ENNReal.ofReal (detF q.1 q.2)) (x, s)
  have hindS_meas : Measurable (Function.uncurry indS) :=
    (ENNReal.measurable_ofReal.comp hdetF_cont.measurable).indicator hS_closed.measurableSet
  have hindS_zero_of_gt : ∀ {x : Euc[n + 1]} {s : ℝ}, x ∈ frontier Ω → (n : ℝ) / H x < s →
      indS x s = 0 := fun {x s} hx hgt ↦ by
    have hnot : (x, s) ∉ S_closed := fun hmem ↦
      (not_le_of_gt hgt) (hdetF_bound hx ((div_pos hn_pos (hH_pos x hx)).trans hgt) hmem).1
    simp [indS, indicator_of_notMem hnot]
  have hindS_le : ∀ {x : Euc[n + 1]} {s : ℝ}, x ∈ frontier Ω → s ∈ Ioc 0 ((n : ℝ) / H x) →
      indS x s ≤ ENNReal.ofReal ((1 - s / ((n : ℝ) / H x)) ^ n) := fun {x s} hx hs ↦ by
    by_cases hmem : (x, s) ∈ S_closed
    · simp only [indS, indicator_of_mem hmem]
      have hb := (hdetF_bound hx hs.1 hmem).2.2
      have hratio : s * H x / (n : ℝ) = s / ((n : ℝ) / H x) := by
        field_simp [(hH_pos x hx).ne', hn_pos.ne']
      rw [hratio] at hb
      exact ENNReal.ofReal_le_ofReal hb
    · simp [indS, indicator_of_notMem hmem]
  have hchart_bound : ∀ i : Fin (m + 1),
      volume (Φ_chart i '' A_chart i) ≤
        ∫⁻ q in Ioc 0 T_hi ×ˢ S_param i,
          ENNReal.ofReal (Real.sqrt (1 + ‖fderiv ℝ (g i) q.2‖ ^ 2)) *
            indS (ψ i q.2) q.1 := fun i ↦ by
    have h1 := volume_image_le_lintegral_normDet_fderiv (e i).symm.linearIsometryEquiv (hA_meas i)
      fun p hp ↦ (normDet_fderiv_inwardNormal_chart hH.1 hN_cd hN_eq
        (hg_cd_ch (pt i)) (hmem_fr_ch (pt i)) (hnorm_ch (pt i)) hp.2.1.1).1
    have hme : MeasurableEmbedding (WithLp.toLp 2 : ℝ × Euc[n] → WithLp 2 (ℝ × Euc[n])) :=
      (WithLp.homeomorphProd 2 ℝ Euc[n]).symm.measurableEmbedding
    have hmp := WithLp.volume_preserving_toLp ℝ Euc[n]
    have hrew : ∫⁻ p in A_chart i, ENNReal.ofReal (fderiv ℝ (Φ_chart i) p).toLinearMap.normDet =
        ∫⁻ q in Ioc 0 T_hi ×ˢ S_param i,
          ENNReal.ofReal (Real.sqrt (1 + ‖fderiv ℝ (g i) q.2‖ ^ 2)) *
            indS (ψ i q.2) q.1 := by
      let rect : Set (WithLp 2 (ℝ × Euc[n])) :=
        (WithLp.homeomorphProd 2 ℝ Euc[n]) ⁻¹' (Ioc 0 T_hi ×ˢ S_param i)
      have hsub_A : A_chart i ⊆ rect := fun p hp ↦ ⟨hp.1, hp.2.1⟩
      rw [← lintegral_indicator (hA_meas i)]
      have hpull : ∀ q : ℝ × Euc[n],
          rect.indicator (fun p : WithLp 2 (ℝ × Euc[n]) ↦
            ENNReal.ofReal (Real.sqrt (1 + ‖fderiv ℝ (g i) p.snd‖ ^ 2)) *
              indS (ψ i p.snd) p.fst) (WithLp.toLp 2 q) =
          (Ioc 0 T_hi ×ˢ S_param i).indicator (fun r : ℝ × Euc[n] ↦
            ENNReal.ofReal (Real.sqrt (1 + ‖fderiv ℝ (g i) r.2‖ ^ 2)) *
              indS (ψ i r.2) r.1) q := fun q ↦ by
        by_cases hq : q ∈ Ioc 0 T_hi ×ˢ S_param i
        · have hqp : WithLp.toLp 2 q ∈ rect := hq
          rw [indicator_of_mem hqp, indicator_of_mem hq]; rfl
        · have hqp : WithLp.toLp 2 q ∉ rect := hq
          rw [indicator_of_notMem hqp, indicator_of_notMem hq]
      have hcongr_p : ∀ p : WithLp 2 (ℝ × Euc[n]),
          (A_chart i).indicator
            (fun w ↦ ENNReal.ofReal (fderiv ℝ (Φ_chart i) w).toLinearMap.normDet) p =
          rect.indicator (fun w ↦
            ENNReal.ofReal (Real.sqrt (1 + ‖fderiv ℝ (g i) w.snd‖ ^ 2)) *
              indS (ψ i w.snd) w.fst) p := fun p ↦ by
        by_cases hp_r : p ∈ rect
        · have hy_u : p.snd ∈ U_cyl i := hp_r.2.1
          have hx_fr : ψ i p.snd ∈ frontier Ω := (hmem_fr_ch (pt i) _ hy_u).mpr (by simp; rfl)
          have hjac := (normDet_fderiv_inwardNormal_chart hH.1 hN_cd hN_eq
            (hg_cd_ch (pt i)) (hmem_fr_ch (pt i)) (hnorm_ch (pt i)) hy_u).2
          by_cases hpS : (ψ i p.snd, p.fst) ∈ S_closed
          · have hpA : p ∈ A_chart i := ⟨hp_r.1, hp_r.2, hpS⟩
            have hd_nn : 0 ≤ detF (ψ i p.snd) p.fst := (hdetF_bound hx_fr hp_r.1.1 hpS).2.1
            rw [indicator_of_mem hpA, indicator_of_mem hp_r, hjac]
            dsimp [indS, detF]
            rw [indicator_of_mem hpS, abs_of_nonneg hd_nn,
              ← ENNReal.ofReal_mul (Real.sqrt_nonneg _), mul_comm]
          · have hpA : p ∉ A_chart i := fun h ↦ hpS h.2.2
            rw [indicator_of_notMem hpA, indicator_of_mem hp_r]
            simp [indS, indicator_of_notMem hpS]
        · have hpA : p ∉ A_chart i := fun h ↦ hp_r (hsub_A h)
          rw [indicator_of_notMem hpA, indicator_of_notMem hp_r]
      simp_rw [hcongr_p]
      rw [← hmp.map_eq, hme.lintegral_map]
      simp_rw [hpull]
      rw [lintegral_indicator (measurableSet_Ioc.prod (hS_param_meas i)), Measure.volume_eq_prod]
    exact h1.trans_eq hrew
  have htonelli : ∀ i : Fin (m + 1),
      (∫⁻ q in Ioc 0 T_hi ×ˢ S_param i,
        ENNReal.ofReal (Real.sqrt (1 + ‖fderiv ℝ (g i) q.2‖ ^ 2)) *
          indS (ψ i q.2) q.1) =
        ∫⁻ x in B i, (∫⁻ s in Ioc 0 T_hi, indS x s) ∂μHE[n] := fun i ↦ by
    have hmeas_prod : Measurable (fun q : ℝ × Euc[n] ↦
        ENNReal.ofReal (Real.sqrt (1 + ‖fderiv ℝ (g i) q.2‖ ^ 2)) *
          indS (ψ i q.2) q.1) := by
      have hc1 : Continuous (fun q : ℝ × Euc[n] ↦
          Real.sqrt (1 + ‖fderiv ℝ (g i) q.2‖ ^ 2)) :=
        Real.continuous_sqrt.comp (continuous_const.add
          (((hg_cd_ch (pt i)).continuous_fderiv (by norm_num)).norm.pow 2 |>.comp continuous_snd))
      exact (ENNReal.measurable_ofReal.comp hc1.measurable).mul
        (hindS_meas.comp (((hψ_cont i).comp continuous_snd).prodMk continuous_fst).measurable)
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict,
      lintegral_prod_symm _ hmeas_prod.aemeasurable]
    have hfactor : ∀ y ∈ S_param i,
        (∫⁻ s in Ioc 0 T_hi,
          ENNReal.ofReal (Real.sqrt (1 + ‖fderiv ℝ (g i) y‖ ^ 2)) *
            indS (ψ i y) s) =
        ENNReal.ofReal (Real.sqrt (1 + ‖fderiv ℝ (g i) y‖ ^ 2)) *
          (∫⁻ s in Ioc 0 T_hi, indS (ψ i y) s) := fun y _ ↦
      lintegral_const_mul _ (hindS_meas.comp (measurable_const.prodMk measurable_id))
    rw [setLIntegral_congr_fun (hS_param_meas i) hfactor]
    have hfin : Module.finrank ℝ Euc[n] = n := finrank_euclideanSpace_fin
    have hsurf :=
      TauCeti.lintegral_normalGraphEmbedding_image_eq_lintegral_sqrt_one_add_norm_fderiv_sq_mul
        (hS_param_meas i) (fun y _ ↦ (hg_cd_ch (pt i)).differentiable (by norm_num) y)
        (fun z ↦ ∫⁻ s in Ioc 0 T_hi, indS ((e i).symm z) s)
    rw [hfin, himg_S_param i] at hsurf
    rw [← hsurf]
    have hme_e : MeasurableEmbedding ((e i).symm : WithLp 2 (ℝ × Euc[n]) → Euc[n + 1]) :=
      (e i).symm.toHomeomorph.measurableEmbedding
    have hmp_e : MeasurePreserving (e i).symm μHE[n] μHE[n] :=
      (e i).symm.toIsometryEquiv.measurePreserving_euclideanHausdorffMeasure n
    have hmap_B : Measure.map (e i).symm (μHE[n].restrict ((e i).symm ⁻¹' B i)) =
        μHE[n].restrict (B i) := by
      ext T_set hT_set
      rw [Measure.map_apply hme_e.measurable hT_set,
        Measure.restrict_apply (hme_e.measurable hT_set),
        Measure.restrict_apply hT_set, ← preimage_inter]
      exact hmp_e.measure_preimage_emb hme_e _
    rw [← hmap_B, hme_e.lintegral_map]
  -- Pointwise inner integral upper bound on `frontier Ω`.
  have hinner_eq_trunc : ∀ {x : Euc[n + 1]}, x ∈ frontier Ω →
      (∫⁻ s in Ioc 0 T_hi, indS x s) = ∫⁻ s in Ioc 0 ((n : ℝ) / H x), indS x s := fun {x} hx ↦ by
    have hsub : Ioc 0 ((n : ℝ) / H x) ⊆ Ioc 0 T_hi := Ioc_subset_Ioc_right (hT_le x hx)
    have hdiff : Ioc 0 T_hi = Ioc 0 ((n : ℝ) / H x) ∪ Ioc ((n : ℝ) / H x) T_hi :=
      (Ioc_union_Ioc_eq_Ioc (div_pos hn_pos (hH_pos x hx)).le (hT_le x hx)).symm
    have hdisj : Disjoint (Ioc 0 ((n : ℝ) / H x)) (Ioc ((n : ℝ) / H x) T_hi) :=
      Ioc_disjoint_Ioc_of_le le_rfl
    rw [hdiff, lintegral_union measurableSet_Ioc hdisj]
    have hzero : ∫⁻ s in Ioc ((n : ℝ) / H x) T_hi, indS x s = 0 := by
      calc ∫⁻ s in Ioc ((n : ℝ) / H x) T_hi, indS x s
          = ∫⁻ _ in Ioc ((n : ℝ) / H x) T_hi, (0 : ℝ≥0∞) :=
            setLIntegral_congr_fun measurableSet_Ioc fun s hs ↦ hindS_zero_of_gt hx hs.1
        _ = 0 := lintegral_zero
    rw [hzero, add_zero]
  have hinner_le : ∀ {x : Euc[n + 1]}, x ∈ frontier Ω →
      (∫⁻ s in Ioc 0 T_hi, indS x s) ≤
        ENNReal.ofReal (((n : ℝ) / H x) / ((n : ℝ) + 1)) := fun {x} hx ↦ by
    rw [hinner_eq_trunc hx, ← lintegral_one_sub_div_pow n (div_pos hn_pos (hH_pos x hx))]
    exact setLIntegral_mono' measurableSet_Ioc fun s hs ↦ hindS_le hx hs
  have hpiece_le : ∀ i : Fin (m + 1),
      (∫⁻ x in B i, (∫⁻ s in Ioc 0 T_hi, indS x s) ∂μHE[n]) ≤
        ∫⁻ x in B i, ENNReal.ofReal (((n : ℝ) / H x) / ((n : ℝ) + 1)) ∂μHE[n] :=
    fun i ↦ setLIntegral_mono' (hB_meas i) fun x hx ↦ hinner_le hx.1.1
  have hvol_le_sum : volume Ω ≤
      ∑ i : Fin (m + 1), ∫⁻ x in B i, (∫⁻ s in Ioc 0 T_hi, indS x s) ∂μHE[n] := by
    calc volume Ω ≤ volume (⋃ i : Fin (m + 1), Φ_chart i '' A_chart i) := measure_mono hΩ_sub
      _ ≤ ∑ i : Fin (m + 1), volume (Φ_chart i '' A_chart i) := measure_iUnion_fintype_le _ _
      _ ≤ ∑ i : Fin (m + 1), ∫⁻ x in B i, (∫⁻ s in Ioc 0 T_hi, indS x s) ∂μHE[n] :=
          Finset.sum_le_sum fun i _ ↦ (hchart_bound i).trans_eq (htonelli i)
  -- Relate total RHS `lintegral` to `heintzeKarcherIntegral n Ω H`.
  have hHK_int : IntegrableOn (fun x ↦ (n : ℝ) / H x) (frontier Ω) μHE[n] := by
    have hcont_div : ContinuousOn (fun x ↦ (n : ℝ) / H x) (frontier Ω) :=
      continuousOn_const.div hH_cont fun x hx ↦ (hH_pos x hx).ne'
    have hconst : IntegrableOn (fun _ : Euc[n + 1] ↦ T_hi) (frontier Ω) μHE[n] :=
      integrableOn_const (hs := hΩ.measure_frontier_lt_top.ne)
    exact hconst.mono' (hcont_div.aestronglyMeasurable isClosed_frontier.measurableSet)
      (by
        filter_upwards [ae_restrict_mem isClosed_frontier.measurableSet] with x hx
        rw [Real.norm_of_nonneg (div_nonneg hn_pos.le (hH_pos x hx).le)]
        exact hT_le x hx)
  have hsum_hi : (∑ i : Fin (m + 1),
      ∫⁻ x in B i, ENNReal.ofReal (((n : ℝ) / H x) / ((n : ℝ) + 1)) ∂μHE[n]) =
        ENNReal.ofReal (heintzeKarcherIntegral n Ω H / ((n : ℝ) + 1)) := by
    have hiUnion := lintegral_iUnion (μ := μHE[n]) hB_meas hB_disj
      (fun x ↦ ENNReal.ofReal (((n : ℝ) / H x) / ((n : ℝ) + 1)))
    rw [tsum_fintype, hB_union] at hiUnion
    rw [← hiUnion]
    have hint_div : IntegrableOn (fun x ↦ ((n : ℝ) / H x) / ((n : ℝ) + 1)) (frontier Ω) μHE[n] :=
      hHK_int.div_const ((n : ℝ) + 1)
    rw [← ofReal_integral_eq_lintegral_ofReal hint_div (by
      filter_upwards [ae_restrict_mem isClosed_frontier.measurableSet] with x hx
      exact div_nonneg (div_nonneg hn_pos.le (hH_pos x hx).le) hn1_pos.le),
      integral_div, heintzeKarcherIntegral_def]
  have hvol_le_HK : volume Ω ≤ ENNReal.ofReal (heintzeKarcherIntegral n Ω H / ((n : ℝ) + 1)) :=
    hvol_le_sum.trans ((Finset.sum_le_sum fun i _ ↦ hpiece_le i).trans_eq hsum_hi)
  have hHK_nn : 0 ≤ heintzeKarcherIntegral n Ω H / ((n : ℝ) + 1) := by
    refine div_nonneg ?_ hn1_pos.le
    rw [heintzeKarcherIntegral_def]
    exact setIntegral_nonneg isClosed_frontier.measurableSet fun x hx ↦
      div_nonneg hn_pos.le (hH_pos x hx).le
  have hineq : ((n : ℝ) + 1) * euclideanVolume n Ω ≤ heintzeKarcherIntegral n Ω H := by
    have hlt_top : volume Ω < ⊤ := hΩ.2.1.measure_lt_top
    have h1 := (ENNReal.toReal_le_toReal hlt_top.ne ENNReal.ofReal_ne_top).mpr hvol_le_HK
    rw [← euclideanVolume_def, ENNReal.toReal_ofReal hHK_nn] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 hn1_pos.le
    rwa [mul_div_cancel₀ _ hn1_pos.ne'] at h2
  refine ⟨hineq, fun heq ↦ ?_⟩
  -- Equality case: squeeze on open domain `U0 := {(s, y) | y ∈ U_cyl 0 ∧ 0 < s < n / H (ψ 0 y)}`.
  have hvol_eq : volume Ω = ENNReal.ofReal (heintzeKarcherIntegral n Ω H / ((n : ℝ) + 1)) := by
    have hlt_top : volume Ω < ⊤ := hΩ.2.1.measure_lt_top
    have hdiv : euclideanVolume n Ω = heintzeKarcherIntegral n Ω H / ((n : ℝ) + 1) := by
      rw [← heq, mul_div_cancel_left₀ _ hn1_pos.ne']
    rw [← hdiv, euclideanVolume_def, ENNReal.ofReal_toReal hlt_top.ne]
  have hHψ0_cont : ContinuousOn (fun y : Euc[n] ↦ H (ψ 0 y)) (U_cyl 0) :=
    hH_cont.comp (hψ_cont 0).continuousOn fun y hy ↦ (hmem_fr_ch (pt 0) _ hy).mpr (by simp; rfl)
  have hTψ0_cont : ContinuousOn (fun y : Euc[n] ↦ (n : ℝ) / H (ψ 0 y)) (U_cyl 0) :=
    continuousOn_const.div hHψ0_cont fun y hy ↦
      (hH_pos _ ((hmem_fr_ch (pt 0) _ hy).mpr (by simp; rfl))).ne'
  let U0 : Set (ℝ × Euc[n]) :=
    {q : ℝ × Euc[n] | q.2 ∈ U_cyl 0 ∧ 0 < q.1 ∧ q.1 < (n : ℝ) / H (ψ 0 q.2)}
  have hU0_open : IsOpen U0 := by
    let U0' : Set (ℝ × Euc[n]) := {q : ℝ × Euc[n] | q.2 ∈ U_cyl 0 ∧ 0 < q.1}
    have h1 : IsOpen U0' :=
      ((hU_cyl_open 0).preimage continuous_snd).inter (isOpen_lt continuous_const continuous_fst)
    have hcont_diff : ContinuousOn (fun q : ℝ × Euc[n] ↦ (n : ℝ) / H (ψ 0 q.2) - q.1) U0' :=
      (hTψ0_cont.comp continuous_snd.continuousOn (fun _ (hq : _ ∈ U0') ↦ hq.1)).sub
        continuousOn_fst
    have hopen2 := hcont_diff.isOpen_inter_preimage h1 (isOpen_Ioi (a := (0 : ℝ)))
    convert hopen2 using 1
    ext q; simp [U0, U0', sub_pos, and_assoc]
  let f_lo : ℝ × Euc[n] → ℝ≥0∞ := fun q ↦
    ENNReal.ofReal (Real.sqrt (1 + ‖fderiv ℝ (g 0) q.2‖ ^ 2)) * indS (ψ 0 q.2) q.1
  let f_hi : ℝ × Euc[n] → ℝ≥0∞ := fun q ↦
    ENNReal.ofReal (Real.sqrt (1 + ‖fderiv ℝ (g 0) q.2‖ ^ 2)) *
      ENNReal.ofReal ((1 - q.1 / ((n : ℝ) / H (ψ 0 q.2))) ^ n)
  have hf_lo_eq0 : ∫⁻ q in U0, f_lo q =
      ∫⁻ x in B 0, (∫⁻ s in Ioc 0 T_hi, indS x s) ∂μHE[n] := by
    rw [← htonelli 0, hS_param0]
    have hmeas_lo : Measurable f_lo := by
      have hc1 : Continuous (fun q : ℝ × Euc[n] ↦
          Real.sqrt (1 + ‖fderiv ℝ (g 0) q.2‖ ^ 2)) :=
        Real.continuous_sqrt.comp (continuous_const.add
          (((hg_cd_ch (pt 0)).continuous_fderiv (by norm_num)).norm.pow 2 |>.comp continuous_snd))
      exact (ENNReal.measurable_ofReal.comp hc1.measurable).mul
        (hindS_meas.comp (((hψ_cont 0).comp continuous_snd).prodMk continuous_fst).measurable)
    have hmeas_prod : MeasurableSet (Ioc 0 T_hi ×ˢ U_cyl 0) :=
      measurableSet_Ioc.prod (hU_cyl_open 0).measurableSet
    rw [← lintegral_indicator hU0_open.measurableSet, ← lintegral_indicator hmeas_prod,
      Measure.volume_eq_prod,
      lintegral_prod_symm _ (hmeas_lo.indicator hU0_open.measurableSet).aemeasurable,
      lintegral_prod_symm _ (hmeas_lo.indicator hmeas_prod).aemeasurable]
    refine lintegral_congr fun y ↦ ?_
    by_cases hy : y ∈ U_cyl 0
    · have hx_fr : ψ 0 y ∈ frontier Ω := (hmem_fr_ch (pt 0) _ hy).mpr (by simp; rfl)
      have hL : (∫⁻ s, U0.indicator f_lo (s, y)) =
          ∫⁻ s in Ioo 0 ((n : ℝ) / H (ψ 0 y)), f_lo (s, y) := by
        rw [← lintegral_indicator isOpen_Ioo.measurableSet]
        refine lintegral_congr fun s ↦ ?_
        by_cases hs : s ∈ Ioo 0 ((n : ℝ) / H (ψ 0 y))
        · have hq : (s, y) ∈ U0 := ⟨hy, hs.1, hs.2⟩
          rw [indicator_of_mem hq, indicator_of_mem hs]
        · have hq : (s, y) ∉ U0 := fun h ↦ hs ⟨h.2.1, h.2.2⟩
          rw [indicator_of_notMem hq, indicator_of_notMem hs]
      have hR : (∫⁻ s, (Ioc 0 T_hi ×ˢ U_cyl 0).indicator f_lo (s, y)) =
          ∫⁻ s in Ioc 0 T_hi, f_lo (s, y) := by
        rw [← lintegral_indicator measurableSet_Ioc]
        refine lintegral_congr fun s ↦ ?_
        by_cases hs : s ∈ Ioc 0 T_hi
        · rw [indicator_of_mem (show (s, y) ∈ Ioc 0 T_hi ×ˢ U_cyl 0 from ⟨hs, hy⟩),
            indicator_of_mem hs]
        · rw [indicator_of_notMem (fun (h : (s, y) ∈ Ioc 0 T_hi ×ˢ U_cyl 0) ↦ hs h.1),
            indicator_of_notMem hs]
      rw [hL, hR, Measure.restrict_congr_set Ioo_ae_eq_Ioc]
      dsimp [f_lo]
      have hm_s : Measurable (fun s : ℝ ↦ indS (ψ 0 y) s) :=
        hindS_meas.comp (measurable_const.prodMk measurable_id)
      rw [lintegral_const_mul _ hm_s, lintegral_const_mul _ hm_s, hinner_eq_trunc hx_fr]
    · have hL : (∫⁻ s, U0.indicator f_lo (s, y)) = 0 := by
        simp [show ∀ s, (s, y) ∉ U0 from fun s h ↦ hy h.1]
      have hR : (∫⁻ s, (Ioc 0 T_hi ×ˢ U_cyl 0).indicator f_lo (s, y)) = 0 := by
        simp [show ∀ s, (s, y) ∉ Ioc 0 T_hi ×ˢ U_cyl 0 from fun s h ↦ hy h.2]
      rw [hL, hR]
  have hf_hi_eq0 : ∫⁻ q in U0, f_hi q =
      ∫⁻ x in B 0, ENNReal.ofReal (((n : ℝ) / H x) / ((n : ℝ) + 1)) ∂μHE[n] := by
    have hcont_hi_on : ContinuousOn (fun q : ℝ × Euc[n] ↦
        Real.sqrt (1 + ‖fderiv ℝ (g 0) q.2‖ ^ 2) *
          (1 - q.1 / ((n : ℝ) / H (ψ 0 q.2))) ^ n) U0 := by
      have hc1 : Continuous (fun q : ℝ × Euc[n] ↦
          Real.sqrt (1 + ‖fderiv ℝ (g 0) q.2‖ ^ 2)) :=
        Real.continuous_sqrt.comp (continuous_const.add
          (((hg_cd_ch (pt 0)).continuous_fderiv (by norm_num)).norm.pow 2 |>.comp continuous_snd))
      have hc2 : ContinuousOn (fun q : ℝ × Euc[n] ↦ (1 - q.1 / ((n : ℝ) / H (ψ 0 q.2))) ^ n) U0 :=
        (continuousOn_const.sub (continuousOn_fst.div
          (hTψ0_cont.comp continuous_snd.continuousOn (fun _ (hq : _ ∈ U0) ↦ hq.1))
          fun q (hq : q ∈ U0) ↦ (div_pos hn_pos
            (hH_pos _ ((hmem_fr_ch (pt 0) _ hq.1).mpr (by simp; rfl)))).ne')).pow n
      exact hc1.continuousOn.mul hc2
    have hmeas_ind_hi : AEMeasurable (U0.indicator f_hi) volume := by
      have hcongr_ind : U0.indicator f_hi = U0.indicator (fun q ↦ ENNReal.ofReal
          (Real.sqrt (1 + ‖fderiv ℝ (g 0) q.2‖ ^ 2) *
            (1 - q.1 / ((n : ℝ) / H (ψ 0 q.2))) ^ n)) := by
        funext q
        by_cases hq : q ∈ U0
        · rw [indicator_of_mem hq, indicator_of_mem hq]
          dsimp [f_hi]
          rw [ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
        · rw [indicator_of_notMem hq, indicator_of_notMem hq]
      rw [hcongr_ind]
      exact (aemeasurable_indicator_iff hU0_open.measurableSet).mpr
        ((ENNReal.continuous_ofReal.comp_continuousOn hcont_hi_on).aemeasurable
          hU0_open.measurableSet)
    rw [← lintegral_indicator hU0_open.measurableSet, Measure.volume_eq_prod,
      lintegral_prod_symm _ hmeas_ind_hi]
    have hinner_hi : ∀ y : Euc[n], (∫⁻ s, U0.indicator f_hi (s, y)) =
        (S_param 0).indicator (fun y ↦
          ENNReal.ofReal (Real.sqrt (1 + ‖fderiv ℝ (g 0) y‖ ^ 2)) *
            ENNReal.ofReal (((n : ℝ) / H (ψ 0 y)) / ((n : ℝ) + 1))) y := fun y ↦ by
      by_cases hy : y ∈ U_cyl 0
      · have hyS : y ∈ S_param 0 := by rwa [hS_param0]
        have hx_fr : ψ 0 y ∈ frontier Ω := hyS.2.1.1
        rw [indicator_of_mem hyS]
        have hL : (∫⁻ s, U0.indicator f_hi (s, y)) =
            ∫⁻ s in Ioo 0 ((n : ℝ) / H (ψ 0 y)), f_hi (s, y) := by
          rw [← lintegral_indicator isOpen_Ioo.measurableSet]
          refine lintegral_congr fun s ↦ ?_
          by_cases hs : s ∈ Ioo 0 ((n : ℝ) / H (ψ 0 y))
          · rw [indicator_of_mem (show (s, y) ∈ U0 from ⟨hy, hs.1, hs.2⟩), indicator_of_mem hs]
          · rw [indicator_of_notMem (fun (h : (s, y) ∈ U0) ↦ hs ⟨h.2.1, h.2.2⟩),
              indicator_of_notMem hs]
        rw [hL, Measure.restrict_congr_set Ioo_ae_eq_Ioc]
        dsimp [f_hi]
        have hmeas_p : Measurable (fun s : ℝ ↦
            ENNReal.ofReal ((1 - s / ((n : ℝ) / H (ψ 0 y))) ^ n)) :=
          ENNReal.measurable_ofReal.comp
            (((continuous_const (y := (1 : ℝ))).sub (continuous_id.div_const _)).pow n).measurable
        rw [lintegral_const_mul _ hmeas_p,
          lintegral_one_sub_div_pow n (div_pos hn_pos (hH_pos _ hx_fr))]
      · have hyS : y ∉ S_param 0 := by rwa [hS_param0]
        rw [indicator_of_notMem hyS]
        simp [show ∀ s, (s, y) ∉ U0 from fun s h ↦ hy h.1]
    simp_rw [hinner_hi]
    rw [lintegral_indicator (hS_param_meas 0)]
    have hfin : Module.finrank ℝ Euc[n] = n := finrank_euclideanSpace_fin
    have hsurf :=
      TauCeti.lintegral_normalGraphEmbedding_image_eq_lintegral_sqrt_one_add_norm_fderiv_sq_mul
        (hS_param_meas 0) (fun y _ ↦ (hg_cd_ch (pt 0)).differentiable (by norm_num) y)
        (fun z ↦ ENNReal.ofReal (((n : ℝ) / H ((e 0).symm z)) / ((n : ℝ) + 1)))
    rw [hfin, himg_S_param 0] at hsurf
    rw [← hsurf]
    have hme_e : MeasurableEmbedding ((e 0).symm : WithLp 2 (ℝ × Euc[n]) → Euc[n + 1]) :=
      (e 0).symm.toHomeomorph.measurableEmbedding
    have hmp_e : MeasurePreserving (e 0).symm μHE[n] μHE[n] :=
      (e 0).symm.toIsometryEquiv.measurePreserving_euclideanHausdorffMeasure n
    have hmap_B : Measure.map (e 0).symm (μHE[n].restrict ((e 0).symm ⁻¹' B 0)) =
        μHE[n].restrict (B 0) := by
      ext T_set hT_set
      rw [Measure.map_apply hme_e.measurable hT_set,
        Measure.restrict_apply (hme_e.measurable hT_set),
        Measure.restrict_apply hT_set, ← preimage_inter]
      exact hmp_e.measure_preimage_emb hme_e _
    rw [← hmap_B, hme_e.lintegral_map]
  -- Equality squeeze on `U0`.
  have hI0_eq : ∫⁻ q in U0, f_lo q = ∫⁻ q in U0, f_hi q := by
    let R_lo := ∑ i ∈ Finset.univ.erase (0 : Fin (m + 1)),
      ∫⁻ x in B i, (∫⁻ s in Ioc 0 T_hi, indS x s) ∂μHE[n]
    let R_hi := ∑ i ∈ Finset.univ.erase (0 : Fin (m + 1)),
      ∫⁻ x in B i, ENNReal.ofReal (((n : ℝ) / H x) / ((n : ℝ) + 1)) ∂μHE[n]
    have hsplit_lo : (∑ i : Fin (m + 1),
        ∫⁻ x in B i, (∫⁻ s in Ioc 0 T_hi, indS x s) ∂μHE[n]) =
        (∫⁻ q in U0, f_lo q) + R_lo := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (m + 1))), hf_lo_eq0]
    have hsplit_hi : volume Ω = (∫⁻ q in U0, f_hi q) + R_hi := by
      rw [hvol_eq, ← hsum_hi, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (m + 1))),
        hf_hi_eq0]
    have hR_le : R_lo ≤ R_hi := Finset.sum_le_sum fun i _ ↦ hpiece_le i
    have h0_le : ∫⁻ q in U0, f_lo q ≤ ∫⁻ q in U0, f_hi q := by
      rw [hf_lo_eq0, hf_hi_eq0]; exact hpiece_le 0
    have htot_fin : (∫⁻ q in U0, f_hi q) + R_hi < ⊤ := hsplit_hi ▸ hΩ.2.1.measure_lt_top
    have hR_fin : R_hi ≠ ⊤ := (lt_of_le_of_lt le_add_self htot_fin).ne
    have hge_tot : (∫⁻ q in U0, f_hi q) + R_hi ≤ (∫⁻ q in U0, f_lo q) + R_lo := by
      rw [← hsplit_hi, ← hsplit_lo]; exact hvol_le_sum
    refine le_antisymm h0_le ?_
    have hstep1 : (∫⁻ q in U0, f_hi q) + R_hi ≤ (∫⁻ q in U0, f_lo q) + R_hi :=
      hge_tot.trans (add_le_add le_rfl hR_le)
    exact (ENNReal.add_le_add_iff_right hR_fin).mp hstep1
  have hI0_fin : ∫⁻ q in U0, f_hi q ≠ ⊤ := by
    have hle : ∫⁻ q in U0, f_hi q ≤ volume Ω := by
      rw [hf_hi_eq0, hvol_eq, ← hsum_hi]
      exact Finset.single_le_sum
        (f := fun i : Fin (m + 1) ↦
          ∫⁻ x in B i, ENNReal.ofReal (((n : ℝ) / H x) / ((n : ℝ) + 1)) ∂μHE[n])
        (fun _ _ ↦ zero_le) (Finset.mem_univ (0 : Fin (m + 1)))
    exact (lt_of_le_of_lt hle hΩ.2.1.measure_lt_top).ne
  have hf_le_U0 : ∀ q ∈ U0, f_lo q ≤ f_hi q := fun q hq ↦ by
    have hx_fr : ψ 0 q.2 ∈ frontier Ω := (hmem_fr_ch (pt 0) _ hq.1).mpr (by simp; rfl)
    dsimp [f_lo, f_hi]
    gcongr
    exact hindS_le hx_fr ⟨hq.2.1, hq.2.2.le⟩
  let val_hi : ℝ × Euc[n] → ℝ := fun q ↦
    Real.sqrt (1 + ‖fderiv ℝ (g 0) q.2‖ ^ 2) * (1 - q.1 / ((n : ℝ) / H (ψ 0 q.2))) ^ n
  have hval_hi_cont : ContinuousOn val_hi U0 := by
    have hc1 : Continuous (fun q : ℝ × Euc[n] ↦ Real.sqrt (1 + ‖fderiv ℝ (g 0) q.2‖ ^ 2)) :=
      Real.continuous_sqrt.comp (continuous_const.add
        (((hg_cd_ch (pt 0)).continuous_fderiv (by norm_num)).norm.pow 2 |>.comp continuous_snd))
    have hc2 : ContinuousOn (fun q : ℝ × Euc[n] ↦ (1 - q.1 / ((n : ℝ) / H (ψ 0 q.2))) ^ n) U0 :=
      (continuousOn_const.sub (continuousOn_fst.div
        (hTψ0_cont.comp continuous_snd.continuousOn (fun _ (hq : _ ∈ U0) ↦ hq.1))
        fun q (hq : q ∈ U0) ↦ (div_pos hn_pos
          (hH_pos _ ((hmem_fr_ch (pt 0) _ hq.1).mpr (by simp; rfl)))).ne')).pow n
    exact hc1.continuousOn.mul hc2
  have hval_hi_pos : ∀ q ∈ U0, 0 < val_hi q := fun q hq ↦ by
    have hx_fr : ψ 0 q.2 ∈ frontier Ω := (hmem_fr_ch (pt 0) _ hq.1).mpr (by simp; rfl)
    have hT_pos : 0 < (n : ℝ) / H (ψ 0 q.2) := div_pos hn_pos (hH_pos _ hx_fr)
    have h1_lt : q.1 / ((n : ℝ) / H (ψ 0 q.2)) < 1 := (div_lt_one hT_pos).mpr hq.2.2
    exact mul_pos (Real.sqrt_pos.mpr (by positivity)) (pow_pos (by linarith) n)
  -- Step A: Every `q ∈ U0` satisfies `(ψ 0 q.2, q.1) ∈ S_closed`.
  have hU0_in_S : ∀ q ∈ U0, (ψ 0 q.2, q.1) ∈ S_closed := by
    intro q₀ hq₀
    by_contra hnotS
    have heq_q₀ := eq_on_open_of_le_of_setLIntegral_eq hU0_open hf_le_U0 hI0_fin hI0_eq hq₀
      fun _ ↦ by
        let w₀ := val_hi q₀
        have hw₀_pos : 0 < w₀ := hval_hi_pos q₀ hq₀
        have hV1_open : IsOpen (U0 ∩ val_hi ⁻¹' Ioi (w₀ / 2)) :=
          hval_hi_cont.isOpen_inter_preimage hU0_open isOpen_Ioi
        let V_out := {q : ℝ × Euc[n] | (ψ 0 q.2, q.1) ∉ S_closed}
        have hV_open : IsOpen ((U0 ∩ val_hi ⁻¹' Ioi (w₀ / 2)) ∩ V_out) :=
          hV1_open.inter (hS_closed.isOpen_compl.preimage
            (((hψ_cont 0).comp continuous_snd).prodMk continuous_fst))
        refine ⟨(U0 ∩ val_hi ⁻¹' Ioi (w₀ / 2)) ∩ V_out, hV_open,
          ⟨⟨hq₀, half_lt_self hw₀_pos⟩, hnotS⟩, fun _ h ↦ h.1.1,
          ENNReal.ofReal (w₀ / 2), (ENNReal.ofReal_pos.mpr (half_pos hw₀_pos)).ne',
          fun q hq ↦ ?_⟩
        have hflo0 : f_lo q = 0 := by simp [f_lo, indS, indicator_of_notMem hq.2]
        rw [hflo0, zero_add]
        have hfhi_eq : f_hi q = ENNReal.ofReal (val_hi q) := by
          dsimp [f_hi, val_hi]
          rw [ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
        rw [hfhi_eq]
        exact ENNReal.ofReal_le_ofReal (le_of_lt hq.1.2)
    have hflo0 : f_lo q₀ = 0 := by simp [f_lo, indS, indicator_of_notMem hnotS]
    rw [hflo0] at heq_q₀
    have hfhi_pos : 0 < f_hi q₀ := by
      dsimp [f_hi]
      rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
      exact ENNReal.ofReal_pos.mpr (hval_hi_pos q₀ hq₀)
    exact hfhi_pos.ne heq_q₀
  -- Deduce `ball (x₁ - T₁ • ν x₁) T₁ ⊆ Ω` by letting `s ↑ T₁`.
  intro T₁
  have hT₁_pos : 0 < T₁ := div_pos hn_pos (hH_pos x₁ hx₁)
  have hinsc_T₁ : Metric.ball (x₁ - T₁ • ν x₁) T₁ ⊆ Ω := by
    intro w hw
    have hw_norm : ‖w - (x₁ - T₁ • ν x₁)‖ < T₁ := by
      simpa [Metric.mem_ball, dist_eq_norm] using hw
    have hcont_s : Continuous (fun s : ℝ ↦ s - ‖w - (x₁ - s • ν x₁)‖) :=
      continuous_id.sub
        (continuous_const.sub (continuous_const.sub (continuous_id.smul continuous_const))).norm
    have hpos_T₁ : 0 < T₁ - ‖w - (x₁ - T₁ • ν x₁)‖ := sub_pos.mpr hw_norm
    have hev := (hcont_s.tendsto T₁).eventually (lt_mem_nhds hpos_T₁)
    obtain ⟨δ, hδ, hδ_prop⟩ := Metric.eventually_nhds_iff.mp hev
    let s₁ : ℝ := max (T₁ / 2) (T₁ - δ / 2)
    have hs₁_Ioo : s₁ ∈ Ioo 0 T₁ :=
      ⟨lt_of_lt_of_le (half_pos hT₁_pos) (le_max_left _ _),
        max_lt (half_lt_self hT₁_pos) (by linarith)⟩
    have hs₁_dist : dist s₁ T₁ < δ := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hs₁_Ioo.2)]
      have hge : T₁ - δ / 2 ≤ s₁ := le_max_right _ _
      linarith
    have hlt_s₁ : ‖w - (x₁ - s₁ • ν x₁)‖ < s₁ := sub_pos.mp (hδ_prop hs₁_dist)
    have hmem_S := hU0_in_S (s₁, 0) ⟨h0_in_U0, hs₁_Ioo.1, by
      dsimp only; rw [hψ0_zero]; exact hs₁_Ioo.2⟩
    rw [hψ0_zero] at hmem_S
    exact hinsc_of_S hx₁ hs₁_Ioo.1 hmem_S (by simpa [Metric.mem_ball, dist_eq_norm] using hlt_s₁)
  -- Step B: At `q₁ = (T₁ / 2, 0) ∈ U0`, `detF x₁ (T₁ / 2) = (1 - 1/2)^n`, hence umbilicity!
  let q₁ : ℝ × Euc[n] := (T₁ / 2, 0)
  have hq₁_U0 : q₁ ∈ U0 :=
    ⟨h0_in_U0, half_pos hT₁_pos, by dsimp [q₁]; rw [hψ0_zero]; exact half_lt_self hT₁_pos⟩
  let val_lo : ℝ × Euc[n] → ℝ := fun q ↦
    Real.sqrt (1 + ‖fderiv ℝ (g 0) q.2‖ ^ 2) * detF (ψ 0 q.2) q.1
  have hlo_val : ∀ q ∈ U0, f_lo q = ENNReal.ofReal (val_lo q) := fun q hq ↦ by
    dsimp [f_lo, indS, val_lo]
    rw [indicator_of_mem (hU0_in_S q hq), ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
  have hhi_val : ∀ q ∈ U0, f_hi q = ENNReal.ofReal (val_hi q) := fun q _ ↦ by
    dsimp [f_hi, val_hi]
    rw [ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
  have heq_q₁ : f_lo q₁ = f_hi q₁ := by
    refine eq_on_open_of_le_of_setLIntegral_eq hU0_open hf_le_U0 hI0_fin hI0_eq hq₁_U0 fun hlt ↦ ?_
    rw [hlo_val q₁ hq₁_U0, hhi_val q₁ hq₁_U0] at hlt
    have hdiff_pos : 0 < val_hi q₁ - val_lo q₁ := by
      have hlt_r : val_lo q₁ < val_hi q₁ := by
        by_contra hge; push Not at hge
        exact (not_le_of_gt hlt) (ENNReal.ofReal_le_ofReal hge)
      linarith
    have hval_lo_cont : Continuous val_lo :=
      (Real.continuous_sqrt.comp (continuous_const.add
        ((((hg_cd_ch (pt 0)).continuous_fderiv (by norm_num)).norm.pow 2).comp
          continuous_snd))).mul
        (hdetF_cont.comp (((hψ_cont 0).comp continuous_snd).prodMk continuous_fst))
    have hdiff_cont : ContinuousOn (fun q ↦ val_hi q - val_lo q) U0 :=
      hval_hi_cont.sub hval_lo_cont.continuousOn
    let ε : ℝ := (val_hi q₁ - val_lo q₁) / 2
    have hε_pos : 0 < ε := half_pos hdiff_pos
    let V_gap := U0 ∩ (fun q ↦ val_hi q - val_lo q) ⁻¹' Ioi ε
    have hV_open : IsOpen V_gap := hdiff_cont.isOpen_inter_preimage hU0_open isOpen_Ioi
    refine ⟨V_gap, hV_open, ⟨hq₁_U0, half_lt_self hdiff_pos⟩, inter_subset_left,
      ENNReal.ofReal ε, (ENNReal.ofReal_pos.mpr hε_pos).ne', fun q hq ↦ ?_⟩
    have hx_fr : ψ 0 q.2 ∈ frontier Ω := (hmem_fr_ch (pt 0) _ hq.1.1).mpr (by simp; rfl)
    have hlo_nn : 0 ≤ val_lo q :=
      mul_nonneg (Real.sqrt_nonneg _) (hdetF_bound hx_fr hq.1.2.1 (hU0_in_S q hq.1)).2.1
    have hgap_q : ε < val_hi q - val_lo q := hq.2
    rw [hlo_val q hq.1, hhi_val q hq.1, ← ENNReal.ofReal_add hlo_nn hε_pos.le]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  rw [hlo_val q₁ hq₁_U0, hhi_val q₁ hq₁_U0] at heq_q₁
  have hlo_nn_q₁ : 0 ≤ val_lo q₁ :=
    mul_nonneg (Real.sqrt_nonneg _)
      (hdetF_bound (by simpa [q₁, hψ0_zero] using hx₁) (half_pos hT₁_pos)
        (hU0_in_S q₁ hq₁_U0)).2.1
  have hreal_eq := (ENNReal.ofReal_eq_ofReal_iff hlo_nn_q₁ (hval_hi_pos q₁ hq₁_U0).le).mp heq_q₁
  have hfac_pos : 0 < Real.sqrt (1 + ‖fderiv ℝ (g 0) 0‖ ^ 2) := Real.sqrt_pos.mpr (by positivity)
  dsimp [val_lo, val_hi, q₁] at hreal_eq
  rw [hψ0_zero] at hreal_eq
  have hdet_eq_half : detF x₁ (T₁ / 2) = (1 - (T₁ / 2) / T₁) ^ n :=
    mul_left_cancel₀ hfac_pos.ne' hreal_eq
  have hmem_W1 := fderiv_cahnHoffman_mem_orth isAnisotropicNorm_norm isUniformlyConvexSq_norm
    hH.1 hx₁ isOpen_univ (mem_univ x₁) hN_cd.contDiffOn hN_grad
  have hdet_umb : (1 - (T₁ / 2) • ((fderiv ℝ N x₁).toLinearMap.restrict hmem_W1)).det =
      (1 - (T₁ / 2) * H x₁ / (n : ℝ)) ^ n := by
    have hν1 : ‖ν x₁‖ = 1 := (hH.1 x₁ hx₁).1
    rw [← ambWeingartenDet_eq_det_restrict (hN_eq x₁ hx₁) hν1 hmem_W1 (T₁ / 2)]
    change detF x₁ (T₁ / 2) = _
    rw [hdet_eq_half]
    congr 1; dsimp [T₁]; field_simp [(hH_pos x₁ hx₁).ne', hn_pos.ne']
  have hs_lt_n : (T₁ / 2) * H x₁ < (n : ℝ) := by
    dsimp [T₁]
    have h1 : (n : ℝ) / H x₁ / 2 * H x₁ = (n : ℝ) / 2 := by field_simp [(hH_pos x₁ hx₁).ne']
    rw [h1]; linarith
  have hinsc_half :
      {w : Euc[n + 1] | dualNorm (norm : Euc[n + 1] → ℝ)
        (w - (x₁ - (T₁ / 2) • gradient (norm : Euc[n + 1] → ℝ) (ν x₁))) < T₁ / 2} ⊆ Ω := by
    intro w hw
    change dualNorm (norm : Euc[n + 1] → ℝ)
      (w - (x₁ - (T₁ / 2) • gradient (norm : Euc[n + 1] → ℝ) (ν x₁))) < T₁ / 2 at hw
    rw [dualNorm_norm, gradient_norm_eq_self_of_norm_eq_one (hH.1 x₁ hx₁).1] at hw
    exact hinsc_of_S hx₁ (half_pos hT₁_pos) (by simpa [q₁, hψ0_zero] using hU0_in_S q₁ hq₁_U0)
      (by simpa [Metric.mem_ball, dist_eq_norm] using hw)
  have humb := inscribed_wulff_umbilic_of_det_eq hn isAnisotropicNorm_norm isUniformlyConvexSq_norm
    hMC hx₁ isOpen_univ (mem_univ x₁) hN_cd.contDiffOn hN_grad (half_pos hT₁_pos) hs_lt_n
    hinsc_half hdet_umb
  exact ⟨hinsc_T₁, humb⟩

end VolumeSqueeze

/-! ### 4. `C^2` Connected Ball Rigidity via Minimum-Curvature Sphere Contact -/

section ConnectedRigidity

private lemma intervalIntegral_eq_zero_of_nonneg_continuousOn {f : ℝ → ℝ}
    (hcont : ContinuousOn f (Icc 0 1)) (hnn : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ f t)
    (hint : ∫ t in (0 : ℝ)..1, f t = 0) :
    ∀ t ∈ Icc (0 : ℝ) 1, f t = 0 := by
  intro t₀ ht₀
  by_contra hne
  have hpos : 0 < f t₀ := lt_of_le_of_ne (hnn t₀ ht₀) (Ne.symm hne)
  have hnhds : {t : ℝ | f t₀ / 2 < f t} ∈ 𝓝[Icc (0 : ℝ) 1] t₀ :=
    (hcont t₀ ht₀).eventually (lt_mem_nhds (half_lt_self hpos))
  obtain ⟨δ, hδ, hδ_prop⟩ := Metric.mem_nhdsWithin_iff.mp hnhds
  let a : ℝ := max 0 (t₀ - δ / 2)
  let b : ℝ := min 1 (t₀ + δ / 2)
  have hab_lt : a < b := by
    have h01 : (0 : ℝ) < 1 := zero_lt_one
    dsimp [a, b]
    rcases le_or_gt (1 / 2 : ℝ) t₀ with hge | hlt
    · exact max_lt (lt_min h01 (by linarith)) (lt_min (by linarith [ht₀.2]) (by linarith))
    · exact max_lt (lt_min h01 (by linarith [ht₀.1])) (lt_min (by linarith) (by linarith))
  have ha0 : 0 ≤ a := le_max_left _ _
  have hb1 : b ≤ 1 := min_le_left _ _
  have hsub_ab : ∀ t ∈ Icc a b, t ∈ Icc (0 : ℝ) 1 ∧ f t₀ / 2 < f t := fun t ht ↦ by
    have ht01 : t ∈ Icc (0 : ℝ) 1 := ⟨ha0.trans ht.1, ht.2.trans hb1⟩
    refine ⟨ht01, hδ_prop ⟨?_, ht01⟩⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    have h1 : t₀ - δ / 2 ≤ t := (le_max_right _ _).trans ht.1
    have h2 : t ≤ t₀ + δ / 2 := ht.2.trans (min_le_right _ _)
    constructor <;> linarith
  have hi_01 : IntervalIntegrable f volume 0 1 := hcont.intervalIntegrable_of_Icc zero_le_one
  have hi_0a : IntervalIntegrable f volume 0 a :=
    hi_01.mono_set (by
      rw [uIcc_of_le ha0, uIcc_of_le zero_le_one]
      exact Icc_subset_Icc le_rfl (hab_lt.le.trans hb1))
  have hi_ab : IntervalIntegrable f volume a b :=
    hi_01.mono_set (by
      rw [uIcc_of_le hab_lt.le, uIcc_of_le zero_le_one]
      exact Icc_subset_Icc ha0 hb1)
  have hi_b1 : IntervalIntegrable f volume b 1 :=
    hi_01.mono_set (by
      rw [uIcc_of_le hb1, uIcc_of_le zero_le_one]
      exact Icc_subset_Icc (ha0.trans hab_lt.le) le_rfl)
  have hsplit : ∫ t in (0 : ℝ)..1, f t =
      (∫ t in (0 : ℝ)..a, f t) + (∫ t in a..b, f t) + ∫ t in b..1, f t := by
    rw [intervalIntegral.integral_add_adjacent_intervals hi_0a hi_ab,
      intervalIntegral.integral_add_adjacent_intervals (hi_0a.trans hi_ab) hi_b1]
  have h1_nn : 0 ≤ ∫ t in (0 : ℝ)..a, f t :=
    intervalIntegral.integral_nonneg ha0 fun t ht ↦ hnn t ⟨ht.1, ht.2.trans (hab_lt.le.trans hb1)⟩
  have h3_nn : 0 ≤ ∫ t in b..1, f t :=
    intervalIntegral.integral_nonneg hb1 fun t ht ↦ hnn t ⟨(ha0.trans hab_lt.le).trans ht.1, ht.2⟩
  have h2_ge : (b - a) * (f t₀ / 2) ≤ ∫ t in a..b, f t := by
    have hconst : ∫ _ in a..b, (f t₀ / 2) = (b - a) * (f t₀ / 2) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
    rw [← hconst]
    exact intervalIntegral.integral_mono_on hab_lt.le intervalIntegrable_const hi_ab
      fun t ht ↦ (hsub_ab t ht).2.le
  have hpos_prod : 0 < (b - a) * (f t₀ / 2) := mul_pos (sub_pos.mpr hab_lt) (half_pos hpos)
  linarith

private lemma exists_open_inter_sphere_subset {n : ℕ} (hn : 1 ≤ n)
    {Ω : Set Euc[n + 1]} (hΩ : IsC2BoundedOpen n Ω)
    {ν N : Euc[n + 1] → Euc[n + 1]} {H : Euc[n + 1] → ℝ}
    (hH : HasMeanCurvature Ω ν H) (hN_cd : ContDiff ℝ 1 N)
    (hN_eq : ∀ z ∈ frontier Ω, N z = ν z)
    {c₁ : Euc[n + 1]} {r₁ : ℝ} (hr₁ : 0 < r₁)
    (hW₀_sub : Metric.ball c₁ r₁ ⊆ Ω)
    (hmin : ∀ z ∈ frontier Ω, 1 ≤ r₁ * (H z / (n : ℝ)))
    (humb : ∀ z ∈ frontier Ω, ∀ v ∈ (ℝ ∙ ν z)ᗮ, fderiv ℝ N z v = (H z / (n : ℝ)) • v)
    {x : Euc[n + 1]} (hx_fr : x ∈ frontier Ω) (hx_c : x - r₁ • N x = c₁) :
    ∃ U : Set Euc[n + 1], IsOpen U ∧ x ∈ U ∧
      U ∩ Metric.sphere c₁ r₁ ⊆ {z ∈ frontier Ω | z - r₁ • N z = c₁} := by
  have hH_cont : ContinuousOn H (frontier Ω) := hH.continuousOn_frontier hΩ
  obtain ⟨e, g, a, b, hex, heν, ha, hb, hg_cd, -, hg0, hdg0, -, hmem_fr, -, hnorm_f⟩ :=
    exists_c2GraphChart_of_isC2BoundedOpen hn hΩ hH.1 hx_fr
  have he0 : e.symm 0 = x := by rw [← hex, e.symm_apply_apply]
  have he_symm_e1 : e.symm.linearIsometryEquiv (WithLp.toLp 2 ((1 : ℝ), (0 : Euc[n]))) = -ν x := by
    have hsymm_l : e.symm.linearIsometryEquiv = e.linearIsometryEquiv.symm := rfl
    rw [hsymm_l, LinearIsometryEquiv.symm_apply_eq]
    exact heν.symm
  let ψ : Euc[n] → Euc[n + 1] := fun y ↦ e.symm (TauCeti.normalGraphEmbedding g y)
  let U_cyl : Set Euc[n] := TauCeti.normalGraphEmbedding g ⁻¹' TauCeti.normalCylinder a b
  have hU_cyl_open : IsOpen U_cyl :=
    (TauCeti.isOpen_normalCylinder a b).preimage (continuous_normalGraphEmbedding hg_cd.continuous)
  have hng0 : TauCeti.normalGraphEmbedding g (0 : Euc[n]) = 0 := by
    rw [normalGraphEmbedding_eq, hg0]; rfl
  have h0_in_U : (0 : Euc[n]) ∈ U_cyl := by
    change TauCeti.normalGraphEmbedding g 0 ∈ TauCeti.normalCylinder a b
    rw [hng0]; exact TauCeti.zero_mem_normalCylinder ha hb
  have hψ0 : ψ 0 = x := by dsimp [ψ]; rw [hng0, he0]
  have hψ_cd : ContDiff ℝ 2 ψ := by
    have hψ_eq : ψ = fun y ↦ e.symm (WithLp.toLp 2 (g y, y)) :=
      funext fun y ↦ by dsimp [ψ]; rw [normalGraphEmbedding_eq]
    rw [hψ_eq]
    exact (affineIsometryEquiv_contDiff e.symm).comp
      ((WithLp.linearEquiv 2 ℝ (ℝ × Euc[n])).symm.toContinuousLinearEquiv.contDiff.comp
        (hg_cd.prodMk contDiff_id))
  have hψ_fd : ∀ y : Euc[n], HasFDerivAt ψ
      (e.symm.linearIsometryEquiv.toContinuousLinearEquiv.toContinuousLinearMap.comp
        (fderiv ℝ g y).normalGraphL) y := fun y ↦
    (affineIsometryEquiv_hasFDerivAt e.symm _).comp y
      ((hg_cd.differentiable (by norm_num) y).hasFDerivAt.normalGraphEmbedding)
  have hψ_fd0_norm : ∀ y : Euc[n], ‖fderiv ℝ ψ 0 y‖ = ‖y‖ := fun y ↦ by
    rw [(hψ_fd 0).fderiv]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      LinearIsometryEquiv.coe_toContinuousLinearEquiv, LinearIsometryEquiv.norm_map,
      ContinuousLinearMap.normalGraphL_apply, normalGraphEmbedding_eq, hdg0, zero_apply]
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [WithLp.prod_norm_sq_eq_of_L2]; simp
  have hψ_fd_orth : ∀ y ∈ U_cyl, ∀ u : Euc[n], fderiv ℝ ψ y u ∈ (ℝ ∙ ν (ψ y))ᗮ := fun y hy u ↦ by
    rw [(hψ_fd y).fderiv, Submodule.mem_orthogonal_singleton_iff_inner_left,
      ← e.linearIsometryEquiv.inner_map_map]
    have hgd := hg_cd.differentiable (by norm_num) y
    have heGy : e.linearIsometryEquiv
        ((e.symm.linearIsometryEquiv.toContinuousLinearEquiv.toContinuousLinearMap.comp
          (fderiv ℝ g y).normalGraphL) u) = WithLp.toLp 2 (fderiv ℝ g y u, u) := by
      have hsymm : e.symm.linearIsometryEquiv = e.linearIsometryEquiv.symm := rfl
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
        LinearIsometryEquiv.coe_toContinuousLinearEquiv, hsymm,
        e.linearIsometryEquiv.apply_symm_apply, ContinuousLinearMap.normalGraphL_apply,
        normalGraphEmbedding_eq]
    have heν_y : e.linearIsometryEquiv (ν (ψ y)) =
        -(Real.sqrt (1 + ‖fderiv ℝ g y‖ ^ 2))⁻¹ • WithLp.toLp 2 (1, -gradient g y) :=
      hnorm_f y hy
    rw [heGy, heν_y, real_inner_smul_right, WithLp.prod_inner_apply]
    have hg_grad : fderiv ℝ g y u = inner ℝ (gradient g y) u := by
      rw [← InnerProductSpace.toDual_apply_apply]
      exact congrArg (fun M : Euc[n] →L[ℝ] ℝ ↦ M u)
        (hasGradientAt_iff_hasFDerivAt.mp hgd.hasGradientAt).fderiv
    simp only [RCLike.inner_apply, conj_trivial, inner_neg_right]
    rw [hg_grad, real_inner_comm (gradient g y) u]
    ring
  -- Choose `b₀ > 0` so `ball 0 b₀ ⊆ U_cyl` and `‖fderiv ℝ ψ z - fderiv ℝ ψ 0‖ ≤ 1 / 4`.
  obtain ⟨r_u, hr_u, hr_u_sub⟩ := Metric.isOpen_iff.mp hU_cyl_open 0 h0_in_U
  have hfd_cont : Continuous (fun z : Euc[n] ↦ ‖fderiv ℝ ψ z - fderiv ℝ ψ 0‖) :=
    ((hψ_cd.continuous_fderiv (by norm_num)).sub continuous_const).norm
  obtain ⟨r_d, hr_d, hr_d_sub⟩ := Metric.isOpen_iff.mp
    (isOpen_lt hfd_cont (continuous_const (y := (1 / 4 : ℝ)))) (0 : Euc[n]) (by norm_num)
  let b₀ : ℝ := min r_u r_d
  have hb₀ : 0 < b₀ := lt_min hr_u hr_d
  have hb₀_sub : ball (0 : Euc[n]) b₀ ⊆ U_cyl :=
    (Metric.ball_subset_ball (min_le_left _ _)).trans hr_u_sub
  -- Step 1: On `ball 0 b₀`, `ψ y - r₁ • N (ψ y) = c₁` via the radial-ray energy estimate.
  have hC_const : ∀ y ∈ ball (0 : Euc[n]) b₀, ψ y - r₁ • N (ψ y) = c₁ := fun y hy ↦ by
    by_cases hy0 : y = 0
    · subst hy0; rwa [hψ0]
    have hy_norm_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy0
    let γ : ℝ → Euc[n + 1] := fun t ↦ ψ (t • y)
    let γ' : ℝ → Euc[n + 1] := fun t ↦ fderiv ℝ ψ (t • y) y
    let w : ℝ → Euc[n + 1] := fun t ↦ γ t - c₁ - r₁ • N (γ t)
    let α : ℝ → ℝ := fun t ↦ r₁ * (H (γ t) / (n : ℝ)) - 1
    let ψ_int : ℝ → ℝ := fun t ↦ ∫ τ in (0 : ℝ)..t, α τ
    let u : ℝ → ℝ := fun t ↦ ‖γ t - c₁‖ ^ 2 - r₁ ^ 2
    have hty_b₀ : ∀ t ∈ Icc (0 : ℝ) 1, t • y ∈ ball (0 : Euc[n]) b₀ := fun t ht ↦ by
      rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
      calc t * ‖y‖ ≤ 1 * ‖y‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg y)
        _ = ‖y‖ := one_mul _
        _ < b₀ := mem_ball_zero_iff.mp hy
    have hγ_fr : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ frontier Ω := fun t ht ↦
      (hmem_fr _ (hb₀_sub (hty_b₀ t ht))).mpr (by simp)
    have hγ_deriv : ∀ t : ℝ, HasDerivAt γ (γ' t) t := fun t ↦ by
      have h1 : HasDerivAt (fun s : ℝ ↦ s • y) y t := by
        simpa using (hasDerivAt_id t).smul_const y
      exact (hψ_cd.differentiable (by norm_num) (t • y)).hasFDerivAt.comp_hasDerivAt t h1
    have hγ'_cont : Continuous γ' :=
      ((hψ_cd.continuous_fderiv (by norm_num)).comp (continuous_id.smul continuous_const)).clm_apply
        continuous_const
    have hα_cont : ContinuousOn α (Icc 0 1) :=
      (((hH_cont.comp (hψ_cd.continuous.comp (continuous_id.smul continuous_const)).continuousOn
        fun t ht ↦ hγ_fr t ht).div_const (n : ℝ)).const_mul r₁).sub continuousOn_const
    have hα_nn : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ α t := fun t ht ↦
      sub_nonneg.mpr (hmin (γ t) (hγ_fr t ht))
    have hγ'_diff : ∀ t ∈ Icc (0 : ℝ) 1, ‖γ' t - γ' 0‖ ≤ (1 / 4) * ‖y‖ := fun t ht ↦ by
      have hmem_d : t • y ∈ ball (0 : Euc[n]) r_d :=
        Metric.ball_subset_ball (min_le_right _ _) (hty_b₀ t ht)
      have hop : ‖fderiv ℝ ψ (t • y) - fderiv ℝ ψ 0‖ < 1 / 4 := hr_d_sub hmem_d
      have heq : γ' t - γ' 0 = (fderiv ℝ ψ (t • y) - fderiv ℝ ψ 0) y := by
        simp [γ']
      rw [heq]
      exact (ContinuousLinearMap.le_opNorm _ y).trans
        (mul_le_mul_of_nonneg_right hop.le (norm_nonneg y))
    have hγ'0_norm : ‖γ' 0‖ = ‖y‖ := by
      dsimp [γ']; rw [zero_smul]; exact hψ_fd0_norm y
    have hγ'_norm : ∀ t ∈ Icc (0 : ℝ) 1, ‖γ' t‖ ≤ (5 / 4) * ‖y‖ := fun t ht ↦ by
      have h1 : ‖γ' t‖ ≤ ‖γ' 0‖ + ‖γ' t - γ' 0‖ := by
        simpa [add_sub_cancel] using norm_add_le (γ' 0) (γ' t - γ' 0)
      linarith [hγ'_diff t ht, hγ'0_norm]
    have hw_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt w (-(α t) • γ' t) t := fun t ht ↦ by
      have hN_d : HasDerivAt (fun s ↦ N (γ s)) (fderiv ℝ N (γ t) (γ' t)) t :=
        (hN_cd.differentiable one_ne_zero (γ t)).hasFDerivAt.comp_hasDerivAt t (hγ_deriv t)
      have hw_d := ((hγ_deriv t).sub_const c₁).sub (hN_d.const_smul r₁)
      refine hw_d.congr_deriv ?_
      have horth : γ' t ∈ (ℝ ∙ ν (γ t))ᗮ := hψ_fd_orth (t • y) (hb₀_sub (hty_b₀ t ht)) y
      rw [humb (γ t) (hγ_fr t ht) (γ' t) horth, smul_smul]
      dsimp [α]; module
    have hw0 : w 0 = 0 := by
      dsimp [w, γ]
      rw [zero_smul, hψ0, show x - c₁ - r₁ • N x = (x - r₁ • N x) - c₁ by abel, hx_c, sub_self]
    have hw_int : ∀ t ∈ Icc (0 : ℝ) 1, w t = -∫ τ in (0 : ℝ)..t, α τ • γ' τ := fun t ht ↦ by
      have hcont_w' : ContinuousOn (fun τ ↦ -(α τ) • γ' τ) (Icc 0 t) :=
        (hα_cont.mono (Icc_subset_Icc_right ht.2)).neg.smul hγ'_cont.continuousOn
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun τ hτ ↦ hw_deriv τ (by
          rw [uIcc_of_le ht.1] at hτ
          exact ⟨hτ.1, hτ.2.trans ht.2⟩))
        (hcont_w'.intervalIntegrable_of_Icc ht.1)
      rw [hw0, sub_zero] at hftc
      rw [← hftc, ← intervalIntegral.integral_neg]
      exact intervalIntegral.integral_congr fun τ _ ↦ by simp
    have hψ_int_nn : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ ψ_int t := fun t ht ↦
      intervalIntegral.integral_nonneg ht.1 fun τ hτ ↦ hα_nn τ ⟨hτ.1, hτ.2.trans ht.2⟩
    have hw_est : ∀ t ∈ Icc (0 : ℝ) 1,
        ‖w t + ψ_int t • γ' 0‖ ≤ (1 / 4) * ‖y‖ * ψ_int t := fun t ht ↦ by
      have hα_int : IntervalIntegrable α volume 0 t :=
        (hα_cont.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1
      have h1_int : IntervalIntegrable (fun τ ↦ α τ • γ' 0) volume 0 t :=
        ((hα_cont.mono (Icc_subset_Icc_right ht.2)).smul
          continuousOn_const).intervalIntegrable_of_Icc ht.1
      have h2_int : IntervalIntegrable (fun τ ↦ α τ • γ' τ) volume 0 t :=
        ((hα_cont.mono (Icc_subset_Icc_right ht.2)).smul
          hγ'_cont.continuousOn).intervalIntegrable_of_Icc ht.1
      have hrew : w t + ψ_int t • γ' 0 = ∫ τ in (0 : ℝ)..t, α τ • (γ' 0 - γ' τ) := by
        rw [hw_int t ht]
        dsimp [ψ_int]
        rw [← intervalIntegral.integral_smul_const, neg_add_eq_sub,
          ← intervalIntegral.integral_sub h1_int h2_int]
        exact intervalIntegral.integral_congr fun τ _ ↦ (smul_sub _ _ _).symm
      rw [hrew]
      calc ‖∫ τ in (0 : ℝ)..t, α τ • (γ' 0 - γ' τ)‖
          ≤ ∫ τ in (0 : ℝ)..t, ‖α τ • (γ' 0 - γ' τ)‖ :=
            intervalIntegral.norm_integral_le_integral_norm ht.1
        _ ≤ ∫ τ in (0 : ℝ)..t, ((1 / 4) * ‖y‖) * α τ := by
            refine intervalIntegral.integral_mono_on ht.1
              (((hα_cont.mono (Icc_subset_Icc_right ht.2)).smul
                (continuousOn_const.sub hγ'_cont.continuousOn)).norm.intervalIntegrable_of_Icc ht.1)
              (hα_int.const_mul _) fun τ hτ ↦ ?_
            have hτ1 : τ ∈ Icc (0 : ℝ) 1 := ⟨hτ.1, hτ.2.trans ht.2⟩
            rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hα_nn τ hτ1), norm_sub_rev]
            have hd := hγ'_diff τ hτ1
            nlinarith [hα_nn τ hτ1]
        _ = (1 / 4) * ‖y‖ * ψ_int t := intervalIntegral.integral_const_mul _ _
    have hu_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt u (2 * inner ℝ (w t) (γ' t)) t := fun t ht ↦ by
      have hd := (((hγ_deriv t).sub_const c₁).norm_sq).sub_const (r₁ ^ 2)
      refine hd.congr_deriv ?_
      have hdecomp : γ t - c₁ = w t + r₁ • N (γ t) := by dsimp [w]; abel
      have horth : inner ℝ (N (γ t)) (γ' t) = 0 := by
        rw [hN_eq (γ t) (hγ_fr t ht)]
        exact inner_eq_zero_of_mem_orth (hψ_fd_orth (t • y) (hb₀_sub (hty_b₀ t ht)) y)
      rw [hdecomp, inner_add_left, real_inner_smul_left, horth, mul_zero, add_zero]
    have hu'_le : ∀ t ∈ Icc (0 : ℝ) 1,
        2 * inner ℝ (w t) (γ' t) ≤ -(7 / 8) * ‖y‖ ^ 2 * ψ_int t := fun t ht ↦ by
      have hsplit : inner ℝ (w t) (γ' t) =
          -ψ_int t * ‖γ' 0‖ ^ 2 - ψ_int t * inner ℝ (γ' 0) (γ' t - γ' 0) +
            inner ℝ (w t + ψ_int t • γ' 0) (γ' t) := by
        rw [inner_add_left, real_inner_smul_left, inner_sub_right, real_inner_self_eq_norm_sq]
        ring
      have hterm1 : |inner ℝ (γ' 0) (γ' t - γ' 0)| ≤ (1 / 4) * ‖y‖ ^ 2 := by
        calc |inner ℝ (γ' 0) (γ' t - γ' 0)|
            ≤ ‖γ' 0‖ * ‖γ' t - γ' 0‖ := abs_real_inner_le_norm _ _
          _ ≤ ‖y‖ * ((1 / 4) * ‖y‖) := by
              rw [hγ'0_norm]; exact mul_le_mul_of_nonneg_left (hγ'_diff t ht) (norm_nonneg y)
          _ = (1 / 4) * ‖y‖ ^ 2 := by ring
      have hterm2 : inner ℝ (w t + ψ_int t • γ' 0) (γ' t) ≤ (5 / 16) * ‖y‖ ^ 2 * ψ_int t := by
        calc inner ℝ (w t + ψ_int t • γ' 0) (γ' t)
            ≤ ‖w t + ψ_int t • γ' 0‖ * ‖γ' t‖ := real_inner_le_norm _ _
          _ ≤ ((1 / 4) * ‖y‖ * ψ_int t) * ((5 / 4) * ‖y‖) :=
              mul_le_mul (hw_est t ht) (hγ'_norm t ht) (norm_nonneg _)
                (mul_nonneg (mul_nonneg (by norm_num) (norm_nonneg y)) (hψ_int_nn t ht))
          _ = (5 / 16) * ‖y‖ ^ 2 * ψ_int t := by ring
      have h1_le : -inner ℝ (γ' 0) (γ' t - γ' 0) ≤ (1 / 4) * ‖y‖ ^ 2 :=
        (neg_le_abs _).trans hterm1
      have hmul1 : -ψ_int t * inner ℝ (γ' 0) (γ' t - γ' 0) ≤ (1 / 4) * ‖y‖ ^ 2 * ψ_int t := by
        have := mul_le_mul_of_nonneg_left h1_le (hψ_int_nn t ht)
        linarith
      rw [hsplit, hγ'0_norm]
      linarith
    have hu0 : u 0 = 0 := by
      dsimp [u, γ]
      rw [zero_smul, hψ0, show x - c₁ = r₁ • N x by rw [← hx_c]; abel,
        norm_smul, Real.norm_eq_abs, abs_of_pos hr₁, hN_eq x hx_fr, (hH.1 x hx_fr).1, mul_one,
        sub_self]
    have hu1_nn : 0 ≤ u 1 := by
      dsimp [u]
      have hnot_ball : γ 1 ∉ Metric.ball c₁ r₁ := fun hmem ↦
        (hγ_fr 1 ⟨zero_le_one, le_rfl⟩).2 (hΩ.1.interior_eq.symm ▸ hW₀_sub hmem)
      have hge : r₁ ≤ ‖γ 1 - c₁‖ := by
        simpa [Metric.mem_ball, dist_eq_norm, not_lt] using hnot_ball
      nlinarith [norm_nonneg (γ 1 - c₁)]
    have hψ_int_cont : ContinuousOn ψ_int (Icc 0 1) := by
      have hi01 : IntegrableOn α (uIcc 0 1) volume := by
        rw [uIcc_of_le zero_le_one]
        exact hα_cont.integrableOn_Icc
      have hcont := intervalIntegral.continuousOn_primitive_interval hi01
      rwa [uIcc_of_le zero_le_one] at hcont
    have hu'_cont : ContinuousOn (fun t ↦ 2 * inner ℝ (w t) (γ' t)) (Icc 0 1) := by
      have hw_cont : Continuous w :=
        ((hψ_cd.continuous.comp (continuous_id.smul continuous_const)).sub continuous_const).sub
          ((hN_cd.continuous.comp
            (hψ_cd.continuous.comp (continuous_id.smul continuous_const))).const_smul r₁)
      exact (continuous_const.mul (hw_cont.inner hγ'_cont)).continuousOn
    have hint_u : u 1 = ∫ t in (0 : ℝ)..1, 2 * inner ℝ (w t) (γ' t) := by
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t ht ↦ hu_deriv t (by rwa [uIcc_of_le zero_le_one] at ht))
        (hu'_cont.intervalIntegrable_of_Icc zero_le_one)
      linarith [hu0]
    have hint_le : ∫ t in (0 : ℝ)..1, 2 * inner ℝ (w t) (γ' t) ≤
        -(7 / 8) * ‖y‖ ^ 2 * ∫ t in (0 : ℝ)..1, ψ_int t := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_mono_on zero_le_one
        (hu'_cont.intervalIntegrable_of_Icc zero_le_one)
        ((hψ_int_cont.intervalIntegrable_of_Icc zero_le_one).const_mul _) hu'_le
    have hint_ψ_nn : 0 ≤ ∫ t in (0 : ℝ)..1, ψ_int t :=
      intervalIntegral.integral_nonneg zero_le_one hψ_int_nn
    have hint_ψ_zero : ∫ t in (0 : ℝ)..1, ψ_int t = 0 := by
      nlinarith [sq_pos_of_pos hy_norm_pos]
    have hψ_int_eq0 : ∀ t ∈ Icc (0 : ℝ) 1, ψ_int t = 0 :=
      intervalIntegral_eq_zero_of_nonneg_continuousOn hψ_int_cont hψ_int_nn hint_ψ_zero
    have hα_eq0 : ∀ t ∈ Icc (0 : ℝ) 1, α t = 0 :=
      intervalIntegral_eq_zero_of_nonneg_continuousOn hα_cont hα_nn
        (hψ_int_eq0 1 ⟨zero_le_one, le_rfl⟩)
    have hw1_zero : w 1 = 0 := by
      rw [hw_int 1 ⟨zero_le_one, le_rfl⟩]
      have hzero : ∫ τ in (0 : ℝ)..1, α τ • γ' τ = ∫ _ in (0 : ℝ)..1, (0 : Euc[n + 1]) :=
        intervalIntegral.integral_congr fun τ hτ ↦ by
          rw [uIcc_of_le zero_le_one] at hτ
          rw [hα_eq0 τ hτ, zero_smul]
      rw [hzero, intervalIntegral.integral_zero, neg_zero]
    have hγ1 : γ 1 = ψ y := by dsimp [γ]; rw [one_smul]
    dsimp [w] at hw1_zero
    rw [hγ1] at hw1_zero
    exact sub_eq_zero.mp (by simpa [sub_sub, add_comm] using hw1_zero)
  -- Step 2: Strict decrease of `s ↦ ‖e.symm (s, y) - c₁‖ ^ 2` near `0` along inward verticals.
  let q_sq : WithLp 2 (ℝ × Euc[n]) → ℝ := fun z ↦ ‖e.symm z - c₁‖ ^ 2
  have hq_cd : ContDiff ℝ 2 q_sq :=
    ((affineIsometryEquiv_contDiff e.symm).sub (contDiff_const (c := c₁))).norm_sq ℝ
  have hd1_cont : Continuous (fun z ↦ fderiv ℝ q_sq z (WithLp.toLp 2 ((1 : ℝ), (0 : Euc[n])))) :=
    (hq_cd.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hd1_zero : fderiv ℝ q_sq 0 (WithLp.toLp 2 ((1 : ℝ), (0 : Euc[n]))) < 0 := by
    have hfd : HasFDerivAt q_sq
        (2 • innerSL ℝ (e.symm 0 - c₁) |>.comp
          e.symm.linearIsometryEquiv.toContinuousLinearEquiv.toContinuousLinearMap) 0 :=
      ((affineIsometryEquiv_hasFDerivAt e.symm 0).sub_const c₁).norm_sq
    rw [hfd.fderiv]
    simp only [ContinuousLinearMap.comp_apply, smul_apply, innerSL_apply_apply,
      ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
      nsmul_eq_mul, Nat.cast_ofNat]
    rw [he0, he_symm_e1, show x - c₁ = r₁ • ν x by rw [← hN_eq x hx_fr, ← hx_c]; abel,
      inner_neg_right, real_inner_smul_left, real_inner_self_eq_norm_sq, (hH.1 x hx_fr).1,
      one_pow, mul_one]
    linarith
  obtain ⟨r₂, hr₂, hr₂_sub⟩ := Metric.isOpen_iff.mp
    (isOpen_lt hd1_cont (continuous_const (y := (0 : ℝ)))) 0 hd1_zero
  let a₁ : ℝ := min a (r₂ / 2)
  have ha₁ : 0 < a₁ := lt_min ha (half_pos hr₂)
  obtain ⟨r₃, hr₃, hr₃_g⟩ := Metric.isOpen_iff.mp
    (isOpen_lt hg_cd.continuous.abs (continuous_const (y := a₁))) (0 : Euc[n]) (by simp [hg0, ha₁])
  let b₁ : ℝ := min b (min b₀ (min (r₂ / 2) r₃))
  have hb₁ : 0 < b₁ := lt_min hb (lt_min hb₀ (lt_min (half_pos hr₂) hr₃))
  have hcyl1_ball : TauCeti.normalCylinder a₁ b₁ ⊆ ball (0 : WithLp 2 (ℝ × Euc[n])) r₂ := by
    intro z hz
    rw [TauCeti.mem_normalCylinder] at hz
    rw [Metric.mem_ball, dist_zero_right, ← sq_lt_sq₀ (norm_nonneg _) hr₂.le,
      WithLp.prod_norm_sq_eq_of_L2]
    have h1 : |z.fst| < r₂ / 2 := (abs_lt.mpr ⟨hz.1, hz.2.1⟩).trans_le (min_le_right _ _)
    have h2 : ‖z.snd‖ < r₂ / 2 :=
      hz.2.2.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    have h1sq : ‖z.fst‖ ^ 2 < (r₂ / 2) ^ 2 := by
      rw [Real.norm_eq_abs]; exact sq_lt_sq' (by linarith [abs_nonneg z.fst]) h1
    have h2sq : ‖z.snd‖ ^ 2 < (r₂ / 2) ^ 2 := sq_lt_sq' (by linarith [norm_nonneg z.snd]) h2
    linarith [sq_pos_of_pos hr₂]
  refine ⟨e.symm '' TauCeti.normalCylinder a₁ b₁,
    e.symm.toHomeomorph.isOpenMap _ (TauCeti.isOpen_normalCylinder a₁ b₁),
    ⟨0, TauCeti.zero_mem_normalCylinder ha₁ hb₁, he0⟩, ?_⟩
  rintro _ ⟨⟨z, hz_cyl, rfl⟩, hz_sph⟩
  have hz_norm : ‖e.symm z - c₁‖ = r₁ := by simpa [Metric.mem_sphere, dist_eq_norm] using hz_sph
  let y := z.snd
  have hz_c := TauCeti.mem_normalCylinder.mp hz_cyl
  have hy_b₀ : y ∈ ball (0 : Euc[n]) b₀ := mem_ball_zero_iff.mpr
    (hz_c.2.2.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
  have hy_r₃ : y ∈ ball (0 : Euc[n]) r₃ := mem_ball_zero_iff.mpr
    (hz_c.2.2.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
  have hgy_Ioo : g y ∈ Ioo (-a₁) a₁ := abs_lt.mp (hr₃_g hy_r₃)
  have hzf_Ioo : z.fst ∈ Ioo (-a₁) a₁ := ⟨hz_c.1, hz_c.2.1⟩
  have hanti : StrictAntiOn (fun s : ℝ ↦ q_sq (WithLp.toLp 2 (s, y))) (Ioo (-a₁) a₁) := by
    have hmem1 : ∀ s ∈ Ioo (-a₁) a₁, WithLp.toLp 2 (s, y) ∈ TauCeti.normalCylinder a₁ b₁ :=
      fun s hs ↦ TauCeti.mem_normalCylinder.mpr ⟨hs.1, hs.2, hz_c.2.2⟩
    have hd : ∀ s ∈ Ioo (-a₁) a₁, HasDerivAt (fun r ↦ q_sq (WithLp.toLp 2 (r, y)))
        (fderiv ℝ q_sq (WithLp.toLp 2 (s, y)) (WithLp.toLp 2 (1, 0))) s := fun s _ ↦
      TauCeti.hasDerivAt_comp_toLp_fst (hq_cd.differentiable (by norm_num) _)
    refine strictAntiOn_of_deriv_neg (convex_Ioo _ _)
      (fun s hs ↦ (hd s hs).continuousAt.continuousWithinAt) fun s hs ↦ ?_
    rw [isOpen_Ioo.interior_eq] at hs
    rw [(hd s hs).deriv]
    exact hr₂_sub (hcyl1_ball (hmem1 s hs))
  have hy_fr : ψ y ∈ frontier Ω := (hmem_fr _ (hb₀_sub hy_b₀)).mpr (by simp)
  have hy_c : ψ y - r₁ • N (ψ y) = c₁ := hC_const y hy_b₀
  have hq_gy : q_sq (WithLp.toLp 2 (g y, y)) = r₁ ^ 2 := by
    have hng_eq : e.symm (WithLp.toLp 2 (g y, y)) = ψ y := by
      dsimp [ψ]; rw [normalGraphEmbedding_eq]
    dsimp [q_sq]
    rw [hng_eq, show ψ y - c₁ = r₁ • N (ψ y) by rw [← hy_c]; abel,
      norm_smul, Real.norm_eq_abs, abs_of_pos hr₁, hN_eq (ψ y) hy_fr, (hH.1 (ψ y) hy_fr).1,
      mul_one]
  have hq_z : q_sq (WithLp.toLp 2 (z.fst, y)) = r₁ ^ 2 := by
    have hz_eq : WithLp.toLp 2 (z.fst, y) = z := rfl
    rw [hz_eq]; dsimp [q_sq]; rw [hz_norm]
  have hfst_eq : z.fst = g y := hanti.injOn hzf_Ioo hgy_Ioo (hq_z.trans hq_gy.symm)
  have hz_ng : e.symm z = ψ y := by
    dsimp [ψ]; rw [normalGraphEmbedding_eq]
    congr 1
    exact WithLp.ofLp_injective 2 (Prod.ext hfst_eq rfl)
  rw [hz_ng]
  exact ⟨hy_fr, hy_c⟩

end ConnectedRigidity

/-! ### 5. Main Theorem: Variable-Curvature Heintze–Karcher–Ros Inequality and Ball Rigidity -/

/-- **Variable-Curvature Heintze–Karcher–Ros Inequality and Connected Ball Rigidity**
(Heintze–Karcher 1978, *Ann. Sci. Éc. Norm. Supér.* 11, 451–470; Ros 1987, *Rev. Mat. Iberoam.* 3,
447–453): for `1 ≤ n` and any `C^2` bounded open set `Ω ⊆ ℝ^{n+1}` with outward unit normal `ν` and
strictly positive unnormalized mean curvature `H > 0` on `∂Ω`,
`(n + 1) |Ω| ≤ ∫_{∂Ω} (n / H(x)) dℋ^n`, and if `Ω` is preconnected and equality holds then `Ω` is
an open Euclidean ball. -/
theorem heintze_karcher_ros_core {n : ℕ} (hn : 1 ≤ n)
    {Ω : Set Euc[n + 1]} {ν : Euc[n + 1] → Euc[n + 1]} {H : Euc[n + 1] → ℝ}
    (hΩ : IsC2BoundedOpen n Ω) (hH : HasMeanCurvature Ω ν H)
    (hH_pos : ∀ x ∈ frontier Ω, 0 < H x) :
    ((n : ℝ) + 1) * euclideanVolume n Ω ≤ heintzeKarcherIntegral n Ω H ∧
      (IsPreconnected Ω →
        ((n : ℝ) + 1) * euclideanVolume n Ω = heintzeKarcherIntegral n Ω H →
        IsOpenBall Ω) := by
  have hMC := hasAnisotropicMeanCurvature_norm_of_hasMeanCurvature hH
  obtain ⟨x_any, hx_any, -⟩ :=
    exists_pos_anisotropicMeanCurvature hn isAnisotropicNorm_norm isUniformlyConvexSq_norm hΩ hMC
  obtain ⟨N, hN_cd, -, hN_eq⟩ := exists_global_c1_outwardNormal hΩ hH.1
  have hineq := (heintze_karcher_package hn hΩ hH hH_pos hN_cd hN_eq hx_any).1
  refine ⟨hineq, fun hconn heq ↦ ?_⟩
  have hH_cont : ContinuousOn H (frontier Ω) := hH.continuousOn_frontier hΩ
  obtain ⟨x₁, hx₁, hx₁_min⟩ := hΩ.isCompact_frontier.exists_isMinOn ⟨x_any, hx_any⟩ hH_cont
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hH1_pos : 0 < H x₁ := hH_pos x₁ hx₁
  let r₁ : ℝ := (n : ℝ) / H x₁
  have hr₁ : 0 < r₁ := div_pos hn_pos hH1_pos
  let c₁ : Euc[n + 1] := x₁ - r₁ • N x₁
  let W₀ : Set Euc[n + 1] := Metric.ball c₁ r₁
  have hpack_all := fun {z : Euc[n + 1]} (hz : z ∈ frontier Ω) ↦
    (heintze_karcher_package hn hΩ hH hH_pos hN_cd hN_eq hz).2 heq
  have hW₀_sub : W₀ ⊆ Ω := by
    have h1 := (hpack_all hx₁).1
    simpa [W₀, c₁, r₁, hN_eq x₁ hx₁] using h1
  have hmin : ∀ z ∈ frontier Ω, 1 ≤ r₁ * (H z / (n : ℝ)) := fun z hz ↦ by
    dsimp [r₁]
    have hle : H x₁ ≤ H z := hx₁_min hz
    have hmul : (n : ℝ) / H x₁ * (H z / (n : ℝ)) = H z / H x₁ := by
      field_simp [hn_pos.ne', hH1_pos.ne']
    rw [hmul, one_le_div hH1_pos]
    exact hle
  have humb : ∀ z ∈ frontier Ω, ∀ v ∈ (ℝ ∙ ν z)ᗮ, fderiv ℝ N z v = (H z / (n : ℝ)) • v :=
    fun z hz ↦ (hpack_all hz).2
  let S_star : Set Euc[n + 1] := {x ∈ frontier Ω | x - r₁ • N x = c₁}
  have hx₁_S : x₁ ∈ S_star := ⟨hx₁, rfl⟩
  have hS_closed : IsClosed S_star :=
    isClosed_frontier.inter
      (isClosed_eq (continuous_id.sub (hN_cd.continuous.const_smul r₁))
        (continuous_const (y := c₁)))
  have hS_sub_sph : S_star ⊆ Metric.sphere c₁ r₁ := fun x ⟨hx_fr, hx_c⟩ ↦ by
    rw [Metric.mem_sphere, dist_eq_norm, show x - c₁ = r₁ • N x by rw [← hx_c]; abel,
      norm_smul, Real.norm_eq_abs, abs_of_pos hr₁, hN_eq x hx_fr, (hH.1 x hx_fr).1, mul_one]
  let V_open : Set Euc[n + 1] := {y | ∃ U, IsOpen U ∧ y ∈ U ∧ U ∩ Metric.sphere c₁ r₁ ⊆ S_star}
  have hV_isOpen : IsOpen V_open :=
    isOpen_iff_forall_mem_open.mpr fun _ ⟨U, hU, hyU, hsub⟩ ↦
      ⟨U, fun _ hzU ↦ ⟨U, hU, hzU, hsub⟩, hU, hyU⟩
  have hS_sub_V : S_star ⊆ V_open := fun x ⟨hx_fr, hx_c⟩ ↦
    exists_open_inter_sphere_subset hn hΩ hH hN_cd hN_eq hr₁ hW₀_sub hmin humb hx_fr hx_c
  have hrank : 1 < Module.rank ℝ Euc[n + 1] := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    exact_mod_cast (by omega : 1 < n + 1)
  have hsph_sub_S : Metric.sphere c₁ r₁ ⊆ S_star := fun y hy ↦ by
    by_contra hy_not
    have hcov : Metric.sphere c₁ r₁ ⊆ V_open ∪ S_starᶜ := fun z _ ↦
      (em (z ∈ S_star)).elim (fun hzS ↦ Or.inl (hS_sub_V hzS)) Or.inr
    obtain ⟨z, hz_sph, hz_V, hz_notS⟩ :=
      (isPreconnected_sphere hrank c₁ r₁) V_open S_starᶜ
        hV_isOpen hS_closed.isOpen_compl
        hcov ⟨x₁, hS_sub_sph hx₁_S, hS_sub_V hx₁_S⟩ ⟨y, hy, hy_not⟩
    rcases hz_V with ⟨U, -, hzU, hsub⟩
    exact hz_notS (hsub ⟨hzU, hz_sph⟩)
  have hΩ_sub : Ω ⊆ W₀ := by
    refine subset_of_isPreconnected_disjoint_frontier isOpen_ball hconn
      ⟨c₁, hW₀_sub (mem_ball_self hr₁), mem_ball_self hr₁⟩
      (disjoint_left.mpr fun z hzΩ hz_frW ↦ ?_)
    rw [frontier_ball c₁ hr₁.ne'] at hz_frW
    have hz_frΩ : z ∈ frontier Ω := (hsph_sub_S hz_frW).1
    exact hz_frΩ.2 (hΩ.1.interior_eq.symm ▸ hzΩ)
  exact ⟨c₁, r₁, hr₁, Subset.antisymm hΩ_sub hW₀_sub⟩

end PaperLib.HypersurfaceRigidity
