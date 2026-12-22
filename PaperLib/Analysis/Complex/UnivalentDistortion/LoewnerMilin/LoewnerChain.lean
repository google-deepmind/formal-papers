module

public import PaperLib.Analysis.Complex.UnivalentDistortion.LoewnerMilin.SubordinationStep

import PaperLib.Analysis.Complex.ConformalRadius
import PaperLib.Analysis.Complex.ExteriorConformal
import Mathlib.Analysis.Complex.LocallyUniformLimit
import TauCeti.Analysis.Complex.Conformal.BoundaryCorrespondence
import TauCeti.Analysis.Complex.Conformal.Hurwitz
import TauCeti.Analysis.Complex.Conformal.ImageSimplyConnected
import TauCeti.Analysis.Complex.Conformal.Inverse.Function
import TauCeti.Analysis.Complex.HolomorphicFunctions.Montel.Basic
import TauCeti.Analysis.Complex.Conformal.UnitDisc.Automorphism.Rotation

/-!
# Loewner Subordination Chains and Milin's Inequality on `IsSchlicht`

Embeds every radial dilation $f_\rho(z) = \rho^{-1} f(\rho z)$ ($0 < \rho < 1$) of a normalized
univalent function $f \in \mathcal{S}$ into a normalized univalent subordination chain
$(g_t)_{t \ge 0}$ with $e^{t_1} g_{t_1}(\mathbb{D}) \subseteq e^{t_2} g_{t_2}(\mathbb{D})$ via
conformal-radius parametrization of the expanding exterior Jordan level domains of
$f_\rho(\mathbb{D})$, and deduces Milin's logarithmic coefficient inequality for all
$f \in \mathcal{S}$ by letting $\rho \to 1^-$.

## Main declarations

* `Complex.exists_subordination_chain_radialDilation`: existence of an expanding normalized
  univalent subordination chain starting at any radial dilation $f_\rho$ ($0 < \rho < 1$).
* `Complex.milin_inequality_of_isSchlicht`: Milin's logarithmic coefficient inequality for all
  $f \in \mathcal{S}$.
-/

@[expose] public section

noncomputable section

open Bornology Filter Metric Set
open scoped Topology

namespace Complex

section ExteriorLevelChain

private lemma conformalRadius_lt_of_ssubset {f₁ f₂ : ℂ → ℂ} {D₁ D₂ : Set ℂ} {z : ℂ}
    (hf₁ : HasConformalMap f₁ D₁ z) (hf₂ : HasConformalMap f₂ D₂ z) (hssub : D₁ ⊂ D₂) :
    conformalRadius z D₁ < conformalRadius z D₂ := by
  refine (conformalRadius_mono hf₁ hf₂ hssub.1).lt_of_ne fun heq ↦ hssub.2 ?_
  let F₂ : ℂ → ℂ := Function.invFunOn f₂ (Metric.ball 0 1)
  let g : ℂ → ℂ := F₂ ∘ f₁
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := Metric.mem_ball_self one_pos
  have hF₂_diff : DifferentiableOn ℂ F₂ D₂ := by
    have h := DifferentiableOn.invFunOn hf₂.differentiableOn isOpen_ball hf₂.injOn
    rwa [hf₂.image_eq] at h
  have hF₂_maps : Set.MapsTo F₂ D₂ (Metric.ball 0 1) := hf₂.bijOn.surjOn.mapsTo_invFunOn
  have hg_diff : DifferentiableOn ℂ g (Metric.ball 0 1) :=
    hF₂_diff.comp hf₁.differentiableOn (hf₁.mapsTo.mono_right hssub.1)
  have hg0 : g 0 = 0 := by
    dsimp only [g, F₂, Function.comp_apply]
    rw [hf₁.apply_zero, ← hf₂.apply_zero, hf₂.injOn.leftInvOn_invFunOn h0]
  have hg_maps : Set.MapsTo g (Metric.ball 0 1) (Metric.closedBall (g 0) 1) := fun w hw ↦ by
    rw [hg0, mem_closedBall_zero_iff]
    exact (mem_ball_zero_iff.mp (hF₂_maps (hssub.1 (hf₁.mapsTo hw)))).le
  have hF₂_deriv : HasDerivAt F₂ (deriv f₂ 0)⁻¹ z := by
    rw [← hf₂.apply_zero]
    exact TauCeti.hasDerivAt_invFunOn hf₂.differentiableOn isOpen_ball hf₂.injOn h0
  have hf₁_deriv : HasDerivAt f₁ (deriv f₁ 0) 0 :=
    (hf₁.differentiableOn.differentiableAt (isOpen_ball.mem_nhds h0)).hasDerivAt
  have hg_deriv : deriv g 0 = (deriv f₂ 0)⁻¹ * deriv f₁ 0 :=
    (HasDerivAt.comp 0 (hf₁.apply_zero.symm ▸ hF₂_deriv) hf₁_deriv).deriv
  have hnorm_eq : ‖deriv f₁ 0‖ = ‖deriv f₂ 0‖ := by
    rwa [hf₁.conformalRadius_eq_norm_deriv, hf₂.conformalRadius_eq_norm_deriv] at heq
  have hg_norm1 : ‖deriv g 0‖ = 1 := by
    rw [hg_deriv, norm_mul, norm_inv, hnorm_eq,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hf₂.deriv_ne_zero)]
  have haff := Complex.affine_of_mapsTo_ball_of_norm_dslope_eq_div hg_diff hg_maps h0
    (by rw [dslope_same, hg_norm1, div_one])
  have hdg_ne : deriv g 0 ≠ 0 := fun h ↦ by simp [h] at hg_norm1
  intro y hy
  obtain ⟨u, hu, rfl⟩ := hf₂.surjOn hy
  let w : ℂ := u / deriv g 0
  have hw : w ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_div, hg_norm1, div_one]
    exact mem_ball_zero_iff.mp hu
  have hgw : g w = u := by
    have h1 := haff hw
    simp only [hg0, sub_zero, zero_add, dslope_same, smul_eq_mul] at h1
    rw [h1]
    exact div_mul_cancel₀ u hdg_ne
  have hf₁w_D₂ : f₁ w ∈ D₂ := hssub.1 (hf₁.mapsTo hw)
  have hf₂_eq : f₂ u = f₁ w := by
    rw [← hgw]
    exact hf₂.surjOn.rightInvOn_invFunOn hf₁w_D₂
  rw [hf₂_eq]
  exact hf₁.mapsTo hw

private lemma isJordanDomain_image_radialDilation {f : ℂ → ℂ} (hf : IsSchlicht f)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    TauCeti.IsJordanDomain ((fun z ↦ (ρ : ℂ)⁻¹ * f ((ρ : ℂ) * z)) '' Metric.ball 0 1) := by
  let f_ρ : ℂ → ℂ := fun z ↦ (ρ : ℂ)⁻¹ * f ((ρ : ℂ) * z)
  have hfρ : IsSchlicht f_ρ := isSchlicht_radialDilation hf hρ0 hρ1
  have hρ_ne : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ0.ne'
  have hρ_inv_ne : (ρ : ℂ)⁻¹ ≠ 0 := inv_ne_zero hρ_ne
  have hmaps_cb : Set.MapsTo (fun z : ℂ ↦ (ρ : ℂ) * z)
      (Metric.closedBall 0 1) (Metric.ball 0 1) := by
    intro z hz
    rw [mem_closedBall_zero_iff] at hz
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ0.le]
    exact (mul_le_of_le_one_right hρ0.le hz).trans_lt hρ1
  have hfρ_cont : ContinuousOn f_ρ (Metric.closedBall 0 1) :=
    continuousOn_const.mul
      (hf.differentiableOn.continuousOn.comp
        (continuous_const.mul continuous_id).continuousOn hmaps_cb)
  have hfρ_inj : Set.InjOn f_ρ (Metric.closedBall 0 1) := by
    intro z₁ hz₁ z₂ hz₂ heq
    have h1 : f ((ρ : ℂ) * z₁) = f ((ρ : ℂ) * z₂) := mul_left_cancel₀ hρ_inv_ne heq
    have h2 : (ρ : ℂ) * z₁ = (ρ : ℂ) * z₂ := hf.injOn (hmaps_cb hz₁) (hmaps_cb hz₂) h1
    exact mul_left_cancel₀ hρ_ne h2
  have hcl : closure (Metric.ball (0 : ℂ) 1) = Metric.closedBall 0 1 :=
    closure_ball 0 one_ne_zero
  have hfront : frontier (f_ρ '' Metric.ball 0 1) = f_ρ '' Metric.sphere 0 1 := by
    rw [← TauCeti.image_frontier_eq_frontier_image isOpen_ball isBounded_ball
      hfρ.differentiableOn hfρ.injOn (hcl.symm ▸ hfρ_cont) (fun _ _ ↦ rfl),
      frontier_ball (0 : ℂ) one_ne_zero]
  refine ⟨TauCeti.isOpen_image_of_differentiableOn_of_injOn isOpen_ball
      hfρ.differentiableOn hfρ.injOn,
    ((convex_ball (0 : ℂ) 1).isConnected (nonempty_ball.mpr one_pos)).image _
      hfρ.differentiableOn.continuousOn,
    ((isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn hfρ_cont).isBounded.subset
      (image_mono ball_subset_closedBall),
    ?_⟩
  rw [hfront]
  exact (TauCeti.isJordanCurve_sphere (0 : ℂ) one_pos).image
    (hfρ_cont.mono sphere_subset_closedBall) (hfρ_inj.mono sphere_subset_closedBall)

private noncomputable def extLevelDomain (D₀ : Set ℂ) (R : ℝ) : Set ℂ :=
  (exteriorConformalInv D₀ '' (Metric.ball 0 R)ᶜ)ᶜ

private noncomputable def extLevelCurve (D₀ : Set ℂ) (R : ℝ) : Set ℂ :=
  exteriorConformalInv D₀ '' Metric.sphere 0 R

private noncomputable def extLevelExterior (D₀ : Set ℂ) (R : ℝ) : Set ℂ :=
  exteriorConformalInv D₀ '' (Metric.closedBall 0 R)ᶜ

private lemma mem_extLevelDomain_iff {D₀ : Set ℂ} (hD₀ : TauCeti.IsJordanDomain D₀)
    {R : ℝ} (hR : 1 ≤ R) {z : ℂ} :
    z ∈ extLevelDomain D₀ R ↔ z ∈ D₀ ∨ (z ∈ D₀ᶜ ∧ ‖exteriorConformalMap D₀ z‖ < R) := by
  have hψ_bij := exteriorConformalInv_bijOn_compl_ball hD₀
  have hφ_bij := exteriorConformalMap_bijOn_compl hD₀
  have hleft := exteriorConformalInv_leftInvOn hD₀
  have hright := exteriorConformalInv_rightInvOn hD₀
  have hsubR : (Metric.ball (0 : ℂ) R)ᶜ ⊆ (Metric.ball (0 : ℂ) 1)ᶜ :=
    compl_subset_compl.mpr (Metric.ball_subset_ball hR)
  constructor
  · intro hz
    by_cases hzD : z ∈ D₀
    · exact Or.inl hzD
    · refine Or.inr ⟨hzD, lt_of_not_ge fun hge ↦ hz ?_⟩
      have hwR : exteriorConformalMap D₀ z ∈ (Metric.ball (0 : ℂ) R)ᶜ := by
        rw [mem_compl_iff, mem_ball_zero_iff, not_lt]
        exact hge
      exact ⟨exteriorConformalMap D₀ z, hwR, hleft hzD⟩
  · rintro (hzD | ⟨hzD, hlt⟩) ⟨w, hwR, rfl⟩
    · exact hψ_bij.mapsTo (hsubR hwR) hzD
    · rw [hright (hsubR hwR)] at hlt
      rw [mem_compl_iff, mem_ball_zero_iff, not_lt] at hwR
      exact not_le_of_gt hlt hwR

private lemma mem_extLevelCurve_iff {D₀ : Set ℂ} (hD₀ : TauCeti.IsJordanDomain D₀)
    {R : ℝ} (hR : 1 ≤ R) {z : ℂ} :
    z ∈ extLevelCurve D₀ R ↔ z ∈ D₀ᶜ ∧ ‖exteriorConformalMap D₀ z‖ = R := by
  have hψ_bij := exteriorConformalInv_bijOn_compl_ball hD₀
  have hleft := exteriorConformalInv_leftInvOn hD₀
  have hright := exteriorConformalInv_rightInvOn hD₀
  have hsph_sub : Metric.sphere (0 : ℂ) R ⊆ (Metric.ball (0 : ℂ) 1)ᶜ := by
    intro w hw
    rw [mem_compl_iff, mem_ball_zero_iff, not_lt, mem_sphere_zero_iff_norm.mp hw]
    exact hR
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact ⟨hψ_bij.mapsTo (hsph_sub hw), by
      rw [hright (hsph_sub hw), mem_sphere_zero_iff_norm.mp hw]⟩
  · rintro ⟨hzD, hnorm⟩
    exact ⟨exteriorConformalMap D₀ z, mem_sphere_zero_iff_norm.mpr hnorm, hleft hzD⟩

private lemma mem_extLevelExterior_iff {D₀ : Set ℂ} (hD₀ : TauCeti.IsJordanDomain D₀)
    {R : ℝ} (hR : 1 ≤ R) {z : ℂ} :
    z ∈ extLevelExterior D₀ R ↔ z ∈ D₀ᶜ ∧ R < ‖exteriorConformalMap D₀ z‖ := by
  have hψ_bij := exteriorConformalInv_bijOn_compl_ball hD₀
  have hleft := exteriorConformalInv_leftInvOn hD₀
  have hright := exteriorConformalInv_rightInvOn hD₀
  have hcb_sub : (Metric.closedBall (0 : ℂ) R)ᶜ ⊆ (Metric.ball (0 : ℂ) 1)ᶜ := by
    intro w hw
    rw [mem_compl_iff, mem_closedBall_zero_iff, not_le] at hw
    rw [mem_compl_iff, mem_ball_zero_iff, not_lt]
    exact hR.trans hw.le
  constructor
  · rintro ⟨w, hw, rfl⟩
    rw [mem_compl_iff, mem_closedBall_zero_iff, not_le] at hw
    exact ⟨hψ_bij.mapsTo (hcb_sub (by
      rw [mem_compl_iff, mem_closedBall_zero_iff, not_le]
      exact hw)), by rwa [hright (hcb_sub (by
      rw [mem_compl_iff, mem_closedBall_zero_iff, not_le]
      exact hw))]⟩
  · rintro ⟨hzD, hgt⟩
    refine ⟨exteriorConformalMap D₀ z, ?_, hleft hzD⟩
    rw [mem_compl_iff, mem_closedBall_zero_iff, not_le]
    exact hgt

private lemma extLevelDomain_one {D₀ : Set ℂ} (hD₀ : TauCeti.IsJordanDomain D₀) :
    extLevelDomain D₀ 1 = D₀ := by
  rw [extLevelDomain, (exteriorConformalInv_bijOn_compl_ball hD₀).image_eq, compl_compl]

private lemma subset_extLevelDomain_of_le {D₀ : Set ℂ} (hD₀ : TauCeti.IsJordanDomain D₀)
    {R₁ R₂ : ℝ} (hR₁ : 1 ≤ R₁) (h₁₂ : R₁ ≤ R₂) :
    extLevelDomain D₀ R₁ ⊆ extLevelDomain D₀ R₂ := by
  intro z hz
  rw [mem_extLevelDomain_iff hD₀ hR₁] at hz
  rw [mem_extLevelDomain_iff hD₀ (hR₁.trans h₁₂)]
  rcases hz with hzD | ⟨hzD, hlt⟩
  · exact Or.inl hzD
  · exact Or.inr ⟨hzD, hlt.trans_le h₁₂⟩

private lemma extLevelDomain_ssubset_of_lt {D₀ : Set ℂ} (hD₀ : TauCeti.IsJordanDomain D₀)
    {R₁ R₂ : ℝ} (hR₁ : 1 ≤ R₁) (h₁₂ : R₁ < R₂) :
    extLevelDomain D₀ R₁ ⊂ extLevelDomain D₀ R₂ := by
  refine ⟨subset_extLevelDomain_of_le hD₀ hR₁ h₁₂.le, fun hsub ↦ ?_⟩
  let w₀ : ℂ := (((R₁ + R₂) / 2 : ℝ) : ℂ)
  have hw₀_norm : ‖w₀‖ = (R₁ + R₂) / 2 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  have hw₀_c1 : w₀ ∈ (Metric.ball (0 : ℂ) 1)ᶜ := by
    rw [mem_compl_iff, mem_ball_zero_iff, not_lt, hw₀_norm]
    linarith
  let z₀ : ℂ := exteriorConformalInv D₀ w₀
  have hz₀_c : z₀ ∈ D₀ᶜ := (exteriorConformalInv_bijOn_compl_ball hD₀).mapsTo hw₀_c1
  have hφz₀ : exteriorConformalMap D₀ z₀ = w₀ :=
    exteriorConformalInv_rightInvOn hD₀ hw₀_c1
  have hz₀_in2 : z₀ ∈ extLevelDomain D₀ R₂ := by
    rw [mem_extLevelDomain_iff hD₀ (hR₁.trans h₁₂.le)]
    refine Or.inr ⟨hz₀_c, ?_⟩
    rw [hφz₀, hw₀_norm]
    linarith
  have hz₀_in1 : z₀ ∈ extLevelDomain D₀ R₁ := hsub hz₀_in2
  rw [mem_extLevelDomain_iff hD₀ hR₁] at hz₀_in1
  rcases hz₀_in1 with hzD | ⟨_, hlt⟩
  · exact hz₀_c hzD
  · rw [hφz₀, hw₀_norm] at hlt
    linarith

private lemma isOpen_extLevelDomain {D₀ : Set ℂ} (hD₀ : TauCeti.IsJordanDomain D₀)
    {R : ℝ} (hR : 1 ≤ R) :
    IsOpen (extLevelDomain D₀ R) := by
  rw [← isClosed_compl_iff]
  have hcompl_eq :
      (extLevelDomain D₀ R)ᶜ = D₀ᶜ ∩ exteriorConformalMap D₀ ⁻¹' (Metric.ball (0 : ℂ) R)ᶜ := by
    ext z
    rw [mem_compl_iff, mem_extLevelDomain_iff hD₀ hR]
    simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_preimage, mem_ball_zero_iff,
      not_or, not_and, not_lt]
    constructor
    · rintro ⟨hnD, himp⟩
      exact ⟨hnD, himp hnD⟩
    · rintro ⟨hnD, hge⟩
      exact ⟨hnD, fun _ ↦ hge⟩
  rw [hcompl_eq]
  exact (exteriorConformalMap_continuousOn hD₀).preimage_isClosed_of_isClosed
    hD₀.isOpen.isClosed_compl isOpen_ball.isClosed_compl

private lemma isBounded_extLevelDomain {D₀ : Set ℂ} (hD₀ : TauCeti.IsJordanDomain D₀)
    {R : ℝ} (hR : 1 ≤ R) :
    IsBounded (extLevelDomain D₀ R) := by
  obtain ⟨c, hc, hlim⟩ := exteriorConformalMap_tendsto_div_id hD₀
  obtain ⟨M₀, hM₀⟩ := isBounded_iff_forall_norm_le.mp hD₀.isBounded
  have hev : ∀ᶠ z in cobounded ℂ, dist (exteriorConformalMap D₀ z / z) (c : ℂ) < c / 2 :=
    Metric.tendsto_nhds.mp hlim (c / 2) (half_pos hc)
  obtain ⟨M₁, hM₁⟩ := Filter.hasBasis_cobounded_norm.eventually_iff.mp hev
  let M : ℝ := max M₀ (max (max M₁ 1) (2 * R / c))
  refine (isBounded_closedBall (x := (0 : ℂ)) (r := M)).subset fun z hz ↦ ?_
  rw [mem_closedBall_zero_iff]
  rw [mem_extLevelDomain_iff hD₀ hR] at hz
  rcases hz with hzD | ⟨_, hφ_lt⟩
  · exact (hM₀ z hzD).trans (le_max_left _ _)
  · by_contra hgt
    push Not at hgt
    have hz_gt_M₁ : M₁ < ‖z‖ :=
      ((le_max_left M₁ 1).trans ((le_max_left _ _).trans (le_max_right M₀ _))).trans_lt hgt
    have hz_gt_1 : 1 < ‖z‖ :=
      ((le_max_right M₁ 1).trans ((le_max_left _ _).trans (le_max_right M₀ _))).trans_lt hgt
    have hz_gt_R : 2 * R / c < ‖z‖ :=
      ((le_max_right _ _).trans (le_max_right M₀ _)).trans_lt hgt
    have hdist : ‖exteriorConformalMap D₀ z / z - (c : ℂ)‖ < c / 2 := by
      simpa [dist_eq_norm] using hM₁.2 hz_gt_M₁.le
    have htri :
        c ≤ ‖exteriorConformalMap D₀ z / z‖ +
          ‖exteriorConformalMap D₀ z / z - (c : ℂ)‖ := by
      calc
        c = ‖(c : ℂ)‖ := by rw [Complex.norm_real, Real.norm_of_nonneg hc.le]
        _ = ‖exteriorConformalMap D₀ z / z - (exteriorConformalMap D₀ z / z - (c : ℂ))‖ := by
              ring_nf
        _ ≤ ‖exteriorConformalMap D₀ z / z‖ + ‖exteriorConformalMap D₀ z / z - (c : ℂ)‖ :=
              norm_sub_le _ _
    have hquot_ge : c / 2 ≤ ‖exteriorConformalMap D₀ z‖ / ‖z‖ := by
      rw [norm_div] at htri
      linarith
    have hφ_ge : (c / 2) * ‖z‖ ≤ ‖exteriorConformalMap D₀ z‖ :=
      (le_div_iff₀ (zero_lt_one.trans hz_gt_1)).mp hquot_ge
    have hR_lt : R < (c / 2) * ‖z‖ := by
      have h1 := (div_lt_iff₀ hc).mp hz_gt_R
      linarith
    linarith

private lemma isJordanCurve_extLevelCurve {D₀ : Set ℂ} (hD₀ : TauCeti.IsJordanDomain D₀)
    {R : ℝ} (hR : 1 ≤ R) :
    TauCeti.IsJordanCurve (extLevelCurve D₀ R) := by
  have hR_pos : 0 < R := zero_lt_one.trans_le hR
  have hsph_sub : Metric.sphere (0 : ℂ) R ⊆ (Metric.ball (0 : ℂ) 1)ᶜ := by
    intro w hw
    rw [mem_compl_iff, mem_ball_zero_iff, not_lt, mem_sphere_zero_iff_norm.mp hw]
    exact hR
  exact (TauCeti.isJordanCurve_sphere (0 : ℂ) hR_pos).image
    ((exteriorConformalInv_continuousOn hD₀).mono hsph_sub)
    ((exteriorConformalInv_bijOn_compl_ball hD₀).injOn.mono hsph_sub)

private lemma eq_jordanInside_extLevelCurve {D₀ : Set ℂ} (hD₀ : TauCeti.IsJordanDomain D₀)
    {R : ℝ} (hR : 1 ≤ R) :
    extLevelDomain D₀ R = TauCeti.jordanInside (extLevelCurve D₀ R) ∧
      extLevelExterior D₀ R = TauCeti.jordanOutside (extLevelCurve D₀ R) := by
  have hR_pos : 0 < R := zero_lt_one.trans_le hR
  have hC := isJordanCurve_extLevelCurve hD₀ hR
  have hcb_sub : (Metric.closedBall (0 : ℂ) R)ᶜ ⊆ (Metric.closedBall (0 : ℂ) 1)ᶜ :=
    compl_subset_compl.mpr (Metric.closedBall_subset_closedBall hR)
  have hE_open : IsOpen (extLevelExterior D₀ R) :=
    TauCeti.isOpen_image_of_differentiableOn_of_injOn isClosed_closedBall.isOpen_compl
      ((exteriorConformalInv_differentiableOn hD₀).mono hcb_sub)
      ((exteriorConformalInv_bijOn_compl_closedBall hD₀).injOn.mono hcb_sub)
  have hE_conn : IsConnected (extLevelExterior D₀ R) := by
    have hout_sph : (Metric.closedBall (0 : ℂ) R)ᶜ = TauCeti.jordanOutside (Metric.sphere 0 R) :=
      (TauCeti.jordanOutside_sphere 0 hR_pos.le).symm
    rw [extLevelExterior, hout_sph]
    exact (TauCeti.isJordanCurve_sphere (0 : ℂ) hR_pos).isConnected_jordanOutside.image _
      (((exteriorConformalInv_differentiableOn hD₀).mono
        (hout_sph ▸ hcb_sub)).continuousOn)
  have hpart : (extLevelCurve D₀ R)ᶜ = extLevelDomain D₀ R ∪ extLevelExterior D₀ R := by
    ext z
    rw [mem_compl_iff, mem_extLevelCurve_iff hD₀ hR, mem_union, mem_extLevelDomain_iff hD₀ hR,
      mem_extLevelExterior_iff hD₀ hR]
    by_cases hzD : z ∈ D₀
    · have hnDc : z ∉ D₀ᶜ := fun h ↦ h hzD
      simp [hzD, hnDc]
    · have hDc : z ∈ D₀ᶜ := hzD
      simp only [hzD, hDc, true_and, false_or]
      exact ne_iff_lt_or_gt
  have hdisj_ΩE : Disjoint (extLevelDomain D₀ R) (extLevelExterior D₀ R) := by
    rw [Set.disjoint_left]
    intro z hz1 hz2
    rw [mem_extLevelDomain_iff hD₀ hR] at hz1
    rw [mem_extLevelExterior_iff hD₀ hR] at hz2
    rcases hz1 with hzD | ⟨_, hlt⟩
    · exact hz2.1 hzD
    · exact not_lt_of_gt hlt hz2.2
  have hdisj_EC : Disjoint (extLevelExterior D₀ R) (extLevelCurve D₀ R) := by
    rw [Set.disjoint_left]
    intro z hzE hzC
    rw [mem_extLevelExterior_iff hD₀ hR] at hzE
    rw [mem_extLevelCurve_iff hD₀ hR] at hzC
    linarith [hzE.2, hzC.2]
  have hE_unb : ¬ IsBounded (extLevelExterior D₀ R) := by
    intro hbE
    have huniv : (extLevelDomain D₀ R ∪ extLevelExterior D₀ R) ∪ extLevelCurve D₀ R = Set.univ := by
      rw [← hpart, compl_union_self]
    have hb_all : IsBounded ((extLevelDomain D₀ R ∪ extLevelExterior D₀ R) ∪ extLevelCurve D₀ R) :=
      ((isBounded_extLevelDomain hD₀ hR).union hbE).union hC.isCompact.isBounded
    exact NormedSpace.unbounded_univ ℝ ℂ (huniv ▸ hb_all)
  have hE_sub_out : extLevelExterior D₀ R ⊆ TauCeti.jordanOutside (extLevelCurve D₀ R) := by
    rcases hC.subset_jordanInside_or_jordanOutside hE_conn.isPreconnected hdisj_EC with h_in | h_out
    · exact False.elim (hE_unb (hC.isBounded_jordanInside.subset h_in))
    · exact h_out
  have hout_sub_E : TauCeti.jordanOutside (extLevelCurve D₀ R) ⊆ extLevelExterior D₀ R := by
    have hout_sub_part :
        TauCeti.jordanOutside (extLevelCurve D₀ R) ⊆
          extLevelDomain D₀ R ∪ extLevelExterior D₀ R := by
      rw [← hpart]
      exact (TauCeti.disjoint_self_jordanOutside (extLevelCurve D₀ R)).symm.subset_compl_right
    rcases IsPreconnected.subset_or_subset (isOpen_extLevelDomain hD₀ hR) hE_open hdisj_ΩE
        hout_sub_part hC.isConnected_jordanOutside.isPreconnected with h_inΩ | h_inE
    · obtain ⟨z₀, hz₀⟩ := hE_conn.nonempty
      exact False.elim (Set.disjoint_left.mp hdisj_ΩE (h_inΩ (hE_sub_out hz₀)) hz₀)
    · exact h_inE
  have hE_eq : extLevelExterior D₀ R = TauCeti.jordanOutside (extLevelCurve D₀ R) :=
    Set.Subset.antisymm hE_sub_out hout_sub_E
  refine ⟨?_, hE_eq⟩
  have hC_part := TauCeti.jordanInside_union_jordanOutside (extLevelCurve D₀ R)
  have hC_disj := TauCeti.disjoint_jordanInside_jordanOutside (extLevelCurve D₀ R)
  ext z
  constructor
  · intro hzΩ
    have hz_compl : z ∈ (extLevelCurve D₀ R)ᶜ := by
      rw [hpart]
      exact Or.inl hzΩ
    rw [← hC_part] at hz_compl
    rcases hz_compl with hzI | hzO
    · exact hzI
    · rw [← hE_eq] at hzO
      exact False.elim (Set.disjoint_left.mp hdisj_ΩE hzΩ hzO)
  · intro hzI
    have hz_compl : z ∈ (extLevelCurve D₀ R)ᶜ := by
      rw [← hC_part]
      exact Or.inl hzI
    rw [hpart] at hz_compl
    rcases hz_compl with hzΩ | hzE
    · exact hzΩ
    · rw [hE_eq] at hzE
      exact False.elim (Set.disjoint_left.mp hC_disj hzI hzE)

private lemma isJordanDomain_extLevelDomain {D₀ : Set ℂ} (hD₀ : TauCeti.IsJordanDomain D₀)
    {R : ℝ} (hR : 1 ≤ R) :
    TauCeti.IsJordanDomain (extLevelDomain D₀ R) := by
  rw [(eq_jordanInside_extLevelCurve hD₀ hR).1]
  exact (isJordanCurve_extLevelCurve hD₀ hR).isJordanDomain_jordanInside

private lemma exists_hasConformalMap_extLevelDomain {D₀ : Set ℂ} (hD₀ : TauCeti.IsJordanDomain D₀)
    (h0 : (0 : ℂ) ∈ D₀) {R : ℝ} (hR : 1 ≤ R) :
    ∃ F : ℂ → ℂ, HasConformalMap F (extLevelDomain D₀ R) 0 := by
  have hJ := isJordanDomain_extLevelDomain hD₀ hR
  have h0_R : (0 : ℂ) ∈ extLevelDomain D₀ R :=
    (mem_extLevelDomain_iff hD₀ hR).mpr (Or.inl h0)
  exact exists_hasConformalMap_of_isSimplyConnected hJ.isOpen hJ.isSimplyConnected hJ.ne_univ h0_R

private lemma continuousOn_conformalRadius_extLevelDomain {D₀ : Set ℂ}
    (hD₀ : TauCeti.IsJordanDomain D₀) (h0 : (0 : ℂ) ∈ D₀) :
    ContinuousOn (fun R : ℝ ↦ conformalRadius 0 (extLevelDomain D₀ R)) (Set.Ici 1) := by
  let c : ℝ → ℝ := fun R ↦ conformalRadius 0 (extLevelDomain D₀ R)
  have hc_mono : MonotoneOn c (Set.Ici 1) := by
    intro R₁ hR₁ R₂ hR₂ h₁₂
    obtain ⟨F₁, hF₁⟩ := exists_hasConformalMap_extLevelDomain hD₀ h0 hR₁
    obtain ⟨F₂, hF₂⟩ := exists_hasConformalMap_extLevelDomain hD₀ h0 hR₂
    exact conformalRadius_mono hF₁ hF₂ (subset_extLevelDomain_of_le hD₀ hR₁ h₁₂)
  intro R₀ hR₀
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  have h_upper : ∃ δ_hi > 0, c (R₀ + δ_hi) < c R₀ + ε := by
    by_contra hno
    push Not at hno
    let r_seq : ℕ → ℝ := fun n ↦ R₀ + 1 / ((n : ℝ) + 1)
    have hr_ge : ∀ n : ℕ, R₀ ≤ r_seq n := fun n ↦ by
      dsimp only [r_seq]
      have hpos : 0 < 1 / ((n : ℝ) + 1) := by positivity
      linarith
    have hr_le : ∀ n : ℕ, r_seq n ≤ R₀ + 1 := fun n ↦ by
      dsimp only [r_seq]
      have hdiv : 1 / ((n : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
      linarith
    have hr_ge1 : ∀ n : ℕ, 1 ≤ r_seq n := fun n ↦ le_trans hR₀ (hr_ge n)
    have hc_ge : ∀ n : ℕ, c R₀ + ε ≤ c (r_seq n) := fun n ↦
      hno (1 / ((n : ℝ) + 1)) (by positivity)
    choose F_seq hF_seq using fun n : ℕ ↦
      exists_hasConformalMap_extLevelDomain hD₀ h0 (hr_ge1 n)
    obtain ⟨B, hB⟩ := isBounded_iff_forall_norm_le.mp
      (isBounded_extLevelDomain hD₀ (by linarith [show 1 ≤ R₀ from hR₀] : 1 ≤ R₀ + 1))
    have hb : TauCeti.IsLocallyBoundedOn F_seq (Metric.ball 0 1) :=
      TauCeti.isLocallyBoundedOn_of_forall_norm_le (C := B) fun n w hw ↦
        hB (F_seq n w) (subset_extLevelDomain_of_le hD₀ (hr_ge1 n) (hr_le n)
          ((hF_seq n).mapsTo hw))
    obtain ⟨σ, F_lim, hσ_mono, hF_diff, hF_conv⟩ :=
      TauCeti.montel isOpen_ball (fun n ↦ (hF_seq n).differentiableOn) hb
    have h0_ball : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := Metric.mem_ball_self one_pos
    have hF0 : F_lim 0 = 0 := by
      have hseq0 : (fun n : ℕ ↦ F_seq (σ n) 0) = fun _ ↦ (0 : ℂ) :=
        funext fun n ↦ (hF_seq (σ n)).apply_zero
      have hlim0 := hF_conv.tendsto_at h0_ball
      rw [hseq0] at hlim0
      exact tendsto_nhds_unique hlim0 tendsto_const_nhds
    have hderiv_lim :
        Tendsto (fun n : ℕ ↦ deriv (F_seq (σ n)) 0) atTop (𝓝 (deriv F_lim 0)) :=
      (hF_conv.deriv (Eventually.of_forall fun n ↦ (hF_seq (σ n)).differentiableOn)
        isOpen_ball).tendsto_at h0_ball
    have hnorm_deriv_lim :
        Tendsto (fun n : ℕ ↦ ‖deriv (F_seq (σ n)) 0‖) atTop (𝓝 ‖deriv F_lim 0‖) :=
      continuous_norm.continuousAt.tendsto.comp hderiv_lim
    have hnorm_ge : c R₀ + ε ≤ ‖deriv F_lim 0‖ := by
      refine ge_of_tendsto' hnorm_deriv_lim fun n ↦ ?_
      rw [← (hF_seq (σ n)).conformalRadius_eq_norm_deriv]
      exact hc_ge (σ n)
    have hcR₀_nn : 0 ≤ c R₀ := conformalRadius_nonneg 0 _
    have hderiv_pos : 0 < ‖deriv F_lim 0‖ := by linarith
    have hnc : ¬ ∃ v : ℂ, ∀ w ∈ Metric.ball (0 : ℂ) 1, F_lim w = v := by
      rintro ⟨v, hv⟩
      have hev : F_lim =ᶠ[𝓝 (0 : ℂ)] fun _ ↦ v :=
        Filter.eventually_of_mem (isOpen_ball.mem_nhds h0_ball) hv
      have hd0 : deriv F_lim 0 = 0 := by
        rw [hev.deriv_eq, deriv_const]
      rw [hd0, norm_zero] at hderiv_pos
      exact lt_irrefl 0 hderiv_pos
    have hF_inj : Set.InjOn F_lim (Metric.ball 0 1) :=
      (TauCeti.hurwitz_injOn isOpen_ball (convex_ball (0 : ℂ) 1).isPreconnected
        (Eventually.of_forall fun n ↦ (hF_seq (σ n)).differentiableOn) hF_conv
        (Frequently.of_forall fun n ↦ (hF_seq (σ n)).injOn)).resolve_right hnc
    have himg_cl : F_lim '' Metric.ball 0 1 ⊆ closure (extLevelDomain D₀ R₀) := by
      rintro _ ⟨w, hw, rfl⟩
      have hw_cl_S : ∀ S : ℝ, R₀ < S → F_lim w ∈ closure (extLevelDomain D₀ S) := by
        intro S hS
        have hS1 : 1 ≤ S := le_trans hR₀ hS.le
        obtain ⟨N₀, hN₀⟩ := exists_nat_gt (1 / (S - R₀))
        have hev_S : ∀ᶠ n : ℕ in atTop, F_seq (σ n) w ∈ closure (extLevelDomain D₀ S) := by
          filter_upwards [eventually_ge_atTop N₀] with n hn
          have hσ_ge : N₀ ≤ σ n := hn.trans (hσ_mono.id_le n)
          have hden_pos : (0 : ℝ) < (σ n : ℝ) + 1 := by positivity
          have hlt_inv : 1 / (S - R₀) < (σ n : ℝ) + 1 := by
            have hN_le : (N₀ : ℝ) ≤ (σ n : ℝ) := by exact_mod_cast hσ_ge
            linarith
          have hstep_le : 1 / ((σ n : ℝ) + 1) ≤ S - R₀ := by
            rw [div_le_iff₀ hden_pos]
            have hpos_SR : 0 < S - R₀ := sub_pos.mpr hS
            have h1 := (div_lt_iff₀ hpos_SR).mp hlt_inv
            linarith
          have hr_S : r_seq (σ n) ≤ S := by
            dsimp only [r_seq]
            linarith
          exact subset_closure (subset_extLevelDomain_of_le hD₀ (hr_ge1 (σ n)) hr_S
            ((hF_seq (σ n)).mapsTo hw))
        exact isClosed_closure.mem_of_tendsto (hF_conv.tendsto_at hw) hev_S
      by_contra hnot_cl
      have hC_R0 := isJordanCurve_extLevelCurve hD₀ hR₀
      obtain ⟨hΩ_eq0, hE_eq0⟩ := eq_jordanInside_extLevelCurve hD₀ hR₀
      have hcl_eq : closure (extLevelDomain D₀ R₀) = (extLevelExterior D₀ R₀)ᶜ := by
        rw [hΩ_eq0, hE_eq0, hC_R0.closure_jordanInside, TauCeti.jordanOutside_def, compl_compl]
      rw [hcl_eq, mem_compl_iff, not_not, mem_extLevelExterior_iff hD₀ hR₀] at hnot_cl
      let S : ℝ := (R₀ + ‖exteriorConformalMap D₀ (F_lim w)‖) / 2
      have hS_gt : R₀ < S := by
        dsimp only [S]
        linarith [hnot_cl.2]
      have hS1 : 1 ≤ S := le_trans hR₀ hS_gt.le
      have hC_S := isJordanCurve_extLevelCurve hD₀ hS1
      obtain ⟨hΩ_eqS, hE_eqS⟩ := eq_jordanInside_extLevelCurve hD₀ hS1
      have hcl_S : closure (extLevelDomain D₀ S) = (extLevelExterior D₀ S)ᶜ := by
        rw [hΩ_eqS, hE_eqS, hC_S.closure_jordanInside, TauCeti.jordanOutside_def, compl_compl]
      have hmem_S := hw_cl_S S hS_gt
      rw [hcl_S, mem_compl_iff] at hmem_S
      apply hmem_S
      rw [mem_extLevelExterior_iff hD₀ hS1]
      refine ⟨hnot_cl.1, ?_⟩
      dsimp only [S]
      linarith [hnot_cl.2]
    have himg_open : IsOpen (F_lim '' Metric.ball 0 1) :=
      TauCeti.isOpen_image_of_differentiableOn_of_injOn isOpen_ball hF_diff hF_inj
    have himg_sub : F_lim '' Metric.ball 0 1 ⊆ extLevelDomain D₀ R₀ := by
      have h_int : F_lim '' Metric.ball 0 1 ⊆ interior (closure (extLevelDomain D₀ R₀)) :=
        interior_maximal himg_cl himg_open
      have hC_R0 := isJordanCurve_extLevelCurve hD₀ hR₀
      have hΩ_eq0 := (eq_jordanInside_extLevelCurve hD₀ hR₀).1
      rw [hΩ_eq0, hC_R0.interior_closure_jordanInside] at h_int
      rwa [← hΩ_eq0] at h_int
    have hF_lim_conf : HasConformalMap F_lim (F_lim '' Metric.ball 0 1) 0 :=
      ⟨hF0, hF_diff, hF_inj.bijOn_image⟩
    obtain ⟨F₀, hF₀⟩ := exists_hasConformalMap_extLevelDomain hD₀ h0 hR₀
    have hle_cR₀ : ‖deriv F_lim 0‖ ≤ c R₀ := by
      rw [← hF_lim_conf.conformalRadius_eq_norm_deriv]
      exact conformalRadius_mono hF_lim_conf hF₀ himg_sub
    linarith
  have h_lower : ∃ δ_lo > 0, ∀ R ∈ Set.Ici (1 : ℝ), R₀ - δ_lo < R → c R₀ - ε < c R := by
    rcases eq_or_lt_of_le (show 1 ≤ R₀ from hR₀) with rfl | hR₀_gt1
    · refine ⟨1, one_pos, fun R hR _ ↦ ?_⟩
      have hle := hc_mono (le_rfl : (1 : ℝ) ∈ Set.Ici 1) hR hR
      linarith
    · obtain ⟨F₀, hF₀⟩ := exists_hasConformalMap_extLevelDomain hD₀ h0 hR₀
      have hcR₀_pos : 0 < c R₀ := hF₀.conformalRadius_pos
      let s : ℝ := max (1 / 2) (1 - ε / (2 * c R₀))
      have hs0 : 0 < s := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
      have hs1 : s < 1 := by
        dsimp only [s]
        refine max_lt (by norm_num) ?_
        have hpos_q : 0 < ε / (2 * c R₀) := by positivity
        linarith
      have hsc_gt : c R₀ - ε < s * c R₀ := by
        have hge : 1 - ε / (2 * c R₀) ≤ s := le_max_right _ _
        have hmul := mul_le_mul_of_nonneg_right hge hcR₀_pos.le
        have hsimp : (1 - ε / (2 * c R₀)) * c R₀ = c R₀ - ε / 2 := by
          field_simp [hcR₀_pos.ne']
        linarith
      let K_s : Set ℂ := F₀ '' Metric.closedBall 0 s
      have hcb_s : Metric.closedBall (0 : ℂ) s ⊆ Metric.ball 0 1 :=
        Metric.closedBall_subset_ball hs1
      have hK_s_cpt : IsCompact K_s :=
        (isCompact_closedBall (0 : ℂ) s).image_of_continuousOn
          (hF₀.differentiableOn.continuousOn.mono hcb_s)
      have hK_s_sub : K_s ⊆ extLevelDomain D₀ R₀ :=
        (image_mono hcb_s).trans hF₀.bijOn.image_eq.subset
      have hex_R₁ : ∃ R₁ : ℝ, 1 ≤ R₁ ∧ R₁ < R₀ ∧ K_s ⊆ extLevelDomain D₀ R₁ := by
        let K_ext : Set ℂ := K_s ∩ D₀ᶜ
        have hK_ext_cpt : IsCompact K_ext := hK_s_cpt.inter_right hD₀.isOpen.isClosed_compl
        rcases K_ext.eq_empty_or_nonempty with hemp | hne
        · refine ⟨1, le_rfl, hR₀_gt1, fun z hz ↦ ?_⟩
          rw [extLevelDomain_one hD₀]
          by_contra hzD
          have hmem : z ∈ K_ext := ⟨hz, hzD⟩
          rw [hemp] at hmem
          exact hmem
        · have hcont_norm : ContinuousOn (fun z : ℂ ↦ ‖exteriorConformalMap D₀ z‖) K_ext :=
            continuous_norm.comp_continuousOn
              ((exteriorConformalMap_continuousOn hD₀).mono inter_subset_right)
          obtain ⟨z_max, hz_max, hmax⟩ := hK_ext_cpt.exists_isMaxOn hne hcont_norm
          have hz_max_R₀ : z_max ∈ extLevelDomain D₀ R₀ := hK_s_sub hz_max.1
          rw [mem_extLevelDomain_iff hD₀ hR₀] at hz_max_R₀
          have hφ_lt_R₀ : ‖exteriorConformalMap D₀ z_max‖ < R₀ := by
            rcases hz_max_R₀ with hzD | ⟨_, hlt⟩
            · exact False.elim (hz_max.2 hzD)
            · exact hlt
          let R₁ : ℝ := max 1 ((‖exteriorConformalMap D₀ z_max‖ + R₀) / 2)
          refine ⟨R₁, le_max_left _ _, max_lt hR₀_gt1 (by linarith), fun z hz ↦ ?_⟩
          rw [mem_extLevelDomain_iff hD₀ (le_max_left _ _)]
          by_cases hzD : z ∈ D₀
          · exact Or.inl hzD
          · refine Or.inr ⟨hzD, ?_⟩
            have hle_m : ‖exteriorConformalMap D₀ z‖ ≤ ‖exteriorConformalMap D₀ z_max‖ :=
              hmax ⟨hz, hzD⟩
            have hlt_m : ‖exteriorConformalMap D₀ z_max‖ < R₁ :=
              lt_of_lt_of_le (by linarith) (le_max_right _ _)
            exact hle_m.trans_lt hlt_m
      obtain ⟨R₁, hR₁_ge1, hR₁_lt, hK_sub_R₁⟩ := hex_R₁
      let G_s : ℂ → ℂ := fun w ↦ F₀ ((s : ℂ) * w)
      have hs_ne : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs0.ne'
      have hmaps_s : Set.MapsTo (fun w : ℂ ↦ (s : ℂ) * w)
          (Metric.ball 0 1) (Metric.closedBall 0 s) := by
        intro w hw
        rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs0.le]
        exact (mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp hw) hs0).le.trans_eq (mul_one s)
      have hG_diff : DifferentiableOn ℂ G_s (Metric.ball 0 1) :=
        hF₀.differentiableOn.comp (differentiable_id.const_mul (s : ℂ)).differentiableOn
          (hmaps_s.mono_right hcb_s)
      have hG_inj : Set.InjOn G_s (Metric.ball 0 1) := by
        intro w₁ hw₁ w₂ hw₂ heq
        exact mul_left_cancel₀ hs_ne
          (hF₀.injOn (hcb_s (hmaps_s hw₁)) (hcb_s (hmaps_s hw₂)) heq)
      have hG_conf : HasConformalMap G_s (G_s '' Metric.ball 0 1) 0 :=
        ⟨by simp [G_s, hF₀.apply_zero], hG_diff, hG_inj.bijOn_image⟩
      have hG_deriv : deriv G_s 0 = deriv F₀ 0 * (s : ℂ) := by
        have h0_ball : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := Metric.mem_ball_self one_pos
        have hdF₀ : HasDerivAt F₀ (deriv F₀ 0) ((s : ℂ) * 0) := by
          simpa using
            (hF₀.differentiableOn.differentiableAt (isOpen_ball.mem_nhds h0_ball)).hasDerivAt
        have hd_mul : HasDerivAt (fun w : ℂ ↦ (s : ℂ) * w) (s : ℂ) 0 := by
          simpa using (hasDerivAt_id (0 : ℂ)).const_mul (s : ℂ)
        exact (hdF₀.comp 0 hd_mul).deriv
      have hG_rad : conformalRadius 0 (G_s '' Metric.ball 0 1) = s * c R₀ := by
        rw [hG_conf.conformalRadius_eq_norm_deriv, hG_deriv, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg hs0.le, ← hF₀.conformalRadius_eq_norm_deriv, mul_comm]
      have hG_sub_R₁ : G_s '' Metric.ball 0 1 ⊆ extLevelDomain D₀ R₁ := by
        rintro _ ⟨w, hw, rfl⟩
        exact hK_sub_R₁ ⟨(s : ℂ) * w, hmaps_s hw, rfl⟩
      obtain ⟨F₁, hF₁⟩ := exists_hasConformalMap_extLevelDomain hD₀ h0 hR₁_ge1
      have hsc_le_R₁ : s * c R₀ ≤ c R₁ := by
        rw [← hG_rad]
        exact conformalRadius_mono hG_conf hF₁ hG_sub_R₁
      refine ⟨R₀ - R₁, sub_pos.mpr hR₁_lt, fun R hR hgt ↦ ?_⟩
      have hR₁_le_R : R₁ ≤ R := by linarith
      have hcR₁_le : c R₁ ≤ c R := hc_mono hR₁_ge1 hR hR₁_le_R
      linarith
  obtain ⟨δ_hi, hδ_hi, h_hi⟩ := h_upper
  obtain ⟨δ_lo, hδ_lo, h_lo⟩ := h_lower
  refine ⟨min δ_hi δ_lo, lt_min hδ_hi hδ_lo, fun R hR hdist ↦ ?_⟩
  rw [Real.dist_eq, abs_lt] at hdist ⊢
  have hR_le_hi : R ≤ R₀ + δ_hi := by linarith [min_le_left δ_hi δ_lo]
  have hR_gt_lo : R₀ - δ_lo < R := by linarith [min_le_right δ_hi δ_lo]
  have hhi_mem : (1 : ℝ) ≤ R₀ + δ_hi := by linarith [show 1 ≤ R₀ from hR₀]
  have h1 : c R ≤ c (R₀ + δ_hi) := hc_mono hR hhi_mem hR_le_hi
  have h2 : c R₀ - ε < c R := h_lo R hR hR_gt_lo
  exact ⟨by linarith, by linarith⟩

private lemma exists_schlicht_image_eq_of_hasConformalMap {F : ℂ → ℂ} {D : Set ℂ}
    (hF : HasConformalMap F D 0) :
    ∃ g : ℂ → ℂ, IsSchlicht g ∧
      (fun z ↦ ((conformalRadius 0 D : ℝ) : ℂ) * g z) '' Metric.ball 0 1 = D := by
  set c : ℝ := conformalRadius 0 D
  have hc_pos : 0 < c := hF.conformalRadius_pos
  have hc_eq : c = ‖deriv F 0‖ := hF.conformalRadius_eq_norm_deriv
  have hc_ne : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc_pos.ne'
  let v : ℂ := (c : ℂ) / deriv F 0
  have hv_norm : ‖v‖ = 1 := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hc_pos.le, hc_eq,
      div_self (norm_ne_zero_iff.mpr hF.deriv_ne_zero)]
  have hv_ne : v ≠ 0 := fun h ↦ by simp [h] at hv_norm
  have hv_maps : Set.MapsTo (fun z : ℂ ↦ v * z) (Metric.ball 0 1) (Metric.ball 0 1) := by
    intro z hz
    rw [mem_ball_zero_iff, norm_mul, hv_norm, one_mul]
    exact mem_ball_zero_iff.mp hz
  let g : ℂ → ℂ := fun z ↦ (c : ℂ)⁻¹ * F (v * z)
  have hg_diff : DifferentiableOn ℂ g (Metric.ball 0 1) :=
    (hF.differentiableOn.comp (differentiable_id.const_mul v).differentiableOn
      hv_maps).const_mul _
  have hg_inj : Set.InjOn g (Metric.ball 0 1) := by
    intro z₁ hz₁ z₂ hz₂ heq
    have h1 : F (v * z₁) = F (v * z₂) := mul_left_cancel₀ (inv_ne_zero hc_ne) heq
    exact mul_left_cancel₀ hv_ne (hF.injOn (hv_maps hz₁) (hv_maps hz₂) h1)
  have hg0 : g 0 = 0 := by simp [g, hF.apply_zero]
  have h0_ball : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := Metric.mem_ball_self one_pos
  have hdg0 : deriv g 0 = 1 := by
    have hdF : HasDerivAt F (deriv F 0) (v * 0) := by
      simpa using (hF.differentiableOn.differentiableAt (isOpen_ball.mem_nhds h0_ball)).hasDerivAt
    have hdv : HasDerivAt (fun z : ℂ ↦ v * z) v 0 := by
      simpa using (hasDerivAt_id (0 : ℂ)).const_mul v
    have hdg : HasDerivAt g ((c : ℂ)⁻¹ * (deriv F 0 * v)) 0 :=
      (hdF.comp 0 hdv).const_mul (c : ℂ)⁻¹
    rw [hdg.deriv]
    dsimp only [v]
    field_simp [hc_ne, hF.deriv_ne_zero]
  refine ⟨g, isSchlicht_iff.mpr ⟨hg_diff, hg_inj, hg0, hdg0⟩, ?_⟩
  ext w
  constructor
  · rintro ⟨z, hz, rfl⟩
    dsimp only [g]
    rw [← mul_assoc, mul_inv_cancel₀ hc_ne, one_mul]
    exact hF.mapsTo (hv_maps hz)
  · intro hw
    obtain ⟨u, hu, rfl⟩ := hF.surjOn hw
    refine ⟨v⁻¹ * u, ?_, ?_⟩
    · rw [mem_ball_zero_iff, norm_mul, norm_inv, hv_norm, inv_one, one_mul]
      exact mem_ball_zero_iff.mp hu
    · dsimp only [g]
      rw [← mul_assoc v, mul_inv_cancel₀ hv_ne, one_mul, ← mul_assoc, mul_inv_cancel₀ hc_ne,
        one_mul]

end ExteriorLevelChain

/-- **Existence of an expanding normalized univalent subordination chain for a radial dilation:**
for every `f ∈ IsSchlicht` and `0 < ρ < 1`, there exists a family `g : ℝ → ℂ → ℂ` starting at
`g 0 = fun z ↦ ρ⁻¹ * f (ρ * z)` such that `IsSchlicht (g t)` for all `0 ≤ t` and
`e^{t₁} g(t₁)(B(0, 1)) ⊆ e^{t₂} g(t₂)(B(0, 1))` whenever `0 ≤ t₁ ≤ t₂`. -/
theorem exists_subordination_chain_radialDilation {f : ℂ → ℂ} (hf : IsSchlicht f)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    ∃ g : ℝ → ℂ → ℂ,
      g 0 = (fun z ↦ (ρ : ℂ)⁻¹ * f ((ρ : ℂ) * z)) ∧
      (∀ t : ℝ, 0 ≤ t → IsSchlicht (g t)) ∧
      (∀ ⦃t₁ t₂ : ℝ⦄, 0 ≤ t₁ → t₁ ≤ t₂ →
        (fun z ↦ Complex.exp (t₁ : ℂ) * g t₁ z) '' Metric.ball 0 1 ⊆
          (fun z ↦ Complex.exp (t₂ : ℂ) * g t₂ z) '' Metric.ball 0 1) := by
  let f_ρ : ℂ → ℂ := fun z ↦ (ρ : ℂ)⁻¹ * f ((ρ : ℂ) * z)
  have hfρ : IsSchlicht f_ρ := isSchlicht_radialDilation hf hρ0 hρ1
  let D₀ : Set ℂ := f_ρ '' Metric.ball 0 1
  have hD₀ : TauCeti.IsJordanDomain D₀ := isJordanDomain_image_radialDilation hf hρ0 hρ1
  have hfρ_conf : HasConformalMap f_ρ D₀ 0 :=
    ⟨hfρ.map_zero, hfρ.differentiableOn, hfρ.injOn.bijOn_image⟩
  have h0_D₀ : (0 : ℂ) ∈ D₀ := hfρ_conf.mem
  let c : ℝ → ℝ := fun R ↦ conformalRadius 0 (extLevelDomain D₀ R)
  have hc1 : c 1 = 1 := by
    dsimp only [c]
    rw [extLevelDomain_one hD₀, hfρ_conf.conformalRadius_eq_norm_deriv, hfρ.deriv_zero, norm_one]
  have hc_strict : StrictMonoOn c (Set.Ici 1) := by
    intro R₁ hR₁ R₂ hR₂ h₁₂
    obtain ⟨F₁, hF₁⟩ := exists_hasConformalMap_extLevelDomain hD₀ h0_D₀ hR₁
    obtain ⟨F₂, hF₂⟩ := exists_hasConformalMap_extLevelDomain hD₀ h0_D₀ hR₂
    exact conformalRadius_lt_of_ssubset hF₁ hF₂ (extLevelDomain_ssubset_of_lt hD₀ hR₁ h₁₂)
  have hc_cont : ContinuousOn c (Set.Ici 1) :=
    continuousOn_conformalRadius_extLevelDomain hD₀ h0_D₀
  have hc_coercive : ∀ Y : ℝ, ∃ R_hi : ℝ, 1 ≤ R_hi ∧ Y ≤ c R_hi := by
    intro Y
    let M : ℝ := max Y 1
    have hM_pos : 0 < M := lt_of_lt_of_le one_pos (le_max_right Y 1)
    have hK_cpt : IsCompact (Metric.closedBall (0 : ℂ) M ∩ D₀ᶜ) :=
      (isCompact_closedBall (0 : ℂ) M).inter_right hD₀.isOpen.isClosed_compl
    obtain ⟨B, hB⟩ := hK_cpt.exists_bound_of_continuousOn
      ((exteriorConformalMap_continuousOn hD₀).mono inter_subset_right)
    let R_hi : ℝ := max 1 (B + 1)
    have hR_hi1 : 1 ≤ R_hi := le_max_left _ _
    have hball_sub : Metric.ball (0 : ℂ) M ⊆ extLevelDomain D₀ R_hi := by
      intro z hz
      rw [mem_extLevelDomain_iff hD₀ hR_hi1]
      by_cases hzD : z ∈ D₀
      · exact Or.inl hzD
      · refine Or.inr ⟨hzD, ?_⟩
        have hle_B : ‖exteriorConformalMap D₀ z‖ ≤ B :=
          hB z ⟨ball_subset_closedBall hz, hzD⟩
        have hlt_R : B < R_hi := lt_of_lt_of_le (by linarith) (le_max_right 1 (B + 1))
        exact hle_B.trans_lt hlt_R
    obtain ⟨F_hi, hF_hi⟩ := exists_hasConformalMap_extLevelDomain hD₀ h0_D₀ hR_hi1
    have hM_le : M ≤ c R_hi := by
      rw [← conformalRadius_ball_zero hM_pos.le]
      exact conformalRadius_mono_of_hasConformalMap hF_hi hball_sub
    exact ⟨R_hi, hR_hi1, (le_max_left Y 1).trans hM_le⟩
  have hex_R : ∀ t : ℝ, 0 ≤ t → ∃ R : ℝ, 1 ≤ R ∧ c R = Real.exp t := by
    intro t ht
    obtain ⟨R_hi, hR_hi1, hY_le⟩ := hc_coercive (Real.exp t)
    have hmem_Icc : Real.exp t ∈ Set.Icc (c 1) (c R_hi) := by
      rw [hc1]
      exact ⟨Real.one_le_exp ht, hY_le⟩
    obtain ⟨R, hR_mem, hcR⟩ := intermediate_value_Icc hR_hi1
      (hc_cont.mono Icc_subset_Ici_self) hmem_Icc
    exact ⟨R, hR_mem.1, hcR⟩
  let R_of : ℝ → ℝ := fun t ↦
    if ht : 0 ≤ t then
      if t = 0 then 1 else Classical.choose (hex_R t ht)
    else 1
  have hR_of_zero : R_of 0 = 1 := by simp [R_of]
  have hR_of_spec : ∀ t : ℝ, 0 ≤ t → 1 ≤ R_of t ∧ c (R_of t) = Real.exp t := by
    intro t ht
    by_cases ht0 : t = 0
    · subst ht0
      simp [R_of, hc1]
    · simp only [R_of, ht, ht0, ↓reduceDIte, ↓reduceIte]
      exact Classical.choose_spec (hex_R t ht)
  let g_R : ℝ → ℂ → ℂ := fun R ↦
    if hR : 1 ≤ R then
      Classical.choose (exists_schlicht_image_eq_of_hasConformalMap
        (Classical.choose_spec (exists_hasConformalMap_extLevelDomain hD₀ h0_D₀ hR)))
    else f_ρ
  have hg_R_spec : ∀ R : ℝ, 1 ≤ R →
      IsSchlicht (g_R R) ∧
        (fun z ↦ ((c R : ℝ) : ℂ) * g_R R z) '' Metric.ball 0 1 = extLevelDomain D₀ R := by
    intro R hR
    simp only [g_R, hR, ↓reduceDIte]
    exact Classical.choose_spec (exists_schlicht_image_eq_of_hasConformalMap
      (Classical.choose_spec (exists_hasConformalMap_extLevelDomain hD₀ h0_D₀ hR)))
  let g : ℝ → ℂ → ℂ := fun t ↦ if t = 0 then f_ρ else g_R (R_of t)
  have hg_img : ∀ t : ℝ, 0 ≤ t →
      (fun z ↦ Complex.exp (t : ℂ) * g t z) '' Metric.ball 0 1 =
        extLevelDomain D₀ (R_of t) := by
    intro t ht
    by_cases ht0 : t = 0
    · subst ht0
      simp only [g, ↓reduceIte, Complex.ofReal_zero, Complex.exp_zero, one_mul, hR_of_zero,
        extLevelDomain_one hD₀]
      rfl
    · obtain ⟨hR_ge1, hcR_eq⟩ := hR_of_spec t ht
      simp only [g, ht0, ↓reduceIte]
      have hexp_c : Complex.exp (t : ℂ) = ((c (R_of t) : ℝ) : ℂ) := by
        rw [← Complex.ofReal_exp, hcR_eq]
      simp_rw [hexp_c]
      exact (hg_R_spec (R_of t) hR_ge1).2
  have hg0_eq : g 0 = (fun z ↦ (ρ : ℂ)⁻¹ * f ((ρ : ℂ) * z)) := by
    simp only [g, ↓reduceIte]
    rfl
  refine ⟨g, hg0_eq, fun t ht ↦ ?_, fun {t₁ t₂} ht₁ ht₁₂ ↦ ?_⟩
  · by_cases ht0 : t = 0
    · simp only [g, ht0, ↓reduceIte]
      exact hfρ
    · simp only [g, ht0, ↓reduceIte]
      exact (hg_R_spec (R_of t) (hR_of_spec t ht).1).1
  · have ht₂ : 0 ≤ t₂ := ht₁.trans ht₁₂
    obtain ⟨hR₁_ge1, hcR₁⟩ := hR_of_spec t₁ ht₁
    obtain ⟨hR₂_ge1, hcR₂⟩ := hR_of_spec t₂ ht₂
    have hR₁₂ : R_of t₁ ≤ R_of t₂ := by
      by_contra hgt
      push Not at hgt
      have hlt_c : c (R_of t₂) < c (R_of t₁) := hc_strict hR₂_ge1 hR₁_ge1 hgt
      have hle_exp : Real.exp t₁ ≤ Real.exp t₂ := Real.exp_le_exp.mpr ht₁₂
      linarith
    rw [hg_img t₁ ht₁, hg_img t₂ ht₂]
    exact subset_extLevelDomain_of_le hD₀ hR₁_ge1 hR₁₂

/-- **Milin's logarithmic coefficient inequality:** for every normalized univalent function
`f ∈ IsSchlicht` and every `r : ℕ`,
$\sum_{k=1}^r (r + 1 - k)(k |\gamma_k(f)|^2 - 1/k) \le 0$. -/
theorem milin_inequality_of_isSchlicht {f : ℂ → ℂ} (hf : IsSchlicht f) (r : ℕ) :
    ∑ k ∈ Finset.Icc 1 r,
      (((r + 1 - k : ℕ) : ℝ)) * ((k : ℝ) * ‖logCoeff f k‖ ^ 2 - 1 / (k : ℝ)) ≤ 0 := by
  let ρ_seq : ℕ → ℝ := fun n ↦ 1 - 1 / ((n : ℝ) + 2)
  have hρ_pos : ∀ n : ℕ, 0 < ρ_seq n := fun n ↦ by
    dsimp only [ρ_seq]
    have hlt : 1 / ((n : ℝ) + 2) < 1 := by
      rw [div_lt_one (by positivity)]
      linarith
    linarith
  have hρ_lt1 : ∀ n : ℕ, ρ_seq n < 1 := fun n ↦ by
    dsimp only [ρ_seq]
    have hpos : 0 < 1 / ((n : ℝ) + 2) := by positivity
    linarith
  have hρ_lim : Tendsto ρ_seq atTop (𝓝 1) := by
    have hinv : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)
        |>.congr fun n ↦ by
          dsimp only [Function.comp_apply]
          push_cast
          ring_nf
    simpa [ρ_seq] using tendsto_const_nhds.sub hinv
  have hseq_nonpos : ∀ n : ℕ,
      ∑ k ∈ Finset.Icc 1 r,
        (((r + 1 - k : ℕ) : ℝ)) *
          ((k : ℝ) * ((ρ_seq n) ^ (2 * k) * ‖logCoeff f k‖ ^ 2) - 1 / (k : ℝ)) ≤ 0 := by
    intro n
    obtain ⟨g, hg0, hg_sch, hg_chain⟩ :=
      exists_subordination_chain_radialDilation hf (hρ_pos n) (hρ_lt1 n)
    have hmilin := milin_inequality_of_subordination_chain g hg_sch hg_chain r
    rw [hg0] at hmilin
    refine le_trans (le_of_eq ?_) hmilin
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [logCoeff_radialDilation hf (hρ_pos n) (hρ_lt1 n) k, norm_mul, norm_pow,
      Complex.norm_real, Real.norm_of_nonneg (hρ_pos n).le, mul_pow, ← pow_mul,
      show k * 2 = 2 * k by omega]
  have hcont_sum :
      Continuous (fun x : ℝ ↦
        ∑ k ∈ Finset.Icc 1 r,
          (((r + 1 - k : ℕ) : ℝ)) *
            ((k : ℝ) * (x ^ (2 * k) * ‖logCoeff f k‖ ^ 2) - 1 / (k : ℝ))) :=
    continuous_finsetSum _ fun k _ ↦
      continuous_const.mul
        ((continuous_const.mul ((continuous_pow (2 * k)).mul continuous_const)).sub
          continuous_const)
  have hlim_sum := (hcont_sum.tendsto 1).comp hρ_lim
  have hval1 := le_of_tendsto' hlim_sum hseq_nonpos
  simpa only [one_pow, one_mul] using hval1

end Complex
