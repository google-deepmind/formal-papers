module

public import PaperLib.Analysis.LipschitzMaxwellRegularity.HalfSpaceReflection

import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Sobolev.Wkp.ChangeOfVariables
import TauCeti.Analysis.Sobolev.Wkp.Extension
import TauCeti.Analysis.Sobolev.Wkp.SmoothDensity
import TauCeti.Analysis.Sobolev.Wkp.SmoothMultiplication

/-!
# Global $C^3 \cap H^1_0$ Approximation in $W^{2,2}(\Omega)$ via Odd Reflection

This module proves `MeasureTheory.exists_contDiff_three_zero_frontier_wkp_two_approx`: on any
bounded open domain $\Omega \subseteq \mathbb{R}^3$ admitting uniform $C^3$ boundary graph charts
on $\partial \Omega$, every $W \in W^{2,2}(\Omega)$ with first-order part in $H^1_0(\Omega)$ is a
$W^{2,2}(\Omega)$-norm limit of functions $u_m \in C^3(\mathbb{R}^3)$ vanishing identically on
$\partial \Omega$.

## Proof strategy

1. Cover $\overline{\Omega}$ by $\Omega$ together with finitely many $C^3$ boundary chart
   cylinders and apply `exists_smooth_partition_of_unity_openCover`.
2. Interior pieces extend by zero to $\mathbb{R}^3$ and are approximated by whole-space
   mollifiers multiplied by an interior cutoff.
3. Boundary pieces are flattened via `TauCeti.Wkp.compL` for `chartUnflatten C`, extended by zero
   to $\mathbb{R}^3_+$ while preserving $H^1_0$, approximated by $C^\infty$ functions vanishing on
   $\{y_2 = 0\}$ via `exists_contDiff_zero_hyperplane_halfSpace_approx`, and pulled back along
   `chartFlatten C`.
-/

@[expose] public section

namespace MeasureTheory

open Filter Set TopologicalSpace
open scoped ContDiff Distributions ENNReal InnerProductSpace NNReal Topology

/-! ### $C^2$ chart diffeomorphisms as `TauCeti.Wkp.IsChangeOfVariables` -/

section ChartChangeOfVariables

private lemma lipschitzWith_fderiv_profile {M : ℝ} (hM : 0 ≤ M)
    (C : BoundaryGraphChart 3) (hcd : ContDiff ℝ 2 C.profile)
    (hbd : ∀ m ≤ 2, ∀ a : NsEuc2, ‖iteratedFDeriv ℝ m C.profile a‖ ≤ M) :
    LipschitzWith ⟨M, hM⟩ (fderiv ℝ C.profile) := by
  have hdiff1 : Differentiable ℝ (fderiv ℝ C.profile) :=
    (hcd.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero
  refine lipschitzWith_of_nnNorm_fderiv_le hdiff1 fun a ↦ ?_
  change ‖fderiv ℝ (fderiv ℝ C.profile) a‖ ≤ M
  rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
  exact hbd 2 le_rfl a

private lemma isChangeOfVariables_chartUnflatten {M : ℝ} (hM : 0 ≤ M)
    (C : BoundaryGraphChart 3) (hcd : ContDiff ℝ 2 C.profile)
    (hbd : ∀ m ≤ 2, ∀ a : NsEuc2, ‖iteratedFDeriv ℝ m C.profile a‖ ≤ M)
    {U V : Opens Euclid3} (hmaps : MapsTo (chartUnflatten C) U V) :
    TauCeti.Wkp.IsChangeOfVariables 2 U V (chartUnflatten C) (1 + M) 1 := by
  have hdiff : Differentiable ℝ C.profile := hcd.differentiable (by norm_num)
  have hgrad : ∀ a : NsEuc2, ‖fderiv ℝ C.profile a‖ ≤ M := fun a ↦ by
    simpa [norm_iteratedFDeriv_one] using hbd 1 (by omega) a
  have hlip := lipschitzWith_fderiv_profile hM C hcd hbd
  refine
    { contDiffOn := (contDiff_chartUnflatten C hcd).contDiffOn
      differentiableOn :=
        ((contDiff_chartUnflatten C hcd).differentiable (by norm_num)).differentiableOn
      injOn := (chartUnflatten_injective C).injOn
      mapsTo := hmaps
      norm_iteratedFDeriv_le := fun i hi1 hi2 x _ ↦ ?_
      pos := one_pos
      le_abs_det := fun x _ ↦ (abs_det_fderiv_chartUnflatten C hdiff x).ge }
  have hi : i = 1 ∨ i = 2 := by omega
  rcases hi with rfl | rfl
  · rw [norm_iteratedFDeriv_one]
    exact norm_fderiv_chartUnflatten_le C hdiff hgrad x
  · rw [← norm_iteratedFDeriv_fderiv (n := 1), norm_iteratedFDeriv_one]
    exact (norm_fderiv_le_of_lipschitz ℝ (lipschitzWith_fderiv_chartUnflatten C hdiff hlip)).trans
      (show M ≤ 1 + M by linarith)

private lemma isChangeOfVariables_chartFlatten {M : ℝ} (hM : 0 ≤ M)
    (C : BoundaryGraphChart 3) (hcd : ContDiff ℝ 2 C.profile)
    (hbd : ∀ m ≤ 2, ∀ a : NsEuc2, ‖iteratedFDeriv ℝ m C.profile a‖ ≤ M)
    {U V : Opens Euclid3} (hmaps : MapsTo (chartFlatten C) U V) :
    TauCeti.Wkp.IsChangeOfVariables 2 U V (chartFlatten C) (1 + M) 1 := by
  have hdiff : Differentiable ℝ C.profile := hcd.differentiable (by norm_num)
  have hgrad : ∀ a : NsEuc2, ‖fderiv ℝ C.profile a‖ ≤ M := fun a ↦ by
    simpa [norm_iteratedFDeriv_one] using hbd 1 (by omega) a
  have hlip := lipschitzWith_fderiv_profile hM C hcd hbd
  refine
    { contDiffOn := (contDiff_chartFlatten C hcd).contDiffOn
      differentiableOn :=
        ((contDiff_chartFlatten C hcd).differentiable (by norm_num)).differentiableOn
      injOn := (chartFlatten_injective C).injOn
      mapsTo := hmaps
      norm_iteratedFDeriv_le := fun i hi1 hi2 x _ ↦ ?_
      pos := one_pos
      le_abs_det := fun x _ ↦ (abs_det_fderiv_chartFlatten C hdiff x).ge }
  have hi : i = 1 ∨ i = 2 := by omega
  rcases hi with rfl | rfl
  · rw [norm_iteratedFDeriv_one]
    exact norm_fderiv_chartFlatten_le C hdiff hgrad x
  · rw [← norm_iteratedFDeriv_fderiv (n := 1), norm_iteratedFDeriv_one]
    exact (norm_fderiv_le_of_lipschitz ℝ (lipschitzWith_fderiv_chartFlatten C hdiff hlip)).trans
      (show M ≤ 1 + M by linarith)

private lemma norm_lp_indicator_eq {E : Type*} [NormedAddCommGroup E]
    {U V : Opens Euclid3} (hUV : U ≤ V)
    (f : Lp E 2 (volume.restrict (U : Set Euclid3)))
    (g : Lp E 2 (volume.restrict (V : Set Euclid3)))
    (hfg : (g : Euclid3 → E) =ᵐ[volume.restrict (V : Set Euclid3)]
      (U : Set Euclid3).indicator f) :
    ‖g‖ = ‖f‖ := by
  have hUm : MeasurableSet (U : Set Euclid3) := U.isOpen.measurableSet
  rw [Lp.norm_def, Lp.norm_def]
  congr 1
  rw [eLpNorm_congr_ae hfg, eLpNorm_indicator_eq_eLpNorm_restrict hUm.nullMeasurableSet,
    Measure.restrict_restrict hUm, Set.inter_eq_left.2 (SetLike.coe_subset_coe.2 hUV)]

/-- Norm bound for a `W^{2,2}` extension by zero across an artificial boundary. -/
private lemma norm_wkp_two_le_of_indicator_isClosed {U V : Opens Euclid3} (hUV : U ≤ V)
    {K : Set Euclid3} (hK : IsClosed K) (hKV : (V : Set Euclid3) ∩ K ⊆ U)
    {w_loc : TauCeti.Wkp volume U 2 2} {w_big : TauCeti.Wkp volume V 2 2}
    (h0 : ∀ᵐ x ∂volume.restrict (U : Set Euclid3),
      x ∉ K → TauCeti.Wkp.value 2 w_loc x = 0)
    (hext : (TauCeti.Wkp.value 2 w_big : Euclid3 → ℝ) =ᵐ[volume.restrict (V : Set Euclid3)]
      (U : Set Euclid3).indicator (TauCeti.Wkp.value 2 w_loc)) :
    ‖w_big‖ ≤ 3 * ‖w_loc‖ := by
  have hval_eq : ‖TauCeti.Wkp.value 2 w_big‖ = ‖TauCeti.Wkp.value 2 w_loc‖ :=
    norm_lp_indicator_eq hUV _ _ hext
  have hlow0 : ∀ᵐ x ∂volume.restrict (U : Set Euclid3),
      x ∉ K → TauCeti.Wkp.value 1 (TauCeti.Wkp.lowerOrder 1 w_loc) x = 0 := by
    simpa only [← TauCeti.Wkp.value_succ 1 w_loc] using h0
  have hlow_ext : (TauCeti.Wkp.value 1 (TauCeti.Wkp.lowerOrder 1 w_big) : Euclid3 → ℝ) =ᵐ[
      volume.restrict (V : Set Euclid3)]
      (U : Set Euclid3).indicator (TauCeti.Wkp.value 1 (TauCeti.Wkp.lowerOrder 1 w_loc)) := by
    simpa only [← TauCeti.Wkp.value_succ 1 w_big, ← TauCeti.Wkp.value_succ 1 w_loc] using hext
  have hgrad_ae := TauCeti.Wkp.iteratedGradient_ae_eq_indicator_of_isClosed hK hKV 0 hlow0 hlow_ext
  have hhess_ae := TauCeti.Wkp.iteratedGradient_ae_eq_indicator_of_isClosed hK hKV 1 h0 hext
  have hgrad_eq : ‖TauCeti.Wkp.iteratedGradient 0 (TauCeti.Wkp.lowerOrder 1 w_big)‖ =
      ‖TauCeti.Wkp.iteratedGradient 0 (TauCeti.Wkp.lowerOrder 1 w_loc)‖ :=
    norm_lp_indicator_eq hUV _ _ hgrad_ae
  have hhess_eq : ‖TauCeti.Wkp.iteratedGradient 1 w_big‖ =
      ‖TauCeti.Wkp.iteratedGradient 1 w_loc‖ :=
    norm_lp_indicator_eq hUV _ _ hhess_ae
  have h1 := TauCeti.Wkp.norm_le_norm_lowerOrder_add_norm_iteratedGradient 1 w_big
  have h2 := TauCeti.Wkp.norm_le_norm_lowerOrder_add_norm_iteratedGradient 0
    (TauCeti.Wkp.lowerOrder 1 w_big)
  have h0_val : ‖TauCeti.Wkp.lowerOrder 0 (TauCeti.Wkp.lowerOrder 1 w_big)‖ =
      ‖TauCeti.Wkp.value 2 w_big‖ := by
    rw [TauCeti.Wkp.lowerOrder_zero, ← TauCeti.Wkp.value_one, ← TauCeti.Wkp.value_succ 1]
  have hn1 : ‖TauCeti.Wkp.value 2 w_loc‖ ≤ ‖w_loc‖ := TauCeti.Wkp.norm_value_le 2 w_loc
  have hn2 :
      ‖TauCeti.Wkp.iteratedGradient 0 (TauCeti.Wkp.lowerOrder 1 w_loc)‖ ≤ ‖w_loc‖ :=
    (TauCeti.Wkp.norm_iteratedGradient_le 0 _).trans (TauCeti.Wkp.norm_lowerOrder_le 1 w_loc)
  have hn3 : ‖TauCeti.Wkp.iteratedGradient 1 w_loc‖ ≤ ‖w_loc‖ :=
    TauCeti.Wkp.norm_iteratedGradient_le 1 w_loc
  linarith

end ChartChangeOfVariables

/-! ### Global $C^3 \cap H^1_0$ approximation in $W^{2,2}(\Omega)$ -/

section GlobalBoundaryApprox

private lemma approx_interior_piece {Ω : Set Euclid3} (hΩ : IsOpen Ω)
    (hbdd : Bornology.IsBounded Ω) {θ : Euclid3 → ℝ} (hθ_cd : ContDiff ℝ ∞ θ)
    (hθ_supp : HasCompactSupport θ) (hθ_sub : tsupport θ ⊆ Ω)
    (W : TauCeti.Wkp volume ⟨Ω, hΩ⟩ 2 2) :
    let Ωo : Opens Euclid3 := ⟨Ω, hΩ⟩
    let W_θ : TauCeti.Wkp volume Ωo 2 2 :=
      TauCeti.Wkp.contDiffOnSMulL uniqueDiffOn_univ hbdd.isCompact_closure (subset_univ _) 2
        hθ_cd.contDiffOn W
    ∃ (u : ℕ → Euclid3 → ℝ) (Wm : ℕ → TauCeti.Wkp volume Ωo 2 2),
      (∀ m, ContDiff ℝ 3 (u m)) ∧
      (∀ m, ∀ z ∈ frontier Ω, u m z = 0) ∧
      (∀ m, (TauCeti.Wkp.value 2 (Wm m) : Euclid3 → ℝ) =ᵐ[volume.restrict Ω] u m) ∧
      Tendsto Wm atTop (𝓝 W_θ) := by
  intro Ωo W_θ
  let K : Set Euclid3 := tsupport θ
  have hK_cpt : IsCompact K := hθ_supp.isCompact
  obtain ⟨η, hη_cd, -, hη_one, -, hη_sub⟩ := hK_cpt.exists_contDiff_cutoff hΩ hθ_sub
  have hWθ_zero : ∀ᵐ x ∂volume.restrict (Ωo : Set Euclid3),
      x ∉ K → TauCeti.Wkp.value 2 W_θ x = 0 := by
    filter_upwards [TauCeti.Wkp.value_contDiffOnSMulL_ae uniqueDiffOn_univ hbdd.isCompact_closure
      (subset_univ _) 2 hθ_cd.contDiffOn W] with x hx hxK
    rw [hx, image_eq_zero_of_notMem_tsupport hxK, zero_mul]
  obtain ⟨W_ext, hW_ext⟩ := TauCeti.Wkp.exists_value_ae_eq_indicator_of_isClosed (V := ⊤)
    hK_cpt.isClosed (by simpa [Ωo] using hθ_sub) 2 W_θ hWθ_zero
  obtain ⟨v, f, hf_cd, hf_ae, -, hv_tend⟩ :=
    TauCeti.Wkp.exists_contDiff_approximation_norm_le (mu := volume) (p := 2) (by simp) 2 W_ext
  let mulη : TauCeti.Wkp volume Ωo 2 2 →L[ℝ] TauCeti.Wkp volume Ωo 2 2 :=
    TauCeti.Wkp.contDiffOnSMulL uniqueDiffOn_univ hbdd.isCompact_closure (subset_univ _) 2
      hη_cd.contDiffOn
  let Wm : ℕ → TauCeti.Wkp volume Ωo 2 2 :=
    fun m ↦ mulη (TauCeti.Wkp.restrictL le_top 2 (v m))
  let u : ℕ → Euclid3 → ℝ := fun m x ↦ η x * f m x
  refine ⟨u, Wm, ?_, ?_, ?_, ?_⟩
  · intro m
    exact (hη_cd.of_le (by simp)).mul ((hf_cd m).of_le (by simp))
  · intro m z hz
    have hnot : z ∉ tsupport η := fun hm ↦ by
      have hzΩ : z ∈ Ω := hη_sub hm
      exact hz.2 (hΩ.interior_eq.symm ▸ hzΩ)
    simp [u, image_eq_zero_of_notMem_tsupport hnot]
  · intro m
    have hf_ae' : (TauCeti.Wkp.value 2 (v m) : Euclid3 → ℝ) =ᵐ[volume] f m := by
      simpa only [Opens.coe_top, Measure.restrict_univ] using hf_ae m
    filter_upwards [TauCeti.Wkp.value_contDiffOnSMulL_ae (Omega := Ωo) uniqueDiffOn_univ
        hbdd.isCompact_closure (subset_univ _) 2 hη_cd.contDiffOn
        (TauCeti.Wkp.restrictL le_top 2 (v m)),
      TauCeti.Wkp.value_restrictL_ae (Omega := ⊤) (U := Ωo) le_top 2 (v m),
      ae_restrict_of_ae hf_ae'] with x h1 h2 h3
    rw [h1, h2, h3]
  · have hlim_eq : mulη (TauCeti.Wkp.restrictL le_top 2 W_ext) = W_θ := by
      have hW_ext' : (TauCeti.Wkp.value 2 W_ext : Euclid3 → ℝ) =ᵐ[volume]
          (Ωo : Set Euclid3).indicator (TauCeti.Wkp.value 2 W_θ) := by
        simpa only [Opens.coe_top, Measure.restrict_univ] using hW_ext
      refine TauCeti.Wkp.ext 2 (Lp.ext ?_)
      filter_upwards [TauCeti.Wkp.value_contDiffOnSMulL_ae (Omega := Ωo) uniqueDiffOn_univ
          hbdd.isCompact_closure (subset_univ _) 2 hη_cd.contDiffOn
          (TauCeti.Wkp.restrictL le_top 2 W_ext),
        TauCeti.Wkp.value_restrictL_ae (Omega := ⊤) (U := Ωo) le_top 2 W_ext,
        ae_restrict_of_ae hW_ext', hWθ_zero, ae_restrict_mem hΩ.measurableSet]
        with x h1 h2 h3 h4 hxΩ
      rw [h1, h2, h3, Set.indicator_of_mem hxΩ]
      by_cases hxK : x ∈ K
      · have hη1 : η x = 1 := interior_subset (hη_one hxK)
        rw [hη1, one_mul]
      · rw [h4 hxK, mul_zero]
    rw [← hlim_eq]
    have hcomp : Continuous (fun w : TauCeti.Wkp volume (⊤ : Opens Euclid3) 2 2 ↦
        mulη (TauCeti.Wkp.restrictL le_top 2 w)) :=
      mulη.continuous.comp (TauCeti.Wkp.restrictL le_top 2).continuous
    exact (hcomp.tendsto W_ext).comp hv_tend

private lemma wkp_lowerOrder_restrict_smul_mem_w1p0 {Ω : Set Euclid3} (hΩ : IsOpen Ω)
    (hbdd : Bornology.IsBounded Ω) {UΩ : Opens Euclid3} (hUΩ_le : UΩ ≤ ⟨Ω, hΩ⟩)
    {θ : Euclid3 → ℝ} (hθ_cd : ContDiff ℝ ∞ θ)
    (hθ_sub : ∀ x ∈ Ω, x ∈ tsupport θ → x ∈ (UΩ : Set Euclid3))
    (W : TauCeti.Wkp volume ⟨Ω, hΩ⟩ 2 2)
    (hW0 : TauCeti.Wkp.lowerOrder 1 W ∈ TauCeti.w1p0Submodule volume ⟨Ω, hΩ⟩ 2) :
    let Ωo : Opens Euclid3 := ⟨Ω, hΩ⟩
    let W_θ : TauCeti.Wkp volume Ωo 2 2 :=
      TauCeti.Wkp.contDiffOnSMulL uniqueDiffOn_univ hbdd.isCompact_closure (subset_univ _) 2
        hθ_cd.contDiffOn W
    TauCeti.Wkp.lowerOrder 1 (TauCeti.Wkp.restrictL hUΩ_le 2 W_θ) ∈
      TauCeti.w1p0Submodule volume UΩ 2 := by
  intro Ωo W_θ
  let W_loc : TauCeti.Wkp volume UΩ 2 2 := TauCeti.Wkp.restrictL hUΩ_le 2 W_θ
  have hval_loc : (TauCeti.Wkp.value 2 W_loc : Euclid3 → ℝ) =ᵐ[
      volume.restrict (UΩ : Set Euclid3)] fun x ↦ θ x * TauCeti.Wkp.value 2 W x :=
    (TauCeti.Wkp.value_restrictL_ae hUΩ_le 2 W_θ).trans
      (ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.2 hUΩ_le)
        (TauCeti.Wkp.value_contDiffOnSMulL_ae (Omega := Ωo) uniqueDiffOn_univ hbdd.isCompact_closure
          (subset_univ _) 2 hθ_cd.contDiffOn W))
  let L1 : TauCeti.W1p volume Ωo 2 →L[ℝ] TauCeti.W1p volume UΩ 2 :=
    (TauCeti.W1p.restrictL hUΩ_le).comp
      (TauCeti.Wkp.contDiffOnSMulL uniqueDiffOn_univ hbdd.isCompact_closure (subset_univ _) 1
        hθ_cd.contDiffOn)
  have hEq : TauCeti.Wkp.lowerOrder 1 W_loc = L1 (TauCeti.Wkp.lowerOrder 1 W) := by
    refine TauCeti.W1p.ext_value (Lp.ext ?_)
    have h1 : (TauCeti.W1p.value (TauCeti.Wkp.lowerOrder 1 W_loc) : Euclid3 → ℝ) =ᵐ[
        volume.restrict (UΩ : Set Euclid3)] fun x ↦ θ x * TauCeti.Wkp.value 2 W x := by
      rw [← TauCeti.Wkp.value_one, ← TauCeti.Wkp.value_succ 1 W_loc]
      exact hval_loc
    have h2 : (TauCeti.W1p.value (L1 (TauCeti.Wkp.lowerOrder 1 W)) : Euclid3 → ℝ) =ᵐ[
        volume.restrict (UΩ : Set Euclid3)] fun x ↦ θ x * TauCeti.Wkp.value 2 W x := by
      refine (TauCeti.W1p.value_restrictL_ae hUΩ_le _).trans ?_
      have h3 := TauCeti.Wkp.value_contDiffOnSMulL_ae (Omega := Ωo) uniqueDiffOn_univ
        hbdd.isCompact_closure (subset_univ _) 1 hθ_cd.contDiffOn (TauCeti.Wkp.lowerOrder 1 W)
      rw [TauCeti.Wkp.value_one, ← TauCeti.Wkp.value_succ 1 W] at h3
      exact ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.2 hUΩ_le) h3
    exact h1.trans h2.symm
  rw [hEq]
  refine TauCeti.w1p0Submodule_subset_of_isClosed
    ((TauCeti.w1p0Submodule volume UΩ 2).isClosed.preimage L1.continuous) (fun φ ↦ ?_) hW0
  have hts : tsupport (fun x ↦ θ x * (φ : Euclid3 → ℝ) x) ⊆ (UΩ : Set Euclid3) :=
    fun x hx ↦ hθ_sub x ((tsupport_mul_subset_right.trans φ.tsupport_subset) hx)
      (tsupport_mul_subset_left hx)
  let ψ : 𝓓(UΩ, ℝ) :=
    ⟨fun x ↦ θ x * φ x, hθ_cd.mul φ.contDiff, φ.hasCompactSupport.mul_left, hts⟩
  have hLφ : L1 (TauCeti.W1p.ofTestFunctionₗ volume Ωo 2 φ) =
      TauCeti.W1p.ofTestFunctionₗ volume UΩ 2 ψ := by
    refine TauCeti.W1p.ext_value (Lp.ext ?_)
    let uφ : TauCeti.Wkp volume Ωo 2 1 := TauCeti.W1p.ofTestFunctionₗ volume Ωo 2 φ
    have h1_smul := TauCeti.Wkp.value_contDiffOnSMulL_ae (Omega := Ωo) uniqueDiffOn_univ
      hbdd.isCompact_closure (subset_univ _) 1 hθ_cd.contDiffOn uφ
    rw [TauCeti.Wkp.value_one, TauCeti.Wkp.value_one] at h1_smul
    have h1 := (TauCeti.W1p.value_restrictL_ae hUΩ_le _).trans
      (ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.2 hUΩ_le) h1_smul)
    have hL1_app : L1 (TauCeti.W1p.ofTestFunctionₗ volume Ωo 2 φ) =
        TauCeti.W1p.restrictL hUΩ_le (TauCeti.Wkp.contDiffOnSMulL (Omega := Ωo) uniqueDiffOn_univ
          hbdd.isCompact_closure (subset_univ _) 1 hθ_cd.contDiffOn uφ) := rfl
    rw [hL1_app]
    filter_upwards [h1, ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.2 hUΩ_le)
        (TauCeti.W1p.value_ofTestFunctionₗ_ae (mu := volume) (p := 2) φ),
      TauCeti.W1p.value_ofTestFunctionₗ_ae (mu := volume) (p := 2) ψ] with x hx1 hx2 hx3
    rw [hx1, hx2, hx3]; rfl
  change L1 (TauCeti.W1p.ofTestFunctionₗ volume Ωo 2 φ) ∈ TauCeti.w1p0Submodule volume UΩ 2
  rw [hLφ]
  exact TauCeti.W1p.ofTestFunctionₗ_mem_w1p0Submodule ψ

private lemma approx_boundary_piece {Ω : Set Euclid3} (hΩ : IsOpen Ω)
    (hbdd : Bornology.IsBounded Ω) {r₀ M : ℝ} (hM : 0 < M)
    (C : BoundaryGraphChart 3) (h0 : C.profile 0 = 0) (hC_cd : ContDiff ℝ 3 C.profile)
    (hC_bd : ∀ m ≤ 2, ∀ a : NsEuc2, ‖iteratedFDeriv ℝ m C.profile a‖ ≤ M)
    (hmatch : C.MatchesCylinder r₀ M Ω)
    {θ : Euclid3 → ℝ} (hθ_cd : ContDiff ℝ ∞ θ) (hθ_supp : HasCompactSupport θ)
    (hθ_sub : tsupport θ ⊆ chartUnflatten C '' flatCylinder r₀)
    (W : TauCeti.Wkp volume ⟨Ω, hΩ⟩ 2 2)
    (hW0 : TauCeti.Wkp.lowerOrder 1 W ∈ TauCeti.w1p0Submodule volume ⟨Ω, hΩ⟩ 2) :
    let Ωo : Opens Euclid3 := ⟨Ω, hΩ⟩
    let W_θ : TauCeti.Wkp volume Ωo 2 2 :=
      TauCeti.Wkp.contDiffOnSMulL uniqueDiffOn_univ hbdd.isCompact_closure (subset_univ _) 2
        hθ_cd.contDiffOn W
    ∃ (u : ℕ → Euclid3 → ℝ) (Wm : ℕ → TauCeti.Wkp volume Ωo 2 2),
      (∀ m, ContDiff ℝ 3 (u m)) ∧
      (∀ m, ∀ z ∈ frontier Ω, u m z = 0) ∧
      (∀ m, (TauCeti.Wkp.value 2 (Wm m) : Euclid3 → ℝ) =ᵐ[volume.restrict Ω] u m) ∧
      Tendsto Wm atTop (𝓝 W_θ) := by
  intro Ωo W_θ
  have hC_cd2 : ContDiff ℝ 2 C.profile := hC_cd.of_le (by norm_num)
  have hC_diff : Differentiable ℝ C.profile := hC_cd.differentiable (by norm_num)
  have hlip : ∀ a b : NsEuc2, |C.profile a - C.profile b| ≤ M * ‖a - b‖ := by
    have hL : LipschitzWith ⟨M, hM.le⟩ C.profile :=
      lipschitzWith_of_nnNorm_fderiv_le hC_diff fun a ↦ by
        change ‖fderiv ℝ C.profile a‖ ≤ M
        simpa [norm_iteratedFDeriv_one] using hC_bd 1 (by omega) a
    intro a b
    have h := hL.dist_le_mul a b
    rw [Real.dist_eq, dist_eq_norm] at h
    exact h
  have hU_eq : chartUnflatten C '' flatCylinder r₀ = chartFlatten C ⁻¹' flatCylinder r₀ := by
    ext x; constructor
    · rintro ⟨y, hy, rfl⟩; simpa [mem_preimage] using hy
    · intro hx; exact ⟨chartFlatten C x, hx, chartUnflatten_chartFlatten C x⟩
  have hU_open : IsOpen (chartUnflatten C '' flatCylinder r₀) := by
    rw [hU_eq]
    exact (isOpen_flatCylinder r₀).preimage (contDiff_chartFlatten C hC_cd).continuous
  let Uo : Opens Euclid3 := ⟨chartUnflatten C '' flatCylinder r₀, hU_open⟩
  let UΩ : Opens Euclid3 := ⟨Ω ∩ (Uo : Set Euclid3), hΩ.inter Uo.isOpen⟩
  let flatHalf : Opens Euclid3 :=
    ⟨(halfSpacePos : Set Euclid3) ∩ flatCylinder r₀,
      halfSpacePos.isOpen.inter (isOpen_flatCylinder r₀)⟩
  have hfh_le : flatHalf ≤ halfSpacePos := inter_subset_left
  have hmaps_unflat : MapsTo (chartUnflatten C) flatHalf UΩ := by
    rintro y ⟨hy2, hyc⟩
    refine ⟨(chartUnflatten_mem_iff_of_matchesCylinder C hM.le h0 hlip hmatch hyc).1.2 hy2,
      ⟨y, hyc, rfl⟩⟩
  have hmaps_flat : MapsTo (chartFlatten C) UΩ flatHalf := by
    rintro x ⟨hxΩ, ⟨y, hyc, rfl⟩⟩
    rw [chartFlatten_chartUnflatten]
    exact ⟨(chartUnflatten_mem_iff_of_matchesCylinder C hM.le h0 hlip hmatch hyc).1.1 hxΩ, hyc⟩
  have hUnflat_cov := isChangeOfVariables_chartUnflatten hM.le C hC_cd2 hC_bd hmaps_unflat
  have hFlat_cov := isChangeOfVariables_chartFlatten hM.le C hC_cd2 hC_bd hmaps_flat
  let K : Set Euclid3 := tsupport θ
  have hK_cpt : IsCompact K := hθ_supp.isCompact
  obtain ⟨η, hη_cd, -, hη_one, -, hη_sub⟩ :=
    hK_cpt.exists_contDiff_cutoff Uo.isOpen hθ_sub
  let K_flat : Set Euclid3 := chartFlatten C '' K
  have hKflat_cpt : IsCompact K_flat :=
    hK_cpt.image (contDiff_chartFlatten C hC_cd).continuous
  have hKflat_sub : K_flat ⊆ flatCylinder r₀ := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨y, hy, rfl⟩ := hθ_sub hx
    simpa [chartFlatten_chartUnflatten] using hy
  -- Step 1: Restrict `W_θ` to `UΩ`, flatten to `flatHalf`, and extend by zero to `halfSpacePos`.
  have hUΩ_le : UΩ ≤ Ωo := inter_subset_left
  let W_loc : TauCeti.Wkp volume UΩ 2 2 := TauCeti.Wkp.restrictL hUΩ_le 2 W_θ
  let W_flat : TauCeti.Wkp volume flatHalf 2 2 := TauCeti.Wkp.compL hUnflat_cov W_loc
  have hval_loc : (TauCeti.Wkp.value 2 W_loc : Euclid3 → ℝ) =ᵐ[
      volume.restrict (UΩ : Set Euclid3)] fun x ↦ θ x * TauCeti.Wkp.value 2 W x :=
    (TauCeti.Wkp.value_restrictL_ae hUΩ_le 2 W_θ).trans
      (ae_restrict_of_ae_restrict_of_subset inter_subset_left
        (TauCeti.Wkp.value_contDiffOnSMulL_ae (Omega := Ωo) uniqueDiffOn_univ hbdd.isCompact_closure
          (subset_univ _) 2 hθ_cd.contDiffOn W))
  have hWflat_zero : ∀ᵐ y ∂volume.restrict (flatHalf : Set Euclid3),
      y ∉ K_flat → TauCeti.Wkp.value 2 W_flat y = 0 := by
    filter_upwards [TauCeti.Wkp.value_compL_ae hUnflat_cov W_loc,
      hUnflat_cov.ae_comp hval_loc] with y h1 h2 hyK
    rw [h1, h2]
    have hnot : chartUnflatten C y ∉ K := fun hm ↦
      hyK ⟨chartUnflatten C y, hm, chartFlatten_chartUnflatten C y⟩
    rw [image_eq_zero_of_notMem_tsupport hnot, zero_mul]
  obtain ⟨W_half, hW_half⟩ := TauCeti.Wkp.exists_value_ae_eq_indicator_of_isClosed
    (Omega := flatHalf) (V := halfSpacePos) hKflat_cpt.isClosed
    (fun y ⟨hy1, hy2⟩ ↦ ⟨hy1, hKflat_sub hy2⟩) 2 W_flat hWflat_zero
  -- Step 2: Verify `lowerOrder 1 W_half ∈ w1p0Submodule volume halfSpacePos 2`.
  have hWloc_zero : TauCeti.Wkp.lowerOrder 1 W_loc ∈ TauCeti.w1p0Submodule volume UΩ 2 :=
    wkp_lowerOrder_restrict_smul_mem_w1p0 hΩ hbdd hUΩ_le hθ_cd
      (fun x hxΩ hxθ ↦ ⟨hxΩ, hθ_sub hxθ⟩) W hW0
  have hWflat_w1p0 :
      TauCeti.Wkp.lowerOrder 1 W_flat ∈ TauCeti.w1p0Submodule volume flatHalf 2 := by
    have hfo := TauCeti.Wkp.firstOrder_compL hUnflat_cov (by simp) W_loc
    simp only [TauCeti.Wkp.firstOrder_one] at hfo
    change TauCeti.Wkp.lowerOrder 1 (TauCeti.Wkp.compL hUnflat_cov W_loc) ∈
      TauCeti.w1p0Submodule volume flatHalf 2
    rw [hfo]
    exact TauCeti.W1p.compL_mem_w1p0Submodule_of_leftInvOn (chartUnflatten C) (by simp)
      hUnflat_cov.differentiableOn hUnflat_cov.injOn hUnflat_cov.mapsTo
      hUnflat_cov.norm_fderiv_le hUnflat_cov.pos hUnflat_cov.le_abs_det
      (contDiff_chartFlatten C hC_cd).continuous.continuousOn hmaps_flat
      (fun y _ ↦ chartFlatten_chartUnflatten C y) hWloc_zero
  have hWhalf_w1p0 :
      TauCeti.Wkp.lowerOrder 1 W_half ∈ TauCeti.w1p0Submodule volume halfSpacePos 2 := by
    let e := TauCeti.W1p0.extendByZeroL hfh_le ⟨TauCeti.Wkp.lowerOrder 1 W_flat, hWflat_w1p0⟩
    have heq : TauCeti.Wkp.lowerOrder 1 W_half = (e : TauCeti.W1p volume halfSpacePos 2) := by
      refine TauCeti.W1p.ext_value (Lp.ext ?_)
      have h1 : (TauCeti.W1p.value (TauCeti.Wkp.lowerOrder 1 W_half) : Euclid3 → ℝ) =ᵐ[
          volume.restrict (halfSpacePos : Set Euclid3)]
          (flatHalf : Set Euclid3).indicator (TauCeti.Wkp.value 2 W_flat) := by
        simpa only [← TauCeti.Wkp.value_one, ← TauCeti.Wkp.value_succ 1 W_half] using hW_half
      have h2 : (TauCeti.W1p.value (e : TauCeti.W1p volume halfSpacePos 2) : Euclid3 → ℝ) =ᵐ[
          volume.restrict (halfSpacePos : Set Euclid3)]
          (flatHalf : Set Euclid3).indicator (TauCeti.Wkp.value 2 W_flat) := by
        dsimp only [e]
        rw [TauCeti.W1p0.value_extendByZeroL]
        simpa only [← TauCeti.Wkp.value_one, ← TauCeti.Wkp.value_succ 1 W_flat] using
          TauCeti.coeFn_extendByZeroLpₗᵢ ℝ flatHalf.isOpen.nullMeasurableSet
            (SetLike.coe_subset_coe.2 hfh_le)
            (TauCeti.W1p.value (TauCeti.Wkp.lowerOrder 1 W_flat))
      exact h1.trans h2.symm
    rw [heq]
    exact e.property
  -- Step 3: Odd-reflect `W_half`, pull smooth approximants back to `UΩ`, cut off by `η`, extend.
  obtain ⟨g, u_half, hg_cd, hg_zero, hu_ae, hu_tend⟩ :=
    exists_contDiff_zero_hyperplane_halfSpace_approx W_half hWhalf_w1p0
  have hUΩ_cpt : IsCompact (closure (UΩ : Set Euclid3)) :=
    hbdd.isCompact_closure.of_isClosed_subset isClosed_closure (closure_mono inter_subset_left)
  let mulη_loc : TauCeti.Wkp volume UΩ 2 2 →L[ℝ] TauCeti.Wkp volume UΩ 2 2 :=
    TauCeti.Wkp.contDiffOnSMulL uniqueDiffOn_univ hUΩ_cpt (subset_univ _) 2 hη_cd.contDiffOn
  let T_back : TauCeti.Wkp volume halfSpacePos 2 2 →L[ℝ] TauCeti.Wkp volume UΩ 2 2 :=
    mulη_loc.comp ((TauCeti.Wkp.compL hFlat_cov).comp
      (TauCeti.Wkp.restrictL hfh_le 2))
  let w_loc : ℕ → TauCeti.Wkp volume UΩ 2 2 := fun m ↦ T_back (u_half m)
  have hw_loc_val : ∀ m, (TauCeti.Wkp.value 2 (w_loc m) : Euclid3 → ℝ) =ᵐ[
      volume.restrict (UΩ : Set Euclid3)] fun x ↦ η x * g m (chartFlatten C x) := fun m ↦ by
    have h1 := TauCeti.Wkp.value_contDiffOnSMulL_ae (Omega := UΩ) uniqueDiffOn_univ hUΩ_cpt
      (subset_univ _) 2 hη_cd.contDiffOn (TauCeti.Wkp.compL hFlat_cov
        (TauCeti.Wkp.restrictL hfh_le 2 (u_half m)))
    have h2 := TauCeti.Wkp.value_compL_ae hFlat_cov
      (TauCeti.Wkp.restrictL hfh_le 2 (u_half m))
    have h3 := TauCeti.Wkp.value_restrictL_ae hfh_le 2 (u_half m)
    have h4 := ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.2 hfh_le) (hu_ae m)
    dsimp only [w_loc, T_back, mulη_loc, ContinuousLinearMap.comp_apply]
    filter_upwards [h1, h2, hFlat_cov.ae_comp (h3.trans h4)] with x hx1 hx2 hx3
    rw [hx1, hx2, hx3]
  have hT_W_half : T_back W_half = W_loc := by
    have hres_half : TauCeti.Wkp.restrictL hfh_le 2 W_half = W_flat := by
      refine TauCeti.Wkp.restrictL_eq_of_value_ae_eq hfh_le 2 ?_
      filter_upwards [ae_restrict_of_ae_restrict_of_subset
          (SetLike.coe_subset_coe.2 hfh_le) hW_half,
        ae_restrict_mem flatHalf.isOpen.measurableSet] with y h1 hy
      rw [h1, Set.indicator_of_mem hy]
    have hinv : TauCeti.Wkp.compL hFlat_cov W_flat = W_loc :=
      TauCeti.Wkp.compL_compL_of_rightInvOn hUnflat_cov hFlat_cov
        (fun x _ ↦ chartUnflatten_chartFlatten C x) W_loc
    have hmul : mulη_loc W_loc = W_loc := by
      refine TauCeti.Wkp.ext 2 (Lp.ext ?_)
      filter_upwards [TauCeti.Wkp.value_contDiffOnSMulL_ae (Omega := UΩ) uniqueDiffOn_univ hUΩ_cpt
          (subset_univ _) 2 hη_cd.contDiffOn W_loc, hval_loc] with x h1 h2
      rw [h1, h2]
      by_cases hxK : x ∈ K
      · have hη1 : η x = 1 := interior_subset (hη_one hxK)
        rw [hη1, one_mul]
      · rw [image_eq_zero_of_notMem_tsupport hxK, zero_mul, mul_zero]
    change mulη_loc (TauCeti.Wkp.compL hFlat_cov
      (TauCeti.Wkp.restrictL hfh_le 2 W_half)) = W_loc
    rw [hres_half, hinv, hmul]
  have hw_loc_tend : Tendsto w_loc atTop (𝓝 W_loc) := by
    rw [← hT_W_half]
    exact (T_back.continuous.tendsto W_half).comp hu_tend
  -- Extend each `w_loc m` by zero from `UΩ` to `Ωo` across `K' = tsupport η`.
  let K' : Set Euclid3 := tsupport η
  have hK'_closed : IsClosed K' := isClosed_tsupport η
  have hK'_sub : (Ωo : Set Euclid3) ∩ K' ⊆ (UΩ : Set Euclid3) :=
    fun x ⟨hxΩ, hxK'⟩ ↦ ⟨hxΩ, hη_sub hxK'⟩
  have hw_loc_zero : ∀ m, ∀ᵐ x ∂volume.restrict (UΩ : Set Euclid3),
      x ∉ K' → TauCeti.Wkp.value 2 (w_loc m) x = 0 := fun m ↦ by
    filter_upwards [hw_loc_val m] with x hx hxK'
    rw [hx, image_eq_zero_of_notMem_tsupport hxK', zero_mul]
  choose Wm hWm_ext using fun m ↦
    TauCeti.Wkp.exists_value_ae_eq_indicator_of_isClosed (Omega := UΩ) (V := Ωo)
      hK'_closed hK'_sub 2 (w_loc m) (hw_loc_zero m)
  let u : ℕ → Euclid3 → ℝ := fun m x ↦ η x * g m (chartFlatten C x)
  refine ⟨u, Wm, ?_, ?_, ?_, ?_⟩
  · intro m
    exact (hη_cd.of_le (by simp)).mul
      (((hg_cd m).of_le (by simp)).comp (contDiff_chartFlatten C hC_cd))
  · intro m z hz
    by_cases hzU : z ∈ (Uo : Set Euclid3)
    · rcases hzU with ⟨y, hyc, rfl⟩
      have hy2 : y 2 = 0 :=
        (chartUnflatten_mem_iff_of_matchesCylinder C hM.le h0 hlip hmatch hyc).2.1 hz
      simp [u, hg_zero m y hy2]
    · have hnot : z ∉ K' := fun hm ↦ hzU (hη_sub hm)
      simp [u, image_eq_zero_of_notMem_tsupport hnot]
  · intro m
    filter_upwards [hWm_ext m,
      ae_restrict_of_ae ((ae_restrict_iff' UΩ.isOpen.measurableSet).1 (hw_loc_val m)),
      ae_restrict_mem hΩ.measurableSet] with x h1 h2 hxΩ
    rw [h1]
    by_cases hxU : x ∈ (Uo : Set Euclid3)
    · have hxUΩ : x ∈ (UΩ : Set Euclid3) := ⟨hxΩ, hxU⟩
      rw [Set.indicator_of_mem hxUΩ, h2 hxUΩ]
    · have hnot : x ∉ K' := fun hm ↦ hxU (hη_sub hm)
      have hxnot : x ∉ (UΩ : Set Euclid3) := fun hm ↦ hxU hm.2
      rw [Set.indicator_of_notMem hxnot]
      simp [u, image_eq_zero_of_notMem_tsupport hnot]
  · -- Prove `Wm m → W_θ` using `norm_wkp_two_le_of_indicator_isClosed` on `Wm m - W_θ`.
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hlim : Tendsto (fun m ↦ 3 * ‖w_loc m - W_loc‖) atTop (𝓝 (3 * 0)) :=
      (tendsto_iff_norm_sub_tendsto_zero.1 hw_loc_tend).const_mul 3
    rw [mul_zero] at hlim
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun m ↦ ?_) hlim
    have hK_sub_K' : K ⊆ K' := fun x hx ↦ subset_tsupport η (by
      have h1 : η x = 1 := interior_subset (hη_one hx)
      simp [Function.mem_support, h1])
    have hWθ_ext : (TauCeti.Wkp.value 2 W_θ : Euclid3 → ℝ) =ᵐ[
        volume.restrict (Ωo : Set Euclid3)]
        (UΩ : Set Euclid3).indicator (TauCeti.Wkp.value 2 W_loc) := by
      have hWθ_ae := TauCeti.Wkp.value_contDiffOnSMulL_ae (Omega := Ωo) uniqueDiffOn_univ
        hbdd.isCompact_closure (subset_univ _) 2 hθ_cd.contDiffOn W
      have hres_ae := TauCeti.Wkp.value_restrictL_ae hUΩ_le 2 W_θ
      filter_upwards [hWθ_ae,
        ae_restrict_of_ae ((ae_restrict_iff' UΩ.isOpen.measurableSet).1 hres_ae),
        ae_restrict_mem hΩ.measurableSet] with x h1 h2 hxΩ
      by_cases hxU : x ∈ (Uo : Set Euclid3)
      · have hxUΩ : x ∈ (UΩ : Set Euclid3) := ⟨hxΩ, hxU⟩
        rw [Set.indicator_of_mem hxUΩ, h2 hxUΩ]
      · have hnot : x ∉ K := fun hm ↦ hxU (hθ_sub hm)
        have hxnot : x ∉ (UΩ : Set Euclid3) := fun hm ↦ hxU hm.2
        rw [Set.indicator_of_notMem hxnot, h1,
          image_eq_zero_of_notMem_tsupport hnot, zero_mul]
    have hdiff_zero : ∀ᵐ x ∂volume.restrict (UΩ : Set Euclid3),
        x ∉ K' → TauCeti.Wkp.value 2 (w_loc m - W_loc) x = 0 := by
      have hsub_eq : TauCeti.Wkp.value 2 (w_loc m - W_loc) =
          TauCeti.Wkp.value 2 (w_loc m) - TauCeti.Wkp.value 2 W_loc := by
        rw [← TauCeti.Wkp.valueL_apply, map_sub, TauCeti.Wkp.valueL_apply,
          TauCeti.Wkp.valueL_apply]
      filter_upwards [hsub_eq ▸
          Lp.coeFn_sub (TauCeti.Wkp.value 2 (w_loc m)) (TauCeti.Wkp.value 2 W_loc),
        hw_loc_zero m, hval_loc] with x hsub h1 h2 hxK'
      have hnotK : x ∉ K := fun hm ↦ hxK' (hK_sub_K' hm)
      rw [hsub, Pi.sub_apply, h1 hxK', h2, image_eq_zero_of_notMem_tsupport hnotK, zero_mul,
        sub_self]
    have hdiff_ext : (TauCeti.Wkp.value 2 (Wm m - W_θ) : Euclid3 → ℝ) =ᵐ[
        volume.restrict (Ωo : Set Euclid3)]
        (UΩ : Set Euclid3).indicator (TauCeti.Wkp.value 2 (w_loc m - W_loc)) := by
      have hsub_loc : (TauCeti.Wkp.value 2 (w_loc m - W_loc) : Euclid3 → ℝ) =ᵐ[
          volume.restrict (UΩ : Set Euclid3)]
          fun x ↦ TauCeti.Wkp.value 2 (w_loc m) x - TauCeti.Wkp.value 2 W_loc x := by
        have hsub_eq : TauCeti.Wkp.value 2 (w_loc m - W_loc) =
            TauCeti.Wkp.value 2 (w_loc m) - TauCeti.Wkp.value 2 W_loc := by
          rw [← TauCeti.Wkp.valueL_apply, map_sub, TauCeti.Wkp.valueL_apply,
            TauCeti.Wkp.valueL_apply]
        rw [hsub_eq]
        exact Lp.coeFn_sub _ _
      have hsub_big : TauCeti.Wkp.value 2 (Wm m - W_θ) =
          TauCeti.Wkp.value 2 (Wm m) - TauCeti.Wkp.value 2 W_θ := by
        rw [← TauCeti.Wkp.valueL_apply, map_sub, TauCeti.Wkp.valueL_apply,
          TauCeti.Wkp.valueL_apply]
      filter_upwards [hsub_big ▸
          Lp.coeFn_sub (TauCeti.Wkp.value 2 (Wm m)) (TauCeti.Wkp.value 2 W_θ),
        hWm_ext m, hWθ_ext,
        ae_restrict_of_ae ((ae_restrict_iff' UΩ.isOpen.measurableSet).1 hsub_loc)]
        with x hsub h1 h2 h3
      rw [hsub, Pi.sub_apply, h1, h2]
      by_cases hxUΩ : x ∈ (UΩ : Set Euclid3)
      · rw [Set.indicator_of_mem hxUΩ, Set.indicator_of_mem hxUΩ, Set.indicator_of_mem hxUΩ,
          h3 hxUΩ]
      · simp [Set.indicator_of_notMem hxUΩ]
    exact norm_wkp_two_le_of_indicator_isClosed hUΩ_le hK'_closed hK'_sub hdiff_zero hdiff_ext

/-- **Smooth boundary-vanishing $W^{2,2}$ approximation**: on any bounded open set
`Ω ⊆ ℝ³` admitting uniform `C^3` boundary graph charts on `frontier Ω`, every element
`W ∈ W^{2,2}(Ω)` whose first-order part lies in `H¹₀(Ω)` is a `W^{2,2}(Ω)`-norm limit of
`C^3(ℝ³)` functions vanishing identically on `frontier Ω`. -/
theorem exists_contDiff_three_zero_frontier_wkp_two_approx
    {Ω : Set Euclid3} (hΩ : IsOpen Ω) (hbdd : Bornology.IsBounded Ω)
    {r₀ M : ℝ} (hr₀ : 0 < r₀) (hM : 0 < M)
    (hC3 : ∀ z ∈ frontier Ω, ∃ C : BoundaryGraphChart 3,
      C.center = z ∧ C.profile 0 = 0 ∧ ContDiff ℝ 3 C.profile ∧
      (∀ m ≤ 2, ∀ a : NsEuc2, ‖iteratedFDeriv ℝ m C.profile a‖ ≤ M) ∧
      C.MatchesCylinder r₀ M Ω)
    (W : TauCeti.Wkp volume ⟨Ω, hΩ⟩ 2 2)
    (hW0 : TauCeti.Wkp.lowerOrder 1 W ∈ TauCeti.w1p0Submodule volume ⟨Ω, hΩ⟩ 2) :
    ∃ (u : ℕ → Euclid3 → ℝ) (Wm : ℕ → TauCeti.Wkp volume ⟨Ω, hΩ⟩ 2 2),
      (∀ m, ContDiff ℝ 3 (u m)) ∧
      (∀ m, ∀ z ∈ frontier Ω, u m z = 0) ∧
      (∀ m, (TauCeti.Wkp.value 2 (Wm m) : Euclid3 → ℝ) =ᵐ[volume.restrict Ω] u m) ∧
      Tendsto Wm atTop (𝓝 W) := by
  let Ωo : Opens Euclid3 := ⟨Ω, hΩ⟩
  -- Cover compact `frontier Ω` with finitely many `C^3` chart balls.
  have hfr_cpt : IsCompact (frontier Ω) :=
    hbdd.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  have hfr_cov : frontier Ω ⊆ ⋃ z : frontier Ω, Metric.ball z.val (r₀ / (M + 2)) :=
    fun z hz ↦ mem_iUnion.2 ⟨⟨z, hz⟩, Metric.mem_ball_self (by positivity)⟩
  obtain ⟨t, ht_cov⟩ :=
    hfr_cpt.elim_finite_subcover (fun z : frontier Ω ↦ Metric.ball z.val (r₀ / (M + 2)))
      (fun _ ↦ Metric.isOpen_ball) hfr_cov
  let N : ℕ := t.card
  let eFin : Fin N ≃ t := (Fintype.equivFinOfCardEq (Fintype.card_coe t)).symm
  choose C_of hC_center hC_zero hC_cd hC_bd hC_match using
    fun z (hz : z ∈ frontier Ω) ↦ hC3 z hz
  let C : Fin N → BoundaryGraphChart 3 := fun j ↦ C_of (eFin j).val.val (eFin j).val.property
  have hC_lip : ∀ j : Fin N, ∀ a b : NsEuc2,
      |(C j).profile a - (C j).profile b| ≤ M * ‖a - b‖ := fun j ↦ by
    have hdiff := (hC_cd (eFin j).val.val (eFin j).val.property).differentiable (by norm_num)
    have hL : LipschitzWith ⟨M, hM.le⟩ (C j).profile :=
      lipschitzWith_of_nnNorm_fderiv_le hdiff fun a ↦ by
        change ‖fderiv ℝ (C j).profile a‖ ≤ M
        simpa [norm_iteratedFDeriv_one] using hC_bd (eFin j).val.val (eFin j).val.property 1
            (by omega) a
    intro a b
    have h := hL.dist_le_mul a b
    rw [Real.dist_eq, dist_eq_norm] at h
    exact h
  let U : Fin (N + 1) → Set Euclid3 :=
    Fin.cases Ω (fun j ↦ chartUnflatten (C j) '' flatCylinder r₀)
  have hU_open : ∀ i : Fin (N + 1), IsOpen (U i) := by
    refine Fin.cases hΩ fun j ↦ ?_
    have hEq : chartUnflatten (C j) '' flatCylinder r₀ =
        chartFlatten (C j) ⁻¹' flatCylinder r₀ := by
      ext x; constructor
      · rintro ⟨y, hy, rfl⟩; simpa [mem_preimage] using hy
      · intro hx; exact ⟨chartFlatten (C j) x, hx, chartUnflatten_chartFlatten (C j) x⟩
    rw [show U j.succ = chartUnflatten (C j) '' flatCylinder r₀ from rfl, hEq]
    exact (isOpen_flatCylinder r₀).preimage
      (contDiff_chartFlatten (C j) (hC_cd (eFin j).val.val (eFin j).val.property)).continuous
  have hcl_cov : closure Ω ⊆ ⋃ i : Fin (N + 1), U i := by
    intro x hx
    by_cases hxΩ : x ∈ Ω
    · exact mem_iUnion.2 ⟨0, hxΩ⟩
    · have hxfr : x ∈ frontier Ω := ⟨hx, by rwa [hΩ.interior_eq]⟩
      obtain ⟨z, hz_t, hx_ball⟩ := mem_iUnion₂.1 (ht_cov hxfr)
      let j : Fin N := eFin.symm ⟨z, hz_t⟩
      have hzj : (eFin j).val.val = z.val :=
        congrArg (fun p : t ↦ p.val.val) (eFin.apply_symm_apply ⟨z, hz_t⟩)
      have hx_ball' : x ∈ Metric.ball (C j).center (r₀ / (M + 2)) := by
        rw [hC_center (eFin j).val.val (eFin j).val.property, hzj]
        exact hx_ball
      have hflat_mem := chartFlatten_mapsTo_flatCylinder_of_ball (C j) hr₀ hM.le
        (hC_zero (eFin j).val.val (eFin j).val.property) (hC_lip j) hx_ball'
      exact mem_iUnion.2 ⟨j.succ, ⟨chartFlatten (C j) x, hflat_mem,
        chartUnflatten_chartFlatten (C j) x⟩⟩
  obtain ⟨θ, hθ_cd, hθ_supp, hθ_sub, -, hθ_sum⟩ :=
    exists_smooth_partition_of_unity_openCover hbdd.isCompact_closure hU_open hcl_cov
  let mulθ : ∀ i : Fin (N + 1), TauCeti.Wkp volume Ωo 2 2 := fun i ↦
    TauCeti.Wkp.contDiffOnSMulL uniqueDiffOn_univ hbdd.isCompact_closure (subset_univ _) 2
      (hθ_cd i).contDiffOn W
  have hpiece : ∀ i : Fin (N + 1),
      ∃ (u_i : ℕ → Euclid3 → ℝ) (W_i : ℕ → TauCeti.Wkp volume Ωo 2 2),
        (∀ m, ContDiff ℝ 3 (u_i m)) ∧
        (∀ m, ∀ z ∈ frontier Ω, u_i m z = 0) ∧
        (∀ m, (TauCeti.Wkp.value 2 (W_i m) : Euclid3 → ℝ) =ᵐ[volume.restrict Ω] u_i m) ∧
        Tendsto W_i atTop (𝓝 (mulθ i)) := by
    refine Fin.cases ?_ fun j ↦ ?_
    · exact approx_interior_piece hΩ hbdd (hθ_cd 0) (hθ_supp 0) (hθ_sub 0) W
    · exact approx_boundary_piece hΩ hbdd hM (C j)
        (hC_zero (eFin j).val.val (eFin j).val.property)
        (hC_cd (eFin j).val.val (eFin j).val.property)
        (hC_bd (eFin j).val.val (eFin j).val.property)
        (hC_match (eFin j).val.val (eFin j).val.property)
        (hθ_cd j.succ) (hθ_supp j.succ) (hθ_sub j.succ) W hW0
  choose u_i W_i hu_cd hu_zero hW_ae hW_tend using hpiece
  let u : ℕ → Euclid3 → ℝ := fun m x ↦ ∑ i : Fin (N + 1), u_i i m x
  let Wm : ℕ → TauCeti.Wkp volume Ωo 2 2 := fun m ↦ ∑ i : Fin (N + 1), W_i i m
  have hsum_val_ae : ∀ (f : Fin (N + 1) → TauCeti.Wkp volume Ωo 2 2),
      (TauCeti.Wkp.value 2 (∑ i : Fin (N + 1), f i) : Euclid3 → ℝ) =ᵐ[volume.restrict Ω]
        fun x ↦ ∑ i : Fin (N + 1), TauCeti.Wkp.value 2 (f i) x := by
    intro f
    have hval_sum : TauCeti.Wkp.value 2 (∑ i : Fin (N + 1), f i) =
        ∑ i : Fin (N + 1), TauCeti.Wkp.value 2 (f i) := by
      simp only [← TauCeti.Wkp.valueL_apply, map_sum]
    rw [hval_sum]
    refine Finset.induction_on (Finset.univ : Finset (Fin (N + 1))) ?_ ?_
    · filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict Ω)] with x hx
      simpa using hx
    · intro a s ha ih
      rw [Finset.sum_insert ha]
      filter_upwards [Lp.coeFn_add (TauCeti.Wkp.value 2 (f a))
          (∑ i ∈ s, TauCeti.Wkp.value 2 (f i)), ih] with x h1 h2
      rw [h1, Pi.add_apply, h2, Finset.sum_insert ha]
  have hsum_W : ∑ i : Fin (N + 1), mulθ i = W := by
    refine TauCeti.Wkp.ext 2 (Lp.ext ?_)
    have hall : ∀ᵐ x ∂volume.restrict Ω, ∀ i : Fin (N + 1),
        TauCeti.Wkp.value 2 (mulθ i) x = θ i x * TauCeti.Wkp.value 2 W x :=
      ae_all_iff.2 fun i ↦ TauCeti.Wkp.value_contDiffOnSMulL_ae uniqueDiffOn_univ
        hbdd.isCompact_closure (subset_univ _) 2 (hθ_cd i).contDiffOn W
    filter_upwards [hsum_val_ae mulθ, hall, ae_restrict_mem hΩ.measurableSet] with x h1 h2 hxΩ
    rw [h1]
    simp_rw [h2, ← Finset.sum_mul, hθ_sum x (subset_closure hxΩ), one_mul]
  refine ⟨u, Wm, ?_, ?_, ?_, ?_⟩
  · intro m
    exact ContDiff.sum fun i _ ↦ hu_cd i m
  · intro m z hz
    exact Finset.sum_eq_zero fun i _ ↦ hu_zero i m z hz
  · intro m
    have hall : ∀ᵐ x ∂volume.restrict Ω, ∀ i : Fin (N + 1),
        TauCeti.Wkp.value 2 (W_i i m) x = u_i i m x :=
      ae_all_iff.2 fun i ↦ hW_ae i m
    filter_upwards [hsum_val_ae (fun i ↦ W_i i m), hall] with x h1 h2
    rw [h1]
    exact Finset.sum_congr rfl fun i _ ↦ h2 i
  · rw [← hsum_W]
    dsimp only [Wm]
    refine Finset.induction_on (Finset.univ : Finset (Fin (N + 1))) ?_ ?_
    · simp only [Finset.sum_empty]
      exact tendsto_const_nhds
    · intro a s ha ih
      simp only [Finset.sum_insert ha]
      exact (hW_tend a).add ih

end GlobalBoundaryApprox

end MeasureTheory
