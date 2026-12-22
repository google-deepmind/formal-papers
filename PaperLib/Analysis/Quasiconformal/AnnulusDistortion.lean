module

public import PaperLib.Analysis.Quasiconformal.AnnulusModulus
public import PaperLib.Analysis.Quasiconformal.LinearDilatation
public import Mathlib.Topology.Algebra.MetricSpace.Lipschitz

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Teichmüller Annulus Containment and Piecewise-Affine Modulus Distortion

This module builds on `PaperLib.Analysis.Quasiconformal.AnnulusModulus` and
`PaperLib.Analysis.Quasiconformal.LinearDilatation` to prove quantitative distortion theorems
for the conformal $2$-modulus of planar annuli in $\mathbb{C}$, together with positive and negative
non-vacuity witnesses.

## Main declarations

- `Complex.exists_openAnnulusZero_subset_of_annulusModulusExt`,
  `Complex.exists_openAnnulusZero_subset_of_annulusModulus`: Teichmüller-type concentric annulus
  containment for origin-infinity separating annuli of conformal modulus at least $100$.
- `Complex.comp_concentricLoop_mem_annulusSeparatingCurves_image`,
  `Complex.div_annulusModulusExt_le_image_of_piecewiseAffine`,
  `Complex.div_annulusModulus_le_image_of_piecewiseAffine`,
  `Complex.div_annulusModulus_le_image_of_piecewiseAffine_maxDilatation`: piecewise-affine annulus
  modulus lower bounds under bounded maximal dilatation.
- `Complex.annulusSeparatesZeroInf_openAnnulusZero_one_two`,
  `Complex.annulusModulus_openAnnulusZero_one_two`,
  `Complex.annulusModulus_openAnnulusZero_one_two_pos`,
  `Complex.concentricLoop_three_halves_mem_annulusSeparatingCurves`,
  `Complex.const_notMem_annulusSeparatingCurves`,
  `Complex.hundred_le_annulusModulus_openAnnulusZero_exp`,
  `Complex.exists_annulusSeparatesZeroInf_and_hundred_le_annulusModulus`,
  `Complex.not_isPlanarAnnulus_ball`, `Complex.not_annulusSeparatesZeroInf_ball`: positive and
  negative `[Nontrivial]` witnesses.

## References

* Song Dai, Tianqi Wu, *Rigidity of the Delaunay triangulations of the plane*, arXiv:2305.02609
  (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Bornology Function MeasureTheory Metric Set Topology
open PaperLib.MeasureTheory
open scoped ENNReal NNReal Real

namespace Complex

section TeichmullerContainment

/-- **Teichmüller-type concentric annulus containment (extended-real modulus version).** If a
planar annulus $A \subseteq \mathbb{C}$ separates $0$ from $\infty$ and has conformal modulus at
least $100$, then $A$ contains a concentric annulus $A_{r, 2r}$ of aspect ratio $2$ for some
$r > 0$. -/
theorem exists_openAnnulusZero_subset_of_annulusModulusExt {A : Set ℂ}
    (hA : AnnulusSeparatesZeroInf A) (hmod : ENNReal.ofReal 100 ≤ annulusModulusExt A) :
    ∃ r : ℝ, 0 < r ∧ openAnnulusZero r (2 * r) ⊆ A := by
  obtain ⟨hA_plan, -, J₁, J₂, hJ₁, hJ₂, hJ, hA_eq, h0_in⟩ := annulusSeparatesZeroInf_iff.mp hA
  let B := TauCeti.filledHull J₁
  let C := (TauCeti.jordanInside J₂)ᶜ
  have hB_comp : IsCompact B := hJ₁.isCompact_filledHull
  have h0_B : (0 : ℂ) ∈ B := TauCeti.jordanInside_subset_filledHull J₁ h0_in
  have hB_img : IsCompact ((norm : ℂ → ℝ) '' B) := hB_comp.image continuous_norm
  let r : ℝ := sSup ((norm : ℂ → ℝ) '' B)
  obtain ⟨z₀, hz₀B, hz₀_norm⟩ : ∃ z₀ ∈ B, ‖z₀‖ = r :=
    hB_img.sSup_mem (Nonempty.image _ ⟨0, h0_B⟩)
  have hr_ge : ∀ z ∈ B, ‖z‖ ≤ r := fun z hz ↦ le_csSup hB_img.bddAbove (mem_image_of_mem _ hz)
  have hr_pos : 0 < r := by
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hJ₁.isOpen_jordanInside 0 h0_in
    have hmem : ((δ / 2 : ℝ) : ℂ) ∈ B := TauCeti.jordanInside_subset_filledHull J₁
      (hball (by rw [mem_ball_zero_iff, norm_real, Real.norm_of_nonneg (half_pos hδ).le]; linarith))
    have hle := hr_ge ((δ / 2 : ℝ) : ℂ) hmem
    rw [norm_real, Real.norm_of_nonneg (half_pos hδ).le] at hle
    linarith
  obtain ⟨c₁, hc₁_out⟩ := hJ₂.jordanOutside_nonempty
  have hc₁C : c₁ ∈ C := fun hc₁_in ↦
    disjoint_left.mp (TauCeti.disjoint_jordanInside_jordanOutside J₂) hc₁_in hc₁_out
  let C₀ := C ∩ closedBall (0 : ℂ) ‖c₁‖
  have hC₀_comp : IsCompact C₀ := isCompact_of_isClosed_isBounded
    (hJ₂.isOpen_jordanInside.isClosed_compl.inter isClosed_closedBall)
    (isBounded_closedBall.subset inter_subset_right)
  have hC₀_ne : C₀.Nonempty := ⟨c₁, hc₁C, mem_closedBall_zero_iff.mpr le_rfl⟩
  let r' : ℝ := sInf ((norm : ℂ → ℝ) '' C₀)
  obtain ⟨w₀, ⟨hw₀C, -⟩, hw₀_norm⟩ : ∃ w₀ ∈ C₀, ‖w₀‖ = r' :=
    (hC₀_comp.image continuous_norm).sInf_mem (hC₀_ne.image _)
  have hr'_le : ∀ w ∈ C, r' ≤ ‖w‖ := fun w hw ↦ by
    by_cases hw_ball : ‖w‖ ≤ ‖c₁‖
    · exact csInf_le ⟨0, fun _ ⟨u, _, hu⟩ ↦ hu ▸ norm_nonneg u⟩
        ⟨w, ⟨hw, mem_closedBall_zero_iff.mpr hw_ball⟩, rfl⟩
    · have hle_c₁ : r' ≤ ‖c₁‖ := csInf_le ⟨0, fun _ ⟨u, _, hu⟩ ↦ hu ▸ norm_nonneg u⟩
        ⟨c₁, ⟨hc₁C, mem_closedBall_zero_iff.mpr le_rfl⟩, rfl⟩
      linarith
  by_cases h2r : 2 * r ≤ r'
  · refine ⟨r, hr_pos, fun z hz ↦ ?_⟩
    have hz' := mem_openAnnulusZero_iff.mp hz
    rw [hA_eq, TauCeti.mem_jordanAnnulus_iff]
    exact ⟨by_contra fun hz_not ↦ (hz'.2.trans_le h2r).not_ge (hr'_le z hz_not),
      fun hzB ↦ hz'.1.not_ge (hr_ge z hzB)⟩
  · exfalso
    push Not at h2r
    let f : ℂ → ℝ≥0∞ := (A ∩ ball (0 : ℂ) (3 * r)).indicator fun _ ↦ ENNReal.ofReal (1 / r)
    have hf_meas : Measurable f :=
      measurable_const.indicator (hA_plan.isOpen.inter isOpen_ball).measurableSet
    have hf_adm : f ∈ admissibleDensities (annulusSeparatingCurves A) := by
      refine ⟨hf_meas, fun γ hγ hrect ↦ ?_⟩
      have hγ' := isSeparatingLoopIn_iff.mp (mem_annulusSeparatingCurves_iff.mp hγ)
      let Γ := γ '' Icc 0 1
      have hΓ : TauCeti.IsJordanCurve Γ := hγ.isJordanCurve_image
      have hB_in_Γ : B ⊆ TauCeti.jordanInside Γ := hγ'.2.2.2.2 J₁ J₂ hJ₁ hJ₂ hJ hA_eq
      have hse_Γ : TauCeti.JordanStrictlyEncloses Γ J₂ := by
        rw [TauCeti.jordanStrictlyEncloses_iff]
        rintro _ ⟨t, ht, rfl⟩
        exact (TauCeti.mem_jordanAnnulus_iff.mp (hA_eq ▸ hγ'.2.2.2.1 ht)).1
      have hw₀_not_Γ : w₀ ∉ TauCeti.jordanInside Γ := fun hw_in ↦
        hw₀C (hse_Γ.filledHull_subset_jordanInside hΓ hJ₂
          (TauCeti.jordanInside_subset_filledHull Γ hw_in))
      obtain ⟨s₀, hs₀, t₀, ht₀, hγt₀⟩ :=
        exists_lineMap_mem_of_mem_jordanInside_of_notMem_jordanInside hΓ (hB_in_Γ h0_B) hw₀_not_Γ
      have ht₀_lt : ‖γ t₀‖ < 2 * r := by
        rw [hγt₀, AffineMap.lineMap_apply_module, smul_zero, zero_add, norm_smul,
          Real.norm_of_nonneg hs₀.1, hw₀_norm]
        have hr'_nn : 0 ≤ r' := hw₀_norm ▸ norm_nonneg w₀
        have hle1 : s₀ * r' ≤ 1 * r' := mul_le_mul_of_nonneg_right hs₀.2 hr'_nn
        linarith
      by_cases hsub3 : ∀ t ∈ Icc (0 : ℝ) 1, ‖γ t‖ < 3 * r
      · obtain ⟨C_M, hC_M⟩ := isBounded_iff_forall_norm_le.mp hΓ.isCompact_filledHull.isBounded
        let K_M : ℝ := max (C_M / r) 2 + 1
        have hKM_gt2 : 2 < K_M := lt_of_le_of_lt (le_max_right _ _) (lt_add_one _)
        have hKM_pos : 0 < K_M := by linarith
        have hKM_r : C_M < K_M * r := by
          have h1 : C_M / r < K_M := lt_of_le_of_lt (le_max_left _ _) (lt_add_one _)
          rwa [div_lt_iff₀ hr_pos] at h1
        have hp₁_not : (K_M • z₀) ∉ TauCeti.jordanInside Γ := fun hm ↦
          hKM_r.not_ge (by
            have hn := hC_M (K_M • z₀) (TauCeti.jordanInside_subset_filledHull Γ hm)
            rwa [norm_smul, Real.norm_of_nonneg hKM_pos.le, hz₀_norm] at hn)
        have hp₂_not : ((-K_M) • z₀) ∉ TauCeti.jordanInside Γ := fun hm ↦
          hKM_r.not_ge (by
            have hn := hC_M ((-K_M) • z₀) (TauCeti.jordanInside_subset_filledHull Γ hm)
            rwa [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hKM_pos, hz₀_norm] at hn)
        obtain ⟨s₁, hs₁, t₁, ht₁, hγt₁⟩ :=
          exists_lineMap_mem_of_mem_jordanInside_of_notMem_jordanInside hΓ (hB_in_Γ hz₀B) hp₁_not
        obtain ⟨s₂, hs₂, t₂, ht₂, hγt₂⟩ :=
          exists_lineMap_mem_of_mem_jordanInside_of_notMem_jordanInside hΓ (hB_in_Γ h0_B) hp₂_not
        have hdiff_eq : γ t₁ - γ t₂ = ((1 - s₁ + s₁ * K_M + s₂ * K_M) : ℝ) • z₀ := by
          rw [hγt₁, hγt₂, AffineMap.lineMap_apply_module, AffineMap.lineMap_apply_module]
          module
        have hc_ge1 : 1 ≤ 1 - s₁ + s₁ * K_M + s₂ * K_M := by
          have hs₁_nonneg : 0 ≤ s₁ * (K_M - 1) := mul_nonneg hs₁.1 (by linarith)
          have hs₂_nonneg : 0 ≤ s₂ * K_M := mul_nonneg hs₂.1 hKM_pos.le
          linarith
        have hdist_r : r ≤ dist (γ t₁) (γ t₂) := by
          rw [dist_eq_norm, hdiff_eq, norm_smul, Real.norm_of_nonneg (by linarith), hz₀_norm]
          nlinarith
        have hL_ge : 2 * r ≤ (eVariationOn γ (Icc 0 1)).toReal := by
          linarith [two_mul_dist_le_toReal_eVariationOn_of_loop hrect hγ'.2.1 ht₁ ht₂]
        set L := (eVariationOn γ (Icc 0 1)).toReal
        have hnp_in : ∀ s ∈ Icc 0 L,
            naturalParameterization γ (Icc 0 1) 0 s ∈ A ∩ ball (0 : ℂ) (3 * r) := fun s hs ↦ by
          have himg : naturalParameterization γ (Icc 0 1) 0 s ∈ γ '' Icc 0 1 := by
            rw [← hrect.2.image_naturalParameterization_Icc hrect.1 zero_le_one]
            exact mem_image_of_mem _ hs
          obtain ⟨t, ht, hst⟩ := himg
          exact ⟨hst ▸ hγ'.2.2.2.1 ht, mem_ball_zero_iff.mpr (hst ▸ hsub3 t ht)⟩
        rw [hrect.curveELIntegral_eq]
        have hcongr : ∫⁻ s in Icc 0 L, f (naturalParameterization γ (Icc 0 1) 0 s) =
            ∫⁻ _ in Icc 0 L, ENNReal.ofReal (1 / r) :=
          setLIntegral_congr_fun measurableSet_Icc fun s hs ↦
            indicator_of_mem (hnp_in s hs) (fun _ ↦ ENNReal.ofReal (1 / r))
        rw [hcongr, setLIntegral_const, Real.volume_Icc, sub_zero,
          ← ENNReal.ofReal_mul (by positivity)]
        exact ENNReal.one_le_ofReal.mpr (by rw [one_div_mul_eq_div, le_div_iff₀ hr_pos]; linarith)
      · push Not at hsub3
        obtain ⟨t₁, ht₁, ht₁_ge⟩ := hsub3
        let γ₁ := Metric.affineSubcurve γ t₀ t₁
        have hrect₁ : Metric.IsRectifiableCurve γ₁ := hrect.affineSubcurve ht₀ ht₁
        set η₁ := naturalParameterization γ₁ (Icc 0 1) 0
        set L₁ := (eVariationOn γ₁ (Icc 0 1)).toReal
        have hL₁_nn : 0 ≤ L₁ := ENNReal.toReal_nonneg
        have hη₁_0 : η₁ 0 = γ t₀ := by
          have h0 := hrect₁.naturalParameterization_variationOnFromTo ⟨le_rfl, zero_le_one⟩
          rw [variationOnFromTo.self] at h0
          simpa only [γ₁, Metric.affineSubcurve_apply, AffineMap.lineMap_apply_zero] using h0
        have hη₁_L₁ : η₁ L₁ = γ t₁ := by
          have h1 := hrect₁.naturalParameterization_variationOnFromTo ⟨zero_le_one, le_rfl⟩
          rw [variationOnFromTo.eq_of_le _ _ zero_le_one, inter_self] at h1
          simpa only [γ₁, Metric.affineSubcurve_apply, AffineMap.lineMap_apply_one] using h1
        let S : Set ℝ := Icc 0 L₁ ∩ (fun s ↦ ‖η₁ s‖) ⁻¹' Ici (3 * r)
        have hS_cl : IsClosed S :=
          hrect₁.lipschitzOnWith_naturalParameterization.continuousOn.norm
            |>.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
        have hs₁_mem : sInf S ∈ S := hS_cl.csInf_mem
          ⟨L₁, ⟨hL₁_nn, le_rfl⟩, by simpa [hη₁_L₁] using ht₁_ge⟩ ⟨0, fun _ hs ↦ hs.1.1⟩
        set s₁ := sInf S
        have hr_le_s₁ : r ≤ s₁ := by
          have hlip := hrect₁.lipschitzOnWith_naturalParameterization.dist_le_mul
            s₁ hs₁_mem.1 0 ⟨le_rfl, hL₁_nn⟩
          change dist (η₁ s₁) (η₁ 0) ≤ (1 : ℝ≥0) * dist s₁ 0 at hlip
          rw [NNReal.coe_one, one_mul, Real.dist_eq, sub_zero, abs_of_nonneg hs₁_mem.1.1,
            dist_eq_norm, hη₁_0] at hlip
          linarith [norm_sub_norm_le (η₁ s₁) (γ t₀), show 3 * r ≤ ‖η₁ s₁‖ from hs₁_mem.2, ht₀_lt]
        have hIco_in : ∀ s ∈ Ico 0 s₁, η₁ s ∈ A ∩ ball (0 : ℂ) (3 * r) := fun s hs ↦ by
          have hs_Icc : s ∈ Icc 0 L₁ := ⟨hs.1, hs.2.le.trans hs₁_mem.1.2⟩
          have himg : η₁ s ∈ γ₁ '' Icc 0 1 := by
            rw [← hrect₁.2.image_naturalParameterization_Icc hrect₁.1 zero_le_one]
            exact mem_image_of_mem _ hs_Icc
          obtain ⟨u, hu, hsu⟩ := himg
          have huA : γ₁ u ∈ A := hγ'.2.2.2.1 ((convex_Icc (0 : ℝ) 1).lineMap_mem ht₀ ht₁ hu)
          have hlt3 : ‖η₁ s‖ < 3 * r := by_contra fun hge ↦
            hs.2.not_ge (csInf_le ⟨0, fun _ hx ↦ hx.1.1⟩ ⟨hs_Icc, not_lt.mp hge⟩)
          exact ⟨hsu ▸ huA, mem_ball_zero_iff.mpr hlt3⟩
        calc (1 : ℝ≥0∞) ≤ ENNReal.ofReal ((1 / r) * s₁) :=
              ENNReal.one_le_ofReal.mpr
                (by rw [one_div_mul_eq_div, one_le_div hr_pos]; exact hr_le_s₁)
          _ = ∫⁻ _ in Ico 0 s₁, ENNReal.ofReal (1 / r) := by
              rw [setLIntegral_const, Real.volume_Ico, sub_zero,
                ENNReal.ofReal_mul (by positivity)]
          _ = ∫⁻ s in Ico 0 s₁, f (η₁ s) :=
              (setLIntegral_congr_fun measurableSet_Ico fun s hs ↦
                indicator_of_mem (hIco_in s hs) (fun _ ↦ ENNReal.ofReal (1 / r))).symm
          _ ≤ ∫⁻ s in Icc 0 L₁, f (η₁ s) :=
              lintegral_mono_set fun s hs ↦ ⟨hs.1, hs.2.le.trans hs₁_mem.1.2⟩
          _ = curveELIntegral f γ₁ := (hrect₁.curveELIntegral_eq f).symm
          _ ≤ curveELIntegral f γ := hrect.curveELIntegral_affineSubcurve_le f ht₀ ht₁
    have hmod_le : annulusModulusExt A ≤ ENNReal.ofReal (9 * Real.pi) := by
      rw [annulusModulusExt_def]
      refine (sInf_le (mem_image_of_mem _ hf_adm)).trans ?_
      have hle_ball : ∀ z : ℂ, f z ^ (2 : ℝ) ≤
          (ball (0 : ℂ) (3 * r)).indicator (fun _ ↦ ENNReal.ofReal ((1 / r) ^ 2)) z := fun z ↦ by
        by_cases hz : z ∈ A ∩ ball (0 : ℂ) (3 * r)
        · dsimp only [f]
          rw [indicator_of_mem hz, indicator_of_mem hz.2, ENNReal.rpow_ofNat,
            ← ENNReal.ofReal_pow (by positivity)]
        · have hf0 : f z ^ (2 : ℝ) = 0 := by simp [f, hz]
          rw [hf0]; exact zero_le
      calc ∫⁻ z, f z ^ (2 : ℝ)
          ≤ ∫⁻ z, (ball (0 : ℂ) (3 * r)).indicator (fun _ ↦ ENNReal.ofReal ((1 / r) ^ 2)) z :=
            lintegral_mono hle_ball
        _ = ENNReal.ofReal ((1 / r) ^ 2) * volume (ball (0 : ℂ) (3 * r)) := by
            rw [lintegral_indicator measurableSet_ball, setLIntegral_const]
        _ = ENNReal.ofReal (9 * Real.pi) := by
            rw [Complex.volume_ball, ← ENNReal.ofReal_pow (by positivity),
              ← ENNReal.ofReal_coe_nnreal, NNReal.coe_real_pi,
              ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
            congr 1; field_simp [hr_pos.ne']; ring
    have h100_le := hmod.trans hmod_le
    have h9π_lt : 9 * Real.pi < 100 := by linarith [Real.pi_lt_four]
    exact h9π_lt.not_ge ((ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h100_le)

/-- **Teichmüller-type concentric annulus containment (real-valued modulus version).** If a planar
annulus $A \subseteq \mathbb{C}$ separates $0$ from $\infty$ and satisfies
`100 ≤ annulusModulus A`, then $A$ contains $A_{r, 2r}$ for some $r > 0$. -/
theorem exists_openAnnulusZero_subset_of_annulusModulus {A : Set ℂ}
    (hA : AnnulusSeparatesZeroInf A) (hmod : 100 ≤ annulusModulus A) :
    ∃ r : ℝ, 0 < r ∧ openAnnulusZero r (2 * r) ⊆ A := by
  refine exists_openAnnulusZero_subset_of_annulusModulusExt hA ?_
  rw [← ofReal_annulusModulus (annulusModulusExt_ne_top_of_annulusSeparatesZeroInf hA)]
  exact ENNReal.ofReal_le_ofReal hmod

end TeichmullerContainment

section PiecewiseAffineModulus

/-- Under a continuous injective map $f$ on a set $U \supseteq \overline{B}(0, r')$
($0 < r < r'$), every pushed-forward concentric circle $f \circ \gamma_\rho$ ($\rho \in (r, r')$)
belongs to `annulusSeparatingCurves (f '' openAnnulusZero r r')`. -/
theorem comp_concentricLoop_mem_annulusSeparatingCurves_image {U : Set ℂ} {f : ℂ → ℂ}
    {r r' ρ : ℝ} (hr : 0 < r) (hρ : ρ ∈ Ioo r r') (hsub : closedBall (0 : ℂ) r' ⊆ U)
    (hf_cont : ContinuousOn f U) (hf_inj : InjOn f U) :
    f ∘ concentricLoop ρ ∈ annulusSeparatingCurves (f '' openAnnulusZero r r') := by
  have hρ_pos : 0 < ρ := hr.trans hρ.1; have hr'_pos : 0 < r' := hρ_pos.trans hρ.2
  obtain ⟨hJ₁, -, hH₁⟩ := image_ball_and_closedBall_eq_jordanInside_and_filledHull hr
    ((closedBall_subset_closedBall (hρ.1.trans hρ.2).le).trans hsub) hf_cont hf_inj
  obtain ⟨hJ₂, hI₂, -⟩ :=
    image_ball_and_closedBall_eq_jordanInside_and_filledHull hr'_pos hsub hf_cont hf_inj
  obtain ⟨-, hIρ, -⟩ := image_ball_and_closedBall_eq_jordanInside_and_filledHull hρ_pos
    ((closedBall_subset_closedBall hρ.2.le).trans hsub) hf_cont hf_inj
  have hA : f '' openAnnulusZero r r' =
      TauCeti.jordanAnnulus (f '' sphere 0 r) (f '' sphere 0 r') := by
    rw [TauCeti.jordanAnnulus_def, ← hI₂, ← hH₁, openAnnulusZero_eq_ball_sdiff_closedBall]
    exact (hf_inj.mono (ball_subset_closedBall.trans hsub)).image_sdiff_subset
      (closedBall_subset_ball (hρ.1.trans hρ.2))
  have hSρ_sub := sphere_subset_closedBall.trans ((closedBall_subset_closedBall hρ.2.le).trans hsub)
  have hmaps_loop : MapsTo (concentricLoop ρ) (Icc 0 1) (openAnnulusZero r r') := fun t _ ↦ by
    simp [mem_openAnnulusZero_iff, concentricLoop_apply, norm_circleMap_zero, abs_of_pos hρ_pos,
      hρ.1, hρ.2]
  rw [mem_annulusSeparatingCurves_iff, hA]
  refine isSeparatingLoopIn_of_jordanAnnulus hJ₁ hJ₂ ?_
    ((hf_cont.mono hSρ_sub).comp (continuous_concentricLoop ρ).continuousOn fun t ht ↦
      image_concentricLoop_Icc hρ_pos.le ▸ mem_image_of_mem _ ht)
    (congrArg f (concentricLoop_zero_eq_one ρ))
    ((hf_inj.mono hSρ_sub).comp (injOn_concentricLoop_Ico hρ_pos.ne') fun t ht ↦
      image_concentricLoop_Icc hρ_pos.le ▸ mem_image_of_mem _ (Ico_subset_Icc_self ht))
    (hA ▸ fun t ht ↦ mem_image_of_mem f (hmaps_loop ht)) ?_
  · rw [TauCeti.jordanStrictlyEncloses_iff, ← hI₂]
    exact image_mono fun z hz ↦ mem_ball_zero_iff.mpr
      ((mem_sphere_zero_iff_norm.mp hz).trans_lt (hρ.1.trans hρ.2))
  · rw [image_comp, image_concentricLoop_Icc hρ_pos.le, ← hIρ, ← hH₁]
    exact image_mono (closedBall_subset_ball hρ.1)

/-- **Piecewise-affine annulus modulus lower bound (extended-real version).** Let $0 < r < r'$ and
$K \ge 1$. Suppose $f : \mathbb{C} \to \mathbb{C}$ is locally Lipschitz and injective on a set
$U \supseteq \overline{A}_{r, r'}$, pushes every concentric circle $\gamma_\rho$
($\rho \in (r, r')$) forward into `annulusSeparatingCurves (f '' openAnnulusZero r r')`, and agrees
on a countable pairwise-disjoint family of open sets $(T_i)_{i \in \iota}$ of full measure in
$A_{r, r'}$ with invertible real-affine maps $z \mapsto A_i z + b_i$ satisfying
$\lVert A_i \rVert^2 \le K \lvert \det A_i \rvert$. Then
$\frac{1}{2\pi K} \log(r' / r) \le M(f(A_{r, r'}))$. -/
theorem div_annulusModulusExt_le_image_of_piecewiseAffine {ι : Type*} [Countable ι]
    {U : Set ℂ} {f : ℂ → ℂ} {r r' K : ℝ} {T : ι → Set ℂ} {A_lin : ι → (ℂ ≃L[ℝ] ℂ)}
    {b_aff : ι → ℂ} (hr : 0 < r) (hrr' : r < r') (hK : 1 ≤ K)
    (hsub : closedAnnulusZero r r' ⊆ U) (hf_lip : LocallyLipschitzOn U f) (hf_inj : InjOn f U)
    (hloops : ∀ ρ ∈ Ioo r r',
      f ∘ concentricLoop ρ ∈ annulusSeparatingCurves (f '' openAnnulusZero r r'))
    (hT_open : ∀ i, IsOpen (T i)) (hT_disj : Pairwise (Disjoint on T))
    (hT_null : volume (openAnnulusZero r r' \ ⋃ i, T i) = 0)
    (hf_aff : ∀ i, EqOn f (fun z ↦ A_lin i z + b_aff i) (T i))
    (hA_dil : ∀ i,
      ‖(A_lin i : ℂ →L[ℝ] ℂ)‖ ^ 2 ≤ K * |LinearMap.det (A_lin i : ℂ →ₗ[ℝ] ℂ)|) :
    ENNReal.ofReal ((1 / (2 * Real.pi * K)) * Real.log (r' / r)) ≤
      annulusModulusExt (f '' openAnnulusZero r r') := by
  have hK_pos : 0 < K := zero_lt_one.trans_le hK
  let A₀ := openAnnulusZero r r'
  let N := A₀ \ ⋃ i, T i
  have hN_meas : MeasurableSet N := (measurableSet_openAnnulusZero r r').diff
    (MeasurableSet.iUnion fun i ↦ (hT_open i).measurableSet)
  let S : ι → Set ℂ := fun i ↦ A₀ ∩ T i
  have hS_meas : ∀ i, MeasurableSet (S i) := fun i ↦
    (measurableSet_openAnnulusZero r r').inter (hT_open i).measurableSet
  have hS_disj : Pairwise (Disjoint on S) :=
    hT_disj.mono fun i j hij ↦ hij.mono inter_subset_right inter_subset_right
  rw [annulusModulusExt_def]
  refine le_sInf ?_
  rintro _ ⟨ρ_adm, ⟨hρ_meas, hρ_adm⟩, rfl⟩
  have hpow2 : ∀ x : ℝ≥0∞, x ^ (2 : ℝ) = x ^ 2 := fun x ↦ by simp
  simp_rw [hpow2]
  let g_i : ι → ℂ → ℝ≥0∞ := fun i ↦
    (S i).indicator fun z ↦
      ρ_adm (A_lin i z + b_aff i) * ENNReal.ofReal ‖(A_lin i : ℂ →L[ℝ] ℂ)‖
  have hgi_meas : ∀ i, Measurable (g_i i) := fun i ↦
    ((hρ_meas.comp (((A_lin i : ℂ →L[ℝ] ℂ).continuous.add continuous_const).measurable)).mul
      measurable_const).indicator (hS_meas i)
  let g : ℂ → ℝ≥0∞ := fun z ↦ ∑' i, g_i i z
  have hg_meas : Measurable g := Measurable.tsum hgi_meas
  have hg_on_S : ∀ i, ∀ z ∈ S i,
      g z = ρ_adm (f z) * ENNReal.ofReal ‖(A_lin i : ℂ →L[ℝ] ℂ)‖ := fun i z hz ↦ by
    have hsingle : g z = g_i i z := tsum_eq_single i fun j hji ↦
      indicator_of_notMem (disjoint_left.mp (hS_disj hji.symm) hz) _
    have hfz : f z = A_lin i z + b_aff i := hf_aff i hz.2
    rw [hsingle]; dsimp only [g_i]
    rw [indicator_of_mem hz, ← hfz]
  have hnull_circ : ∫⁻ σ in Ioi (0 : ℝ),
      TauCeti.circleLIntegral (N.indicator (fun _ ↦ (1 : ℝ≥0∞))) 0 σ = 0 := by
    rw [TauCeti.lintegral_circleLIntegral_eq_lintegral (measurable_const.indicator hN_meas) 0,
      lintegral_indicator hN_meas, setLIntegral_one, hT_null]
  have hae_circ : ∀ᵐ σ ∂volume.restrict (Ioi (0 : ℝ)),
      TauCeti.circleLIntegral (N.indicator (fun _ ↦ (1 : ℝ≥0∞))) 0 σ = 0 := by
    have hcont_cm : Continuous fun p : ℝ × ℝ ↦ circleMap 0 p.1 p.2 := by
      simp only [circleMap]; fun_prop
    have hjoint : Measurable fun p : ℝ × ℝ ↦
        (N.indicator (fun _ ↦ (1 : ℝ≥0∞))) (circleMap 0 p.1 p.2) :=
      (measurable_const.indicator hN_meas).comp hcont_cm.measurable
    have hmeas_ci :
        Measurable (TauCeti.circleLIntegral (N.indicator (fun _ ↦ (1 : ℝ≥0∞))) 0) := by
      have heq : TauCeti.circleLIntegral (N.indicator (fun _ ↦ (1 : ℝ≥0∞))) 0 = fun ρ ↦
          ENNReal.ofReal ρ * ∫⁻ θ in Ioo (-Real.pi) Real.pi,
            (N.indicator (fun _ ↦ (1 : ℝ≥0∞))) (circleMap 0 ρ θ) :=
        funext fun ρ ↦ TauCeti.circleLIntegral_def _ 0 ρ
      rw [heq]
      exact ENNReal.measurable_ofReal.mul
        (hjoint.lintegral_prod_right' (ν := volume.restrict (Ioo (-Real.pi) Real.pi)))
    exact (lintegral_eq_zero_iff hmeas_ci).mp hnull_circ
  have hae_Ioo : ∀ᵐ σ ∂volume.restrict (Ioo r r'),
      1 ≤ TauCeti.circleLIntegral g 0 σ ^ 2 := by
    have hae_res : ∀ᵐ σ ∂volume.restrict (Ioo r r'),
        TauCeti.circleLIntegral (N.indicator (fun _ ↦ (1 : ℝ≥0∞))) 0 σ = 0 :=
      ae_mono (Measure.restrict_mono
        (fun x (hx : x ∈ Ioo r r') ↦ show x ∈ Ioi (0 : ℝ) from hr.trans hx.1) le_rfl) hae_circ
    filter_upwards [self_mem_ae_restrict measurableSet_Ioo, hae_res] with σ hσ hN0
    have hσ_pos : 0 < σ := hr.trans hσ.1
    have hN_t0 : ∫⁻ t in Icc (0 : ℝ) 1,
        (N.indicator (fun _ ↦ (1 : ℝ≥0∞))) (concentricLoop σ t) = 0 := by
      have hc := curveELIntegral_concentricLoop hσ_pos (N.indicator (fun _ ↦ (1 : ℝ≥0∞)))
      rw [hN0, curveELIntegral_eq_of_absolutelyContinuousOnInterval_complex
        (absolutelyContinuousOnInterval_concentricLoop σ)] at hc
      simp_rw [norm_deriv_concentricLoop hσ_pos.le] at hc
      rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top] at hc
      exact (mul_eq_zero.mp hc).resolve_right
        (ENNReal.ofReal_pos.mpr (mul_pos Real.two_pi_pos hσ_pos)).ne'
    have ht_ae : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1), concentricLoop σ t ∉ N := by
      have hz0 := (lintegral_eq_zero_iff
        ((measurable_const.indicator hN_meas).comp (continuous_concentricLoop σ).measurable)).mp
          hN_t0
      filter_upwards [hz0] with t ht hmem
      exact one_ne_zero ((indicator_of_mem hmem (fun _ ↦ (1 : ℝ≥0∞))).symm.trans ht)
    have hSσ_sub : sphere (0 : ℂ) σ ⊆ U := fun z hz ↦
      hsub ⟨(mem_sphere_zero_iff_norm.mp hz ▸ hσ.1.le), (mem_sphere_zero_iff_norm.mp hz ▸ hσ.2.le)⟩
    obtain ⟨C_f, hC_f⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
      (isCompact_sphere 0 σ) (hf_lip.mono hSσ_sub)
    have hcomp_ac : AbsolutelyContinuousOnInterval (f ∘ concentricLoop σ) 0 1 :=
      hC_f.comp_absolutelyContinuousOnInterval (fun t ht ↦ by
        rw [uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at ht
        exact image_concentricLoop_Icc hσ_pos.le ▸ mem_image_of_mem _ ht)
        (absolutelyContinuousOnInterval_concentricLoop σ)
    have hcomp_rect : Metric.IsRectifiableCurve (f ∘ concentricLoop σ) :=
      ⟨uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ hcomp_ac.continuousOn,
        uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ hcomp_ac.boundedVariationOn⟩
    have h1_le : 1 ≤ curveELIntegral ρ_adm (f ∘ concentricLoop σ) :=
      hρ_adm _ (hloops σ hσ) hcomp_rect
    rw [curveELIntegral_eq_of_absolutelyContinuousOnInterval_complex hcomp_ac] at h1_le
    have hle_circ : curveELIntegral g (concentricLoop σ) ≥
        ∫⁻ t in Icc (0 : ℝ) 1,
          ρ_adm ((f ∘ concentricLoop σ) t) * ENNReal.ofReal ‖deriv (f ∘ concentricLoop σ) t‖ := by
      rw [curveELIntegral_eq_of_absolutelyContinuousOnInterval_complex
        (absolutelyContinuousOnInterval_concentricLoop σ)]
      refine lintegral_mono_ae ?_
      filter_upwards [self_mem_ae_restrict measurableSet_Icc, ht_ae] with t _ ht_notN
      have hmem_A₀ : concentricLoop σ t ∈ A₀ := mem_openAnnulusZero_iff.mpr <| by
        rw [concentricLoop_apply, norm_circleMap_zero, abs_of_pos hσ_pos]; exact hσ
      have hmem_union : concentricLoop σ t ∈ ⋃ i, T i :=
        by_contra fun hnot ↦ ht_notN ⟨hmem_A₀, hnot⟩
      obtain ⟨i, hiT⟩ := mem_iUnion.mp hmem_union
      have hev : (f ∘ concentricLoop σ) =ᶠ[𝓝 t]
          fun s ↦ A_lin i (concentricLoop σ s) + b_aff i := by
        filter_upwards [(continuous_concentricLoop σ).continuousAt.preimage_mem_nhds
          ((hT_open i).mem_nhds hiT)] with s hs
        exact hf_aff i hs
      have hderiv_eq : deriv (f ∘ concentricLoop σ) t =
          A_lin i (deriv (concentricLoop σ) t) := by
        have hd_aff : HasDerivAt (fun s ↦ A_lin i (concentricLoop σ s) + b_aff i)
            (A_lin i (deriv (concentricLoop σ) t)) t := by
          simpa [deriv_concentricLoop] using (((A_lin i : ℂ →L[ℝ] ℂ).hasFDerivAt.comp_hasDerivAt t
            (hasDerivAt_concentricLoop σ t)).add_const (b_aff i))
        exact (hd_aff.congr_of_eventuallyEq hev).deriv
      have hnorm_le : ‖deriv (f ∘ concentricLoop σ) t‖ ≤
          ‖(A_lin i : ℂ →L[ℝ] ℂ)‖ * (2 * Real.pi * σ) := by
        rw [hderiv_eq, ← norm_deriv_concentricLoop hσ_pos.le t]
        exact (A_lin i : ℂ →L[ℝ] ℂ).le_opNorm _
      rw [hg_on_S i (concentricLoop σ t) ⟨hmem_A₀, hiT⟩, norm_deriv_concentricLoop hσ_pos.le t,
        mul_assoc, ← ENNReal.ofReal_mul (norm_nonneg _)]
      exact mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal hnorm_le) zero_le
    have h1_circ : 1 ≤ TauCeti.circleLIntegral g 0 σ := by
      rw [← curveELIntegral_concentricLoop hσ_pos]
      exact h1_le.trans hle_circ
    simpa using pow_le_pow_left h1_circ 2
  have hg_sq : ∫⁻ z, g z ^ 2 ≤ ENNReal.ofReal K * ∫⁻ w, ρ_adm w ^ 2 := by
    have hpt_sq : ∀ z : ℂ, g z ^ 2 = ∑' i, (g_i i z) ^ 2 := fun z ↦ by
      by_cases hex : ∃ i, z ∈ S i
      · obtain ⟨i₀, hi₀⟩ := hex
        have h1 : g z = g_i i₀ z := tsum_eq_single i₀ fun j hji ↦
          indicator_of_notMem (disjoint_left.mp (hS_disj hji.symm) hi₀) _
        have h2 : (∑' i, g_i i z ^ 2) = g_i i₀ z ^ 2 := tsum_eq_single i₀ fun j hji ↦ by
          simp [g_i, disjoint_left.mp (hS_disj hji.symm) hi₀]
        rw [h1, h2]
      · push Not at hex
        have h0 : ∀ i, g_i i z = 0 := fun i ↦ indicator_of_notMem (hex i) _
        simp [g, h0]
    simp_rw [hpt_sq]
    rw [lintegral_tsum fun i ↦ ((hgi_meas i).pow_const 2).aemeasurable]
    have hS_sub : ∀ i, S i ⊆ U := fun i ↦
      (inter_subset_left.trans (openAnnulusZero_subset_closedAnnulusZero r r')).trans hsub
    have hfS_meas : ∀ i, MeasurableSet (f '' S i) := fun i ↦
      measurable_image_of_fderivWithin (hS_meas i)
        (fun z hz ↦ (((A_lin i : ℂ →L[ℝ] ℂ).hasFDerivAt.add
          (hasFDerivAt_const (b_aff i) z)).hasFDerivWithinAt.congr
            (fun y (hy : y ∈ S i) ↦ hf_aff i hy.2) (hf_aff i hz.2)))
        (hf_inj.mono (hS_sub i))
    have hfS_disj : Pairwise (Disjoint on fun i ↦ f '' S i) := fun i j hij ↦
      Disjoint.image (hS_disj hij) hf_inj
        ((inter_subset_left.trans (openAnnulusZero_subset_closedAnnulusZero r r')).trans hsub)
        ((inter_subset_left.trans (openAnnulusZero_subset_closedAnnulusZero r r')).trans hsub)
    have hterm_le : ∀ i, ∫⁻ z, g_i i z ^ 2 ≤
        ENNReal.ofReal K * ∫⁻ w in f '' S i, ρ_adm w ^ 2 := fun i ↦ by
      have hind_sq : ∀ z : ℂ, g_i i z ^ 2 = (S i).indicator
          (fun z ↦ ENNReal.ofReal (‖(A_lin i : ℂ →L[ℝ] ℂ)‖ ^ 2) * ρ_adm (f z) ^ 2) z := fun z ↦ by
        by_cases hz : z ∈ S i
        · have hfz : f z = A_lin i z + b_aff i := hf_aff i hz.2
          dsimp only [g_i]
          rw [indicator_of_mem hz, indicator_of_mem hz, mul_pow, ← hfz,
            ENNReal.ofReal_pow (norm_nonneg _), mul_comm]
        · simp [g_i, hz]
      simp_rw [hind_sq]
      rw [lintegral_indicator (hS_meas i)]
      have hjac := lintegral_image_eq_lintegral_abs_det_fderiv_mul volume (hS_meas i)
        (f' := fun _ ↦ (A_lin i : ℂ →L[ℝ] ℂ))
        (fun z hz ↦ (by
          simpa using (((A_lin i : ℂ →L[ℝ] ℂ).hasFDerivAt.add
            (hasFDerivAt_const (b_aff i) z)).hasFDerivWithinAt.congr
              (fun y (hy : y ∈ S i) ↦ hf_aff i hy.2) (hf_aff i hz.2))))
        (hf_inj.mono (hS_sub i))
        (fun w ↦ ρ_adm w ^ 2)
      have hfm : AEMeasurable
          (fun z ↦ ENNReal.ofReal |(A_lin i : ℂ →L[ℝ] ℂ).det| * ρ_adm (f z) ^ 2)
          (volume.restrict (S i)) :=
        aemeasurable_const.mul ((hρ_meas.pow_const 2).comp_aemeasurable
          ((hf_lip.continuousOn.mono (hS_sub i)).aemeasurable (hS_meas i)))
      rw [hjac, ← lintegral_const_mul'' _ hfm]
      refine lintegral_mono fun z ↦ ?_
      rw [← mul_assoc, ← ENNReal.ofReal_mul hK_pos.le]
      exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (hA_dil i)) zero_le
    calc (∑' i, ∫⁻ z, g_i i z ^ 2)
        ≤ ∑' i, ENNReal.ofReal K * ∫⁻ w in f '' S i, ρ_adm w ^ 2 := tsum_le_tsum hterm_le
      _ = ENNReal.ofReal K * ∑' i, ∫⁻ w in f '' S i, ρ_adm w ^ 2 := ENNReal.tsum_mul_left
      _ = ENNReal.ofReal K * ∫⁻ w in ⋃ i, f '' S i, ρ_adm w ^ 2 := by
          rw [lintegral_iUnion hfS_meas hfS_disj]
      _ ≤ ENNReal.ofReal K * ∫⁻ w, ρ_adm w ^ 2 :=
          mul_le_mul_of_nonneg_left (setLIntegral_le_lintegral _ _) zero_le
  have hlog_le : ENNReal.ofReal (Real.log (r' / r)) ≤
      ENNReal.ofReal (2 * Real.pi * K) * ∫⁻ w, ρ_adm w ^ 2 := by
    calc ENNReal.ofReal (Real.log (r' / r))
        = ∫⁻ σ in Ioo r r', (ENNReal.ofReal σ)⁻¹ := (lintegral_inv_ofReal_Ioo_eq_log hr hrr').symm
      _ ≤ ∫⁻ σ in Ioo r r', TauCeti.circleLIntegral g 0 σ ^ 2 / ENNReal.ofReal σ := by
          refine lintegral_mono_ae ?_
          filter_upwards [hae_Ioo] with σ hσ
          rw [div_eq_mul_inv]; simpa only [one_mul] using
            mul_le_mul_of_nonneg_right hσ zero_le
      _ ≤ ∫⁻ σ in Ioi (0 : ℝ), TauCeti.circleLIntegral g 0 σ ^ 2 / ENNReal.ofReal σ :=
          lintegral_mono_set fun σ hσ ↦ hr.trans hσ.1
      _ ≤ ENNReal.ofReal (2 * Real.pi) * ∫⁻ z, g z ^ 2 :=
          TauCeti.lintegral_circleLIntegral_sq_div_le_lintegral_sq hg_meas 0
      _ ≤ ENNReal.ofReal (2 * Real.pi) * (ENNReal.ofReal K * ∫⁻ w, ρ_adm w ^ 2) := by gcongr
      _ = ENNReal.ofReal (2 * Real.pi * K) * ∫⁻ w, ρ_adm w ^ 2 := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul Real.two_pi_pos.le]
  have h2πK_pos : 0 < 2 * Real.pi * K := mul_pos Real.two_pi_pos hK_pos
  have h2πK0 : ENNReal.ofReal (2 * Real.pi * K) ≠ 0 := (ENNReal.ofReal_pos.mpr h2πK_pos).ne'
  have hdiv : ENNReal.ofReal ((1 / (2 * Real.pi * K)) * Real.log (r' / r)) =
      ENNReal.ofReal (Real.log (r' / r)) / ENNReal.ofReal (2 * Real.pi * K) := by
    rw [one_div_mul_eq_div, ENNReal.ofReal_div_of_pos h2πK_pos]
  rw [hdiv, ENNReal.div_le_iff_le_mul (Or.inl h2πK0) (Or.inl ENNReal.ofReal_ne_top), mul_comm]
  exact hlog_le

/-- **Piecewise-affine annulus modulus lower bound (real-valued version).** Under the hypotheses of
`Complex.div_annulusModulusExt_le_image_of_piecewiseAffine`, if $f(A_{r, r'})$ satisfies
`Complex.AnnulusSeparatesZeroInf`, then
$\frac{1}{K} \mathrm{annulusModulus}(A_{r, r'}) \le \mathrm{annulusModulus}(f(A_{r, r'}))$. -/
theorem div_annulusModulus_le_image_of_piecewiseAffine {ι : Type*} [Countable ι]
    {U : Set ℂ} {f : ℂ → ℂ} {r r' K : ℝ} {T : ι → Set ℂ} {A_lin : ι → (ℂ ≃L[ℝ] ℂ)}
    {b_aff : ι → ℂ} (hr : 0 < r) (hrr' : r < r') (hK : 1 ≤ K)
    (hsub : closedAnnulusZero r r' ⊆ U) (hf_lip : LocallyLipschitzOn U f) (hf_inj : InjOn f U)
    (hA' : AnnulusSeparatesZeroInf (f '' openAnnulusZero r r'))
    (hloops : ∀ ρ ∈ Ioo r r',
      f ∘ concentricLoop ρ ∈ annulusSeparatingCurves (f '' openAnnulusZero r r'))
    (hT_open : ∀ i, IsOpen (T i)) (hT_disj : Pairwise (Disjoint on T))
    (hT_null : volume (openAnnulusZero r r' \ ⋃ i, T i) = 0)
    (hf_aff : ∀ i, EqOn f (fun z ↦ A_lin i z + b_aff i) (T i))
    (hA_dil : ∀ i,
      ‖(A_lin i : ℂ →L[ℝ] ℂ)‖ ^ 2 ≤ K * |LinearMap.det (A_lin i : ℂ →ₗ[ℝ] ℂ)|) :
    (1 / K) * annulusModulus (openAnnulusZero r r') ≤
      annulusModulus (f '' openAnnulusZero r r') := by
  have hK_pos : 0 < K := zero_lt_one.trans_le hK
  have hext := div_annulusModulusExt_le_image_of_piecewiseAffine hr hrr' hK hsub hf_lip hf_inj
    hloops hT_open hT_disj hT_null hf_aff hA_dil
  have hfin := annulusModulusExt_ne_top_of_annulusSeparatesZeroInf hA'
  have hreal := ENNReal.toReal_mono hfin hext
  rw [ENNReal.toReal_ofReal (mul_nonneg (by positivity)
    (Real.log_nonneg ((one_le_div hr).mpr hrr'.le))), ← annulusModulus_def] at hreal
  rw [annulusModulus_openAnnulusZero hr hrr']
  refine (le_of_eq ?_).trans hreal
  field_simp [Real.two_pi_pos.ne', hK_pos.ne']

/-- Specialization of `Complex.div_annulusModulus_le_image_of_piecewiseAffine` expressed via
`ContinuousLinearEquiv.maxDilatation` (`(A_lin i).maxDilatation ≤ K`) on an open neighborhood
$U \supseteq \overline{B}(0, r')$ with $f(0) = 0$. -/
theorem div_annulusModulus_le_image_of_piecewiseAffine_maxDilatation {ι : Type*} [Countable ι]
    {U : Set ℂ} {f : ℂ → ℂ} {r r' K : ℝ} {T : ι → Set ℂ} {A_lin : ι → (ℂ ≃L[ℝ] ℂ)}
    {b_aff : ι → ℂ} (hr : 0 < r) (hrr' : r < r') (hK : 1 ≤ K) (hU : IsOpen U)
    (hsub : closedBall (0 : ℂ) r' ⊆ U) (hf_lip : LocallyLipschitzOn U f) (hf_inj : InjOn f U)
    (hf0 : f 0 = 0) (hT_open : ∀ i, IsOpen (T i)) (hT_disj : Pairwise (Disjoint on T))
    (hT_null : volume (openAnnulusZero r r' \ ⋃ i, T i) = 0)
    (hf_aff : ∀ i, EqOn f (fun z ↦ A_lin i z + b_aff i) (T i))
    (hA_max : ∀ i, (A_lin i).maxDilatation ≤ K) :
    (1 / K) * annulusModulus (openAnnulusZero r r') ≤
      annulusModulus (f '' openAnnulusZero r r') := by
  have hsub_ann : closedAnnulusZero r r' ⊆ U :=
    (closedAnnulusZero_eq_closedBall_sdiff_ball r r' ▸ sdiff_subset).trans hsub
  refine div_annulusModulus_le_image_of_piecewiseAffine hr hrr' hK hsub_ann hf_lip hf_inj
    (annulusSeparatesZeroInf_image_openAnnulusZero_of_continuousOn_injOn hr hrr' hU hsub
      hf_lip.continuousOn hf_inj hf0)
    (fun ρ hρ ↦ comp_concentricLoop_mem_annulusSeparatingCurves_image hr hρ hsub
      hf_lip.continuousOn hf_inj)
    hT_open hT_disj hT_null hf_aff fun i ↦ ?_
  have hop := (A_lin i).opNorm_pow_eq_outerDilatation_mul_normDet
  rw [Complex.finrank_real_complex, LinearMap.normDet_eq_norm_det, Real.norm_eq_abs] at hop
  rw [hop]
  have hout_le : (A_lin i).outerDilatation ≤ K :=
    ((A_lin i).maxDilatation_def ▸ le_max_left _ _).trans (hA_max i)
  exact mul_le_mul_of_nonneg_right hout_le (abs_nonneg _)

end PiecewiseAffineModulus

section Witnesses

/-- Nontrivial positive witness: `openAnnulusZero 1 2` separates $0$ from $\infty$. -/
theorem annulusSeparatesZeroInf_openAnnulusZero_one_two :
    AnnulusSeparatesZeroInf (openAnnulusZero 1 2) :=
  annulusSeparatesZeroInf_openAnnulusZero zero_lt_one one_lt_two

/-- Exact conformal modulus of the canonical annulus `openAnnulusZero 1 2`. -/
theorem annulusModulus_openAnnulusZero_one_two :
    annulusModulus (openAnnulusZero 1 2) = (1 / (2 * Real.pi)) * Real.log 2 := by
  simpa using annulusModulus_openAnnulusZero zero_lt_one one_lt_two

/-- Strict positivity of the conformal modulus of `openAnnulusZero 1 2`. -/
theorem annulusModulus_openAnnulusZero_one_two_pos :
    0 < annulusModulus (openAnnulusZero 1 2) := by
  rw [annulusModulus_openAnnulusZero_one_two]
  exact mul_pos (by positivity) (Real.log_pos one_lt_two)

/-- Positive witness for `Complex.annulusSeparatingCurves`: $\gamma_{3/2} \in
\Gamma_{\mathrm{sep}}(A_{1, 2})$. -/
theorem concentricLoop_three_halves_mem_annulusSeparatingCurves :
    concentricLoop (3 / 2) ∈ annulusSeparatingCurves (openAnnulusZero 1 2) :=
  concentricLoop_mem_annulusSeparatingCurves_openAnnulusZero zero_lt_one ⟨by norm_num, by norm_num⟩

/-- Negative witness for `Complex.annulusSeparatingCurves`: the constant loop at $3/2$ is not
separating in $A_{1, 2}$. -/
theorem const_notMem_annulusSeparatingCurves :
    (fun _ : ℝ ↦ (3 / 2 : ℂ)) ∉ annulusSeparatingCurves (openAnnulusZero 1 2) := fun h ↦ by
  have heq : (0 : ℝ) = 1 / 2 :=
    (isSeparatingLoopIn_iff.mp (mem_annulusSeparatingCurves_iff.mp h)).2.2.1
      ⟨le_rfl, zero_lt_one⟩ ⟨by norm_num, by norm_num⟩ rfl
  norm_num at heq

/-- Non-vacuity witness for Teichmüller containment: $A_{1, e^{200\pi}}$ separates $0$ from
$\infty$ and satisfies $100 \le \mathrm{annulusModulus}(A_{1, e^{200\pi}})$. -/
theorem hundred_le_annulusModulus_openAnnulusZero_exp :
    100 ≤ annulusModulus (openAnnulusZero 1 (Real.exp (200 * Real.pi))) := by
  have hgt : (1 : ℝ) < Real.exp (200 * Real.pi) :=
    Real.one_lt_exp_iff.mpr (mul_pos (by norm_num) Real.pi_pos)
  rw [annulusModulus_openAnnulusZero zero_lt_one hgt, div_one, Real.log_exp]
  have hval : (1 / (2 * Real.pi)) * (200 * Real.pi) = 100 := by
    field_simp [Real.pi_ne_zero]; ring
  exact hval.ge

/-- Combined existential non-vacuity witness for `exists_openAnnulusZero_subset_of_annulusModulus`.
-/
theorem exists_annulusSeparatesZeroInf_and_hundred_le_annulusModulus :
    ∃ A : Set ℂ, AnnulusSeparatesZeroInf A ∧ 100 ≤ annulusModulus A :=
  ⟨openAnnulusZero 1 (Real.exp (200 * Real.pi)),
    annulusSeparatesZeroInf_openAnnulusZero zero_lt_one
      (Real.one_lt_exp_iff.mpr (mul_pos (by norm_num) Real.pi_pos)),
    hundred_le_annulusModulus_openAnnulusZero_exp⟩

/-- Negative witness: the open unit disc $B(0, 1) \subseteq \mathbb{C}$ is not a planar annulus. -/
theorem not_isPlanarAnnulus_ball : ¬ IsPlanarAnnulus (ball (0 : ℂ) 1) := by
  rintro hA
  obtain ⟨J₁, J₂, hJ₁, hJ₂, hse, heq⟩ := hA.exists_jordanAnnulus
  have hfr := congrArg frontier heq
  rw [frontier_ball (0 : ℂ) one_ne_zero, hse.frontier_jordanAnnulus hJ₁ hJ₂] at hfr
  have hconn : IsPreconnected (sphere (0 : ℂ) 1) := by
    rw [← image_concentricLoop_Icc zero_le_one]
    exact isPreconnected_Icc.image _ (continuous_concentricLoop 1).continuousOn
  have hdisj : Disjoint J₁ J₂ := disjoint_left.mpr fun z hz₁ hz₂ ↦
    (TauCeti.mem_jordanInside_iff.mp (TauCeti.jordanStrictlyEncloses_iff.mp hse hz₁)).2 hz₂
  obtain ⟨z₁, hz₁⟩ := hJ₁.nonempty; obtain ⟨z₂, hz₂⟩ := hJ₂.nonempty
  obtain ⟨z, -, hzJ₁, hzJ₂⟩ := isPreconnected_closed_iff.mp hconn J₁ J₂ hJ₁.isClosed hJ₂.isClosed
    hfr.le ⟨z₁, hfr.symm ▸ Or.inl hz₁, hz₁⟩ ⟨z₂, hfr.symm ▸ Or.inr hz₂, hz₂⟩
  exact disjoint_left.mp hdisj hzJ₁ hzJ₂

/-- Negative witness: the open unit disc $B(0, 1) \subseteq \mathbb{C}$ does not satisfy
`Complex.AnnulusSeparatesZeroInf`. -/
theorem not_annulusSeparatesZeroInf_ball : ¬ AnnulusSeparatesZeroInf (ball (0 : ℂ) 1) :=
  fun h ↦ not_isPlanarAnnulus_ball (annulusSeparatesZeroInf_iff.mp h).1

end Witnesses

end Complex
