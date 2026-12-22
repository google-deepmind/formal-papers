/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.StokesBoundaryIntegral.Somigliana
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff

/-!
# Exterior Somigliana Representation, Jump Relations, and Two-Viscosity Interface Equation

This module establishes the exterior Somigliana boundary integral representation for decaying
homogeneous Stokes flows on $\Omega^c$, the single-viscosity Somigliana jump relations across
$\partial\Omega$, and the two-viscosity interface boundary integral equation on bounded $C^{2,0}$
domains $\Omega \subset \mathbb{R}^3$:

1. **Exterior Somigliana representation**: proves
   `TauCeti.PDE.IsBoundedCkHolderDomain.somigliana_exterior` for classical homogeneous Stokes
   flows $(u, p)$ on an open neighborhood $U_+ \supseteq \Omega^c$ satisfying far-field decay
   $\|u(x)\| \le C\|x\|^{-1}$ and $|\sigma_{ik}(u, p)(x)| \le C\|x\|^{-2}$ for $\|x\| \ge 1$.
2. **Somigliana jump relations**: proves `TauCeti.PDE.IsBoundedCkHolderDomain.somigliana_jump` and
   the boundary specialization `TauCeti.PDE.IsBoundedCkHolderDomain.somigliana_jump_frontier`.
3. **Two-viscosity interface BIE**: proves
   `TauCeti.PDE.IsBoundedCkHolderDomain.twoFluidInterface_integral_eq`, relating interfacial
   velocity $u^-$ to the single-layer potential of the traction jump $[f] = f^+ - f^-$ and the
   double-layer potential of $u^-$ with viscosity ratio $\lambda = \mu_1 / \mu_0$.

## Main declarations

* `TauCeti.PDE.IsBoundedCkHolderDomain.somigliana_exterior`.
* `TauCeti.PDE.IsBoundedCkHolderDomain.somigliana_jump`.
* `TauCeti.PDE.IsBoundedCkHolderDomain.somigliana_jump_frontier`.
* `TauCeti.PDE.IsBoundedCkHolderDomain.twoFluidInterface_integral_eq`.

## References

* J. Thomas Beale, Christina Jones, Jillian Reale, Svetlana Tlupova, *A Novel Regularization for
  Higher Accuracy in the Solution of 3D Stokes Flow*, arXiv:2108.13330 (2021) (source licensed
  under CC BY 4.0).
-/

public section

noncomputable section

namespace TauCeti.PDE

open Filter InnerProductSpace MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

private lemma volume_frontier_ck_eq_zero
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} (hΩ : IsBoundedCkHolderDomain 2 0 Ω) :
    volume (frontier Ω) = 0 := by
  have hne : (μHE[2] : Measure (EuclideanSpace ℝ (Fin 3))) (frontier Ω) ≠ ⊤ := by
    simpa [euclideanSurfaceMeasure_def] using
      hΩ.isFiniteMeasure_euclideanSurfaceMeasure.measure_univ_lt_top.ne
  rw [← euclideanHausdorffMeasure_eq_volume]; simp [(Measure.euclideanHausdorffMeasure_zero_or_top
    (by norm_num : 2 < 3) (frontier Ω)).resolve_right hne]

private lemma integral_ball_diff_closure_pointwiseDiv_eq
    {Ω V : Set (EuclideanSpace ℝ (Fin 3))} (hΩ : IsBoundedCkHolderDomain 2 0 Ω)
    {R : ℝ} (hR : 0 < R) (hΩ_sub : closure Ω ⊆ ball 0 R)
    (hV : IsOpen V) (hV_sub : closedBall 0 R \ Ω ⊆ V)
    {F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hF : ContDiffOn ℝ 1 F V) :
    ∫ x in ball 0 R \ closure Ω, pointwiseDiv F x =
      (∫ x, ⟪F x, R⁻¹ • x⟫_ℝ ∂(euclideanSurfaceMeasure (ball 0 R))) -
        ∫ x, ⟪F x, domainOutwardUnitNormal Ω x⟫_ℝ ∂(euclideanSurfaceMeasure Ω) := by
  have hK : IsCompact (closedBall (0 : EuclideanSpace ℝ (Fin 3)) R \ Ω) :=
    isCompact_of_isClosed_isBounded (isClosed_closedBall.sdiff hΩ.isOpen)
      (isBounded_closedBall.subset sdiff_subset)
  obtain ⟨χ, hχ_cd, _, hχ_int, _, hχ_supp⟩ :=
    _root_.IsCompact.exists_contDiff_cutoff hK hV hV_sub
  have hχ_one : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 3)) R \ Ω, ∀ᶠ y in 𝓝 x, χ y = 1 :=
    fun x hx ↦ mem_interior_iff_mem_nhds.1 (hχ_int hx)
  let F_ext : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun x ↦ χ x • F x
  have hFext_cd : ContDiff ℝ 1 F_ext :=
    hF.contDiff_smul_of_tsupport_subset hV (hχ_cd.of_le (by simp)).contDiffOn hχ_supp
  have hball_dom := isBoundedCkHolderDomain_ball (by norm_num : 2 ≤ 3) le_rfl le_rfl
    zero_le_one hR (0 : EuclideanSpace ℝ (Fin 3))
  have hgg_B := hball_dom.integral_pointwiseDiv_eq_boundary_integral_of_open (F := F_ext)
    isOpen_univ (subset_univ _) hFext_cd.contDiffOn
  have hgg_Ω := hΩ.integral_pointwiseDiv_eq_boundary_integral_of_open (F := F_ext)
    isOpen_univ (subset_univ _) hFext_cd.contDiffOn
  have hdiv_eq_on : EqOn (pointwiseDiv F_ext) (pointwiseDiv F) (ball 0 R \ closure Ω) := by
    intro x hx
    have hev : F_ext =ᶠ[𝓝 x] F := by
      filter_upwards [hχ_one x ⟨ball_subset_closedBall hx.1, fun h ↦ hx.2 (subset_closure h)⟩]
        with z hz; simp [F_ext, hz]
    rw [pointwiseDiv_apply, hev.fderiv_eq, ← pointwiseDiv_apply]
  have hsplit_vol : ∫ x in ball 0 R, pointwiseDiv F_ext x =
      (∫ x in Ω, pointwiseDiv F_ext x) + ∫ x in ball 0 R \ closure Ω, pointwiseDiv F_ext x := by
    have hint_B := hball_dom.integrableOn_pointwiseDiv_of_open isOpen_univ (subset_univ _)
      hFext_cd.contDiffOn
    have hae : ball (0 : EuclideanSpace ℝ (Fin 3)) R =ᵐ[volume] Ω ∪ (ball 0 R \ closure Ω) := by
      rw [ae_eq_set]
      refine ⟨measure_mono_null (fun x hx ↦ ?_) (volume_frontier_ck_eq_zero hΩ),
        measure_mono_null (fun x hx ↦ ?_) (volume_frontier_ck_eq_zero hΩ)⟩
      · rcases hx with ⟨hxB, hnot⟩; rw [mem_union, not_or] at hnot
        have hx_cl : x ∈ closure Ω := by by_contra hcl; exact hnot.2 ⟨hxB, hcl⟩
        rw [closure_eq_interior_union_frontier, hΩ.isOpen.interior_eq, mem_union] at hx_cl
        exact hx_cl.resolve_left hnot.1
      · rcases hx with ⟨hxU, hnot⟩
        rcases hxU with hxΩ | hxD
        · exact False.elim (hnot (hΩ_sub (subset_closure hxΩ)))
        · exact False.elim (hnot hxD.1)
    rw [setIntegral_congr_set hae, setIntegral_union
      (Set.disjoint_left.mpr fun _ (h1 : _ ∈ Ω) (h2 : _ ∈ ball 0 R \ closure Ω) ↦
        h2.2 (subset_closure h1))
      (isOpen_ball.sdiff isClosed_closure).measurableSet
      (hint_B.mono_set (subset_closure.trans hΩ_sub)) (hint_B.mono_set sdiff_subset)]
  have hbdy_B : ∫ x, ⟪F_ext x, domainOutwardUnitNormal (ball 0 R) x⟫_ℝ
      ∂(euclideanSurfaceMeasure (ball 0 R)) =
      ∫ x, ⟪F x, R⁻¹ • x⟫_ℝ ∂(euclideanSurfaceMeasure (ball 0 R)) := by
    rw [euclideanSurfaceMeasure_def, show (3 : ℕ) - 1 = 2 by norm_num]
    refine setIntegral_congr_fun isClosed_frontier.measurableSet fun x hx ↦ ?_
    rw [frontier_ball (0 : EuclideanSpace ℝ (Fin 3)) hR.ne'] at hx
    rw [domainOutwardUnitNormal_ball (by norm_num : 2 ≤ 3) hR 0 hx, sub_zero]
    have hx_not_Ω : x ∉ Ω := fun hxΩ ↦ by
      have hxb := hΩ_sub (subset_closure hxΩ)
      rw [mem_sphere, dist_zero_right] at hx; rw [mem_ball, dist_zero_right] at hxb; linarith
    simp [F_ext, (hχ_one x ⟨sphere_subset_closedBall hx, hx_not_Ω⟩).self_of_nhds]
  have hbdy_Ω : ∫ x, ⟪F_ext x, domainOutwardUnitNormal Ω x⟫_ℝ ∂(euclideanSurfaceMeasure Ω) =
      ∫ x, ⟪F x, domainOutwardUnitNormal Ω x⟫_ℝ ∂(euclideanSurfaceMeasure Ω) := by
    rw [euclideanSurfaceMeasure_def, show (3 : ℕ) - 1 = 2 by norm_num]
    refine setIntegral_congr_fun isClosed_frontier.measurableSet fun x hx ↦ ?_
    have hx_not_Ω : x ∉ Ω := by rw [hΩ.isOpen.frontier_eq] at hx; exact hx.2
    simp [F_ext, (hχ_one x ⟨ball_subset_closedBall (hΩ_sub (frontier_subset_closure hx)),
      hx_not_Ω⟩).self_of_nhds]
  rw [← setIntegral_congr_fun (isOpen_ball.sdiff isClosed_closure).measurableSet hdiv_eq_on]
  linarith [hgg_B, hgg_Ω, hsplit_vol, hbdy_B, hbdy_Ω]

/-- **Exterior Somigliana boundary integral representation.** For a bounded $C^{2,0}$ domain
$\Omega \subset \mathbb{R}^3$, viscosity $\mu > 0$, open neighborhood $U_+ \supseteq \Omega^c$,
classical homogeneous Stokes solution $(u, p)$ on $U_+$ with $p \in C^1(U_+)$ and far-field decay
$\|u(x)\| \le C\|x\|^{-1}$, $|\sigma_{ik}(u, p)(x)| \le C\|x\|^{-2}$ for $\|x\| \ge 1$, and
boundary traction $f = \sigma(u, p)\,\nu_\Omega$ (with outward unit normal $\nu_\Omega$ to
$\Omega$), for every $y \in \mathbb{R}^3$:
$$-\mu^{-1}\,\mathcal{S}_\Omega[f](y) - \mathcal{D}_\Omega[u](y)
= \Bigl(1 - \frac{c_\Omega(y)}{8\pi}\Bigr)\,u(y).$$ -/
theorem IsBoundedCkHolderDomain.somigliana_exterior
    {Ω U_pos : Set (EuclideanSpace ℝ (Fin 3))} (hΩ : IsBoundedCkHolderDomain 2 0 Ω)
    {μ : ℝ} (hμ : 0 < μ) (hU : IsOpen U_pos) (hU_sub : Ωᶜ ⊆ U_pos)
    {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {p : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hu : IsHomogeneousStokesOn U_pos μ u p) (hp : ContDiffOn ℝ 1 p U_pos)
    (hdecay : ∃ C > 0, ∀ x : EuclideanSpace ℝ (Fin 3), 1 ≤ ‖x‖ →
      ‖u x‖ ≤ C / ‖x‖ ∧ ∀ i k : Fin 3, |newtonianCauchyStress μ u p x i k| ≤ C / ‖x‖ ^ 2)
    (y : EuclideanSpace ℝ (Fin 3)) :
    -μ⁻¹ • stokesSingleLayerPotential Ω
        (newtonianCauchyTraction μ u p (domainOutwardUnitNormal Ω)) y -
      stokesDoubleLayerPotential Ω u y =
      (1 - stokesSolidAngleWeight Ω y / (8 * Real.pi)) • u y := by
  ext i
  have hu' : IsClassicalStokesSolutionOn U_pos μ 0 u p := isHomogeneousStokesOn_iff.mp hu
  let b : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single i 1
  let v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun w ↦ stokesletVel 3 μ b (w - y)
  let q : EuclideanSpace ℝ (Fin 3) → ℝ := fun w ↦ stokesletPress 3 b (w - y)
  let W : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := lorentzReciprocalFlux μ u v p q
  have hfr_sub : frontier Ω ⊆ U_pos := fun x hx ↦
    hU_sub (by rw [hΩ.isOpen.frontier_eq] at hx; exact hx.2)
  have hf_cont := continuousOn_newtonianCauchyTraction_frontier hΩ hU hfr_sub μ
    hu'.contDiffOn_vel hp
  have hu_cont : ContinuousOn u (frontier Ω) := hu'.contDiffOn_vel.continuousOn.mono hfr_sub
  obtain ⟨hW_int, hbdy_ident⟩ :=
    integrable_and_integral_lorentz_stokeslet_frontier hΩ hμ.ne' hu_cont hf_cont y i
  have hv_st : IsClassicalStokesSolutionOn ({y}ᶜ : Set (EuclideanSpace ℝ (Fin 3))) μ 0 v q :=
    isHomogeneousStokesOn_iff.mp (isHomogeneousStokesOn_stokeslet_sub hμ b y)
  have hq_cd := contDiffOn_stokesletPress_sub b y
  have hsub_compl : U_pos \ {y} ⊆ ({y}ᶜ : Set (EuclideanSpace ℝ (Fin 3))) := fun _ hz ↦ hz.2
  obtain ⟨R_Ω, hRΩ⟩ := hΩ.isBounded.subset_closedBall 0
  let R₀ : ℝ := max (max R_Ω 0) (2 * ‖y‖) + 3
  have hR₀_pos : 0 < R₀ := by positivity
  have hΩ_sub_R : ∀ R, R₀ ≤ R → closure Ω ⊆ ball 0 R := fun R hR z hz ↦ by
    have hz_cb : z ∈ closedBall (0 : EuclideanSpace ℝ (Fin 3)) (max R_Ω 0) :=
      isClosed_closedBall.closure_subset_iff.mpr
        (hRΩ.trans (closedBall_subset_closedBall (le_max_left _ _))) hz
    rw [mem_closedBall, dist_zero_right] at hz_cb; rw [mem_ball, dist_zero_right]
    have : max R_Ω 0 ≤ max (max R_Ω 0) (2 * ‖y‖) := le_max_left _ _; linarith
  have hy_in_R : ∀ R, R₀ ≤ R → y ∈ ball 0 R := fun R hR ↦ by
    rw [mem_ball, dist_zero_right]
    have : 2 * ‖y‖ ≤ max (max R_Ω 0) (2 * ‖y‖) := le_max_right _ _; linarith [norm_nonneg y]
  have hR_ident : ∀ R, R₀ ≤ R →
      (∫ x, ⟪W x, R⁻¹ • x⟫_ℝ ∂(euclideanSurfaceMeasure (ball 0 R))) -
        (∫ x, ⟪W x, domainOutwardUnitNormal Ω x⟫_ℝ ∂(euclideanSurfaceMeasure Ω)) =
      (1 - stokesSolidAngleWeight Ω y / (8 * Real.pi)) * (u y).ofLp i := by
    intro R hR
    have hR_pos : 0 < R := lt_of_lt_of_le hR₀_pos hR
    by_cases hyΩ : y ∈ Ω
    · rw [stokesSolidAngleWeight_of_mem hyΩ]
      have hU_y : IsOpen (U_pos \ {y}) := hU.sdiff isClosed_singleton
      have hsub_y : closedBall 0 R \ Ω ⊆ U_pos \ {y} := fun z hz ↦
        ⟨hU_sub hz.2, fun hzy ↦ hz.2 (hzy ▸ hyΩ)⟩
      have hgg := integral_ball_diff_closure_pointwiseDiv_eq hΩ hR_pos (hΩ_sub_R R hR)
        hU_y hsub_y
        (contDiffOn_lorentzReciprocalFlux hU_y μ (hu'.contDiffOn_vel.mono sdiff_subset)
          (hv_st.contDiffOn_vel.mono hsub_compl) (hp.mono sdiff_subset) (hq_cd.mono hsub_compl))
      have hvol0 : ∫ x in ball 0 R \ closure Ω, pointwiseDiv W x = 0 :=
        setIntegral_eq_zero_of_forall_eq_zero fun z hz ↦
          pointwiseDiv_lorentzReciprocalFlux_eq_zero hU_y (hu.mono sdiff_subset)
            ((isHomogeneousStokesOn_stokeslet_sub hμ b y).mono hsub_compl)
            (hp.mono sdiff_subset) (hq_cd.mono hsub_compl)
            ⟨hU_sub fun hzΩ ↦ hz.2 (subset_closure hzΩ), fun hzy ↦ hz.2 (hzy ▸ subset_closure hyΩ)⟩
      have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
      rw [← hgg, hvol0, show 1 - 8 * Real.pi / (8 * Real.pi) = 0 by field_simp; ring, zero_mul]
    · have hyU : y ∈ U_pos := hU_sub hyΩ
      obtain ⟨r₁, hr₁, hball1⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hyU)
      obtain ⟨r₂, hr₂, hball2⟩ := Metric.mem_nhds_iff.mp (isOpen_ball.mem_nhds (hy_in_R R hR))
      let r : ℝ := min (r₁ / 2) (r₂ / 2)
      have hr : 0 < r := lt_min (half_pos hr₁) (half_pos hr₂)
      have hcb_U : closedBall y r ⊆ U_pos :=
        (closedBall_subset_ball ((min_le_left _ _).trans_lt (half_lt_self hr₁))).trans hball1
      have hcb_B : closedBall y r ⊆ ball 0 R :=
        (closedBall_subset_ball ((min_le_right _ _).trans_lt (half_lt_self hr₂))).trans hball2
      let ε : ℕ → ℝ := fun m ↦ (r / 4) / ((m : ℝ) + 1)
      have hε_pos : ∀ m, 0 < ε m := fun m ↦ div_pos (by positivity) (by positivity)
      have hε_tend : Tendsto ε atTop (𝓝 0) := by
        simpa [ε, div_eq_mul_inv] using
          (tendsto_const_nhds (x := r / 4)).mul tendsto_one_div_add_atTop_nhds_zero_nat
      have h3ε_lt : ∀ m, 3 * ε m < r := fun m ↦ by
        have hm : 0 ≤ (m : ℝ) := Nat.cast_nonneg m
        have hle : ε m ≤ r / 4 := div_le_self (by positivity) (by linarith); linarith
      have hcut_sph : ∀ m, ∀ x ∈ frontier (ball (0 : EuclideanSpace ℝ (Fin 3)) R),
          somiglianaShellCutoff y (ε m) x = 1 := fun m x hx ↦ by
        refine somiglianaShellCutoff_eq_one_of_ge (hε_pos m) ?_
        have hnot_B : x ∉ ball (0 : EuclideanSpace ℝ (Fin 3)) R := by
          rw [isOpen_ball.frontier_eq] at hx; exact hx.2
        have hnot_cb : x ∉ closedBall y r := fun h ↦ hnot_B (hcb_B h)
        rw [mem_closedBall, dist_eq_norm, not_le] at hnot_cb; linarith [h3ε_lt m]
      have hW0_lim : Tendsto (fun m ↦ ∫ x in ball 0 R \ closure Ω,
          pointwiseDiv (fun z ↦ somiglianaShellCutoff y (ε m) z •
            ((8 * Real.pi)⁻¹ • ∑ j : Fin 3, (u y).ofLp j • stressletColVec y i j z)) x) atTop
          (𝓝 ((1 - stokesSolidAngleWeight Ω y / (8 * Real.pi)) * (u y).ofLp i)) := by
        simp_rw [integral_set_pointwiseDiv_cutoff_W0_eq
          (isOpen_ball.sdiff isClosed_closure).measurableSet
          (isBounded_ball.subset sdiff_subset) u y i (hε_pos _)]
        have hterm_j : ∀ j : Fin 3, Tendsto (fun m ↦ ∫ x in ball 0 R \ closure Ω,
            pointwiseDiv (fun z ↦ somiglianaShellCutoff y (ε m) z • stressletColVec y i j z) x)
            atTop (𝓝 ((if i = j then 8 * Real.pi else 0) -
              stokesSolidAngleWeight Ω y * (if i = j then 1 else 0))) := fun j ↦ by
          have hgg_j : ∀ m, ∫ x in ball 0 R \ closure Ω,
              pointwiseDiv (fun z ↦ somiglianaShellCutoff y (ε m) z • stressletColVec y i j z) x =
              (if i = j then 8 * Real.pi else 0) -
                ∫ x, ⟪somiglianaShellCutoff y (ε m) x • stressletColVec y i j x,
                  domainOutwardUnitNormal Ω x⟫_ℝ ∂(euclideanSurfaceMeasure Ω) := fun m ↦ by
            rw [integral_ball_diff_closure_pointwiseDiv_eq hΩ hR_pos (hΩ_sub_R R hR) isOpen_univ
              (subset_univ _) (contDiffOn_cutoff_smul_compl_singleton isOpen_univ (hε_pos m)
                (compl_eq_univ_sdiff (s := ({y} : Set (EuclideanSpace ℝ (Fin 3)))) ▸
                  (contDiffOn_stressletColVec y i j).of_le (by simp)))]
            congr 1
            have hball_dom := isBoundedCkHolderDomain_ball (by norm_num : 2 ≤ 3) le_rfl le_rfl
              zero_le_one hR_pos (0 : EuclideanSpace ℝ (Fin 3))
            have hcongr :
                (∫ x, ⟪somiglianaShellCutoff y (ε m) x • stressletColVec y i j x, R⁻¹ • x⟫_ℝ
                  ∂(euclideanSurfaceMeasure (ball 0 R))) =
                ∫ x, ⟪stressletColVec y i j x, domainOutwardUnitNormal (ball 0 R) x⟫_ℝ
                  ∂(euclideanSurfaceMeasure (ball 0 R)) := by
              rw [euclideanSurfaceMeasure_def, show (3 : ℕ) - 1 = 2 by norm_num]
              refine setIntegral_congr_fun isClosed_frontier.measurableSet fun x hx ↦ ?_
              have hx' := hx; rw [frontier_ball (0 : EuclideanSpace ℝ (Fin 3)) hR_pos.ne'] at hx'
              rw [domainOutwardUnitNormal_ball (by norm_num : 2 ≤ 3) hR_pos 0 hx', sub_zero,
                hcut_sph m x hx, one_smul]
            rw [hcongr, hball_dom.integral_stresslet_eq_of_mem (hy_in_R R hR) i j]
          simp_rw [hgg_j]
          exact tendsto_const_nhds.sub
            (tendsto_integral_cutoff_stresslet_frontier hΩ y i j hε_pos hε_tend)
        have hsum_lim : Tendsto (fun m ↦ (8 * Real.pi)⁻¹ * ∑ j : Fin 3, (u y).ofLp j *
            ∫ x in ball 0 R \ closure Ω, pointwiseDiv (fun z ↦ somiglianaShellCutoff y (ε m) z •
              stressletColVec y i j z) x) atTop
            (𝓝 ((8 * Real.pi)⁻¹ * ∑ j : Fin 3, (u y).ofLp j *
              ((if i = j then 8 * Real.pi else 0) -
                stokesSolidAngleWeight Ω y * (if i = j then 1 else 0)))) := by
          simp_rw [Fin.sum_univ_three]
          exact ((((hterm_j 0).const_mul ((u y).ofLp 0)).add
            ((hterm_j 1).const_mul ((u y).ofLp 1))).add
            ((hterm_j 2).const_mul ((u y).ofLp 2))).const_mul (8 * Real.pi)⁻¹
        have hval_eq : (8 * Real.pi)⁻¹ * ∑ j : Fin 3, (u y).ofLp j *
            ((if i = j then 8 * Real.pi else 0) -
              stokesSolidAngleWeight Ω y * (if i = j then 1 else 0)) =
            (1 - stokesSolidAngleWeight Ω y / (8 * Real.pi)) * (u y).ofLp i := by
          rw [Finset.sum_eq_single i]
          · simp; have hpi : Real.pi ≠ 0 := Real.pi_ne_zero; field_simp
          · intro j _ hj; simp [hj.symm]
          · intro hi; exact absurd (Finset.mem_univ i) hi
        rwa [hval_eq] at hsum_lim
      have htot_lim := somigliana_cutoff_tendsto_of_stresslet_tendsto hU
        (isOpen_ball.sdiff isClosed_closure) (isBounded_ball.subset sdiff_subset)
        ((hΩ.isOpen.isClosed_compl.closure_subset_iff.mpr fun _
          (hz : _ ∈ ball 0 R \ closure Ω) hzΩ ↦ hz.2 (subset_closure hzΩ)).trans hU_sub)
        y hr hcb_U hμ hu hp i hε_pos hε_tend h3ε_lt hW0_lim
      have htot_bdy : Tendsto (fun m ↦ ∫ x in ball 0 R \ closure Ω,
          pointwiseDiv (fun z ↦ somiglianaShellCutoff y (ε m) z • W z) x) atTop
          (𝓝 ((∫ x, ⟪W x, R⁻¹ • x⟫_ℝ ∂(euclideanSurfaceMeasure (ball 0 R))) -
            ∫ x, ⟪W x, domainOutwardUnitNormal Ω x⟫_ℝ ∂(euclideanSurfaceMeasure Ω))) := by
        have hgg_m : ∀ m, ∫ x in ball 0 R \ closure Ω,
            pointwiseDiv (fun z ↦ somiglianaShellCutoff y (ε m) z • W z) x =
            (∫ x, ⟪W x, R⁻¹ • x⟫_ℝ ∂(euclideanSurfaceMeasure (ball 0 R))) -
              ∫ x, ⟪somiglianaShellCutoff y (ε m) x • W x, domainOutwardUnitNormal Ω x⟫_ℝ
                ∂(euclideanSurfaceMeasure Ω) := fun m ↦ by
          have hsph_eq : (∫ x, ⟪somiglianaShellCutoff y (ε m) x • W x, R⁻¹ • x⟫_ℝ
              ∂(euclideanSurfaceMeasure (ball 0 R))) =
              ∫ x, ⟪W x, R⁻¹ • x⟫_ℝ ∂(euclideanSurfaceMeasure (ball 0 R)) := by
            rw [euclideanSurfaceMeasure_def, show (3 : ℕ) - 1 = 2 by norm_num]
            refine setIntegral_congr_fun isClosed_frontier.measurableSet fun x hx ↦ ?_
            simp [hcut_sph m x hx]
          rw [← hsph_eq]
          exact integral_ball_diff_closure_pointwiseDiv_eq hΩ hR_pos (hΩ_sub_R R hR) hU
            (fun z hz ↦ hU_sub hz.2)
            (contDiffOn_cutoff_smul_compl_singleton hU (hε_pos m)
              (contDiffOn_lorentzReciprocalFlux (hU.sdiff isClosed_singleton) μ
                (hu'.contDiffOn_vel.mono sdiff_subset) (hv_st.contDiffOn_vel.mono hsub_compl)
                (hp.mono sdiff_subset) (hq_cd.mono hsub_compl)))
        simp_rw [hgg_m]
        exact tendsto_const_nhds.sub
          (tendsto_integral_somiglianaShellCutoff_frontier hW_int y hε_pos hε_tend)
      exact tendsto_nhds_unique htot_bdy htot_lim
  rcases hdecay with ⟨C_dec, hCdec_pos, hdec⟩
  let R_seq : ℕ → ℝ := fun n ↦ R₀ + (n : ℝ)
  have hR_seq_ge : ∀ n, R₀ ≤ R_seq n := fun n ↦ by
    dsimp [R_seq]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hR_seq_pos : ∀ n, 0 < R_seq n := fun n ↦ lt_of_lt_of_le hR₀_pos (hR_seq_ge n)
  let M_W : ℝ := 9 * (C_dec * (2 * (8 * Real.pi * μ)⁻¹ * 2) + (8 * Real.pi)⁻¹ * (6 * 4) * C_dec)
  let C_far : ℝ := 4 * Real.pi * M_W
  have hCfar_nn : 0 ≤ C_far := by positivity
  have hsph_bound : ∀ n, |∫ x, ⟪W x, (R_seq n)⁻¹ • x⟫_ℝ
      ∂(euclideanSurfaceMeasure (ball 0 (R_seq n)))| ≤ C_far * (1 / ((n : ℝ) + 1)) := by
    intro n; set R := R_seq n
    have hR : R₀ ≤ R := hR_seq_ge n; have hR_pos : 0 < R := hR_seq_pos n
    have hR1 : 1 ≤ R := by
      have : 0 ≤ max (max R_Ω 0) (2 * ‖y‖) := le_trans (le_max_right R_Ω 0) (le_max_left _ _)
      dsimp [R, R_seq, R₀] at hR ⊢; linarith [Nat.cast_nonneg (α := ℝ) n]
    have hR_ge_2y : 2 * ‖y‖ + 3 ≤ R := by
      have : 2 * ‖y‖ ≤ max (max R_Ω 0) (2 * ‖y‖) := le_max_right _ _
      dsimp [R, R_seq, R₀] at hR ⊢; linarith [Nat.cast_nonneg (α := ℝ) n]
    have hfin_sph : IsFiniteMeasure (euclideanSurfaceMeasure (ball 0 R)) :=
      (isBoundedCkHolderDomain_ball (by norm_num : 2 ≤ 3) le_rfl le_rfl zero_le_one hR_pos
        0).isFiniteMeasure_euclideanSurfaceMeasure
    rw [← Real.norm_eq_abs]; refine (norm_integral_le_integral_norm _).trans ?_
    have hpt : ∀ x ∈ frontier (ball (0 : EuclideanSpace ℝ (Fin 3)) R),
        ‖⟪W x, R⁻¹ • x⟫_ℝ‖ ≤ M_W / R ^ 3 := by
      intro x hx
      rw [frontier_ball (0 : EuclideanSpace ℝ (Fin 3)) hR_pos.ne',
        mem_sphere, dist_zero_right] at hx
      have hxy_ge : R / 2 ≤ ‖x - y‖ := by
        have htri : ‖x‖ ≤ ‖x - y‖ + ‖y‖ := by
          calc ‖x‖ = ‖(x - y) + y‖ := by simp
            _ ≤ ‖x - y‖ + ‖y‖ := norm_add_le _ _
        linarith
      have hxy : x ≠ y := by intro h; rw [h, sub_self, norm_zero] at hxy_ge; linarith
      rcases hdec x (hx ▸ hR1) with ⟨hu_dec, hσ_dec⟩; rw [hx] at hu_dec
      have hnorm_unit : ‖R⁻¹ • x‖ = 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hR_pos, hx, inv_mul_cancel₀ hR_pos.ne']
      rw [Real.norm_eq_abs]; refine (abs_real_inner_le_norm _ _).trans ?_; rw [hnorm_unit, mul_one]
      have hcomp_le : ∀ k : Fin 3, |(W x).ofLp k| ≤ (M_W / 3) / R ^ 3 := fun k ↦ by
        simp only [W, lorentzReciprocalFlux_ofLp_apply]
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        have hMW9 : (M_W / 9) / R ^ 3 =
            (C_dec * (2 * (8 * Real.pi * μ)⁻¹ * 2)) / R ^ 3 +
              ((8 * Real.pi)⁻¹ * (6 * 4) * C_dec) / R ^ 3 := by dsimp [M_W]; ring
        have hterm : ∀ j : Fin 3,
            |newtonianCauchyStress μ u p x j k * (v x).ofLp j -
              newtonianCauchyStress μ v q x j k * (u x).ofLp j| ≤ (M_W / 9) / R ^ 3 := fun j ↦ by
          rw [hMW9]; refine (abs_sub _ _).trans (add_le_add ?_ ?_)
          · have hv_le : |(v x).ofLp j| ≤ (2 * (8 * Real.pi * μ)⁻¹ * 2) / R := by
              rw [stokesletVel_single_ofLp_apply hμ.ne' y x i j, abs_mul,
                abs_of_pos (by positivity : 0 < (8 * Real.pi * μ)⁻¹)]
              have hst := abs_stokesletMatrix_le hxy i j; rw [norm_sub_rev] at hst
              calc (8 * Real.pi * μ)⁻¹ * |stokesletMatrix y x i j|
                  ≤ (8 * Real.pi * μ)⁻¹ * (2 / ‖x - y‖) := by gcongr
                _ ≤ (8 * Real.pi * μ)⁻¹ * (2 / (R / 2)) := by gcongr
                _ = (2 * (8 * Real.pi * μ)⁻¹ * 2) / R := by field_simp
            have hσ_x := hσ_dec j k; rw [hx] at hσ_x; rw [abs_mul]
            calc |newtonianCauchyStress μ u p x j k| * |(v x).ofLp j|
                ≤ (C_dec / R ^ 2) * ((2 * (8 * Real.pi * μ)⁻¹ * 2) / R) := by gcongr
              _ = (C_dec * (2 * (8 * Real.pi * μ)⁻¹ * 2)) / R ^ 3 := by field_simp
          · have hsv_le :
                |newtonianCauchyStress μ v q x j k| ≤ ((8 * Real.pi)⁻¹ * (6 * 4)) / R ^ 2 := by
              rw [newtonianCauchyStress_stokeslet_single hμ.ne' hxy i j k, abs_mul, abs_neg,
                abs_of_pos (by positivity : 0 < (8 * Real.pi)⁻¹)]
              have hst := abs_stressletTensor_le hxy i j k; rw [norm_sub_rev] at hst
              calc (8 * Real.pi)⁻¹ * |stressletTensor y x i j k|
                  ≤ (8 * Real.pi)⁻¹ * (6 / ‖x - y‖ ^ 2) := by gcongr
                _ ≤ (8 * Real.pi)⁻¹ * (6 / (R / 2) ^ 2) := by gcongr
                _ = ((8 * Real.pi)⁻¹ * (6 * 4)) / R ^ 2 := by field_simp; norm_num
            have huj_le : |(u x).ofLp j| ≤ C_dec / R := (PiLp.norm_apply_le (u x) j).trans hu_dec
            rw [abs_mul]
            calc |newtonianCauchyStress μ v q x j k| * |(u x).ofLp j|
                ≤ (((8 * Real.pi)⁻¹ * (6 * 4)) / R ^ 2) * (C_dec / R) := by gcongr
              _ = ((8 * Real.pi)⁻¹ * (6 * 4) * C_dec) / R ^ 3 := by field_simp
        calc ∑ j : Fin 3, |newtonianCauchyStress μ u p x j k * (v x).ofLp j -
              newtonianCauchyStress μ v q x j k * (u x).ofLp j|
            ≤ ∑ _ : Fin 3, ((M_W / 9) / R ^ 3) := Finset.sum_le_sum fun j _ ↦ hterm j
          _ = (M_W / 3) / R ^ 3 := by simp [Finset.sum_const]; ring
      calc ‖W x‖ ≤ ∑ k : Fin 3, |(W x).ofLp k| := norm_euclideanThree_le_sum_abs _
        _ ≤ ∑ _ : Fin 3, ((M_W / 3) / R ^ 3) := Finset.sum_le_sum fun k _ ↦ hcomp_le k
        _ = M_W / R ^ 3 := by simp [Finset.sum_const]; ring
    calc ∫ x, ‖⟪W x, R⁻¹ • x⟫_ℝ‖ ∂(euclideanSurfaceMeasure (ball 0 R))
        ≤ ∫ _, (M_W / R ^ 3) ∂(euclideanSurfaceMeasure (ball 0 R)) := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
            (integrable_const _) ?_
          rw [Filter.EventuallyLE, euclideanSurfaceMeasure_def, show (3 : ℕ) - 1 = 2 by norm_num,
            ae_restrict_iff' isClosed_frontier.measurableSet]
          exact Eventually.of_forall hpt
      _ = (M_W / R ^ 3) * (euclideanSurfaceMeasure (ball 0 R)).real univ := by
          rw [integral_const, smul_eq_mul, mul_comm]
      _ = (M_W / R ^ 3) * (4 * Real.pi * R ^ 2) := by rw [surfaceMeasure_ball_three 0 hR_pos]
      _ = C_far / R := by have hR0 : R ≠ 0 := hR_pos.ne'; dsimp [C_far]; field_simp
      _ ≤ C_far * (1 / ((n : ℝ) + 1)) := by
          rw [mul_one_div]; refine div_le_div_of_nonneg_left hCfar_nn (by positivity) ?_
          have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
          have hm : 0 ≤ max (max R_Ω 0) (2 * ‖y‖) := le_trans (le_max_right R_Ω 0) (le_max_left _ _)
          dsimp [R, R_seq, R₀]; linarith
  have hsph_zero : Tendsto (fun n ↦ ∫ x, ⟪W x, (R_seq n)⁻¹ • x⟫_ℝ
      ∂(euclideanSurfaceMeasure (ball 0 (R_seq n)))) atTop (𝓝 0) :=
    squeeze_zero_norm' (Eventually.of_forall fun n ↦ Real.norm_eq_abs _ ▸ hsph_bound n)
      (by simpa only [one_div, mul_zero] using
        tendsto_one_div_add_atTop_nhds_zero_nat.const_mul C_far)
  have hconst_lim : Tendsto (fun n ↦
      (∫ x, ⟪W x, (R_seq n)⁻¹ • x⟫_ℝ ∂(euclideanSurfaceMeasure (ball 0 (R_seq n)))) -
        ∫ x, ⟪W x, domainOutwardUnitNormal Ω x⟫_ℝ ∂(euclideanSurfaceMeasure Ω)) atTop
      (𝓝 ((1 - stokesSolidAngleWeight Ω y / (8 * Real.pi)) * (u y).ofLp i)) :=
    tendsto_const_nhds.congr' (Eventually.of_forall fun n ↦ (hR_ident (R_seq n) (hR_seq_ge n)).symm)
  have heq_lim := tendsto_nhds_unique hconst_lim (hsph_zero.sub tendsto_const_nhds)
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; linarith [hbdy_ident, heq_lim]

/-- **Somigliana boundary jump identity across an interface $\partial\Omega$.** Combining an
interior Stokes flow $(u^-, p^-)$ on $U_- \supseteq \overline{\Omega}$ and a decaying exterior
Stokes flow $(u^+, p^+)$ on $U_+ \supseteq \Omega^c$ with common viscosity $\mu > 0$, outward unit
normal $\nu_\Omega$, traction jump $[f] = f^+ - f^-$, and velocity jump $[u] = u^+ - u^-$, for
every $y \in \mathbb{R}^3$:
$$-\mu^{-1}\,\mathcal{S}_\Omega[f^+ - f^-](y) - \mathcal{D}_\Omega[u^+ - u^-](y)
= \frac{c_\Omega(y)}{8\pi}\,u^-(y) + \Bigl(1 - \frac{c_\Omega(y)}{8\pi}\Bigr)\,u^+(y).$$ -/
theorem IsBoundedCkHolderDomain.somigliana_jump
    {Ω U_neg U_pos : Set (EuclideanSpace ℝ (Fin 3))} (hΩ : IsBoundedCkHolderDomain 2 0 Ω)
    {μ : ℝ} (hμ : 0 < μ)
    (hU_neg : IsOpen U_neg) (hU_neg_sub : closure Ω ⊆ U_neg)
    (hU_pos : IsOpen U_pos) (hU_pos_sub : Ωᶜ ⊆ U_pos)
    {u_neg u_pos : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {p_neg p_pos : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hu_neg : IsHomogeneousStokesOn U_neg μ u_neg p_neg) (hp_neg : ContDiffOn ℝ 1 p_neg U_neg)
    (hu_pos : IsHomogeneousStokesOn U_pos μ u_pos p_pos) (hp_pos : ContDiffOn ℝ 1 p_pos U_pos)
    (hdecay : ∃ C > 0, ∀ x : EuclideanSpace ℝ (Fin 3), 1 ≤ ‖x‖ →
      ‖u_pos x‖ ≤ C / ‖x‖ ∧
        ∀ i k : Fin 3, |newtonianCauchyStress μ u_pos p_pos x i k| ≤ C / ‖x‖ ^ 2)
    (y : EuclideanSpace ℝ (Fin 3)) :
    let fMinus := newtonianCauchyTraction μ u_neg p_neg (domainOutwardUnitNormal Ω);
    let fPlus := newtonianCauchyTraction μ u_pos p_pos (domainOutwardUnitNormal Ω);
    -μ⁻¹ • stokesSingleLayerPotential Ω (fPlus - fMinus) y -
      stokesDoubleLayerPotential Ω (u_pos - u_neg) y =
      (stokesSolidAngleWeight Ω y / (8 * Real.pi)) • u_neg y +
        (1 - stokesSolidAngleWeight Ω y / (8 * Real.pi)) • u_pos y := by
  intro fMinus fPlus
  have hu_neg' := isHomogeneousStokesOn_iff.mp hu_neg
  have hu_pos' := isHomogeneousStokesOn_iff.mp hu_pos
  have hfr_pos : frontier Ω ⊆ U_pos := fun x hx ↦
    hU_pos_sub (by rw [hΩ.isOpen.frontier_eq] at hx; exact hx.2)
  rw [stokesSingleLayerPotential_sub hΩ
        (continuousOn_newtonianCauchyTraction_frontier hΩ hU_pos hfr_pos μ
          hu_pos'.contDiffOn_vel hp_pos)
        (continuousOn_newtonianCauchyTraction_frontier hΩ hU_neg
          (frontier_subset_closure.trans hU_neg_sub) μ hu_neg'.contDiffOn_vel hp_neg) y,
      stokesDoubleLayerPotential_sub hΩ (hu_pos'.contDiffOn_vel.continuousOn.mono hfr_pos)
        (hu_neg'.contDiffOn_vel.continuousOn.mono (frontier_subset_closure.trans hU_neg_sub)) y,
      smul_sub]
  have hint := hΩ.somigliana_interior hμ hU_neg hU_neg_sub hu_neg hp_neg y
  have hext := hΩ.somigliana_exterior hμ hU_pos hU_pos_sub hu_pos hp_pos hdecay y
  ext i
  have hi_in := congrArg (fun w : EuclideanSpace ℝ (Fin 3) ↦ w.ofLp i) hint
  have hi_ex := congrArg (fun w : EuclideanSpace ℝ (Fin 3) ↦ w.ofLp i) hext
  simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at hi_in hi_ex ⊢
  linarith

/-- **Frontier corollary of the Somigliana jump identity.** At any boundary point
$x_0 \in \partial\Omega$ of a bounded $C^{2,0}$ domain $\Omega \subset \mathbb{R}^3$,
$$-\mu^{-1}\,\mathcal{S}_\Omega[f^+ - f^-](x_0) - \mathcal{D}_\Omega[u^+ - u^-](x_0)
= \frac{1}{2}\bigl(u^-(x_0) + u^+(x_0)\bigr).$$ -/
theorem IsBoundedCkHolderDomain.somigliana_jump_frontier
    {Ω U_neg U_pos : Set (EuclideanSpace ℝ (Fin 3))} (hΩ : IsBoundedCkHolderDomain 2 0 Ω)
    {μ : ℝ} (hμ : 0 < μ)
    (hU_neg : IsOpen U_neg) (hU_neg_sub : closure Ω ⊆ U_neg)
    (hU_pos : IsOpen U_pos) (hU_pos_sub : Ωᶜ ⊆ U_pos)
    {u_neg u_pos : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {p_neg p_pos : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hu_neg : IsHomogeneousStokesOn U_neg μ u_neg p_neg) (hp_neg : ContDiffOn ℝ 1 p_neg U_neg)
    (hu_pos : IsHomogeneousStokesOn U_pos μ u_pos p_pos) (hp_pos : ContDiffOn ℝ 1 p_pos U_pos)
    (hdecay : ∃ C > 0, ∀ x : EuclideanSpace ℝ (Fin 3), 1 ≤ ‖x‖ →
      ‖u_pos x‖ ≤ C / ‖x‖ ∧
        ∀ i k : Fin 3, |newtonianCauchyStress μ u_pos p_pos x i k| ≤ C / ‖x‖ ^ 2)
    {x₀ : EuclideanSpace ℝ (Fin 3)} (hx₀ : x₀ ∈ frontier Ω) :
    let fMinus := newtonianCauchyTraction μ u_neg p_neg (domainOutwardUnitNormal Ω);
    let fPlus := newtonianCauchyTraction μ u_pos p_pos (domainOutwardUnitNormal Ω);
    -μ⁻¹ • stokesSingleLayerPotential Ω (fPlus - fMinus) x₀ -
      stokesDoubleLayerPotential Ω (u_pos - u_neg) x₀ =
      (1 / 2 : ℝ) • (u_neg x₀ + u_pos x₀) := by
  intro fMinus fPlus
  have hj := hΩ.somigliana_jump hμ hU_neg hU_neg_sub hU_pos hU_pos_sub hu_neg hp_neg hu_pos hp_pos
    hdecay x₀
  dsimp only at hj ⊢; rw [hj, stokesSolidAngleWeight_of_mem_frontier hΩ.isOpen hx₀]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hc1 : 4 * Real.pi / (8 * Real.pi) = (1 / 2 : ℝ) := by field_simp; norm_num
  rw [hc1, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, smul_add]

/-- **Two-viscosity interface boundary integral equation.** For a bounded $C^{2,0}$ domain
$\Omega \subset \mathbb{R}^3$, interior viscosity $\mu_1 > 0$, exterior viscosity $\mu_0 > 0$,
viscosity ratio $\lambda = \mu_1 / \mu_0$, interior Stokes solution $(u^-, p^-)$ with viscosity
$\mu_1$, decaying exterior Stokes solution $(u^+, p^+)$ with viscosity $\mu_0$, continuous
interface velocity $u^+ = u^-$ on $\partial\Omega$, and interfacial traction jump
$[f] = f^+ - f^-$, at every boundary point $x_0 \in \partial\Omega$:
$$(\lambda + 1)\,u^-(x_0)
= -\frac{2}{\mu_0}\,\mathcal{S}_\Omega[f^+ - f^-](x_0) +
2(\lambda - 1)\,\mathcal{D}_\Omega[u^-](x_0).$$ -/
theorem IsBoundedCkHolderDomain.twoFluidInterface_integral_eq
    {Ω U_neg U_pos : Set (EuclideanSpace ℝ (Fin 3))} (hΩ : IsBoundedCkHolderDomain 2 0 Ω)
    {μ₀ μ₁ : ℝ} (hμ₀ : 0 < μ₀) (hμ₁ : 0 < μ₁)
    (hU_neg : IsOpen U_neg) (hU_neg_sub : closure Ω ⊆ U_neg)
    (hU_pos : IsOpen U_pos) (hU_pos_sub : Ωᶜ ⊆ U_pos)
    {u_neg u_pos : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {p_neg p_pos : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hu_neg : IsHomogeneousStokesOn U_neg μ₁ u_neg p_neg) (hp_neg : ContDiffOn ℝ 1 p_neg U_neg)
    (hu_pos : IsHomogeneousStokesOn U_pos μ₀ u_pos p_pos) (hp_pos : ContDiffOn ℝ 1 p_pos U_pos)
    (hdecay : ∃ C > 0, ∀ x : EuclideanSpace ℝ (Fin 3), 1 ≤ ‖x‖ →
      ‖u_pos x‖ ≤ C / ‖x‖ ∧
        ∀ i k : Fin 3, |newtonianCauchyStress μ₀ u_pos p_pos x i k| ≤ C / ‖x‖ ^ 2)
    (hvel_cont : ∀ x ∈ frontier Ω, u_pos x = u_neg x)
    {x₀ : EuclideanSpace ℝ (Fin 3)} (hx₀ : x₀ ∈ frontier Ω) :
    let lam : ℝ := μ₁ / μ₀;
    let fJump := newtonianCauchyTraction μ₀ u_pos p_pos (domainOutwardUnitNormal Ω) -
      newtonianCauchyTraction μ₁ u_neg p_neg (domainOutwardUnitNormal Ω);
    (lam + 1) • u_neg x₀ =
      -(2 / μ₀) • stokesSingleLayerPotential Ω fJump x₀ +
        (2 * (lam - 1)) • stokesDoubleLayerPotential Ω u_neg x₀ := by
  intro lam fJump
  have hu_neg' := isHomogeneousStokesOn_iff.mp hu_neg
  have hu_pos' := isHomogeneousStokesOn_iff.mp hu_pos
  let fMinus := newtonianCauchyTraction μ₁ u_neg p_neg (domainOutwardUnitNormal Ω)
  let fPlus := newtonianCauchyTraction μ₀ u_pos p_pos (domainOutwardUnitNormal Ω)
  have hfr_pos : frontier Ω ⊆ U_pos := fun x hx ↦
    hU_pos_sub (by rw [hΩ.isOpen.frontier_eq] at hx; exact hx.2)
  have hS_sub : stokesSingleLayerPotential Ω fJump x₀ =
      stokesSingleLayerPotential Ω fPlus x₀ - stokesSingleLayerPotential Ω fMinus x₀ :=
    stokesSingleLayerPotential_sub hΩ
      (continuousOn_newtonianCauchyTraction_frontier hΩ hU_pos hfr_pos μ₀
        hu_pos'.contDiffOn_vel hp_pos)
      (continuousOn_newtonianCauchyTraction_frontier hΩ hU_neg
        (frontier_subset_closure.trans hU_neg_sub) μ₁ hu_neg'.contDiffOn_vel hp_neg) x₀
  have hD_eq : stokesDoubleLayerPotential Ω u_pos x₀ = stokesDoubleLayerPotential Ω u_neg x₀ := by
    ext i; simp only [stokesDoubleLayerPotential_ofLp_apply]; congr 1
    rw [euclideanSurfaceMeasure_def, show (3 : ℕ) - 1 = 2 by norm_num]
    refine setIntegral_congr_fun isClosed_frontier.measurableSet fun x hx ↦ ?_
    simp [hvel_cont x hx]
  have hint := hΩ.somigliana_interior hμ₁ hU_neg hU_neg_sub hu_neg hp_neg x₀
  have hext := hΩ.somigliana_exterior hμ₀ hU_pos hU_pos_sub hu_pos hp_pos hdecay x₀
  rw [stokesSolidAngleWeight_of_mem_frontier hΩ.isOpen hx₀] at hint hext
  rw [hD_eq, hvel_cont x₀ hx₀] at hext
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hc1 : 4 * Real.pi / (8 * Real.pi) = (1 / 2 : ℝ) := by field_simp; norm_num
  rw [hc1] at hint hext; rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at hext; rw [hS_sub]; ext i
  have hi_in := congrArg (fun w : EuclideanSpace ℝ (Fin 3) ↦ w.ofLp i) hint
  have hi_ex := congrArg (fun w : EuclideanSpace ℝ (Fin 3) ↦ w.ofLp i) hext
  simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at hi_in hi_ex ⊢
  change μ₁⁻¹ * (stokesSingleLayerPotential Ω fMinus x₀).ofLp i +
      (stokesDoubleLayerPotential Ω u_neg x₀).ofLp i = (1 / 2 : ℝ) * (u_neg x₀).ofLp i at hi_in
  change -μ₀⁻¹ * (stokesSingleLayerPotential Ω fPlus x₀).ofLp i -
      (stokesDoubleLayerPotential Ω u_neg x₀).ofLp i = (1 / 2 : ℝ) * (u_neg x₀).ofLp i at hi_ex
  have hμ₀0 : μ₀ ≠ 0 := hμ₀.ne'; have hμ₁0 : μ₁ ≠ 0 := hμ₁.ne'; dsimp [lam]
  have h1 : 2 * μ₀⁻¹ * (stokesSingleLayerPotential Ω fMinus x₀).ofLp i +
      2 * (μ₁ / μ₀) * (stokesDoubleLayerPotential Ω u_neg x₀).ofLp i =
      (μ₁ / μ₀) * (u_neg x₀).ofLp i := by
    calc 2 * μ₀⁻¹ * (stokesSingleLayerPotential Ω fMinus x₀).ofLp i +
          2 * (μ₁ / μ₀) * (stokesDoubleLayerPotential Ω u_neg x₀).ofLp i
        = (2 * (μ₁ / μ₀)) * (μ₁⁻¹ * (stokesSingleLayerPotential Ω fMinus x₀).ofLp i +
            (stokesDoubleLayerPotential Ω u_neg x₀).ofLp i) := by field_simp
      _ = (2 * (μ₁ / μ₀)) * ((1 / 2 : ℝ) * (u_neg x₀).ofLp i) := by rw [hi_in]
      _ = (μ₁ / μ₀) * (u_neg x₀).ofLp i := by ring
  rw [div_eq_mul_inv] at h1 ⊢; linear_combination -h1 - 2 * hi_ex

end TauCeti.PDE
end
