module

public import PaperLib.Analysis.NonlinearParabolicRegularity.FermiChart

import Mathlib.Analysis.Calculus.MeanValue

/-!
# Global Finite Fermi Atlas, Normal-Invariant Partition of Unity, and Metric Extensions

Under standard Lean axioms, global boundary geometry on smooth bounded Euclidean domains
`Ω ⊆ EuclideanSpace ℝ (Fin d)` (`0 < d`):

1. **Interior touching balls** (`exists_interiorTouchingBall_of_isSmoothBoundedDomain`):
   every boundary point `y₀ ∈ frontier Ω` with inward unit normal `ν` admits an interior ball
   `Metric.ball (y₀ + R • ν) R ⊆ Ω`.
2. **Global finite Fermi atlas** (`FermiAtlas`, `exists_fermiAtlas`): finite boundary chart cover,
   normal-invariant smooth compactly supported partition of unity `χ₀, χ₁, ..., χ_M`
   (`∂_ν χ_m = 0` on `frontier Ω`), strictly nested enlarged cutoffs `ψ₀, ψ₁, ..., ψ_M`, global
   smooth boundary barrier `ρ` with `⟪∇ρ, ν⟫ = -1` on `frontier Ω`, and globally Lipschitz
   uniformly elliptic even-in-`z₀` extensions `metricExt m i j` of the chart principal metric.

## Main declarations

* `TauCeti.PDE.exists_interiorTouchingBall_of_isSmoothBoundedDomain`.
* `TauCeti.PDE.FermiAtlas`, `TauCeti.PDE.FermiAtlas.sum_eq_one_on_closure`,
  `TauCeti.PDE.FermiAtlas.psi0_eq_one_on_tsupport_chi0`,
  `TauCeti.PDE.FermiAtlas.psi_eq_one_on_tsupport_chi`,
  `TauCeti.PDE.exists_fermiAtlas`.
-/

public section

noncomputable section

namespace TauCeti.PDE

open PaperLib.Analysis.NonlinearParabolicRegularity

open Filter Set Topology
open scoped ContDiff NNReal

/-! ### Interior touching balls at boundary points -/

section InteriorTouchingBalls

variable {d : ℕ}

/-- Every boundary point of a smooth bounded domain in `ℝᵈ` (`0 < d`) admits an interior touching
Euclidean ball `B(y₀ + R • ν, R) ⊆ Ω`. -/
theorem exists_interiorTouchingBall_of_isSmoothBoundedDomain (hd : 0 < d)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsSmoothBoundedDomain Ω)
    {y₀ ν : EuclideanSpace ℝ (Fin d)} (hν : HasInwardUnitNormalAt Ω ν y₀) :
    ∃ R > 0, Metric.ball (y₀ + R • ν) R ⊆ Ω := by
  have hy₀ : y₀ ∈ frontier Ω := (hasInwardUnitNormalAt_iff.mp hν).1
  obtain ⟨C, hC, -, -⟩ :=
    exists_fermiChart hd hΩ hy₀ (1 / 2) 3 (by norm_num) (by norm_num) (by norm_num)
  have hν_eq : ν = C.normalAt 0 := by
    have h0 :=
      C.hasInwardUnitNormalAt_zero 0 (zero_mem_fermiBox C.r₀_pos C.ρ₀_pos) axialCoord_zero
    rw [cylCrossProj_zero, C.toFun_zero, hC] at h0
    exact hasInwardUnitNormalAt_unique_of_isSmoothBoundedDomain hΩ hν h0
  let g : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ axialCoord (C.invFun y)
  have hg_cd : ContDiffOn ℝ ∞ g (C.toFun '' fermiBox C.r₀ C.ρ₀) := by
    have hax : ContDiff ℝ ∞ (axialCoord (n := d)) := by
      have heq : axialCoord (n := d) = fun w ↦ (cylSplitEquiv hd w).2 := funext fun _ ↦ by simp
      rw [heq]; exact contDiff_snd.comp (cylSplitEquiv hd).contDiff
    exact hax.comp_contDiffOn C.contDiffOn_invFun
  have hy₀_mem : y₀ ∈ C.toFun '' fermiBox C.r₀ C.ρ₀ :=
    ⟨0, zero_mem_fermiBox C.r₀_pos C.ρ₀_pos, by rw [C.toFun_zero, hC]⟩
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp C.open_target y₀ hy₀_mem
  have hcl_sub : Metric.closedBall y₀ (δ / 2) ⊆ C.toFun '' fermiBox C.r₀ C.ρ₀ :=
    (Metric.closedBall_subset_ball (half_lt_self hδ_pos)).trans hδ_sub
  have hfd_cd : ContDiffOn ℝ 1 (fderiv ℝ g) (Metric.ball y₀ δ) :=
    (hg_cd.mono hδ_sub).fderiv_of_isOpen Metric.isOpen_ball (m := 1) (by simp)
  have hnorm_cont : ContinuousOn (fun y ↦ ‖fderiv ℝ (fderiv ℝ g) y‖)
      (Metric.closedBall y₀ (δ / 2)) :=
    ((hfd_cd.continuousOn_fderiv_of_isOpen Metric.isOpen_ball le_rfl).mono
      (Metric.closedBall_subset_ball (half_lt_self hδ_pos))).norm
  obtain ⟨y_max, -, hy_max⟩ := (isCompact_closedBall y₀ (δ / 2)).exists_isMaxOn
    ⟨y₀, Metric.mem_closedBall_self (half_pos hδ_pos).le⟩ hnorm_cont
  let L : ℝ := max (‖fderiv ℝ (fderiv ℝ g) y_max‖) 0
  have hL_nonneg : 0 ≤ L := le_max_right _ _
  have hfd_lip : ∀ y ∈ Metric.closedBall y₀ (δ / 2),
      ‖fderiv ℝ g y - fderiv ℝ g y₀‖ ≤ L * ‖y - y₀‖ := fun y hy ↦ by
    have hconv : Convex ℝ (Metric.closedBall y₀ (δ / 2)) := convex_closedBall y₀ (δ / 2)
    have hdiff : ∀ z ∈ Metric.closedBall y₀ (δ / 2),
        DifferentiableWithinAt ℝ (fderiv ℝ g) (Metric.closedBall y₀ (δ / 2)) z := fun z hz ↦
      ((hfd_cd z (Metric.closedBall_subset_ball (half_lt_self hδ_pos) hz)).contDiffAt
        (Metric.isOpen_ball.mem_nhds (Metric.closedBall_subset_ball (half_lt_self hδ_pos) hz))
        |>.differentiableAt one_ne_zero).differentiableWithinAt
    have huniq_on : UniqueDiffOn ℝ (Metric.closedBall y₀ (δ / 2)) :=
      uniqueDiffOn_convex hconv (by
        rw [interior_closedBall y₀ (half_pos hδ_pos).ne']
        exact Metric.nonempty_ball.mpr (half_pos hδ_pos))
    have hbound : ∀ z ∈ Metric.closedBall y₀ (δ / 2),
        ‖fderivWithin ℝ (fderiv ℝ g) (Metric.closedBall y₀ (δ / 2)) z‖ ≤ L := fun z hz ↦ by
      have hz_ball := Metric.closedBall_subset_ball (half_lt_self hδ_pos) hz
      have hfd_at := ((hfd_cd z hz_ball).contDiffAt (Metric.isOpen_ball.mem_nhds hz_ball)
        |>.differentiableAt one_ne_zero).hasFDerivAt
      rw [hfd_at.hasFDerivWithinAt.fderivWithin (huniq_on z hz)]
      exact (hy_max hz).trans (le_max_left _ _)
    exact hconv.norm_image_sub_le_of_norm_fderivWithin_le hdiff hbound
      (Metric.mem_closedBall_self (half_pos hδ_pos).le) hy
  have hg0 : g y₀ = 0 := by
    have h1 := C.left_inv 0 (zero_mem_fermiBox C.r₀_pos C.ρ₀_pos)
    rw [C.toFun_zero, hC] at h1
    simp [g, h1]
  have hgrad0 : gradient g y₀ = ν := by
    have h1 := C.gradient_axialCoord_invFun 0 (zero_mem_fermiBox C.r₀_pos C.ρ₀_pos)
    rwa [C.toFun_zero, hC, cylCrossProj_zero, ← hν_eq] at h1
  have htaylor : ∀ y ∈ Metric.closedBall y₀ (δ / 2),
      inner ℝ ν (y - y₀) - L * ‖y - y₀‖ ^ 2 ≤ g y := fun y hy ↦ by
    let ψ : ℝ → ℝ := fun t ↦ g (y₀ + t • (y - y₀)) - t * inner ℝ ν (y - y₀)
    have hseg : ∀ t ∈ Icc (0 : ℝ) 1, y₀ + t • (y - y₀) ∈ Metric.closedBall y₀ (δ / 2) :=
      fun t ht ↦ by
        rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg ht.1]
        have hy_le : ‖y - y₀‖ ≤ δ / 2 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hy
        nlinarith [ht.1, ht.2, norm_nonneg (y - y₀)]
    have hψ_deriv : ∀ t ∈ Icc (0 : ℝ) 1,
        HasDerivAt ψ (fderiv ℝ g (y₀ + t • (y - y₀)) (y - y₀) - inner ℝ ν (y - y₀)) t := by
      intro t ht
      have hmem := hseg t ht
      have hgd : HasFDerivAt g (fderiv ℝ g (y₀ + t • (y - y₀))) (y₀ + t • (y - y₀)) :=
        ((hg_cd _ (hcl_sub hmem)).contDiffAt (C.open_target.mem_nhds (hcl_sub hmem))
          |>.differentiableAt (by simp)).hasFDerivAt
      have hlin : HasDerivAt (fun s : ℝ ↦ y₀ + s • (y - y₀)) (y - y₀) t := by
        simpa using ((hasDerivAt_id t).smul_const (y - y₀)).const_add y₀
      have h2 : HasDerivAt (fun s : ℝ ↦ s * inner ℝ ν (y - y₀)) (inner ℝ ν (y - y₀)) t := by
        simpa using (hasDerivAt_id t).mul_const (inner ℝ ν (y - y₀))
      exact (hgd.comp_hasDerivAt t hlin).sub h2
    have hψ_bound : ∀ t ∈ Icc (0 : ℝ) 1,
        ‖derivWithin ψ (Icc 0 1) t‖ ≤ L * ‖y - y₀‖ ^ 2 := fun t ht ↦ by
      have hmem := hseg t ht
      rw [(hψ_deriv t ht).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one t ht)]
      have hnu_fd : inner ℝ ν (y - y₀) = fderiv ℝ g y₀ (y - y₀) := by
        rw [← hgrad0, gradient, InnerProductSpace.toDual_symm_apply]
      rw [hnu_fd]
      change ‖(fderiv ℝ g (y₀ + t • (y - y₀)) - fderiv ℝ g y₀) (y - y₀)‖ ≤ L * ‖y - y₀‖ ^ 2
      calc ‖(fderiv ℝ g (y₀ + t • (y - y₀)) - fderiv ℝ g y₀) (y - y₀)‖
          ≤ ‖fderiv ℝ g (y₀ + t • (y - y₀)) - fderiv ℝ g y₀‖ * ‖y - y₀‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ (L * ‖(y₀ + t • (y - y₀)) - y₀‖) * ‖y - y₀‖ := by gcongr; exact hfd_lip _ hmem
        _ = L * (t * ‖y - y₀‖) * ‖y - y₀‖ := by
            rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
        _ ≤ L * (1 * ‖y - y₀‖) * ‖y - y₀‖ := by gcongr; exact ht.2
        _ = L * ‖y - y₀‖ ^ 2 := by ring
    have hmv := Convex.norm_image_sub_le_of_norm_derivWithin_le (s := Icc (0 : ℝ) 1)
      (C := L * ‖y - y₀‖ ^ 2)
      (fun t ht ↦ (hψ_deriv t ht).differentiableAt.differentiableWithinAt)
      hψ_bound (convex_Icc 0 1) ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
    have hψ0 : ψ 0 = 0 := by simp [ψ, hg0]
    have hψ1 : ψ 1 = g y - inner ℝ ν (y - y₀) := by simp [ψ]
    rw [hψ1, hψ0, sub_zero, Real.norm_eq_abs] at hmv
    have h10 : ‖(1 : ℝ) - 0‖ = 1 := by norm_num
    rw [h10, mul_one] at hmv
    linarith [(abs_le.mp hmv).1]
  let R : ℝ := min (δ / 4) (1 / (2 * (L + 1)))
  have hR_pos : 0 < R := lt_min (by positivity) (by positivity)
  refine ⟨R, hR_pos, fun y hy ↦ ?_⟩
  rw [Metric.mem_ball, dist_eq_norm] at hy
  have hν_norm : ‖ν‖ = 1 := (hasInwardUnitNormalAt_iff.mp hν).2.1
  have hy_cl : y ∈ Metric.closedBall y₀ (δ / 2) := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    calc ‖y - y₀‖ = ‖(y - (y₀ + R • ν)) + R • ν‖ := by congr 1; abel
      _ ≤ ‖y - (y₀ + R • ν)‖ + ‖R • ν‖ := norm_add_le _ _
      _ ≤ R + R := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR_pos, hν_norm, mul_one]; linarith
      _ ≤ δ / 2 := by linarith [min_le_left (δ / 4) (1 / (2 * (L + 1)))]
  have hsq_lt : ‖y - (y₀ + R • ν)‖ ^ 2 < R ^ 2 :=
    sq_lt_sq' (by linarith [norm_nonneg (y - (y₀ + R • ν))]) hy
  have hexpand : ‖y - (y₀ + R • ν)‖ ^ 2 =
      ‖y - y₀‖ ^ 2 - 2 * R * inner ℝ ν (y - y₀) + R ^ 2 := by
    rw [show y - (y₀ + R • ν) = (y - y₀) - R • ν by abel, norm_sub_sq_real,
      inner_smul_right, real_inner_comm (y - y₀) ν, norm_smul, Real.norm_eq_abs,
      abs_of_pos hR_pos, hν_norm, mul_one]
    ring
  have hinner_gt : ‖y - y₀‖ ^ 2 < 2 * R * inner ℝ ν (y - y₀) := by linarith
  have hR_bound : 2 * R * L < 1 := by
    have h1 : R ≤ 1 / (2 * (L + 1)) := min_le_right _ _
    have h2 : 2 * R * (L + 1) ≤ 1 := by
      have hpos : 0 < 2 * (L + 1) := by positivity
      calc 2 * R * (L + 1) = R * (2 * (L + 1)) := by ring
        _ ≤ (1 / (2 * (L + 1))) * (2 * (L + 1)) := by gcongr
        _ = 1 := by field_simp [hpos.ne']
    linarith
  have hpos_norm : 0 < ‖y - y₀‖ := by
    refine norm_pos_iff.mpr fun h0 ↦ ?_
    have hy_eq : y = y₀ := sub_eq_zero.mp h0
    rw [hy_eq] at hy
    have hdist : ‖y₀ - (y₀ + R • ν)‖ = R := by
      rw [show y₀ - (y₀ + R • ν) = -(R • ν) by abel, norm_neg, norm_smul, Real.norm_eq_abs,
        abs_of_pos hR_pos, hν_norm, mul_one]
    linarith
  have hg_pos : 0 < g y := by
    have h1 := htaylor y hy_cl
    have h2 : 2 * R * L * ‖y - y₀‖ ^ 2 < ‖y - y₀‖ ^ 2 := by nlinarith [sq_pos_of_pos hpos_norm]
    have h3 : 2 * R * (L * ‖y - y₀‖ ^ 2) < 2 * R * inner ℝ ν (y - y₀) := by linarith
    have h4 : L * ‖y - y₀‖ ^ 2 < inner ℝ ν (y - y₀) := by nlinarith
    linarith
  have hy_tgt := hcl_sub hy_cl
  rw [← C.right_inv y hy_tgt]
  exact (C.mem_domain_iff _ (C.invFun_mapsTo y hy_tgt)).mpr hg_pos

end InteriorTouchingBalls

/-! ### Global finite Fermi atlas, normal-invariant partition of unity, and metric extensions -/

section GlobalFermiAtlas

variable {d : ℕ}

/-- Smooth pushforward of a `fermiBoxBump` through a `FermiChart` onto `ℝᵈ`. -/
private def pushChartBump {hd : 0 < d} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (C : FermiChart hd Ω) {r₁ r₂ ρ₁ ρ₂ : ℝ} (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂)
    (hρ₁ : 0 < ρ₁) (hρ₁₂ : ρ₁ < ρ₂) (y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  @ite _ (y ∈ C.toFun '' fermiBox C.r₀ C.ρ₀) (Classical.dec _)
    (fermiBoxBump r₁ r₂ ρ₁ ρ₂ hr₁ hr₁₂ hρ₁ hρ₁₂ (C.invFun y)) 0

private lemma pushChartBump_of_mem {hd : 0 < d} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (C : FermiChart hd Ω) {r₁ r₂ ρ₁ ρ₂ : ℝ} (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂)
    (hρ₁ : 0 < ρ₁) (hρ₁₂ : ρ₁ < ρ₂) {y : EuclideanSpace ℝ (Fin d)}
    (hy : y ∈ C.toFun '' fermiBox C.r₀ C.ρ₀) :
    pushChartBump C hr₁ hr₁₂ hρ₁ hρ₁₂ y =
      fermiBoxBump r₁ r₂ ρ₁ ρ₂ hr₁ hr₁₂ hρ₁ hρ₁₂ (C.invFun y) := by
  simp [pushChartBump, hy]

private lemma pushChartBump_of_not_mem {hd : 0 < d} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (C : FermiChart hd Ω) {r₁ r₂ ρ₁ ρ₂ : ℝ} (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂)
    (hρ₁ : 0 < ρ₁) (hρ₁₂ : ρ₁ < ρ₂) {y : EuclideanSpace ℝ (Fin d)}
    (hy : y ∉ C.toFun '' fermiBox C.r₀ C.ρ₀) :
    pushChartBump C hr₁ hr₁₂ hρ₁ hρ₁₂ y = 0 := by
  simp [pushChartBump, hy]

private lemma pushChartBump_props {hd : 0 < d} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsSmoothBoundedDomain Ω) (C : FermiChart hd Ω) {r₁ r₂ ρ₁ ρ₂ : ℝ}
    (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂) (hr₂ : r₂ < C.r₀)
    (hρ₁ : 0 < ρ₁) (hρ₁₂ : ρ₁ < ρ₂) (hρ₂ : ρ₂ < C.ρ₀) :
    let g := pushChartBump C hr₁ hr₁₂ hρ₁ hρ₁₂
    ContDiff ℝ ∞ g ∧
    HasCompactSupport g ∧
    (∀ y, g y ∈ Icc 0 1) ∧
    tsupport g ⊆ C.toFun '' closedFermiBox r₂ ρ₂ ∧
    (∀ z ∈ closedFermiBox r₁ ρ₁, g (C.toFun z) = 1) ∧
    (∀ y ∈ frontier Ω, ∀ ν, HasInwardUnitNormalAt Ω ν y → inner ℝ (gradient g y) ν = 0) := by
  intro g
  let b := fermiBoxBump (d := d) r₁ r₂ ρ₁ ρ₂ hr₁ hr₁₂ hρ₁ hρ₁₂
  let K := C.toFun '' closedFermiBox r₂ ρ₂
  have hK_compact : IsCompact K :=
    (isCompact_closedFermiBox hd r₂ ρ₂).image_of_continuousOn
      (C.contDiffOn_toFun.continuousOn.mono (closedFermiBox_subset_fermiBox hr₂ hρ₂))
  have hK_sub : K ⊆ C.toFun '' fermiBox C.r₀ C.ρ₀ :=
    Set.image_mono (closedFermiBox_subset_fermiBox hr₂ hρ₂)
  have hzero_out : ∀ y ∉ K, g y = 0 := fun y hyK ↦ by
    by_cases hyW : y ∈ C.toFun '' fermiBox C.r₀ C.ρ₀
    · rw [show g y = b (C.invFun y) from pushChartBump_of_mem C hr₁ hr₁₂ hρ₁ hρ₁₂ hyW]
      by_contra hne
      have hmem : C.invFun y ∈ tsupport b := subset_closure hne
      have hbox : C.invFun y ∈ closedFermiBox r₂ ρ₂ :=
        tsupport_fermiBoxBump_subset hr₁ hr₁₂ hρ₁ hρ₁₂ hmem
      exact hyK ⟨C.invFun y, hbox, C.right_inv y hyW⟩
    · exact pushChartBump_of_not_mem C hr₁ hr₁₂ hρ₁ hρ₁₂ hyW
  have htsupp : tsupport g ⊆ K :=
    closure_minimal (fun y hy ↦ by_contra fun hyK ↦ hy (hzero_out y hyK)) hK_compact.isClosed
  have hcd : ContDiff ℝ ∞ g := by
    rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hyW : y ∈ C.toFun '' fermiBox C.r₀ C.ρ₀
    · have heq : g =ᶠ[𝓝 y] fun w ↦ b (C.invFun w) := by
        filter_upwards [C.open_target.mem_nhds hyW] with w hw
        exact pushChartBump_of_mem C hr₁ hr₁₂ hρ₁ hρ₁₂ hw
      have hinv_at : ContDiffAt ℝ ∞ C.invFun y :=
        (C.contDiffOn_invFun y hyW).contDiffAt (C.open_target.mem_nhds hyW)
      exact (((contDiff_fermiBoxBump hd hr₁ hr₁₂ hρ₁ hρ₁₂).contDiffAt.comp y hinv_at)
        ).congr_of_eventuallyEq heq
    · have hyK : y ∉ K := fun h ↦ hyW (hK_sub h)
      have heq : g =ᶠ[𝓝 y] 0 := by
        filter_upwards [hK_compact.isClosed.isOpen_compl.mem_nhds hyK] with w hw
        exact hzero_out w hw
      exact contDiffAt_const.congr_of_eventuallyEq heq
  have hmemIcc : ∀ y, g y ∈ Icc 0 1 := fun y ↦ by
    by_cases hyW : y ∈ C.toFun '' fermiBox C.r₀ C.ρ₀
    · rw [show g y = b (C.invFun y) from pushChartBump_of_mem C hr₁ hr₁₂ hρ₁ hρ₁₂ hyW]
      exact fermiBoxBump_mem_Icc hr₁ hr₁₂ hρ₁ hρ₁₂ _
    · rw [show g y = 0 from pushChartBump_of_not_mem C hr₁ hr₁₂ hρ₁ hρ₁₂ hyW]
      exact ⟨le_rfl, zero_le_one⟩
  have hEq1 : ∀ z ∈ closedFermiBox r₁ ρ₁, g (C.toFun z) = 1 := fun z hz ↦ by
    have hz_box : z ∈ fermiBox C.r₀ C.ρ₀ :=
      closedFermiBox_subset_fermiBox (hr₁₂.trans hr₂) (hρ₁₂.trans hρ₂) hz
    have hyW : C.toFun z ∈ C.toFun '' fermiBox C.r₀ C.ρ₀ := ⟨z, hz_box, rfl⟩
    rw [show g (C.toFun z) = b (C.invFun (C.toFun z)) from
      pushChartBump_of_mem C hr₁ hr₁₂ hρ₁ hρ₁₂ hyW, C.left_inv z hz_box]
    exact fermiBoxBump_eq_one hr₁ hr₁₂ hρ₁ hρ₁₂ hz
  have hnorm_zero : ∀ y ∈ frontier Ω, ∀ ν, HasInwardUnitNormalAt Ω ν y →
      inner ℝ (gradient g y) ν = 0 := fun y hyf ν hν ↦ by
    by_cases hyK : y ∈ K
    · have hyW := hK_sub hyK
      let z := C.invFun y
      have hz_box : z ∈ fermiBox C.r₀ C.ρ₀ := C.invFun_mapsTo y hyW
      have hy_eq : C.toFun z = y := C.right_inv y hyW
      have hz0 : axialCoord z = 0 := (C.mem_frontier_iff z hz_box).mp (by rwa [hy_eq])
      have hν_eq : ν = C.normalAt (cylCrossProj z) := by
        have h0 := C.hasInwardUnitNormalAt_zero z hz_box hz0
        rw [hy_eq] at h0
        exact hasInwardUnitNormalAt_unique_of_isSmoothBoundedDomain hΩ hν h0
      have heq : g =ᶠ[𝓝 y] fun w ↦ b (C.invFun w) := by
        filter_upwards [C.open_target.mem_nhds hyW] with w hw
        exact pushChartBump_of_mem C hr₁ hr₁₂ hρ₁ hρ₁₂ hw
      have hinv_d : HasFDerivAt C.invFun (fderiv ℝ C.invFun y) y :=
        (((C.contDiffOn_invFun y hyW).contDiffAt
          (C.open_target.mem_nhds hyW)).differentiableAt (by simp)).hasFDerivAt
      have hb_d : HasFDerivAt b (fderiv ℝ b z) z :=
        ((contDiff_fermiBoxBump hd hr₁ hr₁₂ hρ₁ hρ₁₂).differentiable (by simp) z).hasFDerivAt
      have hg_fd : fderiv ℝ g y = (fderiv ℝ b z).comp (fderiv ℝ C.invFun y) := by
        rw [heq.fderiv_eq]; exact (hb_d.comp y hinv_d).fderiv
      rw [gradient, InnerProductSpace.toDual_symm_apply, hg_fd, ContinuousLinearMap.comp_apply,
        hν_eq, ← hy_eq, C.fderiv_invFun_normalAt z hz_box]
      exact fderiv_fermiBoxBump_e0 hd hr₁ hr₁₂ hρ₁ hρ₁₂ (by simp [hz0, hr₁])
    · have heq : g =ᶠ[𝓝 y] 0 := by
        filter_upwards [hK_compact.isClosed.isOpen_compl.mem_nhds hyK] with w hw
        exact hzero_out w hw
      rw [gradient, heq.fderiv_eq]; simp
  exact ⟨hcd, hK_compact.of_isClosed_subset isClosed_closure htsupp, hmemIcc, htsupp, hEq1,
    hnorm_zero⟩

/-- Global finite Fermi atlas for a domain `Ω ⊆ ℝᵈ` (`0 < d`): boundary charts,
normal-invariant smooth partition of unity `χ₀, χ_m`, strictly nested enlarged cutoffs `ψ₀, ψ_m`,
global smooth boundary barrier `ρ` with `⟪∇ρ, ν⟫ = -1` on `frontier Ω`, and globally Lipschitz
uniformly elliptic even-in-`z₀` extensions `metricExt m i j` of the chart principal metric. -/
structure FermiAtlas (hd : 0 < d) (Ω : Set (EuclideanSpace ℝ (Fin d))) where
  /-- Number of boundary Fermi charts covering `frontier Ω`. -/
  numCharts : ℕ
  /-- Boundary Fermi charts covering `frontier Ω`. -/
  chart : Fin numCharts → FermiChart hd Ω
  /-- Interior partition-of-unity function supported compactly in `Ω`. -/
  chi0 : EuclideanSpace ℝ (Fin d) → ℝ
  /-- Enlarged interior cutoff equal to `1` near `tsupport chi0`. -/
  psi0 : EuclideanSpace ℝ (Fin d) → ℝ
  /-- Boundary partition-of-unity functions with zero normal derivative on `frontier Ω`. -/
  chi : Fin numCharts → EuclideanSpace ℝ (Fin d) → ℝ
  /-- Enlarged boundary cutoffs equal to `1` near `tsupport (chi m)`. -/
  psi : Fin numCharts → EuclideanSpace ℝ (Fin d) → ℝ
  /-- Even smooth cutoff on `fermiBox` used to blend the chart metric into the identity. -/
  theta : Fin numCharts → EuclideanSpace ℝ (Fin d) → ℝ
  /-- Global smooth compactly supported boundary barrier with `⟪∇barrier, ν⟫ = -1`. -/
  barrier : EuclideanSpace ℝ (Fin d) → ℝ
  /-- Globally Lipschitz uniformly elliptic even-in-`z₀` extension of the chart principal metric. -/
  metricExt : Fin numCharts → Fin d → Fin d → EuclideanSpace ℝ (Fin d) → ℝ
  /-- `chi0` is smooth on `ℝᵈ`. -/
  contDiff_chi0 : ContDiff ℝ ∞ chi0
  /-- `chi0` has compact support. -/
  hasCompactSupport_chi0 : HasCompactSupport chi0
  /-- `chi0` takes values in `[0, 1]`. -/
  chi0_mem_Icc : ∀ y, chi0 y ∈ Icc 0 1
  /-- The topological support of `chi0` is contained in `Ω`. -/
  tsupport_chi0_subset : tsupport chi0 ⊆ Ω
  /-- `psi0` is smooth on `ℝᵈ`. -/
  contDiff_psi0 : ContDiff ℝ ∞ psi0
  /-- `psi0` has compact support. -/
  hasCompactSupport_psi0 : HasCompactSupport psi0
  /-- `psi0` takes values in `[0, 1]`. -/
  psi0_mem_Icc : ∀ y, psi0 y ∈ Icc 0 1
  /-- The topological support of `psi0` is contained in `Ω`. -/
  tsupport_psi0_subset : tsupport psi0 ⊆ Ω
  /-- `psi0` equals `1` on a neighborhood of every point in `tsupport chi0`. -/
  psi0_eventuallyEq_one : ∀ y ∈ tsupport chi0, psi0 =ᶠ[𝓝 y] 1
  /-- Each boundary cutoff `chi m` is smooth on `ℝᵈ`. -/
  contDiff_chi : ∀ m, ContDiff ℝ ∞ (chi m)
  /-- Each boundary cutoff `chi m` has compact support. -/
  hasCompactSupport_chi : ∀ m, HasCompactSupport (chi m)
  /-- Each boundary cutoff `chi m` takes values in `[0, 1]`. -/
  chi_mem_Icc : ∀ m y, chi m y ∈ Icc 0 1
  /-- `tsupport (chi m)` lies inside the half-size closed Fermi box image of `chart m`. -/
  tsupport_chi_subset : ∀ m,
    tsupport (chi m) ⊆
      (chart m).toFun '' closedFermiBox ((chart m).r₀ / 2) ((chart m).ρ₀ / 2)
  /-- Each `chi m` has vanishing inward normal derivative on `frontier Ω`. -/
  chi_normal_deriv_zero : ∀ m, ∀ y ∈ frontier Ω, ∀ ν,
    HasInwardUnitNormalAt Ω ν y → inner ℝ (gradient (chi m) y) ν = 0
  /-- Each enlarged boundary cutoff `psi m` is smooth on `ℝᵈ`. -/
  contDiff_psi : ∀ m, ContDiff ℝ ∞ (psi m)
  /-- Each enlarged boundary cutoff `psi m` has compact support. -/
  hasCompactSupport_psi : ∀ m, HasCompactSupport (psi m)
  /-- Each enlarged boundary cutoff `psi m` takes values in `[0, 1]`. -/
  psi_mem_Icc : ∀ m y, psi m y ∈ Icc 0 1
  /-- `tsupport (psi m)` lies inside the three-quarter-size closed Fermi box image of `chart m`. -/
  tsupport_psi_subset : ∀ m,
    tsupport (psi m) ⊆
      (chart m).toFun '' closedFermiBox (3 * (chart m).r₀ / 4) (3 * (chart m).ρ₀ / 4)
  /-- Each `psi m` equals `1` on a neighborhood of every point in `tsupport (chi m)`. -/
  psi_eventuallyEq_one : ∀ m, ∀ y ∈ tsupport (chi m), psi m =ᶠ[𝓝 y] 1
  /-- Each `psi m` has vanishing inward normal derivative on `frontier Ω`. -/
  psi_normal_deriv_zero : ∀ m, ∀ y ∈ frontier Ω, ∀ ν,
    HasInwardUnitNormalAt Ω ν y → inner ℝ (gradient (psi m) y) ν = 0
  /-- Each chart metric blending cutoff `theta m` is smooth on `ℝᵈ`. -/
  contDiff_theta : ∀ m, ContDiff ℝ ∞ (theta m)
  /-- Each `theta m` takes values in `[0, 1]`. -/
  theta_mem_Icc : ∀ m z, theta m z ∈ Icc 0 1
  /-- Each `theta m` is even in coordinate `0`. -/
  theta_even : ∀ m z, theta m (reflectCoord0 hd z) = theta m z
  /-- `theta m` equals `1` on the three-quarter-size closed Fermi box of `chart m`. -/
  theta_eq_one_on_psi : ∀ m z,
    z ∈ closedFermiBox (3 * (chart m).r₀ / 4) (3 * (chart m).ρ₀ / 4) → theta m z = 1
  /-- `tsupport (theta m)` lies inside the seven-eighths-size closed Fermi box of `chart m`. -/
  tsupport_theta_subset : ∀ m,
    tsupport (theta m) ⊆ closedFermiBox (7 * (chart m).r₀ / 8) (7 * (chart m).ρ₀ / 8)
  /-- `chi0 + ∑ m, chi m` equals `1` on a neighborhood of every point of `closure Ω`. -/
  sum_eq_one_nhds_closure : ∀ y ∈ closure Ω, ∀ᶠ w in 𝓝 y, chi0 w + ∑ m, chi m w = 1
  /-- The global boundary barrier `barrier` is smooth on `ℝᵈ`. -/
  contDiff_barrier : ContDiff ℝ ∞ barrier
  /-- The global boundary barrier `barrier` has compact support. -/
  hasCompactSupport_barrier : HasCompactSupport barrier
  /-- The inward normal derivative of `barrier` equals `-1` on `frontier Ω`. -/
  barrier_normal_deriv : ∀ y ∈ frontier Ω, ∀ ν,
    HasInwardUnitNormalAt Ω ν y → inner ℝ (gradient barrier y) ν = -1
  /-- `metricExt m` is symmetric in its coordinate indices `(i, j)`. -/
  metricExt_symm : ∀ m i j z, metricExt m i j z = metricExt m j i z
  /-- `metricExt m i j` is even in coordinate `0`. -/
  metricExt_even : ∀ m i j z, metricExt m i j (reflectCoord0 hd z) = metricExt m i j z
  /-- `metricExt m` is block-diagonal with `(0, j)` entry `δ_{0 j}`. -/
  metricExt_block_diag : ∀ m j z,
    metricExt m ⟨0, hd⟩ j z = if j = ⟨0, hd⟩ then 1 else 0
  /-- Uniform lower ellipticity bound `(1 / 2) ‖ξ‖²` for `metricExt m`. -/
  metricExt_elliptic : ∀ m z, ∀ ξ : EuclideanSpace ℝ (Fin d),
    (1 / 2 : ℝ) * ‖ξ‖ ^ 2 ≤ ∑ i : Fin d, ∑ j : Fin d, metricExt m i j z * ξ i * ξ j
  /-- Uniform upper quadratic bound `3 ‖ξ‖²` for `metricExt m`. -/
  metricExt_upper : ∀ m z, ∀ ξ : EuclideanSpace ℝ (Fin d),
    ∑ i : Fin d, ∑ j : Fin d, metricExt m i j z * ξ i * ξ j ≤ 3 * ‖ξ‖ ^ 2
  /-- Uniform global Lipschitz constant across all charts and matrix entries of `metricExt`. -/
  metricExt_lipschitz : ∃ L : ℝ≥0, ∀ m i j, LipschitzWith L (metricExt m i j)
  /-- Uniform global supremum bound across all charts and matrix entries of `metricExt`. -/
  metricExt_bounded : ∃ B : ℝ, 0 ≤ B ∧ ∀ m i j z, |metricExt m i j z| ≤ B
  /-- On the upper three-quarter-size Fermi box, `metricExt m` matches the chart metric. -/
  metricExt_eq_on_psi : ∀ m i j z,
    z ∈ closedFermiBox (3 * (chart m).r₀ / 4) (3 * (chart m).ρ₀ / 4) → 0 ≤ axialCoord z →
      metricExt m i j z =
        inner ℝ (gradient (fun y ↦ (chart m).invFun y i) ((chart m).toFun z))
          (gradient (fun y ↦ (chart m).invFun y j) ((chart m).toFun z))

/-- Partition of unity sums to `1` pointwise on `closure Ω`. -/
theorem FermiAtlas.sum_eq_one_on_closure {hd : 0 < d}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (A : FermiAtlas hd Ω)
    {y : EuclideanSpace ℝ (Fin d)} (hy : y ∈ closure Ω) :
    A.chi0 y + ∑ m, A.chi m y = 1 :=
  (A.sum_eq_one_nhds_closure y hy).self_of_nhds

/-- The enlarged interior cutoff `psi0` equals `1` on `tsupport chi0`. -/
theorem FermiAtlas.psi0_eq_one_on_tsupport_chi0 {hd : 0 < d}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (A : FermiAtlas hd Ω)
    {y : EuclideanSpace ℝ (Fin d)} (hy : y ∈ tsupport A.chi0) :
    A.psi0 y = 1 :=
  (A.psi0_eventuallyEq_one y hy).self_of_nhds

/-- Each enlarged boundary cutoff `psi m` equals `1` on `tsupport (chi m)`. -/
theorem FermiAtlas.psi_eq_one_on_tsupport_chi {hd : 0 < d}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (A : FermiAtlas hd Ω) (m : Fin A.numCharts)
    {y : EuclideanSpace ℝ (Fin d)} (hy : y ∈ tsupport (A.chi m)) :
    A.psi m y = 1 :=
  (A.psi_eventuallyEq_one m y hy).self_of_nhds

/-- Compactly supported smooth function plus a constant is globally bounded and Lipschitz. -/
private lemma exists_lipschitz_bounded_of_contDiff_eq_const_outside_compact
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {g : E → ℝ} {c : ℝ} {K : Set E} (hg : ContDiff ℝ 1 g) (hK : IsCompact K)
    (hout : ∀ x ∉ K, g x = c) :
    (∃ L : ℝ≥0, LipschitzWith L g) ∧ (∃ B : ℝ, 0 ≤ B ∧ ∀ x, |g x| ≤ B) := by
  have hfg0 : ∀ x ∉ K, fderiv ℝ g x = 0 := fun x hx ↦ by
    have heq : g =ᶠ[𝓝 x] fun _ ↦ c := by
      filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hx] with y hy; exact hout y hy
    rw [heq.fderiv_eq]; simp
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : E)
  let R' := max R 1
  have hK_sub : K ⊆ Metric.closedBall (0 : E) R' :=
    hR.trans (Metric.closedBall_subset_closedBall (le_max_left _ _))
  have hcomp := isCompact_closedBall (0 : E) R'
  have hne : (Metric.closedBall (0 : E) R').Nonempty :=
    ⟨0, Metric.mem_closedBall_self (by positivity)⟩
  obtain ⟨x₁, -, hx₁⟩ := hcomp.exists_isMaxOn hne
    ((hg.continuous_fderiv one_ne_zero).norm.continuousOn)
  obtain ⟨x₂, -, hx₂⟩ := hcomp.exists_isMaxOn hne (hg.continuous.abs.continuousOn)
  let L : ℝ≥0 := ⟨‖fderiv ℝ g x₁‖, norm_nonneg _⟩
  let B : ℝ := max |g x₂| |c|
  refine ⟨⟨L, lipschitzWith_of_nnNorm_fderiv_le (hg.differentiable one_ne_zero) fun x ↦ ?_⟩,
    ⟨B, le_trans (abs_nonneg c) (le_max_right _ _), fun x ↦ ?_⟩⟩
  · by_cases hx : x ∈ K
    · exact_mod_cast hx₁ (hK_sub hx)
    · rw [hfg0 x hx]; simp
  · by_cases hx : x ∈ K
    · exact (hx₂ (hK_sub hx)).trans (le_max_left _ _)
    · rw [hout x hx]; exact le_max_right _ _

/-- Smooth compactly supported bump equal to `1` on a compact subset `K ⊆ Ω` and supported inside
open `Ω`. -/
private lemma exists_smooth_cutoff_on_compact {Ω K : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsOpen Ω) (hK : IsCompact K) (hsub : K ⊆ Ω) :
    ∃ ψ : EuclideanSpace ℝ (Fin d) → ℝ,
      ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧ (∀ y, ψ y ∈ Icc 0 1) ∧
      tsupport ψ ⊆ Ω ∧ (∀ y ∈ K, ψ =ᶠ[𝓝 y] 1) := by
  by_cases hKne : K.Nonempty
  · have hcov : ∀ y ∈ K, ∃ r > 0, Metric.closedBall y r ⊆ Ω := fun y hy ↦ by
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hΩ y (hsub hy)
      exact ⟨ε / 2, half_pos hε, (Metric.closedBall_subset_ball (half_lt_self hε)).trans hball⟩
    choose r hr_pos hr_sub using hcov
    obtain ⟨t, ht_sub⟩ := hK.elim_finite_subcover
      (fun y : K ↦ Metric.ball y.val (r y.val y.property / 2))
      (fun _ ↦ Metric.isOpen_ball)
      (fun y hy ↦ Set.mem_iUnion.mpr ⟨⟨y, hy⟩, Metric.mem_ball_self (half_pos (hr_pos y hy))⟩)
    let b : K → ContDiffBump (0 : EuclideanSpace ℝ (Fin d)) := fun y ↦
      ⟨r y.val y.property / 2, r y.val y.property, half_pos
          (hr_pos y.val y.property), half_lt_self (hr_pos y.val y.property)⟩
    let S : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ ∑ y ∈ t, b y (x - y.val)
    have hS_cd : ContDiff ℝ ∞ S := ContDiff.sum fun y _ ↦
      (b y).contDiff.comp (contDiff_id.sub contDiff_const)
    have hS_pos : ∀ x ∈ K, 0 < S x := fun x hx ↦ by
      obtain ⟨y, hy_t, hx_ball⟩ := Set.mem_iUnion₂.mp (ht_sub hx)
      have h1 : 0 < b y (x - y.val) := (b y).pos_of_mem_ball (by
        rw [Metric.mem_ball, dist_zero_right]
        exact (Metric.mem_ball.mp hx_ball).trans (half_lt_self (hr_pos y.val y.property)))
      have hle : b y (x - y.val) ≤ S x :=
        Finset.single_le_sum (f := fun j : K ↦ b j (x - j.val))
          (fun j _ ↦ (b j).nonneg) hy_t
      exact lt_of_lt_of_le h1 hle
    obtain ⟨x_min, hx_min, hmin⟩ := hK.exists_isMinOn hKne hS_cd.continuous.continuousOn
    have hm_pos : 0 < S x_min := hS_pos x_min hx_min
    let m₀ : ℝ := S x_min / 2
    have hm₀_pos : 0 < m₀ := half_pos hm_pos
    let ψ : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ Real.smoothTransition (S x / m₀)
    let K' : Set (EuclideanSpace ℝ (Fin d)) := ⋃ y ∈ t, Metric.closedBall y.val (r y.val y.property)
    have hK'_compact : IsCompact K' := t.isCompact_biUnion fun _ _ ↦ isCompact_closedBall _ _
    have hK'_sub : K' ⊆ Ω := Set.iUnion₂_subset fun y _ ↦ hr_sub y.val y.property
    have hzero_out : ∀ x ∉ K', ψ x = 0 := fun x hx ↦ by
      have hS0 : S x = 0 := Finset.sum_eq_zero fun y hy ↦ by
        have hnot : x ∉ Metric.closedBall y.val (r y.val y.property) :=
            fun h ↦ hx (Set.mem_biUnion hy h)
        rw [Metric.mem_closedBall, not_le] at hnot
        exact (b y).zero_of_le_dist (by simpa [dist_eq_norm] using hnot.le)
      simp only [ψ, hS0, zero_div]; exact Real.smoothTransition.zero_of_nonpos le_rfl
    have htsupp : tsupport ψ ⊆ K' :=
      closure_minimal (fun x hx ↦ by_contra fun h ↦ hx (hzero_out x h)) hK'_compact.isClosed
    refine ⟨ψ, Real.smoothTransition.contDiff.comp (hS_cd.div_const m₀),
      hK'_compact.of_isClosed_subset isClosed_closure htsupp,
      fun x ↦ ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩,
      htsupp.trans hK'_sub, fun x hx ↦ ?_⟩
    have hSx : S x_min ≤ S x := hmin hx
    have hgt : m₀ < S x := by dsimp only [m₀]; linarith
    have hnhds : {w | m₀ < S w} ∈ 𝓝 x :=
      (isOpen_lt continuous_const hS_cd.continuous).mem_nhds hgt
    filter_upwards [hnhds] with w hw
    exact Real.smoothTransition.one_of_one_le ((one_le_div hm₀_pos).mpr hw.le)
  · rw [Set.not_nonempty_iff_eq_empty] at hKne
    refine ⟨0, contDiff_const, HasCompactSupport.zero, fun _ ↦ ⟨le_rfl, zero_le_one⟩,
      by simp, fun y hy ↦ by simp [hKne] at hy⟩

private lemma isOpen_image_subbox {hd : 0 < d} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (C : FermiChart hd Ω) {r₁ ρ₁ : ℝ} (hr : r₁ ≤ C.r₀) (hρ : ρ₁ ≤ C.ρ₀) :
    IsOpen (C.toFun '' fermiBox r₁ ρ₁) := by
  have hsub : fermiBox (d := d) r₁ ρ₁ ⊆ fermiBox C.r₀ C.ρ₀ := fun z hz ↦
    mem_fermiBox_iff.mpr
      ⟨(mem_fermiBox_iff.mp hz).1.trans_le hr, (mem_fermiBox_iff.mp hz).2.trans_le hρ⟩
  have heq : C.toFun '' fermiBox r₁ ρ₁ =
      (C.toFun '' fermiBox C.r₀ C.ρ₀) ∩ C.invFun ⁻¹' fermiBox r₁ ρ₁ := by
    ext w; constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨⟨z, hsub hz, rfl⟩, by simpa [C.left_inv z (hsub hz)] using hz⟩
    · rintro ⟨hwW, hwbox⟩
      exact ⟨C.invFun w, hwbox, C.right_inv w hwW⟩
  rw [heq]
  exact C.contDiffOn_invFun.continuousOn.isOpen_inter_preimage C.open_target (isOpen_fermiBox _ _)

/-- Every smooth bounded domain in `ℝᵈ` (`0 < d`) admits a global finite `FermiAtlas`. -/
theorem exists_fermiAtlas (hd : 0 < d) {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsSmoothBoundedDomain Ω) : Nonempty (FermiAtlas hd Ω) := by
  classical
  -- Step 1: Finite cover of compact `frontier Ω` by inner boxes `W_m^in`.
  have hfr_compact : IsCompact (frontier Ω) :=
    hΩ.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  choose C_at hC_at using fun (y : frontier Ω) ↦
    exists_fermiChart hd hΩ y.property (1 / 2) 3 (by norm_num) (by norm_num) (by norm_num)
  have hWin_open : ∀ y : frontier Ω,
      IsOpen ((C_at y).toFun '' fermiBox ((C_at y).r₀ / 4) ((C_at y).ρ₀ / 4)) := fun y ↦
    isOpen_image_subbox (C_at y) (by linarith [(C_at y).r₀_pos]) (by linarith [(C_at y).ρ₀_pos])
  obtain ⟨s, hs_cov⟩ := hfr_compact.elim_finite_subcover
    (fun y : frontier Ω ↦ (C_at y).toFun '' fermiBox ((C_at y).r₀ / 4) ((C_at y).ρ₀ / 4))
    hWin_open (fun y hy ↦ Set.mem_iUnion.mpr ⟨⟨y, hy⟩,
      ⟨0, zero_mem_fermiBox (by linarith [(C_at ⟨y, hy⟩).r₀_pos])
        (by linarith [(C_at ⟨y, hy⟩).ρ₀_pos]),
        by rw [(C_at ⟨y, hy⟩).toFun_zero, (hC_at ⟨y, hy⟩).1]⟩⟩)
  let eFin : Fin s.card ≃ s := (Fintype.equivFinOfCardEq (Fintype.card_coe s)).symm
  let M : ℕ := s.card
  let chart : Fin M → FermiChart hd Ω := fun m ↦ C_at (eFin m).val
  -- Step 2: Build raw boundary cutoffs `χ̃_m`, enlarged cutoffs `ψ_m`, and metric cutoffs `θ_m`.
  let χtilde : Fin M → EuclideanSpace ℝ (Fin d) → ℝ := fun m ↦
    pushChartBump (chart m)
      (show (0 : ℝ) < (chart m).r₀ / 4 by linarith [(chart m).r₀_pos])
      (show (chart m).r₀ / 4 < (chart m).r₀ / 2 by linarith [(chart m).r₀_pos])
      (show (0 : ℝ) < (chart m).ρ₀ / 4 by linarith [(chart m).ρ₀_pos])
      (show (chart m).ρ₀ / 4 < (chart m).ρ₀ / 2 by linarith [(chart m).ρ₀_pos])
  let ψ : Fin M → EuclideanSpace ℝ (Fin d) → ℝ := fun m ↦
    pushChartBump (chart m)
      (show (0 : ℝ) < 5 * (chart m).r₀ / 8 by linarith [(chart m).r₀_pos])
      (show 5 * (chart m).r₀ / 8 < 3 * (chart m).r₀ / 4 by linarith [(chart m).r₀_pos])
      (show (0 : ℝ) < 5 * (chart m).ρ₀ / 8 by linarith [(chart m).ρ₀_pos])
      (show 5 * (chart m).ρ₀ / 8 < 3 * (chart m).ρ₀ / 4 by linarith [(chart m).ρ₀_pos])
  let θ : Fin M → EuclideanSpace ℝ (Fin d) → ℝ := fun m ↦
    fermiBoxBump (3 * (chart m).r₀ / 4) (7 * (chart m).r₀ / 8)
      (3 * (chart m).ρ₀ / 4) (7 * (chart m).ρ₀ / 8)
      (by linarith [(chart m).r₀_pos]) (by linarith [(chart m).r₀_pos])
      (by linarith [(chart m).ρ₀_pos]) (by linarith [(chart m).ρ₀_pos])
  have hχt_props : ∀ m,
      ContDiff ℝ ∞ (χtilde m) ∧ HasCompactSupport (χtilde m) ∧ (∀ y, χtilde m y ∈ Icc 0 1) ∧
      tsupport (χtilde m) ⊆
        (chart m).toFun '' closedFermiBox ((chart m).r₀ / 2) ((chart m).ρ₀ / 2) ∧
      (∀ z ∈ closedFermiBox ((chart m).r₀ / 4) ((chart m).ρ₀ / 4),
        χtilde m ((chart m).toFun z) = 1) ∧
      (∀ y ∈ frontier Ω, ∀ ν, HasInwardUnitNormalAt Ω ν y →
        inner ℝ (gradient (χtilde m) y) ν = 0) :=
    fun m ↦ pushChartBump_props hΩ (chart m)
      (show (0 : ℝ) < (chart m).r₀ / 4 by linarith [(chart m).r₀_pos])
      (show (chart m).r₀ / 4 < (chart m).r₀ / 2 by linarith [(chart m).r₀_pos])
      (show (chart m).r₀ / 2 < (chart m).r₀ by linarith [(chart m).r₀_pos])
      (show (0 : ℝ) < (chart m).ρ₀ / 4 by linarith [(chart m).ρ₀_pos])
      (show (chart m).ρ₀ / 4 < (chart m).ρ₀ / 2 by linarith [(chart m).ρ₀_pos])
      (show (chart m).ρ₀ / 2 < (chart m).ρ₀ by linarith [(chart m).ρ₀_pos])
  have hψ_props : ∀ m,
      ContDiff ℝ ∞ (ψ m) ∧ HasCompactSupport (ψ m) ∧ (∀ y, ψ m y ∈ Icc 0 1) ∧
      tsupport (ψ m) ⊆
        (chart m).toFun '' closedFermiBox (3 * (chart m).r₀ / 4) (3 * (chart m).ρ₀ / 4) ∧
      (∀ z ∈ closedFermiBox (5 * (chart m).r₀ / 8) (5 * (chart m).ρ₀ / 8),
        ψ m ((chart m).toFun z) = 1) ∧
      (∀ y ∈ frontier Ω, ∀ ν, HasInwardUnitNormalAt Ω ν y →
        inner ℝ (gradient (ψ m) y) ν = 0) :=
    fun m ↦ pushChartBump_props hΩ (chart m)
      (show (0 : ℝ) < 5 * (chart m).r₀ / 8 by linarith [(chart m).r₀_pos])
      (show 5 * (chart m).r₀ / 8 < 3 * (chart m).r₀ / 4 by linarith [(chart m).r₀_pos])
      (show 3 * (chart m).r₀ / 4 < (chart m).r₀ by linarith [(chart m).r₀_pos])
      (show (0 : ℝ) < 5 * (chart m).ρ₀ / 8 by linarith [(chart m).ρ₀_pos])
      (show 5 * (chart m).ρ₀ / 8 < 3 * (chart m).ρ₀ / 4 by linarith [(chart m).ρ₀_pos])
      (show 3 * (chart m).ρ₀ / 4 < (chart m).ρ₀ by linarith [(chart m).ρ₀_pos])
  -- Step 3: Interior cutoff `χ̃₀` and strictly larger interior cutoff `ψ₀`.
  let N_bdry : Set (EuclideanSpace ℝ (Fin d)) :=
    ⋃ m : Fin M, (chart m).toFun '' fermiBox ((chart m).r₀ / 4) ((chart m).ρ₀ / 4)
  have hN_open : IsOpen N_bdry := isOpen_iUnion fun m ↦ hWin_open (eFin m).val
  have hfr_sub_N : frontier Ω ⊆ N_bdry := fun y hy ↦ by
    obtain ⟨w, hw_s, hyw⟩ := Set.mem_iUnion₂.mp (hs_cov hy)
    exact Set.mem_iUnion.mpr ⟨eFin.symm ⟨w, hw_s⟩, by simpa [chart] using hyw⟩
  let K₀ : Set (EuclideanSpace ℝ (Fin d)) := closure Ω \ N_bdry
  have hK₀_compact : IsCompact K₀ := hΩ.isCompact_closure.diff hN_open
  have hK₀_sub : K₀ ⊆ Ω := fun y hy ↦ by
    have hnot : y ∉ frontier Ω := fun hf ↦ hy.2 (hfr_sub_N hf)
    have hint : y ∈ interior Ω := by by_contra hni; exact hnot ⟨hy.1, hni⟩
    rwa [hΩ.isOpen.interior_eq] at hint
  obtain ⟨χtilde0, hχt0_cd, hχt0_cs, hχt0_Icc, hχt0_supp, hχt0_one⟩ :=
    exists_smooth_cutoff_on_compact hΩ.isOpen hK₀_compact hK₀_sub
  obtain ⟨ψ0, hψ0_cd, hψ0_cs, hψ0_Icc, hψ0_supp, hψ0_one⟩ :=
    exists_smooth_cutoff_on_compact hΩ.isOpen hχt0_cs hχt0_supp
  -- Step 4: Smoothly normalize on `closure Ω`.
  let S_tot : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ χtilde0 y + ∑ m : Fin M, χtilde m y
  have hS_cd : ContDiff ℝ ∞ S_tot := hχt0_cd.add (ContDiff.sum fun m _ ↦ (hχt_props m).1)
  have hS_nonneg : ∀ y, 0 ≤ S_tot y := fun y ↦
    add_nonneg (hχt0_Icc y).1 (Finset.sum_nonneg fun m _ ↦ ((hχt_props m).2.2.1 y).1)
  have hS_pos_cl : ∀ y ∈ closure Ω, 0 < S_tot y := fun y hy ↦ by
    by_cases hyN : y ∈ N_bdry
    · obtain ⟨m, z, hz, rfl⟩ := Set.mem_iUnion.mp hyN
      have hz_cl : z ∈ closedFermiBox ((chart m).r₀ / 4) ((chart m).ρ₀ / 4) :=
        mem_closedFermiBox_iff.mpr
          ⟨(mem_fermiBox_iff.mp hz).1.le, (mem_fermiBox_iff.mp hz).2.le⟩
      have h1 : χtilde m ((chart m).toFun z) = 1 := (hχt_props m).2.2.2.2.1 z hz_cl
      have hsum : 1 ≤ ∑ k : Fin M, χtilde k ((chart m).toFun z) := by
        rw [← h1]
        exact Finset.single_le_sum (f := fun k ↦ χtilde k ((chart m).toFun z))
          (fun k _ ↦ ((hχt_props k).2.2.1 _).1) (Finset.mem_univ m)
      linarith [(hχt0_Icc ((chart m).toFun z)).1]
    · have h1 : χtilde0 y = 1 := (hχt0_one y ⟨hy, hyN⟩).self_of_nhds
      have hsum : 0 ≤ ∑ k : Fin M, χtilde k y :=
        Finset.sum_nonneg fun k _ ↦ ((hχt_props k).2.2.1 y).1
      linarith
  have hc_min_ex : ∃ c_min > 0, ∀ y ∈ closure Ω, c_min ≤ S_tot y := by
    by_cases hne : (closure Ω).Nonempty
    · obtain ⟨y_min, hy_min, hmin⟩ :=
        hΩ.isCompact_closure.exists_isMinOn hne hS_cd.continuous.continuousOn
      exact ⟨S_tot y_min, hS_pos_cl y_min hy_min, fun y hy ↦ hmin hy⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      exact ⟨1, zero_lt_one, fun y hy ↦ by simp [hne] at hy⟩
  obtain ⟨c_min, hc_min_pos, hc_min_le⟩ := hc_min_ex
  let D : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun y ↦ S_tot y + Real.smoothTransition (1 - 2 * S_tot y / c_min)
  have hD_cd : ContDiff ℝ ∞ D := hS_cd.add (Real.smoothTransition.contDiff.comp
    (contDiff_const.sub ((contDiff_const.mul hS_cd).div_const c_min)))
  have hD_pos : ∀ y, 0 < D y := fun y ↦ by
    by_cases h : c_min / 4 ≤ S_tot y
    · linarith [Real.smoothTransition.nonneg (1 - 2 * S_tot y / c_min)]
    · push Not at h
      have harg : 0 < 1 - 2 * S_tot y / c_min := by
        have hlt : 2 * S_tot y / c_min < 1 / 2 := by rw [div_lt_iff₀ hc_min_pos]; linarith
        linarith
      linarith [hS_nonneg y, Real.smoothTransition.pos_of_pos harg]
  have hD_eq_S : ∀ y ∈ closure Ω, D =ᶠ[𝓝 y] S_tot := fun y hy ↦ by
    have hgt : c_min / 2 < S_tot y := by linarith [hc_min_le y hy]
    filter_upwards [(isOpen_lt continuous_const hS_cd.continuous).mem_nhds hgt] with w hw
    have harg : 1 - 2 * S_tot w / c_min ≤ 0 := by
      have hlt : 1 < 2 * S_tot w / c_min := by rw [lt_div_iff₀ hc_min_pos]; linarith
      linarith
    simp only [D, Real.smoothTransition.zero_of_nonpos harg, add_zero]
  let χ0 : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ χtilde0 y / D y
  let χ : Fin M → EuclideanSpace ℝ (Fin d) → ℝ := fun m y ↦ χtilde m y / D y
  have hχ0_supp : tsupport χ0 ⊆ tsupport χtilde0 :=
    closure_minimal (fun y hy ↦ subset_closure fun h0 ↦ hy (by simp [χ0, h0])) isClosed_closure
  have hχ_supp : ∀ m, tsupport (χ m) ⊆ tsupport (χtilde m) := fun m ↦
    closure_minimal (fun y hy ↦ subset_closure fun h0 ↦ hy (by simp [χ, h0])) isClosed_closure
  have hχ_norm_zero : ∀ m, ∀ y ∈ frontier Ω, ∀ ν, HasInwardUnitNormalAt Ω ν y →
      inner ℝ (gradient (χ m) y) ν = 0 := fun m y hyf ν hν ↦ by
    have hD_eq := hD_eq_S y (frontier_subset_closure hyf)
    have hχ0_zero : χtilde0 =ᶠ[𝓝 y] 0 := by
      have hy_not : y ∉ tsupport χtilde0 := fun h ↦
        hyf.2 (by rw [hΩ.isOpen.interior_eq]; exact hχt0_supp h)
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hy_not] with w hw
      by_contra hne; exact hw (subset_closure hne)
    have hS_fd : fderiv ℝ S_tot y ν = 0 := by
      have hS_eq : S_tot =ᶠ[𝓝 y] fun w ↦ ∑ k : Fin M, χtilde k w := by
        filter_upwards [hχ0_zero] with w hw; simp [S_tot, hw]
      have hsum_fd : HasFDerivAt (fun w ↦ ∑ k : Fin M, χtilde k w)
          (∑ k : Fin M, fderiv ℝ (χtilde k) y) y :=
        HasFDerivAt.fun_sum fun k _ ↦ ((hχt_props k).1.differentiable (by simp) y).hasFDerivAt
      rw [hS_eq.fderiv_eq, hsum_fd.fderiv]
      simp only [FunLike.coe_sum, Finset.sum_apply]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have h1 := (hχt_props k).2.2.2.2.2 y hyf ν hν
      rwa [gradient, InnerProductSpace.toDual_symm_apply] at h1
    have hD_fd : fderiv ℝ D y ν = 0 := by rw [hD_eq.fderiv_eq]; exact hS_fd
    have hm_fd : fderiv ℝ (χtilde m) y ν = 0 := by
      have h1 := (hχt_props m).2.2.2.2.2 y hyf ν hν
      rwa [gradient, InnerProductSpace.toDual_symm_apply] at h1
    have hχ_cd : ContDiff ℝ ∞ (χ m) := (hχt_props m).1.div hD_cd fun w ↦ (hD_pos w).ne'
    have hmul_eq : (fun w ↦ χ m w * D w) = χtilde m :=
      funext fun w ↦ div_mul_cancel₀ _ (hD_pos w).ne'
    have hmul_fd := (hχ_cd.differentiable (by simp) y).hasFDerivAt.fun_mul
      (hD_cd.differentiable (by simp) y).hasFDerivAt
    have hfd_eq : fderiv ℝ (χtilde m) y =
        χ m y • fderiv ℝ D y + D y • fderiv ℝ (χ m) y := by
      rw [← hmul_eq]; exact hmul_fd.fderiv
    have h0 : D y * fderiv ℝ (χ m) y ν = 0 := by
      have h1 : fderiv ℝ (χtilde m) y ν =
          χ m y * fderiv ℝ D y ν + D y * fderiv ℝ (χ m) y ν := by
        rw [hfd_eq]; simp [smul_eq_mul]
      rw [hm_fd, hD_fd, mul_zero, zero_add] at h1
      exact h1.symm
    rw [gradient, InnerProductSpace.toDual_symm_apply]
    exact (mul_eq_zero.mp h0).resolve_left (hD_pos y).ne'
  have hψ_one : ∀ m, ∀ y ∈ tsupport (χ m), ψ m =ᶠ[𝓝 y] 1 := fun m y hy ↦ by
    have hy_box := (hχt_props m).2.2.2.1 (hχ_supp m hy)
    let C := chart m
    let W_mid := C.toFun '' fermiBox (5 * C.r₀ / 8) (5 * C.ρ₀ / 8)
    have hW_mid_open : IsOpen W_mid :=
      isOpen_image_subbox C (by linarith [C.r₀_pos]) (by linarith [C.ρ₀_pos])
    have hy_mid : y ∈ W_mid := by
      obtain ⟨z, hz, rfl⟩ := hy_box
      exact ⟨z, closedFermiBox_subset_fermiBox (by linarith [C.r₀_pos])
        (by linarith [C.ρ₀_pos]) hz, rfl⟩
    filter_upwards [hW_mid_open.mem_nhds hy_mid] with w hw
    obtain ⟨z, hz, rfl⟩ := hw
    exact (hψ_props m).2.2.2.2.1 z (mem_closedFermiBox_iff.mpr
      ⟨(mem_fermiBox_iff.mp hz).1.le, (mem_fermiBox_iff.mp hz).2.le⟩)
  -- Step 5: Global smooth boundary barrier ρ(y) = -∑ m, χ_m(y) * axialCoord(Φ_m⁻¹ y).
  let ρ_term : Fin M → EuclideanSpace ℝ (Fin d) → ℝ := fun m y ↦
    if y ∈ (chart m).toFun '' fermiBox (chart m).r₀ (chart m).ρ₀ then
      χ m y * axialCoord ((chart m).invFun y)
    else 0
  have hρ_term_cd : ∀ m, ContDiff ℝ ∞ (ρ_term m) ∧ HasCompactSupport (ρ_term m) := fun m ↦ by
    let C := chart m
    let K := C.toFun '' closedFermiBox (C.r₀ / 2) (C.ρ₀ / 2)
    have hK_compact : IsCompact K := (isCompact_closedFermiBox hd _ _).image_of_continuousOn
      (C.contDiffOn_toFun.continuousOn.mono
        (closedFermiBox_subset_fermiBox (by linarith [C.r₀_pos]) (by linarith [C.ρ₀_pos])))
    have hK_sub : K ⊆ C.toFun '' fermiBox C.r₀ C.ρ₀ := Set.image_mono
      (closedFermiBox_subset_fermiBox (by linarith [C.r₀_pos]) (by linarith [C.ρ₀_pos]))
    have hzero : ∀ y ∉ K, ρ_term m y = 0 := fun y hyK ↦ by
      have hχ0 : χ m y = 0 := by
        by_contra hne
        exact hyK ((hχt_props m).2.2.2.1 (hχ_supp m (subset_closure hne)))
      simp [ρ_term, hχ0]
    have htsupp : tsupport (ρ_term m) ⊆ K :=
      closure_minimal (fun y hy ↦ by_contra fun h ↦ hy (hzero y h)) hK_compact.isClosed
    have hax : ContDiff ℝ ∞ (axialCoord (n := d)) := by
      have heq : axialCoord (n := d) = fun w ↦ (cylSplitEquiv hd w).2 := funext fun _ ↦ by simp
      rw [heq]; exact contDiff_snd.comp (cylSplitEquiv hd).contDiff
    have hcd : ContDiff ℝ ∞ (ρ_term m) := by
      rw [contDiff_iff_contDiffAt]; intro y
      by_cases hyW : y ∈ C.toFun '' fermiBox C.r₀ C.ρ₀
      · have heq : ρ_term m =ᶠ[𝓝 y] fun w ↦ χ m w * axialCoord (C.invFun w) := by
          filter_upwards [C.open_target.mem_nhds hyW] with w hw
          simp only [ρ_term, C, hw, ↓reduceIte]
        have hinv_at := (C.contDiffOn_invFun y hyW).contDiffAt (C.open_target.mem_nhds hyW)
        have hχ_at : ContDiffAt ℝ ∞ (χ m) y :=
          ((hχt_props m).1.div hD_cd fun w ↦ (hD_pos w).ne').contDiffAt
        exact (hχ_at.mul (hax.contDiffAt.comp y hinv_at)).congr_of_eventuallyEq heq
      · have hyK : y ∉ K := fun h ↦ hyW (hK_sub h)
        have heq : ρ_term m =ᶠ[𝓝 y] 0 := by
          filter_upwards [hK_compact.isClosed.isOpen_compl.mem_nhds hyK] with w hw
          exact hzero w hw
        exact contDiffAt_const.congr_of_eventuallyEq heq
    exact ⟨hcd, hK_compact.of_isClosed_subset isClosed_closure htsupp⟩
  let barrier : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ -(∑ m : Fin M, ρ_term m y)
  have hbarrier_cd : ContDiff ℝ ∞ barrier := (ContDiff.sum fun m _ ↦ (hρ_term_cd m).1).neg
  have hbarrier_cs : HasCompactSupport barrier := by
    have hEq : barrier = -(∑ m : Fin M, ρ_term m) := by
      ext y; simp [barrier]
    rw [hEq]
    exact (HasCompactSupport.finset_sum fun m _ ↦ (hρ_term_cd m).2).neg
  have hbarrier_norm : ∀ y ∈ frontier Ω, ∀ ν, HasInwardUnitNormalAt Ω ν y →
      inner ℝ (gradient barrier y) ν = -1 := fun y hyf ν hν ↦ by
    have hsum_term : ∀ m, fderiv ℝ (ρ_term m) y ν = χ m y := fun m ↦ by
      let C := chart m
      let K := C.toFun '' closedFermiBox (C.r₀ / 2) (C.ρ₀ / 2)
      by_cases hyK : y ∈ K
      · have hyW : y ∈ C.toFun '' fermiBox C.r₀ C.ρ₀ :=
          Set.image_mono (closedFermiBox_subset_fermiBox (by linarith [C.r₀_pos])
            (by linarith [C.ρ₀_pos])) hyK
        let z := C.invFun y
        have hz_box : z ∈ fermiBox C.r₀ C.ρ₀ := C.invFun_mapsTo y hyW
        have hy_eq : C.toFun z = y := C.right_inv y hyW
        have hz0 : axialCoord z = 0 := (C.mem_frontier_iff z hz_box).mp (by rwa [hy_eq])
        have hν_eq : ν = C.normalAt (cylCrossProj z) := by
          have h0 := C.hasInwardUnitNormalAt_zero z hz_box hz0
          rw [hy_eq] at h0
          exact hasInwardUnitNormalAt_unique_of_isSmoothBoundedDomain hΩ hν h0
        have heq : ρ_term m =ᶠ[𝓝 y] fun w ↦ χ m w * axialCoord (C.invFun w) := by
          filter_upwards [C.open_target.mem_nhds hyW] with w hw
          simp only [ρ_term, C, hw, ↓reduceIte]
        have hχd : HasFDerivAt (χ m) (fderiv ℝ (χ m) y) y :=
          (((hχt_props m).1.div hD_cd fun w ↦ (hD_pos w).ne').differentiable (by simp)
            y).hasFDerivAt
        have hax_cd : ContDiffAt ℝ ∞ (fun w ↦ axialCoord (C.invFun w)) y := by
          have hax : ContDiff ℝ ∞ (axialCoord (n := d)) := by
            have h1 : axialCoord (n := d) = fun w ↦ (cylSplitEquiv hd w).2 :=
              funext fun _ ↦ by simp
            rw [h1]; exact contDiff_snd.comp (cylSplitEquiv hd).contDiff
          exact hax.contDiffAt.comp y ((C.contDiffOn_invFun y hyW).contDiffAt
            (C.open_target.mem_nhds hyW))
        have hprod := hχd.fun_mul (hax_cd.differentiableAt (by simp)).hasFDerivAt
        rw [heq.fderiv_eq, hprod.fderiv]
        simp only [add_apply, smul_apply, smul_eq_mul]
        have hgrad_ax := C.gradient_axialCoord_invFun z hz_box
        rw [hy_eq] at hgrad_ax
        have hax_fd : fderiv ℝ (fun w ↦ axialCoord (C.invFun w)) y ν = 1 := by
          have h1 : inner ℝ (gradient (fun w ↦ axialCoord (C.invFun w)) y) ν =
              fderiv ℝ (fun w ↦ axialCoord (C.invFun w)) y ν := by
            rw [gradient, InnerProductSpace.toDual_symm_apply]
          rw [← h1, hgrad_ax, hν_eq, real_inner_self_eq_norm_sq,
            C.normalAt_norm _ (by simpa [dist_zero_right] using (mem_fermiBox_iff.mp hz_box).2),
            one_pow]
        rw [hax_fd, mul_one, show axialCoord (C.invFun y) = 0 from hz0, zero_mul, add_zero]
      · have hK_compact : IsCompact K := (isCompact_closedFermiBox hd _ _).image_of_continuousOn
          (C.contDiffOn_toFun.continuousOn.mono
            (closedFermiBox_subset_fermiBox (by linarith [C.r₀_pos]) (by linarith [C.ρ₀_pos])))
        have hzero : ρ_term m =ᶠ[𝓝 y] 0 := by
          filter_upwards [hK_compact.isClosed.isOpen_compl.mem_nhds hyK] with w hw
          have hχ0 : χ m w = 0 := by
            by_contra hne
            exact hw ((hχt_props m).2.2.2.1 (hχ_supp m (subset_closure hne)))
          simp [ρ_term, hχ0]
        have hχy0 : χ m y = 0 := by
          by_contra hne
          exact hyK ((hχt_props m).2.2.2.1 (hχ_supp m (subset_closure hne)))
        rw [hzero.fderiv_eq, hχy0]; simp
    have hsum_chi : ∑ m : Fin M, χ m y = 1 := by
      have h1 := (hD_eq_S y (frontier_subset_closure hyf)).self_of_nhds
      have hχ0y : χtilde0 y = 0 := by
        by_contra hne
        exact hyf.2 (by rw [hΩ.isOpen.interior_eq]; exact hχt0_supp (subset_closure hne))
      have hDy : D y = ∑ m : Fin M, χtilde m y := by simp [D, S_tot, hχ0y] at h1 ⊢; linarith
      have hpos : D y ≠ 0 := (hD_pos y).ne'
      simp only [χ, ← Finset.sum_div, ← hDy, div_self hpos]
    rw [gradient, InnerProductSpace.toDual_symm_apply]
    have hfd_bar : fderiv ℝ barrier y = -(∑ m : Fin M, fderiv ℝ (ρ_term m) y) := by
      have h1 : HasFDerivAt (fun w ↦ ∑ m : Fin M, ρ_term m w)
          (∑ m : Fin M, fderiv ℝ (ρ_term m) y) y :=
        HasFDerivAt.fun_sum fun m _ ↦ ((hρ_term_cd m).1.differentiable (by simp) y).hasFDerivAt
      exact h1.neg.fderiv
    rw [hfd_bar, neg_apply, FunLike.coe_sum, Finset.sum_apply]
    simp_rw [hsum_term]; rw [hsum_chi]
  -- Step 6: Globally Lipschitz uniformly elliptic even-in-`z₀` metric extensions.
  let rawMetric : Fin M → Fin d → Fin d → EuclideanSpace ℝ (Fin d) → ℝ := fun m i j z ↦
    let δij : ℝ := if i = j then 1 else 0
    if z ∈ fermiBox (chart m).r₀ (chart m).ρ₀ then
      θ m z * inner ℝ (gradient (fun y ↦ (chart m).invFun y i) ((chart m).toFun z))
        (gradient (fun y ↦ (chart m).invFun y j) ((chart m).toFun z)) + (1 - θ m z) * δij
    else δij
  let metricExt : Fin M → Fin d → Fin d → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun m i j z ↦ rawMetric m i j (absCoord0 z)
  have hraw_cd : ∀ m i j, ContDiff ℝ 1 (rawMetric m i j) := fun m i j ↦ by
    let C := chart m
    let δij : ℝ := if i = j then 1 else 0
    let K := closedFermiBox (d := d) (7 * C.r₀ / 8) (7 * C.ρ₀ / 8)
    have hK_compact := isCompact_closedFermiBox hd (7 * C.r₀ / 8) (7 * C.ρ₀ / 8)
    have hK_sub : K ⊆ fermiBox C.r₀ C.ρ₀ :=
      closedFermiBox_subset_fermiBox (by linarith [C.r₀_pos]) (by linarith [C.ρ₀_pos])
    have hθ_supp : tsupport (θ m) ⊆ K :=
      tsupport_fermiBoxBump_subset (by linarith [C.r₀_pos]) (by linarith [C.r₀_pos])
        (by linarith [C.ρ₀_pos]) (by linarith [C.ρ₀_pos])
    rw [contDiff_iff_contDiffAt]; intro z
    by_cases hz : z ∈ fermiBox C.r₀ C.ρ₀
    · have heq : rawMetric m i j =ᶠ[𝓝 z] fun w ↦
          θ m w * inner ℝ (gradient (fun y ↦ C.invFun y i) (C.toFun w))
            (gradient (fun y ↦ C.invFun y j) (C.toFun w)) + (1 - θ m w) * δij := by
        filter_upwards [(isOpen_fermiBox C.r₀ C.ρ₀).mem_nhds hz] with w hw
        simp only [rawMetric, C, δij, hw, ↓reduceIte]
      have hgrad_cd : ∀ k : Fin d,
          ContDiffAt ℝ 1 (fun w ↦ gradient (fun y ↦ C.invFun y k) (C.toFun w)) z := fun k ↦ by
        have hcomp : ContDiffOn ℝ ∞ (fun y ↦ C.invFun y k) (C.toFun '' fermiBox C.r₀ C.ρ₀) :=
          (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.comp_contDiffOn C.contDiffOn_invFun
        have hgr : ContDiffOn ℝ 1 (gradient (fun y ↦ C.invFun y k))
            (C.toFun '' fermiBox C.r₀ C.ρ₀) :=
          (InnerProductSpace.toDual ℝ _).symm.contDiff.comp_contDiffOn
            (hcomp.fderiv_of_isOpen C.open_target (m := 1) (by simp))
        exact ((hgr (C.toFun z) ⟨z, hz, rfl⟩).contDiffAt
          (C.open_target.mem_nhds ⟨z, hz, rfl⟩)).comp z
          (((C.contDiffOn_toFun z hz).contDiffAt ((isOpen_fermiBox _ _).mem_nhds hz)).of_le
            (by simp))
      have hθ_at : ContDiffAt ℝ 1 (θ m) z :=
        ((contDiff_fermiBoxBump hd (by linarith [C.r₀_pos]) (by linarith [C.r₀_pos])
          (by linarith [C.ρ₀_pos]) (by linarith [C.ρ₀_pos])).of_le (by simp)).contDiffAt
      exact ((hθ_at.mul ((hgrad_cd i).inner ℝ (hgrad_cd j))).add
        ((contDiffAt_const.sub hθ_at).mul contDiffAt_const)).congr_of_eventuallyEq heq
    · have hzK : z ∉ K := fun h ↦ hz (hK_sub h)
      have heq : rawMetric m i j =ᶠ[𝓝 z] fun _ ↦ δij := by
        filter_upwards [hK_compact.isClosed.isOpen_compl.mem_nhds hzK] with w hw
        have hθ0 : θ m w = 0 := by by_contra hne; exact hw (hθ_supp (subset_closure hne))
        dsimp only [rawMetric]
        by_cases hw' : w ∈ fermiBox (chart m).r₀ (chart m).ρ₀
        · simp only [hw', ↓reduceIte, hθ0, zero_mul, sub_zero, one_mul, zero_add, δij]
        · simp only [hw', ↓reduceIte, δij]
      exact contDiffAt_const.congr_of_eventuallyEq heq
  have hraw_lip_bdd : ∀ m i j,
      (∃ L : ℝ≥0, LipschitzWith L (rawMetric m i j)) ∧
      (∃ B : ℝ, 0 ≤ B ∧ ∀ z, |rawMetric m i j z| ≤ B) := fun m i j ↦ by
    let C := chart m
    let K := closedFermiBox (d := d) (7 * C.r₀ / 8) (7 * C.ρ₀ / 8)
    have hθ_supp : tsupport (θ m) ⊆ K :=
      tsupport_fermiBoxBump_subset (by linarith [C.r₀_pos]) (by linarith [C.r₀_pos])
        (by linarith [C.ρ₀_pos]) (by linarith [C.ρ₀_pos])
    refine exists_lipschitz_bounded_of_contDiff_eq_const_outside_compact (hraw_cd m i j)
      (c := if i = j then (1 : ℝ) else 0)
      (isCompact_closedFermiBox hd (7 * C.r₀ / 8) (7 * C.ρ₀ / 8)) fun z hzK ↦ ?_
    have hθ0 : θ m z = 0 := by by_contra hne; exact hzK (hθ_supp (subset_closure hne))
    dsimp only [rawMetric]
    by_cases hz' : z ∈ fermiBox (chart m).r₀ (chart m).ρ₀
    · simp only [hz', ↓reduceIte, hθ0, zero_mul, sub_zero, one_mul, zero_add]
    · simp only [hz', ↓reduceIte]
  choose L_raw hL_raw using fun m i j ↦ (hraw_lip_bdd m i j).1
  choose B_raw hB_raw using fun m i j ↦ (hraw_lip_bdd m i j).2
  let L_max : ℝ≥0 := Finset.univ.sup fun p : Fin M × Fin d × Fin d ↦ L_raw p.1 p.2.1 p.2.2
  let B_max : ℝ := ∑ m : Fin M, ∑ i : Fin d, ∑ j : Fin d, B_raw m i j
  have hL_all : ∀ m i j, LipschitzWith L_max (metricExt m i j) := fun m i j ↦ by
    have hle : L_raw m i j ≤ L_max :=
      Finset.le_sup (f := fun p : Fin M × Fin d × Fin d ↦ L_raw p.1 p.2.1 p.2.2)
        (Finset.mem_univ (m, i, j))
    have h := ((hL_raw m i j).weaken hle).comp (lipschitzWith_absCoord0 hd)
    rw [mul_one] at h
    exact h
  have hB_nonneg : 0 ≤ B_max := Finset.sum_nonneg fun m _ ↦
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ (hB_raw m i j).1
  have hB_all : ∀ m i j z, |metricExt m i j z| ≤ B_max := fun m i j z ↦ by
    have h1 := (hB_raw m i j).2 (absCoord0 z)
    have h2 : B_raw m i j ≤ ∑ j' : Fin d, B_raw m i j' :=
      Finset.single_le_sum (f := fun j' ↦ B_raw m i j')
        (fun j' _ ↦ (hB_raw m i j').1) (Finset.mem_univ j)
    have h3 : ∑ j' : Fin d, B_raw m i j' ≤ ∑ i' : Fin d, ∑ j' : Fin d, B_raw m i' j' :=
      Finset.single_le_sum (f := fun i' ↦ ∑ j' : Fin d, B_raw m i' j')
        (fun i' _ ↦ Finset.sum_nonneg fun j' _ ↦ (hB_raw m i' j').1) (Finset.mem_univ i)
    have h4 : ∑ i' : Fin d, ∑ j' : Fin d, B_raw m i' j' ≤ B_max :=
      Finset.single_le_sum (f := fun m' ↦ ∑ i' : Fin d, ∑ j' : Fin d, B_raw m' i' j')
        (fun m' _ ↦ Finset.sum_nonneg fun i' _ ↦
          Finset.sum_nonneg fun j' _ ↦ (hB_raw m' i' j').1) (Finset.mem_univ m)
    linarith
  have hquad_delta : ∀ ξ : EuclideanSpace ℝ (Fin d),
      ∑ i : Fin d, ∑ j : Fin d, (if i = j then (1 : ℝ) else 0) * ξ i * ξ j = ‖ξ‖ ^ 2 :=
    fun ξ ↦ by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [Finset.sum_ite_eq, Real.norm_eq_abs, sq]
  have hquad_convex : ∀ (m : Fin M) (z : EuclideanSpace ℝ (Fin d))
      (hz : absCoord0 z ∈ fermiBox (chart m).r₀ (chart m).ρ₀) (ξ : EuclideanSpace ℝ (Fin d)),
      ∑ i : Fin d, ∑ j : Fin d, metricExt m i j z * ξ i * ξ j =
        θ m (absCoord0 z) *
          (∑ i : Fin d, ∑ j : Fin d,
            inner ℝ (gradient (fun y ↦ (chart m).invFun y i) ((chart m).toFun (absCoord0 z)))
              (gradient (fun y ↦ (chart m).invFun y j) ((chart m).toFun (absCoord0 z))) *
              ξ i * ξ j) +
        (1 - θ m (absCoord0 z)) * ‖ξ‖ ^ 2 := fun m z hz ξ ↦ by
    dsimp only [metricExt, rawMetric]
    simp only [hz, ↓reduceIte]
    rw [← hquad_delta ξ]
    simp_rw [add_mul, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  exact ⟨{
    numCharts := M
    chart := chart
    chi0 := χ0
    psi0 := ψ0
    chi := χ
    psi := ψ
    theta := θ
    barrier := barrier
    metricExt := metricExt
    contDiff_chi0 := hχt0_cd.div hD_cd fun y ↦ (hD_pos y).ne'
    hasCompactSupport_chi0 := hχt0_cs.of_isClosed_subset isClosed_closure hχ0_supp
    chi0_mem_Icc := fun y ↦ ⟨div_nonneg (hχt0_Icc y).1 (hD_pos y).le, by
      rw [div_le_one (hD_pos y)]
      have h1 : χtilde0 y ≤ S_tot y := le_add_of_nonneg_right
        (Finset.sum_nonneg fun m _ ↦ ((hχt_props m).2.2.1 y).1)
      linarith [Real.smoothTransition.nonneg (1 - 2 * S_tot y / c_min)]⟩
    tsupport_chi0_subset := hχ0_supp.trans hχt0_supp
    contDiff_psi0 := hψ0_cd
    hasCompactSupport_psi0 := hψ0_cs
    psi0_mem_Icc := hψ0_Icc
    tsupport_psi0_subset := hψ0_supp
    psi0_eventuallyEq_one := fun y hy ↦ hψ0_one y (hχ0_supp hy)
    contDiff_chi := fun m ↦ (hχt_props m).1.div hD_cd fun y ↦ (hD_pos y).ne'
    hasCompactSupport_chi := fun m ↦
      (hχt_props m).2.1.of_isClosed_subset isClosed_closure (hχ_supp m)
    chi_mem_Icc := fun m y ↦ ⟨div_nonneg ((hχt_props m).2.2.1 y).1 (hD_pos y).le, by
      rw [div_le_one (hD_pos y)]
      have h1 : χtilde m y ≤ ∑ k : Fin M, χtilde k y :=
        Finset.single_le_sum (f := fun k ↦ χtilde k y)
          (fun k _ ↦ ((hχt_props k).2.2.1 y).1) (Finset.mem_univ m)
      linarith [(hχt0_Icc y).1, Real.smoothTransition.nonneg (1 - 2 * S_tot y / c_min)]⟩
    tsupport_chi_subset := fun m ↦ (hχ_supp m).trans (hχt_props m).2.2.2.1
    chi_normal_deriv_zero := hχ_norm_zero
    contDiff_psi := fun m ↦ (hψ_props m).1
    hasCompactSupport_psi := fun m ↦ (hψ_props m).2.1
    psi_mem_Icc := fun m ↦ (hψ_props m).2.2.1
    tsupport_psi_subset := fun m ↦ (hψ_props m).2.2.2.1
    psi_eventuallyEq_one := hψ_one
    psi_normal_deriv_zero := fun m ↦ (hψ_props m).2.2.2.2.2
    contDiff_theta := fun m ↦ contDiff_fermiBoxBump hd (by linarith [(chart m).r₀_pos])
      (by linarith [(chart m).r₀_pos]) (by linarith [(chart m).ρ₀_pos])
      (by linarith [(chart m).ρ₀_pos])
    theta_mem_Icc := fun m z ↦ fermiBoxBump_mem_Icc (by linarith [(chart m).r₀_pos])
      (by linarith [(chart m).r₀_pos]) (by linarith [(chart m).ρ₀_pos])
      (by linarith [(chart m).ρ₀_pos]) z
    theta_even := fun m z ↦ fermiBoxBump_even hd (by linarith [(chart m).r₀_pos])
      (by linarith [(chart m).r₀_pos]) (by linarith [(chart m).ρ₀_pos])
      (by linarith [(chart m).ρ₀_pos]) z
    theta_eq_one_on_psi := fun m z hz ↦ fermiBoxBump_eq_one (by linarith [(chart m).r₀_pos])
      (by linarith [(chart m).r₀_pos]) (by linarith [(chart m).ρ₀_pos])
      (by linarith [(chart m).ρ₀_pos]) hz
    tsupport_theta_subset := fun m ↦ tsupport_fermiBoxBump_subset
      (by linarith [(chart m).r₀_pos]) (by linarith [(chart m).r₀_pos])
      (by linarith [(chart m).ρ₀_pos]) (by linarith [(chart m).ρ₀_pos])
    sum_eq_one_nhds_closure := fun y hy ↦ by
      filter_upwards [hD_eq_S y hy] with w hw
      have hpos : D w ≠ 0 := (hD_pos w).ne'
      simp only [χ0, χ, ← Finset.sum_div, ← add_div]
      rw [show χtilde0 w + ∑ m : Fin M, χtilde m w = S_tot w from rfl, ← hw, div_self hpos]
    contDiff_barrier := hbarrier_cd
    hasCompactSupport_barrier := hbarrier_cs
    barrier_normal_deriv := hbarrier_norm
    metricExt_symm := fun m i j z ↦ by
      dsimp only [metricExt, rawMetric]
      by_cases hz : absCoord0 z ∈ fermiBox (chart m).r₀ (chart m).ρ₀
      · simp only [hz, ↓reduceIte]
        rw [real_inner_comm]
        by_cases hij : i = j
        · subst hij; rfl
        · simp [hij, Ne.symm hij]
      · simp only [hz, ↓reduceIte]
        by_cases hij : i = j
        · subst hij; rfl
        · simp [hij, Ne.symm hij]
    metricExt_even := fun m i j z ↦ by simp only [metricExt, absCoord0_reflectCoord0]
    metricExt_block_diag := fun m j z ↦ by
      dsimp only [metricExt, rawMetric]
      by_cases hz : absCoord0 z ∈ fermiBox (chart m).r₀ (chart m).ρ₀
      · simp only [hz, ↓reduceIte]
        rw [(chart m).metric_block_diag _ hz j]
        by_cases hj : j = ⟨0, hd⟩
        · subst hj; simp
        · simp [hj, Ne.symm hj]
      · simp only [hz, ↓reduceIte]
        by_cases hj : j = ⟨0, hd⟩
        · subst hj; simp
        · simp [hj, Ne.symm hj]
    metricExt_elliptic := fun m z ξ ↦ by
      by_cases hz : absCoord0 z ∈ fermiBox (chart m).r₀ (chart m).ρ₀
      · rw [hquad_convex m z hz ξ]
        have hθI : θ m (absCoord0 z) ∈ Icc 0 1 :=
          fermiBoxBump_mem_Icc (by linarith [(chart m).r₀_pos])
            (by linarith [(chart m).r₀_pos]) (by linarith [(chart m).ρ₀_pos])
            (by linarith [(chart m).ρ₀_pos]) (absCoord0 z)
        have he := (chart m).metric_elliptic _ hz ξ
        rw [(hC_at (eFin m).val).2.1] at he
        nlinarith [hθI.1, hθI.2, sq_nonneg ‖ξ‖]
      · dsimp only [metricExt, rawMetric]; simp only [hz, ↓reduceIte]
        rw [hquad_delta]; nlinarith [sq_nonneg ‖ξ‖]
    metricExt_upper := fun m z ξ ↦ by
      by_cases hz : absCoord0 z ∈ fermiBox (chart m).r₀ (chart m).ρ₀
      · rw [hquad_convex m z hz ξ]
        have hθI : θ m (absCoord0 z) ∈ Icc 0 1 :=
          fermiBoxBump_mem_Icc (by linarith [(chart m).r₀_pos])
            (by linarith [(chart m).r₀_pos]) (by linarith [(chart m).ρ₀_pos])
            (by linarith [(chart m).ρ₀_pos]) (absCoord0 z)
        have hu := (chart m).metric_upper _ hz ξ
        rw [(hC_at (eFin m).val).2.2] at hu
        nlinarith [hθI.1, hθI.2, sq_nonneg ‖ξ‖]
      · dsimp only [metricExt, rawMetric]; simp only [hz, ↓reduceIte]
        rw [hquad_delta]; nlinarith [sq_nonneg ‖ξ‖]
    metricExt_lipschitz := ⟨L_max, hL_all⟩
    metricExt_bounded := ⟨B_max, hB_nonneg, hB_all⟩
    metricExt_eq_on_psi := fun m i j z hz hnonneg ↦ by
      have habs : absCoord0 z = z := absCoord0_of_nonneg hd hnonneg
      have hz_box : z ∈ fermiBox (chart m).r₀ (chart m).ρ₀ :=
        closedFermiBox_subset_fermiBox (by linarith [(chart m).r₀_pos])
          (by linarith [(chart m).ρ₀_pos]) hz
      have hθ1 : θ m z = 1 := fermiBoxBump_eq_one (by linarith [(chart m).r₀_pos])
        (by linarith [(chart m).r₀_pos]) (by linarith [(chart m).ρ₀_pos])
        (by linarith [(chart m).ρ₀_pos]) hz
      dsimp only [metricExt]
      rw [habs]
      simp only [rawMetric, hz_box, ↓reduceIte, hθ1, one_mul, sub_self, zero_mul, add_zero]
  }⟩

end GlobalFermiAtlas

end TauCeti.PDE

end
