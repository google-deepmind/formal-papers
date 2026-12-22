/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.EllipticBoundarySystems.DomainRegularity
public import PaperLib.Analysis.NonlinearParabolicRegularity.SmoothDomain

import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.ContDiff.Bounds

/-!
# Regular Domain Geometry, Surface Positivity, Spherical Shells, and Smooth Domains

Reusable Euclidean boundary-geometry infrastructure for boundary homogenization on bounded
$C^{k,\gamma}$ and smooth domains $\Omega \subseteq \mathbb{R}^d$ ($d \ge 2$):

1. **Positive surface measure on boundary balls, open boundary patches, and separated parts**:
   `EllipticPDE.euclideanSurfaceMeasure_ball_frontier_pos`,
   `EllipticPDE.euclideanSurfaceMeasure_inter_open_pos`, and
   `EllipticPDE.euclideanSurfaceMeasure_dirichlet_pos`.
2. **Spherical shell (`annulus`) $C^{k,\gamma}$ domains and separated partitions**:
   `EllipticPDE.frontier_openAnnulus`, `EllipticPDE.exists_hasCkHolderBoundary_annulus`,
   `EllipticPDE.isBoundedCkHolderDomain_annulus`,
   `EllipticPDE.isSeparatedBoundaryPartition_annulus`,
   `EllipticPDE.isSeparatedBoundaryPartition_annulus_inner`, and
   `EllipticPDE.isPreconnected_annulus` ($B(c, r_2) \setminus \overline{B}(c, r_1)$ in
   $\mathbb{R}^d$, $d \ge 2$).
3. **Smooth bounded domains as $C^{k,\gamma}$ domains**:
   `EllipticPDE.exists_hasCkHolderBoundary_of_isSmoothBoundedDomain` and
   `EllipticPDE.isBoundedCkHolderDomain_of_isSmoothBoundedDomain`.

## Main declarations

* `EllipticPDE.euclideanSurfaceMeasure_ball_frontier_pos`,
  `EllipticPDE.euclideanSurfaceMeasure_inter_open_pos`,
  `EllipticPDE.euclideanSurfaceMeasure_dirichlet_pos`
* `EllipticPDE.frontier_openAnnulus`, `EllipticPDE.exists_hasCkHolderBoundary_annulus`,
  `EllipticPDE.isBoundedCkHolderDomain_annulus`, `EllipticPDE.isSeparatedBoundaryPartition_annulus`,
  `EllipticPDE.isSeparatedBoundaryPartition_annulus_inner`, `EllipticPDE.isPreconnected_annulus`
* `EllipticPDE.exists_hasCkHolderBoundary_of_isSmoothBoundedDomain`,
  `EllipticPDE.isBoundedCkHolderDomain_of_isSmoothBoundedDomain`

## References

* Jingzhi Li, Hongyu Liu, Lan Tang, Jiangwen Wang, *Boundary homogenization of a class of
  obstacle problems*, arXiv:2104.06877 (2021) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Metric Set TopologicalSpace Topology
open scoped ContDiff ENNReal InnerProductSpace NNReal

namespace EllipticPDE

open TauCeti.PDE

/-! ### 1. Positive surface measure on frontier balls and separated boundary parts -/

section SurfaceMeasurePositivity

variable {d : ℕ}

private lemma graphPoint_mem_ball_of_norm_lt {n : ℕ} (C : BoundaryGraphChart n)
    {M r : ℝ} (hM : 0 ≤ M) (h0 : C.profile 0 = 0)
    (hlip : ∀ a b : EuclideanSpace ℝ (Fin (n - 1)), |C.profile a - C.profile b| ≤ M * ‖a - b‖)
    {y' : EuclideanSpace ℝ (Fin (n - 1))} (hy' : (1 + M) * ‖y'‖ < r) :
    C.fromCoord (@euclideanSplitJoin n y' (C.profile y')) ∈ ball C.center r := by
  rw [mem_ball, dist_eq_norm, BoundaryGraphChart.fromCoord_apply, add_sub_cancel_left,
    C.rotation.symm.norm_map]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hzero : @euclideanSplitJoin 0 y' (C.profile y') = 0 := by
      ext i; exact Fin.elim0 i
    have hy0 : y' = 0 := by ext i; exact absurd i.isLt (by omega)
    rw [hzero, norm_zero]
    simpa [hy0] using hy'
  · have hsq := norm_sq_euclideanSplitJoin hn y' (C.profile y')
    have hp : |C.profile y'| ≤ M * ‖y'‖ := by simpa [h0] using hlip y' 0
    have hp2 : C.profile y' ^ 2 ≤ (M * ‖y'‖) ^ 2 := by
      rw [← sq_abs]
      exact (sq_le_sq₀ (abs_nonneg _) (mul_nonneg hM (norm_nonneg _))).mpr hp
    have hle : ‖@euclideanSplitJoin n y' (C.profile y')‖ ≤ (1 + M) * ‖y'‖ := by
      rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by linarith) (norm_nonneg _))]
      nlinarith [norm_nonneg y', hsq, hp2]
    exact hle.trans_lt hy'

/-- Every open ball centered at a boundary point of a uniformly Lipschitz domain $\Omega \subseteq
\mathbb{R}^d$ ($d \ge 1$) has strictly positive Euclidean frontier surface measure. -/
theorem euclideanSurfaceMeasure_ball_frontier_pos (hd : 0 < d)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {r₀ M : ℝ} (hL : HasLipschitzBoundary r₀ M Ω)
    {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∈ frontier Ω) {r : ℝ} (hr : 0 < r) :
    0 < euclideanSurfaceMeasure Ω (ball x₀ r) := by
  rw [euclideanSurfaceMeasure_pos_iff_frontierSurfaceMeasure,
    frontierSurfaceMeasure_apply Ω isOpen_ball.measurableSet]
  rcases hasLipschitzBoundary_iff.mp hL with ⟨_, hr₀, hM, _, hcharts⟩
  obtain ⟨C, hC_cent, hC0, hClip, hCmatch⟩ := hcharts x₀ hx₀
  let ρ : ℝ := min (r₀ / 2) (r / (2 * (1 + M)))
  have hρ_pos : 0 < ρ := lt_min (half_pos hr₀) (div_pos hr (by positivity))
  have hpos_b : 0 < μH[(d - 1 : ℕ)] (ball (0 : EuclideanSpace ℝ (Fin (d - 1))) ρ) := by
    rw [pos_iff_ne_zero]
    intro h0
    rw [← Measure.euclideanHausdorffMeasure_eq_zero_iff,
      EuclideanSpace.euclideanHausdorffMeasure_eq_volume (d - 1)] at h0
    exact (measure_ball_pos volume (0 : EuclideanSpace ℝ (Fin (d - 1))) hρ_pos).ne' h0
  let proj : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin (d - 1)) :=
    fun z ↦ tangentialCoord (C.toCoord z)
  have hproj_lip : LipschitzWith 1 proj := LipschitzWith.of_dist_le_mul fun a b ↦ by
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
    have hrot : C.toCoord a - C.toCoord b = C.rotation (a - b) := by
      rw [BoundaryGraphChart.toCoord_apply, BoundaryGraphChart.toCoord_apply, ← map_sub,
        sub_sub_sub_cancel_right]
    have hsub : proj a - proj b = tangentialCoord (C.rotation (a - b)) := by
      rw [← hrot]
      ext i
      simp [proj]
    rw [hsub]
    exact (norm_tangentialCoord_le _).trans_eq (C.rotation.norm_map _)
  have hball_sub :
      ball (0 : EuclideanSpace ℝ (Fin (d - 1))) ρ ⊆ proj '' (ball x₀ r ∩ frontier Ω) := by
    intro y' hy'
    rw [mem_ball_zero_iff] at hy'
    have hy_r0 : ‖y'‖ < r₀ := hy'.trans_le ((min_le_left _ _).trans (half_lt_self hr₀).le)
    have hy_r : (1 + M) * ‖y'‖ < r := by
      have h1 : ‖y'‖ < r / (2 * (1 + M)) := hy'.trans_le (min_le_right _ _)
      have h2 := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * (1 + M))).mp h1
      linarith
    refine ⟨C.fromCoord (@euclideanSplitJoin d y' (C.profile y')), ⟨?_, ?_⟩, by simp [proj]⟩
    · rw [← hC_cent]
      exact graphPoint_mem_ball_of_norm_lt C hM.le hC0 hClip hy_r
    · exact C.graphPoint_mem_frontier hd hr₀ hM.le hC0 hClip hCmatch hy_r0
  have hle := (measure_mono (μ := μH[(d - 1 : ℕ)]) hball_sub).trans
    (hproj_lip.hausdorffMeasure_image_le (Nat.cast_nonneg (d - 1)) (ball x₀ r ∩ frontier Ω))
  simp only [ENNReal.coe_one, ENNReal.one_rpow, one_mul] at hle
  exact hpos_b.trans_le hle

/-- Any open subset meeting the frontier of a bounded Lipschitz domain
$\Omega \subseteq \mathbb{R}^d$ ($d \ge 1$) has strictly positive Euclidean frontier surface
measure. -/
theorem euclideanSurfaceMeasure_inter_open_pos (hd : 0 < d)
    {Ω U : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsBoundedLipschitzDomain Ω)
    (hU : IsOpen U) (hne : (U ∩ frontier Ω).Nonempty) :
    0 < euclideanSurfaceMeasure Ω U := by
  obtain ⟨x₀, hx₀U, hx₀_fr⟩ := hne
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU x₀ hx₀U
  rcases isBoundedLipschitzDomain_iff.mp hΩ with ⟨_, _, _, hL⟩
  exact (euclideanSurfaceMeasure_ball_frontier_pos hd hL hx₀_fr hr).trans_le (measure_mono hball)

/-- In a separated $C^{k,\gamma}$ boundary partition $(\Gamma_D, \Gamma_N)$ of $\Omega \subseteq
\mathbb{R}^d$, if $\Gamma_D$ is nonempty then $\sigma_{\partial}(\Gamma_D) > 0$. -/
theorem euclideanSurfaceMeasure_dirichlet_pos
    {k : ℕ} {γ : ℝ} {Ω ΓD ΓN : Set (EuclideanSpace ℝ (Fin d))}
    (h : IsSeparatedBoundaryPartition k γ Ω ΓD ΓN) (hne : ΓD.Nonempty) :
    0 < euclideanSurfaceMeasure Ω ΓD := by
  have hd : 0 < d := by have := h.isBoundedCkHolderDomain.two_le_dim; omega
  obtain ⟨x₀, hx₀D⟩ := hne
  have hx₀_fr : x₀ ∈ frontier Ω := h.dirichlet_subset_frontier hx₀D
  have hx₀_notN : x₀ ∉ ΓN := Set.disjoint_left.mp h.disjoint hx₀D
  obtain ⟨r, hr, hball_notN⟩ :=
    Metric.isOpen_iff.mp h.isClosed_neumann.isOpen_compl x₀ hx₀_notN
  have hsub : ball x₀ r ∩ frontier Ω ⊆ ΓD := by
    intro y ⟨hyb, hyfr⟩
    rw [← h.union_eq_frontier] at hyfr
    exact hyfr.elim id fun hyN ↦ absurd hyN (hball_notN hyb)
  rcases isBoundedLipschitzDomain_iff.mp h.isBoundedLipschitzDomain with ⟨_, r₀, M, hL⟩
  refine lt_of_lt_of_le (euclideanSurfaceMeasure_ball_frontier_pos hd hL hx₀_fr hr) ?_
  rw [euclideanSurfaceMeasure_apply Ω isOpen_ball.measurableSet,
    euclideanSurfaceMeasure_def, Measure.restrict_apply' isClosed_frontier.measurableSet]
  exact measure_mono (Set.subset_inter hsub Set.inter_subset_right)

end SurfaceMeasurePositivity

/-! ### 2. Spherical Shell (`Annulus`) $C^{k,\gamma}$ Domains and Separated Partitions -/

section AnnulusDomain

variable {d : ℕ}

private lemma exists_inner_hemisphere_profile {m : ℕ} {R : ℝ} (hR : 0 < R) :
    ∃ ψ : EuclideanSpace ℝ (Fin m) → ℝ,
      ContDiff ℝ ∞ ψ ∧ ψ 0 = 0 ∧ (∀ y', R ≤ ‖y'‖ → ψ y' = 0) ∧
      ∀ y', ‖y'‖ < R / 2 → ψ y' = Real.sqrt (R ^ 2 - ‖y'‖ ^ 2) - R := by
  let β : ContDiffBump (0 : ℝ) := ⟨1 / 4, 9 / 16, by norm_num, by norm_num⟩
  let τ : EuclideanSpace ℝ (Fin m) → ℝ := fun y' ↦ R⁻¹ ^ 2 * ‖y'‖ ^ 2
  have hτ : ContDiff ℝ ∞ τ := contDiff_const.mul (contDiff_norm_sq ℝ)
  let rad : EuclideanSpace ℝ (Fin m) → ℝ := fun y' ↦ R ^ 2 - β (τ y') * ‖y'‖ ^ 2
  have hrad_diff : ContDiff ℝ ∞ rad :=
    contDiff_const.sub ((β.contDiff.comp hτ).mul (contDiff_norm_sq ℝ))
  have hrad_pos : ∀ y', 0 < rad y' := fun y' ↦ by
    dsimp only [rad]
    by_cases hlt : τ y' < 9 / 16
    · have hy' : ‖y'‖ ^ 2 < 9 / 16 * R ^ 2 := by
        have hm := mul_lt_mul_of_pos_right hlt (sq_pos_of_pos hR)
        have hc : R⁻¹ ^ 2 * ‖y'‖ ^ 2 * R ^ 2 = ‖y'‖ ^ 2 := by field_simp
        dsimp only [τ] at hm
        linarith
      have hmul := mul_le_mul (β.le_one (x := τ y')) hy'.le (sq_nonneg _) zero_le_one
      nlinarith [sq_pos_of_pos hR]
    · have h0 : β (τ y') = 0 := β.zero_of_le_dist (by
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (by dsimp [τ]; positivity)]
        exact not_lt.mp hlt)
      rw [h0, zero_mul, sub_zero]
      exact sq_pos_of_pos hR
  let ψ : EuclideanSpace ℝ (Fin m) → ℝ := fun y' ↦ Real.sqrt (rad y') - R
  refine ⟨ψ, (contDiff_iff_contDiffAt.mpr fun y' ↦
    hrad_diff.contDiffAt.sqrt (hrad_pos y').ne').sub contDiff_const, ?_, ?_, ?_⟩
  · have hb0 : β 0 = 1 := β.one_of_mem_closedBall (mem_closedBall_self β.rIn_pos.le)
    simp [ψ, rad, τ, hb0, Real.sqrt_sq hR.le]
  · intro y' hy'
    have hge : β.rOut ≤ dist (τ y') 0 := by
      rw [Real.dist_eq, sub_zero]
      have h1 : 1 ≤ τ y' := by
        have hsq := (sq_le_sq₀ hR.le (norm_nonneg _)).mpr hy'
        have hm := mul_le_mul_of_nonneg_left hsq (sq_nonneg R⁻¹)
        have hc : R⁻¹ ^ 2 * R ^ 2 = 1 := by field_simp
        dsimp only [τ]
        linarith
      rw [abs_of_nonneg (by linarith)]
      change (9 / 16 : ℝ) ≤ _
      linarith
    simp [ψ, rad, β.zero_of_le_dist hge, Real.sqrt_sq hR.le]
  · intro y' hy'
    have hmem : τ y' ∈ closedBall 0 β.rIn := by
      rw [mem_closedBall, Real.dist_eq, sub_zero, abs_of_nonneg (by dsimp [τ]; positivity)]
      have hsq := (sq_lt_sq₀ (norm_nonneg _) (by positivity : 0 ≤ R / 2)).mpr hy'
      have hm := mul_lt_mul_of_pos_left hsq (sq_pos_of_pos (inv_pos.mpr hR))
      have hc : R⁻¹ ^ 2 * (R / 2) ^ 2 = 1 / 4 := by field_simp; ring
      change τ y' ≤ 1 / 4
      dsimp only [τ]
      linarith
    simp [ψ, rad, β.one_of_mem_closedBall hmem]

private lemma exists_ckHolder_bound_zero_outside {k : ℕ} {γ R : ℝ} (hγ₁ : γ ≤ 1)
    {m : ℕ} {ψ : EuclideanSpace ℝ (Fin m) → ℝ}
    (hψ : ContDiff ℝ ((k + 1 : ℕ) : WithTop ℕ∞) ψ)
    (hzero : ∀ x : EuclideanSpace ℝ (Fin m), R ≤ ‖x‖ → ψ x = 0) :
    ∃ M : ℝ, 0 < M ∧
      (∀ j ≤ k, ∀ x : EuclideanSpace ℝ (Fin m), ‖iteratedFDeriv ℝ j ψ x‖ ≤ M) ∧
      (0 < γ → ∀ a b : EuclideanSpace ℝ (Fin m),
        ‖iteratedFDeriv ℝ k ψ a - iteratedFDeriv ℝ k ψ b‖ ≤ M * ‖a - b‖ ^ γ) := by
  have hcs : HasCompactSupport ψ := HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin m)) R) fun x hx ↦ by
      rw [mem_closedBall_zero_iff]
      by_contra! hgt
      exact hx (hzero x hgt.le)
  have hψ_k0 : ContDiff ℝ (k : ℕ) ψ := hψ.of_le (by exact_mod_cast Nat.le_succ k)
  obtain ⟨C₁, _, hC₁⟩ := hcs.exists_bound_iteratedFDeriv_of_contDiff hψ_k0
  have hψ_k : ContDiff ℝ 1 (iteratedFDeriv ℝ k ψ) :=
    hψ.iteratedFDeriv_right (by push_cast; rw [add_comm])
  obtain ⟨C₂, hH, _⟩ := hψ_k.exists_holderWith_and_norm_le_of_hasCompactSupport
    (hcs.iteratedFDeriv k) (Real.toNNReal_le_iff_le_coe.mpr hγ₁)
  refine ⟨max C₁ C₂ + 1, by positivity, fun j hj x ↦
    (hC₁ j hj x).trans ((le_max_left _ _).trans (by linarith)), fun hγ₀ a b ↦ ?_⟩
  have hdist := hH.dist_le a b
  rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal γ hγ₀.le] at hdist
  exact hdist.trans (mul_le_mul_of_nonneg_right
    ((le_max_right C₁ C₂).trans (by linarith)) (Real.rpow_nonneg (norm_nonneg _) _))

/-- Frontier of the open spherical shell `ball c r₂ \ closedBall c r₁` (`0 < r₁ < r₂`) in `ℝᵈ`
(`d ≥ 1`) is the disjoint union `sphere c r₂ ∪ sphere c r₁`. -/
theorem frontier_openAnnulus (hd : 0 < d) (c : EuclideanSpace ℝ (Fin d))
    {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr : r₁ < r₂) :
    frontier (ball c r₂ \ closedBall c r₁) = sphere c r₂ ∪ sphere c r₁ := by
  have hr₂ : 0 < r₂ := hr₁.trans hr
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := by
    have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    infer_instance
  have hcl : closure (ball c r₂ \ closedBall c r₁) = closedBall c r₂ \ ball c r₁ := by
    refine Subset.antisymm ?_ ?_
    · refine closure_minimal (fun x ⟨hx2, hx1⟩ ↦ ⟨ball_subset_closedBall hx2, fun h ↦ hx1 ?_⟩)
        (isClosed_closedBall.sdiff isOpen_ball)
      exact ball_subset_closedBall h
    · rintro x ⟨hx2, hx1⟩
      rw [mem_closedBall] at hx2
      rw [mem_ball, not_lt] at hx1
      rw [Metric.mem_closure_iff]
      intro ε hε
      rcases eq_or_ne x c with rfl | hxc
      · rw [dist_self] at hx1
        linarith
      · have hdist_pos : 0 < dist x c := dist_pos.mpr hxc
        let u := (dist x c)⁻¹ • (x - c)
        have hu : ‖u‖ = 1 := by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr dist_nonneg), dist_eq_norm,
            inv_mul_cancel₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxc))]
        let δ : ℝ := min (ε / 2) ((r₂ - r₁) / 4)
        have hδ_pos : 0 < δ := lt_min (half_pos hε) (by linarith)
        let s : ℝ := if dist x c ≤ (r₁ + r₂) / 2 then
          min ((r₁ + r₂) / 2) (dist x c + δ)
        else max ((r₁ + r₂) / 2) (dist x c - δ)
        have hs_range : r₁ < s ∧ s < r₂ := by
          dsimp only [s]
          split_ifs with hle
          · exact ⟨lt_min (by linarith) (by linarith),
              lt_of_le_of_lt (min_le_left _ _) (by linarith)⟩
          · exact ⟨lt_of_lt_of_le (by linarith) (le_max_left _ _),
              max_lt (by linarith) (by linarith)⟩
        have hs_dist : |s - dist x c| ≤ ε / 2 := by
          dsimp only [s]
          split_ifs with hle
          · have h1 : min ((r₁ + r₂) / 2) (dist x c + δ) ≤ dist x c + δ := min_le_right _ _
            have h2 : dist x c ≤ min ((r₁ + r₂) / 2) (dist x c + δ) :=
              le_min hle (by linarith)
            rw [abs_of_nonneg (by linarith)]
            exact (sub_le_iff_le_add'.mpr h1).trans (min_le_left _ _)
          · push Not at hle
            have h1 : dist x c - δ ≤ max ((r₁ + r₂) / 2) (dist x c - δ) := le_max_right _ _
            have h2 : max ((r₁ + r₂) / 2) (dist x c - δ) ≤ dist x c :=
              max_le hle.le (by linarith)
            rw [abs_of_nonpos (by linarith)]
            linarith [min_le_left (ε / 2) ((r₂ - r₁) / 4)]
        refine ⟨c + s • u, ⟨?_, ?_⟩, ?_⟩
        · rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
            Real.norm_of_nonneg (hr₁.trans hs_range.1).le, hu, mul_one]
          exact hs_range.2
        · rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
            Real.norm_of_nonneg (hr₁.trans hs_range.1).le, hu, mul_one, not_le]
          exact hs_range.1
        · have hx_eq : x = c + dist x c • u := by
            simp only [u, smul_smul, mul_inv_cancel₀ hdist_pos.ne', one_smul, add_sub_cancel]
          rw [hx_eq, dist_eq_norm, add_sub_add_left_eq_sub, ← sub_smul, norm_smul, hu, mul_one,
            Real.norm_eq_abs, abs_sub_comm]
          linarith
  have hopen : IsOpen (ball c r₂ \ closedBall c r₁) := isOpen_ball.sdiff isClosed_closedBall
  rw [frontier, hopen.interior_eq, hcl]
  ext x
  simp only [Set.mem_sdiff, mem_closedBall, mem_ball, not_lt, not_le, mem_union, mem_sphere]
  constructor
  · rintro ⟨⟨hx2, hx1⟩, hnot⟩
    by_cases hlt2 : dist x c < r₂
    · exact Or.inr (le_antisymm (not_lt.mp fun hgt ↦ hnot ⟨hlt2, hgt⟩) hx1)
    · exact Or.inl (le_antisymm hx2 (not_lt.mp hlt2))
  · rintro (rfl | rfl)
    · exact ⟨⟨le_rfl, hr.le⟩, fun ⟨hlt, _⟩ ↦ lt_irrefl _ hlt⟩
    · exact ⟨⟨hr.le, le_rfl⟩, fun ⟨_, hgt⟩ ↦ lt_irrefl _ hgt⟩

/-- Every open spherical shell `ball c r₂ \ closedBall c r₁` (`d ≥ 2`, `0 < r₁ < r₂`) has a
uniformly $C^{k,\gamma}$ boundary for all $k \ge 1$ and $\gamma \in [0, 1]$. -/
theorem exists_hasCkHolderBoundary_annulus {k : ℕ} {γ : ℝ} (hd : 2 ≤ d) (hk : 1 ≤ k)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) (c : EuclideanSpace ℝ (Fin d)) {r₁ r₂ : ℝ}
    (hr₁ : 0 < r₁) (hr : r₁ < r₂) :
    ∃ r₀ M : ℝ, HasCkHolderBoundary k γ r₀ M (ball c r₂ \ closedBall c r₁) := by
  have hd_pos : 0 < d := by omega
  have hr₂ : 0 < r₂ := hr₁.trans hr
  obtain ⟨r₀₂, M₂, hck₂⟩ := exists_hasCkHolderBoundary_ball hd hk hγ₀ hγ₁ hr₂ c
  rcases hasCkHolderBoundary_iff.mp hck₂ with ⟨_, _, _, _, hr₀₂_pos, hM₂_pos, _, hcharts₂⟩
  obtain ⟨ψ₁, hψ₁_cd, hψ₁0, hψ₁_zero, hψ₁_cap⟩ :=
    exists_inner_hemisphere_profile (m := d - 1) hr₁
  obtain ⟨M₁, hM₁_pos, hbd_M₁, hhold_M₁⟩ :=
    exists_ckHolder_bound_zero_outside (k := k) (γ := γ) hγ₁
      (hψ₁_cd.of_le (WithTop.coe_le_coe.mpr le_top)) hψ₁_zero
  let M : ℝ := max M₂ M₁
  have hM_pos : 0 < M := lt_of_lt_of_le hM₁_pos (le_max_right _ _)
  let r₀ : ℝ :=
    min (min (r₀₂ / (2 * M + 2)) (r₁ / (4 * (2 * M + 2)))) ((r₂ - r₁) / (4 * (2 * M + 2)))
  have hr₀_pos : 0 < r₀ :=
    lt_min (lt_min (div_pos hr₀₂_pos (by positivity)) (div_pos hr₁ (by positivity)))
      (div_pos (sub_pos.mpr hr) (by positivity))
  have hr₀_r₀₂ : r₀ ≤ r₀₂ := by
    have h1 : r₀ ≤ r₀₂ / (2 * M + 2) := (min_le_left _ _).trans (min_le_left _ _)
    have h2 : (1 : ℝ) ≤ 2 * M + 2 := by linarith
    exact h1.trans (div_le_self hr₀₂_pos.le h2)
  have hcyl_r₀₂ : (2 * M + 2) * r₀ ≤ r₀₂ := by
    have h1 : r₀ ≤ r₀₂ / (2 * M + 2) := (min_le_left _ _).trans (min_le_left _ _)
    exact (le_div_iff₀' (by positivity : (0 : ℝ) < 2 * M + 2)).mp h1
  have hcyl_lt_half : (2 * M + 2) * r₀ ≤ (r₂ - r₁) / 4 := by
    have h1 : r₀ ≤ (r₂ - r₁) / (4 * (2 * M + 2)) := min_le_right _ _
    have h2 : (2 * M + 2) * ((r₂ - r₁) / (4 * (2 * M + 2))) = (r₂ - r₁) / 4 := by
      have hne : (2 * M + 2 : ℝ) ≠ 0 := by positivity
      field_simp
    nlinarith [mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 * M + 2)]
  have hr₀_half₁ : r₀ ≤ r₁ / 2 := by
    have hle : r₀ ≤ r₁ / (4 * (2 * M + 2)) := (min_le_left _ _).trans (min_le_right _ _)
    calc r₀ ≤ r₁ / (4 * (2 * M + 2)) := hle
      _ ≤ r₁ / 4 := div_le_div_of_nonneg_left hr₁.le (by positivity) (by nlinarith)
      _ ≤ r₁ / 2 := by linarith
  have hcyl_vert₁ : (2 * M + 2) * r₀ ≤ r₁ / 4 := by
    have hle : r₀ ≤ r₁ / (4 * (2 * M + 2)) := (min_le_left _ _).trans (min_le_right _ _)
    have h2 : (2 * M + 2) * (r₁ / (4 * (2 * M + 2))) = r₁ / 4 := by
      have hne : (2 * M + 2 : ℝ) ≠ 0 := by positivity
      field_simp
    nlinarith [mul_le_mul_of_nonneg_left hle (by positivity : (0 : ℝ) ≤ 2 * M + 2)]
  have hopen : IsOpen (ball c r₂ \ closedBall c r₁) := isOpen_ball.sdiff isClosed_closedBall
  have hnorm_cyl_lt : ∀ {y : EuclideanSpace ℝ (Fin d)},
      y ∈ boundaryCylinder d r₀ M → ‖y‖ < (r₂ - r₁) / 2 := fun {y} hy ↦ by
    rcases mem_boundaryCylinder.mp hy with ⟨hy1, hy2⟩
    have hy1' : ‖tangentialCoord y‖ < (2 * M + 2) * r₀ := by nlinarith
    have hsq := norm_sq_euclideanSplitJoin hd_pos (tangentialCoord y) (verticalCoord y)
    rw [euclideanSplitJoin_tangentialCoord_verticalCoord] at hsq
    have hy_le : ‖y‖ ≤ ‖tangentialCoord y‖ + |verticalCoord y| := by
      rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), hsq, ← sq_abs (verticalCoord y)]
      nlinarith [norm_nonneg (tangentialCoord y), abs_nonneg (verticalCoord y)]
    linarith
  refine ⟨r₀, M, hasCkHolderBoundary_iff.mpr
    ⟨hd_pos, hk, hγ₀, hγ₁, hr₀_pos, hM_pos, hopen, fun z hz ↦ ?_⟩⟩
  rw [frontier_openAnnulus hd_pos c hr₁ hr] at hz
  have hM₂_le : M₂ ≤ M := le_max_left _ _
  have hM₁_le : M₁ ≤ M := le_max_right _ _
  rcases hz with hz2 | hz1
  · have hz2_fr : z ∈ frontier (ball c r₂) := by rwa [frontier_ball c hr₂.ne']
    obtain ⟨C, hC_cent, hC0, hCcd, hCbd, hChold, hCmatch⟩ := hcharts₂ z hz2_fr
    have hsub_cyl : boundaryCylinder d r₀ M ⊆ boundaryCylinder d r₀₂ M₂ := fun y hy ↦ by
      rcases mem_boundaryCylinder.mp hy with ⟨hy1, hy2⟩
      have h1 : (2 * M + 2) * r₀ ≤ (2 * M₂ + 2) * r₀₂ :=
        hcyl_r₀₂.trans (by nlinarith [hM₂_pos, hr₀₂_pos])
      exact mem_boundaryCylinder.mpr ⟨hy1.trans_le hr₀_r₀₂, hy2.trans_le h1⟩
    have hnot_c1 : ∀ y ∈ boundaryCylinder d r₀ M, r₁ < dist (C.fromCoord y) c := fun y hy ↦ by
      have hdist_yz : dist (C.fromCoord y) z = ‖y‖ := by
        rw [dist_eq_norm, BoundaryGraphChart.fromCoord_apply, hC_cent, add_sub_cancel_left,
          C.rotation.symm.norm_map]
      have hzc : dist z c = r₂ := mem_sphere.mp hz2
      have htri := dist_triangle z (C.fromCoord y) c
      rw [dist_comm z (C.fromCoord y), hdist_yz] at htri
      linarith [hnorm_cyl_lt hy]
    refine ⟨C, hC_cent, hC0, hCcd, fun m hm x ↦ (hCbd m hm x).trans hM₂_le,
      fun hγ a b ↦ (hChold hγ a b).trans (mul_le_mul_of_nonneg_right hM₂_le
        (Real.rpow_nonneg (norm_nonneg _) _)), ?_⟩
    rw [BoundaryGraphChart.matchesCylinder_iff, frontier_openAnnulus hd_pos c hr₁ hr]
    rcases BoundaryGraphChart.matchesCylinder_iff.mp hCmatch with ⟨hΩ2, hfr2⟩
    rw [frontier_ball c hr₂.ne'] at hfr2
    constructor
    · ext y
      simp only [mem_inter_iff, C.mem_image_toCoord, Set.mem_sdiff, mem_closedBall, not_le,
        mem_ofPred_eq]
      constructor
      · rintro ⟨⟨hyb2, _⟩, hyc⟩
        have hmem : y ∈ C.toCoord '' ball c r₂ ∩ boundaryCylinder d r₀₂ M₂ :=
          ⟨C.mem_image_toCoord.mpr hyb2, hsub_cyl hyc⟩
        rw [hΩ2, mem_ofPred_eq] at hmem
        exact ⟨hyc, hmem.2⟩
      · rintro ⟨hyc, hprof⟩
        have hmem : y ∈ {y | y ∈ boundaryCylinder d r₀₂ M₂ ∧
            C.profile (tangentialCoord y) < verticalCoord y} := ⟨hsub_cyl hyc, hprof⟩
        rw [← hΩ2, mem_inter_iff, C.mem_image_toCoord] at hmem
        exact ⟨⟨hmem.1, hnot_c1 y hyc⟩, hyc⟩
    · ext y
      simp only [mem_inter_iff, C.mem_image_toCoord, mem_union, mem_sphere, mem_ofPred_eq]
      constructor
      · rintro ⟨hyu, hyc⟩
        have hy2 : C.fromCoord y ∈ sphere c r₂ :=
          hyu.elim id fun h ↦ absurd (hnot_c1 y hyc) (by linarith [mem_sphere.mp h])
        have hmem : y ∈ C.toCoord '' sphere c r₂ ∩ boundaryCylinder d r₀₂ M₂ :=
          ⟨C.mem_image_toCoord.mpr hy2, hsub_cyl hyc⟩
        rw [hfr2, mem_ofPred_eq] at hmem
        exact ⟨hyc, hmem.2⟩
      · rintro ⟨hyc, hprof⟩
        have hmem : y ∈ {y | y ∈ boundaryCylinder d r₀₂ M₂ ∧
            verticalCoord y = C.profile (tangentialCoord y)} := ⟨hsub_cyl hyc, hprof⟩
        rw [← hfr2, mem_inter_iff, C.mem_image_toCoord] at hmem
        exact ⟨Or.inl hmem.1, hyc⟩
  · rw [mem_sphere, dist_eq_norm] at hz1
    let e_in : EuclideanSpace ℝ (Fin d) := @euclideanSplitJoin d 0 1
    have he_norm : ‖e_in‖ = 1 := by
      rw [← sq_eq_sq₀ (norm_nonneg e_in) zero_le_one, norm_sq_euclideanSplitJoin hd_pos]
      simp
    let u : EuclideanSpace ℝ (Fin d) := r₁⁻¹ • (z - c)
    have hu_norm : ‖u‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr₁.le), hz1, inv_mul_cancel₀ hr₁.ne']
    let Q : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) := (ℝ ∙ (u - e_in))ᗮ.reflection
    have hQz : Q (z - c) = r₁ • e_in := by
      have hzu : z - c = r₁ • u := by simp [u, smul_smul, mul_inv_cancel₀ hr₁.ne']
      rw [hzu, map_smul, Submodule.reflection_sub (hu_norm.trans he_norm.symm)]
    let C : BoundaryGraphChart d := { center := z, rotation := Q, profile := ψ₁ }
    have hfrom_sq : ∀ y : EuclideanSpace ℝ (Fin d),
        dist (C.fromCoord y) c ^ 2 = ‖tangentialCoord y‖ ^ 2 + (verticalCoord y + r₁) ^ 2 := by
      intro y
      have hsub : C.fromCoord y - c = Q.symm (y + r₁ • e_in) := by
        simp only [BoundaryGraphChart.fromCoord_apply, C, map_add, Q.symm_apply_eq.mpr hQz.symm]
        abel
      have hsplit : y + r₁ • e_in =
          @euclideanSplitJoin d (tangentialCoord y) (verticalCoord y + r₁) := by
        have hRe_t : tangentialCoord (r₁ • e_in) = 0 := by ext i; simp [e_in, i.isLt]
        have hRe_v : verticalCoord (r₁ • e_in) = r₁ := by
          rw [verticalCoord_apply_of_pos hd_pos, PiLp.smul_apply, smul_eq_mul]
          have he1 : e_in ⟨d - 1, Nat.sub_lt hd_pos zero_lt_one⟩ = 1 := by simp [e_in]
          rw [he1, mul_one]
        rw [← euclideanSplitJoin_tangentialCoord_verticalCoord (y + r₁ • e_in), tangentialCoord_add,
          verticalCoord_add, hRe_t, hRe_v, add_zero]
      rw [dist_eq_norm, hsub, Q.symm.norm_map, hsplit, norm_sq_euclideanSplitJoin hd_pos]
    have hlt_r2 : ∀ y ∈ boundaryCylinder d r₀ M, dist (C.fromCoord y) c < r₂ := fun y hy ↦ by
      have hdist_yz : dist (C.fromCoord y) z = ‖y‖ := by
        rw [dist_eq_norm, BoundaryGraphChart.fromCoord_apply, add_sub_cancel_left,
          C.rotation.symm.norm_map]
      calc dist (C.fromCoord y) c ≤ dist (C.fromCoord y) z + dist z c := dist_triangle _ _ _
        _ = ‖y‖ + r₁ := by rw [hdist_yz, dist_eq_norm, hz1]
        _ < (r₂ - r₁) / 2 + r₁ := by linarith [hnorm_cyl_lt hy]
        _ < r₂ := by linarith
    have hcyl_iff : ∀ y ∈ boundaryCylinder d r₀ M,
        (r₁ < dist (C.fromCoord y) c ↔ ψ₁ (tangentialCoord y) < verticalCoord y) ∧
        (dist (C.fromCoord y) c = r₁ ↔ verticalCoord y = ψ₁ (tangentialCoord y)) := by
      intro y hy
      rcases mem_boundaryCylinder.mp hy with ⟨hty, hvy⟩
      have hty_half : ‖tangentialCoord y‖ < r₁ / 2 := hty.trans_le hr₀_half₁
      have hvy_qtr : |verticalCoord y| < r₁ / 4 := hvy.trans_le hcyl_vert₁
      have hv_pos : 0 < verticalCoord y + r₁ := by rw [abs_lt] at hvy_qtr; linarith
      have hrad_y : 0 < r₁ ^ 2 - ‖tangentialCoord y‖ ^ 2 := by
        nlinarith [norm_nonneg (tangentialCoord y)]
      set S : ℝ := Real.sqrt (r₁ ^ 2 - ‖tangentialCoord y‖ ^ 2)
      have hS_pos : 0 < S := Real.sqrt_pos.mpr hrad_y
      have hS_sq : S ^ 2 = r₁ ^ 2 - ‖tangentialCoord y‖ ^ 2 := Real.sq_sqrt hrad_y.le
      have hψ_eq : ψ₁ (tangentialCoord y) = S - r₁ := hψ₁_cap _ hty_half
      have hd_sq := hfrom_sq y
      refine ⟨?_, ?_⟩
      · rw [← sq_lt_sq₀ hr₁.le dist_nonneg, hd_sq, hψ_eq]
        exact ⟨fun hlt ↦ by have := (sq_lt_sq₀ hS_pos.le hv_pos.le).mp (by linarith); linarith,
          fun hlt ↦ by have := (sq_lt_sq₀ hS_pos.le hv_pos.le).mpr (by linarith); linarith⟩
      · rw [← sq_eq_sq₀ dist_nonneg hr₁.le, hd_sq, hψ_eq]
        exact ⟨fun heq ↦ by have := (sq_eq_sq₀ hv_pos.le hS_pos.le).mp (by linarith); linarith,
          fun heq ↦ by have := (sq_eq_sq₀ hv_pos.le hS_pos.le).mpr (by linarith); linarith⟩
    refine ⟨C, rfl, hψ₁0, hψ₁_cd.of_le (WithTop.coe_le_coe.mpr le_top),
      fun m hm x ↦ (hbd_M₁ m hm x).trans hM₁_le,
      fun hγ a b ↦ (hhold_M₁ hγ a b).trans (mul_le_mul_of_nonneg_right hM₁_le
        (Real.rpow_nonneg (norm_nonneg _) _)), ?_⟩
    rw [BoundaryGraphChart.matchesCylinder_iff, frontier_openAnnulus hd_pos c hr₁ hr]
    constructor
    · ext y
      simp only [mem_inter_iff, C.mem_image_toCoord, Set.mem_sdiff, mem_ball, mem_closedBall,
        not_le, mem_ofPred_eq]
      exact ⟨fun ⟨⟨_, hy1⟩, hyc⟩ ↦ ⟨hyc, (hcyl_iff y hyc).1.mp hy1⟩,
        fun ⟨hyc, hlt⟩ ↦ ⟨⟨hlt_r2 y hyc, (hcyl_iff y hyc).1.mpr hlt⟩, hyc⟩⟩
    · ext y
      simp only [mem_inter_iff, C.mem_image_toCoord, mem_union, mem_sphere, mem_ofPred_eq]
      exact ⟨fun ⟨hyu, hyc⟩ ↦ ⟨hyc, (hcyl_iff y hyc).2.mp
          (hyu.elim (fun h2 ↦ absurd (hlt_r2 y hyc) (by linarith)) id)⟩,
        fun ⟨hyc, heq⟩ ↦ ⟨Or.inr ((hcyl_iff y hyc).2.mpr heq), hyc⟩⟩

/-- Positive witness: every open spherical shell `ball c r₂ \ closedBall c r₁`
(`d ≥ 2`, `0 < r₁ < r₂`) is a bounded $C^{k,\gamma}$ domain for all $k \ge 1$ and
$\gamma \in [0, 1]$. -/
theorem isBoundedCkHolderDomain_annulus {k : ℕ} {γ : ℝ} (hd : 2 ≤ d) (hk : 1 ≤ k)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) (c : EuclideanSpace ℝ (Fin d)) {r₁ r₂ : ℝ}
    (hr₁ : 0 < r₁) (hr : r₁ < r₂) :
    IsBoundedCkHolderDomain k γ (ball c r₂ \ closedBall c r₁) := by
  have hd_pos : 0 < d := by omega
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd_pos⟩ 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  let p : EuclideanSpace ℝ (Fin d) := c + ((r₁ + r₂) / 2) • e₀
  have hm_pos : 0 ≤ (r₁ + r₂) / 2 := by linarith
  have hp_mem : p ∈ ball c r₂ \ closedBall c r₁ := by
    simp only [p, Set.mem_sdiff, mem_ball, mem_closedBall, not_le, dist_eq_norm,
      add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hm_pos, he₀, mul_one]
    exact ⟨by linarith, by linarith⟩
  exact isBoundedCkHolderDomain_iff.mpr ⟨hd, isBounded_ball.subset Set.sdiff_subset, ⟨p, hp_mem⟩,
    exists_hasCkHolderBoundary_annulus hd hk hγ₀ hγ₁ c hr₁ hr⟩

/-- The outer/inner sphere partition `(sphere c r₂, sphere c r₁)` of an open spherical shell
`ball c r₂ \ closedBall c r₁` (`d ≥ 2`, `0 < r₁ < r₂`) is a separated $C^{k,\gamma}$ boundary
partition. -/
theorem isSeparatedBoundaryPartition_annulus {k : ℕ} {γ : ℝ} (hd : 2 ≤ d) (hk : 1 ≤ k)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) (c : EuclideanSpace ℝ (Fin d)) {r₁ r₂ : ℝ}
    (hr₁ : 0 < r₁) (hr : r₁ < r₂) :
    IsSeparatedBoundaryPartition k γ (ball c r₂ \ closedBall c r₁) (sphere c r₂) (sphere c r₁) := by
  refine isSeparatedBoundaryPartition_iff.mpr
    ⟨isBoundedCkHolderDomain_annulus hd hk hγ₀ hγ₁ c hr₁ hr,
      isClosed_sphere, isClosed_sphere, (frontier_openAnnulus (by omega) c hr₁ hr).symm,
      Set.disjoint_left.mpr fun x h2 h1 ↦ ?_⟩
  rw [mem_sphere] at h2 h1
  linarith

/-- Swapped inner/outer sphere partition `(sphere c r₁, sphere c r₂)` of an open spherical shell
`ball c r₂ \ closedBall c r₁` (`d ≥ 2`, `0 < r₁ < r₂`). -/
theorem isSeparatedBoundaryPartition_annulus_inner {k : ℕ} {γ : ℝ} (hd : 2 ≤ d) (hk : 1 ≤ k)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) (c : EuclideanSpace ℝ (Fin d)) {r₁ r₂ : ℝ}
    (hr₁ : 0 < r₁) (hr : r₁ < r₂) :
    IsSeparatedBoundaryPartition k γ (ball c r₂ \ closedBall c r₁) (sphere c r₁) (sphere c r₂) := by
  refine isSeparatedBoundaryPartition_iff.mpr
    ⟨isBoundedCkHolderDomain_annulus hd hk hγ₀ hγ₁ c hr₁ hr,
      isClosed_sphere, isClosed_sphere,
      ((frontier_openAnnulus (by omega) c hr₁ hr).trans (Set.union_comm _ _)).symm,
      Set.disjoint_left.mpr fun x h1 h2 ↦ ?_⟩
  rw [mem_sphere] at h1 h2
  linarith

/-- For `d ≥ 2` and `0 < r₁ < r₂`, the open spherical shell `ball c r₂ \ closedBall c r₁` is
path-connected (hence preconnected). -/
theorem isPreconnected_annulus (hd : 2 ≤ d) (c : EuclideanSpace ℝ (Fin d))
    {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr : r₁ < r₂) :
    IsPreconnected (ball c r₂ \ closedBall c r₁) := by
  let Ω : Set (EuclideanSpace ℝ (Fin d)) := ball c r₂ \ closedBall c r₁
  set m : ℝ := (r₁ + r₂) / 2 with hm_def
  have hm : 0 < m := by rw [hm_def]; linarith
  have hm_r1 : r₁ < m := by rw [hm_def]; linarith
  have hm_r2 : m < r₂ := by rw [hm_def]; linarith
  have hm_mem : ∀ w : EuclideanSpace ℝ (Fin d), ‖w‖ = 1 → c + m • w ∈ Ω := fun w hw ↦ by
    simp only [Ω, Set.mem_sdiff, mem_ball, mem_closedBall, not_le, dist_eq_norm,
      add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hm.le, hw, mul_one]
    exact ⟨hm_r2, hm_r1⟩
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, by omega⟩ 1
  let e₁ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨1, by omega⟩ 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  have he₁ : ‖e₁‖ = 1 := by simp [e₁]
  have h01 : (⟨0, by omega⟩ : Fin d) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
  have he_ne_neg : e₀ ≠ -e₁ := fun h ↦ by
    have h0 := congrArg (fun v ↦ v ⟨0, by omega⟩) h
    simp [e₀, e₁, h01] at h0
  have he_neg_ne_neg : -e₀ ≠ -e₁ := fun h ↦ by
    have h0 := congrArg (fun v ↦ v ⟨0, by omega⟩) h
    simp [e₀, e₁, h01] at h0
  have hbase : ∀ x ∈ Ω, JoinedIn Ω x (c + m • e₀) := fun x hx ↦ by
    rcases hx with ⟨hx2, hx1⟩
    rw [mem_ball, dist_eq_norm] at hx2
    rw [mem_closedBall, dist_eq_norm, not_le] at hx1
    have hxc : ‖x - c‖ ≠ 0 := (hr₁.trans hx1).ne'
    let u : EuclideanSpace ℝ (Fin d) := ‖x - c‖⁻¹ • (x - c)
    have hu : ‖u‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ hxc]
    have hrad : JoinedIn Ω x (c + m • u) := by
      let ρ : ℝ → ℝ := fun t ↦ (1 - t) * ‖x - c‖ + t * m
      have hρ_range : ∀ t ∈ Icc (0 : ℝ) 1, r₁ < ρ t ∧ ρ t < r₂ := fun t ht ↦ by
        dsimp only [ρ]
        have hmin1 : 0 < min (‖x - c‖ - r₁) (m - r₁) := lt_min (by linarith) (by linarith)
        have hmin2 : 0 < min (r₂ - ‖x - c‖) (r₂ - m) := lt_min (by linarith) (by linarith)
        have hlo : r₁ < (1 - t) * ‖x - c‖ + t * m := by
          nlinarith [min_le_left (‖x - c‖ - r₁) (m - r₁),
            min_le_right (‖x - c‖ - r₁) (m - r₁), ht.1, ht.2]
        have hhi : (1 - t) * ‖x - c‖ + t * m < r₂ := by
          nlinarith [min_le_left (r₂ - ‖x - c‖) (r₂ - m),
            min_le_right (r₂ - ‖x - c‖) (r₂ - m), ht.1, ht.2]
        exact ⟨hlo, hhi⟩
      let p : Path x (c + m • u) :=
        { toFun := fun t ↦ c + ρ t • u
          continuous_toFun := continuous_const.add
            ((((continuous_const.sub continuous_subtypeVal).mul continuous_const).add
              (continuous_subtypeVal.mul continuous_const)).smul continuous_const)
          source' := by simp [ρ, u, smul_smul, mul_inv_cancel₀ hxc]
          target' := by simp [ρ] }
      refine ⟨p, fun t ↦ ?_⟩
      rcases hρ_range t ⟨t.property.1, t.property.2⟩ with ⟨hlo, hhi⟩
      change c + ρ t • u ∈ Ω
      simp only [Ω, Set.mem_sdiff, mem_ball, mem_closedBall, not_le, dist_eq_norm,
        add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (hr₁.trans hlo).le, hu, mul_one]
      exact ⟨hhi, hlo⟩
    have hsphere : ∀ {w₁ w₂ : EuclideanSpace ℝ (Fin d)},
        ‖w₁‖ = 1 → ‖w₂‖ = 1 → w₁ ≠ -w₂ → JoinedIn Ω (c + m • w₁) (c + m • w₂) := by
      intro w₁ w₂ hw₁ hw₂ hne
      let γ : ℝ → EuclideanSpace ℝ (Fin d) := fun t ↦ (1 - t) • w₁ + t • w₂
      have hγ_ne : ∀ t : unitInterval, γ t ≠ 0 := fun t h0 ↦ by
        have hcomb : ((1 : ℝ) - (t : ℝ)) • w₁ = -((t : ℝ) • w₂) := eq_neg_of_add_eq_zero_left h0
        have hnorm := congrArg norm hcomb
        rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr t.property.2), hw₁, mul_one,
          norm_neg, norm_smul, Real.norm_of_nonneg t.property.1, hw₂, mul_one] at hnorm
        have ht_half : (t : ℝ) = 1 / 2 := by linarith
        rw [ht_half] at hcomb
        have h12 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
        rw [h12] at hcomb
        have h2 : (1 / 2 : ℝ) • w₁ = (1 / 2 : ℝ) • (-w₂) := by simpa [smul_neg] using hcomb
        exact hne (smul_right_injective (EuclideanSpace ℝ (Fin d))
          (by norm_num : (1 / 2 : ℝ) ≠ 0) h2)
      let f : unitInterval → Ω := fun t ↦
        ⟨c + (m / ‖γ t‖) • γ t, by
          have hgn : ‖γ t‖ ≠ 0 := norm_ne_zero_iff.mpr (hγ_ne t)
          have hunit : ‖‖γ t‖⁻¹ • γ t‖ = 1 := by
            rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
              inv_mul_cancel₀ hgn]
          simpa only [div_eq_mul_inv, smul_smul] using hm_mem _ hunit⟩
      have hf_cont : Continuous f := Continuous.subtype_mk (continuous_const.add
        ((continuous_const.div ((Continuous.smul (continuous_const.sub continuous_subtypeVal)
          continuous_const).add (Continuous.smul continuous_subtypeVal continuous_const)).norm
          (fun t ↦ norm_ne_zero_iff.mpr (hγ_ne t))).smul
          ((Continuous.smul (continuous_const.sub continuous_subtypeVal) continuous_const).add
            (Continuous.smul continuous_subtypeVal continuous_const)))) _
      refine ⟨{ toFun := fun t ↦ (f t : EuclideanSpace ℝ (Fin d))
                continuous_toFun := continuous_subtypeVal.comp hf_cont
                source' := by simp [f, γ, hw₁]
                target' := by simp [f, γ, hw₂] },
        fun t ↦ (f t).property⟩
    by_cases hue : u = -e₀
    · refine hrad.trans ?_
      rw [hue]
      exact (hsphere (by simpa [norm_neg] using he₀) he₁ he_neg_ne_neg).trans
        (hsphere he₁ he₀ (fun h ↦ he_ne_neg (by rw [h, neg_neg])))
    · exact hrad.trans (hsphere hu he₀ hue)
  exact (IsPathConnected.isConnected
    ⟨c + m • e₀, hm_mem e₀ he₀, fun y hy ↦ (hbase y hy).symm⟩).isPreconnected

end AnnulusDomain

/-! ### 3. Smooth Bounded Domains as Bounded $C^{k,\gamma}$ Domains -/

section SmoothDomainsCkHolder

private lemma iteratedFDeriv_comp_vadd_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {m : ℕ} (hf : ContDiff ℝ m f) (hm : 1 ≤ m) (w : E) (c : ℝ) (x : E) :
    iteratedFDeriv ℝ m (fun y ↦ f (w + y) - c) x = iteratedFDeriv ℝ m f (w + x) := by
  have hcd1 : ContDiffAt ℝ m (fun y ↦ f (w + y)) x :=
    hf.contDiffAt.comp x (contDiffAt_const.add contDiffAt_id)
  have hfn : (fun y ↦ f (w + y) - c) = (fun y ↦ f (w + y)) - fun _ ↦ c := rfl
  rw [hfn, iteratedFDeriv_sub_apply hcd1 contDiffAt_const, iteratedFDeriv_const_of_ne (by omega) c,
    iteratedFDeriv_comp_add_left]
  simp

private lemma continuous_tangentialCoord {d : ℕ} (hd : 0 < d) :
    Continuous (@tangentialCoord d) := by
  have hfn : (@tangentialCoord d) = fun x ↦ (euclideanSplitEquiv hd x).snd :=
    funext fun x ↦ (snd_euclideanSplitEquiv hd x).symm
  rw [hfn]
  exact (WithLp.continuous_snd 2 ℝ (EuclideanSpace ℝ (Fin (d - 1)))).comp
    (euclideanSplitEquiv hd).continuous

private lemma matchesCylinder_frontier_of_mem_iff {d : ℕ} (hd_pos : 0 < d) {r₀ M : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_open : IsOpen Ω)
    (C : BoundaryGraphChart d) (hC_cont : Continuous C.profile)
    (hmem : ∀ y ∈ boundaryCylinder d r₀ M,
      C.fromCoord y ∈ Ω ↔ C.profile (tangentialCoord y) < verticalCoord y) :
    C.MatchesCylinder r₀ M Ω := by
  rw [BoundaryGraphChart.matchesCylinder_iff]
  have h1 : C.toCoord '' Ω ∩ boundaryCylinder d r₀ M =
      {y | y ∈ boundaryCylinder d r₀ M ∧ C.profile (tangentialCoord y) < verticalCoord y} := by
    ext y
    simp only [mem_inter_iff, C.mem_image_toCoord, mem_ofPred_eq]
    exact ⟨fun ⟨hΩy, hyc⟩ ↦ ⟨hyc, (hmem y hyc).mp hΩy⟩,
      fun ⟨hyc, hlt⟩ ↦ ⟨(hmem y hyc).mpr hlt, hyc⟩⟩
  refine ⟨h1, ?_⟩
  have hcyl_open : IsOpen (boundaryCylinder d r₀ M) := by
    rw [boundaryCylinder_def]
    exact (isOpen_lt (continuous_tangentialCoord hd_pos).norm continuous_const).inter
      (isOpen_lt (continuous_verticalCoord d).abs continuous_const)
  have hprof_cont : Continuous (fun y : EuclideanSpace ℝ (Fin d) ↦
      C.profile (tangentialCoord y)) :=
    hC_cont.comp (continuous_tangentialCoord hd_pos)
  ext y
  simp only [mem_inter_iff, C.mem_image_toCoord, mem_ofPred_eq]
  constructor
  · rintro ⟨hyfr, hyc⟩
    refine ⟨hyc, ?_⟩
    have hy_not_Ω : C.fromCoord y ∉ Ω := by
      have h := hyfr.2
      rwa [hΩ_open.interior_eq] at h
    have hle : verticalCoord y ≤ C.profile (tangentialCoord y) :=
      not_lt.mp ((hmem y hyc).not.mp hy_not_Ω)
    by_contra hlt_neg
    have hlt : verticalCoord y < C.profile (tangentialCoord y) :=
      lt_of_le_of_ne hle hlt_neg
    let U : Set (EuclideanSpace ℝ (Fin d)) :=
      boundaryCylinder d r₀ M ∩ {w | verticalCoord w < C.profile (tangentialCoord w)}
    have hU_open : IsOpen U := hcyl_open.inter (isOpen_lt (continuous_verticalCoord d) hprof_cont)
    have hto_cont : Continuous C.toCoord := by
      simp_rw [BoundaryGraphChart.toCoord_def]
      exact C.rotation.continuous.comp (continuous_id.sub continuous_const)
    have hV_open : IsOpen (C.toCoord ⁻¹' U) := hU_open.preimage hto_cont
    have hx_mem : C.fromCoord y ∈ C.toCoord ⁻¹' U := by
      rw [mem_preimage, C.toCoord_fromCoord]
      exact ⟨hyc, hlt⟩
    obtain ⟨z, hzV, hzΩ⟩ := mem_closure_iff.mp hyfr.1 (C.toCoord ⁻¹' U) hV_open hx_mem
    rw [mem_preimage] at hzV
    have hlt1 : verticalCoord (C.toCoord z) < C.profile (tangentialCoord (C.toCoord z)) := hzV.2
    have hlt2 : C.profile (tangentialCoord (C.toCoord z)) < verticalCoord (C.toCoord z) :=
      (hmem (C.toCoord z) hzV.1).mp (by simpa [C.fromCoord_toCoord] using hzΩ)
    linarith
  · rintro ⟨hyc, heq⟩
    refine ⟨⟨?_, ?_⟩, hyc⟩
    · rw [Metric.mem_closure_iff]
      intro ε hε
      obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp hcyl_open y hyc
      let t : ℝ := min (δ / 2) (ε / 2)
      have ht_pos : 0 < t := lt_min (half_pos hδ_pos) (half_pos hε)
      let e_d : EuclideanSpace ℝ (Fin d) := @euclideanSplitJoin d 0 t
      have he_d_norm : ‖e_d‖ = t := by
        rw [← sq_eq_sq₀ (norm_nonneg _) ht_pos.le, norm_sq_euclideanSplitJoin hd_pos]
        simp
      have hy_ed_cyl : y + e_d ∈ boundaryCylinder d r₀ M := by
        apply hδ_sub
        rw [mem_ball, dist_eq_norm, add_sub_cancel_left, he_d_norm]
        exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ_pos)
      have hprof_eq : C.profile (tangentialCoord (y + e_d)) = C.profile (tangentialCoord y) := by
        have h0 : tangentialCoord e_d = 0 := by ext i; simp [e_d]
        rw [tangentialCoord_add, h0, add_zero]
      have hy_ed_mem : C.fromCoord (y + e_d) ∈ Ω := by
        refine (hmem (y + e_d) hy_ed_cyl).mpr ?_
        rw [hprof_eq, ← heq, verticalCoord_add, verticalCoord_euclideanSplitJoin hd_pos]
        linarith
      refine ⟨C.fromCoord (y + e_d), hy_ed_mem, ?_⟩
      rw [dist_eq_norm, BoundaryGraphChart.fromCoord_apply, BoundaryGraphChart.fromCoord_apply,
        add_sub_add_left_eq_sub, ← map_sub, C.rotation.symm.norm_map, sub_add_cancel_left,
        norm_neg, he_d_norm]
      exact lt_of_le_of_lt (min_le_right _ _) (half_lt_self hε)
    · rw [hΩ_open.interior_eq]
      exact (hmem y hyc).not.mpr (by rw [heq]; exact lt_irrefl _)

private lemma exists_localCkHolderChart_of_smooth {d k : ℕ} {γ : ℝ} (hd : 2 ≤ d)
    (hγ₁ : γ ≤ 1) {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ_open : IsOpen Ω)
    (hΩ_bdry : ∀ x₀ ∈ frontier Ω, ∃ (V : Set (EuclideanSpace ℝ (Fin d)))
      (φ : EuclideanSpace ℝ (Fin d) → ℝ), IsOpen V ∧ x₀ ∈ V ∧ ContDiff ℝ ∞ φ ∧
      φ x₀ = 0 ∧ gradient φ x₀ ≠ 0 ∧ V ∩ Ω = V ∩ {x | φ x < 0})
    {z₀ : EuclideanSpace ℝ (Fin d)} (hz₀ : z₀ ∈ frontier Ω) :
    ∃ (r₀ M : ℝ) (C : BoundaryGraphChart d),
      0 < r₀ ∧ 0 < M ∧ C.center = z₀ ∧ C.profile 0 = 0 ∧
      ContDiff ℝ ((k + 1 : ℕ) : WithTop ℕ∞) C.profile ∧
      (∀ m ≤ k, ∀ x : EuclideanSpace ℝ (Fin (d - 1)), ‖iteratedFDeriv ℝ m C.profile x‖ ≤ M) ∧
      (0 < γ → ∀ a b : EuclideanSpace ℝ (Fin (d - 1)),
        ‖iteratedFDeriv ℝ k C.profile a - iteratedFDeriv ℝ k C.profile b‖ ≤ M * ‖a - b‖ ^ γ) ∧
      C.MatchesCylinder r₀ M Ω := by
  have hd_pos : 0 < d := by omega
  obtain ⟨V, φ, hV_open, hz₀V, hφ_cd, hφ0, hgrad_ne, hVΩ⟩ := hΩ_bdry z₀ hz₀
  let g : EuclideanSpace ℝ (Fin d) := gradient φ z₀
  have hg_pos : 0 < ‖g‖ := norm_pos_iff.mpr hgrad_ne
  let ν : EuclideanSpace ℝ (Fin d) := -(‖g‖⁻¹ • g)
  have hν_norm : ‖ν‖ = 1 := by
    simp only [ν, norm_neg, norm_smul, norm_inv, norm_norm]
    exact inv_mul_cancel₀ hg_pos.ne'
  let e_in : EuclideanSpace ℝ (Fin d) :=
    EuclideanSpace.single ⟨d - 1, Nat.sub_lt hd_pos zero_lt_one⟩ 1
  have he_in_norm : ‖e_in‖ = 1 := by simp [e_in]
  let Q : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) := (ℝ ∙ (ν - e_in))ᗮ.reflection
  have hQg : Q g = -(‖g‖ • e_in) := by
    have hg_eq : g = -(‖g‖ • ν) := by
      simp only [ν, smul_neg, neg_neg, smul_smul, mul_inv_cancel₀ hg_pos.ne', one_smul]
    nth_rw 1 [hg_eq]
    rw [map_neg, map_smul, Submodule.reflection_sub (hν_norm.trans he_in_norm.symm)]
  let F : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ -φ (z₀ + Q.symm y)
  have hF_cd : ContDiff ℝ ∞ F :=
    (hφ_cd.comp (contDiff_const.add Q.symm.toContinuousLinearEquiv.contDiff)).neg
  let vCoordL : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
    EuclideanSpace.proj ⟨d - 1, Nat.sub_lt hd_pos zero_lt_one⟩
  have hvCoordL_eq : ∀ y, vCoordL y = verticalCoord y := fun y ↦ by
    simp [vCoordL, verticalCoord_apply_of_pos hd_pos]
  have hF_fd0 : HasFDerivAt F (‖g‖ • vCoordL) 0 := by
    have hφ_fd : HasFDerivAt φ (innerSL ℝ g) (z₀ + Q.symm 0) := by
      have hdiff : DifferentiableAt ℝ φ z₀ := (hφ_cd.differentiable (by simp)) z₀
      have hfg : fderiv ℝ φ z₀ = innerSL ℝ g := by ext v; simp [g, inner_gradient_left]
      simpa using hfg ▸ hdiff.hasFDerivAt
    have haff : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ z₀ + Q.symm y)
        (Q.symm : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) 0 := by
      simpa using (Q.symm : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)).hasFDerivAt
        (x := (0 : EuclideanSpace ℝ (Fin d))).const_add z₀
    have hcomp := (hφ_fd.comp (0 : EuclideanSpace ℝ (Fin d)) haff).neg
    refine hcomp.congr_fderiv ?_
    ext v
    simp only [neg_apply, ContinuousLinearMap.comp_apply, smul_apply, smul_eq_mul,
      innerSL_apply_apply]
    have h1 : ⟪g, (Q.symm : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) v⟫_ℝ =
        ⟪Q g, v⟫_ℝ := by
      simpa using (Q.inner_map_map g (Q.symm v)).symm
    rw [h1, hQg, inner_neg_left, neg_neg, real_inner_smul_left]
    have he_inner : ⟪e_in, v⟫_ℝ = vCoordL v := by
      simp [e_in, vCoordL, EuclideanSpace.inner_single_left]
    rw [he_inner]
  let P_split := (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ
    (EuclideanSpace ℝ (Fin (d - 1)))).symm.trans
    (euclideanSplitEquiv hd_pos).symm.toContinuousLinearEquiv
  have hP_split_apply : ∀ (t : ℝ) (y' : EuclideanSpace ℝ (Fin (d - 1))),
      P_split (t, y') = @euclideanSplitJoin d y' t := fun t y' ↦ by
    change (euclideanSplitEquiv hd_pos).symm (WithLp.toLp 2 (t, y')) =
      @euclideanSplitJoin d y' t
    rw [euclideanSplitEquiv_symm_apply]
    rfl
  let tanL : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin (d - 1)) :=
    (WithLp.sndL 2 ℝ ℝ (EuclideanSpace ℝ (Fin (d - 1)))).comp
      (euclideanSplitEquiv hd_pos).toContinuousLinearMap
  have htanL_apply : ∀ y, tanL y = tangentialCoord y := fun y ↦ by
    simp [tanL]
  let G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun y ↦ P_split (F y, tanL y)
  have hG_cd : ContDiffAt ℝ ∞ G 0 :=
    (P_split.contDiff.contDiffAt).comp 0 (hF_cd.contDiffAt.prodMk tanL.contDiff.contDiffAt)
  let L : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d) :=
    { toFun := fun v ↦ P_split (‖g‖ * vCoordL v, tanL v)
      map_add' := fun u v ↦ by
        rw [map_add, map_add, mul_add]
        exact P_split.map_add (‖g‖ * vCoordL u, tanL u) (‖g‖ * vCoordL v, tanL v)
      map_smul' := fun c v ↦ by
        rw [map_smul, map_smul, smul_eq_mul, mul_left_comm, ← smul_eq_mul c]
        exact P_split.map_smul c (‖g‖ * vCoordL v, tanL v)
      invFun := fun w ↦ P_split (‖g‖⁻¹ * vCoordL w, tanL w)
      left_inv := fun v ↦ by
        dsimp only
        rw [hP_split_apply, hP_split_apply]
        simp only [htanL_apply, hvCoordL_eq, tangentialCoord_euclideanSplitJoin,
          verticalCoord_euclideanSplitJoin hd_pos, ← mul_assoc, inv_mul_cancel₀ hg_pos.ne',
          one_mul, euclideanSplitJoin_tangentialCoord_verticalCoord]
      right_inv := fun w ↦ by
        dsimp only
        rw [hP_split_apply, hP_split_apply]
        simp only [htanL_apply, hvCoordL_eq, tangentialCoord_euclideanSplitJoin,
          verticalCoord_euclideanSplitJoin hd_pos, ← mul_assoc, mul_inv_cancel₀ hg_pos.ne',
          one_mul, euclideanSplitJoin_tangentialCoord_verticalCoord]
      continuous_toFun := P_split.continuous.comp
        ((continuous_const.mul vCoordL.continuous).prodMk tanL.continuous)
      continuous_invFun := P_split.continuous.comp
        ((continuous_const.mul vCoordL.continuous).prodMk tanL.continuous) }
  have hG_fd : HasFDerivAt G (L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) 0 := by
    have hprod := hF_fd0.prodMk (tanL.hasFDerivAt (x := (0 : EuclideanSpace ℝ (Fin d))))
    have hcomp := (P_split.hasFDerivAt (x := (F 0, tanL 0))).comp
      (0 : EuclideanSpace ℝ (Fin d)) hprod
    refine hcomp.congr_fderiv ?_
    ext v; rfl
  have hinf_ne : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  let P_inv := hG_cd.toOpenPartialHomeomorph G hG_fd hinf_ne
  have hG0 : G 0 = 0 := by
    have hF0 : F 0 = 0 := by simp [F, hφ0]
    change P_split (F 0, tanL 0) = 0
    rw [hF0, map_zero]
    exact P_split.map_zero
  have hP_tgt : (0 : EuclideanSpace ℝ (Fin d)) ∈ P_inv.target := by
    simpa [P_inv, hG0] using hG_cd.image_mem_toOpenPartialHomeomorph_target hG_fd hinf_ne
  have hPsymm_eq_inv : (P_inv.symm : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) =
      hG_cd.localInverse hG_fd hinf_ne := rfl
  have hPsymm0 : P_inv.symm 0 = 0 := by
    rw [hPsymm_eq_inv]
    simpa [hG0] using hG_cd.localInverse_apply_image hG_fd hinf_ne
  have hPsymm_cd : ContDiffAt ℝ ∞ P_inv.symm 0 := by
    rw [hPsymm_eq_inv]
    simpa [hG0] using hG_cd.to_localInverse hG_fd hinf_ne
  let ι : EuclideanSpace ℝ (Fin (d - 1)) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    P_split.toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ ℝ _)
  have hι_apply : ∀ y', ι y' = @euclideanSplitJoin d y' 0 := fun y' ↦ hP_split_apply 0 y'
  let ψ_loc : EuclideanSpace ℝ (Fin (d - 1)) → ℝ := fun y' ↦ vCoordL (P_inv.symm (ι y'))
  have hψ_loc0 : ψ_loc 0 = 0 := by simp [ψ_loc, map_zero, hPsymm0]
  have hψ_loc_cd : ContDiffAt ℝ ∞ ψ_loc 0 :=
    vCoordL.contDiff.contDiffAt.comp 0
      ((by simpa [map_zero] using hPsymm_cd : ContDiffAt ℝ ∞ P_inv.symm (ι 0)).comp 0
        ι.contDiff.contDiffAt)
  obtain ⟨U₁, hU₁_nhds, hU₁_cd⟩ :=
    hψ_loc_cd.contDiffOn (m := ((k + 1 : ℕ) : WithTop ℕ∞)) (by simp) (by simp)
  obtain ⟨ρ₁, hρ₁_pos, hρ₁_sub⟩ := Metric.mem_nhds_iff.mp hU₁_nhds
  have hF_diff : Differentiable ℝ F := hF_cd.differentiable (by simp)
  have hdF_cont : Continuous (fun y ↦ fderiv ℝ F y e_in) :=
    (ContinuousLinearMap.apply ℝ ℝ e_in).continuous.comp (hF_cd.continuous_fderiv (by simp))
  have hdF0 : 0 < fderiv ℝ F 0 e_in := by
    rw [hF_fd0.fderiv]; simpa [vCoordL, e_in] using hg_pos
  have hU₂_open : IsOpen ({y | 0 < fderiv ℝ F y e_in} ∩
      ((fun y ↦ z₀ + Q.symm y) ⁻¹' V)) :=
    (isOpen_lt continuous_const hdF_cont).inter
      (hV_open.preimage (continuous_const.add Q.symm.continuous))
  have h0U₂ : (0 : EuclideanSpace ℝ (Fin d)) ∈
      {y | 0 < fderiv ℝ F y e_in} ∩ ((fun y ↦ z₀ + Q.symm y) ⁻¹' V) :=
    ⟨hdF0, by simpa using hz₀V⟩
  obtain ⟨r_U, hrU_pos, hrU⟩ := Metric.isOpen_iff.mp hU₂_open 0 h0U₂
  obtain ⟨b₁, hb₁_pos, hb₁W⟩ :=
    Metric.isOpen_iff.mp (P_inv.open_target.preimage ι.continuous) 0
      (by simpa [map_zero] using hP_tgt)
  set r_cut : ℝ := min ρ₁ (min (r_U / 2) b₁)
  have hr_cut_pos : 0 < r_cut := lt_min hρ₁_pos (lt_min (half_pos hrU_pos) hb₁_pos)
  let β : ContDiffBump (0 : EuclideanSpace ℝ (Fin (d - 1))) :=
    ⟨r_cut / 2, 3 * r_cut / 4, by positivity, by linarith⟩
  let ψ : EuclideanSpace ℝ (Fin (d - 1)) → ℝ := fun y' ↦ β y' • ψ_loc y'
  have hβ_cd : ContDiffOn ℝ ((k + 1 : ℕ) : WithTop ℕ∞) (β : EuclideanSpace ℝ (Fin (d - 1)) → ℝ)
      (ball 0 r_cut) :=
    ((β.contDiff : ContDiff ℝ ∞ (β : EuclideanSpace ℝ (Fin (d - 1)) → ℝ)).of_le
      (by simp)).contDiffOn
  have hψ_cd : ContDiff ℝ ((k + 1 : ℕ) : WithTop ℕ∞) ψ :=
    (hU₁_cd.mono (fun _ hy ↦ hρ₁_sub (ball_subset_ball (min_le_left _ _) hy)))
      |>.contDiff_smul_of_tsupport_subset isOpen_ball hβ_cd
      (by rw [β.tsupport_eq]; exact closedBall_subset_ball (by
        change 3 * r_cut / 4 < r_cut; linarith))
  have hψ0 : ψ 0 = 0 := by simp [ψ, hψ_loc0]
  have hψ_zero : ∀ y', r_cut ≤ ‖y'‖ → ψ y' = 0 := fun y' hy' ↦ by
    have hge : β.rOut ≤ dist y' 0 := by
      change (3 * r_cut / 4 : ℝ) ≤ dist y' 0
      rw [dist_zero_right]
      linarith
    simp [ψ, β.zero_of_le_dist hge]
  obtain ⟨M, hM_pos, hbd_M, hhold_M⟩ :=
    exists_ckHolder_bound_zero_outside (k := k) (γ := γ) hγ₁ hψ_cd hψ_zero
  have hψ_cont0 : ContinuousAt ψ_loc 0 := hψ_loc_cd.continuousAt
  have hψ_ev : ∀ᶠ y' in 𝓝 (0 : EuclideanSpace ℝ (Fin (d - 1))), |ψ_loc y'| < r_U / 4 := by
    have hlt : ∀ᶠ t in 𝓝 (ψ_loc 0), |t| < r_U / 4 := by
      rw [hψ_loc0]
      exact (isOpen_lt continuous_abs continuous_const).mem_nhds
        (by simpa [abs_zero] using div_pos hrU_pos (by norm_num : (0 : ℝ) < 4))
    exact hψ_cont0.eventually hlt
  obtain ⟨b₂, hb₂_pos, hb₂_lt⟩ := Metric.eventually_nhds_iff_ball.mp hψ_ev
  let r₀ : ℝ := min (r_cut / 2) (min b₂ (r_U / (4 * (2 * M + 2))))
  have hr₀_pos : 0 < r₀ :=
    lt_min (half_pos hr_cut_pos) (lt_min hb₂_pos (div_pos hrU_pos (by positivity)))
  let C : BoundaryGraphChart d := { center := z₀, rotation := Q, profile := ψ }
  refine ⟨r₀, M, C, hr₀_pos, hM_pos, rfl, hψ0, hψ_cd, hbd_M, hhold_M,
    matchesCylinder_frontier_of_mem_iff hd_pos hΩ_open C hψ_cd.continuous fun y hy ↦ ?_⟩
  rcases mem_boundaryCylinder.mp hy with ⟨hty, hvy⟩
  have hty_cut : ‖tangentialCoord y‖ < r_cut / 2 := hty.trans_le (min_le_left _ _)
  have hty_b1 : ‖tangentialCoord y‖ < b₁ :=
    hty_cut.trans_le ((half_le_self hr_cut_pos.le).trans
      ((min_le_right _ _).trans (min_le_right _ _)))
  have hty_b2 : ‖tangentialCoord y‖ < b₂ :=
    hty.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hty_rU2 : ‖tangentialCoord y‖ < r_U / 2 :=
    hty_cut.trans_le ((half_le_self hr_cut_pos.le).trans
      ((min_le_right _ _).trans (min_le_left _ _)))
  have hvy_qtr : |verticalCoord y| < r_U / 4 := by
    have h1 : r₀ ≤ r_U / (4 * (2 * M + 2)) := (min_le_right _ _).trans (min_le_right _ _)
    have h2 : (2 * M + 2) * r₀ ≤ r_U / 4 := by
      have hne : (2 * M + 2 : ℝ) ≠ 0 := by positivity
      have heq : (2 * M + 2) * (r_U / (4 * (2 * M + 2))) = r_U / 4 := by field_simp
      nlinarith [mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 * M + 2)]
    exact hvy.trans_le h2
  have hψ_eq : ψ (tangentialCoord y) = ψ_loc (tangentialCoord y) := by
    have hmem : tangentialCoord y ∈ closedBall (0 : EuclideanSpace ℝ (Fin (d - 1))) β.rIn := by
      rw [mem_closedBall_zero_iff]; exact hty_cut.le
    simp [ψ, β.one_of_mem_closedBall hmem]
  have hψ_mem : ψ (tangentialCoord y) ∈ Ioo (-(r_U / 4)) (r_U / 4) := by
    rw [hψ_eq]; exact abs_lt.mp (hb₂_lt _ (mem_ball_zero_iff.mpr hty_b2))
  have hline_U : ∀ s ∈ Ioo (-(r_U / 4)) (r_U / 4),
      @euclideanSplitJoin d (tangentialCoord y) s ∈
        {w | 0 < fderiv ℝ F w e_in} ∩ ((fun w ↦ z₀ + Q.symm w) ⁻¹' V) := fun s hs ↦ by
    apply hrU
    rw [mem_ball_zero_iff, ← sq_lt_sq₀ (norm_nonneg _) hrU_pos.le,
      norm_sq_euclideanSplitJoin hd_pos]
    have h1 : s ^ 2 < (r_U / 2) ^ 2 := by
      rw [← sq_abs]; exact sq_lt_sq' (by linarith [abs_nonneg s]) (by
        have := abs_lt.mpr hs; linarith)
    have h2 : ‖tangentialCoord y‖ ^ 2 < (r_U / 2) ^ 2 :=
      sq_lt_sq' (by linarith [norm_nonneg (tangentialCoord y)]) hty_rU2
    nlinarith
  have hy_V : C.fromCoord y ∈ V := by
    have h1 := (hline_U (verticalCoord y) (abs_lt.mp hvy_qtr)).2
    simpa [C, BoundaryGraphChart.fromCoord_apply, euclideanSplitJoin_tangentialCoord_verticalCoord]
      using h1
  have hmem_iff : C.fromCoord y ∈ Ω ↔ 0 < F y := by
    have h1 : C.fromCoord y ∈ V ∩ Ω ↔ C.fromCoord y ∈ V ∩ {x | φ x < 0} := by rw [hVΩ]
    simp only [mem_inter_iff, hy_V, true_and, mem_ofPred_eq] at h1
    simpa [F, C, BoundaryGraphChart.fromCoord_apply] using h1
  have hy_tgt : ι (tangentialCoord y) ∈ P_inv.target :=
    hb₁W (mem_ball_zero_iff.mpr hty_b1)
  have hG_inv : G (P_inv.symm (ι (tangentialCoord y))) = ι (tangentialCoord y) :=
    P_inv.right_inv hy_tgt
  have hPsymm_eq : P_inv.symm (ι (tangentialCoord y)) =
      @euclideanSplitJoin d (tangentialCoord y) (ψ (tangentialCoord y)) := by
    have hG_tan : ∀ z, tangentialCoord (G z) = tangentialCoord z := fun z ↦ by
      dsimp [G]; rw [hP_split_apply, tangentialCoord_euclideanSplitJoin, htanL_apply]
    have htan : tangentialCoord (P_inv.symm (ι (tangentialCoord y))) = tangentialCoord y := by
      have h1 := congrArg tangentialCoord hG_inv
      rw [hG_tan] at h1
      conv_rhs at h1 => rw [hι_apply, tangentialCoord_euclideanSplitJoin]
      exact h1
    have hvert : verticalCoord (P_inv.symm (ι (tangentialCoord y))) = ψ (tangentialCoord y) := by
      rw [hψ_eq]
      exact (hvCoordL_eq _).symm
    rw [← euclideanSplitJoin_tangentialCoord_verticalCoord (P_inv.symm (ι (tangentialCoord y))),
      htan, hvert]
  have hF_zero : F (@euclideanSplitJoin d (tangentialCoord y) (ψ (tangentialCoord y))) = 0 := by
    have hG_v : ∀ z, verticalCoord (G z) = F z := fun z ↦ by
      dsimp [G]; rw [hP_split_apply, verticalCoord_euclideanSplitJoin hd_pos]
    have hv := congrArg verticalCoord hG_inv
    rw [hG_v] at hv
    conv_rhs at hv => rw [hι_apply, verticalCoord_euclideanSplitJoin hd_pos]
    rwa [← hPsymm_eq]
  let line : ℝ → EuclideanSpace ℝ (Fin d) := fun s ↦ @euclideanSplitJoin d (tangentialCoord y) s
  have hline_deriv : ∀ s : ℝ, HasDerivAt line e_in s := fun s ↦ by
    have he_eq : e_in = P_split (1, 0) := by
      rw [hP_split_apply]
      ext i
      rcases eq_or_ne i ⟨d - 1, Nat.sub_lt hd_pos zero_lt_one⟩ with rfl | hi
      · simp [e_in]
      · have hi_lt : i.val < d - 1 := by
          have := i.isLt
          have hne : i.val ≠ d - 1 := fun h ↦ hi (Fin.ext h)
          omega
        simp [e_in, Fin.ext_iff, hi_lt, (Nat.ne_of_lt hi_lt)]
    have h1 : HasDerivAt (fun t : ℝ ↦ (t, (0 : EuclideanSpace ℝ (Fin (d - 1))))) (1, 0) s :=
      (hasDerivAt_id s).prodMk (hasDerivAt_const s 0)
    have hshift : line = fun t ↦ @euclideanSplitJoin d (tangentialCoord y) 0 +
        P_split (t, 0) := by
      ext t i; simp [line, hP_split_apply]; split_ifs <;> ring
    rw [hshift, he_eq]
    simpa using ((P_split.hasFDerivAt (x := (s, 0))).comp_hasDerivAt s h1).const_add
      (@euclideanSplitJoin d (tangentialCoord y) 0)
  have hf_strict : StrictMonoOn (fun s ↦ F (line s)) (Ioo (-(r_U / 4)) (r_U / 4)) := by
    have hline_cont : Continuous line := by
      have hfn : line = fun s ↦ P_split (s, tangentialCoord y) :=
        funext fun s ↦ (hP_split_apply s _).symm
      rw [hfn]
      exact P_split.continuous.comp (continuous_id.prodMk continuous_const)
    refine strictMonoOn_of_deriv_pos (convex_Ioo _ _)
      (hF_cd.continuous.comp hline_cont).continuousOn fun s hs ↦ ?_
    rw [interior_Ioo] at hs
    have hderiv : HasDerivAt (fun t ↦ F (line t)) (fderiv ℝ F (line s) e_in) s :=
      (hF_diff (line s)).hasFDerivAt.comp_hasDerivAt s (hline_deriv s)
    rw [hderiv.deriv]
    exact (hline_U s hs).1
  rw [hmem_iff, ← hF_zero]
  have hy_eq : line (verticalCoord y) = y := euclideanSplitJoin_tangentialCoord_verticalCoord y
  have h1 := hf_strict.lt_iff_lt hψ_mem (abs_lt.mp hvy_qtr)
  simpa [line, hy_eq] using h1

/-- Every smooth bounded domain in $\mathbb{R}^d$ ($d \ge 2$) has a uniformly $C^{k,\gamma}$
boundary for all $k \ge 1$ and $\gamma \in [0, 1]$. -/
theorem exists_hasCkHolderBoundary_of_isSmoothBoundedDomain {d k : ℕ} {γ : ℝ} (hd : 2 ≤ d)
    (hk : 1 ≤ k) (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsSmoothBoundedDomain Ω) :
    ∃ r₀ M : ℝ, HasCkHolderBoundary k γ r₀ M Ω := by
  have hd_pos : 0 < d := by omega
  rcases isSmoothBoundedDomain_iff.mp hΩ with ⟨hΩ_open, hΩ_bdd, hΩ_bdry⟩
  by_cases hfr : (frontier Ω).Nonempty
  · choose r_loc M_loc C_loc hr_loc hM_loc hC_cent hC0 hCcd hCbd hChold hCmatch using
      fun x : frontier Ω ↦ exists_localCkHolderChart_of_smooth hd hγ₁ hΩ_open hΩ_bdry x.property
    let δ : frontier Ω → ℝ := fun x ↦ min (r_loc x / 4) ((2 * M_loc x + 2) * r_loc x / 4)
    have hδ_pos : ∀ x : frontier Ω, 0 < δ x := fun x ↦
      lt_min (by linarith [hr_loc x]) (by positivity [hM_loc x, hr_loc x])
    have hK_cpt : IsCompact (frontier Ω) :=
      hΩ_bdd.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
    obtain ⟨t, ht_cov⟩ := hK_cpt.elim_finite_subcover (fun x : frontier Ω ↦ ball x.val (δ x))
      (fun _ ↦ isOpen_ball) (fun z hz ↦ mem_iUnion.mpr ⟨⟨z, hz⟩, mem_ball_self (hδ_pos _)⟩)
    obtain ⟨z_ref, hz_ref⟩ := hfr
    have ht_ne : t.Nonempty := by
      rcases mem_iUnion₂.mp (ht_cov hz_ref) with ⟨x, hxt, _⟩
      exact ⟨x, hxt⟩
    let M : ℝ := 1 + t.sup' ht_ne (fun x ↦ 2 * M_loc x)
    have hM_pos : 0 < M := by
      rcases id ht_ne with ⟨x₀, hx₀⟩
      have h1 : 2 * M_loc x₀ ≤ t.sup' ht_ne (fun x ↦ 2 * M_loc x) :=
        Finset.le_sup' (fun x ↦ 2 * M_loc x) hx₀
      linarith [hM_loc x₀]
    let r_bound : frontier Ω → ℝ := fun x ↦
      min (r_loc x / 2) ((2 * M_loc x + 2) * r_loc x / (2 * (2 * M + 2)))
    have hr_bound_pos : ∀ x : frontier Ω, 0 < r_bound x := fun x ↦
      lt_min (by linarith [hr_loc x]) (div_pos (by positivity [hM_loc x, hr_loc x]) (by positivity))
    let r₀ : ℝ := t.inf' ht_ne r_bound
    have hr₀_pos : 0 < r₀ := by
      rw [Finset.lt_inf'_iff]
      intro x _
      exact hr_bound_pos x
    refine ⟨r₀, M, hasCkHolderBoundary_iff.mpr
      ⟨hd_pos, hk, hγ₀, hγ₁, hr₀_pos, hM_pos, hΩ_open, fun z hz ↦ ?_⟩⟩
    obtain ⟨x, hxt, hzx⟩ := mem_iUnion₂.mp (ht_cov hz)
    have hMx_le : 2 * M_loc x ≤ M := by
      have h1 : 2 * M_loc x ≤ t.sup' ht_ne (fun y ↦ 2 * M_loc y) :=
        Finset.le_sup' (fun y ↦ 2 * M_loc y) hxt
      linarith
    have hMx1_le : M_loc x ≤ M := by linarith [hM_loc x]
    let C₀ := C_loc x
    let w : EuclideanSpace ℝ (Fin d) := C₀.toCoord z
    let w' : EuclideanSpace ℝ (Fin (d - 1)) := tangentialCoord w
    let ψ_z : EuclideanSpace ℝ (Fin (d - 1)) → ℝ :=
      fun y' ↦ C₀.profile (w' + y') - C₀.profile w'
    let C_z : BoundaryGraphChart d := { center := z, rotation := C₀.rotation, profile := ψ_z }
    have hψ_z_cd : ContDiff ℝ k ψ_z :=
      ((hCcd x).of_le (by exact_mod_cast Nat.le_succ k)).comp
        (contDiff_const.add contDiff_id) |>.sub contDiff_const
    have hdz_loc : dist z C₀.center < r_loc x := by
      rw [hC_cent x]
      exact (mem_ball.mp hzx).trans_le ((min_le_left _ _).trans (by linarith [hr_loc x]))
    have hw_fr : verticalCoord w = C₀.profile w' := by
      have hm : z ∈ ball C₀.center (r_loc x) ∩ frontier Ω := ⟨hdz_loc, hz⟩
      rw [C₀.inter_ball_frontier_eq (hCmatch x) (hr_loc x) (hM_loc x).le, mem_ofPred_eq] at hm
      exact hm.2
    have hfrom_eq : ∀ y : EuclideanSpace ℝ (Fin d), C_z.fromCoord y = C₀.fromCoord (w + y) :=
      fun y ↦ by
        simp only [C_z, BoundaryGraphChart.fromCoord_apply, w, BoundaryGraphChart.toCoord_apply,
          map_add, C₀.rotation.symm_apply_apply]
        abel
    refine ⟨C_z, rfl, by simp [C_z, ψ_z], hψ_z_cd, fun m hm y' ↦ ?_, fun hγ a b ↦ ?_, ?_⟩
    · rcases Nat.eq_zero_or_pos m with rfl | hm_pos
      · simp only [iteratedFDeriv_zero_eq_comp, LinearIsometryEquiv.norm_map, Function.comp_apply]
        have h1 : |C₀.profile (w' + y')| ≤ M_loc x := by
          simpa using hCbd x 0 (Nat.zero_le k) (w' + y')
        have h2 : |C₀.profile w'| ≤ M_loc x := by
          simpa using hCbd x 0 (Nat.zero_le k) w'
        have htri : |C₀.profile (w' + y') - C₀.profile w'| ≤
            |C₀.profile (w' + y')| + |C₀.profile w'| := abs_sub _ _
        change ‖C₀.profile (w' + y') - C₀.profile w'‖ ≤ M
        rw [Real.norm_eq_abs]
        linarith
      · have hm_cd : ContDiff ℝ m C₀.profile :=
          (hCcd x).of_le (by exact_mod_cast hm.trans (Nat.le_succ k))
        have heq := iteratedFDeriv_comp_vadd_sub hm_cd hm_pos w' (C₀.profile w') y'
        change ‖iteratedFDeriv ℝ m ψ_z y'‖ ≤ M
        rw [heq]
        exact (hCbd x m hm (w' + y')).trans hMx1_le
    · have hk_pos : 1 ≤ k := hk
      have hk_cd : ContDiff ℝ k C₀.profile :=
        (hCcd x).of_le (by exact_mod_cast Nat.le_succ k)
      have heqa := iteratedFDeriv_comp_vadd_sub hk_cd hk_pos w' (C₀.profile w') a
      have heqb := iteratedFDeriv_comp_vadd_sub hk_cd hk_pos w' (C₀.profile w') b
      change ‖iteratedFDeriv ℝ k ψ_z a - iteratedFDeriv ℝ k ψ_z b‖ ≤ M * ‖a - b‖ ^ γ
      rw [heqa, heqb]
      have hhold := (hChold x hγ (w' + a) (w' + b)).trans (mul_le_mul_of_nonneg_right hMx1_le
        (Real.rpow_nonneg (norm_nonneg _) _))
      simpa only [add_sub_add_left_eq_sub] using hhold
    · refine matchesCylinder_frontier_of_mem_iff hd_pos hΩ_open C_z
        hψ_z_cd.continuous fun y hy ↦ ?_
      rcases mem_boundaryCylinder.mp hy with ⟨hty, hvy⟩
      have hw_norm : ‖w‖ < δ x := by
        have hdist : dist z C₀.center < δ x := by rwa [hC_cent x]
        simpa only [w, BoundaryGraphChart.toCoord_apply, C₀.rotation.norm_map, ← dist_eq_norm]
          using hdist
      have hr₀_rb : r₀ ≤ r_bound x := Finset.inf'_le r_bound hxt
      have hwy_cyl : w + y ∈ boundaryCylinder d (r_loc x) (M_loc x) := by
        rw [mem_boundaryCylinder, tangentialCoord_add, verticalCoord_add]
        have h1 : ‖w' + tangentialCoord y‖ ≤ ‖w'‖ + ‖tangentialCoord y‖ := norm_add_le _ _
        have h2 : ‖w'‖ ≤ ‖w‖ := norm_tangentialCoord_le w
        have h3 : δ x ≤ r_loc x / 4 := min_le_left _ _
        have h4 : r₀ ≤ r_loc x / 2 := hr₀_rb.trans (min_le_left _ _)
        have h5 : |verticalCoord w| ≤ ‖w‖ := by
          rw [verticalCoord_apply_of_pos hd_pos]
          exact PiLp.norm_apply_le w _
        have h6 : δ x ≤ (2 * M_loc x + 2) * r_loc x / 4 := min_le_right _ _
        have h7 : r₀ ≤ (2 * M_loc x + 2) * r_loc x / (2 * (2 * M + 2)) :=
          hr₀_rb.trans (min_le_right _ _)
        have h8 : (2 * M + 2) * r₀ ≤ (2 * M_loc x + 2) * r_loc x / 2 := by
          have hne : (2 * M + 2 : ℝ) ≠ 0 := by positivity
          have heq : (2 * M + 2) * ((2 * M_loc x + 2) * r_loc x / (2 * (2 * M + 2))) =
              (2 * M_loc x + 2) * r_loc x / 2 := by field_simp
          nlinarith [mul_le_mul_of_nonneg_left h7 (by positivity : (0 : ℝ) ≤ 2 * M + 2)]
        have h9 : |verticalCoord w + verticalCoord y| ≤ |verticalCoord w| + |verticalCoord y| :=
          abs_add_le _ _
        have hpos_rhs : 0 < (2 * M_loc x + 2) * r_loc x := by positivity [hM_loc x, hr_loc x]
        exact ⟨by linarith, by linarith⟩
      have hm_cyl := (BoundaryGraphChart.matchesCylinder_iff.mp (hCmatch x)).1
      have hm_iff : C₀.fromCoord (w + y) ∈ Ω ↔
          C₀.profile (tangentialCoord (w + y)) < verticalCoord (w + y) := by
        constructor
        · intro hΩy
          have hmem : w + y ∈ C₀.toCoord '' Ω ∩ boundaryCylinder d (r_loc x) (M_loc x) :=
            ⟨C₀.mem_image_toCoord.mpr hΩy, hwy_cyl⟩
          rw [hm_cyl, mem_ofPred_eq] at hmem
          exact hmem.2
        · intro hlt
          have hmem : w + y ∈ {v | v ∈ boundaryCylinder d (r_loc x) (M_loc x) ∧
              C₀.profile (tangentialCoord v) < verticalCoord v} := ⟨hwy_cyl, hlt⟩
          rw [← hm_cyl, mem_inter_iff, C₀.mem_image_toCoord] at hmem
          exact hmem.1
      rw [hfrom_eq y, hm_iff, tangentialCoord_add, verticalCoord_add, hw_fr]
      change C₀.profile (w' + tangentialCoord y) < C₀.profile w' + verticalCoord y ↔
        C₀.profile (w' + tangentialCoord y) - C₀.profile w' < verticalCoord y
      exact sub_lt_iff_lt_add'.symm
  · refine ⟨1, 1, hasCkHolderBoundary_iff.mpr
      ⟨hd_pos, hk, hγ₀, hγ₁, one_pos, one_pos, hΩ_open, fun z hz ↦
        (hfr ⟨z, hz⟩).elim⟩⟩

/-- Every nonempty smooth bounded domain in $\mathbb{R}^d$ ($d \ge 2$) is a bounded $C^{k,\gamma}$
domain for all $k \ge 1$ and $\gamma \in [0, 1]$. -/
theorem isBoundedCkHolderDomain_of_isSmoothBoundedDomain {d k : ℕ} {γ : ℝ} (hd : 2 ≤ d)
    (hk : 1 ≤ k) (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsSmoothBoundedDomain Ω) (hne : Ω.Nonempty) :
    IsBoundedCkHolderDomain k γ Ω :=
  isBoundedCkHolderDomain_iff.mpr
    ⟨hd, hΩ.isBounded, hne, exists_hasCkHolderBoundary_of_isSmoothBoundedDomain hd hk hγ₀ hγ₁ hΩ⟩

end SmoothDomainsCkHolder

end EllipticPDE

end
