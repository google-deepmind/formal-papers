/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.EllipticBoundarySystems.DomainRegularity
public import PaperLib.Analysis.StokesOseenExterior.SobolevBridge

import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Normed.Module.Connected
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Sobolev.LipschitzDomain.RellichKondrachov

/-!
# Domain Geometry, Star-Shaped Covers, Truncated-Domain Regularity, and Poincaré–Wirtinger

This module establishes the geometric infrastructure on $\mathbb{R}^3$ supporting the Bogovskii
divergence right-inverse, local/global Stokes $H^2 \times H^1$ regularity, and uniform invading-
domain Oseen estimates:

1. **Star-shaped open domains with respect to an inner ball**: `TauCeti.PDE.IsStarShapedBall`,
   convex domains (including balls), and Lipschitz boundary graph-cylinder patches.
2. **Connectedness and $C^{k,\gamma}$ boundary regularity**: spherical shells
   `sphericalShell 3 r₁ r₂` ($0 < r_1 < r_2$) and truncated exterior domains
   `truncatedDomain Ω R` ($R_0 < R$ with $\Omega^c \subseteq B(0, R_0)$).
3. **Poincaré–Wirtinger inequality on bounded connected Lipschitz domains**: obtained directly
   from `TauCeti.W1p.exists_eLpNorm_value_sub_setAverage_le_of_isLipschitzDomain` using
   `TauCeti.PDE.euclideanSplitEquiv` and `Set.isLipschitzDomain_image_linearIsometryEquiv_iff`.
4. **Finite smooth partitions of unity and star-shaped open covers** for every nonempty bounded
   Lipschitz domain in $\mathbb{R}^3$.
-/

public section

noncomputable section

namespace TauCeti.PDE

open Filter Function _root_.MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff ENNReal NNReal

/-! ### Part 1: Star-Shaped Domains with Respect to an Inner Ball -/

section StarShapedDomains

/-- An open set $U \subseteq \mathbb{R}^3$ is *star-shaped with respect to the inner ball*
$B(x_0, r_0)$ and contained in $B(x_0, R_1)$ if $0 < r_0 < R_1$, $B(x_0, r_0) \subseteq U \subseteq
B(x_0, R_1)$, and every closed segment from $B(x_0, r_0)$ to $U$ remains in $U$. -/
def IsStarShapedBall (U : Set Euclid3) (x₀ : Euclid3) (r₀ R₁ : ℝ) : Prop :=
  IsOpen U ∧ 0 < r₀ ∧ r₀ < R₁ ∧ ball x₀ r₀ ⊆ U ∧ U ⊆ ball x₀ R₁ ∧
    ∀ z ∈ ball x₀ r₀, ∀ x ∈ U, ∀ t ∈ Icc (0 : ℝ) 1, (1 - t) • z + t • x ∈ U

/-- Defining characterization of `IsStarShapedBall`. -/
theorem isStarShapedBall_iff {U : Set Euclid3} {x₀ : Euclid3} {r₀ R₁ : ℝ} :
    IsStarShapedBall U x₀ r₀ R₁ ↔
      IsOpen U ∧ 0 < r₀ ∧ r₀ < R₁ ∧ ball x₀ r₀ ⊆ U ∧ U ⊆ ball x₀ R₁ ∧
        ∀ z ∈ ball x₀ r₀, ∀ x ∈ U, ∀ t ∈ Icc (0 : ℝ) 1, (1 - t) • z + t • x ∈ U := by
  exact Iff.rfl

/-- Every bounded convex open set containing an inner ball satisfies `IsStarShapedBall`. -/
theorem isStarShapedBall_of_convex {U : Set Euclid3} {x₀ : Euclid3} {r₀ R₁ : ℝ}
    (hopen : IsOpen U) (hconv : Convex ℝ U) (hr₀ : 0 < r₀) (hlt : r₀ < R₁)
    (hin : ball x₀ r₀ ⊆ U) (hout : U ⊆ ball x₀ R₁) :
    IsStarShapedBall U x₀ r₀ R₁ :=
  ⟨hopen, hr₀, hlt, hin, hout, fun _z hz _x hx t ht ↦
    hconv (hin hz) hx (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)⟩

/-- Every open ball $B(c, R)$ ($R > 0$) is star-shaped with respect to $B(c, R/2)$. -/
theorem isStarShapedBall_ball {c : Euclid3} {R : ℝ} (hR : 0 < R) :
    IsStarShapedBall (ball c R) c (R / 2) (2 * R) :=
  isStarShapedBall_of_convex isOpen_ball (convex_ball c R) (by linarith) (by linarith)
    (ball_subset_ball (by linarith)) (ball_subset_ball (by linarith))

/-- Openness of the coordinate cylinder `boundaryCylinder 3 r₀ M`. -/
theorem isOpen_boundaryCylinder3 (r₀ M : ℝ) : IsOpen (boundaryCylinder 3 r₀ M) := by
  have htan : Continuous (@tangentialCoord 3) := by
    have hdef : (@tangentialCoord 3) =
        fun x ↦ WithLp.toLp 2 (fun i : Fin 2 ↦ x.ofLp ⟨i.val, by omega⟩) := by
      ext x i
      simp [tangentialCoord_apply]
    rw [hdef]
    exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ PiLp.continuous_apply 2 _ _)
  have h1 : IsOpen {y : Euclid3 | ‖tangentialCoord y‖ < r₀} :=
    isOpen_lt (continuous_norm.comp htan) continuous_const
  have h2 : IsOpen {y : Euclid3 | |verticalCoord y| < (2 * M + 2) * r₀} :=
    isOpen_lt (continuous_abs.comp (continuous_verticalCoord 3)) continuous_const
  rw [boundaryCylinder_def]
  exact h1.inter h2

/-- Rigid chart coordinates map `boundaryCylinder 3 r₀ M` to an open neighborhood of `C.center`. -/
theorem isOpen_fromCoord_boundaryCylinder3 (C : BoundaryGraphChart 3) (r₀ M : ℝ) :
    IsOpen (C.fromCoord '' boundaryCylinder 3 r₀ M) := by
  have hEq : C.fromCoord '' boundaryCylinder 3 r₀ M = C.toCoord ⁻¹' boundaryCylinder 3 r₀ M := by
    ext x
    simp only [mem_image, mem_preimage]
    refine ⟨?_, fun hx ↦ ⟨C.toCoord x, hx, C.fromCoord_toCoord x⟩⟩
    rintro ⟨y, hy, rfl⟩
    simpa only [C.toCoord_fromCoord] using hy
  rw [hEq]
  have hcont : Continuous C.toCoord := by
    rw [BoundaryGraphChart.toCoord_def]
    exact C.rotation.continuous.comp (continuous_id.sub continuous_const)
  exact (isOpen_boundaryCylinder3 r₀ M).preimage hcont

private lemma boundaryGraphChart_fromCoord_affine (C : BoundaryGraphChart 3)
    (z y : Euclid3) (t : ℝ) :
    (1 - t) • C.fromCoord z + t • C.fromCoord y = C.fromCoord ((1 - t) • z + t • y) := by
  simp only [BoundaryGraphChart.fromCoord_apply, smul_add, map_add, map_smul]
  have hc : (1 - t) • C.center + t • C.center = C.center := by
    rw [← add_smul, sub_add_cancel, one_smul]
  calc (1 - t) • C.center + (1 - t) • C.rotation.symm z +
        (t • C.center + t • C.rotation.symm y)
      = ((1 - t) • C.center + t • C.center) +
          ((1 - t) • C.rotation.symm z + t • C.rotation.symm y) := by abel
    _ = C.center + ((1 - t) • C.rotation.symm z + t • C.rotation.symm y) := by rw [hc]

private lemma norm_fromCoord_sub (C : BoundaryGraphChart 3) (a b : Euclid3) :
    ‖C.fromCoord a - C.fromCoord b‖ = ‖a - b‖ := by
  rw [BoundaryGraphChart.fromCoord_apply, BoundaryGraphChart.fromCoord_apply,
    add_sub_add_left_eq_sub, ← map_sub, C.rotation.symm.norm_map]

private lemma mem_boundaryCylinder3_norm_lt {r₀ M : ℝ} {y : Euclid3}
    (hy : y ∈ boundaryCylinder 3 r₀ M) : ‖y‖ < (2 * M + 3) * r₀ := by
  have hsq := norm_sq_euclideanSplitJoin (by norm_num : 0 < 3)
    (tangentialCoord y) (verticalCoord y)
  rw [euclideanSplitJoin_tangentialCoord_verticalCoord] at hsq
  obtain ⟨ht, hv⟩ := mem_boundaryCylinder.mp hy
  have hr₀_pos : 0 < r₀ := (norm_nonneg _).trans_lt ht
  have hM_ge : 0 < (2 * M + 2) * r₀ := (abs_nonneg _).trans_lt hv
  have hsq_lt : ‖y‖ ^ 2 < ((2 * M + 3) * r₀) ^ 2 := by
    have h1 : ‖tangentialCoord y‖ ^ 2 < r₀ ^ 2 :=
      pow_lt_pow_left₀ ht (norm_nonneg _) (by norm_num)
    have h2 : (verticalCoord y) ^ 2 < ((2 * M + 2) * r₀) ^ 2 := by
      rw [← sq_abs]
      exact pow_lt_pow_left₀ hv (abs_nonneg _) (by norm_num)
    nlinarith [hsq, hr₀_pos, hM_ge]
  nlinarith [norm_nonneg y, hr₀_pos, hM_ge]

/-- Every Lipschitz boundary graph-cylinder patch $U = D \cap C.\mathrm{fromCoord}''(\mathcal{C}_3
(r_0, M))$ is star-shaped with respect to an interior ball near the top of the cylinder. -/
theorem isStarShapedBall_epigraphCylinder {D : Set Euclid3} (hD : IsOpen D) {r₀ M : ℝ}
    (hr₀ : 0 < r₀) (hM : 0 < M) (C : BoundaryGraphChart 3) (h0 : C.profile 0 = 0)
    (hlip : ∀ a b : EuclideanSpace ℝ (Fin 2), |C.profile a - C.profile b| ≤ M * ‖a - b‖)
    (hmatch : C.MatchesCylinder r₀ M D) :
    ∃ (x₀ : Euclid3) (ρ R₁ : ℝ),
      IsStarShapedBall (D ∩ C.fromCoord '' boundaryCylinder 3 r₀ M) x₀ ρ R₁ := by
  let c : Euclid3 := @euclideanSplitJoin 3 0 ((2 * M + 1) * r₀)
  let ρ : ℝ := r₀ / (4 * M + 4)
  let R₁ : ℝ := (4 * M + 5) * r₀
  have hρ_pos : 0 < ρ := by dsimp [ρ]; positivity
  have hρ_lt : ρ < r₀ := by
    dsimp [ρ]
    rw [div_lt_iff₀ (by positivity)]
    nlinarith
  have hMρ : (M + 1) * ρ < r₀ := by
    dsimp [ρ]
    have hden : (0 : ℝ) < 4 * M + 4 := by positivity
    rw [mul_div_assoc', div_lt_iff₀ hden]
    nlinarith
  have hρ_lt_R₁ : ρ < R₁ := by
    dsimp [R₁]
    nlinarith [hρ_lt, hr₀, hM]
  have hmem_iff : ∀ y, y ∈ boundaryCylinder 3 r₀ M →
      (C.fromCoord y ∈ D ↔ C.profile (tangentialCoord y) < verticalCoord y) := by
    intro y hy
    have h := Set.ext_iff.mp (BoundaryGraphChart.matchesCylinder_iff.mp hmatch).1 y
    simp only [mem_inter_iff, C.mem_image_toCoord, mem_ofPred_eq, hy, and_true, true_and] at h
    exact h
  have hball_c : ∀ z ∈ ball c ρ,
      ‖tangentialCoord z‖ < ρ ∧ (2 * M + 1) * r₀ - ρ < verticalCoord z ∧
        |verticalCoord z| < (2 * M + 1) * r₀ + ρ := by
    intro z hz
    rw [mem_ball, dist_eq_norm] at hz
    have htc : tangentialCoord c = 0 := tangentialCoord_euclideanSplitJoin _ _
    have hvc : verticalCoord c = (2 * M + 1) * r₀ :=
      verticalCoord_euclideanSplitJoin (by norm_num : 0 < 3) _ _
    have ht : ‖tangentialCoord z‖ < ρ := by
      have h1 : ‖tangentialCoord (z - c)‖ ≤ ‖z - c‖ := norm_tangentialCoord_le _
      have h2 : tangentialCoord (z - c) = tangentialCoord z := by
        ext i
        have hi : i.val < 2 := i.isLt
        simp [c, tangentialCoord_apply, hi]
      rw [h2] at h1
      exact h1.trans_lt hz
    have hv : |verticalCoord z - (2 * M + 1) * r₀| < ρ := by
      have h1 : |verticalCoord (z - c)| ≤ ‖z - c‖ := by
        simpa [verticalCoord_apply_of_pos (by norm_num : 0 < 3)] using
          PiLp.norm_apply_le (z - c) (2 : Fin 3)
      have h2 : verticalCoord (z - c) = verticalCoord z - (2 * M + 1) * r₀ := by
        rw [verticalCoord_apply_of_pos (by norm_num : 0 < 3), PiLp.sub_apply,
          ← verticalCoord_apply_of_pos (by norm_num : 0 < 3) z,
          ← verticalCoord_apply_of_pos (by norm_num : 0 < 3) c, hvc]
      rw [h2] at h1
      exact h1.trans_lt hz
    rw [abs_lt] at hv
    refine ⟨ht, by linarith, abs_lt.mpr ⟨by nlinarith, by linarith⟩⟩
  refine ⟨C.fromCoord c, ρ, R₁, hD.inter (isOpen_fromCoord_boundaryCylinder3 C r₀ M),
    hρ_pos, hρ_lt_R₁, ?_, ?_, ?_⟩
  · intro x hx
    let z := C.toCoord x
    have hz : z ∈ ball c ρ := by
      rw [mem_ball, dist_eq_norm] at hx ⊢
      have hx' : ‖C.fromCoord z - C.fromCoord c‖ < ρ := by
        simpa only [z, C.fromCoord_toCoord] using hx
      rwa [norm_fromCoord_sub] at hx'
    obtain ⟨ht, hvlo, hvabs⟩ := hball_c z hz
    have hzcyl : z ∈ boundaryCylinder 3 r₀ M :=
      mem_boundaryCylinder.mpr ⟨ht.trans hρ_lt, hvabs.trans (by linarith)⟩
    have hprof : C.profile (tangentialCoord z) < verticalCoord z := by
      have h1 : |C.profile (tangentialCoord z)| ≤ M * ‖tangentialCoord z‖ := by
        simpa [h0] using hlip (tangentialCoord z) 0
      have h2 : C.profile (tangentialCoord z) ≤ M * ρ :=
        (le_abs_self _).trans (h1.trans (mul_le_mul_of_nonneg_left ht.le hM.le))
      nlinarith
    have hxD : x ∈ D := by
      rw [← C.fromCoord_toCoord x]
      exact (hmem_iff z hzcyl).mpr hprof
    exact ⟨hxD, z, hzcyl, C.fromCoord_toCoord x⟩
  · rintro x ⟨_, y, hy, rfl⟩
    rw [mem_ball, dist_eq_norm, norm_fromCoord_sub]
    have hy_norm : ‖y‖ < (2 * M + 3) * r₀ := mem_boundaryCylinder3_norm_lt hy
    have hc_norm : ‖c‖ = (2 * M + 1) * r₀ := by
      have hsq := norm_sq_euclideanSplitJoin (by norm_num : 0 < 3)
        (0 : EuclideanSpace ℝ (Fin 2)) ((2 * M + 1) * r₀)
      have hc_nonneg : 0 ≤ (2 * M + 1) * r₀ := by positivity
      have hsq' : ‖c‖ ^ 2 = ((2 * M + 1) * r₀) ^ 2 := by simpa [c] using hsq
      nlinarith [norm_nonneg c]
    calc ‖y - c‖ ≤ ‖y‖ + ‖c‖ := norm_sub_le y c
      _ < (2 * M + 3) * r₀ + (2 * M + 1) * r₀ := by linarith
      _ < R₁ := by dsimp [R₁]; nlinarith
  · intro x₁ hx₁ x₂ hx₂ t ht
    obtain ⟨hx₂D, y, hy, rfl⟩ := hx₂
    obtain ⟨hyt, hyv⟩ := mem_boundaryCylinder.mp hy
    let z := C.toCoord x₁
    have hz : z ∈ ball c ρ := by
      rw [mem_ball, dist_eq_norm] at hx₁ ⊢
      have hx₁' : ‖C.fromCoord z - C.fromCoord c‖ < ρ := by
        simpa only [z, C.fromCoord_toCoord] using hx₁
      rwa [norm_fromCoord_sub] at hx₁'
    obtain ⟨hzt, hzvlo, hzvabs⟩ := hball_c z hz
    have hyprof : C.profile (tangentialCoord y) < verticalCoord y := (hmem_iff y hy).mp hx₂D
    let w : Euclid3 := (1 - t) • z + t • y
    have hwt : tangentialCoord w = (1 - t) • tangentialCoord z + t • tangentialCoord y := by
      ext i; simp [w, tangentialCoord_apply]
    have hwv : verticalCoord w = (1 - t) * verticalCoord z + t * verticalCoord y := by
      rw [verticalCoord_apply_of_pos (by norm_num : 0 < 3),
        verticalCoord_apply_of_pos (by norm_num : 0 < 3),
        verticalCoord_apply_of_pos (by norm_num : 0 < 3)]
      simp [w]
    have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
    have hwt_lt : ‖tangentialCoord w‖ < r₀ := by
      calc ‖tangentialCoord w‖
          ≤ ‖(1 - t) • tangentialCoord z‖ + ‖t • tangentialCoord y‖ := by
            rw [hwt]; exact norm_add_le _ _
        _ = (1 - t) * ‖tangentialCoord z‖ + t * ‖tangentialCoord y‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg h1t, Real.norm_of_nonneg ht.1]
        _ < (1 - t) * r₀ + t * r₀ := by
            rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
            · simpa using hzt.trans hρ_lt
            · exact add_lt_add_of_le_of_lt
                (mul_le_mul_of_nonneg_left (hzt.trans hρ_lt).le h1t)
                (mul_lt_mul_of_pos_left hyt ht_pos)
        _ = r₀ := by ring
    have hwv_lt : |verticalCoord w| < (2 * M + 2) * r₀ := by
      have hzv_bound : |verticalCoord z| < (2 * M + 2) * r₀ := by linarith
      calc |verticalCoord w|
          ≤ |(1 - t) * verticalCoord z| + |t * verticalCoord y| := by
            rw [hwv]; exact abs_add_le _ _
        _ = (1 - t) * |verticalCoord z| + t * |verticalCoord y| := by
            rw [abs_mul, abs_mul, abs_of_nonneg h1t, abs_of_nonneg ht.1]
        _ < (1 - t) * ((2 * M + 2) * r₀) + t * ((2 * M + 2) * r₀) := by
            rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
            · simpa using hzv_bound
            · exact add_lt_add_of_le_of_lt
                (mul_le_mul_of_nonneg_left hzv_bound.le h1t)
                (mul_lt_mul_of_pos_left hyv ht_pos)
        _ = (2 * M + 2) * r₀ := by ring
    have hwcyl : w ∈ boundaryCylinder 3 r₀ M := mem_boundaryCylinder.mpr ⟨hwt_lt, hwv_lt⟩
    have hwprof : C.profile (tangentialCoord w) < verticalCoord w := by
      have hdiff_t : tangentialCoord w - tangentialCoord y =
          (1 - t) • (tangentialCoord z - tangentialCoord y) := by
        rw [hwt]; module
      have hlip_wy : C.profile (tangentialCoord w) - C.profile (tangentialCoord y) ≤
          M * ((1 - t) * (ρ + r₀)) := by
        calc C.profile (tangentialCoord w) - C.profile (tangentialCoord y)
            ≤ |C.profile (tangentialCoord w) - C.profile (tangentialCoord y)| := le_abs_self _
          _ ≤ M * ‖tangentialCoord w - tangentialCoord y‖ := hlip _ _
          _ = M * ((1 - t) * ‖tangentialCoord z - tangentialCoord y‖) := by
              rw [hdiff_t, norm_smul, Real.norm_of_nonneg h1t]
          _ ≤ M * ((1 - t) * (ρ + r₀)) := by
              refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ h1t) hM.le
              exact (norm_sub_le _ _).trans (add_le_add hzt.le hyt.le)
      have hpy_bd : C.profile (tangentialCoord y) ≤ M * r₀ := by
        have h1 : |C.profile (tangentialCoord y)| ≤ M * ‖tangentialCoord y‖ := by
          simpa [h0] using hlip (tangentialCoord y) 0
        exact (le_abs_self _).trans (h1.trans (mul_le_mul_of_nonneg_left hyt.le hM.le))
      have hkey : C.profile (tangentialCoord y) + M * (ρ + r₀) < verticalCoord z := by
        nlinarith [hpy_bd, hzvlo, hMρ]
      rw [hwv]
      rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
      · nlinarith [hlip_wy, hkey]
      · nlinarith [hlip_wy, hkey, hyprof, h1t, ht_pos]
    have hpoint : (1 - t) • x₁ + t • C.fromCoord y = C.fromCoord w := by
      rw [← C.fromCoord_toCoord x₁]
      exact boundaryGraphChart_fromCoord_affine C z y t
    rw [hpoint]
    exact ⟨(hmem_iff w hwcyl).mpr hwprof, w, hwcyl, rfl⟩

end StarShapedDomains

/-! ### Part 2: Connectedness and $C^{k,\gamma}$ Boundary of Shells and Truncated Domains -/

section ShellsAndTruncatedDomains

private lemma rank_gt_one_euclid3 : 1 < Module.rank ℝ Euclid3 := by
  rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
  norm_num

/-- Every nonempty spherical shell $\{x \in \mathbb{R}^3 : r_1 < \|x\| < r_2\}$ ($0 \le r_1 < r_2$)
is path-connected. -/
theorem isPathConnected_sphericalShell3 {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (h : r₁ < r₂) :
    IsPathConnected (sphericalShell 3 r₁ r₂) := by
  have hIoo : IsPathConnected (Ioo r₁ r₂) := (convex_Ioo r₁ r₂).isPathConnected (nonempty_Ioo.mpr h)
  have hsph : IsPathConnected (sphere (0 : Euclid3) 1) :=
    isPathConnected_sphere rank_gt_one_euclid3 0 zero_le_one
  convert (hsph.prod hIoo).image (f := fun p : Euclid3 × ℝ ↦ p.2 • p.1) (by fun_prop)
  ext w
  simp only [mem_sphericalShell, mem_image, mem_prod, mem_sphere_zero_iff_norm, mem_Ioo,
    Prod.exists]
  refine ⟨fun ⟨hw1, hw2⟩ ↦ ?_, ?_⟩
  · have hpos : 0 < ‖w‖ := hr₁.trans_lt hw1
    refine ⟨‖w‖⁻¹ • w, ‖w‖, ⟨?_, hw1, hw2⟩, by simp [smul_smul, hpos.ne']⟩
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hpos.ne']
  · rintro ⟨u, t, ⟨hu, ht1, ht2⟩, rfl⟩
    rw [norm_smul, hu, mul_one, Real.norm_of_nonneg (hr₁.trans ht1.le)]
    exact ⟨ht1, ht2⟩

/-- Every nonempty spherical shell $\{x \in \mathbb{R}^3 : r_1 < \|x\| < r_2\}$ ($0 \le r_1 < r_2$)
is connected. -/
theorem isConnected_sphericalShell3₁ {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (h : r₁ < r₂) :
    IsConnected (sphericalShell 3 r₁ r₂) :=
  (isPathConnected_sphericalShell3 hr₁ h).isConnected

private lemma matchesCylinder_shrink {r₀ M r₀' M' : ℝ} {Ω : Set Euclid3}
    {C : BoundaryGraphChart 3} (hmatch : C.MatchesCylinder r₀ M Ω)
    (hr : r₀' ≤ r₀) (hMr : (2 * M' + 2) * r₀' ≤ (2 * M + 2) * r₀) :
    C.MatchesCylinder r₀' M' Ω := by
  have hsub : boundaryCylinder 3 r₀' M' ⊆ boundaryCylinder 3 r₀ M := fun y hy ↦
    mem_boundaryCylinder.mpr
      ⟨(mem_boundaryCylinder.mp hy).1.trans_le hr, (mem_boundaryCylinder.mp hy).2.trans_le hMr⟩
  rcases BoundaryGraphChart.matchesCylinder_iff.mp hmatch with ⟨h1, h2⟩
  refine BoundaryGraphChart.matchesCylinder_iff.mpr ⟨?_, ?_⟩
  · ext y
    have hy1 := Set.ext_iff.mp h1 y
    simp only [mem_inter_iff, mem_ofPred_eq] at hy1 ⊢
    exact ⟨fun ⟨hΩ, hy'⟩ ↦ ⟨hy', (hy1.mp ⟨hΩ, hsub hy'⟩).2⟩,
      fun ⟨hy', hp⟩ ↦ ⟨(hy1.mpr ⟨hsub hy', hp⟩).1, hy'⟩⟩
  · ext y
    have hy2 := Set.ext_iff.mp h2 y
    simp only [mem_inter_iff, mem_ofPred_eq] at hy2 ⊢
    exact ⟨fun ⟨hf, hy'⟩ ↦ ⟨hy', (hy2.mp ⟨hf, hsub hy'⟩).2⟩,
      fun ⟨hy', hp⟩ ↦ ⟨(hy2.mpr ⟨hsub hy', hp⟩).1, hy'⟩⟩

private lemma matchesCylinder_congr_open {r₀ M : ℝ} {Ω₁ Ω₂ : Set Euclid3}
    {C : BoundaryGraphChart 3} (hmatch : C.MatchesCylinder r₀ M Ω₁)
    (hΩ : ∀ y ∈ boundaryCylinder 3 r₀ M, C.fromCoord y ∈ Ω₁ ↔ C.fromCoord y ∈ Ω₂)
    (hfr : ∀ y ∈ boundaryCylinder 3 r₀ M,
      C.fromCoord y ∈ frontier Ω₁ ↔ C.fromCoord y ∈ frontier Ω₂) :
    C.MatchesCylinder r₀ M Ω₂ := by
  rcases BoundaryGraphChart.matchesCylinder_iff.mp hmatch with ⟨h1, h2⟩
  refine BoundaryGraphChart.matchesCylinder_iff.mpr ⟨?_, ?_⟩
  · ext y
    have hy1 := Set.ext_iff.mp h1 y
    simp only [mem_inter_iff, C.mem_image_toCoord, mem_ofPred_eq] at hy1 ⊢
    exact ⟨fun ⟨h, hy⟩ ↦ hy1.mp ⟨(hΩ y hy).mpr h, hy⟩,
      fun ⟨hy, hp⟩ ↦ ⟨(hΩ y hy).mp (hy1.mpr ⟨hy, hp⟩).1, hy⟩⟩
  · ext y
    have hy2 := Set.ext_iff.mp h2 y
    simp only [mem_inter_iff, C.mem_image_toCoord, mem_ofPred_eq] at hy2 ⊢
    exact ⟨fun ⟨h, hy⟩ ↦ hy2.mp ⟨(hfr y hy).mpr h, hy⟩,
      fun ⟨hy, hp⟩ ↦ ⟨(hfr y hy).mp (hy2.mpr ⟨hy, hp⟩).1, hy⟩⟩

private lemma frontier_inter_eq_of_disjoint_open {U V : Set Euclid3}
    (hU : IsOpen U) (hV : IsOpen V) (hfrUV : frontier U ⊆ V) (hfrVU : frontier V ⊆ U) :
    frontier (U ∩ V) = frontier U ∪ frontier V := by
  ext x
  constructor
  · intro hx
    have hsub := frontier_inter_subset U V
    rcases hsub hx with ⟨hfx, hclV⟩ | ⟨hclU, hfx⟩
    · exact Or.inl hfx
    · exact Or.inr hfx
  · rintro (hx | hx)
    · have hxV : x ∈ V := hfrUV hx
      have hxnotU : x ∉ U := fun h ↦ hx.2 (by rwa [hU.interior_eq])
      refine ⟨?_, fun h ↦ hxnotU (interior_subset h).1⟩
      rw [mem_closure_iff_nhds]
      intro t ht
      obtain ⟨y, hy⟩ :=
        (mem_closure_iff_nhds.mp hx.1) (t ∩ V) (Filter.inter_mem ht (hV.mem_nhds hxV))
      exact ⟨y, hy.1.1, hy.2, hy.1.2⟩
    · have hxU : x ∈ U := hfrVU hx
      have hxnotV : x ∉ V := fun h ↦ hx.2 (by rwa [hV.interior_eq])
      refine ⟨?_, fun h ↦ hxnotV (interior_subset h).2⟩
      rw [mem_closure_iff_nhds]
      intro t ht
      obtain ⟨y, hy⟩ :=
        (mem_closure_iff_nhds.mp hx.1) (t ∩ U) (Filter.inter_mem ht (hU.mem_nhds hxU))
      exact ⟨y, hy.1.1, hy.1.2, hy.2⟩

/-- Every spherical shell $\{x \in \mathbb{R}^3 : r_1 < \|x\| < r_2\}$ ($0 < r_1 < r_2$) has a
uniformly $C^{k,\gamma}$ boundary for all $k \ge 1$ and $\gamma \in [0, 1]$. -/
theorem exists_hasCkHolderBoundary_sphericalShell3 {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (h : r₁ < r₂)
    {k : ℕ} {γ : ℝ} (hk : 1 ≤ k) (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) :
    ∃ r₀ M : ℝ, HasCkHolderBoundary k γ r₀ M (sphericalShell 3 r₁ r₂) := by
  obtain ⟨r_in, M_in, hin⟩ := exists_hasCkHolderBoundary_compl_closedBall3 (x₀ := 0) hr₁ hk hγ₀ hγ₁
  obtain ⟨r_out, M_out, hout⟩ :=
    exists_hasCkHolderBoundary_ball3 hk hγ₀ hγ₁ (hr₁.trans h) (0 : Euclid3)
  rcases hasCkHolderBoundary_iff.mp hin with ⟨_, _, _, _, hr_in, hM_in, _, hcharts_in⟩
  rcases hasCkHolderBoundary_iff.mp hout with ⟨_, _, _, _, hr_out, hM_out, _, hcharts_out⟩
  have hshell_eq : sphericalShell 3 r₁ r₂ = (closedBall (0 : Euclid3) r₁)ᶜ ∩ ball 0 r₂ := by
    ext x; simp [sphericalShell_def, dist_eq_norm]
  have hfr_in : frontier (closedBall (0 : Euclid3) r₁)ᶜ = sphere 0 r₁ := by
    rw [frontier_compl, frontier_closedBall 0 hr₁.ne']
  have hfr_out : frontier (ball (0 : Euclid3) r₂) = sphere 0 r₂ := frontier_ball 0 (hr₁.trans h).ne'
  have hfr_eq : frontier (sphericalShell 3 r₁ r₂) = sphere 0 r₁ ∪ sphere 0 r₂ := by
    rw [hshell_eq, frontier_inter_eq_of_disjoint_open isClosed_closedBall.isOpen_compl isOpen_ball]
    · rw [hfr_in, hfr_out]
    · rw [hfr_in]; intro x hx; rw [mem_sphere_zero_iff_norm] at hx; rw [mem_ball_zero_iff]; linarith
    · rw [hfr_out]; intro x hx; rw [mem_sphere_zero_iff_norm] at hx
      rw [mem_compl_iff, mem_closedBall_zero_iff]; linarith
  let M : ℝ := max M_in M_out
  have hM_pos : 0 < M := lt_of_lt_of_le hM_in (le_max_left _ _)
  let s₁ : ℝ := min r_in ((2 * M_in + 2) * r_in / (2 * M + 2))
  let s₂ : ℝ := min r_out ((2 * M_out + 2) * r_out / (2 * M + 2))
  let s₃ : ℝ := (r₂ - r₁) / (4 * M + 6)
  let r₀ : ℝ := min (min s₁ s₂) s₃
  have hs₁_pos : 0 < s₁ := lt_min hr_in (by positivity)
  have hs₂_pos : 0 < s₂ := lt_min hr_out (by positivity)
  have hs₃_pos : 0 < s₃ := div_pos (sub_pos.mpr h) (by positivity)
  have hr₀_pos : 0 < r₀ := lt_min (lt_min hs₁_pos hs₂_pos) hs₃_pos
  have hrad_lt : (2 * M + 3) * r₀ < r₂ - r₁ := by
    have hle : r₀ ≤ s₃ := min_le_right _ _
    have hden : (0 : ℝ) < 4 * M + 6 := by positivity
    calc (2 * M + 3) * r₀ ≤ (2 * M + 3) * ((r₂ - r₁) / (4 * M + 6)) :=
          mul_le_mul_of_nonneg_left hle (by positivity)
      _ = (r₂ - r₁) / 2 := by field_simp [hden.ne']; ring
      _ < r₂ - r₁ := half_lt_self (sub_pos.mpr h)
  refine ⟨r₀, M, hasCkHolderBoundary_iff.mpr
    ⟨by omega, hk, hγ₀, hγ₁, hr₀_pos, hM_pos, isOpen_sphericalShell 3 r₁ r₂, fun z hz ↦ ?_⟩⟩
  rw [hfr_eq] at hz
  rcases hz with hz1 | hz2
  · obtain ⟨C, hcent, h0, hcd, hbd, hhold, hmatch⟩ := hcharts_in z (hfr_in.symm ▸ hz1)
    have hr_le : r₀ ≤ r_in := ((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _)
    have hMr_le : (2 * M + 2) * r₀ ≤ (2 * M_in + 2) * r_in := by
      have h1 : r₀ ≤ (2 * M_in + 2) * r_in / (2 * M + 2) :=
        ((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_right _ _)
      exact (le_div_iff₀' (by positivity)).mp h1
    have hmatch1 : C.MatchesCylinder r₀ M (closedBall 0 r₁)ᶜ :=
      matchesCylinder_shrink hmatch hr_le hMr_le
    have hclose : ∀ y ∈ boundaryCylinder 3 r₀ M, ‖C.fromCoord y‖ < r₂ := fun y hy ↦ by
      have hz_norm : ‖C.center‖ = r₁ := by rw [hcent]; exact mem_sphere_zero_iff_norm.mp hz1
      calc ‖C.fromCoord y‖ = ‖C.center + C.rotation.symm y‖ := by
            rw [BoundaryGraphChart.fromCoord_apply]
        _ ≤ ‖C.center‖ + ‖C.rotation.symm y‖ := norm_add_le _ _
        _ = r₁ + ‖y‖ := by rw [hz_norm, C.rotation.symm.norm_map]
        _ < r₁ + (2 * M + 3) * r₀ := by linarith [mem_boundaryCylinder3_norm_lt hy]
        _ < r₂ := by linarith
    refine ⟨C, hcent, h0, hcd, fun m hm x ↦ (hbd m hm x).trans (le_max_left _ _),
      fun hγ a b ↦
        (hhold hγ a b).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)),
      matchesCylinder_congr_open hmatch1 (fun y hy ↦ ?_) (fun y hy ↦ ?_)⟩
    · rw [hshell_eq, mem_inter_iff, mem_ball_zero_iff]
      exact ⟨fun h1 ↦ ⟨h1, hclose y hy⟩, fun h1 ↦ h1.1⟩
    · rw [hfr_in, hfr_eq, mem_union]
      have hne : C.fromCoord y ∉ sphere 0 r₂ := by
        rw [mem_sphere_zero_iff_norm]; exact (hclose y hy).ne
      exact ⟨Or.inl, fun h1 ↦ h1.resolve_right hne⟩
  · obtain ⟨C, hcent, h0, hcd, hbd, hhold, hmatch⟩ := hcharts_out z (hfr_out.symm ▸ hz2)
    have hr_le : r₀ ≤ r_out := ((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
    have hMr_le : (2 * M + 2) * r₀ ≤ (2 * M_out + 2) * r_out := by
      have h1 : r₀ ≤ (2 * M_out + 2) * r_out / (2 * M + 2) :=
        ((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_right _ _)
      exact (le_div_iff₀' (by positivity)).mp h1
    have hmatch1 : C.MatchesCylinder r₀ M (ball 0 r₂) :=
      matchesCylinder_shrink hmatch hr_le hMr_le
    have hfar : ∀ y ∈ boundaryCylinder 3 r₀ M, r₁ < ‖C.fromCoord y‖ := fun y hy ↦ by
      have hz_norm : ‖C.center‖ = r₂ := by rw [hcent]; exact mem_sphere_zero_iff_norm.mp hz2
      have htri : ‖C.center‖ ≤ ‖C.fromCoord y‖ + ‖C.rotation.symm y‖ := by
        have hEq : C.center = C.fromCoord y - C.rotation.symm y := by
          simp [BoundaryGraphChart.fromCoord_apply]
        calc ‖C.center‖ = ‖C.fromCoord y - C.rotation.symm y‖ := congrArg norm hEq
          _ ≤ ‖C.fromCoord y‖ + ‖C.rotation.symm y‖ := norm_sub_le _ _
      rw [hz_norm, C.rotation.symm.norm_map] at htri
      linarith [mem_boundaryCylinder3_norm_lt hy, hrad_lt]
    refine ⟨C, hcent, h0, hcd, fun m hm x ↦ (hbd m hm x).trans (le_max_right _ _),
      fun hγ a b ↦
        (hhold hγ a b).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)),
      matchesCylinder_congr_open hmatch1 (fun y hy ↦ ?_) (fun y hy ↦ ?_)⟩
    · rw [hshell_eq, mem_inter_iff, mem_compl_iff, mem_closedBall_zero_iff, not_le]
      exact ⟨fun h1 ↦ ⟨hfar y hy, h1⟩, fun h1 ↦ h1.2⟩
    · rw [hfr_out, hfr_eq, mem_union]
      have hne : C.fromCoord y ∉ sphere 0 r₁ := by
        rw [mem_sphere_zero_iff_norm]; exact (hfar y hy).ne'
      exact ⟨Or.inr, fun h1 ↦ h1.resolve_left hne⟩

/-- Every spherical shell $\{x \in \mathbb{R}^3 : r_1 < \|x\| < r_2\}$ ($0 < r_1 < r_2$) is a
bounded Lipschitz domain. -/
theorem isBoundedLipschitzDomain_sphericalShell3 {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (h : r₁ < r₂) :
    IsBoundedLipschitzDomain (sphericalShell 3 r₁ r₂) := by
  obtain ⟨r₀, M, hck⟩ := exists_hasCkHolderBoundary_sphericalShell3 hr₁ h le_rfl zero_le_one le_rfl
  exact isBoundedLipschitzDomain_iff.mpr
    ⟨isBounded_ball.subset (sphericalShell_subset_ball 3 r₁ r₂), r₀, M,
      hck.hasLipschitzBoundary⟩

/-- Every truncated exterior domain $\Omega_R = \Omega \cap B(0, R)$ ($R > R_0$ with
$\Omega^c \subseteq B(0, R_0)$) is connected. -/
theorem isConnected_truncatedDomain {Ω : Set Euclid3} {R₀ R : ℝ} {k : ℕ} {γ : ℝ}
    (hΩ : IsExteriorCkHolderDomain k γ Ω) (hR₀ : 0 < R₀) (hcompl : Ωᶜ ⊆ ball 0 R₀)
    (hR : R₀ < R) : IsConnected (truncatedDomain Ω R) := by
  have hshell_sub : sphericalShell 3 R₀ R ⊆ truncatedDomain Ω R := by
    intro x hx
    rw [mem_truncatedDomain]
    refine ⟨?_, (mem_sphericalShell.mp hx).2⟩
    by_contra hxnot
    have hxb : ‖x‖ < R₀ := mem_ball_zero_iff.mp (hcompl hxnot)
    linarith [(mem_sphericalShell.mp hx).1]
  have hshell_conn : IsConnected (sphericalShell 3 R₀ R) :=
    isConnected_sphericalShell3₁ hR₀.le hR
  refine ⟨hshell_conn.nonempty.mono hshell_sub, ?_⟩
  intro U V hU hV hcov hneU hneV
  by_contra hdisj
  have hdisj' : truncatedDomain Ω R ∩ (U ∩ V) = ∅ := Set.not_nonempty_iff_eq_empty.mp hdisj
  have hshell_in : sphericalShell 3 R₀ R ⊆ U ∨ sphericalShell 3 R₀ R ⊆ V := by
    have hdisj_sh : ¬ (sphericalShell 3 R₀ R ∩ (U ∩ V)).Nonempty := by
      rintro ⟨x, hxs, hxuv⟩
      exact Set.not_nonempty_iff_eq_empty.mpr hdisj' ⟨x, hshell_sub hxs, hxuv⟩
    by_contra hnot
    rw [not_or, Set.not_subset, Set.not_subset] at hnot
    obtain ⟨⟨x, hxs, hxnU⟩, ⟨y, hys, hynV⟩⟩ := hnot
    have hxV : x ∈ V := (hcov (hshell_sub hxs)).resolve_left hxnU
    have hyU : y ∈ U := (hcov (hshell_sub hys)).resolve_right hynV
    exact hdisj_sh (hshell_conn.isPreconnected U V hU hV (hshell_sub.trans hcov)
      ⟨y, hys, hyU⟩ ⟨x, hxs, hxV⟩)
  have hcontra : ∀ (A B : Set Euclid3), IsOpen A → IsOpen B →
      truncatedDomain Ω R ⊆ A ∪ B → (truncatedDomain Ω R ∩ B).Nonempty →
      truncatedDomain Ω R ∩ (A ∩ B) = ∅ → sphericalShell 3 R₀ R ⊆ A → False := by
    intro A B hA hB hAB hneB hABdisj hshA
    let A' : Set Euclid3 := A ∪ (closedBall 0 R₀)ᶜ
    let B' : Set Euclid3 := B ∩ ball 0 R
    have hA' : IsOpen A' := hA.union isClosed_closedBall.isOpen_compl
    have hB' : IsOpen B' := hB.inter isOpen_ball
    have hcovΩ : Ω ⊆ A' ∪ B' := by
      intro x hx
      by_cases hxR : ‖x‖ < R
      · rcases hAB (mem_truncatedDomain.mpr ⟨hx, hxR⟩) with hA_mem | hB_mem
        · exact Or.inl (Or.inl hA_mem)
        · exact Or.inr ⟨hB_mem, mem_ball_zero_iff.mpr hxR⟩
      · refine Or.inl (Or.inr ?_)
        rw [mem_compl_iff, mem_closedBall_zero_iff, not_le]
        linarith [not_lt.mp hxR]
    have hneA' : (Ω ∩ A').Nonempty := by
      obtain ⟨x, hx⟩ := hshell_conn.nonempty
      exact ⟨x, (mem_truncatedDomain.mp (hshell_sub hx)).1, Or.inl (hshA hx)⟩
    have hneB' : (Ω ∩ B').Nonempty := by
      obtain ⟨x, hxtr, hxB⟩ := hneB
      obtain ⟨hxΩ, hxR⟩ := mem_truncatedDomain.mp hxtr
      exact ⟨x, hxΩ, hxB, mem_ball_zero_iff.mpr hxR⟩
    obtain ⟨x, hxΩ, hxA', hxB, hxR⟩ := hΩ.isConnected.isPreconnected A' B' hA' hB' hcovΩ hneA' hneB'
    have hxtr : x ∈ truncatedDomain Ω R := mem_truncatedDomain.mpr ⟨hxΩ, mem_ball_zero_iff.mp hxR⟩
    rcases hxA' with hxA | hxext
    · exact Set.not_nonempty_iff_eq_empty.mpr hABdisj ⟨x, hxtr, hxA, hxB⟩
    · have hxs : x ∈ sphericalShell 3 R₀ R := by
        rw [mem_compl_iff, mem_closedBall_zero_iff, not_le] at hxext
        exact mem_sphericalShell.mpr ⟨hxext, mem_ball_zero_iff.mp hxR⟩
      exact Set.not_nonempty_iff_eq_empty.mpr hABdisj ⟨x, hxtr, hshA hxs, hxB⟩
  rcases hshell_in with hshU | hshV
  · exact hcontra U V hU hV hcov hneV hdisj' hshU
  · refine hcontra V U hV hU (fun x hx ↦ (hcov hx).symm) hneU ?_ hshV
    rw [inter_comm U V] at hdisj'
    exact hdisj'

/-- Every truncated exterior domain $\Omega_R = \Omega \cap B(0, R)$ ($R > R_0$ with
$\Omega^c \subseteq B(0, R_0)$) has a uniformly $C^{k,\gamma}$ boundary. -/
theorem exists_hasCkHolderBoundary_truncatedDomain {Ω : Set Euclid3} {R₀ R : ℝ} {k : ℕ} {γ : ℝ}
    (hΩ : IsExteriorCkHolderDomain k γ Ω) (hR₀ : 0 < R₀) (hcompl : Ωᶜ ⊆ ball 0 R₀)
    (hR : R₀ < R) : ∃ r₀ M : ℝ, HasCkHolderBoundary k γ r₀ M (truncatedDomain Ω R) := by
  obtain ⟨r_in, M_in, hin⟩ := hΩ.hasCkHolderBoundary
  rcases hasCkHolderBoundary_iff.mp hin with ⟨_, hk, hγ₀, hγ₁, hr_in, hM_in, hopenΩ, hcharts_in⟩
  obtain ⟨r_out, M_out, hout⟩ :=
    exists_hasCkHolderBoundary_ball3 hk hγ₀ hγ₁ (hR₀.trans hR) (0 : Euclid3)
  rcases hasCkHolderBoundary_iff.mp hout with ⟨_, _, _, _, hr_out, hM_out, _, hcharts_out⟩
  have hfrΩ_sub : frontier Ω ⊆ ball 0 R₀ := fun z hz ↦
    hcompl (fun hΩz ↦ hz.2 (by rwa [hopenΩ.interior_eq]))
  have hfr_out : frontier (ball (0 : Euclid3) R) = sphere 0 R := frontier_ball 0 (hR₀.trans hR).ne'
  have hfr_eq : frontier (truncatedDomain Ω R) = frontier Ω ∪ sphere 0 R := by
    rw [truncatedDomain_def, frontier_inter_eq_of_disjoint_open hopenΩ isOpen_ball]
    · rw [hfr_out]
    · exact hfrΩ_sub.trans (ball_subset_ball hR.le)
    · rw [hfr_out]; intro z hz; by_contra hzn
      have h1 : ‖z‖ < R₀ := mem_ball_zero_iff.mp (hcompl hzn)
      have h2 : ‖z‖ = R := mem_sphere_zero_iff_norm.mp hz
      linarith
  let M : ℝ := max M_in M_out
  have hM_pos : 0 < M := lt_of_lt_of_le hM_in (le_max_left _ _)
  let s₁ : ℝ := min r_in ((2 * M_in + 2) * r_in / (2 * M + 2))
  let s₂ : ℝ := min r_out ((2 * M_out + 2) * r_out / (2 * M + 2))
  let s₃ : ℝ := (R - R₀) / (4 * M + 6)
  let r₀ : ℝ := min (min s₁ s₂) s₃
  have hs₁_pos : 0 < s₁ := lt_min hr_in (by positivity)
  have hs₂_pos : 0 < s₂ := lt_min hr_out (by positivity)
  have hs₃_pos : 0 < s₃ := div_pos (sub_pos.mpr hR) (by positivity)
  have hr₀_pos : 0 < r₀ := lt_min (lt_min hs₁_pos hs₂_pos) hs₃_pos
  have hrad_lt : (2 * M + 3) * r₀ < R - R₀ := by
    have hle : r₀ ≤ s₃ := min_le_right _ _
    have hden : (0 : ℝ) < 4 * M + 6 := by positivity
    calc (2 * M + 3) * r₀ ≤ (2 * M + 3) * ((R - R₀) / (4 * M + 6)) :=
          mul_le_mul_of_nonneg_left hle (by positivity)
      _ = (R - R₀) / 2 := by field_simp [hden.ne']; ring
      _ < R - R₀ := half_lt_self (sub_pos.mpr hR)
  refine ⟨r₀, M, hasCkHolderBoundary_iff.mpr
    ⟨by omega, hk, hγ₀, hγ₁, hr₀_pos, hM_pos, isOpen_truncatedDomain hopenΩ R, fun z hz ↦ ?_⟩⟩
  rw [hfr_eq] at hz
  rcases hz with hz1 | hz2
  · obtain ⟨C, hcent, h0, hcd, hbd, hhold, hmatch⟩ := hcharts_in z hz1
    have hr_le : r₀ ≤ r_in := ((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _)
    have hMr_le : (2 * M + 2) * r₀ ≤ (2 * M_in + 2) * r_in := by
      have h1 : r₀ ≤ (2 * M_in + 2) * r_in / (2 * M + 2) :=
        ((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_right _ _)
      exact (le_div_iff₀' (by positivity)).mp h1
    have hmatch1 : C.MatchesCylinder r₀ M Ω := matchesCylinder_shrink hmatch hr_le hMr_le
    have hclose : ∀ y ∈ boundaryCylinder 3 r₀ M, ‖C.fromCoord y‖ < R := fun y hy ↦ by
      have hz_norm : ‖C.center‖ < R₀ := by rw [hcent]; exact mem_ball_zero_iff.mp (hfrΩ_sub hz1)
      calc ‖C.fromCoord y‖ = ‖C.center + C.rotation.symm y‖ := by
            rw [BoundaryGraphChart.fromCoord_apply]
        _ ≤ ‖C.center‖ + ‖C.rotation.symm y‖ := norm_add_le _ _
        _ = ‖C.center‖ + ‖y‖ := by rw [C.rotation.symm.norm_map]
        _ < R₀ + (2 * M + 3) * r₀ := add_lt_add hz_norm (mem_boundaryCylinder3_norm_lt hy)
        _ < R := by linarith
    refine ⟨C, hcent, h0, hcd, fun m hm x ↦ (hbd m hm x).trans (le_max_left _ _),
      fun hγ a b ↦
        (hhold hγ a b).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)),
      matchesCylinder_congr_open hmatch1 (fun y hy ↦ ?_) (fun y hy ↦ ?_)⟩
    · rw [truncatedDomain_def, mem_inter_iff, mem_ball_zero_iff]
      exact ⟨fun h1 ↦ ⟨h1, hclose y hy⟩, fun h1 ↦ h1.1⟩
    · rw [hfr_eq, mem_union]
      have hne : C.fromCoord y ∉ sphere 0 R := by
        rw [mem_sphere_zero_iff_norm]; exact (hclose y hy).ne
      exact ⟨Or.inl, fun h1 ↦ h1.resolve_right hne⟩
  · obtain ⟨C, hcent, h0, hcd, hbd, hhold, hmatch⟩ := hcharts_out z (hfr_out.symm ▸ hz2)
    have hr_le : r₀ ≤ r_out := ((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
    have hMr_le : (2 * M + 2) * r₀ ≤ (2 * M_out + 2) * r_out := by
      have h1 : r₀ ≤ (2 * M_out + 2) * r_out / (2 * M + 2) :=
        ((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_right _ _)
      exact (le_div_iff₀' (by positivity)).mp h1
    have hmatch1 : C.MatchesCylinder r₀ M (ball 0 R) := matchesCylinder_shrink hmatch hr_le hMr_le
    have hfar : ∀ y ∈ boundaryCylinder 3 r₀ M, R₀ < ‖C.fromCoord y‖ := fun y hy ↦ by
      have hz_norm : ‖C.center‖ = R := by rw [hcent]; exact mem_sphere_zero_iff_norm.mp hz2
      have htri : ‖C.center‖ ≤ ‖C.fromCoord y‖ + ‖C.rotation.symm y‖ := by
        have hEq : C.center = C.fromCoord y - C.rotation.symm y := by
          simp [BoundaryGraphChart.fromCoord_apply]
        calc ‖C.center‖ = ‖C.fromCoord y - C.rotation.symm y‖ := congrArg norm hEq
          _ ≤ ‖C.fromCoord y‖ + ‖C.rotation.symm y‖ := norm_sub_le _ _
      rw [hz_norm, C.rotation.symm.norm_map] at htri
      linarith [mem_boundaryCylinder3_norm_lt hy, hrad_lt]
    refine ⟨C, hcent, h0, hcd, fun m hm x ↦ (hbd m hm x).trans (le_max_right _ _),
      fun hγ a b ↦
        (hhold hγ a b).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)),
      matchesCylinder_congr_open hmatch1 (fun y hy ↦ ?_) (fun y hy ↦ ?_)⟩
    · rw [truncatedDomain_def, mem_inter_iff]
      refine ⟨fun h1 ↦ ⟨?_, h1⟩, fun h1 ↦ h1.2⟩
      by_contra hnot
      have hlt : ‖C.fromCoord y‖ < R₀ := mem_ball_zero_iff.mp (hcompl hnot)
      linarith [hfar y hy]
    · rw [hfr_out, hfr_eq, mem_union]
      have hne : C.fromCoord y ∉ frontier Ω := fun h1 ↦
        (hfar y hy).not_gt (mem_ball_zero_iff.mp (hfrΩ_sub h1))
      exact ⟨Or.inr, fun h1 ↦ h1.resolve_left hne⟩

/-- Every truncated exterior domain $\Omega_R$ ($R > R_0$) is a bounded Lipschitz domain. -/
theorem isBoundedLipschitzDomain_truncatedDomain {Ω : Set Euclid3} {R₀ R : ℝ} {k : ℕ} {γ : ℝ}
    (hΩ : IsExteriorCkHolderDomain k γ Ω) (hR₀ : 0 < R₀) (hcompl : Ωᶜ ⊆ ball 0 R₀)
    (hR : R₀ < R) : IsBoundedLipschitzDomain (truncatedDomain Ω R) := by
  obtain ⟨r₀, M, hck⟩ := exists_hasCkHolderBoundary_truncatedDomain hΩ hR₀ hcompl hR
  exact isBoundedLipschitzDomain_iff.mpr
    ⟨isBounded_truncatedDomain Ω R, r₀, M, hck.hasLipschitzBoundary⟩

end ShellsAndTruncatedDomains

/-! ### Part 3: Poincaré–Wirtinger Inequality on Bounded Connected Lipschitz Domains -/

section PoincareWirtinger

/-- **Poincaré–Wirtinger inequality on bounded connected Lipschitz domains in $\mathbb{R}^3$**:
every $u \in W^{1,2}(D)$ deviates from its domain average over $D$ by at most
$C \|\nabla u\|_{L^2(D)}$. -/
theorem exists_poincare_wirtinger_w1p {D : Set Euclid3}
    (hD_lip : IsBoundedLipschitzDomain D) (hconn : IsConnected D) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : TauCeti.W1p volume ⟨D, hD_lip.isOpen⟩ 2,
      lpNorm (fun x ↦ TauCeti.W1p.value u x - ⨍ y in D, TauCeti.W1p.value u y) 2
          (volume.restrict D) ≤
        C * lpNorm (TauCeti.W1p.gradient u) 2 (volume.restrict D) := by
  let hd : 0 < (3 : ℕ) := by norm_num
  let e : Euclid3 ≃ₗᵢ[ℝ] WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)) := euclideanSplitEquiv hd
  obtain ⟨_, hLD, _⟩ :=
    TauCeti.PDE.IsBoundedLipschitzDomain.exists_isLipschitzDomainWith_image hD_lip hd
  have hD_intr : D.IsLipschitzDomain (EuclideanSpace ℝ (Fin 2)) :=
    (Set.isLipschitzDomain_image_linearIsometryEquiv_iff e).mp hLD.isLipschitzDomain
  let U : Opens Euclid3 := ⟨D, hD_lip.isOpen⟩
  have hvol0 : volume D ≠ 0 := (hD_lip.isOpen.measure_pos volume hconn.nonempty).ne'
  obtain ⟨C₀, hPW⟩ :=
    TauCeti.W1p.exists_eLpNorm_value_sub_setAverage_le_of_isLipschitzDomain
      (U := U) (p := 2) hD_intr (isBoundedLipschitzDomain_iff.mp hD_lip).1
      hconn.isPreconnected subset_rfl hvol0
  refine ⟨(C₀ : ℝ) + 1, by positivity, fun u ↦ ?_⟩
  have hbd := hPW u
  rw [MeasureTheory.Lp.eNorm_def] at hbd
  have hfin : eLpNorm (TauCeti.W1p.gradient u) 2 (volume.restrict D) ≠ ⊤ :=
    (Lp.memLp (TauCeti.W1p.gradient u)).eLpNorm_ne_top
  have hreal : lpNorm (fun x ↦ TauCeti.W1p.value u x - ⨍ y in D, TauCeti.W1p.value u y) 2
        (volume.restrict D) ≤
      (C₀ : ℝ) * lpNorm (TauCeti.W1p.gradient u) 2 (volume.restrict D) := by
    rw [lpNorm, lpNorm, ← ENNReal.coe_toReal (r := C₀), ← ENNReal.toReal_mul]
    exact ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top hfin) hbd
  calc lpNorm (fun x ↦ TauCeti.W1p.value u x - ⨍ y in D, TauCeti.W1p.value u y) 2
        (volume.restrict D)
      ≤ (C₀ : ℝ) * lpNorm (TauCeti.W1p.gradient u) 2 (volume.restrict D) := hreal
    _ ≤ ((C₀ : ℝ) + 1) * lpNorm (TauCeti.W1p.gradient u) 2 (volume.restrict D) :=
        mul_le_mul_of_nonneg_right (by linarith) lpNorm_nonneg

end PoincareWirtinger

/-! ### Part 4: Finite Smooth Partitions of Unity and Star-Shaped Covers -/

section SmoothPartitionAndCover

private lemma exists_shifted_radial_cutoff (x₀ : Euclid3) {r₁ r₂ : ℝ} (hr₁ : 0 < r₁)
    (hr₁₂ : r₁ < r₂) :
    ∃ ψ : Euclid3 → ℝ,
      ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧ tsupport ψ ⊆ ball x₀ r₂ ∧
      (∀ x, 0 ≤ ψ x ∧ ψ x ≤ 1) ∧
      (∀ x, x ∈ closedBall x₀ r₁ → ψ x = 1) := by
  obtain ⟨χ, hcd, hcs, hts, h01, h1, _, _⟩ := exists_radial_smooth_cutoff hr₁ hr₁₂
  let ψ : Euclid3 → ℝ := fun x ↦ χ (x - x₀)
  refine ⟨ψ, hcd.comp (contDiff_id.sub contDiff_const), ?_, ?_, fun x ↦ h01 (x - x₀), fun x hx ↦ ?_⟩
  · have hsub : support ψ ⊆ closedBall x₀ r₂ := fun x hx ↦ by
      have h1' : x - x₀ ∈ ball 0 r₂ := hts (subset_tsupport χ hx)
      rw [mem_ball_zero_iff] at h1'
      rw [mem_closedBall, dist_eq_norm]
      exact h1'.le
    exact HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x₀ r₂) hsub
  · intro x hx
    have hshift : Continuous (fun y : Euclid3 ↦ y - x₀) := continuous_id.sub continuous_const
    have hpre : support ψ = (fun y ↦ y - x₀) ⁻¹' support χ := rfl
    have hx' : x - x₀ ∈ tsupport χ := by
      rw [tsupport, hpre] at hx
      exact hshift.closure_preimage_subset (support χ) hx
    have hball := hts hx'
    rw [mem_ball_zero_iff] at hball
    rwa [mem_ball, dist_eq_norm]
  · rw [mem_closedBall, dist_eq_norm] at hx
    exact h1 (x - x₀) hx

/-- **Smooth partition of unity subordinate to a finite open cover of a compact set** in
$\mathbb{R}^3$. -/
theorem exists_smooth_partition_of_unity_compact {N : ℕ} {K : Set Euclid3}
    {V : Fin N → Set Euclid3} (hK : IsCompact K) (hV : ∀ i, IsOpen (V i))
    (hcov : K ⊆ ⋃ i : Fin N, V i) :
    ∃ θ : Fin N → Euclid3 → ℝ,
      (∀ i, IsSmoothCompactSupportedOn (V i) (θ i) ∧ ∀ x, 0 ≤ θ i x ∧ θ i x ≤ 1) ∧
      (∀ x ∈ K, ∑ i : Fin N, θ i x = 1) := by
  have hball_ex : ∀ x ∈ K, ∃ (i : Fin N) (δ : ℝ), 0 < δ ∧ ball x δ ⊆ V i := by
    intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hcov hx)
    obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.mp (hV i) x hi
    exact ⟨i, δ, hδ, hsub⟩
  have hopen_cov : K ⊆ ⋃ x : K, ball (x : Euclid3) ((Classical.choose (Classical.choose_spec
      (hball_ex x.val x.property))) / 2) := by
    intro x hx
    refine mem_iUnion.mpr ⟨⟨x, hx⟩, mem_ball_self ?_⟩
    exact half_pos (Classical.choose_spec (Classical.choose_spec (hball_ex x hx))).1
  obtain ⟨t, ht_cov⟩ := hK.elim_finite_subcover
    (fun x : K ↦ ball (x : Euclid3) ((Classical.choose (Classical.choose_spec
      (hball_ex x.val x.property))) / 2))
    (fun _ ↦ isOpen_ball) hopen_cov
  let idx : K → Fin N := fun x ↦ Classical.choose (hball_ex x.val x.property)
  let rad : K → ℝ := fun x ↦ Classical.choose (Classical.choose_spec (hball_ex x.val x.property))
  have hrad_pos : ∀ x : K, 0 < rad x :=
    fun x ↦ (Classical.choose_spec (Classical.choose_spec (hball_ex x.val x.property))).1
  have hball_sub : ∀ x : K, ball (x : Euclid3) (rad x) ⊆ V (idx x) :=
    fun x ↦ (Classical.choose_spec (Classical.choose_spec (hball_ex x.val x.property))).2
  choose ψ hψ_cd hψ_cs hψ_ts hψ_01 hψ_1 using
    fun x : K ↦ exists_shifted_radial_cutoff (x : Euclid3) (half_pos (hrad_pos x))
      (half_lt_self (hrad_pos x))
  let φ : Fin N → Euclid3 → ℝ := fun i y ↦
    ∑ x ∈ t, if idx x = i then ψ x y else 0
  have hφ_nonneg : ∀ i y, 0 ≤ φ i y := fun i y ↦
    Finset.sum_nonneg fun x _ ↦ by
      split_ifs
      · exact (hψ_01 x y).1
      · exact le_rfl
  have hφ_cd : ∀ i, ContDiff ℝ ∞ (φ i) := fun i ↦
    ContDiff.sum fun x _ ↦ by
      by_cases h : idx x = i
      · simp [h, hψ_cd x]
      · simp [h, contDiff_const]
  have hφ_ts : ∀ i, tsupport (φ i) ⊆ V i := fun i ↦ by
    have hsub : support (φ i) ⊆ ⋃ x ∈ t, if idx x = i then tsupport (ψ x) else ∅ := by
      intro y hy
      rw [mem_support] at hy
      have hne : ∃ x ∈ t, (if idx x = i then ψ x y else 0) ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hy (Finset.sum_eq_zero hall)
      obtain ⟨x, hxt, hxne⟩ := hne
      refine mem_iUnion₂.mpr ⟨x, hxt, ?_⟩
      by_cases h : idx x = i
      · simp only [h, ↓reduceIte] at hxne ⊢
        exact subset_tsupport (ψ x) hxne
      · simp [h] at hxne
    have hcl : IsClosed (⋃ x ∈ t, if idx x = i then tsupport (ψ x) else ∅) :=
      isClosed_biUnion_finset fun x _ ↦ by
        split_ifs
        · exact isClosed_tsupport _
        · exact isClosed_empty
    refine (closure_minimal hsub hcl).trans ?_
    intro y hy
    obtain ⟨x, _, hxy⟩ := mem_iUnion₂.mp hy
    by_cases h : idx x = i
    · simp only [h, ↓reduceIte] at hxy
      exact h ▸ (hball_sub x (hψ_ts x hxy))
    · simp [h] at hxy
  have hφ_cs : ∀ i, HasCompactSupport (φ i) := fun i ↦ by
    have hsub : support (φ i) ⊆ ⋃ x ∈ t, tsupport (ψ x) := by
      intro y hy
      rw [mem_support] at hy
      have hne : ∃ x ∈ t, (if idx x = i then ψ x y else 0) ≠ 0 := by
        by_contra hall; push Not at hall; exact hy (Finset.sum_eq_zero hall)
      obtain ⟨x, hxt, hxne⟩ := hne
      refine mem_iUnion₂.mpr ⟨x, hxt, ?_⟩
      by_cases h : idx x = i
      · simp only [h, ↓reduceIte] at hxne; exact subset_tsupport (ψ x) hxne
      · simp [h] at hxne
    exact HasCompactSupport.of_support_subset_isCompact
      (t.isCompact_biUnion fun x _ ↦ hψ_cs x) hsub
  let sumφ : Euclid3 → ℝ := fun y ↦ ∑ i : Fin N, φ i y
  have hsum_cd : ContDiff ℝ ∞ sumφ := ContDiff.sum fun i _ ↦ hφ_cd i
  have hsum_ge_one : ∀ y ∈ K, 1 ≤ sumφ y := by
    intro y hy
    obtain ⟨x, hxt, hyx⟩ := mem_iUnion₂.mp (ht_cov hy)
    have h1 : ψ x y = 1 := hψ_1 x y (ball_subset_closedBall hyx)
    have hle_i : ψ x y ≤ φ (idx x) y := by
      have hterm : (if idx x = idx x then ψ x y else 0) = ψ x y := by simp
      rw [← hterm]
      exact Finset.single_le_sum (f := fun z ↦ if idx z = idx x then ψ z y else 0)
        (fun z _ ↦ by
          split_ifs
          · exact (hψ_01 z y).1
          · exact le_rfl) hxt
    have hle_sum : φ (idx x) y ≤ sumφ y :=
      Finset.single_le_sum (f := fun i ↦ φ i y) (fun i _ ↦ hφ_nonneg i y) (Finset.mem_univ _)
    linarith
  let W : Set Euclid3 := {y | (1 / 2 : ℝ) < sumφ y}
  have hW_open : IsOpen W := isOpen_lt continuous_const hsum_cd.continuous
  have hKW : K ⊆ W := fun y hy ↦ by
    change (1 / 2 : ℝ) < sumφ y
    linarith [hsum_ge_one y hy]
  obtain ⟨η, hη_cd, hη_rng, hη_one, hη_cs, hη_ts⟩ := hK.exists_contDiff_cutoff hW_open hKW
  let denom : Euclid3 → ℝ := fun y ↦ η y * sumφ y + (1 - η y)
  have hdenom_pos : ∀ y, (1 / 2 : ℝ) ≤ denom y := fun y ↦ by
    have hη01 : 0 ≤ η y ∧ η y ≤ 1 := hη_rng (mem_range_self y)
    by_cases hyW : y ∈ W
    · have hsum_gt : (1 / 2 : ℝ) < sumφ y := hyW
      dsimp [denom]; nlinarith
    · have hη0 : η y = 0 := by
        by_contra hne
        exact hyW (hη_ts (subset_tsupport η hne))
      simp [denom, hη0]
      norm_num
  have hdenom_cd : ContDiff ℝ ∞ denom :=
    (hη_cd.mul hsum_cd).add (contDiff_const.sub hη_cd)
  let θ : Fin N → Euclid3 → ℝ := fun i y ↦ η y * φ i y / denom y
  refine ⟨θ, fun i ↦ ⟨⟨?_, ?_, ?_⟩, fun y ↦ ⟨?_, ?_⟩⟩, fun y hy ↦ ?_⟩
  · have hsub : support (θ i) ⊆ tsupport (φ i) := fun y hy ↦ by
      rw [mem_support] at hy
      have hne : φ i y ≠ 0 := fun h0 ↦ hy (by simp [θ, h0])
      exact subset_tsupport (φ i) hne
    exact HasCompactSupport.of_support_subset_isCompact (hφ_cs i) hsub
  · exact (hη_cd.mul (hφ_cd i)).div hdenom_cd fun y ↦ by linarith [hdenom_pos y]
  · have hsub : support (θ i) ⊆ tsupport (φ i) := fun y hy ↦ by
      rw [mem_support] at hy
      have hne : φ i y ≠ 0 := fun h0 ↦ hy (by simp [θ, h0])
      exact subset_tsupport (φ i) hne
    exact (closure_minimal hsub (isClosed_tsupport (φ i))).trans (hφ_ts i)
  · have hη0 : 0 ≤ η y := (hη_rng (mem_range_self y)).1
    exact div_nonneg (mul_nonneg hη0 (hφ_nonneg i y)) (by linarith [hdenom_pos y])
  · have hη01 : 0 ≤ η y ∧ η y ≤ 1 := hη_rng (mem_range_self y)
    have hle : φ i y ≤ sumφ y :=
      Finset.single_le_sum (f := fun j ↦ φ j y) (fun j _ ↦ hφ_nonneg j y) (Finset.mem_univ i)
    rw [div_le_one (by linarith [hdenom_pos y])]
    dsimp [denom]; nlinarith
  · have hηy : η y = 1 := interior_subset (hη_one hy)
    have hsum_pos : 0 < sumφ y := by linarith [hsum_ge_one y hy]
    simp only [θ, denom, hηy, one_mul, sub_self, add_zero]
    rw [← Finset.sum_div, div_self hsum_pos.ne']

/-- **Finite star-shaped open cover with subordinate smooth partition of unity** for every nonempty
bounded Lipschitz domain $D \subset \mathbb{R}^3$. -/
theorem exists_starShaped_cover_of_isBoundedLipschitzDomain {D : Set Euclid3}
    (hD : IsBoundedLipschitzDomain D) :
    ∃ (N : ℕ) (V : Fin N → Set Euclid3) (x₀ : Fin N → Euclid3) (r₀ R₁ : Fin N → ℝ)
      (θ : Fin N → Euclid3 → ℝ),
      (∀ i, IsOpen (V i)) ∧ closure D ⊆ ⋃ i, V i ∧
      (∀ i, IsStarShapedBall (D ∩ V i) (x₀ i) (r₀ i) (R₁ i)) ∧
      (∀ i, IsSmoothCompactSupportedOn (V i) (θ i) ∧ ∀ x, 0 ≤ θ i x ∧ θ i x ≤ 1) ∧
      (∀ x ∈ closure D, ∑ i, θ i x = 1) := by
  rcases isBoundedLipschitzDomain_iff.mp hD with ⟨hbdd, r_b, M_b, hlipD⟩
  rcases hasLipschitzBoundary_iff.mp hlipD with ⟨_, hr_b, hM_b, hopenD, hcharts⟩
  have hcomp : IsCompact (closure D) := hbdd.isCompact_closure
  have hcov_pt : ∀ x ∈ closure D, ∃ (V : Set Euclid3) (c : Euclid3) (ρ R₁ : ℝ),
      IsOpen V ∧ x ∈ V ∧ IsStarShapedBall (D ∩ V) c ρ R₁ := by
    intro x hx
    by_cases hxD : x ∈ D
    · obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.mp hopenD x hxD
      have hEq : D ∩ ball x δ = ball x δ := inter_eq_right.mpr hsub
      exact ⟨ball x δ, x, δ / 2, 2 * δ, isOpen_ball, mem_ball_self hδ,
        by rw [hEq]; exact isStarShapedBall_ball hδ⟩
    · have hxf : x ∈ frontier D := ⟨hx, fun h ↦ hxD (by rwa [hopenD.interior_eq] at h)⟩
      obtain ⟨C, hcent, h0, hlip, hmatch⟩ := hcharts x hxf
      obtain ⟨c, ρ, R₁, hstar⟩ :=
        isStarShapedBall_epigraphCylinder hopenD hr_b hM_b C h0 hlip hmatch
      have hxV : x ∈ C.fromCoord '' boundaryCylinder 3 r_b M_b := by
        refine ⟨0, ?_, by simp [BoundaryGraphChart.fromCoord_apply, hcent]⟩
        have h0t : tangentialCoord (0 : Euclid3) = 0 := by ext i; simp [tangentialCoord_apply]
        rw [mem_boundaryCylinder, h0t, norm_zero,
          verticalCoord_apply_of_pos (by norm_num : 0 < 3), PiLp.zero_apply, abs_zero]
        exact ⟨hr_b, by positivity⟩
      exact ⟨C.fromCoord '' boundaryCylinder 3 r_b M_b, c, ρ, R₁,
        isOpen_fromCoord_boundaryCylinder3 C r_b M_b, hxV, hstar⟩
  choose V_pt c_pt ρ_pt R₁_pt hV_open hxV hstar_pt using hcov_pt
  have hcov_all : closure D ⊆ ⋃ x : closure D, V_pt x.val x.property :=
    fun x hx ↦ mem_iUnion.mpr ⟨⟨x, hx⟩, hxV x hx⟩
  obtain ⟨t, ht_cov⟩ := hcomp.elim_finite_subcover (fun x : closure D ↦ V_pt x.val x.property)
    (fun x ↦ hV_open x.val x.property) hcov_all
  let e : Fin t.card ≃ t := (Fintype.equivFinOfCardEq (Fintype.card_coe t)).symm
  let V : Fin t.card → Set Euclid3 := fun i ↦ V_pt (e i).val.val (e i).val.property
  let x₀ : Fin t.card → Euclid3 := fun i ↦ c_pt (e i).val.val (e i).val.property
  let r₀ : Fin t.card → ℝ := fun i ↦ ρ_pt (e i).val.val (e i).val.property
  let R₁ : Fin t.card → ℝ := fun i ↦ R₁_pt (e i).val.val (e i).val.property
  have hV_op : ∀ i, IsOpen (V i) := fun i ↦ hV_open _ _
  have hV_cov : closure D ⊆ ⋃ i, V i := fun x hx ↦ by
    obtain ⟨y, hyt, hxy⟩ := mem_iUnion₂.mp (ht_cov hx)
    refine mem_iUnion.mpr ⟨e.symm ⟨y, hyt⟩, ?_⟩
    simpa only [V, Equiv.apply_symm_apply] using hxy
  obtain ⟨θ, hθ_supp, hθ_sum⟩ := exists_smooth_partition_of_unity_compact hcomp hV_op hV_cov
  exact ⟨t.card, V, x₀, r₀, R₁, θ, hV_op, hV_cov, fun i ↦ hstar_pt _ _, hθ_supp, hθ_sum⟩

end SmoothPartitionAndCover

end TauCeti.PDE
