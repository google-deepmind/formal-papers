module

public import PaperLib.Geometry.Convex.PseudoCone.Basic
public import PaperLib.Geometry.Convex.PseudoCone.Convergence
public import PaperLib.Geometry.Convex.PseudoCone.Radial
public import PaperLib.Geometry.Convex.PseudoCone.SphericalMap
public import PaperLib.Geometry.Convex.PseudoCone.Wulff

/-!
# Copolar Duality, Crucial Pairs, and Convergence Duality for $C$-Pseudo-Cones

This module develops the copolar duality theory of $C$-pseudo-cones in finite-dimensional real
inner product spaces:

- **Halfspace representation over $\Omega_{C^\circ}$**: every $C$-pseudo-cone `K` with salient `C`
  is $C$-determined by `omegaDualCone C`
  (`Convex.eq_inter_omegaDualCone_pseudoSupportHalfspace`, `Convex.isCDetermined_omegaDualCone`).
- **Radial–copolar support identity**: exact duality between the radial function and unsigned
  support function under copolarity (`Convex.pseudoRadialFun_copolar_eq_inv_absPseudoSupportFun`,
  `Convex.pseudoRadialFun_eq_inv_absPseudoSupportFun_copolar`,
  `Convex.absPseudoSupportFun_copolar_eq_inv_pseudoRadialFun`).
- **Crucial pairs and normal duality**: `Convex.IsCrucialPair` ($y \in \partial K$,
  $\langle z - y, w \rangle \le 0$ for all $z \in K$, $\langle y, w \rangle = -1$), symmetry under
  copolarity (`Convex.isCrucialPair_copolar_iff`), and outer-normal duality along radial maps
  (`Convex.isPseudoOuterNormal_pseudoRadialMap_iff_copolar`).
- **Convergence duality and uniform convergence**: equivalence of $C$-pseudo-cone convergence with
  Hausdorff convergence on closed balls (`Convex.tendstoPseudoCone_iff_tendsto_closedBall`),
  uniform convergence of `absPseudoSupportFun` and `pseudoRadialFun` on compact spherical domains,
  copolar continuity (`Convex.tendstoPseudoCone_copolar_iff`), and convergence of the reverse
  spherical image map at nonsingular dual directions
  (`Convex.tendsto_revSphericalImageMap_of_tendstoPseudoCone`).
- **$\mathbb{R}^2$ examples**: explicit crucial-pair and copolarity examples on
  `EuclideanSpace ℝ (Fin 2)`.

## Main declarations

- **Halfspace representation**: `Convex.eq_inter_omegaDualCone_pseudoSupportHalfspace`,
  `Convex.isCDetermined_omegaDualCone`.
- **Radial–copolar identities**: `Convex.pseudoRadialFun_copolar_eq_inv_absPseudoSupportFun`,
  `Convex.pseudoRadialFun_eq_inv_absPseudoSupportFun_copolar`,
  `Convex.absPseudoSupportFun_copolar_eq_inv_pseudoRadialFun`.
- **Crucial pairs**: `Convex.IsCrucialPair`, `Convex.isCrucialPair_def`,
  `Convex.isCrucialPair_iff`, `Convex.IsCrucialPair.mem_frontier`,
  `Convex.IsCrucialPair.inner_sub_le`, `Convex.IsCrucialPair.inner_eq_neg_one`,
  `Convex.IsCrucialPair.ne_zero_right`, `Convex.IsCrucialPair.isPseudoOuterNormal`,
  `Convex.isCrucialPair_copolar_iff`,
  `Convex.isPseudoOuterNormal_pseudoRadialMap_iff_copolar`.
- **Convergence & copolar continuity**: `Convex.tendstoPseudoCone_iff_tendsto_closedBall`,
  `Convex.tendstoUniformlyOn_absPseudoSupportFun_of_tendstoPseudoCone`,
  `Convex.tendstoUniformlyOn_pseudoRadialFun_of_tendstoPseudoCone`,
  `Convex.tendstoPseudoCone_copolar_iff`,
  `Convex.tendsto_revSphericalImageMap_of_tendstoPseudoCone`.
- **Examples**: `Convex.isCrucialPair_truncatedQuadrantFinTwo_diag`,
  `Convex.absPseudoSupportFun_copolar_shiftedQuadrantFinTwo_posDiag`,
  `Convex.not_isCrucialPair_shiftedQuadrantFinTwo_zero`.

## References

* Rolf Schneider, *The Gauss image problem for pseudo-cones*, arXiv:2412.06005 (2024) (source
  licensed under CC BY 4.0).
-/

public section

open Filter Metric Set Topology
open scoped Pointwise RealInnerProductSpace

namespace Convex

/-! ### Private analytic and geometric helpers -/

private lemma smul_mem_interior_cone_cd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {C : ProperCone ℝ E} {x : E} {c : ℝ} (hc : 0 < c) (hx : x ∈ interior (C : Set E)) :
    c • x ∈ interior (C : Set E) :=
  interior_maximal (by rintro _ ⟨z, hz, rfl⟩; exact C.smul_mem (interior_subset hz) hc.le)
    ((Homeomorph.smulOfNeZero c hc.ne').isOpenMap _ isOpen_interior) ⟨x, hx, rfl⟩

private lemma inner_sphere_le_norm_cd {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u : Metric.sphere (0 : E) 1) (y : E) : ⟪u.val, y⟫ ≤ ‖y‖ := by
  have h1 := (le_abs_self _).trans (abs_real_inner_le_norm u.val y)
  rwa [norm_eq_of_mem_sphere u, one_mul] at h1

private lemma neg_norm_le_inner_sphere_cd {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (u : Metric.sphere (0 : E) 1) (y : E) : -‖y‖ ≤ ⟪u.val, y⟫ := by
  have h1 := (neg_le_abs _).trans (abs_real_inner_le_norm u.val y)
  rw [norm_eq_of_mem_sphere u, one_mul] at h1; linarith

private lemma exists_mem_inter_closedBall_dist_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {B : Set E} {t R δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η)
    (hB_conv : Convex ℝ B) (hB_bdd : B ⊆ Metric.closedBall (0 : E) R)
    {q z x : E} (hq : q ∈ B) (hq_lt : ‖q‖ < t - δ)
    (hz : z ∈ B) (hxB : x ∈ Metric.closedBall (0 : E) t) (hxz : dist x z < η) :
    ∃ w ∈ B ∩ Metric.closedBall (0 : E) t, dist x w ≤ η * (1 + 2 * R / δ) := by
  by_cases hzB : z ∈ Metric.closedBall (0 : E) t
  · refine ⟨z, ⟨hz, hzB⟩, hxz.le.trans ?_⟩
    have hqR : ‖q‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hB_bdd hq
    have hR_nonneg : 0 ≤ R := (norm_nonneg q).trans hqR
    have hnn : 0 ≤ 2 * R / δ := by positivity
    nlinarith
  · rw [Metric.mem_closedBall, dist_zero_right, not_le] at hzB
    have hx_le : ‖x‖ ≤ t := by simpa [Metric.mem_closedBall, dist_zero_right] using hxB
    have hdiff : ‖z‖ - t < η := by
      have htri : ‖z‖ - ‖x‖ ≤ ‖z - x‖ := norm_sub_norm_le z x
      have hzx : ‖z - x‖ < η := by rwa [← dist_eq_norm, dist_comm]
      linarith
    set denom : ℝ := ‖z‖ - ‖q‖
    have hdenom : δ < denom := by dsimp [denom]; linarith
    have hdenom_pos : 0 < denom := hδ.trans hdenom
    set lam : ℝ := (‖z‖ - t) / denom
    have hlam0 : 0 ≤ lam := div_nonneg (by linarith) hdenom_pos.le
    have hlam1 : lam ≤ 1 := (div_le_one hdenom_pos).mpr (by dsimp [denom]; linarith)
    have hlam_le : lam ≤ η / δ := (div_le_div_of_nonneg_right hdiff.le hdenom_pos.le).trans
      (div_le_div_of_nonneg_left hη.le hδ hdenom.le)
    set w : E := (1 - lam) • z + lam • q
    have hwB : w ∈ B := hB_conv hz hq (by linarith) hlam0 (by ring)
    have hwBall : w ∈ Metric.closedBall (0 : E) t := by
      rw [Metric.mem_closedBall, dist_zero_right]
      calc ‖w‖ ≤ ‖(1 - lam) • z‖ + ‖lam • q‖ := norm_add_le _ _
        _ = (1 - lam) * ‖z‖ + lam * ‖q‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith),
              Real.norm_of_nonneg hlam0]
        _ = t := by
            have hdn : ‖z‖ - ‖q‖ ≠ 0 := by dsimp [denom] at hdenom_pos; exact hdenom_pos.ne'
            dsimp [lam, denom]; field_simp [hdn]; ring
    have hqR : ‖q‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hB_bdd hq
    have hR0 : 0 ≤ 2 * R := by linarith [norm_nonneg q]
    have hdiam : ‖z - q‖ ≤ 2 * R := by
      have hzR : ‖z‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hB_bdd hz
      linarith [norm_sub_le z q]
    have hzw : dist z w ≤ 2 * R * lam := by
      rw [dist_eq_norm, show z - w = lam • (z - q) by dsimp [w]; module,
        norm_smul, Real.norm_of_nonneg hlam0, mul_comm]
      exact mul_le_mul_of_nonneg_right hdiam hlam0
    refine ⟨w, ⟨hwB, hwBall⟩, ?_⟩
    calc dist x w ≤ dist x z + dist z w := dist_triangle x z w
      _ ≤ η + 2 * R * lam := add_le_add hxz.le hzw
      _ ≤ η + 2 * R * (η / δ) := add_le_add_right (mul_le_mul_of_nonneg_left hlam_le hR0) η
      _ = η * (1 + 2 * R / δ) := by ring

private lemma tendsto_hausdorffDist_inter_closedBall {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {Aseq : ℕ → Set E} {A₀ : Set E} {t R : ℝ} (hR : 0 < R)
    (hAseq_ne : ∀ j, (Aseq j).Nonempty) (hAseq_conv : ∀ j, Convex ℝ (Aseq j))
    (hAseq_bdd : ∀ j, Aseq j ⊆ Metric.closedBall (0 : E) R)
    (hA₀_ne : A₀.Nonempty) (hA₀_conv : Convex ℝ A₀)
    (hA₀_bdd : A₀ ⊆ Metric.closedBall (0 : E) R)
    (hlim : Tendsto (fun j ↦ hausdorffDist (Aseq j) A₀) atTop (nhds 0))
    {p : E} (hp : p ∈ A₀) (hp_lt : ‖p‖ < t) :
    Tendsto (fun j ↦ hausdorffDist (Aseq j ∩ Metric.closedBall (0 : E) t)
        (A₀ ∩ Metric.closedBall (0 : E) t)) atTop (nhds 0) := by
  set B : Set E := Metric.closedBall (0 : E) t
  set δ₀ : ℝ := t - ‖p‖
  have hδ₀ : 0 < δ₀ := sub_pos.mpr hp_lt
  rw [Metric.tendsto_nhds]
  intro ε hε
  set Cfac : ℝ := 1 + 2 * R / (δ₀ / 2)
  have hCfac : 0 < Cfac := by positivity
  set η : ℝ := min (ε / (2 * Cfac)) (δ₀ / 2)
  have hη : 0 < η := lt_min (div_pos hε (by positivity)) (half_pos hδ₀)
  filter_upwards [(Metric.tendsto_nhds.mp hlim) η hη] with j hj
  have hj_lt : hausdorffDist (Aseq j) A₀ < η := by
    simpa [Real.dist_eq, abs_of_nonneg hausdorffDist_nonneg] using hj
  have hfin : hausdorffEDist (Aseq j) A₀ ≠ ⊤ :=
    hausdorffEDist_ne_top_of_nonempty_of_bounded (hAseq_ne j) hA₀_ne
      (isBounded_closedBall.subset (hAseq_bdd j)) (isBounded_closedBall.subset hA₀_bdd)
  have hstep : η * Cfac ≤ ε / 2 :=
    (mul_le_mul_of_nonneg_right (min_le_left _ _) hCfac.le).trans_eq (by field_simp [hCfac.ne'])
  have hdist_le : hausdorffDist (Aseq j ∩ B) (A₀ ∩ B) ≤ ε / 2 := by
    refine hausdorffDist_le_of_mem_dist (half_pos hε).le ?_ ?_
    · intro x ⟨hxA, hxB⟩
      obtain ⟨y', hy'A, hxy'⟩ := exists_dist_lt_of_hausdorffDist_lt hxA hj_lt hfin
      have hp_lt' : ‖p‖ < t - δ₀ / 2 := by dsimp [δ₀]; linarith
      obtain ⟨w, hw, hxw⟩ := exists_mem_inter_closedBall_dist_le (half_pos hδ₀) hη
        hA₀_conv hA₀_bdd hp hp_lt' hy'A hxB hxy'
      exact ⟨w, hw, hxw.trans hstep⟩
    · intro y ⟨hyA, hyB⟩
      obtain ⟨pj, hpjA, hpj_dist⟩ := exists_dist_lt_of_hausdorffDist_lt' hp hj_lt hfin
      have hpj_lt : ‖pj‖ < t - δ₀ / 2 := by
        have htri : ‖pj‖ - ‖p‖ ≤ ‖pj - p‖ := norm_sub_norm_le pj p
        have hdist : ‖pj - p‖ < η := by rwa [← dist_eq_norm]
        have hη_le : η ≤ δ₀ / 2 := min_le_right _ _
        dsimp [δ₀]; linarith
      obtain ⟨x', hx'A, hyx'⟩ := exists_dist_lt_of_hausdorffDist_lt' hyA hj_lt hfin
      obtain ⟨w, hw, hyw⟩ := exists_mem_inter_closedBall_dist_le (half_pos hδ₀) hη
        (hAseq_conv j) (hAseq_bdd j) hpjA hpj_lt hx'A hyB (by rwa [dist_comm])
      exact ⟨w, hw, hyw.trans hstep⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hausdorffDist_nonneg]; linarith

private lemma exists_mem_inter_halfspace_dist_le_cd {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {B : Set E} {v : E} {t R δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η)
    (hB_conv : Convex ℝ B) (hB_bdd : B ⊆ Metric.closedBall (0 : E) R)
    {q z x : E} (hq : q ∈ B) (hq_lt : ⟪q, v⟫ < t - δ)
    (hz : z ∈ B) (hxH : ⟪x, v⟫ ≤ t) (hxz : dist x z < η) :
    ∃ w ∈ B ∩ {y : E | ⟪y, v⟫ ≤ t}, dist x w ≤ η * (1 + 2 * ‖v‖ * R / δ) := by
  by_cases hzH : ⟪z, v⟫ ≤ t
  · refine ⟨z, ⟨hz, hzH⟩, hxz.le.trans ?_⟩
    have hqR : ‖q‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hB_bdd hq
    have hR_nonneg : 0 ≤ R := (norm_nonneg q).trans hqR
    have hnn : 0 ≤ 2 * ‖v‖ * R / δ := by positivity
    nlinarith
  · push Not at hzH
    have hdiff : ⟪z, v⟫ - t ≤ η * ‖v‖ := by
      have h1 : ⟪z - x, v⟫ ≤ ‖z - x‖ * ‖v‖ := (le_abs_self _).trans (abs_real_inner_le_norm _ _)
      have h2 : ‖z - x‖ < η := by rwa [← dist_eq_norm, dist_comm]
      rw [inner_sub_left] at h1
      have h3 : ⟪z, v⟫ - ⟪x, v⟫ ≤ η * ‖v‖ :=
        h1.trans (mul_le_mul_of_nonneg_right h2.le (norm_nonneg v))
      linarith
    set denom : ℝ := ⟪z, v⟫ - ⟪q, v⟫
    have hdenom : δ < denom := by dsimp [denom]; linarith
    have hdenom_pos : 0 < denom := hδ.trans hdenom
    set lam : ℝ := (⟪z, v⟫ - t) / denom
    have hlam0 : 0 ≤ lam := div_nonneg (by linarith) hdenom_pos.le
    have hlam1 : lam ≤ 1 := (div_le_one hdenom_pos).mpr (by dsimp [denom]; linarith)
    have hlam_le : lam ≤ η * ‖v‖ / δ := (div_le_div_of_nonneg_right hdiff hdenom_pos.le).trans
      (div_le_div_of_nonneg_left (mul_nonneg hη.le (norm_nonneg v)) hδ hdenom.le)
    set w : E := (1 - lam) • z + lam • q
    have hwB : w ∈ B := hB_conv hz hq (by linarith) hlam0 (by ring)
    have hwH : ⟪w, v⟫ ≤ t := by
      dsimp [w]; rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
      have hval : (1 - lam) * ⟪z, v⟫ + lam * ⟪q, v⟫ = t := by
        have hdn : ⟪z, v⟫ - ⟪q, v⟫ ≠ 0 := by dsimp [denom] at hdenom_pos; exact hdenom_pos.ne'
        dsimp [lam, denom]; field_simp [hdn]; ring
      linarith
    have hqR : ‖q‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hB_bdd hq
    have hR0 : 0 ≤ 2 * R := by linarith [norm_nonneg q]
    have hdiam : ‖z - q‖ ≤ 2 * R := by
      have hzR : ‖z‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hB_bdd hz
      linarith [norm_sub_le z q]
    have hzw : dist z w ≤ 2 * R * lam := by
      rw [dist_eq_norm, show z - w = lam • (z - q) by dsimp [w]; module,
        norm_smul, Real.norm_of_nonneg hlam0, mul_comm]
      exact mul_le_mul_of_nonneg_right hdiam hlam0
    refine ⟨w, ⟨hwB, hwH⟩, ?_⟩
    calc dist x w ≤ dist x z + dist z w := dist_triangle x z w
      _ ≤ η + 2 * R * lam := add_le_add hxz.le hzw
      _ ≤ η + 2 * R * (η * ‖v‖ / δ) := add_le_add_right (mul_le_mul_of_nonneg_left hlam_le hR0) η
      _ = η * (1 + 2 * ‖v‖ * R / δ) := by ring

private lemma tendsto_hausdorffDist_inter_halfspace_cd {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {Aseq : ℕ → Set E} {A₀ : Set E} {v : E} {t R : ℝ} (hR : 0 < R)
    (hAseq_ne : ∀ j, (Aseq j).Nonempty) (hAseq_conv : ∀ j, Convex ℝ (Aseq j))
    (hAseq_bdd : ∀ j, Aseq j ⊆ Metric.closedBall (0 : E) R)
    (hA₀_ne : A₀.Nonempty) (hA₀_conv : Convex ℝ A₀)
    (hA₀_bdd : A₀ ⊆ Metric.closedBall (0 : E) R)
    (hlim : Tendsto (fun j ↦ hausdorffDist (Aseq j) A₀) atTop (nhds 0))
    {p : E} (hp : p ∈ A₀) (hp_lt : ⟪p, v⟫ < t) :
    Tendsto (fun j ↦ hausdorffDist (Aseq j ∩ {y : E | ⟪y, v⟫ ≤ t})
        (A₀ ∩ {y : E | ⟪y, v⟫ ≤ t})) atTop (nhds 0) := by
  set H : Set E := {y : E | ⟪y, v⟫ ≤ t}
  set δ₀ : ℝ := t - ⟪p, v⟫
  have hδ₀ : 0 < δ₀ := sub_pos.mpr hp_lt
  rw [Metric.tendsto_nhds]
  intro ε hε
  set Cfac : ℝ := 1 + 2 * ‖v‖ * R / (δ₀ / 2)
  have hCfac : 0 < Cfac := by positivity
  set η : ℝ := min (ε / (2 * Cfac)) (δ₀ / (2 * (‖v‖ + 1)))
  have hη : 0 < η := lt_min (div_pos hε (by positivity)) (div_pos hδ₀ (by positivity))
  filter_upwards [(Metric.tendsto_nhds.mp hlim) η hη] with j hj
  have hj_lt : hausdorffDist (Aseq j) A₀ < η := by
    simpa [Real.dist_eq, abs_of_nonneg hausdorffDist_nonneg] using hj
  have hfin : hausdorffEDist (Aseq j) A₀ ≠ ⊤ :=
    hausdorffEDist_ne_top_of_nonempty_of_bounded (hAseq_ne j) hA₀_ne
      (isBounded_closedBall.subset (hAseq_bdd j)) (isBounded_closedBall.subset hA₀_bdd)
  have hηv : η * ‖v‖ < δ₀ / 2 := by
    have hv1 : 0 < ‖v‖ + 1 := by positivity
    have hmul : η * (‖v‖ + 1) ≤ δ₀ / 2 :=
      (mul_le_mul_of_nonneg_right (min_le_right _ _) hv1.le).trans_eq (by field_simp [hv1.ne'])
    nlinarith
  have hstep : η * Cfac ≤ ε / 2 :=
    (mul_le_mul_of_nonneg_right (min_le_left _ _) hCfac.le).trans_eq (by field_simp [hCfac.ne'])
  have hdist_le : hausdorffDist (Aseq j ∩ H) (A₀ ∩ H) ≤ ε / 2 := by
    refine hausdorffDist_le_of_mem_dist (half_pos hε).le ?_ ?_
    · intro x ⟨hxA, hxH⟩
      obtain ⟨y', hy'A, hxy'⟩ := exists_dist_lt_of_hausdorffDist_lt hxA hj_lt hfin
      have hp_lt' : ⟪p, v⟫ < t - δ₀ / 2 := by dsimp [δ₀]; linarith
      obtain ⟨w, hw, hxw⟩ := exists_mem_inter_halfspace_dist_le_cd (half_pos hδ₀) hη
        hA₀_conv hA₀_bdd hp hp_lt' hy'A hxH hxy'
      exact ⟨w, hw, hxw.trans hstep⟩
    · intro y ⟨hyA, hyH⟩
      obtain ⟨pj, hpjA, hpj_dist⟩ := exists_dist_lt_of_hausdorffDist_lt' hp hj_lt hfin
      have hpj_lt : ⟪pj, v⟫ < t - δ₀ / 2 := by
        have h1 : ⟪pj - p, v⟫ ≤ ‖pj - p‖ * ‖v‖ :=
          (le_abs_self _).trans (abs_real_inner_le_norm _ _)
        rw [inner_sub_left, ← dist_eq_norm] at h1
        have h2 : ⟪pj, v⟫ - ⟪p, v⟫ ≤ η * ‖v‖ :=
          h1.trans (mul_le_mul_of_nonneg_right hpj_dist.le (norm_nonneg v))
        dsimp [δ₀] at hηv ⊢; linarith
      obtain ⟨x', hx'A, hyx'⟩ := exists_dist_lt_of_hausdorffDist_lt' hyA hj_lt hfin
      obtain ⟨w, hw, hyw⟩ := exists_mem_inter_halfspace_dist_le_cd (half_pos hδ₀) hη
        (hAseq_conv j) (hAseq_bdd j) hpjA hpj_lt hx'A hyH (by rwa [dist_comm])
      exact ⟨w, hw, hyw.trans hstep⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hausdorffDist_nonneg]; linarith

/-! ### Section 1: Halfspace representation over $\Omega_{C^\circ}$ -/

section HalfspaceRepresentation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Every $C$-pseudo-cone `K` with salient cone `C` equals the intersection of `C` with all its
supporting halfspaces over `omegaDualCone C`. -/
theorem eq_inter_omegaDualCone_pseudoSupportHalfspace {C : ProperCone ℝ E}
    (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient) {K : Set E}
    (hK : IsCPseudoCone C K) :
    K = (C : Set E) ∩ ⋂ u ∈ omegaDualCone C, pseudoSupportHalfspace K u.val := by
  refine subset_antisymm ?_ ?_
  · exact subset_coneTrunc hK.subset fun _ hu ↦ interior_subset hu
  · intro z hz
    rcases hz with ⟨hzC, hz_half⟩
    by_contra hzK
    obtain ⟨f, β, hKf, hβz⟩ := geometric_hahn_banach_closed_point hK.convex hK.isClosed hzK
    let u : E := (InnerProductSpace.toDual ℝ E).symm f
    have huK : ∀ y ∈ K, ⟪u, y⟫ < β := fun y hy ↦ by simpa [u] using hKf y hy
    have huz : β < ⟪u, z⟫ := by simpa [u] using hβz
    have huP : u ∈ polarCone C := by
      rw [mem_polarCone]
      intro c hc
      obtain ⟨y₀, hy₀⟩ := hK.nonempty
      have hle : ∀ t : ℝ, 0 ≤ t → ⟪u, y₀⟫ + t * ⟪u, c⟫ ≤ β := fun t ht ↦ by
        have hmem := hK.add_mem_of_mem_cone hy₀ (C.smul_mem hc ht)
        have h1 := huK (y₀ + t • c) hmem
        rw [inner_add_right, real_inner_smul_right] at h1
        exact h1.le
      by_contra hpos
      push Not at hpos
      set t : ℝ := (β - ⟪u, y₀⟫ + 1) / ⟪u, c⟫
      have ht0 : 0 ≤ t := by
        rcases le_or_gt (β - ⟪u, y₀⟫ + 1) 0 with hnum | hnum
        · exfalso
          have := hle 0 le_rfl
          linarith
        · exact div_nonneg hnum.le hpos.le
      have ht_val := hle t ht0
      have hmul : t * ⟪u, c⟫ = β - ⟪u, y₀⟫ + 1 := by
        dsimp [t]; field_simp [hpos.ne']
      linarith
    have hsup_u : pseudoSupportFun K u ≤ β :=
      (pseudoSupportFun_le_iff hK.nonempty hK.subset huP).mpr fun y hy ↦ (huK y hy).le
    obtain ⟨u₀, hu₀⟩ := interior_polarCone_nonempty_of_salient hsal
    have hgap : 0 < ⟪z, u⟫ - pseudoSupportFun K u := by
      rw [real_inner_comm]
      linarith
    set denom : ℝ := |⟪z, u₀⟫| + absPseudoSupportFun K u₀ + 1
    have hdenom : 0 < denom := by
      have := absPseudoSupportFun_pos hK hu₀
      positivity
    set ε : ℝ := (⟪z, u⟫ - pseudoSupportFun K u) / (2 * denom)
    have hε : 0 < ε := div_pos hgap (by positivity)
    set v : E := u + ε • u₀
    have hv_int : v ∈ interior (polarCone C : Set E) := by
      rw [interior_polarCone_iff]
      intro y hy hy0
      have h1 : ⟪u, y⟫ ≤ 0 := mem_polarCone.mp huP y hy
      have h2 : ⟪u₀, y⟫ < 0 := (interior_polarCone_iff C u₀).mp hu₀ y hy hy0
      rw [inner_add_left, real_inner_smul_left]
      nlinarith
    have hv0 : v ≠ 0 := by
      intro h0
      obtain ⟨y₀, hy₀⟩ := hK.nonempty
      have hlt := (interior_polarCone_iff C v).mp hv_int y₀ (hK.subset hy₀)
        fun hy ↦ hK.zero_notMem (hy ▸ hy₀)
      simp [h0] at hlt
    have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv0
    let w : Metric.sphere (0 : E) 1 := ⟨‖v‖⁻¹ • v, by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hvn.le),
        inv_mul_cancel₀ hvn.ne']⟩
    have hw_om : w ∈ omegaDualCone C :=
      smul_mem_interior_cone_cd (inv_pos.mpr hvn) hv_int
    have hzw_le : ⟪z, w.val⟫ ≤ pseudoSupportFun K w.val := by
      have hmem := Set.mem_iInter.mp hz_half w
      exact Set.mem_iInter.mp hmem hw_om
    have hzv_le : ⟪z, v⟫ ≤ pseudoSupportFun K v := by
      change ⟪z, ‖v‖⁻¹ • v⟫ ≤ pseudoSupportFun K (‖v‖⁻¹ • v) at hzw_le
      rw [real_inner_smul_right, pseudoSupportFun_smul_right K (inv_pos.mpr hvn)] at hzw_le
      have hmul := mul_le_mul_of_nonneg_left hzw_le hvn.le
      rwa [← mul_assoc, mul_inv_cancel₀ hvn.ne', one_mul,
        ← mul_assoc, mul_inv_cancel₀ hvn.ne', one_mul] at hmul
    have hu₀P : u₀ ∈ polarCone C := interior_subset hu₀
    have hsup_v : pseudoSupportFun K v ≤ pseudoSupportFun K u + ε * pseudoSupportFun K u₀ := by
      calc pseudoSupportFun K (u + ε • u₀)
          ≤ pseudoSupportFun K u + pseudoSupportFun K (ε • u₀) :=
            pseudoSupportFun_add_le hK.nonempty hK.subset huP ((polarCone C).smul_mem hu₀P hε.le)
        _ = pseudoSupportFun K u + ε * pseudoSupportFun K u₀ := by
            rw [pseudoSupportFun_smul_right K hε u₀]
    rw [inner_add_right, real_inner_smul_right] at hzv_le
    have hineq : ⟪z, u⟫ - pseudoSupportFun K u ≤ ε * (pseudoSupportFun K u₀ - ⟪z, u₀⟫) := by
      linarith
    have hbound : pseudoSupportFun K u₀ - ⟪z, u₀⟫ < denom := by
      have h1 : -⟪z, u₀⟫ ≤ |⟪z, u₀⟫| := neg_le_abs _
      have h2 : pseudoSupportFun K u₀ ≤ 0 := pseudoSupportFun_nonpos hK.subset hu₀P
      have h3 : 0 < absPseudoSupportFun K u₀ := absPseudoSupportFun_pos hK hu₀
      dsimp [denom]
      linarith
    have hε_bound : ε * (pseudoSupportFun K u₀ - ⟪z, u₀⟫) ≤ ε * denom :=
      mul_le_mul_of_nonneg_left hbound.le hε.le
    have hε_denom : ε * denom = (⟪z, u⟫ - pseudoSupportFun K u) / 2 := by
      dsimp [ε]; field_simp [hdenom.ne']
    linarith

/-- Every $C$-pseudo-cone `K` with salient cone `C` is $C$-determined by `omegaDualCone C`. -/
theorem isCDetermined_omegaDualCone {C : ProperCone ℝ E}
    (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient) {K : Set E}
    (hK : IsCPseudoCone C K) : IsCDetermined C (omegaDualCone C) K :=
  ⟨hK, eq_inter_omegaDualCone_pseudoSupportHalfspace hsal hK⟩

/-! ### Section 2: Radial–copolar support identity -/

/-- For any $C$-pseudo-cone `K` and `u ∈ omegaDualCone C`,
`pseudoRadialFun (copolar K) u.1 = (absPseudoSupportFun K u.1)⁻¹`. -/
theorem pseudoRadialFun_copolar_eq_inv_absPseudoSupportFun {C : ProperCone ℝ E} {K : Set E}
    (hK : IsCPseudoCone C K) {u : Metric.sphere (0 : E) 1} (hu : u ∈ omegaDualCone C) :
    pseudoRadialFun (copolar K) u.val = (absPseudoSupportFun K u.val)⁻¹ := by
  have hpos : 0 < absPseudoSupportFun K u.val := absPseudoSupportFun_pos hK hu
  have huP : u.val ∈ polarCone C := interior_subset hu
  have hset : {r : ℝ | 0 < r ∧ r • u.val ∈ copolar K} =
      Set.Ici (absPseudoSupportFun K u.val)⁻¹ := by
    ext r
    simp only [mem_ofPred_eq, mem_copolar, Set.mem_Ici]
    constructor
    · rintro ⟨hr, hr_cop⟩
      have h1 : r * pseudoSupportFun K u.val ≤ -1 := by
        have hle : pseudoSupportFun K u.val ≤ (-1) / r :=
          (pseudoSupportFun_le_iff hK.nonempty hK.subset huP).mpr fun y hy ↦ by
            have hy_in := hr_cop y hy
            rw [real_inner_smul_left] at hy_in
            exact (le_div_iff₀' hr).mpr hy_in
        rwa [le_div_iff₀' hr] at hle
      have h2 : 1 ≤ r * absPseudoSupportFun K u.val := by
        rw [absPseudoSupportFun_def]; linarith
      exact (inv_le_iff_one_le_mul₀ hpos).mpr h2
    · intro hr
      have hr_pos : 0 < r := (inv_pos.mpr hpos).trans_le hr
      refine ⟨hr_pos, fun y hy ↦ ?_⟩
      rw [real_inner_smul_left]
      have h1 : ⟪u.val, y⟫ ≤ -absPseudoSupportFun K u.val := by
        rw [absPseudoSupportFun_def, neg_neg]
        exact inner_le_pseudoSupportFun hK.subset huP hy
      have h2 : 1 ≤ r * absPseudoSupportFun K u.val := (inv_le_iff_one_le_mul₀ hpos).mp hr
      nlinarith
  rw [pseudoRadialFun_def, hset, csInf_Ici]

/-- For salient `C`, a $C$-pseudo-cone `K`, and `v ∈ omegaCone C`,
`pseudoRadialFun K v.1 = (absPseudoSupportFun (copolar K) v.1)⁻¹`. -/
theorem pseudoRadialFun_eq_inv_absPseudoSupportFun_copolar {C : ProperCone ℝ E}
    (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient) {K : Set E}
    (hK : IsCPseudoCone C K) {v : Metric.sphere (0 : E) 1} (hv : v ∈ omegaCone C) :
    pseudoRadialFun K v.val = (absPseudoSupportFun (copolar K) v.val)⁻¹ := by
  have hKcop : IsCPseudoCone (polarCone C) (copolar K) := isCPseudoCone_copolar hsal hK
  have hv_dual : v ∈ omegaDualCone (polarCone C) := by
    rw [mem_omegaDualCone, polarCone_polarCone]; exact hv
  have h := pseudoRadialFun_copolar_eq_inv_absPseudoSupportFun hKcop hv_dual
  rwa [copolar_copolar hsal hK] at h

/-- For salient `C`, a $C$-pseudo-cone `K`, and `v ∈ omegaCone C`,
`absPseudoSupportFun (copolar K) v.1 = (pseudoRadialFun K v.1)⁻¹`. -/
theorem absPseudoSupportFun_copolar_eq_inv_pseudoRadialFun {C : ProperCone ℝ E}
    (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient) {K : Set E}
    (hK : IsCPseudoCone C K) {v : Metric.sphere (0 : E) 1} (hv : v ∈ omegaCone C) :
    absPseudoSupportFun (copolar K) v.val = (pseudoRadialFun K v.val)⁻¹ := by
  have h := pseudoRadialFun_eq_inv_absPseudoSupportFun_copolar hsal hK hv
  rw [h, inv_inv]

end HalfspaceRepresentation

/-! ### Section 3: Crucial pairs and normal duality -/

section CrucialPairs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A pair `(y, w)` is a **crucial pair** of `K` if `y ∈ frontier K`, `⟪z - y, w⟫ ≤ 0` for all
`z ∈ K`, and `⟪y, w⟫ = -1`. -/
@[expose] def IsCrucialPair (K : Set E) (y w : E) : Prop :=
  y ∈ frontier K ∧ (∀ z ∈ K, ⟪z - y, w⟫ ≤ 0) ∧ ⟪y, w⟫ = -1

/-- Definitional unfolding of `Convex.IsCrucialPair`. -/
theorem isCrucialPair_def (K : Set E) (y w : E) :
    IsCrucialPair K y w = (y ∈ frontier K ∧ (∀ z ∈ K, ⟪z - y, w⟫ ≤ 0) ∧ ⟪y, w⟫ = -1) := rfl

/-- Characterization of `Convex.IsCrucialPair`. -/
theorem isCrucialPair_iff {K : Set E} {y w : E} :
    IsCrucialPair K y w ↔ y ∈ frontier K ∧ (∀ z ∈ K, ⟪z - y, w⟫ ≤ 0) ∧ ⟪y, w⟫ = -1 := Iff.rfl

/-- The first component of a crucial pair of `K` belongs to `frontier K`. -/
theorem IsCrucialPair.mem_frontier {K : Set E} {y w : E} (h : IsCrucialPair K y w) :
    y ∈ frontier K := h.1

/-- The second component of a crucial pair satisfies `⟪z - y, w⟫ ≤ 0` for all `z ∈ K`. -/
theorem IsCrucialPair.inner_sub_le {K : Set E} {y w : E} (h : IsCrucialPair K y w) {z : E}
    (hz : z ∈ K) : ⟪z - y, w⟫ ≤ 0 := h.2.1 z hz

/-- A crucial pair satisfies `⟪y, w⟫ = -1`. -/
theorem IsCrucialPair.inner_eq_neg_one {K : Set E} {y w : E} (h : IsCrucialPair K y w) :
    ⟪y, w⟫ = -1 := h.2.2

/-- The second component of a crucial pair is nonzero. -/
theorem IsCrucialPair.ne_zero_right {K : Set E} {y w : E} (h : IsCrucialPair K y w) : w ≠ 0 := by
  intro hw0
  have h1 := h.inner_eq_neg_one
  simp [hw0] at h1

/-- Normalizing the second component of a crucial pair gives an outer unit normal at `y`. -/
theorem IsCrucialPair.isPseudoOuterNormal {K : Set E} {y w : E} (h : IsCrucialPair K y w) :
    IsPseudoOuterNormal K y (‖w‖⁻¹ • w) := by
  have hw0 : w ≠ 0 := h.ne_zero_right
  have hwn : 0 < ‖w‖ := norm_pos_iff.mpr hw0
  refine ⟨h.mem_frontier, ?_, fun z hz ↦ ?_⟩
  · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hwn.le), inv_mul_cancel₀ hwn.ne']
  · rw [real_inner_smul_right]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hwn.le) (h.inner_sub_le hz)

private lemma isCrucialPair_copolar_mp {C : ProperCone ℝ E}
    {K : Set E} (hK : IsCPseudoCone C K) {y w : E} (h : IsCrucialPair K y w) :
    IsCrucialPair (copolar K) w y := by
  have hyK : y ∈ K := hK.isClosed.frontier_subset h.mem_frontier
  have hw_cop : w ∈ copolar K := mem_copolar.mpr fun z hz ↦ by
    have h1 := h.inner_sub_le hz
    rw [inner_sub_left, h.inner_eq_neg_one] at h1
    rw [real_inner_comm]
    linarith
  have hw_not_int : w ∉ interior (copolar K) := fun hw_int ↦ by
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hw_int)
    have hy0 : y ≠ 0 := fun h0 ↦ hK.zero_notMem (h0 ▸ hyK)
    have hyn : 0 < ‖y‖ := norm_pos_iff.mpr hy0
    have hpert : w + (r / (2 * ‖y‖)) • y ∈ copolar K := interior_subset <| hball <| by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (by positivity), div_mul_eq_mul_div, mul_div_mul_right _ _ hyn.ne']
      exact half_lt_self hr
    have hle := mem_copolar.mp hpert y hyK
    rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, real_inner_comm,
      h.inner_eq_neg_one] at hle
    have hpos : 0 < r / (2 * ‖y‖) * ‖y‖ ^ 2 := by positivity
    linarith
  have hwy : ⟪w, y⟫ = -1 := by rw [real_inner_comm, h.inner_eq_neg_one]
  refine ⟨⟨subset_closure hw_cop, hw_not_int⟩, fun x hx ↦ ?_, hwy⟩
  have hle : ⟪x, y⟫ ≤ -1 := mem_copolar.mp hx y hyK
  rw [inner_sub_left, hwy]
  linarith

/-- For salient `C` and a $C$-pseudo-cone `K`, `(w, y)` is a crucial pair of `copolar K` iff
`(y, w)` is a crucial pair of `K`. -/
theorem isCrucialPair_copolar_iff [FiniteDimensional ℝ E] {C : ProperCone ℝ E}
    (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient)
    {K : Set E} (hK : IsCPseudoCone C K) {y w : E} :
    IsCrucialPair (copolar K) w y ↔ IsCrucialPair K y w := by
  constructor
  · intro h
    have hKcop : IsCPseudoCone (polarCone C) (copolar K) := isCPseudoCone_copolar hsal hK
    have h' := isCrucialPair_copolar_mp hKcop h
    rwa [copolar_copolar hsal hK] at h'
  · exact isCrucialPair_copolar_mp hK

/-- For salient `C`, a $C$-pseudo-cone `K`, `v ∈ omegaCone C`, and `u ∈ omegaDualCone C`, `u.1` is
an outer unit normal of `K` at `pseudoRadialMap K v` iff `v.1` is an outer unit normal of
`copolar K` at `pseudoRadialMap (copolar K) u`. -/
theorem isPseudoOuterNormal_pseudoRadialMap_iff_copolar [FiniteDimensional ℝ E]
    {C : ProperCone ℝ E} (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient)
    {K : Set E} (hK : IsCPseudoCone C K) {v : Metric.sphere (0 : E) 1} (hv : v ∈ omegaCone C)
    {u : Metric.sphere (0 : E) 1} (hu : u ∈ omegaDualCone C) :
    IsPseudoOuterNormal K (pseudoRadialMap K v) u.val ↔
      IsPseudoOuterNormal (copolar K) (pseudoRadialMap (copolar K) u) v.val := by
  have hKcop : IsCPseudoCone (polarCone C) (copolar K) := isCPseudoCone_copolar hsal hK
  have hu_dom : u ∈ omegaCone (polarCone C) := hu
  have h1 : IsPseudoOuterNormal K (pseudoRadialMap K v) u.val ↔
      (pseudoRadialFun K v.val)⁻¹ * absPseudoSupportFun K u.val = |⟪v.val, u.val⟫| := by
    rw [pseudoRadialMap_def]
    exact (inv_pseudoRadialFun_mul_absPseudoSupportFun_eq_iff hK hv
      (subset_closure hu)).symm
  have h2 : IsPseudoOuterNormal (copolar K) (pseudoRadialMap (copolar K) u) v.val ↔
      (pseudoRadialFun (copolar K) u.val)⁻¹ * absPseudoSupportFun (copolar K) v.val =
        |⟪u.val, v.val⟫| := by
    rw [pseudoRadialMap_def]
    exact (inv_pseudoRadialFun_mul_absPseudoSupportFun_eq_iff hKcop hu_dom
      (subset_closure (by simpa [mem_omegaDualCone, polarCone_polarCone] using hv))).symm
  rw [h1, h2, pseudoRadialFun_copolar_eq_inv_absPseudoSupportFun hK hu,
    absPseudoSupportFun_copolar_eq_inv_pseudoRadialFun hsal hK hv, inv_inv,
    mul_comm, real_inner_comm u.val v.val]

end CrucialPairs

/-! ### Section 4: Ball-cap convergence, uniform convergence, and copolar continuity -/

section ConvergenceDuality

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- $C$-pseudo-cone convergence is equivalent to Hausdorff convergence on closed balls
`Metric.closedBall 0 t` for all sufficiently large radii `t`. -/
theorem tendstoPseudoCone_iff_tendsto_closedBall {C : ProperCone ℝ E} {v : E}
    (hv : -v ∈ interior (polarCone C : Set E)) {Kseq : ℕ → Set E} {K₀ : Set E}
    (hKseq : ∀ j, IsCPseudoCone C (Kseq j)) (hK₀ : IsCPseudoCone C K₀) :
    TendstoPseudoCone C v Kseq K₀ ↔
      ∃ t₀ > 0, (∀ j, (Kseq j ∩ Metric.closedBall (0 : E) t₀).Nonempty) ∧
        (K₀ ∩ Metric.closedBall (0 : E) t₀).Nonempty ∧
        ∀ t ≥ t₀, Tendsto
          (fun j ↦ hausdorffDist (Kseq j ∩ Metric.closedBall (0 : E) t)
            (K₀ ∩ Metric.closedBall (0 : E) t))
          atTop (𝓝 0) := by
  obtain ⟨c₁, hc₁, hc₁_bound⟩ := exists_pos_mul_norm_le_inner_of_neg_mem_interior_polarCone hv
  constructor
  · intro hlim
    obtain ⟨s₀, hs₀, hseq_cap, h₀_cap, hcap_lim⟩ := hlim
    obtain ⟨M₀, _, hM₀⟩ := (isCompact_coneCap hv s₀).isBounded.exists_pos_norm_le
    set t₀ : ℝ := M₀ + 1
    have ht₀ : 0 < t₀ := by positivity
    have hcap_sub_ball : coneCap C v s₀ ⊆ Metric.closedBall (0 : E) t₀ := fun y hy ↦ by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (hM₀ y hy).trans (by dsimp [t₀]; linarith)
    obtain ⟨p, hpK₀, hpCap⟩ := h₀_cap
    have hp_lt : ‖p‖ < t₀ := (hM₀ p hpCap).trans_lt (by dsimp [t₀]; linarith)
    refine ⟨t₀, ht₀, fun j ↦ (hseq_cap j).mono (Set.inter_subset_inter_right _ hcap_sub_ball),
      ⟨p, hpK₀, hcap_sub_ball hpCap⟩, fun t ht ↦ ?_⟩
    set S : ℝ := max s₀ (t * ‖v‖ + 1)
    have hS_ge : s₀ ≤ S := le_max_left _ _
    have hball_sub_cap : ∀ K : Set E, K ⊆ (C : Set E) →
        K ∩ Metric.closedBall (0 : E) t ⊆ K ∩ coneCap C v S := by
      intro K hKC y ⟨hyK, hyB⟩
      refine ⟨hyK, hKC hyK, ?_⟩
      rw [Metric.mem_closedBall, dist_zero_right] at hyB
      have hcs : ⟪y, v⟫ ≤ ‖y‖ * ‖v‖ := (le_abs_self _).trans (abs_real_inner_le_norm y v)
      have hmul : ‖y‖ * ‖v‖ ≤ t * ‖v‖ := mul_le_mul_of_nonneg_right hyB (norm_nonneg v)
      exact le_max_of_le_right (by linarith)
    have hrew : ∀ K : Set E, K ⊆ (C : Set E) →
        K ∩ Metric.closedBall (0 : E) t =
          (K ∩ coneCap C v S) ∩ Metric.closedBall (0 : E) t := fun K hKC ↦ by
      ext y
      exact ⟨fun hy ↦ ⟨hball_sub_cap K hKC hy, hy.2⟩, fun hy ↦ ⟨hy.1.1, hy.2⟩⟩
    obtain ⟨BS, hBS_pos, hBS⟩ := (isCompact_coneCap hv S).isBounded.exists_pos_norm_le
    have hball_S : ∀ A : Set E, A ⊆ coneCap C v S → A ⊆ Metric.closedBall (0 : E) BS :=
      fun A hA y hy ↦ by rw [Metric.mem_closedBall, dist_zero_right]; exact hBS y (hA hy)
    have hfun_eq : (fun j ↦ hausdorffDist (Kseq j ∩ Metric.closedBall (0 : E) t)
        (K₀ ∩ Metric.closedBall (0 : E) t)) =
      fun j ↦ hausdorffDist ((Kseq j ∩ coneCap C v S) ∩ Metric.closedBall (0 : E) t)
        ((K₀ ∩ coneCap C v S) ∩ Metric.closedBall (0 : E) t) := by
      ext j
      rw [hrew (Kseq j) (hKseq j).subset, hrew K₀ hK₀.subset]
    rw [hfun_eq]
    exact tendsto_hausdorffDist_inter_closedBall hBS_pos
      (fun j ↦ (hseq_cap j).mono (Set.inter_subset_inter_right _ (coneCap_mono C v hS_ge)))
      (fun j ↦ (hKseq j).convex.inter (convex_coneCap C v S))
      (fun j ↦ hball_S _ Set.inter_subset_right)
      ⟨p, hpK₀, coneCap_mono C v hS_ge hpCap⟩
      (hK₀.convex.inter (convex_coneCap C v S))
      (hball_S _ Set.inter_subset_right)
      (hcap_lim S hS_ge)
      ⟨hpK₀, coneCap_mono C v hS_ge hpCap⟩
      (lt_of_lt_of_le hp_lt ht)
  · rintro ⟨t₀, ht₀, hseq_ball, h₀_ball, hball_lim⟩
    set s₀ : ℝ := t₀ * ‖v‖ + 1
    have hs₀ : 0 < s₀ := by positivity
    have hsub0 : Metric.closedBall (0 : E) t₀ ∩ (C : Set E) ⊆ coneCap C v s₀ := by
      rintro y ⟨hyB, hyC⟩
      refine ⟨hyC, ?_⟩
      rw [Metric.mem_closedBall, dist_zero_right] at hyB
      have hcs : ⟪y, v⟫ ≤ ‖y‖ * ‖v‖ := (le_abs_self _).trans (abs_real_inner_le_norm y v)
      have hmul : ‖y‖ * ‖v‖ ≤ t₀ * ‖v‖ := mul_le_mul_of_nonneg_right hyB (norm_nonneg v)
      dsimp [s₀]; linarith
    obtain ⟨p, hpK₀, hpB⟩ := h₀_ball
    have hp_cap : p ∈ K₀ ∩ coneCap C v s₀ := ⟨hpK₀, hsub0 ⟨hpB, hK₀.subset hpK₀⟩⟩
    have hp_lt : ⟪p, v⟫ < s₀ := by
      rw [Metric.mem_closedBall, dist_zero_right] at hpB
      have hcs : ⟪p, v⟫ ≤ ‖p‖ * ‖v‖ := (le_abs_self _).trans (abs_real_inner_le_norm p v)
      have hmul : ‖p‖ * ‖v‖ ≤ t₀ * ‖v‖ := mul_le_mul_of_nonneg_right hpB (norm_nonneg v)
      dsimp [s₀]; linarith
    refine ⟨s₀, hs₀, fun j ↦ let ⟨qj, hqjK, hqjB⟩ := hseq_ball j
        ⟨qj, hqjK, hsub0 ⟨hqjB, (hKseq j).subset hqjK⟩⟩, ⟨p, hp_cap⟩, fun s hs ↦ ?_⟩
    set R : ℝ := max t₀ (s / c₁ + 1)
    have hR_ge : t₀ ≤ R := le_max_left _ _
    have hR_pos : 0 < R := ht₀.trans_le hR_ge
    have hcap_sub_ball : coneCap C v s ⊆ Metric.closedBall (0 : E) R := fun y ⟨hyC, hy_v⟩ ↦ by
      rw [Metric.mem_closedBall, dist_zero_right]
      have h1 : c₁ * ‖y‖ ≤ s := (hc₁_bound y hyC).trans hy_v
      have h2 : ‖y‖ ≤ s / c₁ := (le_div_iff₀' hc₁).mpr h1
      exact le_max_of_le_right (by linarith)
    have hrew : ∀ K : Set E, K ⊆ (C : Set E) →
        K ∩ coneCap C v s = (K ∩ Metric.closedBall (0 : E) R) ∩ {y : E | ⟪y, v⟫ ≤ s} := by
      intro K hKC
      ext y
      simp only [Set.mem_inter_iff, mem_coneCap, Set.mem_ofPred_eq]
      exact ⟨fun ⟨hyK, hyC, hy_v⟩ ↦ ⟨⟨hyK, hcap_sub_ball ⟨hyC, hy_v⟩⟩, hy_v⟩,
        fun ⟨⟨hyK, _⟩, hy_v⟩ ↦ ⟨hyK, hKC hyK, hy_v⟩⟩
    have hfun_eq : (fun j ↦ hausdorffDist (Kseq j ∩ coneCap C v s) (K₀ ∩ coneCap C v s)) =
      fun j ↦ hausdorffDist ((Kseq j ∩ Metric.closedBall (0 : E) R) ∩ {y : E | ⟪y, v⟫ ≤ s})
        ((K₀ ∩ Metric.closedBall (0 : E) R) ∩ {y : E | ⟪y, v⟫ ≤ s}) := by
      ext j
      rw [hrew (Kseq j) (hKseq j).subset, hrew K₀ hK₀.subset]
    rw [hfun_eq]
    exact tendsto_hausdorffDist_inter_halfspace_cd hR_pos
      (fun j ↦ (hseq_ball j).mono
        (Set.inter_subset_inter_right _ (Metric.closedBall_subset_closedBall hR_ge)))
      (fun j ↦ (hKseq j).convex.inter (convex_closedBall 0 R))
      (fun j ↦ Set.inter_subset_right)
      ⟨p, hpK₀, Metric.closedBall_subset_closedBall hR_ge hpB⟩
      (hK₀.convex.inter (convex_closedBall 0 R))
      Set.inter_subset_right
      (hball_lim R hR_ge)
      ⟨hpK₀, Metric.closedBall_subset_closedBall hR_ge hpB⟩
      (lt_of_lt_of_le hp_lt hs)

/-- If `Kseq` converges to `K₀` as $C$-pseudo-cones, then `absPseudoSupportFun (Kseq j)`
converges uniformly to `absPseudoSupportFun K₀` on every compact subset `ω ⊆ omegaDualCone C`. -/
theorem tendstoUniformlyOn_absPseudoSupportFun_of_tendstoPseudoCone {C : ProperCone ℝ E} {v : E}
    (hv : -v ∈ interior (polarCone C : Set E)) {Kseq : ℕ → Set E} {K₀ : Set E}
    (hKseq : ∀ j, IsCPseudoCone C (Kseq j)) (hK₀ : IsCPseudoCone C K₀)
    (hlim : TendstoPseudoCone C v Kseq K₀) {ω : Set (Metric.sphere (0 : E) 1)}
    (hω_cpt : IsCompact ω) (hω_sub : ω ⊆ omegaDualCone C) :
    TendstoUniformlyOn (fun j u ↦ absPseudoSupportFun (Kseq j) u.val)
      (fun u ↦ absPseudoSupportFun K₀ u.val) atTop ω := by
  rcases ω.eq_empty_or_nonempty with rfl | _
  · simp [Metric.tendstoUniformlyOn_iff]
  obtain ⟨t₀, ht₀, hcap_seq, hcap₀, hhd⟩ := hlim
  obtain ⟨R₀, _, hR₀_bound⟩ := (isCompact_coneCap hv t₀).isBounded.exists_pos_norm_le
  obtain ⟨a, ha, ha_bound⟩ :=
    exists_pos_mul_norm_le_neg_inner_of_isCompact_subset_omegaDualCone hω_cpt hω_sub
  set t₁ : ℝ := max (t₀ + 1) ((R₀ / a + 1) * ‖v‖)
  have ht₀_lt_t₁ : t₀ < t₁ := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hsupport_cap : ∀ {K : Set E}, IsCPseudoCone C K → (K ∩ coneCap C v t₀).Nonempty →
      ∀ u ∈ ω, ∃ y ∈ K ∩ coneCap C v t₁, ⟪u.val, y⟫ = pseudoSupportFun K u.val := by
    intro K hK ⟨q, hqK, hqCap⟩ u hu
    obtain ⟨y, hyK, hy_eq⟩ := exists_mem_inner_eq_pseudoSupportFun hK (hω_sub hu)
    have hlow : -R₀ ≤ pseudoSupportFun K u.val :=
      (by linarith [neg_norm_le_inner_sphere_cd u q, hR₀_bound q hqCap] : -R₀ ≤ ⟪u.val, q⟫).trans
        (inner_le_pseudoSupportFun hK.subset (interior_subset (hω_sub hu)) hqK)
    have hy_norm : ‖y‖ ≤ R₀ / a := by
      have h1 := ha_bound y (hK.subset hyK) u hu
      rw [real_inner_comm, hy_eq] at h1
      exact (le_div_iff₀' ha).mpr (by linarith)
    have hy_v : ⟪y, v⟫ ≤ t₁ := by
      have hcs : ⟪y, v⟫ ≤ ‖y‖ * ‖v‖ := (le_abs_self _).trans (abs_real_inner_le_norm y v)
      have h2 : (R₀ / a + 1) * ‖v‖ ≤ t₁ := le_max_right _ _
      nlinarith [norm_nonneg v]
    exact ⟨y, ⟨hyK, hK.subset hyK, hy_v⟩, hy_eq⟩
  have hsup_diff : ∀ j, ∀ u ∈ ω,
      |absPseudoSupportFun (Kseq j) u.val - absPseudoSupportFun K₀ u.val| ≤
        hausdorffDist (Kseq j ∩ coneCap C v t₁) (K₀ ∩ coneCap C v t₁) := by
    intro j u hu
    set A : Set E := Kseq j ∩ coneCap C v t₁
    set B : Set E := K₀ ∩ coneCap C v t₁
    have hbdd : Bornology.IsBounded (coneCap C v t₁) := (isCompact_coneCap hv t₁).isBounded
    have hfin : hausdorffEDist A B ≠ ⊤ := hausdorffEDist_ne_top_of_nonempty_of_bounded
      ((hcap_seq j).mono (Set.inter_subset_inter_right _ (coneCap_mono C v ht₀_lt_t₁.le)))
      (hcap₀.mono (Set.inter_subset_inter_right _ (coneCap_mono C v ht₀_lt_t₁.le)))
      (hbdd.subset Set.inter_subset_right) (hbdd.subset Set.inter_subset_right)
    rw [absPseudoSupportFun_def, absPseudoSupportFun_def, neg_sub_neg, abs_sub_comm,
      abs_sub_le_iff]
    constructor
    · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      obtain ⟨x, hxA, hx_eq⟩ := hsupport_cap (hKseq j) (hcap_seq j) u hu
      obtain ⟨y, hyB, hxy⟩ :=
        exists_dist_lt_of_hausdorffDist_lt hxA (lt_add_of_pos_right _ hε) hfin
      have hy_le := inner_le_pseudoSupportFun hK₀.subset (interior_subset (hω_sub hu)) hyB.1
      have hcs := inner_sphere_le_norm_cd u (x - y)
      rw [inner_sub_right] at hcs; rw [dist_eq_norm] at hxy; linarith
    · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      obtain ⟨y, hyB, hy_eq⟩ := hsupport_cap hK₀ hcap₀ u hu
      obtain ⟨x, hxA, hxy⟩ :=
        exists_dist_lt_of_hausdorffDist_lt' hyB (lt_add_of_pos_right _ hε) hfin
      have hx_le := inner_le_pseudoSupportFun (hKseq j).subset (interior_subset (hω_sub hu)) hxA.1
      have hcs := inner_sphere_le_norm_cd u (y - x)
      rw [inner_sub_right] at hcs; rw [dist_eq_norm, norm_sub_rev] at hxy; linarith
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [(Metric.tendsto_nhds.mp (hhd t₁ ht₀_lt_t₁.le)) ε hε] with j hj u hu
  have hj_lt : hausdorffDist (Kseq j ∩ coneCap C v t₁) (K₀ ∩ coneCap C v t₁) < ε := by
    simpa [Real.dist_eq, abs_of_nonneg hausdorffDist_nonneg] using hj
  rw [Real.dist_eq, abs_sub_comm]
  exact (hsup_diff j u hu).trans_lt hj_lt

/-- If `Kseq` converges to `K₀` as $C$-pseudo-cones, then `pseudoRadialFun (Kseq j)` converges
uniformly to `pseudoRadialFun K₀` on every compact subset `η ⊆ omegaCone C`. -/
theorem tendstoUniformlyOn_pseudoRadialFun_of_tendstoPseudoCone {C : ProperCone ℝ E} {v : E}
    (hv : -v ∈ interior (polarCone C : Set E)) {Kseq : ℕ → Set E} {K₀ : Set E}
    (hKseq : ∀ j, IsCPseudoCone C (Kseq j)) (hK₀ : IsCPseudoCone C K₀)
    (hlim : TendstoPseudoCone C v Kseq K₀) {η : Set (Metric.sphere (0 : E) 1)}
    (hη_cpt : IsCompact η) (hη_sub : η ⊆ omegaCone C) :
    TendstoUniformlyOn (fun j w ↦ pseudoRadialFun (Kseq j) w.val)
      (fun w ↦ pseudoRadialFun K₀ w.val) atTop η := by
  rcases η.eq_empty_or_nonempty with rfl | hη_ne
  · simp [Metric.tendstoUniformlyOn_iff]
  obtain ⟨t₀, ht₀, hcap_seq, hcap₀, hhd⟩ := hlim
  have hcont₀ : ContinuousOn (fun w : Metric.sphere (0 : E) 1 ↦ pseudoRadialFun K₀ w.val) η :=
    (continuousOn_pseudoRadialFun_omegaCone hK₀).mono hη_sub
  obtain ⟨w_max, hw_max, hmax₀⟩ := hη_cpt.exists_isMaxOn hη_ne hcont₀
  obtain ⟨w_min, hw_min, hmin₀⟩ := hη_cpt.exists_isMinOn hη_ne hcont₀
  set M₀ : ℝ := pseudoRadialFun K₀ w_max.val
  set m₀ : ℝ := pseudoRadialFun K₀ w_min.val
  have hm₀_pos : 0 < m₀ :=
    (exists_smul_eq_pseudoRadialFun hK₀.isPseudoCone
      (omegaCone_subset_omegaConeSet hK₀ (hη_sub hw_min))).1
  have hM₀_pos : 0 < M₀ := hm₀_pos.trans_le (hmin₀ hw_max)
  have hmem_int : ∀ w ∈ η, w.val ∈ interior (C : Set E) := fun w hw ↦ hη_sub hw
  have hball_exists : ∃ r > 0, ∀ w ∈ η, Metric.closedBall w.val r ⊆ (C : Set E) := by
    have hev : ∀ w : Metric.sphere (0 : E) 1,
        ∃ r > 0, w ∈ η → Metric.closedBall w.val r ⊆ (C : Set E) := fun w ↦ by
      by_cases hw : w ∈ η
      · obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds (hmem_int w hw))
        exact ⟨r / 2, half_pos hr, fun _ ↦ (Metric.closedBall_subset_ball (half_lt_self hr)).trans
          (hball.trans interior_subset)⟩
      · exact ⟨1, one_pos, fun hw' ↦ absurd hw' hw⟩
    choose rFun hrFun_pos hrFun_ball using hev
    have hcov : η ⊆ ⋃ w ∈ η, Metric.ball w (rFun w / 2) := fun w hw ↦
      Set.mem_biUnion hw (Metric.mem_ball_self (half_pos (hrFun_pos w)))
    obtain ⟨F_set, hF_sub, hF_fin, hF_cov⟩ := hη_cpt.elim_finite_subcover_image
      (fun w _ ↦ Metric.isOpen_ball) hcov
    let F : Finset (Metric.sphere (0 : E) 1) := hF_fin.toFinset
    have hF_ne : F.Nonempty := by
      obtain ⟨w₀, hw₀⟩ := hη_ne
      obtain ⟨w, hwF, _⟩ := Set.mem_iUnion₂.mp (hF_cov hw₀)
      exact ⟨w, hF_fin.mem_toFinset.mpr hwF⟩
    set r : ℝ := F.inf' hF_ne fun w ↦ rFun w / 2
    have hr_pos : 0 < r := (Finset.lt_inf'_iff hF_ne).mpr fun w _ ↦ half_pos (hrFun_pos w)
    refine ⟨r, hr_pos, fun w hw z hz ↦ ?_⟩
    obtain ⟨w', hw'F, hw_ball⟩ := Set.mem_iUnion₂.mp (hF_cov hw)
    have hr_le : r ≤ rFun w' / 2 :=
      Finset.inf'_le (fun u ↦ rFun u / 2) (hF_fin.mem_toFinset.mpr hw'F)
    have hzw' : dist z w'.val ≤ rFun w' := by
      calc dist z w'.val ≤ dist z w.val + dist w.val w'.val := dist_triangle _ _ _
        _ ≤ r + rFun w' / 2 := add_le_add (Metric.mem_closedBall.mp hz)
            (Subtype.dist_eq w w' ▸ (Metric.mem_ball.mp hw_ball).le)
        _ ≤ rFun w' / 2 + rFun w' / 2 := by linarith
        _ = rFun w' := add_halves _
    exact hrFun_ball w' (hF_sub hw'F) hzw'
  obtain ⟨r₀, hr₀_pos, hr₀_ball⟩ := hball_exists
  have hvec_cone : ∀ (w : Metric.sphere (0 : E) 1) (t : ℝ) (z : E),
      w ∈ η → 0 < t → ‖z‖ ≤ t * r₀ → t • w.val + z ∈ (C : Set E) := by
    intro w t z hw ht hz
    have hdiv : t⁻¹ • (t • w.val + z) = w.val + t⁻¹ • z := by
      rw [smul_add, smul_smul, inv_mul_cancel₀ ht.ne', one_smul]
    have hmem_ball : w.val + t⁻¹ • z ∈ Metric.closedBall w.val r₀ := by
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr ht.le)]
      exact (mul_le_mul_of_nonneg_left hz (inv_nonneg.mpr ht.le)).trans_eq
        (by rw [← mul_assoc, inv_mul_cancel₀ ht.ne', one_mul])
    have hC_sub := hr₀_ball w hw hmem_ball
    have hC_smul := C.smul_mem hC_sub ht.le
    rwa [← hdiv, smul_smul, mul_inv_cancel₀ ht.ne', one_smul] at hC_smul
  set t₁ : ℝ := max (t₀ + 1) (3 * M₀ * ‖v‖ + 1)
  have ht₀_lt_t₁ : t₀ < t₁ := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hle_t₁ : ∀ w ∈ η, ∀ s : ℝ, 0 ≤ s → s ≤ 3 * M₀ → ⟪s • w.val, v⟫ ≤ t₁ := fun w _ s hs0 hsM ↦ by
    rw [real_inner_smul_left]
    have hcs : ⟪w.val, v⟫ ≤ ‖w.val‖ * ‖v‖ := (le_abs_self _).trans (abs_real_inner_le_norm w.val v)
    rw [norm_eq_of_mem_sphere w, one_mul] at hcs
    have h1 : s * ⟪w.val, v⟫ ≤ 3 * M₀ * ‖v‖ := by
      by_cases hneg : ⟪w.val, v⟫ ≤ 0
      · exact (mul_nonpos_of_nonneg_of_nonpos hs0 hneg).trans (by positivity)
      · push Not at hneg
        exact mul_le_mul hsM hcs hneg.le (by positivity)
    exact h1.trans (le_trans (by linarith) (le_max_right _ _))
  have hcap_nonempty : ∀ j, (Kseq j ∩ coneCap C v t₁).Nonempty := fun j ↦
    (hcap_seq j).mono (Set.inter_subset_inter_right _ (coneCap_mono C v ht₀_lt_t₁.le))
  have hcap₀_nonempty : (K₀ ∩ coneCap C v t₁).Nonempty :=
    hcap₀.mono (Set.inter_subset_inter_right _ (coneCap_mono C v ht₀_lt_t₁.le))
  have hbdd : Bornology.IsBounded (coneCap C v t₁) := (isCompact_coneCap hv t₁).isBounded
  have hfin : ∀ j, hausdorffEDist (Kseq j ∩ coneCap C v t₁) (K₀ ∩ coneCap C v t₁) ≠ ⊤ := fun j ↦
    hausdorffEDist_ne_top_of_nonempty_of_bounded (hcap_nonempty j) hcap₀_nonempty
      (hbdd.subset Set.inter_subset_right) (hbdd.subset Set.inter_subset_right)
  set δ₁ : ℝ := m₀ * r₀
  have hδ₁ : 0 < δ₁ := mul_pos hm₀_pos hr₀_pos
  have hupper_unif : ∀ᶠ j in atTop, ∀ w ∈ η, pseudoRadialFun (Kseq j) w.val ≤ 3 * M₀ := by
    filter_upwards [(Metric.tendsto_nhds.mp (hhd t₁ ht₀_lt_t₁.le)) δ₁ hδ₁] with j hj w hw
    have hj_lt : hausdorffDist (Kseq j ∩ coneCap C v t₁) (K₀ ∩ coneCap C v t₁) < δ₁ := by
      simpa [Real.dist_eq, abs_of_nonneg hausdorffDist_nonneg] using hj
    have hw_dom₀ := interior_cone_subset_radialConeDomain hK₀ (hη_sub hw)
    have h2r_mem : (2 * pseudoRadialFun K₀ w.val) • w.val ∈ K₀ ∩ coneCap C v t₁ := by
      have hpos₀ : 0 < pseudoRadialFun K₀ w.val :=
        (exists_smul_eq_pseudoRadialFun hK₀.isPseudoCone hw_dom₀).1
      have hK₀_mem : (2 * pseudoRadialFun K₀ w.val) • w.val ∈ K₀ :=
        (smul_mem_iff_pseudoRadialFun_le hK₀.isPseudoCone hw_dom₀ (by positivity)).mpr
          (by linarith)
      refine ⟨hK₀_mem, hK₀.subset hK₀_mem, hle_t₁ w hw _ (by positivity) ?_⟩
      have hleM : pseudoRadialFun K₀ w.val ≤ M₀ := hmax₀ hw
      linarith
    obtain ⟨x, hx_cap, hdist_x⟩ := exists_dist_lt_of_hausdorffDist_lt' h2r_mem hj_lt (hfin j)
    have hdiff_mem : (3 * pseudoRadialFun K₀ w.val) • w.val - x ∈ (C : Set E) := by
      have hdiff_eq : (3 * pseudoRadialFun K₀ w.val) • w.val - x =
          pseudoRadialFun K₀ w.val • w.val + ((2 * pseudoRadialFun K₀ w.val) • w.val - x) := by
        module
      rw [hdiff_eq]
      have hnorm_le :
          ‖(2 * pseudoRadialFun K₀ w.val) • w.val - x‖ ≤ pseudoRadialFun K₀ w.val * r₀ := by
        rw [← dist_eq_norm, dist_comm]
        have h1 : m₀ ≤ pseudoRadialFun K₀ w.val := hmin₀ hw
        exact hdist_x.le.trans (mul_le_mul_of_nonneg_right h1 hr₀_pos.le)
      exact hvec_cone w (pseudoRadialFun K₀ w.val) _ hw
        (exists_smul_eq_pseudoRadialFun hK₀.isPseudoCone hw_dom₀).1 hnorm_le
    have h3r_mem : (3 * pseudoRadialFun K₀ w.val) • w.val ∈ Kseq j := by
      have hsum : (3 * pseudoRadialFun K₀ w.val) • w.val =
          x + ((3 * pseudoRadialFun K₀ w.val) • w.val - x) := by abel
      rw [hsum]
      exact (hKseq j).add_mem_of_mem_cone hx_cap.1 hdiff_mem
    have hrad_le := (smul_mem_iff_pseudoRadialFun_le (hKseq j).isPseudoCone
      (interior_cone_subset_radialConeDomain (hKseq j) (hη_sub hw))
      (mul_pos (by norm_num) (exists_smul_eq_pseudoRadialFun hK₀.isPseudoCone hw_dom₀).1)).mp
      h3r_mem
    have hleM : pseudoRadialFun K₀ w.val ≤ M₀ := hmax₀ hw
    linarith
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  set θ : ℝ := min (1 / 2) (ε / (3 * M₀ + 1))
  have hθ_pos : 0 < θ := lt_min (by norm_num) (div_pos hε (by positivity))
  have hθ_le : θ ≤ 1 / 2 := min_le_left _ _
  have hθ_mul : θ * (3 * M₀) < ε := by
    have hle : θ ≤ ε / (3 * M₀ + 1) := min_le_right _ _
    have h1 : θ * (3 * M₀ + 1) ≤ ε := (mul_le_mul_of_nonneg_right hle (by positivity)).trans_eq
      (by field_simp [show (3 * M₀ + 1 : ℝ) ≠ 0 by positivity])
    nlinarith
  set b₁ : ℝ := m₀ / 2
  have hb₁_pos : 0 < b₁ := half_pos hm₀_pos
  set δ : ℝ := min (θ * m₀ * r₀ / 2) (θ * b₁ * r₀ / 2)
  have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
  have hδ_m₀ : δ ≤ θ * m₀ * r₀ / 2 := min_le_left _ _
  have hδ_b₁ : δ ≤ θ * b₁ * r₀ / 2 := min_le_right _ _
  have hlow_seq : ∀ᶠ j in atTop, ∀ w ∈ η, b₁ ≤ pseudoRadialFun (Kseq j) w.val := by
    filter_upwards [hupper_unif,
      (Metric.tendsto_nhds.mp (hhd t₁ ht₀_lt_t₁.le)) (m₀ * r₀ / 2) (by positivity)] with
      j hj_up hj w hw
    by_contra hlt
    push Not at hlt
    have hj_lt : hausdorffDist (Kseq j ∩ coneCap C v t₁) (K₀ ∩ coneCap C v t₁) < m₀ * r₀ / 2 := by
      simpa [Real.dist_eq, abs_of_nonneg hausdorffDist_nonneg] using hj
    have hw_domj := interior_cone_subset_radialConeDomain (hKseq j) (hη_sub hw)
    have hrj_pos : 0 < pseudoRadialFun (Kseq j) w.val :=
      (exists_smul_eq_pseudoRadialFun (hKseq j).isPseudoCone hw_domj).1
    have hrj_mem : pseudoRadialFun (Kseq j) w.val • w.val ∈ Kseq j ∩ coneCap C v t₁ := by
      have hm := (exists_smul_eq_pseudoRadialFun (hKseq j).isPseudoCone hw_domj).2.1
      refine ⟨hm, (hKseq j).subset hm, hle_t₁ w hw _ hrj_pos.le (hj_up w hw)⟩
    obtain ⟨y, hy_cap, hdist⟩ := exists_dist_lt_of_hausdorffDist_lt hrj_mem hj_lt (hfin j)
    have hdiff_mem : ((pseudoRadialFun (Kseq j) w.val + m₀ / 2) • w.val) - y ∈ (C : Set E) := by
      have heq : (pseudoRadialFun (Kseq j) w.val + m₀ / 2) • w.val - y =
          (m₀ / 2) • w.val + (pseudoRadialFun (Kseq j) w.val • w.val - y) := by module
      rw [heq]
      rw [dist_eq_norm] at hdist
      exact hvec_cone w (m₀ / 2) _ hw (half_pos hm₀_pos) (by linarith [hdist])
    have hmem₀ : (pseudoRadialFun (Kseq j) w.val + m₀ / 2) • w.val ∈ K₀ := by
      have heq : (pseudoRadialFun (Kseq j) w.val + m₀ / 2) • w.val =
          y + ((pseudoRadialFun (Kseq j) w.val + m₀ / 2) • w.val - y) := by abel
      rw [heq]
      exact hK₀.add_mem_of_mem_cone hy_cap.1 hdiff_mem
    have hrad₀ := (smul_mem_iff_pseudoRadialFun_le hK₀.isPseudoCone
      (interior_cone_subset_radialConeDomain hK₀ (hη_sub hw))
      (by linarith)).mp hmem₀
    have hm₀_le : m₀ ≤ pseudoRadialFun K₀ w.val := hmin₀ hw
    dsimp [b₁] at hlt
    linarith
  filter_upwards [hupper_unif, hlow_seq,
    (Metric.tendsto_nhds.mp (hhd t₁ ht₀_lt_t₁.le)) δ hδ_pos] with j hj_up hj_low hj w hw
  have hj_lt : hausdorffDist (Kseq j ∩ coneCap C v t₁) (K₀ ∩ coneCap C v t₁) < δ := by
    simpa [Real.dist_eq, abs_of_nonneg hausdorffDist_nonneg] using hj
  have hw_dom₀ := interior_cone_subset_radialConeDomain hK₀ (hη_sub hw)
  have hw_domj := interior_cone_subset_radialConeDomain (hKseq j) (hη_sub hw)
  have hr₀_val_pos : 0 < pseudoRadialFun K₀ w.val :=
    (exists_smul_eq_pseudoRadialFun hK₀.isPseudoCone hw_dom₀).1
  have hrj_pos : 0 < pseudoRadialFun (Kseq j) w.val :=
    (exists_smul_eq_pseudoRadialFun (hKseq j).isPseudoCone hw_domj).1
  have h1 : pseudoRadialFun (Kseq j) w.val ≤ (1 + θ) * pseudoRadialFun K₀ w.val := by
    have hr_mem₀ : pseudoRadialFun K₀ w.val • w.val ∈ K₀ ∩ coneCap C v t₁ := by
      have hm := (exists_smul_eq_pseudoRadialFun hK₀.isPseudoCone hw_dom₀).2.1
      have hleM : pseudoRadialFun K₀ w.val ≤ 3 * M₀ := by
        have hmx : pseudoRadialFun K₀ w.val ≤ M₀ := hmax₀ hw
        linarith
      refine ⟨hm, hK₀.subset hm, hle_t₁ w hw _ hr₀_val_pos.le hleM⟩
    obtain ⟨x, hx_cap, hdist⟩ := exists_dist_lt_of_hausdorffDist_lt' hr_mem₀ hj_lt (hfin j)
    have hdiff_mem : ((1 + θ) * pseudoRadialFun K₀ w.val) • w.val - x ∈ (C : Set E) := by
      have heq : ((1 + θ) * pseudoRadialFun K₀ w.val) • w.val - x =
          (θ * pseudoRadialFun K₀ w.val) • w.val +
            (pseudoRadialFun K₀ w.val • w.val - x) := by module
      rw [heq]
      rw [dist_comm, dist_eq_norm] at hdist
      have hnorm : ‖pseudoRadialFun K₀ w.val • w.val - x‖ ≤ θ * pseudoRadialFun K₀ w.val * r₀ := by
        have hm : m₀ ≤ pseudoRadialFun K₀ w.val := hmin₀ hw
        have hstep1 : θ * m₀ * r₀ / 2 ≤ θ * m₀ * r₀ := half_le_self (by positivity)
        have hstep2 : θ * m₀ * r₀ ≤ θ * pseudoRadialFun K₀ w.val * r₀ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hm hθ_pos.le) hr₀_pos.le
        exact hdist.le.trans (hδ_m₀.trans (hstep1.trans hstep2))
      exact hvec_cone w (θ * pseudoRadialFun K₀ w.val) _ hw (mul_pos hθ_pos hr₀_val_pos) hnorm
    have hmem_j : ((1 + θ) * pseudoRadialFun K₀ w.val) • w.val ∈ Kseq j := by
      have heq : ((1 + θ) * pseudoRadialFun K₀ w.val) • w.val =
          x + (((1 + θ) * pseudoRadialFun K₀ w.val) • w.val - x) := by abel
      rw [heq]
      exact (hKseq j).add_mem_of_mem_cone hx_cap.1 hdiff_mem
    exact (smul_mem_iff_pseudoRadialFun_le (hKseq j).isPseudoCone hw_domj
      (mul_pos (by linarith) hr₀_val_pos)).mp hmem_j
  have h2 : pseudoRadialFun K₀ w.val ≤ (1 + θ) * pseudoRadialFun (Kseq j) w.val := by
    have hr_memj : pseudoRadialFun (Kseq j) w.val • w.val ∈ Kseq j ∩ coneCap C v t₁ := by
      have hm := (exists_smul_eq_pseudoRadialFun (hKseq j).isPseudoCone hw_domj).2.1
      refine ⟨hm, (hKseq j).subset hm, hle_t₁ w hw _ hrj_pos.le (hj_up w hw)⟩
    obtain ⟨y, hy_cap, hdist⟩ := exists_dist_lt_of_hausdorffDist_lt hr_memj hj_lt (hfin j)
    have hdiff_mem : ((1 + θ) * pseudoRadialFun (Kseq j) w.val) • w.val - y ∈ (C : Set E) := by
      have heq : ((1 + θ) * pseudoRadialFun (Kseq j) w.val) • w.val - y =
          (θ * pseudoRadialFun (Kseq j) w.val) • w.val +
            (pseudoRadialFun (Kseq j) w.val • w.val - y) := by module
      rw [heq]
      rw [dist_eq_norm] at hdist
      have hnorm : ‖pseudoRadialFun (Kseq j) w.val • w.val - y‖ ≤
          θ * pseudoRadialFun (Kseq j) w.val * r₀ := by
        have hb : b₁ ≤ pseudoRadialFun (Kseq j) w.val := hj_low w hw
        have hstep1 : θ * b₁ * r₀ / 2 ≤ θ * b₁ * r₀ := half_le_self (by positivity)
        have hstep2 : θ * b₁ * r₀ ≤ θ * pseudoRadialFun (Kseq j) w.val * r₀ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hb hθ_pos.le) hr₀_pos.le
        exact hdist.le.trans (hδ_b₁.trans (hstep1.trans hstep2))
      exact hvec_cone w (θ * pseudoRadialFun (Kseq j) w.val) _ hw (mul_pos hθ_pos hrj_pos) hnorm
    have hmem₀ : ((1 + θ) * pseudoRadialFun (Kseq j) w.val) • w.val ∈ K₀ := by
      have heq : ((1 + θ) * pseudoRadialFun (Kseq j) w.val) • w.val =
          y + (((1 + θ) * pseudoRadialFun (Kseq j) w.val) • w.val - y) := by abel
      rw [heq]
      exact hK₀.add_mem_of_mem_cone hy_cap.1 hdiff_mem
    exact (smul_mem_iff_pseudoRadialFun_le hK₀.isPseudoCone hw_dom₀
      (mul_pos (by linarith) hrj_pos)).mp hmem₀
  rw [Real.dist_eq, abs_lt]
  have hr₀_leM : pseudoRadialFun K₀ w.val ≤ M₀ := hmax₀ hw
  have hrj_le3M : pseudoRadialFun (Kseq j) w.val ≤ 3 * M₀ := hj_up w hw
  constructor <;> nlinarith

private lemma tendstoPseudoCone_copolar_mp {C : ProperCone ℝ E}
    (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient)
    (hint : (interior (C : Set E)).Nonempty) {v : E}
    (hv : -v ∈ interior (polarCone C : Set E)) {w : E}
    (hw : -w ∈ interior (polarCone (polarCone C) : Set E))
    {Kseq : ℕ → Set E} {K₀ : Set E}
    (hKseq : ∀ j, IsCPseudoCone C (Kseq j)) (hK₀ : IsCPseudoCone C K₀)
    (hlim : TendstoPseudoCone C v Kseq K₀) :
    TendstoPseudoCone (polarCone C) w (fun j ↦ copolar (Kseq j)) (copolar K₀) := by
  have hKcop_seq : ∀ j, IsCPseudoCone (polarCone C) (copolar (Kseq j)) :=
    fun j ↦ isCPseudoCone_copolar hsal (hKseq j)
  have hKcop₀ : IsCPseudoCone (polarCone C) (copolar K₀) := isCPseudoCone_copolar hsal hK₀
  rcases hlim with ⟨t₀, ht₀, hcap_seq, hcap₀, hhd⟩
  have hlim : TendstoPseudoCone C v Kseq K₀ := ⟨t₀, ht₀, hcap_seq, hcap₀, hhd⟩
  obtain ⟨R₀, hR₀_pos, hR₀_bound⟩ := (isCompact_coneCap hv t₀).isBounded.exists_pos_norm_le
  have hlow_dist : ∀ j, R₀⁻¹ ≤ pseudoConeDist (copolar (Kseq j)) := by
    intro j
    obtain ⟨q, hqK, hqCap⟩ := hcap_seq j
    have hq_norm : ‖q‖ ≤ R₀ := hR₀_bound q hqCap
    refine le_csInf ((hKcop_seq j).nonempty.image _) ?_
    rintro _ ⟨x, hx, rfl⟩
    have hxq := mem_copolar.mp hx q hqK
    have hcs : -⟪x, q⟫ ≤ ‖x‖ * ‖q‖ := by
      have h1 := (neg_le_abs _).trans (abs_real_inner_le_norm x q)
      linarith
    have h1 : 1 ≤ ‖x‖ * R₀ := by
      have hmul : ‖x‖ * ‖q‖ ≤ ‖x‖ * R₀ := mul_le_mul_of_nonneg_left hq_norm (norm_nonneg x)
      linarith
    exact (inv_le_iff_one_le_mul₀ hR₀_pos).mpr h1
  obtain ⟨u₀_vec, hu₀_int⟩ := interior_polarCone_nonempty_of_salient hsal
  have hu₀_ne : u₀_vec ≠ 0 := by
    intro h0
    obtain ⟨y₀, hy₀⟩ := hK₀.nonempty
    have hlt := (interior_polarCone_iff C u₀_vec).mp hu₀_int y₀ (hK₀.subset hy₀)
      fun hy ↦ hK₀.zero_notMem (hy ▸ hy₀)
    simp [h0] at hlt
  have hu₀_norm : 0 < ‖u₀_vec‖ := norm_pos_iff.mpr hu₀_ne
  let u₀ : Metric.sphere (0 : E) 1 := ⟨‖u₀_vec‖⁻¹ • u₀_vec, by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hu₀_norm.le),
      inv_mul_cancel₀ hu₀_norm.ne']⟩
  have hu₀_om : u₀ ∈ omegaDualCone C :=
    smul_mem_interior_cone_cd (inv_pos.mpr hu₀_norm) hu₀_int
  have hsup_tend := tendstoUniformlyOn_absPseudoSupportFun_of_tendstoPseudoCone hv hKseq hK₀ hlim
    isCompact_singleton (Set.singleton_subset_iff.mpr hu₀_om)
  have hsup_lim : Tendsto (fun j ↦ absPseudoSupportFun (Kseq j) u₀.val) atTop
      (𝓝 (absPseudoSupportFun K₀ u₀.val)) :=
    hsup_tend.tendsto_at rfl
  have hpos₀ : 0 < absPseudoSupportFun K₀ u₀.val := absPseudoSupportFun_pos hK₀ hu₀_om
  have hsup_pos : ∀ j, 0 < absPseudoSupportFun (Kseq j) u₀.val := fun j ↦
    absPseudoSupportFun_pos (hKseq j) hu₀_om
  have hdist_le_sup : ∀ j, pseudoConeDist (copolar (Kseq j)) ≤
      (absPseudoSupportFun (Kseq j) u₀.val)⁻¹ := fun j ↦ by
    have hmem_rad := (exists_smul_eq_pseudoRadialFun (hKcop_seq j).isPseudoCone
      (interior_cone_subset_radialConeDomain (hKcop_seq j) hu₀_om)).2.1
    rw [pseudoRadialFun_copolar_eq_inv_absPseudoSupportFun (hKseq j) hu₀_om] at hmem_rad
    have hle := pseudoConeDist_le_norm hmem_rad
    rwa [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hsup_pos j).le),
      norm_eq_of_mem_sphere u₀, mul_one] at hle
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    ((Metric.tendsto_nhds.mp hsup_lim) (absPseudoSupportFun K₀ u₀.val / 2) (half_pos hpos₀))
  have hbdd_seq : ∃ B₀ : ℝ, ∀ j, pseudoConeDist (copolar (Kseq j)) ≤ B₀ := by
    let B_tail : ℝ := (absPseudoSupportFun K₀ u₀.val / 2)⁻¹
    let B_head : ℝ := (Finset.range (N + 1)).sup'
      (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero N))
      fun j ↦ pseudoConeDist (copolar (Kseq j))
    refine ⟨max B_tail B_head, fun j ↦ ?_⟩
    by_cases hj : j < N
    · exact (Finset.le_sup' (fun k ↦ pseudoConeDist (copolar (Kseq k)))
        (Finset.mem_range.mpr (Nat.lt_succ_of_lt hj))).trans (le_max_right _ _)
    · push Not at hj
      have hdist := hN j hj
      rw [Real.dist_eq, abs_lt] at hdist
      have hlow_j : absPseudoSupportFun K₀ u₀.val / 2 < absPseudoSupportFun (Kseq j) u₀.val := by
        linarith
      have hinv_le : (absPseudoSupportFun (Kseq j) u₀.val)⁻¹ ≤ B_tail :=
        inv_anti₀ (half_pos hpos₀) hlow_j.le
      exact (hdist_le_sup j).trans (hinv_le.trans (le_max_left _ _))
  obtain ⟨B₀, hhigh_dist⟩ := hbdd_seq
  obtain ⟨y_cop0, hy_cop0, hy_cop0_norm, _⟩ := hKcop₀.isPseudoCone.exists_norm_eq_pseudoConeDist
  set r₀ : ℝ := max (B₀ + 1) (pseudoConeDist (copolar K₀) + 1)
  have hr₀_pos : 0 < r₀ := by positivity
  have hseq_ball : ∀ j, (copolar (Kseq j) ∩ Metric.closedBall (0 : E) r₀).Nonempty := fun j ↦ by
    obtain ⟨xj, hxj_mem, hxj_norm, _⟩ := (hKcop_seq j).isPseudoCone.exists_norm_eq_pseudoConeDist
    refine ⟨xj, hxj_mem, ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hxj_norm ▸ (hhigh_dist j).trans (le_trans (by linarith) (le_max_left _ _))
  have h₀_ball : (copolar K₀ ∩ Metric.closedBall (0 : E) r₀).Nonempty := by
    refine ⟨y_cop0, hy_cop0, ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hy_cop0_norm ▸ le_max_of_le_right (by linarith)
  rw [tendstoPseudoCone_iff_tendsto_closedBall hw hKcop_seq hKcop₀]
  refine ⟨r₀, hr₀_pos, hseq_ball, h₀_ball, fun t ht ↦ ?_⟩
  refine tendsto_of_subseq_tendsto fun ns hns ↦ ?_
  have hK_sub : ∀ k, IsCPseudoCone C (Kseq (ns k)) := fun k ↦ hKseq (ns k)
  have hlim_sub : TendstoPseudoCone C v (Kseq ∘ ns) K₀ :=
    ⟨t₀, ht₀, fun k ↦ hcap_seq (ns k), hcap₀, fun s hs ↦ (hhd s hs).comp hns⟩
  obtain ⟨L, φ, hL, hφ_mono, hL_lim⟩ :=
    pseudoCone_blaschke_selection (C := polarCone C) hw (fun k ↦ hKcop_seq (ns k))
      (inv_pos.mpr hR₀_pos) (fun k ↦ hlow_dist (ns k)) (fun k ↦ hhigh_dist (ns k))
  have hL_eq : L = copolar K₀ := by
    have hrad_eq : ∀ u ∈ omegaDualCone C,
        pseudoRadialFun L u.val = pseudoRadialFun (copolar K₀) u.val := by
      intro u hu
      have h1 : Tendsto (fun k ↦ pseudoRadialFun (copolar (Kseq (ns (φ k)))) u.val) atTop
          (𝓝 (pseudoRadialFun L u.val)) :=
        (tendstoUniformlyOn_pseudoRadialFun_of_tendstoPseudoCone hw
          (fun k ↦ hKcop_seq (ns (φ k))) hL hL_lim isCompact_singleton
          (Set.singleton_subset_iff.mpr hu)).tendsto_at rfl
      have hsup_sub : Tendsto (fun k ↦ absPseudoSupportFun (Kseq (ns (φ k))) u.val) atTop
          (𝓝 (absPseudoSupportFun K₀ u.val)) :=
        ((tendstoUniformlyOn_absPseudoSupportFun_of_tendstoPseudoCone hv hK_sub hK₀ hlim_sub
          isCompact_singleton (Set.singleton_subset_iff.mpr hu)).tendsto_at rfl).comp
          hφ_mono.tendsto_atTop
      have h2 : Tendsto (fun k ↦ pseudoRadialFun (copolar (Kseq (ns (φ k)))) u.val) atTop
          (𝓝 (pseudoRadialFun (copolar K₀) u.val)) := by
        rw [pseudoRadialFun_copolar_eq_inv_absPseudoSupportFun hK₀ hu]
        simpa only [Function.comp_apply,
          pseudoRadialFun_copolar_eq_inv_absPseudoSupportFun (hKseq _) hu] using
          hsup_sub.inv₀ (absPseudoSupportFun_pos hK₀ hu).ne'
      exact tendsto_nhds_unique h1 h2
    have hsal_pol : ((polarCone C : PointedCone ℝ E) : ConvexCone ℝ E).Salient :=
      salient_polarCone_of_interior_nonempty hint
    have hcopL_eq : copolar L = K₀ := by
      have hdetL := isCDetermined_omegaDualCone hsal
        (by simpa [polarCone_polarCone] using isCPseudoCone_copolar hsal_pol hL)
      have hdet0 := isCDetermined_omegaDualCone hsal hK₀
      rw [hdetL.eq_inter, hdet0.eq_inter]
      simp only [pseudoSupportHalfspace_def]
      ext z
      simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
      refine and_congr_right fun _ ↦ forall₂_congr fun u hu ↦ ?_
      have heq_sup : pseudoSupportFun (copolar L) u.val = pseudoSupportFun K₀ u.val := by
        have h1 : absPseudoSupportFun (copolar L) u.val = (pseudoRadialFun L u.val)⁻¹ :=
          absPseudoSupportFun_copolar_eq_inv_pseudoRadialFun hsal_pol hL hu
        have h2 : absPseudoSupportFun K₀ u.val = (pseudoRadialFun (copolar K₀) u.val)⁻¹ := by
          rw [pseudoRadialFun_copolar_eq_inv_absPseudoSupportFun hK₀ hu, inv_inv]
        rw [← neg_neg (pseudoSupportFun (copolar L) u.val), ← neg_neg (pseudoSupportFun K₀ u.val)]
        change -absPseudoSupportFun (copolar L) u.val = -absPseudoSupportFun K₀ u.val
        rw [h1, h2, hrad_eq u hu]
      rw [heq_sup]
    calc L = copolar (copolar L) := (copolar_copolar hsal_pol hL).symm
      _ = copolar K₀ := by rw [hcopL_eq]
  rw [hL_eq] at hL_lim
  have hball_sub := (tendstoPseudoCone_iff_tendsto_closedBall hw
    (fun k ↦ hKcop_seq (ns (φ k))) hKcop₀).mp hL_lim
  obtain ⟨t₁, _, _, _, hball_lim₁⟩ := hball_sub
  by_cases ht_ge : t₁ ≤ t
  · exact ⟨φ, hball_lim₁ t ht_ge⟩
  · push Not at ht_ge
    have hR₁ : 0 < t₁ := lt_of_le_of_lt (hr₀_pos.le.trans ht) ht_ge
    have hseq_ne : ∀ k, (copolar (Kseq (ns (φ k))) ∩ Metric.closedBall (0 : E) t₁).Nonempty :=
      fun k ↦ (hseq_ball (ns (φ k))).mono
        (Set.inter_subset_inter_right _ (Metric.closedBall_subset_closedBall (ht.trans ht_ge.le)))
    have h₀_ne : (copolar K₀ ∩ Metric.closedBall (0 : E) t₁).Nonempty :=
      h₀_ball.mono
        (Set.inter_subset_inter_right _ (Metric.closedBall_subset_closedBall (ht.trans ht_ge.le)))
    have hrew : ∀ K : Set E, K ∩ Metric.closedBall (0 : E) t =
        (K ∩ Metric.closedBall (0 : E) t₁) ∩ Metric.closedBall (0 : E) t := fun K ↦ by
      ext x
      exact ⟨fun ⟨hxK, hxB⟩ ↦ ⟨⟨hxK, Metric.closedBall_subset_closedBall ht_ge.le hxB⟩, hxB⟩,
        fun ⟨⟨hxK, _⟩, hxB⟩ ↦ ⟨hxK, hxB⟩⟩
    have hfun_eq :
        (fun k ↦ hausdorffDist (copolar (Kseq (ns (φ k))) ∩ Metric.closedBall (0 : E) t)
          (copolar K₀ ∩ Metric.closedBall (0 : E) t)) =
        fun k ↦ hausdorffDist
          ((copolar (Kseq (ns (φ k))) ∩ Metric.closedBall (0 : E) t₁) ∩
            Metric.closedBall (0 : E) t)
          ((copolar K₀ ∩ Metric.closedBall (0 : E) t₁) ∩ Metric.closedBall (0 : E) t) := by
      ext k; rw [hrew (copolar (Kseq (ns (φ k)))), hrew (copolar K₀)]
    refine ⟨φ, ?_⟩
    change Tendsto
      (fun k ↦ hausdorffDist (copolar (Kseq (ns (φ k))) ∩ Metric.closedBall (0 : E) t)
        (copolar K₀ ∩ Metric.closedBall (0 : E) t))
      atTop (𝓝 0)
    rw [hfun_eq]
    have hy_lt : ‖y_cop0‖ < t := by
      rw [hy_cop0_norm]
      have h1 : pseudoConeDist (copolar K₀) < r₀ := by
        dsimp [r₀]; linarith [le_max_right (B₀ + 1) (pseudoConeDist (copolar K₀) + 1)]
      exact h1.trans_le ht
    exact tendsto_hausdorffDist_inter_closedBall hR₁ hseq_ne
      (fun k ↦ (hKcop_seq (ns (φ k))).convex.inter (convex_closedBall 0 t₁))
      (fun _ ↦ Set.inter_subset_right)
      h₀_ne
      (hKcop₀.convex.inter (convex_closedBall 0 t₁))
      Set.inter_subset_right
      (hball_lim₁ t₁ le_rfl)
      ⟨hy_cop0,
        Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact hy_lt.le.trans ht_ge.le)⟩
      hy_lt

/-- **Copolar continuity of $C$-pseudo-cone convergence**: for salient `C` with nonempty
interior, `Kseq` converges to `K₀` as $C$-pseudo-cones iff `copolar (Kseq j)` converges to
`copolar K₀` as `(polarCone C)`-pseudo-cones. -/
theorem tendstoPseudoCone_copolar_iff {C : ProperCone ℝ E}
    (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient)
    (hint : (interior (C : Set E)).Nonempty) {v : E}
    (hv : -v ∈ interior (polarCone C : Set E)) {w : E}
    (hw : -w ∈ interior (polarCone (polarCone C) : Set E))
    {Kseq : ℕ → Set E} {K₀ : Set E}
    (hKseq : ∀ j, IsCPseudoCone C (Kseq j)) (hK₀ : IsCPseudoCone C K₀) :
    TendstoPseudoCone C v Kseq K₀ ↔
      TendstoPseudoCone (polarCone C) w (fun j ↦ copolar (Kseq j)) (copolar K₀) := by
  refine ⟨tendstoPseudoCone_copolar_mp hsal hint hv hw hKseq hK₀, fun hcop ↦ ?_⟩
  have hsal_pol : ((polarCone C : PointedCone ℝ E) : ConvexCone ℝ E).Salient :=
    salient_polarCone_of_interior_nonempty hint
  have hint_pol : (interior (polarCone C : Set E)).Nonempty :=
    interior_polarCone_nonempty_of_salient hsal
  have hv' : -v ∈ interior (polarCone (polarCone (polarCone C)) : Set E) := by
    simpa [polarCone_polarCone] using hv
  have hback := tendstoPseudoCone_copolar_mp hsal_pol hint_pol hw hv'
    (fun j ↦ isCPseudoCone_copolar hsal (hKseq j)) (isCPseudoCone_copolar hsal hK₀) hcop
  simpa only [polarCone_polarCone, copolar_copolar hsal hK₀, copolar_copolar hsal (hKseq _)] using
    hback

/-- **Reverse spherical image convergence**: if `Kseq` converges to `K₀` as $C$-pseudo-cones and
`u ∈ omegaDualCone C \ singularDualDirections C K₀`, then
`revSphericalImageMap (Kseq j) u → revSphericalImageMap K₀ u`. -/
theorem tendsto_revSphericalImageMap_of_tendstoPseudoCone {C : ProperCone ℝ E} {v : E}
    (hv : -v ∈ interior (polarCone C : Set E)) {Kseq : ℕ → Set E} {K₀ : Set E}
    (hKseq : ∀ j, IsCPseudoCone C (Kseq j)) (hK₀ : IsCPseudoCone C K₀)
    (hlim : TendstoPseudoCone C v Kseq K₀) {u : Metric.sphere (0 : E) 1}
    (hu : u ∈ omegaDualCone C \ singularDualDirections C K₀) :
    Tendsto (fun j ↦ revSphericalImageMap (Kseq j) u) atTop
      (𝓝 (revSphericalImageMap K₀ u)) := by
  rcases hlim with ⟨t₀, ht₀, hcap_seq, hcap₀, hhd⟩
  have hlim : TendstoPseudoCone C v Kseq K₀ := ⟨t₀, ht₀, hcap_seq, hcap₀, hhd⟩
  obtain ⟨R₀, hR₀_pos, hR₀_bound⟩ := (isCompact_coneCap hv t₀).isBounded.exists_pos_norm_le
  obtain ⟨a, ha, ha_bound⟩ :=
    exists_pos_mul_norm_le_neg_inner_of_isCompact_subset_omegaDualCone isCompact_singleton
      (Set.singleton_subset_iff.mpr hu.1)
  have hy_norm : ∀ j, revSphericalImageMap (Kseq j) u ∈ Metric.closedBall (0 : E) (R₀ / a) := by
    intro j
    have hmem := revSphericalImageMap_mem (hKseq j) hu.1
    have hmemK : revSphericalImageMap (Kseq j) u ∈ Kseq j :=
      (hKseq j).isClosed.frontier_subset hmem.1
    have h_eq : ⟪revSphericalImageMap (Kseq j) u, u.val⟫ =
        pseudoSupportFun (Kseq j) u.val := by
      obtain ⟨w, hw, heq⟩ := hmem.2
      rw [Set.mem_singleton_iff] at hw
      rwa [hw] at heq
    obtain ⟨q, hqK, hqCap⟩ := hcap_seq j
    have hq_le := inner_le_pseudoSupportFun (hKseq j).subset (interior_subset hu.1) hqK
    have hq_low : -R₀ ≤ ⟪u.val, q⟫ := by
      linarith [neg_norm_le_inner_sphere_cd u q, hR₀_bound q hqCap]
    have ha_y := ha_bound (revSphericalImageMap (Kseq j) u) ((hKseq j).subset hmemK) u rfl
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (le_div_iff₀' ha).mpr (by linarith)
  refine tendsto_of_subseq_tendsto fun ns hns ↦ ?_
  obtain ⟨y, _, φ, hφ_mono, hφ_tend⟩ :=
    (isCompact_closedBall (0 : E) (R₀ / a)).tendsto_subseq (fun k ↦ hy_norm (ns k))
  set yk : ℕ → E := fun k ↦ revSphericalImageMap (Kseq (ns (φ k))) u
  have hmem_k : ∀ k, yk k ∈ Kseq (ns (φ k)) := fun k ↦
    (hKseq (ns (φ k))).isClosed.frontier_subset
      (revSphericalImageMap_mem (hKseq (ns (φ k))) hu.1).1
  have hy_K₀ : y ∈ K₀ := by
    set R₁ : ℝ := max t₀ (R₀ / a * ‖v‖ + 1)
    have hR₁_ge : t₀ ≤ R₁ := le_max_left _ _
    have hyk_cap : ∀ k, yk k ∈ Kseq (ns (φ k)) ∩ coneCap C v R₁ := fun k ↦ by
      refine ⟨hmem_k k, (hKseq _).subset (hmem_k k), ?_⟩
      have hn : ‖yk k‖ ≤ R₀ / a := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hy_norm (ns (φ k))
      have hcs : ⟪yk k, v⟫ ≤ ‖yk k‖ * ‖v‖ := (le_abs_self _).trans (abs_real_inner_le_norm _ _)
      have hmul : ‖yk k‖ * ‖v‖ ≤ R₀ / a * ‖v‖ := mul_le_mul_of_nonneg_right hn (norm_nonneg v)
      exact le_max_of_le_right (by linarith)
    have hhd_sub : Tendsto
        (fun k ↦ hausdorffDist (Kseq (ns (φ k)) ∩ coneCap C v R₁) (K₀ ∩ coneCap C v R₁))
        atTop (𝓝 0) :=
      (hhd R₁ hR₁_ge).comp (hns.comp hφ_mono.tendsto_atTop)
    have hbdd : Bornology.IsBounded (coneCap C v R₁) := (isCompact_coneCap hv R₁).isBounded
    have hfin :
        ∀ k, hausdorffEDist (Kseq (ns (φ k)) ∩ coneCap C v R₁) (K₀ ∩ coneCap C v R₁) ≠ ⊤ :=
      fun k ↦ hausdorffEDist_ne_top_of_nonempty_of_bounded
        ((hcap_seq (ns (φ k))).mono (Set.inter_subset_inter_right _ (coneCap_mono C v hR₁_ge)))
        (hcap₀.mono (Set.inter_subset_inter_right _ (coneCap_mono C v hR₁_ge)))
        (hbdd.subset Set.inter_subset_right) (hbdd.subset Set.inter_subset_right)
    have hcl : IsClosed (K₀ ∩ coneCap C v R₁) := hK₀.isClosed.inter (isClosed_coneCap C v R₁)
    have hne : (K₀ ∩ coneCap C v R₁).Nonempty :=
      hcap₀.mono (Set.inter_subset_inter_right _ (coneCap_mono C v hR₁_ge))
    have hmem_cap : y ∈ K₀ ∩ coneCap C v R₁ := by
      rw [hcl.mem_iff_infDist_zero hne]
      refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) infDist_nonneg
      rw [zero_add]
      have h1 := (Metric.tendsto_nhds.mp hφ_tend) (ε / 2) (half_pos hε)
      have h2 := (Metric.tendsto_nhds.mp hhd_sub) (ε / 2) (half_pos hε)
      obtain ⟨k, hk1, hk2⟩ := (h1.and h2).exists
      have hdk :
          hausdorffDist (Kseq (ns (φ k)) ∩ coneCap C v R₁) (K₀ ∩ coneCap C v R₁) < ε / 2 := by
        simpa [Real.dist_eq, abs_of_nonneg hausdorffDist_nonneg] using hk2
      obtain ⟨z, hz, hxz⟩ := exists_dist_lt_of_hausdorffDist_lt (hyk_cap k) hdk (hfin k)
      refine (infDist_le_dist_of_mem hz).trans ?_
      calc dist y z ≤ dist y (yk k) + dist (yk k) z := dist_triangle _ _ _
        _ = dist (yk k) y + dist (yk k) z := by rw [dist_comm]
        _ ≤ ε / 2 + ε / 2 := add_le_add hk1.le hxz.le
        _ = ε := add_halves ε
    exact hmem_cap.1
  have hy_inner : ⟪y, u.val⟫ = pseudoSupportFun K₀ u.val := by
    have hlim_lhs : Tendsto (fun k ↦ ⟪yk k, u.val⟫) atTop (𝓝 ⟪y, u.val⟫) :=
      (continuous_id.inner continuous_const).continuousAt.tendsto.comp hφ_tend
    have hsup_tend :=
      tendstoUniformlyOn_absPseudoSupportFun_of_tendstoPseudoCone hv hKseq hK₀ hlim
        isCompact_singleton (Set.singleton_subset_iff.mpr hu.1)
    have hsup_lim : Tendsto (fun j ↦ pseudoSupportFun (Kseq j) u.val) atTop
        (𝓝 (pseudoSupportFun K₀ u.val)) := by
      have h1 : Tendsto (fun j ↦ absPseudoSupportFun (Kseq j) u.val) atTop
          (𝓝 (absPseudoSupportFun K₀ u.val)) :=
        hsup_tend.tendsto_at rfl
      simpa [absPseudoSupportFun_def] using h1.neg
    have hlim_rhs : Tendsto (fun k ↦ ⟪yk k, u.val⟫) atTop (𝓝 (pseudoSupportFun K₀ u.val)) := by
      have h_eq : ∀ k, ⟪yk k, u.val⟫ = pseudoSupportFun (Kseq (ns (φ k))) u.val := fun k ↦ by
        obtain ⟨w, hw, heq⟩ := (revSphericalImageMap_mem (hKseq (ns (φ k))) hu.1).2
        rw [Set.mem_singleton_iff] at hw
        rwa [hw] at heq
      exact (hsup_lim.comp (hns.comp hφ_mono.tendsto_atTop)).congr fun k ↦ (h_eq k).symm
    exact tendsto_nhds_unique hlim_lhs hlim_rhs
  have hy_fr : y ∈ frontier K₀ := by
    refine ⟨subset_closure hy_K₀, fun hy_int ↦ ?_⟩
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hy_int)
    have hpert : y + (r / 2) • u.val ∈ K₀ := interior_subset <| hball <| by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (half_pos hr).le, norm_eq_of_mem_sphere u, mul_one]
      exact half_lt_self hr
    have hle := inner_le_pseudoSupportFun hK₀.subset (interior_subset hu.1) hpert
    rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      norm_eq_of_mem_sphere u, one_pow, mul_one, real_inner_comm, hy_inner] at hle
    linarith
  have hy_rev : y ∈ revSphericalImage K₀ {u} := ⟨hy_fr, u, rfl, hy_inner⟩
  rw [eq_revSphericalImageMap_of_mem hK₀ hu hy_rev] at hφ_tend
  exact ⟨φ, hφ_tend⟩

end ConvergenceDuality

/-! ### Section 5: Non-vacuity witnesses on `EuclideanSpace ℝ (Fin 2)` -/

section EuclideanFinTwoWitnesses

private noncomputable def vecFinTwo_cd (a b : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![a, b]

private lemma inner_vecFinTwo_cd (z : EuclideanSpace ℝ (Fin 2)) (c d : ℝ) :
    ⟪z, vecFinTwo_cd c d⟫ = z 0 * c + z 1 * d := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  simp only [star_trivial, show (vecFinTwo_cd c d).ofLp 0 = c from rfl,
    show (vecFinTwo_cd c d).ofLp 1 = d from rfl]
  ring

/-- Positive crucial-pair witness: `((1/2, 1/2), (-1, -1))` is a crucial pair of
`truncatedQuadrantFinTwo`. -/
theorem isCrucialPair_truncatedQuadrantFinTwo_diag :
    IsCrucialPair truncatedQuadrantFinTwo
      ((EuclideanSpace.equiv (Fin 2) ℝ).symm ![1 / 2, 1 / 2])
      ((EuclideanSpace.equiv (Fin 2) ℝ).symm ![-1, -1]) := by
  change IsCrucialPair truncatedQuadrantFinTwo
    (vecFinTwo_cd (1 / 2) (1 / 2)) (vecFinTwo_cd (-1) (-1))
  let y := vecFinTwo_cd (1 / 2) (1 / 2)
  have hy_mem : y ∈ truncatedQuadrantFinTwo := by
    rw [mem_truncatedQuadrantFinTwo]
    change (0 : ℝ) ≤ 1 / 2 ∧ (0 : ℝ) ≤ 1 / 2 ∧ 1 ≤ 1 / 2 + 1 / 2
    norm_num
  have hy_not_int : y ∉ interior truncatedQuadrantFinTwo := fun hy_int ↦ by
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hy_int)
    have hmem : y - vecFinTwo_cd (r / 2) 0 ∈ truncatedQuadrantFinTwo :=
      interior_subset <| hball <| by
        rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg,
          EuclideanSpace.norm_eq, Fin.sum_univ_two]
        simp only [vecFinTwo_cd, Real.norm_eq_abs, sq_abs]
        change Real.sqrt ((r / 2) ^ 2 + 0 ^ 2) < r
        rw [zero_pow two_ne_zero, add_zero, Real.sqrt_sq (half_pos hr).le]
        exact half_lt_self hr
    have hsum : 1 ≤ (y - vecFinTwo_cd (r / 2) 0) 0 + (y - vecFinTwo_cd (r / 2) 0) 1 := hmem.2.2
    change 1 ≤ (1 / 2 - r / 2) + (1 / 2 - 0) at hsum
    linarith
  refine ⟨⟨subset_closure hy_mem, hy_not_int⟩, fun z hz ↦ ?_, ?_⟩
  · rw [inner_sub_left, inner_vecFinTwo_cd, inner_vecFinTwo_cd]
    change z 0 * (-1) + z 1 * (-1) - (1 / 2 * (-1) + 1 / 2 * (-1)) ≤ 0
    have hsum := hz.2.2
    linarith
  · rw [inner_vecFinTwo_cd]
    change 1 / 2 * (-1) + 1 / 2 * (-1) = -1
    norm_num

/-- Negative crucial-pair witness: `((1, 1), (0, 0))` is not a crucial pair of
`shiftedQuadrantFinTwo`. -/
theorem not_isCrucialPair_shiftedQuadrantFinTwo_zero :
    ¬ IsCrucialPair shiftedQuadrantFinTwo
      ((EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, 1]) 0 :=
  fun h ↦ h.ne_zero_right rfl

/-- Exact copolarity support-function computation: for `shiftedQuadrantFinTwo`, the unsigned
support function of its copolar at `(1/√2, 1/√2)` equals `(√2)⁻¹`. -/
theorem absPseudoSupportFun_copolar_shiftedQuadrantFinTwo_posDiag :
    let v : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
      ⟨(EuclideanSpace.equiv (Fin 2) ℝ).symm ![(Real.sqrt 2)⁻¹, (Real.sqrt 2)⁻¹], by
        rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]
        have hsq : ((Real.sqrt 2)⁻¹) ^ 2 = (2 : ℝ)⁻¹ := by
          rw [inv_pow, Real.sq_sqrt zero_le_two]
        simp only [Real.norm_eq_abs, sq_abs]
        change Real.sqrt (((Real.sqrt 2)⁻¹) ^ 2 + ((Real.sqrt 2)⁻¹) ^ 2) = 1
        rw [hsq]; norm_num⟩
    absPseudoSupportFun (copolar shiftedQuadrantFinTwo) v.val = (Real.sqrt 2)⁻¹ := by
  intro v
  have hv_om : v ∈ omegaCone nonnegQuadrantFinTwo := by
    rw [mem_omegaCone, mem_interior]
    refine ⟨Metric.ball v.val (1 / (2 * Real.sqrt 2)), fun x hx ↦ ?_, Metric.isOpen_ball,
      Metric.mem_ball_self (by positivity)⟩
    have hc : ∀ i : Fin 2, |x i - v.val i| < 1 / (2 * Real.sqrt 2) := fun i ↦ lt_of_le_of_lt
      (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - v.val) i)
      (by simpa [Metric.mem_ball, dist_eq_norm] using hx)
    have h0 : v.val 0 = (Real.sqrt 2)⁻¹ := rfl
    have h1 : v.val 1 = (Real.sqrt 2)⁻¹ := rfl
    have hsq : 0 < (Real.sqrt 2)⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr zero_lt_two)
    rw [SetLike.mem_coe, mem_nonnegQuadrantFinTwo]
    have hinv : 1 / (2 * Real.sqrt 2) = (Real.sqrt 2)⁻¹ / 2 := by ring
    exact ⟨by linarith [(abs_lt.mp (hc 0)).1, h0, hinv],
      by linarith [(abs_lt.mp (hc 1)).1, h1, hinv]⟩
  rw [absPseudoSupportFun_copolar_eq_inv_pseudoRadialFun salient_nonnegQuadrantFinTwo
    isCPseudoCone_shiftedQuadrantFinTwo hv_om]
  have hrad : pseudoRadialFun shiftedQuadrantFinTwo v.val = Real.sqrt 2 := by
    have hset : {r : ℝ | 0 < r ∧ r • v.val ∈ shiftedQuadrantFinTwo} = Set.Ici (Real.sqrt 2) := by
      ext r
      simp only [mem_ofPred_eq, mem_shiftedQuadrantFinTwo, PiLp.smul_apply, smul_eq_mul,
        Set.mem_Ici]
      have h0 : v.val 0 = (Real.sqrt 2)⁻¹ := rfl
      have h1 : v.val 1 = (Real.sqrt 2)⁻¹ := rfl
      rw [h0, h1]
      have hsq : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
      constructor
      · rintro ⟨_, hr0, _⟩
        have hmul : 1 * Real.sqrt 2 ≤ r := (le_mul_inv_iff₀ hsq).mp (by linarith)
        simpa using hmul
      · intro hr
        have hpos : 0 < r := hsq.trans_le hr
        have hmul : 1 ≤ r * (Real.sqrt 2)⁻¹ := (le_mul_inv_iff₀ hsq).mpr (by simpa using hr)
        exact ⟨hpos, hmul, hmul⟩
    rw [pseudoRadialFun_def, hset, csInf_Ici]
  rw [hrad]

end EuclideanFinTwoWitnesses

end Convex
