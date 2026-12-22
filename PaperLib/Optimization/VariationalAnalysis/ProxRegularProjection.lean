/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.VariationalAnalysis.ProxRegularSet
public import Mathlib.Analysis.InnerProductSpace.l2Space

import PaperLib.Optimization.VariationalAnalysis.AsplundRenorming
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Metric Projections onto Prox-Regular Sets in Hilbert Spaces

Extension of the Poliquin–Rockafellar–Thibault local single-valuedness, Lipschitz continuity, and
proximal-normal characterization of `VariationalAnalysis.nearestPts` from finite-dimensional
Euclidean spaces to arbitrary complete real inner product spaces (Bernard–Thibault 2005,
Proposition 4.4), using the Borwein–Preiss smooth variational principle
(`VariationalAnalysis.exists_borwein_preiss_min`) to produce minimizing sequences converging to
local nearest points without compactness:

1. **Hilbert-space prox-regular projection**:
   `IsProxRegularSetAt.exists_proxNormal_nhds_of_complete`,
   `IsProxRegularSetAt.eventually_existsUnique_mem_nearestPts`, and
   `IsProxRegularSetAt.exists_isOpen_existsUnique_mem_nearestPts` on any `[CompleteSpace H]` real
   inner product space.
2. **$C^2$-submanifold specialization**: `IsSubmanifoldAround.exists_unique_nearestPts_nhds`
   yielding an open neighborhood with unique metric projections onto any embedded $C^2$ submanifold.
3. **Infinite-dimensional and sharpness witnesses**: infinite-dimensionality of `ℓ²(ℕ)`
   (`not_finiteDimensional_lp_two_nat`), $C^2$ submanifold structure, prox-regularity, and local
   unique nearest points around `lp.single 2 0 1` on the unit sphere of `ℓ²(ℕ)`, plus failure of
   local unique nearest points at `0` for the non-prox-regular planar union of coordinate axes.

## Main declarations

- `VariationalAnalysis.IsProxRegularSetAt.exists_proxNormal_nhds_of_complete`,
  `VariationalAnalysis.IsProxRegularSetAt.eventually_existsUnique_mem_nearestPts`,
  `VariationalAnalysis.IsProxRegularSetAt.exists_isOpen_existsUnique_mem_nearestPts`,
  `VariationalAnalysis.IsSubmanifoldAround.exists_unique_nearestPts_nhds`.
- `VariationalAnalysis.not_finiteDimensional_lp_two_nat`,
  `VariationalAnalysis.isSubmanifoldAround_sphere_lp_two_nat`,
  `VariationalAnalysis.isProxRegularSetAt_sphere_lp_two_nat`,
  `VariationalAnalysis.exists_unique_nearestPts_nhds_sphere_lp_two_nat`,
  `VariationalAnalysis.not_exists_unique_nearestPts_nhds_nonconvexCorner_zero`.

## Source correspondence

- F. Bernard and L. Thibault, *Prox-regular functions in Hilbert spaces*, J. Math. Anal. Appl.
  303(1) (2005), 1–14.
- R. A. Poliquin, R. T. Rockafellar, and L. Thibault, *Local differentiability of distance
  functions*, Trans. Amer. Math. Soc. 352(11) (2000), 5231–5249.
- J. M. Borwein and D. Preiss, *A smooth variational principle with applications to
  subdifferentiability and to differentiability of convex functions*, Trans. Amer. Math. Soc.
  303(2) (1987), 517–527.

## References

* Heinz H. Bauschke, Manish Krishan Lal, Xianfu Wang, *Projecting onto rectangular hyperbolic
  paraboloids in Hilbert space*, arXiv:2206.04878 (2022) (source licensed under CC BY 4.0).
-/

public section

open Filter Set
open scoped Topology NNReal InnerProductSpace

namespace VariationalAnalysis

/-! ### Private Helpers -/

private lemma innerSL_toDual_symm {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (ξ : H →L[ℝ] ℝ) :
    innerSL ℝ ((InnerProductSpace.toDual ℝ H).symm ξ) = ξ := by
  have h : innerSL ℝ ((InnerProductSpace.toDual ℝ H).symm ξ) =
      InnerProductSpace.toDual ℝ H ((InnerProductSpace.toDual ℝ H).symm ξ) := by
    ext v; rfl
  rw [h, LinearIsometryEquiv.apply_symm_apply]

private lemma hasFDerivAt_half_norm_sq_sub {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (u x : H) :
    HasFDerivAt (fun y : H ↦ (1 / 2 : ℝ) * ‖y - u‖ ^ 2) (innerSL ℝ (x - u)) x := by
  have h1 : HasFDerivAt (fun w : H ↦ ‖w‖ ^ 2) ((2 : ℕ) • innerSL ℝ (x - u)) (x - u) :=
    (hasStrictFDerivAt_norm_sq (x - u)).hasFDerivAt
  have h2 := (h1.comp x ((hasFDerivAt_id x).sub_const u)).const_mul (1 / 2 : ℝ)
  refine h2.congr_fderiv ?_
  ext v
  simp [smul_eq_mul, nsmul_eq_mul]

private lemma lowerSemicontinuous_charIndicator_add_half_norm_sq {H : Type*}
    [NormedAddCommGroup H] {S₀ : Set H} (hS₀ : IsClosed S₀) (u : H) :
    LowerSemicontinuous (fun y : H ↦ charIndicator S₀ y +
      (((1 / 2 : ℝ) * ‖y - u‖ ^ 2 : ℝ) : EReal)) := by
  rw [lowerSemicontinuous_iff_isClosed_preimage]
  intro α
  cases α with
  | top =>
    convert isClosed_univ using 1
    ext y; simp
  | bot =>
    convert isClosed_empty using 1
    ext y
    simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_empty_iff_false, iff_false, not_le]
    refine lt_of_lt_of_le (EReal.bot_lt_coe 0) ?_
    exact add_nonneg (charIndicator_nonneg S₀ y) (EReal.coe_nonneg.2 (by positivity))
  | coe r =>
    have heq : (fun y : H ↦ charIndicator S₀ y + (((1 / 2 : ℝ) * ‖y - u‖ ^ 2 : ℝ) : EReal)) ⁻¹'
        Set.Iic (r : EReal) = S₀ ∩ (fun y : H ↦ (1 / 2 : ℝ) * ‖y - u‖ ^ 2) ⁻¹' Set.Iic r := by
      ext y
      simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_inter_iff]
      by_cases hy : y ∈ S₀
      · simp only [charIndicator_of_mem hy, zero_add, hy, true_and, EReal.coe_le_coe_iff]
      · simp only [charIndicator_of_notMem hy, EReal.top_add_coe, top_le_iff, hy, false_and,
          iff_false]
        exact EReal.coe_ne_top r
    rw [heq]
    exact hS₀.inter (isClosed_Iic.preimage (by fun_prop))

private lemma coercivity_of_normal_ineq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {S S₀ : Set H} {ρ δ : ℝ} (hρ : 0 < ρ)
    (hδ_ρ : ρ * δ ≤ 1 / 4)
    (hineq : ∀ x ∈ S₀, ∀ x' ∈ S₀, ∀ w ∈ innerLimitingNormalCone S x,
      ⟪w, x' - x⟫_ℝ ≤ (ρ / 2) * ‖w‖ * ‖x' - x‖ ^ 2)
    {x₁ x₂ u₁ u₂ : H} (hx₁ : x₁ ∈ S₀) (hx₂ : x₂ ∈ S₀)
    (hn₁ : u₁ - x₁ ∈ innerLimitingNormalCone S x₁) (hbd₁ : ‖u₁ - x₁‖ ≤ 2 * δ)
    (hn₂ : u₂ - x₂ ∈ innerLimitingNormalCone S x₂) (hbd₂ : ‖u₂ - x₂‖ ≤ 2 * δ) :
    ‖x₁ - x₂‖ ≤ 2 * ‖u₁ - u₂‖ := by
  by_cases hxeq : x₁ = x₂
  · simp [hxeq]
  · have hx_pos : 0 < ‖x₁ - x₂‖ := norm_pos_iff.2 (sub_ne_zero.2 hxeq)
    have h1 : ⟪u₁ - x₁, x₂ - x₁⟫_ℝ ≤ (1 / 4) * ‖x₁ - x₂‖ ^ 2 := by
      calc ⟪u₁ - x₁, x₂ - x₁⟫_ℝ ≤ (ρ / 2) * (2 * δ) * ‖x₂ - x₁‖ ^ 2 :=
            (hineq x₁ hx₁ x₂ hx₂ _ hn₁).trans (by gcongr)
        _ = (ρ * δ) * ‖x₁ - x₂‖ ^ 2 := by rw [norm_sub_rev x₂ x₁]; ring
        _ ≤ (1 / 4) * ‖x₁ - x₂‖ ^ 2 := mul_le_mul_of_nonneg_right hδ_ρ (sq_nonneg _)
    have h2 : -⟪u₂ - x₂, x₂ - x₁⟫_ℝ ≤ (1 / 4) * ‖x₁ - x₂‖ ^ 2 := by
      rw [← inner_neg_right, neg_sub]
      calc ⟪u₂ - x₂, x₁ - x₂⟫_ℝ ≤ (ρ / 2) * (2 * δ) * ‖x₁ - x₂‖ ^ 2 :=
            (hineq x₂ hx₂ x₁ hx₁ _ hn₂).trans (by gcongr)
        _ = (ρ * δ) * ‖x₁ - x₂‖ ^ 2 := by ring
        _ ≤ (1 / 4) * ‖x₁ - x₂‖ ^ 2 := mul_le_mul_of_nonneg_right hδ_ρ (sq_nonneg _)
    have hsum : ⟪(u₁ - x₁) - (u₂ - x₂), x₂ - x₁⟫_ℝ ≤ (1 / 2) * ‖x₁ - x₂‖ ^ 2 := by
      rw [inner_sub_left]; linarith
    have hexp : ⟪(u₁ - x₁) - (u₂ - x₂), x₂ - x₁⟫_ℝ =
        -⟪u₁ - u₂, x₁ - x₂⟫_ℝ + ‖x₁ - x₂‖ ^ 2 := by
      rw [show (u₁ - x₁) - (u₂ - x₂) = (u₁ - u₂) - (x₁ - x₂) by abel,
        show x₂ - x₁ = -(x₁ - x₂) by abel, inner_neg_right, inner_sub_left,
        real_inner_self_eq_norm_sq]; ring
    have hsq : (1 / 2) * ‖x₁ - x₂‖ ^ 2 ≤ ‖u₁ - u₂‖ * ‖x₁ - x₂‖ := by
      linarith [real_inner_le_norm (u₁ - u₂) (x₁ - x₂)]
    rw [sq, ← mul_assoc] at hsq
    linarith [le_of_mul_le_mul_right hsq hx_pos]

private lemma exists_mem_nearestPts_of_normal_ineq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {S : Set H} {xBar : H} {R ρ : ℝ}
    (hR : 0 < R) (hρ : 0 < ρ) (hxBar : xBar ∈ S)
    (hS₀_cl : IsClosed (S ∩ Metric.closedBall xBar R))
    (hineq : ∀ x ∈ S ∩ Metric.closedBall xBar R, ∀ x' ∈ S ∩ Metric.closedBall xBar R,
      ∀ w ∈ innerLimitingNormalCone S x, ⟪w, x' - x⟫_ℝ ≤ (ρ / 2) * ‖w‖ * ‖x' - x‖ ^ 2)
    {u : H} (hu : u ∈ Metric.ball xBar (min (R / 4) (1 / (8 * ρ)))) :
    (nearestPts (S ∩ Metric.closedBall xBar R) u).Nonempty := by
  let S₀ : Set H := S ∩ Metric.closedBall xBar R
  let δ : ℝ := min (R / 4) (1 / (8 * ρ))
  have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
  have hδ_R : δ ≤ R / 4 := min_le_left _ _
  have hδ_ρ : ρ * δ ≤ 1 / 4 := by
    calc ρ * δ ≤ ρ * (1 / (8 * ρ)) := mul_le_mul_of_nonneg_left (min_le_right _ _) hρ.le
      _ = 1 / 8 := by field_simp [hρ.ne']
      _ ≤ 1 / 4 := by norm_num
  have hxBar_S₀ : xBar ∈ S₀ := ⟨hxBar, Metric.mem_closedBall_self hR.le⟩
  let f : H → ℝ := fun y ↦ (1 / 2 : ℝ) * ‖y - u‖ ^ 2
  let Φ : H → EReal := fun y ↦ charIndicator S₀ y + (f y : EReal)
  let A : Set ℝ := f '' S₀
  have hA_ne : A.Nonempty := ⟨f xBar, xBar, hxBar_S₀, rfl⟩
  have hA_bdd : BddBelow A := ⟨0, by rintro _ ⟨y, _, rfl⟩; dsimp [f]; positivity⟩
  let m : ℝ := sInf A
  have hm_le_f : ∀ y ∈ S₀, m ≤ f y := fun y hy ↦ csInf_le hA_bdd ⟨y, hy, rfl⟩
  have hm_bdd : ∀ y : H, (m : EReal) ≤ Φ y := fun y ↦ by
    by_cases hy : y ∈ S₀
    · simp only [Φ, charIndicator_of_mem hy, zero_add, EReal.coe_le_coe_iff]
      exact hm_le_f y hy
    · simp only [Φ, charIndicator_of_notMem hy, EReal.top_add_coe]
      exact le_top
  have hm_xBar : m ≤ f xBar := hm_le_f xBar hxBar_S₀
  have hΦ_lsc : LowerSemicontinuous Φ :=
    lowerSemicontinuous_charIndicator_add_half_norm_sq hS₀_cl u
  let ε : ℕ → ℝ := fun k ↦ min (δ ^ 2 / 8) ((1 / 16 : ℝ) ^ (k + 1))
  have hε_pos : ∀ k, 0 < ε k := fun k ↦ lt_min (by positivity) (by positivity)
  let lam : ℕ → ℝ := fun k ↦ (64 / 3 : ℝ) * Real.sqrt (ε k)
  have hlam_pos : ∀ k, 0 < lam k := fun k ↦ by
    dsimp [lam]; exact mul_pos (by norm_num) (Real.sqrt_pos.2 (hε_pos k))
  have hstep : ∀ k : ℕ, ∃ (yBar : H) (g : H),
      yBar ∈ S₀ ∧ f yBar ≤ m + ε k ∧
        (u - g) - yBar ∈ innerLimitingNormalCone S yBar ∧
        ‖g‖ ≤ (1 / 2 : ℝ) * Real.sqrt (ε k) ∧
        ‖(u - g) - yBar‖ ≤ 2 * δ := fun k ↦ by
    obtain ⟨_, ⟨y₀, hy₀_S₀, rfl⟩, hy₀_lt⟩ :=
      exists_lt_of_csInf_lt hA_ne (show m < m + ε k by linarith [hε_pos k])
    have hy₀_top : Φ y₀ ≠ ⊤ := by
      simp [Φ, charIndicator_of_mem hy₀_S₀, EReal.coe_ne_top]
    have hΦ_min : ∀ y : H, Φ y₀ ≤ Φ y + ((ε k : ℝ) : EReal) := fun y ↦ by
      by_cases hy : y ∈ S₀
      · simp only [Φ, charIndicator_of_mem hy₀_S₀, charIndicator_of_mem hy, zero_add,
          ← EReal.coe_add, EReal.coe_le_coe_iff]
        linarith [hm_le_f y hy]
      · simp [Φ, charIndicator_of_notMem hy]
    obtain ⟨yBar, ψ, g, _, hψ_nn, hΦ_y₀, hΦ_gmin, hψ_deriv, hg_norm⟩ :=
      exists_borwein_preiss_min (N := fun y : H ↦ ‖y‖) (c₁ := 1) (c₂ := 1) zero_lt_one
        zero_lt_one (fun y ↦ ⟨by rw [one_mul], by rw [one_mul]⟩) norm_zero norm_neg norm_add_le
        (fun y ↦ (hasStrictFDerivAt_norm_sq y).differentiableAt) hΦ_lsc ⟨m, hm_bdd⟩
        (hε_pos k) (hlam_pos k) hy₀_top hΦ_min
    have hyBar_S₀ : yBar ∈ S₀ := by
      by_contra hnot
      have htop_le : (⊤ : EReal) ≤ (f y₀ : EReal) := by
        calc (⊤ : EReal) = Φ yBar + (ψ yBar : EReal) := by
              simp [Φ, charIndicator_of_notMem hnot]
          _ ≤ Φ y₀ := hΦ_y₀
          _ = (f y₀ : EReal) := by simp [Φ, charIndicator_of_mem hy₀_S₀]
      exact EReal.coe_ne_top (f y₀) (top_le_iff.1 htop_le)
    have hf_yBar_le : f yBar ≤ m + ε k := by
      have hle1 : (f yBar : EReal) ≤ (f yBar : EReal) + (ψ yBar : EReal) :=
        le_add_of_nonneg_right (EReal.coe_nonneg.2 hψ_nn)
      have hle2 : (f yBar : EReal) + (ψ yBar : EReal) ≤ (f y₀ : EReal) := by
        simpa [Φ, charIndicator_of_mem hyBar_S₀, charIndicator_of_mem hy₀_S₀] using hΦ_y₀
      have hreal : f yBar ≤ f y₀ := EReal.coe_le_coe_iff.1 (hle1.trans hle2)
      linarith
    have hu_xBar_lt : ‖u - xBar‖ < δ := by
      rw [← dist_eq_norm]
      exact Metric.mem_ball.1 hu
    have hf_xBar_lt : f xBar < (1 / 2 : ℝ) * δ ^ 2 := by
      dsimp [f]
      have hsq : ‖xBar - u‖ ^ 2 < δ ^ 2 := by
        rw [norm_sub_rev]
        exact pow_lt_pow_left₀ hu_xBar_lt (norm_nonneg _) (by decide)
      linarith
    have hε_δ : ε k ≤ δ ^ 2 / 8 := min_le_left _ _
    have hyBar_u_lt : ‖yBar - u‖ < (5 / 4 : ℝ) * δ := by
      have hsq_lt : ‖yBar - u‖ ^ 2 < ((5 / 4 : ℝ) * δ) ^ 2 := by
        have h1 : (1 / 2 : ℝ) * ‖yBar - u‖ ^ 2 < (5 / 8 : ℝ) * δ ^ 2 := by
          change f yBar < (5 / 8 : ℝ) * δ ^ 2
          linarith
        have h2 : (5 / 4 : ℝ) * δ ^ 2 < ((5 / 4 : ℝ) * δ) ^ 2 := by
          nlinarith [sq_pos_of_pos hδ_pos]
        linarith
      nlinarith [norm_nonneg (yBar - u)]
    have hyBar_xBar_lt : ‖yBar - xBar‖ < R := by
      calc ‖yBar - xBar‖ ≤ ‖yBar - u‖ + ‖u - xBar‖ := by
            rw [show yBar - xBar = (yBar - u) + (u - xBar) by abel]
            exact norm_add_le _ _
        _ < (5 / 4 : ℝ) * δ + δ := add_lt_add hyBar_u_lt hu_xBar_lt
        _ = (9 / 4 : ℝ) * δ := by ring
        _ ≤ (9 / 4 : ℝ) * (R / 4) := by gcongr
        _ < R := by linarith
    have hloc_min : IsLocalMinOn (fun y : H ↦ f y + ψ y) S yBar := by
      dsimp only [IsLocalMinOn, IsMinFilter]
      rw [eventually_nhdsWithin_iff]
      have hyBar_B : yBar ∈ Metric.ball xBar R := by
        rw [Metric.mem_ball, dist_eq_norm]; exact hyBar_xBar_lt
      filter_upwards [Metric.isOpen_ball.mem_nhds hyBar_B] with y hyB hyS
      have hy_S₀ : y ∈ S₀ := ⟨hyS, Metric.ball_subset_closedBall hyB⟩
      have hmin := hΦ_gmin y
      simpa [Φ, charIndicator_of_mem hyBar_S₀, charIndicator_of_mem hy_S₀, ← EReal.coe_add,
        EReal.coe_le_coe_iff] using hmin
    let z : H := (InnerProductSpace.toDual ℝ H).symm g
    have hz_norm : ‖z‖ = ‖g‖ := LinearIsometryEquiv.norm_map _ g
    have hz_dual : innerSL ℝ z = g := innerSL_toDual_symm g
    have hg_half : ‖g‖ ≤ (1 / 2 : ℝ) * Real.sqrt (ε k) := by
      refine hg_norm.trans_eq ?_
      have hrt : 0 < Real.sqrt (ε k) := Real.sqrt_pos.2 (hε_pos k)
      have hsq : Real.sqrt (ε k) * Real.sqrt (ε k) = ε k := Real.mul_self_sqrt (hε_pos k).le
      dsimp [lam]
      field_simp [hrt.ne']
      linarith
    have hg_lt_δ : ‖g‖ < (1 / 4 : ℝ) * δ := by
      have hsq_le : ((1 / 2 : ℝ) * Real.sqrt (ε k)) ^ 2 < ((1 / 4 : ℝ) * δ) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (hε_pos k).le]
        nlinarith [hδ_pos]
      have hsqrt_le : (1 / 2 : ℝ) * Real.sqrt (ε k) < (1 / 4 : ℝ) * δ := by
        nlinarith [Real.sqrt_nonneg (ε k)]
      exact hg_half.trans_lt hsqrt_le
    have hderiv_sum :
        HasFDerivAt (fun y : H ↦ f y + ψ y) (innerSL ℝ (yBar - u + z)) yBar := by
      have h := (hasFDerivAt_half_norm_sq_sub u yBar).add hψ_deriv
      refine h.congr_fderiv ?_
      rw [map_add, hz_dual]
    have hfn : (u - z) - yBar ∈ innerFrechetNormalCone S yBar := by
      rw [mem_innerFrechetNormalCone_iff]
      have hneg := neg_mem_frechetNormalCone_of_isLocalMinOn_hasFDerivAt hyBar_S₀.1 hloc_min
        hderiv_sum
      have heq : innerSL ℝ ((u - z) - yBar) = -innerSL ℝ (yBar - u + z) := by
        rw [← map_neg]; congr 1; abel
      rwa [heq]
    have hbd_v : ‖(u - z) - yBar‖ ≤ 2 * δ := by
      have h1 : ‖(u - z) - yBar‖ = ‖(yBar - u) + z‖ := by
        rw [← norm_neg]; congr 1; abel
      rw [h1]
      exact ((norm_add_le (yBar - u) z).trans_lt
        (add_lt_add hyBar_u_lt (hz_norm ▸ hg_lt_δ))).le.trans (by linarith)
    exact ⟨yBar, z, hyBar_S₀, hf_yBar_le,
      innerFrechetNormalCone_subset_innerLimitingNormalCone S yBar hfn, hz_norm ▸ hg_half, hbd_v⟩
  choose yBar z hyBar_S₀ hf_yBar_le hfn hz_le hbd_v using hstep
  have hz_pow : ∀ k, ‖z k‖ ≤ (1 / 2 : ℝ) * (1 / 4 : ℝ) ^ (k + 1) := fun k ↦ by
    refine (hz_le k).trans ?_
    have hε_pow : ε k ≤ (1 / 16 : ℝ) ^ (k + 1) := min_le_right _ _
    have hsq : ((1 / 2 : ℝ) * Real.sqrt (ε k)) ^ 2 ≤ ((1 / 2 : ℝ) * (1 / 4 : ℝ) ^ (k + 1)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (hε_pos k).le, mul_pow, ← pow_mul, mul_comm (k + 1) 2, pow_mul]
      norm_num
      linarith
    nlinarith [Real.sqrt_nonneg (ε k), show (0 : ℝ) ≤ (1 / 4 : ℝ) ^ (k + 1) by positivity]
  have hyBar_cauchy : CauchySeq yBar := by
    rw [Metric.cauchySeq_iff]
    intro η hη
    have hpow_lim : Tendsto (fun k : ℕ ↦ (1 / 4 : ℝ) ^ (k + 1)) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
        (tendsto_add_atTop_nat 1)
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hpow_lim (η / 3) (by positivity)
    refine ⟨N, fun k hk j hj ↦ ?_⟩
    have hk_lt : (1 / 4 : ℝ) ^ (k + 1) < η / 3 := by
      simpa [Real.dist_eq, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (1 / 4 : ℝ) ^ (k + 1))]
        using hN k hk
    have hj_lt : (1 / 4 : ℝ) ^ (j + 1) < η / 3 := by
      simpa [Real.dist_eq, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (1 / 4 : ℝ) ^ (j + 1))]
        using hN j hj
    have hco : ‖yBar k - yBar j‖ ≤ 2 * ‖(u - z k) - (u - z j)‖ :=
      coercivity_of_normal_ineq hρ hδ_ρ hineq (hyBar_S₀ k) (hyBar_S₀ j) (hfn k) (hbd_v k)
        (hfn j) (hbd_v j)
    have hdiff : ‖(u - z k) - (u - z j)‖ ≤ ‖z k‖ + ‖z j‖ := by
      rw [show (u - z k) - (u - z j) = z j - z k by abel, add_comm]
      exact norm_sub_le (z j) (z k)
    rw [dist_eq_norm]
    calc ‖yBar k - yBar j‖ ≤ 2 * (‖z k‖ + ‖z j‖) := hco.trans (by gcongr)
      _ ≤ (1 / 4 : ℝ) ^ (k + 1) + (1 / 4 : ℝ) ^ (j + 1) := by linarith [hz_pow k, hz_pow j]
      _ < η / 3 + η / 3 := add_lt_add hk_lt hj_lt
      _ < η := by linarith
  obtain ⟨p, hp_lim⟩ := cauchySeq_tendsto_of_complete hyBar_cauchy
  have hp_S₀ : p ∈ S₀ := hS₀_cl.mem_of_tendsto hp_lim (Eventually.of_forall hyBar_S₀)
  have hf_cont : Continuous f := by fun_prop
  have hε_lim : Tendsto (fun k : ℕ ↦ m + ε k) atTop (𝓝 m) := by
    have hpow_lim : Tendsto (fun k : ℕ ↦ (1 / 16 : ℝ) ^ (k + 1)) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
        (tendsto_add_atTop_nat 1)
    have hε0 : Tendsto ε atTop (𝓝 0) :=
      squeeze_zero (fun k ↦ (hε_pos k).le) (fun _ ↦ min_le_right _ _) hpow_lim
    simpa using tendsto_const_nhds.add hε0
  have hfp_le : f p ≤ m :=
    le_of_tendsto_of_tendsto (hf_cont.continuousAt.tendsto.comp hp_lim) hε_lim
      (Eventually.of_forall hf_yBar_le)
  refine ⟨p, mem_nearestPts_iff.2 ⟨hp_S₀, fun w hw ↦ ?_⟩⟩
  have hsq : ‖p - u‖ ^ 2 ≤ ‖w - u‖ ^ 2 := by
    have hfpw : f p ≤ f w := hfp_le.trans (hm_le_f w hw)
    dsimp [f] at hfpw; linarith
  rw [dist_eq_norm, dist_eq_norm, norm_sub_rev u p, norm_sub_rev u w]
  nlinarith [norm_nonneg (p - u), norm_nonneg (w - u)]

/-! ### 1. Hilbert-Space Prox-Regular Projections -/

section HilbertProxRegular

/-- **Bernard–Thibault / Poliquin–Rockafellar–Thibault local Lipschitz metric projection and
proximal-normal characterization** in a complete real inner product space: if `S` is prox-regular
at `xBar` (without assuming `S` is globally closed or `H` is finite-dimensional), then on an open
neighborhood `V` of `xBar`, `nearestPts S u = {P u}` for an `L`-Lipschitz map `P` sending `V` into
`S ∩ V` such that `v - x ∈ innerLimitingNormalCone S x ↔ x = P v` for all `x ∈ S ∩ V` and
`v ∈ V`. -/
theorem IsProxRegularSetAt.exists_proxNormal_nhds_of_complete {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {S : Set H} {xBar : H}
    (hS : IsProxRegularSetAt S xBar) :
    ∃ (V : Set H) (L : ℝ≥0) (P : H → H),
      IsOpen V ∧ xBar ∈ V ∧
        (∀ u ∈ V, nearestPts S u = {P u}) ∧
        LipschitzOnWith L P V ∧
        (∀ u ∈ V, P u ∈ S ∩ V) ∧
        (∀ x ∈ S ∩ V, ∀ v ∈ V, v - x ∈ innerLimitingNormalCone S x ↔ x = P v) := by
  obtain ⟨r₀, hr₀, hcl₀⟩ := hS.isLocallyClosed
  obtain ⟨ε₁, hε₁, ρ₀, hρ₀, hineq₀⟩ :=
    (isProxRegularSetAt_iff_normal_ineq_of_isLocallyClosed hS.1 ⟨r₀, hr₀, hcl₀⟩).1 hS
  let ρ : ℝ := ρ₀ + 1
  have hρ_pos : 0 < ρ := by dsimp [ρ]; linarith
  let R : ℝ := min r₀ ε₁
  have hR_pos : 0 < R := lt_min hr₀ hε₁
  let S₀ : Set H := S ∩ Metric.closedBall xBar R
  have hS₀_cl : IsClosed S₀ := by
    rw [show S₀ = (S ∩ Metric.closedBall xBar r₀) ∩ Metric.closedBall xBar R by
      ext z; simp only [S₀, mem_inter_iff, Metric.mem_closedBall]
      exact ⟨fun ⟨hzS, hzR⟩ ↦ ⟨⟨hzS, hzR.trans (min_le_left _ _)⟩, hzR⟩,
        fun ⟨⟨hzS, _⟩, hzR⟩ ↦ ⟨hzS, hzR⟩⟩]
    exact hcl₀.inter Metric.isClosed_closedBall
  have hineq : ∀ x ∈ S₀, ∀ x' ∈ S₀, ∀ w ∈ innerLimitingNormalCone S x,
      ⟪w, x' - x⟫_ℝ ≤ (ρ / 2) * ‖w‖ * ‖x' - x‖ ^ 2 := fun x hx x' hx' w hw ↦
    (hineq₀ x ⟨hx.1, (Metric.mem_closedBall.1 hx.2).trans (min_le_right _ _)⟩
      x' ⟨hx'.1, (Metric.mem_closedBall.1 hx'.2).trans (min_le_right _ _)⟩ w hw).trans
      (by dsimp [ρ]; nlinarith [norm_nonneg w, sq_nonneg ‖x' - x‖])
  let δ : ℝ := min (R / 4) (1 / (8 * ρ))
  have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
  have hδ_ρ : ρ * δ ≤ 1 / 4 := by
    calc ρ * δ ≤ ρ * (1 / (8 * ρ)) := mul_le_mul_of_nonneg_left (min_le_right _ _) hρ_pos.le
      _ = 1 / 8 := by field_simp [hρ_pos.ne']
      _ ≤ 1 / 4 := by norm_num
  let W : Set H := Metric.ball xBar δ
  have hnearest_eq : ∀ u ∈ W, nearestPts S u = nearestPts S₀ u := fun u hu ↦ by
    have hu_lt : dist u xBar < R / 4 := (Metric.mem_ball.1 hu).trans_le (min_le_left _ _)
    ext p; simp only [mem_nearestPts_iff]
    refine ⟨fun ⟨hpS, hmin⟩ ↦ ⟨⟨hpS, ?_⟩, fun z hz ↦ hmin z hz.1⟩,
      fun ⟨⟨hpS, _⟩, hmin⟩ ↦ ⟨hpS, fun z hzS ↦ ?_⟩⟩
    · rw [Metric.mem_closedBall]
      exact ((dist_triangle p u xBar).trans_lt (by
        rw [dist_comm p u]; linarith [hmin xBar hS.1])).le
    · by_cases hzR : z ∈ Metric.closedBall xBar R
      · exact hmin z ⟨hzS, hzR⟩
      · have hz_gt : R < dist z xBar := not_le.1 (Metric.mem_closedBall.not.1 hzR)
        have hpx := hmin xBar ⟨hS.1, Metric.mem_closedBall_self hR_pos.le⟩
        have htri := dist_triangle z u xBar; rw [dist_comm z u] at htri; linarith
  classical
  let P : H → H := fun u ↦ if h : (nearestPts S u).Nonempty then h.some else u
  have hP_W : ∀ u ∈ W, nearestPts S u = {P u} ∧ P u ∈ S₀ ∧ ‖u - P u‖ ≤ 2 * δ := fun u hu ↦ by
    obtain ⟨q₀, hq₀⟩ := exists_mem_nearestPts_of_normal_ineq hR_pos hρ_pos hS.1 hS₀_cl hineq hu
    have hq₀_S : (nearestPts S u).Nonempty := ⟨q₀, (hnearest_eq u hu).symm ▸ hq₀⟩
    have hbd_pt : ∀ p ∈ nearestPts S u, ‖u - p‖ ≤ 2 * δ := fun p hp ↦ by
      have := hp.2 xBar hS.1; have hu_δ := Metric.mem_ball.1 hu; rw [← dist_eq_norm]; linarith
    have hsub_u : (nearestPts S u).Subsingleton := fun p₁ hp₁ p₂ hp₂ ↦ by
      have h0 := coercivity_of_normal_ineq hρ_pos hδ_ρ hineq
        (((hnearest_eq u hu) ▸ hp₁).1) (((hnearest_eq u hu) ▸ hp₂).1)
        (innerFrechetNormalCone_subset_innerLimitingNormalCone S p₁
          (sub_mem_innerFrechetNormalCone_of_mem_nearestPts hp₁)) (hbd_pt p₁ hp₁)
        (innerFrechetNormalCone_subset_innerLimitingNormalCone S p₂
          (sub_mem_innerFrechetNormalCone_of_mem_nearestPts hp₂)) (hbd_pt p₂ hp₂)
      rw [sub_self, norm_zero, mul_zero] at h0; exact sub_eq_zero.1 (norm_le_zero_iff.1 h0)
    have hPu_mem : P u ∈ nearestPts S u := by
      simp only [P, hq₀_S, ↓reduceDIte]; exact hq₀_S.some_mem
    exact ⟨Subset.antisymm (fun y hy ↦ mem_singleton_iff.2 (hsub_u hy hPu_mem))
      (singleton_subset_iff.2 hPu_mem), ((hnearest_eq u hu) ▸ hPu_mem).1, hbd_pt _ hPu_mem⟩
  have hP_lip_W : LipschitzOnWith 2 P W :=
    LipschitzOnWith.of_dist_le_mul fun u₁ hu₁ u₂ hu₂ ↦ by
      obtain ⟨hs₁, hS₀₁, hbd₁⟩ := hP_W u₁ hu₁; obtain ⟨hs₂, hS₀₂, hbd₂⟩ := hP_W u₂ hu₂
      rw [NNReal.coe_ofNat, dist_eq_norm, dist_eq_norm]
      exact coercivity_of_normal_ineq hρ_pos hδ_ρ hineq hS₀₁ hS₀₂
        (innerFrechetNormalCone_subset_innerLimitingNormalCone S _
          (sub_mem_innerFrechetNormalCone_of_mem_nearestPts (hs₁ ▸ mem_singleton _))) hbd₁
        (innerFrechetNormalCone_subset_innerLimitingNormalCone S _
          (sub_mem_innerFrechetNormalCone_of_mem_nearestPts (hs₂ ▸ mem_singleton _))) hbd₂
  let V : Set H := W ∩ P ⁻¹' W
  have hV_open : IsOpen V :=
    hP_lip_W.continuousOn.isOpen_inter_preimage Metric.isOpen_ball Metric.isOpen_ball
  have hxBar_W : xBar ∈ W := Metric.mem_ball_self hδ_pos
  have hPxBar : P xBar = xBar := (singleton_eq_singleton_iff.1
    ((nearestPts_eq_singleton_of_mem hS.1).symm.trans (hP_W xBar hxBar_W).1)).symm
  refine ⟨V, 2, P, hV_open, ⟨hxBar_W, by simp [hPxBar, hxBar_W]⟩, fun u hu ↦ (hP_W u hu.1).1,
    hP_lip_W.mono inter_subset_left, fun u hu ↦ ?_, fun x hx v hv ↦ ?_⟩
  · have hPu_S : P u ∈ S := ((hP_W u hu.1).2.1).1
    have hPPu : P (P u) = P u := (singleton_eq_singleton_iff.1
      ((nearestPts_eq_singleton_of_mem hPu_S).symm.trans (hP_W (P u) hu.2).1)).symm
    exact ⟨hPu_S, hu.2, by change P (P u) ∈ W; rw [hPPu]; exact hu.2⟩
  · refine ⟨fun hnorm ↦ ?_, fun heq ↦ ?_⟩
    · obtain ⟨hs_v, hS₀_v, hbd_v⟩ := hP_W v hv.1
      have hx_S₀ : x ∈ S₀ := ⟨hx.1, Metric.mem_closedBall.2 <|
        (Metric.mem_ball.1 hx.2.1).le.trans ((min_le_left _ _).trans (by linarith))⟩
      have hvx_bd : ‖v - x‖ ≤ 2 * δ := (norm_sub_le_norm_sub_add_norm_sub v xBar x).trans <| by
        have h1 : ‖v - xBar‖ ≤ δ := by simpa [dist_eq_norm] using (Metric.mem_ball.1 hv.1).le
        have h2 : ‖xBar - x‖ ≤ δ := by
          rw [norm_sub_rev]; simpa [dist_eq_norm] using (Metric.mem_ball.1 hx.2.1).le
        linarith
      have h0 := coercivity_of_normal_ineq hρ_pos hδ_ρ hineq hx_S₀ hS₀_v hnorm hvx_bd
        (innerFrechetNormalCone_subset_innerLimitingNormalCone S _
          (sub_mem_innerFrechetNormalCone_of_mem_nearestPts (hs_v ▸ mem_singleton _))) hbd_v
      rw [sub_self, norm_zero, mul_zero] at h0; exact sub_eq_zero.1 (norm_le_zero_iff.1 h0)
    · rw [heq]
      exact innerFrechetNormalCone_subset_innerLimitingNormalCone S _
        (sub_mem_innerFrechetNormalCone_of_mem_nearestPts ((hP_W v hv.1).1 ▸ mem_singleton _))

/-- If `S` is prox-regular at `xBar` in a complete real inner product space, then points
sufficiently close to `xBar` admit a unique nearest point in `S`. -/
theorem IsProxRegularSetAt.eventually_existsUnique_mem_nearestPts {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {S : Set H} {xBar : H}
    (hS : IsProxRegularSetAt S xBar) :
    ∀ᶠ u in 𝓝 xBar, ∃! p, p ∈ nearestPts S u := by
  obtain ⟨V, _, P, hV, hxV, hsing, _, _, _⟩ := hS.exists_proxNormal_nhds_of_complete
  filter_upwards [hV.mem_nhds hxV] with u hu
  rw [hsing u hu]
  exact ⟨P u, mem_singleton _, fun _ h ↦ h⟩

/-- If `S` is prox-regular at `xBar` in a complete real inner product space, then there exists an
open neighborhood `V` of `xBar` on which every point admits a unique nearest point in `S`. -/
theorem IsProxRegularSetAt.exists_isOpen_existsUnique_mem_nearestPts {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {S : Set H} {xBar : H}
    (hS : IsProxRegularSetAt S xBar) :
    ∃ V : Set H, IsOpen V ∧ xBar ∈ V ∧ ∀ u ∈ V, ∃! p, p ∈ nearestPts S u := by
  obtain ⟨V, _, P, hV, hxV, hsing, _, _, _⟩ := hS.exists_proxNormal_nhds_of_complete
  exact ⟨V, hV, hxV, fun u hu ↦ by rw [hsing u hu]; exact ⟨P u, mem_singleton _, fun _ h ↦ h⟩⟩

/-- In a complete real inner product space, every embedded $C^2$ submanifold `M` around `x` admits
an open neighborhood of `x` on which every point has a unique nearest point in `M`. -/
theorem IsSubmanifoldAround.exists_unique_nearestPts_nhds {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {M : Set H} {x : H}
    (hM : IsSubmanifoldAround 2 M x) :
    ∃ V : Set H, IsOpen V ∧ x ∈ V ∧ ∀ u ∈ V, ∃! p, p ∈ nearestPts M u :=
  hM.isProxRegularSetAt.exists_isOpen_existsUnique_mem_nearestPts

end HilbertProxRegular

/-! ### 2. Infinite-Dimensional and Sharpness Witnesses -/

section Witnesses

/-- The Hilbert sequence space `ℓ²(ℕ) = lp (fun _ : ℕ ↦ ℝ) 2` is not finite-dimensional. -/
theorem not_finiteDimensional_lp_two_nat :
    ¬ FiniteDimensional ℝ (lp (fun _ : ℕ ↦ ℝ) 2) := by
  intro hfin
  let e : ℕ → lp (fun _ : ℕ ↦ ℝ) 2 := fun n ↦ lp.single 2 n (1 : ℝ)
  have hli : LinearIndependent ℝ e := by
    rw [linearIndependent_iff]
    intro l hl
    ext m
    have hcoord : (Finsupp.linearCombination ℝ e l) m = 0 := by rw [hl]; rfl
    rw [Finsupp.linearCombination_apply, Finsupp.sum] at hcoord
    simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      e, lp.single_apply] at hcoord
    by_cases hm : m ∈ l.support
    · rw [Finset.sum_eq_single m (fun n _ hnm ↦ by simp [Pi.single_eq_of_ne hnm.symm])
        (fun hm' ↦ absurd hm hm'), Pi.single_eq_same, mul_one] at hcoord
      exact hcoord
    · exact Finsupp.notMem_support_iff.1 hm
  let k : ℕ := Module.finrank ℝ (lp (fun _ : ℕ ↦ ℝ) 2) + 1
  have hli_fin : LinearIndependent ℝ (fun i : Fin k ↦ e i) := hli.comp _ Fin.val_injective
  have hcard := hli_fin.fintype_card_le_finrank
  simp only [Fintype.card_fin] at hcard
  omega

/-- The unit sphere `Metric.sphere (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1` in the infinite-dimensional
Hilbert space `ℓ²(ℕ)` is an embedded $C^2$ submanifold around `lp.single 2 0 1`. -/
theorem isSubmanifoldAround_sphere_lp_two_nat :
    IsSubmanifoldAround 2 (Metric.sphere (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1)
      (lp.single 2 0 (1 : ℝ)) := by
  let H := lp (fun _ : ℕ ↦ ℝ) 2
  let E1 := EuclideanSpace ℝ (Fin 1)
  let e₀ : H := lp.single 2 0 (1 : ℝ)
  let S : Set H := Metric.sphere (0 : H) 1
  let V : Set H := {0}ᶜ
  let ι1 : ℝ →L[ℝ] E1 :=
    ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) (EuclideanSpace.single 0 (1 : ℝ))
  let φ : H → ℝ := fun z ↦ ‖z‖ ^ 2 - 1
  let Ψ : H → E1 := fun z ↦ ι1 (φ z)
  have he₀_norm : ‖e₀‖ = 1 := by
    rw [show e₀ = lp.single 2 0 (1 : ℝ) from rfl, lp.norm_single (by norm_num : (0 : ENNReal) < 2),
      norm_one]
  have he₀_S : e₀ ∈ S := by simp [S, he₀_norm]
  have he₀_V : e₀ ∈ V := by
    rw [mem_compl_iff, mem_singleton_iff]
    intro h0; rw [h0, norm_zero] at he₀_norm; exact zero_ne_one he₀_norm
  have hι1_zero : ∀ r : ℝ, ι1 r = 0 ↔ r = 0 := fun r ↦ by
    rw [show ι1 r = r • PiLp.single 2 (0 : Fin 1) (1 : ℝ) from rfl, smul_eq_zero,
      PiLp.single_eq_zero_iff]
    simp
  have hφ_zero : ∀ z : H, φ z = 0 ↔ z ∈ S := fun z ↦ by
    simp only [φ, S, Metric.mem_sphere, dist_zero_right, sub_eq_zero]
    refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, one_pow]⟩
    have hfac : (‖z‖ - 1) * (‖z‖ + 1) = 0 := by linarith
    rcases mul_eq_zero.1 hfac with hsub | hadd
    · linarith
    · linarith [norm_nonneg z]
  have hφ_cd : ContDiff ℝ 2 φ := (contDiff_norm_sq ℝ).sub contDiff_const
  have hΨ_cd : ContDiffOn ℝ 2 Ψ V := (ι1.contDiff.comp hφ_cd).contDiffOn
  have hSV : S ∩ V = {z ∈ V | Ψ z = 0} := by
    ext z; simp only [Ψ, mem_inter_iff, mem_ofPred_eq, hι1_zero, hφ_zero]; tauto
  have hsurj : ∀ z ∈ V, Function.Surjective (fderiv ℝ Ψ z) := fun z hz y ↦ by
    have hz_ne : z ≠ 0 := mem_compl_singleton_iff.1 hz
    have hz_pos : 0 < ‖z‖ := norm_pos_iff.2 hz_ne
    have hfd : HasFDerivAt Ψ (ι1.comp ((2 : ℕ) • innerSL ℝ z)) z :=
      ι1.hasFDerivAt.comp z ((hasStrictFDerivAt_norm_sq z).hasFDerivAt.sub_const 1)
    rw [hfd.fderiv]
    refine ⟨(y 0 / (2 * ‖z‖ ^ 2)) • z, ?_⟩
    have hval : ((2 : ℕ) • innerSL ℝ z) ((y 0 / (2 * ‖z‖ ^ 2)) • z) = y 0 := by
      simp only [FunLike.coe_smul, Pi.smul_apply, innerSL_apply_apply,
        real_inner_smul_right, real_inner_self_eq_norm_sq, nsmul_eq_mul, Nat.cast_ofNat]
      field_simp [hz_pos.ne']
    rw [ContinuousLinearMap.comp_apply, hval]
    ext i; fin_cases i
    simp only [ι1, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply]
    rw [Fin.zero_eta, WithLp.ofLp_smul, Pi.smul_apply,
      show EuclideanSpace.single (0 : Fin 1) (1 : ℝ) = PiLp.single 2 0 1 from rfl,
      PiLp.ofLp_single, Pi.single_eq_same, smul_eq_mul, mul_one]
  exact ⟨he₀_S, 1, V, Ψ, isClosed_singleton.isOpen_compl, he₀_V, hΨ_cd, hSV, hsurj⟩

/-- The unit sphere in infinite-dimensional `ℓ²(ℕ)` is prox-regular at `lp.single 2 0 1`. -/
theorem isProxRegularSetAt_sphere_lp_two_nat :
    IsProxRegularSetAt (Metric.sphere (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1)
      (lp.single 2 0 (1 : ℝ)) :=
  isSubmanifoldAround_sphere_lp_two_nat.isProxRegularSetAt

/-- Infinite-dimensional positive witness: on the unit sphere of `ℓ²(ℕ)`, there exists an open
neighborhood of `lp.single 2 0 1` on which every point admits a unique nearest point. -/
theorem exists_unique_nearestPts_nhds_sphere_lp_two_nat :
    ∃ V : Set (lp (fun _ : ℕ ↦ ℝ) 2),
      IsOpen V ∧ lp.single 2 0 (1 : ℝ) ∈ V ∧
        ∀ u ∈ V, ∃! p, p ∈ nearestPts (Metric.sphere (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1) u :=
  isSubmanifoldAround_sphere_lp_two_nat.exists_unique_nearestPts_nhds

/-- Hypothesis-sharpness witness: the non-prox-regular planar union of coordinate axes
`{z : EuclideanSpace ℝ (Fin 2) | z 0 = 0 ∨ z 1 = 0}` does not admit unique nearest points on any
open neighborhood of `0`. -/
theorem not_exists_unique_nearestPts_nhds_nonconvexCorner_zero :
    ¬ ∃ V : Set (EuclideanSpace ℝ (Fin 2)),
      IsOpen V ∧ (0 : EuclideanSpace ℝ (Fin 2)) ∈ V ∧
        ∀ u ∈ V, ∃! p, p ∈ nearestPts {z : EuclideanSpace ℝ (Fin 2) | z 0 = 0 ∨ z 1 = 0} u := by
  rintro ⟨V, hV, h0V, huniq⟩
  let E2 := EuclideanSpace ℝ (Fin 2)
  let S : Set E2 := {z : E2 | z 0 = 0 ∨ z 1 = 0}
  have hS_cl : IsClosed S := by
    rw [show S = {z : E2 | z 0 = 0} ∪ {z : E2 | z 1 = 0} from rfl]
    exact (isClosed_eq (PiLp.continuous_apply 2 _ 0) continuous_const).union
      (isClosed_eq (PiLp.continuous_apply 2 _ 1) continuous_const)
  have hev : ∀ᶠ u in 𝓝 (0 : E2), (nearestPts S u).Subsingleton := by
    filter_upwards [hV.mem_nhds h0V] with u hu
    obtain ⟨p, _, hp_uniq⟩ := huniq u hu
    exact fun q₁ hq₁ q₂ hq₂ ↦ (hp_uniq q₁ hq₁).trans (hp_uniq q₂ hq₂).symm
  exact not_isProxRegularSetAt_nonconvexCorner_zero
    ((isProxRegularSetAt_iff_eventually_subsingleton_nearestPts hS_cl (Or.inl rfl)).2 hev)

end Witnesses

end VariationalAnalysis
