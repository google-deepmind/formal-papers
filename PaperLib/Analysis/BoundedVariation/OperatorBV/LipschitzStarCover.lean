/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LipschitzMaxwellRegularity.DomainGeometry.BoundaryChart
public import PaperLib.Analysis.OperatorBV.Basic
public import Mathlib.Analysis.Normed.Operator.Compact.Basic

import PaperLib.Analysis.EllipticBoundarySystems.DomainRegularity
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import TauCeti.MeasureTheory.Function.Lp.ExtendByZero

/-!
# Star-Shaped Open Covers of Bounded Lipschitz Domains and `BVA` Compactness Gluing

Under standard Lean axioms, this module provides the geometric localization and gluing machinery
for $\mathrm{BV}^{\mathbb{A}}(\Omega)$ on bounded Lipschitz domains:

1. `PaperLib.OperatorBV.IsStarShapedWrtBall`: open sets star-shaped with respect to a closed ball
   $\overline{B}(x_0, r_0) \subseteq U$ (with segments from $B(x_0, r_0)$ to $U$ staying in $U$),
   affine-isometry invariance, convex/ball instances, and an empty-set negative result.
2. `PaperLib.OperatorBV.exists_finset_starShaped_cover_of_isBoundedLipschitzDomain`: every bounded
   Lipschitz domain $\Omega \subseteq \mathbb{R}^d$ (for all $d > 0$, including $d = 1$) admits a
   finite open cover by bounded subdomains $U \le \Omega$, each star-shaped with respect to an open
   ball.
3. `PaperLib.OperatorBV.bva_isCompactOperator_toLpCLM_of_finset_cover`: compactness of the
   canonical embedding `BVA.toLpCLM` on $\Omega$ reduces to compactness on the members of any
   finite open cover `t : Finset (Opens E)` of $\Omega$.

## Main definitions

* `PaperLib.OperatorBV.IsStarShapedWrtBall`

## Main results

* `PaperLib.OperatorBV.isStarShapedWrtBall_iff`,
  `PaperLib.OperatorBV.IsStarShapedWrtBall.isOpen`,
  `PaperLib.OperatorBV.IsStarShapedWrtBall.pos`,
  `PaperLib.OperatorBV.IsStarShapedWrtBall.closedBall_subset`,
  `PaperLib.OperatorBV.IsStarShapedWrtBall.ball_subset`,
  `PaperLib.OperatorBV.IsStarShapedWrtBall.star`,
  `PaperLib.OperatorBV.IsStarShapedWrtBall.affineIsometryEquiv_image`,
  `PaperLib.OperatorBV.isStarShapedWrtBall_of_convex`,
  `PaperLib.OperatorBV.isStarShapedWrtBall_ball`,
  `PaperLib.OperatorBV.not_isStarShapedWrtBall_empty`
* `PaperLib.OperatorBV.exists_finset_starShaped_cover_of_isBoundedLipschitzDomain`
* `PaperLib.OperatorBV.bva_isCompactOperator_toLpCLM_of_finset_cover`

## References

* F. Gmeineder and B. Raiță, *Embeddings for $\mathbb{A}$-weakly differentiable functions on
  domains*, J. Funct. Anal. 277 (2019), no. 12, 108278.
* Pascal Steinke, *Inequalities for $\mathrm{BV}^{\mathbb{A}} $-Functions*, arXiv:2112.06019
  (2021) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace TauCeti OperatorBV
open scoped ENNReal NNReal Topology

namespace PaperLib.OperatorBV

/-! ### Section 1: Star-Shaped Domains with Respect to an Open Ball -/

section StarShapedWrtBall

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- An open set $U \subseteq E$ is **star-shaped with respect to the ball** around $x_0$ of radius
$r_0 > 0$ if $\overline{B}(x_0, r_0) \subseteq U$ and every line segment from $B(x_0, r_0)$ to
$U$ lies inside $U$. -/
def IsStarShapedWrtBall (U : Set E) (x₀ : E) (r₀ : ℝ) : Prop :=
  IsOpen U ∧ 0 < r₀ ∧ Metric.closedBall x₀ r₀ ⊆ U ∧
    ∀ y ∈ Metric.ball x₀ r₀, ∀ x ∈ U, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (1 - t) • y + t • x ∈ U

/-- Definitional unfolding of `IsStarShapedWrtBall`. -/
theorem isStarShapedWrtBall_def (U : Set E) (x₀ : E) (r₀ : ℝ) :
    IsStarShapedWrtBall U x₀ r₀ = (IsOpen U ∧ 0 < r₀ ∧ Metric.closedBall x₀ r₀ ⊆ U ∧
      ∀ y ∈ Metric.ball x₀ r₀, ∀ x ∈ U, ∀ t ∈ Set.Icc (0 : ℝ) 1,
        (1 - t) • y + t • x ∈ U) := by unfold IsStarShapedWrtBall; rfl

/-- Characterization of `IsStarShapedWrtBall`. -/
@[grind =] theorem isStarShapedWrtBall_iff (U : Set E) (x₀ : E) (r₀ : ℝ) :
    IsStarShapedWrtBall U x₀ r₀ ↔ IsOpen U ∧ 0 < r₀ ∧ Metric.closedBall x₀ r₀ ⊆ U ∧
      ∀ y ∈ Metric.ball x₀ r₀, ∀ x ∈ U, ∀ t ∈ Set.Icc (0 : ℝ) 1,
        (1 - t) • y + t • x ∈ U := by unfold IsStarShapedWrtBall; rfl

/-- Any set star-shaped with respect to a ball is open. -/
theorem IsStarShapedWrtBall.isOpen {U : Set E} {x₀ : E} {r₀ : ℝ}
    (h : IsStarShapedWrtBall U x₀ r₀) : IsOpen U := h.1

/-- The ball radius of a star-shapedness witness is positive. -/
theorem IsStarShapedWrtBall.pos {U : Set E} {x₀ : E} {r₀ : ℝ}
    (h : IsStarShapedWrtBall U x₀ r₀) : 0 < r₀ := h.2.1

/-- The closed ball `closedBall x₀ r₀` is contained in `U`. -/
theorem IsStarShapedWrtBall.closedBall_subset {U : Set E} {x₀ : E} {r₀ : ℝ}
    (h : IsStarShapedWrtBall U x₀ r₀) : Metric.closedBall x₀ r₀ ⊆ U := h.2.2.1

/-- The open ball `ball x₀ r₀` is contained in `U`. -/
theorem IsStarShapedWrtBall.ball_subset {U : Set E} {x₀ : E} {r₀ : ℝ}
    (h : IsStarShapedWrtBall U x₀ r₀) : Metric.ball x₀ r₀ ⊆ U :=
  Metric.ball_subset_closedBall.trans h.closedBall_subset

/-- Every line segment from `ball x₀ r₀` to `U` stays inside `U`. -/
theorem IsStarShapedWrtBall.star {U : Set E} {x₀ : E} {r₀ : ℝ}
    (h : IsStarShapedWrtBall U x₀ r₀) {y x : E} (hy : y ∈ Metric.ball x₀ r₀) (hx : x ∈ U)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : (1 - t) • y + t • x ∈ U :=
  h.2.2.2 y hy x hx t ht

/-- Star-shapedness with respect to an open ball is preserved under affine isometry equivalences. -/
theorem IsStarShapedWrtBall.affineIsometryEquiv_image {U : Set E} {x₀ : E} {r₀ : ℝ}
    (h : IsStarShapedWrtBall U x₀ r₀) (g : E ≃ᵃⁱ[ℝ] F) :
    IsStarShapedWrtBall (g '' U) (g x₀) r₀ := by
  refine ⟨g.toHomeomorph.isOpenMap U h.isOpen, h.pos, fun z hz ↦ ?_, ?_⟩
  · refine ⟨g.symm z, h.closedBall_subset ?_, g.apply_symm_apply z⟩
    rwa [mem_closedBall, ← g.isometry.dist_eq, g.apply_symm_apply]
  · rintro y hy _ ⟨x, hx, rfl⟩ t ht
    have hy' : g.symm y ∈ Metric.ball x₀ r₀ := by
      rwa [mem_ball, ← g.isometry.dist_eq, g.apply_symm_apply]
    refine ⟨(1 - t) • g.symm y + t • x, h.star hy' hx ht, ?_⟩
    rw [show (1 - t) • g.symm y + t • x = AffineMap.lineMap (g.symm y) x t from
        (AffineMap.lineMap_apply_module _ _ _).symm]
    change g.toAffineEquiv.toAffineMap (AffineMap.lineMap (g.symm y) x t) = _
    rw [AffineMap.apply_lineMap, AffineMap.lineMap_apply_module]
    simp

/-- Every convex open set containing `closedBall x₀ r₀` (`0 < r₀`) is star-shaped with respect to
the ball around `x₀` of radius `r₀`. -/
theorem isStarShapedWrtBall_of_convex {U : Set E} {x₀ : E} {r₀ : ℝ}
    (hU : IsOpen U) (hconv : Convex ℝ U) (hr₀ : 0 < r₀) (hsub : Metric.closedBall x₀ r₀ ⊆ U) :
    IsStarShapedWrtBall U x₀ r₀ :=
  ⟨hU, hr₀, hsub, fun _ hy _ hx t ht ↦
    hconv (hsub (Metric.ball_subset_closedBall hy)) hx (sub_nonneg.mpr ht.2) ht.1
      (sub_add_cancel 1 t)⟩

/-- Every open ball `ball x₀ r` (`0 < r`) is star-shaped with respect to the concentric ball of
radius `r / 2`. -/
theorem isStarShapedWrtBall_ball (x₀ : E) {r : ℝ} (hr : 0 < r) :
    IsStarShapedWrtBall (Metric.ball x₀ r) x₀ (r / 2) :=
  isStarShapedWrtBall_of_convex isOpen_ball (convex_ball x₀ r) (half_pos hr)
    (closedBall_subset_ball (half_lt_self hr))

/-- The empty set is never star-shaped with respect to a ball. -/
theorem not_isStarShapedWrtBall_empty (x₀ : E) (r₀ : ℝ) :
    ¬ IsStarShapedWrtBall (∅ : Set E) x₀ r₀ := by
  intro h
  exact h.closedBall_subset (mem_closedBall_self h.pos.le)

end StarShapedWrtBall

/-! ### Section 2: Finite Star-Shaped Open Cover of Bounded Lipschitz Domains -/

section StarShapedCover

private def chartFromCoordEquiv {d : ℕ} (C : BoundaryGraphChart d) :
    EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin d) :=
  C.rotation.symm.toAffineIsometryEquiv.trans (AffineIsometryEquiv.constVAdd ℝ _ C.center)

private lemma chartFromCoordEquiv_apply {d : ℕ} (C : BoundaryGraphChart d)
    (y : EuclideanSpace ℝ (Fin d)) : chartFromCoordEquiv C y = C.fromCoord y := by
  simp [chartFromCoordEquiv, BoundaryGraphChart.fromCoord_apply, vadd_eq_add, add_comm]

private lemma continuous_tangentialCoord {d : ℕ} (hd : 0 < d) :
    Continuous (@tangentialCoord d) := by
  have hfn : (@tangentialCoord d) = fun y ↦ (TauCeti.PDE.euclideanSplitEquiv hd y).snd := by
    ext y i
    simp [TauCeti.PDE.snd_euclideanSplitEquiv]
  rw [hfn]
  exact (WithLp.prod_continuous_ofLp 2 ℝ _).snd.comp
    (TauCeti.PDE.euclideanSplitEquiv hd).continuous

private lemma isBounded_coordPatch {d : ℕ} (hd : 0 < d) {r₀ H : ℝ}
    (U : Set (EuclideanSpace ℝ (Fin d)))
    (hU : U ⊆ {y | ‖tangentialCoord y‖ < r₀ ∧ |verticalCoord y| < H}) :
    Bornology.IsBounded U := by
  refine isBounded_iff_forall_norm_le.mpr ⟨|r₀| + |H|, fun y hy ↦ ?_⟩
  obtain ⟨ht, hv⟩ := hU hy
  have hsq := norm_sq_euclideanSplitJoin hd (tangentialCoord y) (verticalCoord y)
  rw [euclideanSplitJoin_tangentialCoord_verticalCoord] at hsq
  have hr₀ : 0 ≤ |r₀| + |H| := by positivity
  rw [← sq_le_sq₀ (norm_nonneg y) hr₀]
  have h1 : ‖tangentialCoord y‖ ^ 2 ≤ |r₀| ^ 2 := by
    rw [sq_abs]; exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _ |>.trans ht.le)).mpr ht.le
  have h2 : verticalCoord y ^ 2 ≤ |H| ^ 2 := by
    rw [← sq_abs (verticalCoord y), sq_abs H]
    exact (sq_le_sq₀ (abs_nonneg _) (abs_nonneg _ |>.trans hv.le)).mpr hv.le
  nlinarith [abs_nonneg r₀, abs_nonneg H]

private lemma isStarShapedWrtBall_epigraphPatch {d : ℕ} (hd : 0 < d) {r₀ M : ℝ}
    (hr₀ : 0 < r₀) (hM : 0 < M) (C : BoundaryGraphChart d) (h0 : C.profile 0 = 0)
    (hlip : ∀ a b : EuclideanSpace ℝ (Fin (d - 1)), |C.profile a - C.profile b| ≤ M * ‖a - b‖) :
    let ρ := r₀ / 4
    let h₀ := (M + 1) * r₀
    let s₀ := r₀ / 8
    let U₀ : Set (EuclideanSpace ℝ (Fin d)) :=
      {y | ‖tangentialCoord y‖ < ρ ∧ C.profile (tangentialCoord y) < verticalCoord y ∧
        verticalCoord y < h₀ + s₀}
    IsStarShapedWrtBall U₀ (euclideanSplitJoin 0 h₀) (s₀ / 2) := by
  intro ρ h₀ s₀ U₀
  set c : EuclideanSpace ℝ (Fin d) := euclideanSplitJoin 0 h₀
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  have hs₀ : 0 < s₀ := by dsimp [s₀]; positivity
  have hProfLip : Continuous C.profile :=
    (LipschitzWith.of_dist_le_mul (K := M.toNNReal) fun a b ↦ by
      rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal M hM.le]
      exact hlip a b).continuous
  have hU₀_open : IsOpen U₀ :=
    (isOpen_lt (continuous_norm.comp (continuous_tangentialCoord hd)) continuous_const).inter
      ((isOpen_lt (hProfLip.comp (continuous_tangentialCoord hd))
          (continuous_verticalCoord d)).inter
        (isOpen_lt (continuous_verticalCoord d) continuous_const))
  have htang_sub (y : EuclideanSpace ℝ (Fin d)) : tangentialCoord (y - c) = tangentialCoord y := by
    ext i; simp [c, tangentialCoord_apply, i.isLt]
  have hvert_sub (y : EuclideanSpace ℝ (Fin d)) : verticalCoord (y - c) = verticalCoord y - h₀ := by
    simp [c, verticalCoord_apply_of_pos hd]
  have hball_coord (y : EuclideanSpace ℝ (Fin d)) (hy : y ∈ closedBall c (s₀ / 2)) :
      ‖tangentialCoord y‖ ≤ s₀ / 2 ∧ |verticalCoord y - h₀| ≤ s₀ / 2 := by
    rw [mem_closedBall, dist_eq_norm] at hy
    refine ⟨?_, ?_⟩
    · rw [← htang_sub y]; exact (norm_tangentialCoord_le _).trans hy
    · rw [← hvert_sub y, verticalCoord_apply_of_pos hd]
      exact (PiLp.norm_apply_le (y - c) ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩).trans hy
  have hclosed : closedBall c (s₀ / 2) ⊆ U₀ := by
    intro y hy
    obtain ⟨ht, hv⟩ := hball_coord y hy
    obtain ⟨hv_lo, hv_hi⟩ := abs_le.mp hv
    have hp : C.profile (tangentialCoord y) ≤ M * (s₀ / 2) := by
      have h1 : |C.profile (tangentialCoord y)| ≤ M * ‖tangentialCoord y‖ := by
        simpa [h0] using hlip (tangentialCoord y) 0
      exact (le_abs_self _).trans (h1.trans (mul_le_mul_of_nonneg_left ht hM.le))
    refine ⟨ht.trans_lt (by dsimp [s₀, ρ]; linarith), ?_, by dsimp [h₀, s₀] at *; linarith⟩
    dsimp [h₀, s₀] at *; nlinarith
  refine ⟨hU₀_open, half_pos hs₀, hclosed, fun y hy x hx t ht ↦ ?_⟩
  obtain ⟨hty, hvy_abs⟩ := hball_coord y (ball_subset_closedBall hy)
  obtain ⟨hvy_lo, hvy_hi⟩ := abs_le.mp hvy_abs
  obtain ⟨htx, hpx, hvx⟩ := hx
  set w := (1 - t) • y + t • x
  have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
  have hwt : tangentialCoord w = (1 - t) • tangentialCoord y + t • tangentialCoord x := by
    ext i; simp [w, tangentialCoord_apply]
  have hwv : verticalCoord w = (1 - t) * verticalCoord y + t * verticalCoord x := by
    simp [w, verticalCoord_apply_of_pos hd]
  have hty_lt : ‖tangentialCoord y‖ < ρ := hty.trans_lt (by dsimp [s₀, ρ]; linarith)
  have hwt_lt : ‖tangentialCoord w‖ < ρ := by
    have hnorm : ‖tangentialCoord w‖ ≤ (1 - t) * ‖tangentialCoord y‖ + t * ‖tangentialCoord x‖ := by
      rw [hwt]
      exact (norm_add_le _ _).trans_eq (by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg h1t, Real.norm_of_nonneg ht.1])
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · simpa using hnorm.trans_lt (by simpa using hty_lt)
    · refine hnorm.trans_lt ?_
      have hlt : (1 - t) * ‖tangentialCoord y‖ + t * ‖tangentialCoord x‖ < (1 - t) * ρ + t * ρ :=
        add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left hty_lt.le h1t)
          (mul_lt_mul_of_pos_left htx ht_pos)
      linarith
  have hwv_hi : verticalCoord w < h₀ + s₀ := by
    have hvy_lt : verticalCoord y < h₀ + s₀ := by linarith
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · simpa [hwv] using hvy_lt
    · rw [hwv]
      have hlt : (1 - t) * verticalCoord y + t * verticalCoord x <
          (1 - t) * (h₀ + s₀) + t * (h₀ + s₀) :=
        add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left hvy_lt.le h1t)
          (mul_lt_mul_of_pos_left hvx ht_pos)
      linarith
  have hwv_lo : C.profile (tangentialCoord w) < verticalCoord w := by
    rcases eq_or_lt_of_le ht.2 with rfl | ht_lt
    · simpa [w] using hpx
    have h1t_pos : 0 < 1 - t := sub_pos.mpr ht_lt
    have hdiff : tangentialCoord w - tangentialCoord x =
        (1 - t) • (tangentialCoord y - tangentialCoord x) := by
      rw [hwt]; module
    have hlip_wx : C.profile (tangentialCoord w) - C.profile (tangentialCoord x) ≤
        M * ((1 - t) * (2 * ρ)) := by
      calc C.profile (tangentialCoord w) - C.profile (tangentialCoord x)
          ≤ |C.profile (tangentialCoord w) - C.profile (tangentialCoord x)| := le_abs_self _
        _ ≤ M * ‖tangentialCoord w - tangentialCoord x‖ := hlip _ _
        _ = M * ((1 - t) * ‖tangentialCoord y - tangentialCoord x‖) := by
            rw [hdiff, norm_smul, Real.norm_of_nonneg h1t]
        _ ≤ M * ((1 - t) * (2 * ρ)) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ h1t) hM.le
            exact (norm_sub_le _ _).trans (by linarith [hty_lt, htx])
    have hpx_le : C.profile (tangentialCoord x) ≤ M * ρ := by
      have h1 : |C.profile (tangentialCoord x)| ≤ M * ‖tangentialCoord x‖ := by
        simpa [h0] using hlip (tangentialCoord x) 0
      exact (le_abs_self _).trans (h1.trans (mul_le_mul_of_nonneg_left htx.le hM.le))
    have hcomb : C.profile (tangentialCoord w) ≤
        t * C.profile (tangentialCoord x) + (1 - t) * (3 * M * ρ) := by
      linarith [mul_le_mul_of_nonneg_left hpx_le h1t]
    have hgap : 3 * M * ρ < verticalCoord y := by
      dsimp [ρ, h₀, s₀] at *; nlinarith
    rw [hwv]
    have hlt1 : t * C.profile (tangentialCoord x) ≤ t * verticalCoord x :=
      mul_le_mul_of_nonneg_left hpx.le ht.1
    have hlt2 : (1 - t) * (3 * M * ρ) < (1 - t) * verticalCoord y :=
      mul_lt_mul_of_pos_left hgap h1t_pos
    linarith
  exact ⟨hwt_lt, hwv_lo, hwv_hi⟩

private lemma exists_starShaped_chart_patch {d : ℕ} {r₀ M : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hLip : HasLipschitzBoundary r₀ M Ω)
    {z : EuclideanSpace ℝ (Fin d)} (hz : z ∈ frontier Ω) :
    ∃ (U : Opens (EuclideanSpace ℝ (Fin d))) (V : Set (EuclideanSpace ℝ (Fin d))),
      IsOpen V ∧ z ∈ V ∧ U ≤ ⟨Ω, hLip.isOpen⟩ ∧
      Bornology.IsBounded (U : Set (EuclideanSpace ℝ (Fin d))) ∧
      (∃ x₀ ρ, IsStarShapedWrtBall (U : Set (EuclideanSpace ℝ (Fin d))) x₀ ρ) ∧
      V ∩ Ω ⊆ (U : Set (EuclideanSpace ℝ (Fin d))) := by
  rcases hasLipschitzBoundary_iff.mp hLip with ⟨hd, hr₀, hM, hopen, hcharts⟩
  obtain ⟨C, hcent, h0, hlip, hmatch⟩ := hcharts z hz
  let ρ : ℝ := r₀ / 4
  let h₀ : ℝ := (M + 1) * r₀
  let s₀ : ℝ := r₀ / 8
  let U₀ : Set (EuclideanSpace ℝ (Fin d)) :=
    {y | ‖tangentialCoord y‖ < ρ ∧ C.profile (tangentialCoord y) < verticalCoord y ∧
      verticalCoord y < h₀ + s₀}
  let V₀ : Set (EuclideanSpace ℝ (Fin d)) :=
    {y | ‖tangentialCoord y‖ < ρ ∧ |verticalCoord y| < h₀ + s₀}
  have hstar₀ := isStarShapedWrtBall_epigraphPatch hd hr₀ hM C h0 hlip
  let g := chartFromCoordEquiv C
  have hstar : IsStarShapedWrtBall (g '' U₀) (g (euclideanSplitJoin 0 h₀)) (s₀ / 2) :=
    hstar₀.affineIsometryEquiv_image g
  have hV₀_open : IsOpen V₀ :=
    (isOpen_lt (continuous_norm.comp (continuous_tangentialCoord hd)) continuous_const).inter
      (isOpen_lt (continuous_abs.comp (continuous_verticalCoord d)) continuous_const)
  have hV₀_cyl : V₀ ⊆ boundaryCylinder d r₀ M := fun y ⟨ht, hv⟩ ↦
    mem_boundaryCylinder.mpr ⟨ht.trans (by dsimp [ρ]; linarith),
      hv.trans (by dsimp [h₀, s₀]; nlinarith)⟩
  have hU₀_sub_V₀ : U₀ ⊆ V₀ := fun y ⟨ht, hpy, hvy⟩ ↦ by
    refine ⟨ht, abs_lt.mpr ⟨?_, hvy⟩⟩
    have h1 : |C.profile (tangentialCoord y)| ≤ M * ‖tangentialCoord y‖ := by
      simpa [h0] using hlip (tangentialCoord y) 0
    have h2 : -(M * ρ) ≤ C.profile (tangentialCoord y) := by
      linarith [neg_abs_le (C.profile (tangentialCoord y)),
        mul_le_mul_of_nonneg_left ht.le hM.le]
    dsimp [ρ, h₀, s₀] at *; linarith
  have hU₀_bdd : Bornology.IsBounded (g '' U₀) :=
    g.isometry.lipschitzWith.isBounded_image (isBounded_coordPatch hd U₀ fun y hy ↦ hU₀_sub_V₀ hy)
  have hU_sub_Ω : g '' U₀ ⊆ Ω := by
    rintro _ ⟨y, hyU, rfl⟩
    rw [chartFromCoordEquiv_apply, ← C.mem_image_toCoord]
    have hmy : y ∈ {w | w ∈ boundaryCylinder d r₀ M ∧
        C.profile (tangentialCoord w) < verticalCoord w} := ⟨hV₀_cyl (hU₀_sub_V₀ hyU), hyU.2.1⟩
    rw [← (BoundaryGraphChart.matchesCylinder_iff.mp hmatch).1] at hmy
    exact hmy.1
  refine ⟨⟨g '' U₀, hstar.isOpen⟩, g '' V₀, g.toHomeomorph.isOpenMap V₀ hV₀_open, ?_, hU_sub_Ω,
    hU₀_bdd, ⟨_, _, hstar⟩, ?_⟩
  · refine ⟨0, ⟨?_, ?_⟩, ?_⟩
    · have h0t : tangentialCoord (0 : EuclideanSpace ℝ (Fin d)) = 0 := by
        ext i; simp [tangentialCoord_apply]
      rw [h0t, norm_zero]; dsimp [ρ]; positivity
    · rw [verticalCoord_apply_of_pos hd]; simp only [PiLp.zero_apply, abs_zero]
      dsimp [h₀, s₀]; positivity
    · rw [chartFromCoordEquiv_apply, BoundaryGraphChart.fromCoord_apply, hcent]; simp
  · rintro x ⟨⟨y, hyV, hyx⟩, hxΩ⟩
    have hy_eq : y = C.toCoord x := by
      rw [← hyx, chartFromCoordEquiv_apply, C.toCoord_fromCoord]
    subst hy_eq
    have hmy : C.toCoord x ∈ C.toCoord '' Ω ∩ boundaryCylinder d r₀ M :=
      ⟨C.mem_image_toCoord.mpr (by simpa using hxΩ), hV₀_cyl hyV⟩
    rw [(BoundaryGraphChart.matchesCylinder_iff.mp hmatch).1] at hmy
    refine ⟨C.toCoord x, ⟨hyV.1, hmy.2, (abs_lt.mp hyV.2).2⟩, ?_⟩
    rw [chartFromCoordEquiv_apply, C.fromCoord_toCoord]

/-- Every bounded Lipschitz domain $\Omega \subseteq \mathbb{R}^d$ admits a finite open cover by
bounded subdomains $U \le \Omega$, each star-shaped with respect to an open ball. -/
theorem exists_finset_starShaped_cover_of_isBoundedLipschitzDomain {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : MeasureTheory.IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    ∃ t : Finset (Opens (EuclideanSpace ℝ (Fin d))),
      (∀ U ∈ t, U ≤ Ω ∧ Bornology.IsBounded (U : Set (EuclideanSpace ℝ (Fin d))) ∧
        ∃ x₀ r₀, IsStarShapedWrtBall (U : Set (EuclideanSpace ℝ (Fin d))) x₀ r₀) ∧
      (Ω : Set (EuclideanSpace ℝ (Fin d))) ⊆ ⋃ U ∈ t, (U : Set (EuclideanSpace ℝ (Fin d))) := by
  classical
  rcases isBoundedLipschitzDomain_iff.mp hΩ with ⟨hbdd, r₀, M, hLip⟩
  have hK : IsCompact (closure (Ω : Set (EuclideanSpace ℝ (Fin d)))) := hbdd.isCompact_closure
  have hpoint : ∀ z : closure (Ω : Set (EuclideanSpace ℝ (Fin d))),
      ∃ (U : Opens (EuclideanSpace ℝ (Fin d))) (V : Set (EuclideanSpace ℝ (Fin d))),
        IsOpen V ∧ z.val ∈ V ∧ U ≤ Ω ∧
        Bornology.IsBounded (U : Set (EuclideanSpace ℝ (Fin d))) ∧
        (∃ x₀ ρ, IsStarShapedWrtBall (U : Set (EuclideanSpace ℝ (Fin d))) x₀ ρ) ∧
        V ∩ (Ω : Set _) ⊆ (U : Set (EuclideanSpace ℝ (Fin d))) := by
    rintro ⟨z, hz⟩
    by_cases hzΩ : z ∈ (Ω : Set _)
    · obtain ⟨r, hr, hrsub⟩ := Metric.isOpen_iff.mp Ω.isOpen z hzΩ
      exact ⟨⟨ball z r, isOpen_ball⟩, ball z r, isOpen_ball, mem_ball_self hr, hrsub,
        isBounded_ball, ⟨z, r / 2, isStarShapedWrtBall_ball z hr⟩, inter_subset_left⟩
    · have hz_fr : z ∈ frontier (Ω : Set _) := ⟨hz, by rwa [Ω.isOpen.interior_eq]⟩
      exact exists_starShaped_chart_patch hLip hz_fr
  choose U V hV_open hVz hU_le hU_bdd hU_star hV_sub using hpoint
  obtain ⟨s, hs_cov⟩ := hK.elim_finite_subcover V hV_open fun z hz ↦
    mem_iUnion.mpr ⟨⟨z, hz⟩, hVz ⟨z, hz⟩⟩
  refine ⟨s.image U, ?_, fun x hxΩ ↦ ?_⟩
  · intro W hW
    rcases Finset.mem_image.mp hW with ⟨z, _, rfl⟩
    exact ⟨hU_le z, hU_bdd z, hU_star z⟩
  · obtain ⟨z, hzs, hxV⟩ := mem_iUnion₂.mp (hs_cov (subset_closure hxΩ))
    exact mem_iUnion₂.mpr ⟨U z, Finset.mem_image_of_mem U hzs, hV_sub z ⟨hxV, hxΩ⟩⟩

end StarShapedCover

/-! ### Section 3: Finite-Cover Gluing for `IsCompactOperator (BVA.toLpCLM)` -/

section CompactnessGluing

private def restrictExtendLpCLM {E V : Type*} [MeasurableSpace E] [NormedAddCommGroup V]
    [NormedSpace ℝ V] (μ : Measure E) {S U Ω : Set E} (hS : MeasurableSet S)
    (hSU : S ⊆ U) (hSΩ : S ⊆ Ω) :
    (E →₁[μ.restrict U] V) →L[ℝ] (E →₁[μ.restrict Ω] V) :=
  (TauCeti.extendByZeroLpₗᵢ ℝ μ hS.nullMeasurableSet hSΩ).toContinuousLinearMap.comp
    (Lp.LpToLpOfMeasureLeSMul (c := 1) ENNReal.one_ne_top
      (by simpa [one_smul] using Measure.restrict_mono hSU le_rfl))

private lemma coeFn_restrictExtendLpCLM {E V : Type*} [MeasurableSpace E] [NormedAddCommGroup V]
    [NormedSpace ℝ V] {μ : Measure E} {S U Ω : Set E} (hS : MeasurableSet S)
    (hSU : S ⊆ U) (hSΩ : S ⊆ Ω) (f : E →₁[μ.restrict U] V) :
    (restrictExtendLpCLM μ hS hSU hSΩ f : E → V) =ᵐ[μ.restrict Ω] S.indicator (f : E → V) := by
  have h1 := TauCeti.coeFn_extendByZeroLpₗᵢ (𝕜 := ℝ) (μ := μ) hS.nullMeasurableSet hSΩ
    (Lp.LpToLpOfMeasureLeSMul (c := 1) ENNReal.one_ne_top
      (by simpa [one_smul] using Measure.restrict_mono hSU le_rfl) f)
  have h2 := Lp.coeFn_LpToLpOfMeasureLeSMul (c := 1) ENNReal.one_ne_top
    (by simpa [one_smul] using Measure.restrict_mono hSU le_rfl) f
  have h2' : ∀ᵐ x ∂μ.restrict Ω, x ∈ S →
      ((Lp.LpToLpOfMeasureLeSMul (c := 1) ENNReal.one_ne_top
        (by simpa [one_smul] using Measure.restrict_mono hSU le_rfl) f : E →₁[μ.restrict S] V) :
        E → V) x = f x := by
    rw [← ae_restrict_iff' hS, Measure.restrict_restrict_of_subset hSΩ]
    exact h2
  filter_upwards [h1, h2'] with x hx1 hx2
  dsimp only [restrictExtendLpCLM, ContinuousLinearMap.comp_apply,
    LinearIsometry.coe_toContinuousLinearMap]
  rw [hx1]
  by_cases hxS : x ∈ S
  · simp [Set.indicator_of_mem hxS, hx2 hxS]
  · simp [Set.indicator_of_notMem hxS]

private lemma restrictExtendLpCLM_comp_toLpCLM_restrictL {E V W : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {A : E →L[ℝ] (V →L[ℝ] W)} {μ : Measure E} {Ω U : Opens E} (hUΩ : U ≤ Ω)
    {S : Set E} (hS : MeasurableSet S) (hSU : S ⊆ (U : Set E)) (hSΩ : S ⊆ (Ω : Set E)) :
    (restrictExtendLpCLM μ hS hSU hSΩ).comp
        ((BVA.toLpCLM (A := A) (μ := μ) (Ω := U)).comp (BVA.restrictL hUΩ)) =
      (restrictExtendLpCLM μ hS hSΩ hSΩ).comp (BVA.toLpCLM (A := A) (μ := μ) (Ω := Ω)) := by
  ext1 u
  refine Lp.ext ?_
  have hcoe : ∀ᵐ x ∂μ.restrict Ω, x ∈ S → (BVA.restrictL hUΩ u : E → V) x = u x := by
    rw [← ae_restrict_iff' hS, Measure.restrict_restrict_of_subset hSΩ]
    exact ae_mono (Measure.restrict_mono hSU le_rfl) (BVA.coeFn_restrictL hUΩ u)
  filter_upwards [coeFn_restrictExtendLpCLM hS hSU hSΩ (BVA.toLpCLM (BVA.restrictL hUΩ u)),
    coeFn_restrictExtendLpCLM hS hSΩ hSΩ (BVA.toLpCLM u), hcoe] with x hx1 hx2 hxS
  change (restrictExtendLpCLM μ hS hSU hSΩ (BVA.toLpCLM (BVA.restrictL hUΩ u)) : E → V) x =
    (restrictExtendLpCLM μ hS hSΩ hSΩ (BVA.toLpCLM u) : E → V) x
  rw [hx1, hx2]
  by_cases hmem : x ∈ S
  · simp [Set.indicator_of_mem hmem, hxS hmem]
  · simp [Set.indicator_of_notMem hmem]

private lemma restrictExtendLpCLM_union_disjoint {E V : Type*} [MeasurableSpace E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] (μ : Measure E) {Ω S S₁ S₂ : Set E}
    (hS : MeasurableSet S) (hS₁ : MeasurableSet S₁) (hS₂ : MeasurableSet S₂)
    (hSΩ : S ⊆ Ω) (hS₁Ω : S₁ ⊆ Ω) (hS₂Ω : S₂ ⊆ Ω)
    (hunion : S = S₁ ∪ S₂) (hdisj : Disjoint S₁ S₂) :
    restrictExtendLpCLM (V := V) μ hS hSΩ hSΩ =
      restrictExtendLpCLM (V := V) μ hS₁ hS₁Ω hS₁Ω +
        restrictExtendLpCLM (V := V) μ hS₂ hS₂Ω hS₂Ω := by
  ext1 f
  refine Lp.ext ?_
  filter_upwards [coeFn_restrictExtendLpCLM hS hSΩ hSΩ f,
    Lp.coeFn_add (restrictExtendLpCLM μ hS₁ hS₁Ω hS₁Ω f) (restrictExtendLpCLM μ hS₂ hS₂Ω hS₂Ω f),
    coeFn_restrictExtendLpCLM hS₁ hS₁Ω hS₁Ω f,
    coeFn_restrictExtendLpCLM hS₂ hS₂Ω hS₂Ω f] with x hx hxadd hx1 hx2
  change (restrictExtendLpCLM μ hS hSΩ hSΩ f : E → V) x =
    ((restrictExtendLpCLM μ hS₁ hS₁Ω hS₁Ω f + restrictExtendLpCLM μ hS₂ hS₂Ω hS₂Ω f :
      E →₁[μ.restrict Ω] V) : E → V) x
  rw [hx, hxadd, Pi.add_apply, hx1, hx2, hunion, Set.indicator_union_of_disjoint hdisj]

/-- **Finite-cover compactness gluing for `BVA.toLpCLM`**: if `Ω` is covered by a finite collection
`t : Finset (Opens E)` of open subdomains `U ≤ Ω` on each of which `BVA.toLpCLM` is compact, then
`BVA.toLpCLM` is compact on `Ω`. -/
theorem bva_isCompactOperator_toLpCLM_of_finset_cover
    {E V W : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {A : E →L[ℝ] (V →L[ℝ] W)} {μ : Measure E} {Ω : Opens E}
    (t : Finset (Opens E)) (ht_le : ∀ U ∈ t, U ≤ Ω)
    (ht_cov : (Ω : Set E) ⊆ ⋃ U ∈ t, (U : Set E))
    (ht_cpt : ∀ U ∈ t, IsCompactOperator (BVA.toLpCLM (A := A) (μ := μ) (Ω := U))) :
    IsCompactOperator (BVA.toLpCLM (A := A) (μ := μ) (Ω := Ω)) := by
  classical
  have hgen : ∀ (t : Finset (Opens E)),
      (∀ U ∈ t, U ≤ Ω) →
      (∀ U ∈ t, IsCompactOperator (BVA.toLpCLM (A := A) (μ := μ) (Ω := U))) →
      ∀ (S : Set E) (hS : MeasurableSet S) (hSΩ : S ⊆ (Ω : Set E)),
        S ⊆ ⋃ U ∈ t, (U : Set E) →
        IsCompactOperator ((restrictExtendLpCLM μ hS hSΩ hSΩ).comp
          (BVA.toLpCLM (A := A) (μ := μ) (Ω := Ω))) := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
      intro _ _ S hS hSΩ hScov
      have hS_empty : S = ∅ := Set.subset_empty_iff.mp (by simpa using hScov)
      subst hS_empty
      have hzero : (restrictExtendLpCLM (V := V) μ hS hSΩ hSΩ).comp
          (BVA.toLpCLM (A := A) (μ := μ) (Ω := Ω)) = 0 := by
        ext1 u
        refine Lp.ext ?_
        filter_upwards [coeFn_restrictExtendLpCLM hS hSΩ hSΩ (BVA.toLpCLM u),
          Lp.coeFn_zero V 1 (μ.restrict Ω)] with x hx1 hx2
        change (restrictExtendLpCLM μ hS hSΩ hSΩ (BVA.toLpCLM u) : E → V) x =
          ((0 : E →₁[μ.restrict Ω] V) : E → V) x
        rw [hx1, hx2, Set.indicator_empty, Pi.zero_apply]
      rw [show ⇑((restrictExtendLpCLM μ hS hSΩ hSΩ).comp
          (BVA.toLpCLM (A := A) (μ := μ) (Ω := Ω))) = 0 by rw [hzero]; rfl]
      exact isCompactOperator_zero
    | @insert U t' _hU ih =>
      intro hle hcpt S hS hSΩ hScov
      have hU_le : U ≤ Ω := hle U (Finset.mem_insert_self U t')
      have hU_cpt : IsCompactOperator (BVA.toLpCLM (A := A) (μ := μ) (Ω := U)) :=
        hcpt U (Finset.mem_insert_self U t')
      let S₁ : Set E := S ∩ (U : Set E)
      let S₂ : Set E := S \ (U : Set E)
      have hS₁ : MeasurableSet S₁ := hS.inter U.isOpen.measurableSet
      have hS₂ : MeasurableSet S₂ := hS.diff U.isOpen.measurableSet
      have hS₁U : S₁ ⊆ (U : Set E) := inter_subset_right
      have hS₁Ω : S₁ ⊆ (Ω : Set E) := inter_subset_left.trans hSΩ
      have hS₂Ω : S₂ ⊆ (Ω : Set E) := sdiff_subset.trans hSΩ
      have hS₂_cov : S₂ ⊆ ⋃ W ∈ t', (W : Set E) := by
        intro x ⟨hxS, hxU⟩
        rcases mem_iUnion₂.mp (hScov hxS) with ⟨W, hWt, hxW⟩
        rcases Finset.mem_insert.mp hWt with rfl | hWt'
        · exact (hxU hxW).elim
        · exact mem_iUnion₂.mpr ⟨W, hWt', hxW⟩
      have hc1 : IsCompactOperator ((restrictExtendLpCLM μ hS₁ hS₁Ω hS₁Ω).comp
          (BVA.toLpCLM (A := A) (μ := μ) (Ω := Ω))) := by
        rw [← restrictExtendLpCLM_comp_toLpCLM_restrictL hU_le hS₁ hS₁U hS₁Ω]
        exact (hU_cpt.comp_clm (BVA.restrictL hU_le)).clm_comp
          (restrictExtendLpCLM μ hS₁ hS₁U hS₁Ω)
      have hc2 : IsCompactOperator ((restrictExtendLpCLM μ hS₂ hS₂Ω hS₂Ω).comp
          (BVA.toLpCLM (A := A) (μ := μ) (Ω := Ω))) :=
        ih (fun W hW ↦ hle W (Finset.mem_insert_of_mem hW))
          (fun W hW ↦ hcpt W (Finset.mem_insert_of_mem hW)) S₂ hS₂ hS₂Ω hS₂_cov
      have hsplit : (restrictExtendLpCLM (V := V) μ hS hSΩ hSΩ).comp
          (BVA.toLpCLM (A := A) (μ := μ) (Ω := Ω)) =
          (restrictExtendLpCLM μ hS₁ hS₁Ω hS₁Ω).comp
              (BVA.toLpCLM (A := A) (μ := μ) (Ω := Ω)) +
            (restrictExtendLpCLM μ hS₂ hS₂Ω hS₂Ω).comp
              (BVA.toLpCLM (A := A) (μ := μ) (Ω := Ω)) := by
        rw [restrictExtendLpCLM_union_disjoint μ hS hS₁ hS₂ hSΩ hS₁Ω hS₂Ω
            (Set.inter_union_sdiff S (U : Set E)).symm
            (disjoint_sdiff_self_right.mono_left inter_subset_right),
          ContinuousLinearMap.add_comp]
      rw [show ⇑((restrictExtendLpCLM μ hS hSΩ hSΩ).comp
          (BVA.toLpCLM (A := A) (μ := μ) (Ω := Ω))) =
          ⇑((restrictExtendLpCLM μ hS₁ hS₁Ω hS₁Ω).comp
              (BVA.toLpCLM (A := A) (μ := μ) (Ω := Ω))) +
            ⇑((restrictExtendLpCLM μ hS₂ hS₂Ω hS₂Ω).comp
              (BVA.toLpCLM (A := A) (μ := μ) (Ω := Ω))) by rw [hsplit]; rfl]
      exact hc1.add hc2
  have hid : (restrictExtendLpCLM (V := V) μ Ω.isOpen.measurableSet Subset.rfl Subset.rfl).comp
      (BVA.toLpCLM (A := A) (μ := μ) (Ω := Ω)) =
      BVA.toLpCLM (A := A) (μ := μ) (Ω := Ω) := by
    ext1 u
    refine Lp.ext ?_
    filter_upwards [coeFn_restrictExtendLpCLM Ω.isOpen.measurableSet Subset.rfl Subset.rfl
        (BVA.toLpCLM u), ae_restrict_mem Ω.isOpen.measurableSet] with x hx1 hxΩ
    change (restrictExtendLpCLM μ Ω.isOpen.measurableSet Subset.rfl Subset.rfl
        (BVA.toLpCLM u) : E → V) x = (BVA.toLpCLM u : E → V) x
    rw [hx1, Set.indicator_of_mem hxΩ]
  rw [← hid]
  exact hgen t ht_le ht_cpt (Ω : Set E) Ω.isOpen.measurableSet Subset.rfl ht_cov

end CompactnessGluing

end PaperLib.OperatorBV

end
