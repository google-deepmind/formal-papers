/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.MetricRegularity.Subtransversality
public import PaperLib.Optimization.VariationalAnalysis.ConvexErrorBound
public import PaperLib.Optimization.VariationalAnalysis.LimitingSumRule
public import PaperLib.Optimization.VariationalAnalysis.NearestPoint

import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.LocallyConvex.Separation
import TauCeti.Topology.MetricSpace.Ekeland

/-!
# Nonconvex Distance Subdifferentials and Normal-Cone Subtransversality

Finite-dimensional and Hilbert-space variational calculus for metric distance functions and set
subtransversality:

1. **Unit normal truncation and nonconvex distance subdifferentials**: `unitTruncNormal`, convex
   coincidence with `TauCeti.subdifferential`, horizon subdifferential collapse `{0}`, and exact
   in-set and out-of-set `innerLimitingSubdiff` formulas for `Metric.infDist · S`.
2. **Normal-cone subtransversality criterion**: pointed normal-cone qualification
   `v ∈ N(s; S₁) ∧ -v ∈ N(s; S₂) → v = 0` implies `AreSubtransversalAt S₁ S₂ s` for locally closed
   sets in finite dimensions.
3. **Concrete `[Nontrivial]` and sharpness witnesses**: nonconvex two-point distance subdifferential
   on `ℝ`, failure of convex subdifferential identity at `0` for `{-1, 1}`, and orthogonal-axis
   normal-cone subtransversality on `EuclideanSpace ℝ (Fin 2)`.

## Main declarations

- `VariationalAnalysis.unitTruncNormal`, `VariationalAnalysis.unitTruncNormal_def`,
  `VariationalAnalysis.unitTruncNormal_of_mem`, `VariationalAnalysis.unitTruncNormal_of_notMem`,
  `VariationalAnalysis.norm_eq_one_of_mem_unitTruncNormal_of_notMem`,
  `VariationalAnalysis.norm_le_one_of_mem_unitTruncNormal`,
  `VariationalAnalysis.unitTruncNormal_eq_subdifferential_infDist_of_convex`,
  `VariationalAnalysis.innerHorizonSubdiff_infDist_eq_singleton_zero`,
  `VariationalAnalysis.innerFrechetSubdiff_infDist_of_mem`,
  `VariationalAnalysis.innerLimitingSubdiff_infDist_of_mem`,
  `VariationalAnalysis.innerLimitingSubdiff_infDist_of_notMem`,
  `VariationalAnalysis.innerLimitingSubdiff_infDist_subset_of_notMem`,
  `VariationalAnalysis.innerLimitingSubdiff_infDist_eq_unitTruncNormal`,
  `VariationalAnalysis.innerLimitingSubdiff_infDist_subset_unitTruncNormal`.
- `VariationalAnalysis.areSubtransversalAt_of_innerLimitingNormalCone_inter_neg`.
- `VariationalAnalysis.innerLimitingSubdiff_infDist_pair_neg_one_one_zero`,
  `VariationalAnalysis.subdifferential_infDist_pair_neg_one_one_zero`,
  `VariationalAnalysis.areSubtransversalAt_coordSubspaces_finTwo`.

## References

* Amos Uderzo, *On some optimality conditions for a class of problems in mathematical
  programming with equilibrium constraints*, arXiv:2210.08606 (2022) (source licensed under CC
  BY 4.0).
-/

@[expose] public section

open Filter Metric Set
open scoped Topology ENNReal NNReal Pointwise InnerProductSpace

namespace VariationalAnalysis

/-! ### Private Helpers -/

private lemma inv_nat_pos (k : ℕ) : (0 : ℝ) < (1 : ℝ) / ((k : ℝ) + 1) := by positivity

private lemma tendsto_inv_nat : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

private lemma tendsto_of_dist_lt_one_div {α : Type*} [PseudoMetricSpace α]
    {a b : ℕ → α} {c : α}
    (hab : ∀ k, dist (a k) (b k) < (1 : ℝ) / ((k : ℝ) + 1)) (hbc : Tendsto b atTop (𝓝 c)) :
    Tendsto a atTop (𝓝 c) :=
  tendsto_iff_dist_tendsto_zero.2 <| squeeze_zero (fun _ ↦ dist_nonneg)
    (fun k ↦ (dist_triangle (a k) (b k) c).trans (add_le_add (hab k).le le_rfl))
    (by simpa using tendsto_inv_nat.add (tendsto_iff_dist_tendsto_zero.1 hbc))

private lemma innerSL_injective {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] :
    Function.Injective (innerSL ℝ : H → H →L[ℝ] ℝ) := fun _ _ hxy ↦
  ext_inner_right ℝ fun v ↦ DFunLike.congr_fun hxy v

private lemma innerSL_eq_zero_iff {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {v : H} : innerSL ℝ v = (0 : H →L[ℝ] ℝ) ↔ v = 0 := by
  simpa [map_zero] using innerSL_injective.eq_iff (a := v) (b := 0)

private lemma toDual_eq_innerSL {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (g : H) : InnerProductSpace.toDual ℝ H g = innerSL ℝ g := by
  ext v; rfl

private lemma innerSL_toDual_symm {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (ξ : H →L[ℝ] ℝ) :
    innerSL ℝ ((InnerProductSpace.toDual ℝ H).symm ξ) = ξ := by
  rw [← toDual_eq_innerSL, LinearIsometryEquiv.apply_symm_apply]

private lemma hasFDerivAt_norm_of_ne_zero {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {y : H} (hy : y ≠ 0) :
    HasFDerivAt (fun w : H ↦ ‖w‖) ((‖y‖)⁻¹ • innerSL ℝ y) y := by
  have hpos : 0 < ‖y‖ := norm_pos_iff.2 hy
  have hcomp := (Real.hasDerivAt_sqrt (pow_pos hpos 2).ne').comp_hasFDerivAt y
    (hasStrictFDerivAt_norm_sq y).hasFDerivAt
  rw [show ((fun x : ℝ ↦ Real.sqrt x) ∘ fun w : H ↦ ‖w‖ ^ 2) = fun w ↦ ‖w‖ from
    funext fun w ↦ Real.sqrt_sq (norm_nonneg w), Real.sqrt_sq hpos.le] at hcomp
  refine hcomp.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  simp only [smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, innerSL_apply_apply]
  field_simp [hpos.ne']

private lemma isLocallyLipschitzAt_of_lipschitzWith {E : Type*} [SeminormedAddCommGroup E]
    {K : ℝ≥0} {f : E → ℝ} (hf : LipschitzWith K f) (x : E) :
    IsLocallyLipschitzAt f x :=
  ⟨K, K.coe_nonneg, Set.univ, univ_mem, fun y _ z _ ↦ by
    simpa [Real.dist_eq, dist_eq_norm] using hf.dist_le_mul y z⟩

private lemma isLocallyLipschitzAt_infDist {E : Type*} [SeminormedAddCommGroup E]
    (S : Set E) (x : E) : IsLocallyLipschitzAt (fun z ↦ Metric.infDist z S) x :=
  isLocallyLipschitzAt_of_lipschitzWith (Metric.lipschitz_infDist_pt S) x

private lemma limitingNormalCone_eq_of_inter_nhds {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {S₁ S₂ U : Set E} {x : E} (hU : U ∈ 𝓝 x) (hEq : S₁ ∩ U = S₂ ∩ U) :
    limitingNormalCone S₁ x = limitingNormalCone S₂ x := by
  have hfre : ∀ {A B : Set E} {z : E}, U ∈ 𝓝 z → A ∩ U = B ∩ U →
      frechetNormalCone A z = frechetNormalCone B z := fun {A B z} hUz hAB ↦ by
    have hz_iff : z ∈ A ↔ z ∈ B := by
      simpa [mem_inter_iff, mem_of_mem_nhds hUz] using congrArg (z ∈ ·) hAB
    have hnhds : 𝓝[A] z = 𝓝[B] z := by
      rw [← nhdsWithin_inter_of_mem' (nhdsWithin_le_nhds hUz), hAB,
        nhdsWithin_inter_of_mem' (nhdsWithin_le_nhds hUz)]
    ext ξ; simp only [mem_frechetNormalCone_iff, hz_iff, hnhds]
  suffices hsub : ∀ {A B : Set E}, A ∩ U = B ∩ U → limitingNormalCone A x ⊆ limitingNormalCone B x
    from Subset.antisymm (hsub hEq) (hsub hEq.symm)
  intro A B hAB ξ ⟨u, η, hmem, hu, hη⟩
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hu.eventually (interior_mem_nhds.2 hU))
  refine ⟨fun n ↦ u (n + N), fun n ↦ η (n + N), fun n ↦ ?_,
    hu.comp (tendsto_add_atTop_nat N), hη.comp (tendsto_add_atTop_nat N)⟩
  rw [← hfre (Filter.mem_of_superset
    (isOpen_interior.mem_nhds (hN _ (Nat.le_add_left N n))) interior_subset) hAB]
  exact hmem (n + N)

private lemma mem_innerLimitingNormalCone_of_tendsto {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {S : Set H} {x v : H} {p w : ℕ → H}
    (hmem : ∀ n, w n ∈ innerLimitingNormalCone S (p n))
    (hp : Tendsto p atTop (𝓝 x)) (hw : Tendsto w atTop (𝓝 v)) :
    v ∈ innerLimitingNormalCone S x := by
  have hex (k : ℕ) : ∃ y z : H, y ∈ S ∧ z ∈ innerFrechetNormalCone S y ∧
      dist y (p k) < (1 : ℝ) / ((k : ℝ) + 1) ∧ dist z (w k) < (1 : ℝ) / ((k : ℝ) + 1) := by
    rcases mem_innerLimitingNormalCone_iff_exists_seq.1 (hmem k) with ⟨u, d, huS, hu, hd, hud⟩
    obtain ⟨N, h1, h2⟩ := ((hu.eventually (Metric.ball_mem_nhds (p k) (inv_nat_pos k))).and
      (hd.eventually (Metric.ball_mem_nhds (w k) (inv_nat_pos k)))).exists
    exact ⟨u N, d N, huS N, hud N, h1, h2⟩
  choose y z hyS hyz hyd hzd using hex
  exact mem_innerLimitingNormalCone_iff_exists_seq.2
    ⟨y, z, hyS, tendsto_of_dist_lt_one_div hyd hp, tendsto_of_dist_lt_one_div hzd hw, hyz⟩

/-! ### Unit Normal Truncation and Nonconvex Distance Subdifferentials -/

section DistanceSubdiff

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Unit normal truncation associated with the metric distance function to `S : Set H` at `x : H`:
on `S`, `innerLimitingNormalCone S x ∩ Metric.closedBall 0 1`; off `S`, the set of normalized
nearest-point residuals `(Metric.infDist x S)⁻¹ • (x - p)` for `p ∈ nearestPts S x`. -/
noncomputable def unitTruncNormal (S : Set H) (x : H) : Set H := by
  classical
  exact if x ∈ S then innerLimitingNormalCone S x ∩ Metric.closedBall 0 1
    else (fun p ↦ (Metric.infDist x S)⁻¹ • (x - p)) '' nearestPts S x

/-- Definitional unfolding of `VariationalAnalysis.unitTruncNormal`. -/
theorem unitTruncNormal_def (S : Set H) (x : H) :
    unitTruncNormal S x = (by
      classical
      exact if x ∈ S then innerLimitingNormalCone S x ∩ Metric.closedBall 0 1
        else (fun p ↦ (Metric.infDist x S)⁻¹ • (x - p)) '' nearestPts S x) := rfl

/-- Evaluation of `VariationalAnalysis.unitTruncNormal` at `x ∈ S`. -/
@[simp, grind =]
theorem unitTruncNormal_of_mem {S : Set H} {x : H} (hx : x ∈ S) :
    unitTruncNormal S x = innerLimitingNormalCone S x ∩ Metric.closedBall 0 1 := by
  classical simp [unitTruncNormal_def, hx]

/-- Evaluation of `VariationalAnalysis.unitTruncNormal` at `x ∉ S`. -/
@[simp, grind =]
theorem unitTruncNormal_of_notMem {S : Set H} {x : H} (hx : x ∉ S) :
    unitTruncNormal S x = (fun p ↦ (Metric.infDist x S)⁻¹ • (x - p)) '' nearestPts S x := by
  classical simp [unitTruncNormal_def, hx]

/-- Every element of `unitTruncNormal S x` for `x ∉ S` has unit norm `‖v‖ = 1`. -/
theorem norm_eq_one_of_mem_unitTruncNormal_of_notMem {S : Set H} {x v : H}
    (hx : x ∉ S) (hv : v ∈ unitTruncNormal S x) : ‖v‖ = 1 := by
  rw [unitTruncNormal_of_notMem hx] at hv
  rcases hv with ⟨p, hp, rfl⟩
  obtain ⟨hpS, hdist⟩ := mem_nearestPts_iff_dist_eq_infDist.1 hp
  have hxp : x ≠ p := fun h ↦ hx (h ▸ hpS)
  have hd_eq : Metric.infDist x S = ‖x - p‖ := by rw [← hdist, dist_eq_norm]
  have hd_pos : 0 < Metric.infDist x S := hd_eq ▸ norm_pos_iff.2 (sub_ne_zero.2 hxp)
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hd_pos.le), ← hd_eq, inv_mul_cancel₀ hd_pos.ne']

/-- Every element of `unitTruncNormal S x` satisfies `‖v‖ ≤ 1`. -/
theorem norm_le_one_of_mem_unitTruncNormal {S : Set H} {x v : H}
    (hv : v ∈ unitTruncNormal S x) : ‖v‖ ≤ 1 := by
  by_cases hx : x ∈ S
  · rw [unitTruncNormal_of_mem hx] at hv
    simpa [Metric.mem_closedBall, dist_zero_right] using hv.2
  · exact (norm_eq_one_of_mem_unitTruncNormal_of_notMem hx hv).le

private lemma innerLimitingNormalCone_eq_normalCone_of_convex {S : Set H} {x : H}
    (hS : Convex ℝ S) (hx : x ∈ S) :
    innerLimitingNormalCone S x = Optimization.normalCone S x := by
  ext v
  rw [mem_innerLimitingNormalCone_iff, limitingNormalCone_eq_frechetNormalCone_of_convex hS hx,
    mem_frechetNormalCone_iff_of_convex hS hx, Optimization.mem_normalCone_iff]
  exact ⟨fun h ↦ ⟨hx, h⟩, fun h ↦ h.2⟩

/-- For a nonempty closed convex subset `S` of a complete real inner product space, the global
convex subdifferential of `Metric.infDist · S` coincides with `unitTruncNormal S`. -/
theorem unitTruncNormal_eq_subdifferential_infDist_of_convex [CompleteSpace H] {S : Set H}
    (hS_ne : S.Nonempty) (hS_cl : IsClosed S) (hS_conv : Convex ℝ S) (x : H) :
    TauCeti.subdifferential (innerₗ H) (fun z ↦ (Metric.infDist z S : EReal)) x =
      unitTruncNormal S x := by
  by_cases hx : x ∈ S
  · rw [subdifferential_innerₗ_infDist_of_mem hx, unitTruncNormal_of_mem hx,
      innerLimitingNormalCone_eq_normalCone_of_convex hS_conv hx]
  · rw [subdifferential_innerₗ_infDist_of_notMem hS_ne hS_cl hS_conv hx,
      unitTruncNormal_of_notMem hx]
    have hproj : Optimization.metricProj S x ∈ nearestPts S x :=
      (mem_nearestPts_iff_inner_le_zero_of_convex hS_conv).2
        ⟨Optimization.metricProj_mem hS_ne hS_cl hS_conv x,
          fun z hz ↦ Optimization.inner_sub_metricProj_le_zero hS_ne hS_cl hS_conv x hz⟩
    have hnear_eq : nearestPts S x = {Optimization.metricProj S x} :=
      Set.ext fun y ↦ ⟨fun hy ↦ subsingleton_nearestPts_of_convex hS_conv x hy hproj,
        fun hy ↦ hy.symm ▸ hproj⟩
    rw [hnear_eq, Set.image_singleton]

private lemma norm_le_one_of_mem_innerFrechetSubdiff_infDist {S : Set H} {u v : H}
    (hv : v ∈ innerFrechetSubdiff (fun z ↦ (Metric.infDist z S : EReal)) u) : ‖v‖ ≤ 1 := by
  by_cases hv0 : v = 0
  · simp [hv0]
  · have hv_pos : 0 < ‖v‖ := norm_pos_iff.2 hv0
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨δ, hδ, hball⟩ := (mem_innerFrechetSubdiff_iff_exists_pos.1 hv).2.2 ε hε
    let t : ℝ := δ / (2 * ‖v‖)
    have ht_pos : 0 < t := div_pos hδ (by positivity)
    have hnorm : ‖(u + t • v) - u‖ < δ := by
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht_pos.le]
      calc (δ / (2 * ‖v‖)) * ‖v‖ = δ / 2 := by field_simp [hv_pos.ne']
        _ < δ := half_lt_self hδ
    have hfre := hball (u + t • v) hnorm
    rw [EReal.toReal_coe, EReal.coe_le_coe_iff, add_sub_cancel_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq, norm_smul, Real.norm_of_nonneg ht_pos.le] at hfre
    have hlip := (Metric.lipschitz_infDist_pt S).dist_le_mul (u + t • v) u
    rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg ht_pos.le] at hlip
    have h1 : t * ‖v‖ * (‖v‖ - ε) ≤ t * ‖v‖ * 1 := by nlinarith [(le_abs_self _).trans hlip]
    linarith [le_of_mul_le_mul_left h1 (mul_pos ht_pos hv_pos)]

private lemma eq_of_mem_innerFrechetSubdiff_of_hasFDerivAt_upper {g : H → ℝ} {u v w : H}
    {f : H → EReal} (hv : v ∈ innerFrechetSubdiff f u) (hfu : f u = (g u : EReal))
    (hle : ∀ z, f z ≤ (g z : EReal)) (hderiv : HasFDerivAt g (innerSL ℝ w) u) : v = w := by
  have hsub : ∀ h : H, ⟪v - w, h⟫_ℝ ≤ 0 := fun h ↦ by
    by_cases hh0 : h = 0
    · simp [hh0]
    · have hh_pos : 0 < ‖h‖ := norm_pos_iff.2 hh0
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      have hε' : 0 < ε / (2 * ‖h‖) := div_pos hε (by positivity)
      obtain ⟨δ₁, hδ₁, hfre⟩ := (mem_innerFrechetSubdiff_iff_exists_pos.1 hv).2.2 _ hε'
      obtain ⟨δ₂, hδ₂, hd⟩ := Metric.mem_nhds_iff.1 (hderiv.isLittleO.bound hε')
      let t : ℝ := min δ₁ δ₂ / (2 * ‖h‖)
      have ht_pos : 0 < t := div_pos (lt_min hδ₁ hδ₂) (by positivity)
      have hth : ‖t • h‖ < min δ₁ δ₂ := by
        rw [norm_smul, Real.norm_of_nonneg ht_pos.le]
        calc (min δ₁ δ₂ / (2 * ‖h‖)) * ‖h‖ = min δ₁ δ₂ / 2 := by field_simp [hh_pos.ne']
          _ < min δ₁ δ₂ := half_lt_self (lt_min hδ₁ hδ₂)
      have h1 := (hfre (u + t • h) (by
        rw [add_sub_cancel_left]; exact hth.trans_le (min_le_left _ _))).trans (hle (u + t • h))
      rw [hfu, EReal.toReal_coe, EReal.coe_le_coe_iff, add_sub_cancel_left] at h1
      have h2 : |g (u + t • h) - g u - t * ⟪w, h⟫_ℝ| ≤
          (ε / (2 * ‖h‖)) * (t * ‖h‖) := by
        have h2' : ‖g (u + t • h) - g u - (innerSL ℝ w) (u + t • h - u)‖ ≤
            (ε / (2 * ‖h‖)) * ‖u + t • h - u‖ := hd (Metric.mem_ball.2 <| by
          rw [dist_eq_norm, add_sub_cancel_left]; exact hth.trans_le (min_le_right _ _))
        rwa [add_sub_cancel_left, Real.norm_eq_abs, innerSL_apply_apply, real_inner_smul_right,
          norm_smul, Real.norm_of_nonneg ht_pos.le] at h2'
      have hcomb : t * ⟪v - w, h⟫_ℝ ≤ t * ((ε / ‖h‖) * ‖h‖) := by
        rw [inner_sub_left]
        rw [real_inner_smul_right, norm_smul, Real.norm_of_nonneg ht_pos.le] at h1
        have h2_upper : g (u + t • h) - g u - t * ⟪w, h⟫_ℝ ≤ (ε / (2 * ‖h‖)) * (t * ‖h‖) :=
          (abs_le.1 h2).2
        have hhalf : (ε / (2 * ‖h‖)) * (t * ‖h‖) + (ε / (2 * ‖h‖)) * (t * ‖h‖) =
            t * ((ε / ‖h‖) * ‖h‖) := by ring
        linarith
      rw [div_mul_cancel₀ ε hh_pos.ne', mul_le_mul_iff_right₀ ht_pos] at hcomb
      linarith
  exact sub_eq_zero.1 <| inner_self_eq_zero.1 <| le_antisymm (hsub (v - w))
    (by have := hsub (-(v - w)); rw [inner_neg_right] at this; linarith)

private lemma eq_residual_of_mem_innerFrechetSubdiff_infDist_of_notMem {S : Set H} {u p v : H}
    (hu : u ∉ S) (hp : p ∈ nearestPts S u)
    (hv : v ∈ innerFrechetSubdiff (fun z ↦ (Metric.infDist z S : EReal)) u) :
    v = (Metric.infDist u S)⁻¹ • (u - p) ∧ v ∈ innerFrechetNormalCone S p := by
  obtain ⟨hpS, hdist⟩ := mem_nearestPts_iff_dist_eq_infDist.1 hp
  have hup : u - p ≠ 0 := sub_ne_zero.2 fun h ↦ hu (h ▸ hpS)
  have hd_eq : Metric.infDist u S = ‖u - p‖ := by rw [← hdist, dist_eq_norm]
  have hd_pos : 0 < Metric.infDist u S := hd_eq ▸ norm_pos_iff.2 hup
  have hderiv : HasFDerivAt (fun z : H ↦ ‖z - p‖)
      (innerSL ℝ ((Metric.infDist u S)⁻¹ • (u - p))) u := by
    refine ((hasFDerivAt_norm_of_ne_zero hup).comp u
      ((hasFDerivAt_id u).sub_const p)).congr_fderiv ?_
    ext w
    simp [hd_eq]
  have hv_eq : v = (Metric.infDist u S)⁻¹ • (u - p) :=
    eq_of_mem_innerFrechetSubdiff_of_hasFDerivAt_upper hv
      (by simp [hd_eq])
      (fun z ↦ EReal.coe_le_coe_iff.2 <| by
        rw [← dist_eq_norm]; exact Metric.infDist_le_dist_of_mem hpS)
      hderiv
  refine ⟨hv_eq, hv_eq ▸ smul_mem_innerFrechetNormalCone (inv_nonneg.2 hd_pos.le)
    (sub_mem_innerFrechetNormalCone_of_isMinOn_norm hpS fun y hy ↦ ?_)⟩
  simpa [dist_eq_norm] using hp.2 y hy

/-- For any subset `S` of a finite-dimensional real inner product space `H`, the primal horizon
subdifferential of `Metric.infDist · S` at every `x : H` is `{0}`. -/
theorem innerHorizonSubdiff_infDist_eq_singleton_zero [FiniteDimensional ℝ H] (S : Set H)
    (x : H) :
    innerHorizonSubdiff (fun z ↦ (Metric.infDist z S : EReal)) x = {0} := by
  ext v
  rw [mem_innerHorizonSubdiff_iff,
    horizonSubdiff_coe_eq_singleton_zero_of_isLocallyLipschitzAt
      (isLocallyLipschitzAt_infDist S x),
    mem_singleton_iff, mem_singleton_iff, innerSL_eq_zero_iff]

/-- At any `x ∈ S` for a nonempty closed set `S` in a finite-dimensional real inner product space,
`innerFrechetSubdiff (fun z ↦ (Metric.infDist z S : EReal)) x` equals
`innerFrechetNormalCone S x ∩ Metric.closedBall 0 1`. -/
theorem innerFrechetSubdiff_infDist_of_mem [FiniteDimensional ℝ H] {S : Set H}
    (hS_ne : S.Nonempty) (hS_cl : IsClosed S) {x : H} (hx : x ∈ S) :
    innerFrechetSubdiff (fun z ↦ (Metric.infDist z S : EReal)) x =
      innerFrechetNormalCone S x ∩ Metric.closedBall 0 1 := by
  ext v
  simp only [Set.mem_inter_iff, Metric.mem_closedBall, dist_zero_right]
  constructor
  · intro hv
    refine ⟨?_, norm_le_one_of_mem_innerFrechetSubdiff_infDist hv⟩
    rw [mem_innerFrechetNormalCone_iff_exists_pos]
    refine ⟨hx, fun ε hε ↦ ?_⟩
    obtain ⟨δ, hδ, hball⟩ := (mem_innerFrechetSubdiff_iff_exists_pos.1 hv).2.2 ε hε
    refine ⟨δ, hδ, fun y hy hynorm ↦ ?_⟩
    have h1 := hball y hynorm
    rw [Metric.infDist_zero_of_mem hx, Metric.infDist_zero_of_mem hy, EReal.coe_zero,
      EReal.toReal_zero, ← EReal.coe_zero, EReal.coe_le_coe_iff] at h1
    linarith
  · rintro ⟨hv_cone, hv_norm⟩
    rw [mem_innerFrechetNormalCone_iff_exists_pos] at hv_cone
    rw [mem_innerFrechetSubdiff_iff_exists_pos]
    refine ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, fun ε hε ↦ ?_⟩
    obtain ⟨δ, hδ, hball⟩ := hv_cone.2 (ε / 2) (half_pos hε)
    refine ⟨δ / 2, half_pos hδ, fun z hz ↦ ?_⟩
    rw [Metric.infDist_zero_of_mem hx, EReal.coe_zero, EReal.toReal_zero, zero_add,
      EReal.coe_le_coe_iff]
    obtain ⟨p, hp⟩ := nonempty_nearestPts_of_isClosed hS_ne hS_cl z
    obtain ⟨hpS, hdist⟩ := mem_nearestPts_iff_dist_eq_infDist.1 hp
    have hzp : ‖z - p‖ = Metric.infDist z S := by rw [← dist_eq_norm, hdist]
    have hzp_le : ‖z - p‖ ≤ ‖z - x‖ := by
      rw [hzp, ← dist_eq_norm]; exact Metric.infDist_le_dist_of_mem hx
    have hpx_le : ‖p - x‖ ≤ 2 * ‖z - x‖ := calc
      ‖p - x‖ ≤ ‖p - z‖ + ‖z - x‖ := norm_sub_le_norm_sub_add_norm_sub p z x
      _ = ‖z - p‖ + ‖z - x‖ := by rw [norm_sub_rev p z]
      _ ≤ 2 * ‖z - x‖ := by linarith
    have hpx_lt : ‖p - x‖ < δ := by linarith
    have h1 : ⟪v, p - x⟫_ℝ ≤ (ε / 2) * ‖p - x‖ := hball p hpS hpx_lt
    have h2 : ⟪v, z - p⟫_ℝ ≤ Metric.infDist z S := calc
      ⟪v, z - p⟫_ℝ ≤ ‖v‖ * ‖z - p‖ := real_inner_le_norm v (z - p)
      _ ≤ 1 * ‖z - p‖ := mul_le_mul_of_nonneg_right hv_norm (norm_nonneg _)
      _ = Metric.infDist z S := by rw [one_mul, hzp]
    have hsplit : ⟪v, z - x⟫_ℝ = ⟪v, z - p⟫_ℝ + ⟪v, p - x⟫_ℝ := by
      rw [← inner_add_right, sub_add_sub_cancel]
    linarith [mul_le_mul_of_nonneg_left hpx_le (half_pos hε).le]

/-- **Nonconvex distance limiting subdifferential on `S`**: for a nonempty closed subset `S` of a
finite-dimensional real inner product space and `x ∈ S`,
`innerLimitingSubdiff (fun z ↦ (Metric.infDist z S : EReal)) x =
  innerLimitingNormalCone S x ∩ Metric.closedBall 0 1`. -/
theorem innerLimitingSubdiff_infDist_of_mem [FiniteDimensional ℝ H] {S : Set H}
    (hS_ne : S.Nonempty) (hS_cl : IsClosed S) {x : H} (hx : x ∈ S) :
    innerLimitingSubdiff (fun z ↦ (Metric.infDist z S : EReal)) x =
      innerLimitingNormalCone S x ∩ Metric.closedBall 0 1 := by
  ext v
  simp only [Set.mem_inter_iff, Metric.mem_closedBall, dist_zero_right]
  constructor
  · intro hv
    rcases mem_innerLimitingSubdiff_iff_exists_seq.1 hv with ⟨_, _, u, d, hmem, hu, _, hd⟩
    have hv_norm : ‖v‖ ≤ 1 := le_of_tendsto' hd.norm fun n ↦
      norm_le_one_of_mem_innerFrechetSubdiff_infDist (hmem n)
    refine ⟨?_, hv_norm⟩
    have hex (n : ℕ) : ∃ p ∈ S, d n ∈ innerFrechetNormalCone S p ∧
        ‖p - x‖ ≤ 2 * ‖u n - x‖ := by
      by_cases hun : u n ∈ S
      · refine ⟨u n, hun, ?_, by linarith [norm_nonneg (u n - x)]⟩
        exact ((innerFrechetSubdiff_infDist_of_mem hS_ne hS_cl hun) ▸ hmem n).1
      · obtain ⟨p, hp⟩ := nonempty_nearestPts_of_isClosed hS_ne hS_cl (u n)
        have hd_cone := (eq_residual_of_mem_innerFrechetSubdiff_infDist_of_notMem hun hp (hmem n)).2
        obtain ⟨hpS, hdist⟩ := mem_nearestPts_iff_dist_eq_infDist.1 hp
        have hup : ‖u n - p‖ ≤ ‖u n - x‖ := by
          rw [← dist_eq_norm, hdist, ← dist_eq_norm]; exact Metric.infDist_le_dist_of_mem hx
        refine ⟨p, hpS, hd_cone, ?_⟩
        calc ‖p - x‖ ≤ ‖p - u n‖ + ‖u n - x‖ := norm_sub_le_norm_sub_add_norm_sub p (u n) x
          _ = ‖u n - p‖ + ‖u n - x‖ := by rw [norm_sub_rev p (u n)]
          _ ≤ 2 * ‖u n - x‖ := by linarith
    choose p hpS hp_cone hp_dist using hex
    have hp_lim : Tendsto p atTop (𝓝 x) :=
      tendsto_iff_norm_sub_tendsto_zero.2 <| squeeze_zero (fun _ ↦ norm_nonneg _) hp_dist <| by
        simpa [mul_zero] using (tendsto_iff_norm_sub_tendsto_zero.1 hu).const_mul 2
    exact mem_innerLimitingNormalCone_iff_exists_seq.2 ⟨p, d, hpS, hp_lim, hd, hp_cone⟩
  · rintro ⟨hv_cone, hv_norm⟩
    rcases mem_innerLimitingNormalCone_iff_exists_seq.1 hv_cone with ⟨u, w, huS, hu, hw, hmem⟩
    let c : ℕ → ℝ := fun n ↦ (max ‖w n‖ 1)⁻¹
    have hc_pos : ∀ n, 0 < c n := fun n ↦ inv_pos.2 (lt_max_of_lt_right zero_lt_one)
    have hc_lim : Tendsto c atTop (𝓝 1) := by
      have hmax : Tendsto (fun n ↦ max ‖w n‖ 1) atTop (𝓝 (max ‖v‖ 1)) :=
        hw.norm.max tendsto_const_nhds
      rw [max_eq_right hv_norm] at hmax
      simpa using hmax.inv₀ one_ne_zero
    let w' : ℕ → H := fun n ↦ c n • w n
    have hw'_fre : ∀ n, w' n ∈ innerFrechetSubdiff (fun z ↦ (Metric.infDist z S : EReal)) (u n) :=
      fun n ↦ by
        rw [innerFrechetSubdiff_infDist_of_mem hS_ne hS_cl (huS n)]
        refine ⟨smul_mem_innerFrechetNormalCone (hc_pos n).le (hmem n), ?_⟩
        rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (hc_pos n).le]
        dsimp [c]
        exact (inv_mul_le_iff₀ (lt_max_of_lt_right zero_lt_one)).2
          (by rw [mul_one]; exact le_max_left _ _)
    have hval : Tendsto (fun n ↦ ((Metric.infDist (u n) S : EReal)).toReal) atTop
        (𝓝 ((Metric.infDist x S : EReal).toReal)) := by
      simpa only [EReal.toReal_coe, Function.comp_def] using
        ((Metric.lipschitz_infDist_pt S).continuous.tendsto x).comp hu
    exact mem_innerLimitingSubdiff_iff_exists_seq.2
      ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, u, w', hw'_fre, hu, hval,
        by simpa [w', one_smul] using hc_lim.smul hw⟩

/-- **Nonconvex distance limiting subdifferential off `S`**: for a nonempty closed subset `S` of a
finite-dimensional real inner product space and `x ∉ S`,
`innerLimitingSubdiff (fun z ↦ (Metric.infDist z S : EReal)) x` equals the set of unit residuals
`(Metric.infDist x S)⁻¹ • (x - p)` over `p ∈ nearestPts S x`. -/
theorem innerLimitingSubdiff_infDist_of_notMem [FiniteDimensional ℝ H] {S : Set H}
    (hS_ne : S.Nonempty) (hS_cl : IsClosed S) {x : H} (hx : x ∉ S) :
    innerLimitingSubdiff (fun z ↦ (Metric.infDist z S : EReal)) x =
      (fun p ↦ (Metric.infDist x S)⁻¹ • (x - p)) '' nearestPts S x := by
  have hd_pos : 0 < Metric.infDist x S := (hS_cl.notMem_iff_infDist_pos hS_ne).1 hx
  ext v
  constructor
  · intro hv
    rcases mem_innerLimitingSubdiff_iff_exists_seq.1 hv with ⟨_, _, u, d, hmem, hu, _, hd⟩
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hu.eventually (hS_cl.isOpen_compl.mem_nhds hx))
    have hex (n : ℕ) : ∃ p ∈ nearestPts S (u (n + N)),
        p = u (n + N) - (Metric.infDist (u (n + N)) S) • d (n + N) := by
      have hun : u (n + N) ∉ S := hN (n + N) (Nat.le_add_left N n)
      obtain ⟨p, hp⟩ := nonempty_nearestPts_of_isClosed hS_ne hS_cl (u (n + N))
      have hd_eq := (eq_residual_of_mem_innerFrechetSubdiff_infDist_of_notMem hun hp
        (hmem (n + N))).1
      have hpos_n : 0 < Metric.infDist (u (n + N)) S := (hS_cl.notMem_iff_infDist_pos hS_ne).1 hun
      refine ⟨p, hp, ?_⟩
      rw [hd_eq, smul_smul, mul_inv_cancel₀ hpos_n.ne', one_smul, sub_sub_cancel]
    choose p hp_near hp_eq using hex
    let p₀ : H := x - (Metric.infDist x S) • v
    have huN : Tendsto (fun n ↦ u (n + N)) atTop (𝓝 x) := hu.comp (tendsto_add_atTop_nat N)
    have hdN : Tendsto (fun n ↦ d (n + N)) atTop (𝓝 v) := hd.comp (tendsto_add_atTop_nat N)
    have hinfN : Tendsto (fun n ↦ Metric.infDist (u (n + N)) S) atTop (𝓝 (Metric.infDist x S)) :=
      ((Metric.lipschitz_infDist_pt S).continuous.tendsto x).comp huN
    have hp_lim : Tendsto p atTop (𝓝 p₀) :=
      (huN.sub (hinfN.smul hdN)).congr fun n ↦ (hp_eq n).symm
    have hp₀_S : p₀ ∈ S := hS_cl.mem_of_tendsto hp_lim (Eventually.of_forall fun n ↦ (hp_near n).1)
    have hp₀_dist : dist x p₀ = Metric.infDist x S := by
      have hdist_seq : ∀ n, dist (u (n + N)) (p n) = Metric.infDist (u (n + N)) S := fun n ↦
        (mem_nearestPts_iff_dist_eq_infDist.1 (hp_near n)).2
      exact tendsto_nhds_unique (huN.dist hp_lim)
        (hinfN.congr fun n ↦ (hdist_seq n).symm)
    refine ⟨p₀, mem_nearestPts_iff_dist_eq_infDist.2 ⟨hp₀_S, hp₀_dist⟩, ?_⟩
    dsimp [p₀]
    rw [sub_sub_cancel, smul_smul, inv_mul_cancel₀ hd_pos.ne', one_smul]
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨hpS, hdist⟩ := mem_nearestPts_iff_dist_eq_infDist.1 hp
    have hd_eq : Metric.infDist x S = ‖x - p‖ := by rw [← hdist, dist_eq_norm]
    have hxp : x - p ≠ 0 := sub_ne_zero.2 fun h ↦ hx (h ▸ hpS)
    let t : ℕ → ℝ := fun n ↦ (1 : ℝ) / ((n : ℝ) + 2)
    have ht_pos : ∀ n, 0 < t n := fun n ↦ by dsimp [t]; positivity
    have ht_lt1 : ∀ n, t n < 1 := fun n ↦ by
      dsimp [t]; rw [div_lt_one (by positivity)]; linarith
    have ht_lim : Tendsto t atTop (𝓝 0) := by
      have hcomp := tendsto_inv_nat.comp (tendsto_add_atTop_nat 1)
      refine hcomp.congr fun n ↦ ?_
      change (1 : ℝ) / (((n + 1 : ℕ) : ℝ) + 1) = (1 : ℝ) / ((n : ℝ) + 2)
      push_cast; ring
    let u : ℕ → H := fun n ↦ x - t n • (x - p)
    have hu_lim : Tendsto u atTop (𝓝 x) := by
      simpa [u, zero_smul, sub_zero] using tendsto_const_nhds.sub (ht_lim.smul_const (x - p))
    let w : H := (Metric.infDist x S)⁻¹ • (x - p)
    have hfre : ∀ n, w ∈ innerFrechetSubdiff (fun z ↦ (Metric.infDist z S : EReal)) (u n) :=
      fun n ↦ by
        have hun_sub : u n - x = -(t n • (x - p)) := by dsimp [u]; abel
        have hun_ne : u n - x ≠ 0 := by
          rw [hun_sub, neg_ne_zero]; exact smul_ne_zero (ht_pos n).ne' hxp
        have hun_norm : ‖u n - x‖ = t n * Metric.infDist x S := by
          rw [hun_sub, norm_neg, norm_smul, Real.norm_of_nonneg (ht_pos n).le, hd_eq]
        have hun_inf : Metric.infDist (u n) S = Metric.infDist x S - ‖u n - x‖ := by
          refine le_antisymm ?_ ?_
          · have hup : u n - p = (1 - t n) • (x - p) := by
              dsimp [u]; rw [sub_smul, one_smul]; abel
            calc Metric.infDist (u n) S ≤ dist (u n) p := Metric.infDist_le_dist_of_mem hpS
              _ = ‖u n - p‖ := dist_eq_norm _ _
              _ = (1 - t n) * Metric.infDist x S := by
                rw [hup, norm_smul, Real.norm_of_nonneg (sub_pos.2 (ht_lt1 n)).le, hd_eq]
              _ = Metric.infDist x S - ‖u n - x‖ := by rw [hun_norm]; ring
          · have htri := Metric.infDist_le_infDist_add_dist (x := x) (y := u n) (s := S)
            rw [dist_comm, dist_eq_norm] at htri; linarith
        have hderiv : HasFDerivAt (fun z : H ↦ Metric.infDist x S - ‖z - x‖)
            (innerSL ℝ w) (u n) := by
          refine ((hasFDerivAt_const (Metric.infDist x S) (u n)).sub
            ((hasFDerivAt_norm_of_ne_zero hun_ne).comp (u n)
              ((hasFDerivAt_id (u n)).sub_const x))).congr_fderiv ?_
          ext y
          change 0 - (‖u n - x‖⁻¹ * ⟪u n - x, y⟫_ℝ) = ⟪w, y⟫_ℝ
          rw [zero_sub, hun_norm, hun_sub, inner_neg_left, mul_neg, neg_neg, real_inner_smul_left]
          dsimp [w]
          rw [real_inner_smul_left]
          field_simp [(ht_pos n).ne', hd_pos.ne']
        rw [mem_innerFrechetSubdiff_iff_exists_pos]
        refine ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, fun ε hε ↦ ?_⟩
        obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 (hderiv.isLittleO.bound hε)
        refine ⟨δ, hδ, fun z hz ↦ ?_⟩
        rw [EReal.toReal_coe, EReal.coe_le_coe_iff]
        have herr : ‖(Metric.infDist x S - ‖z - x‖) - (Metric.infDist x S - ‖u n - x‖) -
            (innerSL ℝ w) (z - u n)‖ ≤ ε * ‖z - u n‖ :=
          hball (Metric.mem_ball.2 (by rwa [dist_eq_norm]))
        rw [Real.norm_eq_abs, innerSL_apply_apply, ← hun_inf] at herr
        have hlow : Metric.infDist x S - ‖z - x‖ ≤ Metric.infDist z S := by
          have htri := Metric.infDist_le_infDist_add_dist (x := x) (y := z) (s := S)
          rw [dist_comm, dist_eq_norm] at htri; linarith
        linarith [(abs_le.1 herr).1]
    have hval : Tendsto (fun n ↦ ((Metric.infDist (u n) S : EReal)).toReal) atTop
        (𝓝 ((Metric.infDist x S : EReal).toReal)) := by
      simpa only [EReal.toReal_coe, Function.comp_def] using
        ((Metric.lipschitz_infDist_pt S).continuous.tendsto x).comp hu_lim
    exact mem_innerLimitingSubdiff_iff_exists_seq.2
      ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, u, fun _ ↦ w, hfre, hu_lim, hval, tendsto_const_nhds⟩

/-- Out-of-set inclusion `innerLimitingSubdiff (fun z ↦ (Metric.infDist z S : EReal)) x ⊆
(fun p ↦ (Metric.infDist x S)⁻¹ • (x - p)) '' nearestPts S x` for `x ∉ S`. -/
theorem innerLimitingSubdiff_infDist_subset_of_notMem [FiniteDimensional ℝ H] {S : Set H}
    (hS_ne : S.Nonempty) (hS_cl : IsClosed S) {x : H} (hx : x ∉ S) :
    innerLimitingSubdiff (fun z ↦ (Metric.infDist z S : EReal)) x ⊆
      (fun p ↦ (Metric.infDist x S)⁻¹ • (x - p)) '' nearestPts S x :=
  (innerLimitingSubdiff_infDist_of_notMem hS_ne hS_cl hx).subset

/-- Exact equality `innerLimitingSubdiff (fun z ↦ (Metric.infDist z S : EReal)) x =
unitTruncNormal S x` for any nonempty closed subset `S` of a finite-dimensional real inner product
space. -/
theorem innerLimitingSubdiff_infDist_eq_unitTruncNormal [FiniteDimensional ℝ H] {S : Set H}
    (hS_ne : S.Nonempty) (hS_cl : IsClosed S) (x : H) :
    innerLimitingSubdiff (fun z ↦ (Metric.infDist z S : EReal)) x = unitTruncNormal S x := by
  by_cases hx : x ∈ S
  · rw [innerLimitingSubdiff_infDist_of_mem hS_ne hS_cl hx, unitTruncNormal_of_mem hx]
  · rw [innerLimitingSubdiff_infDist_of_notMem hS_ne hS_cl hx, unitTruncNormal_of_notMem hx]

/-- Global inclusion `innerLimitingSubdiff (fun z ↦ (Metric.infDist z S : EReal)) x ⊆
unitTruncNormal S x` for any nonempty closed subset `S` of a finite-dimensional real inner product
space. -/
theorem innerLimitingSubdiff_infDist_subset_unitTruncNormal [FiniteDimensional ℝ H] {S : Set H}
    (hS_ne : S.Nonempty) (hS_cl : IsClosed S) (x : H) :
    innerLimitingSubdiff (fun z ↦ (Metric.infDist z S : EReal)) x ⊆ unitTruncNormal S x :=
  (innerLimitingSubdiff_infDist_eq_unitTruncNormal hS_ne hS_cl x).subset

end DistanceSubdiff

/-! ### Normal-Cone Subtransversality Criterion -/

section SubtransversalityNormalCone

private lemma exists_mem_normalCone_of_mem_unitTruncNormal {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {K : Set H} {s y v : H} (hs : s ∈ K) (hv : v ∈ unitTruncNormal K y) :
    ∃ p ∈ K, v ∈ innerLimitingNormalCone K p ∧ dist p s ≤ 2 * dist y s := by
  by_cases hy : y ∈ K
  · rw [unitTruncNormal_of_mem hy] at hv
    exact ⟨y, hy, hv.1, by linarith [dist_nonneg (x := y) (y := s)]⟩
  · rw [unitTruncNormal_of_notMem hy] at hv
    rcases hv with ⟨p, hp, rfl⟩
    obtain ⟨hpK, hdist⟩ := mem_nearestPts_iff_dist_eq_infDist.1 hp
    have hyp_le : dist y p ≤ dist y s := hdist ▸ Metric.infDist_le_dist_of_mem hs
    have hcone : (Metric.infDist y K)⁻¹ • (y - p) ∈ innerLimitingNormalCone K p :=
      smul_mem_innerLimitingNormalCone (inv_nonneg.2 Metric.infDist_nonneg)
        (sub_mem_innerLimitingNormalCone_of_isMinOn_norm hpK fun z hz ↦ by
          simpa [dist_eq_norm] using hp.2 z hz)
    refine ⟨p, hpK, hcone, ?_⟩
    calc dist p s ≤ dist p y + dist y s := dist_triangle p y s
      _ = dist y p + dist y s := by rw [dist_comm p y]
      _ ≤ 2 * dist y s := by linarith

private lemma areSubtransversalAt_of_closed_normalCone {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] {K₁ K₂ : Set H} {s : H}
    (hs : s ∈ K₁ ∩ K₂) (hK₁_cl : IsClosed K₁) (hK₂_cl : IsClosed K₂)
    (hqual : ∀ v : H,
      v ∈ innerLimitingNormalCone K₁ s → -v ∈ innerLimitingNormalCone K₂ s → v = 0) :
    AreSubtransversalAt K₁ K₂ s := by
  by_contra hnot
  rw [areSubtransversalAt_iff] at hnot
  push Not at hnot
  let φ : H → ℝ := fun z ↦ Metric.infDist z K₁ + Metric.infDist z K₂
  have hφ_nn : ∀ z, 0 ≤ φ z := fun z ↦ add_nonneg Metric.infDist_nonneg Metric.infDist_nonneg
  have hφ_cont : Continuous φ :=
    (Metric.lipschitz_infDist_pt K₁).continuous.add (Metric.lipschitz_infDist_pt K₂).continuous
  choose x hx_ball hx_gt using fun k : ℕ ↦
    hnot ((k : ℝ) + 1) (by positivity) ((1 : ℝ) / ((k : ℝ) + 1)) (inv_nat_pos k)
  let d : ℕ → ℝ := fun k ↦ Metric.infDist (x k) (K₁ ∩ K₂)
  have hd_pos : ∀ k, 0 < d k := fun k ↦
    (mul_nonneg (by positivity) (hφ_nn (x k))).trans_lt (hx_gt k)
  have hφx_pos : ∀ k, 0 < φ (x k) := fun k ↦ by
    by_contra hnp; push Not at hnp
    have h0 : φ (x k) = 0 := le_antisymm hnp (hφ_nn (x k))
    have hd1 : Metric.infDist (x k) K₁ = 0 :=
      le_antisymm (by dsimp [φ] at h0; linarith [Metric.infDist_nonneg (x := x k) (s := K₂)])
        Metric.infDist_nonneg
    have hd2 : Metric.infDist (x k) K₂ = 0 :=
      le_antisymm (by dsimp [φ] at h0; linarith [Metric.infDist_nonneg (x := x k) (s := K₁)])
        Metric.infDist_nonneg
    have hmem : x k ∈ K₁ ∩ K₂ := ⟨(hK₁_cl.mem_iff_infDist_zero ⟨s, hs.1⟩).2 hd1,
      (hK₂_cl.mem_iff_infDist_zero ⟨s, hs.2⟩).2 hd2⟩
    exact (hd_pos k).ne' (Metric.infDist_zero_of_mem hmem)
  let ε : ℕ → ℝ := fun k ↦ 2 * φ (x k) / d k
  have hε_pos : ∀ k, 0 < ε k := fun k ↦ div_pos (mul_pos zero_lt_two (hφx_pos k)) (hd_pos k)
  have hε_lt : ∀ k, ε k < 2 * ((1 : ℝ) / ((k : ℝ) + 1)) := fun k ↦ by
    dsimp [ε]
    rw [div_lt_iff₀ (hd_pos k), mul_one_div, div_mul_eq_mul_div, lt_div_iff₀ (by positivity)]
    have hk := hx_gt k; dsimp [d, φ] at hk ⊢; linarith
  have hε_lim : Tendsto ε atTop (𝓝 0) :=
    squeeze_zero (fun k ↦ (hε_pos k).le) (fun k ↦ (hε_lt k).le)
      (by simpa [mul_zero] using tendsto_inv_nat.const_mul 2)
  choose y hy_ek hy_min using fun k : ℕ ↦
    hφ_cont.lowerSemicontinuous.exists_add_mul_dist_le_and_lt_add_mul_dist
      ⟨0, by rintro _ ⟨z, rfl⟩; exact hφ_nn z⟩ (hε_pos k) (x k)
  have hyx_le : ∀ k, dist (y k) (x k) ≤ d k / 2 := fun k ↦ by
    have h1 : ε k * dist (y k) (x k) ≤ φ (x k) := by linarith [hy_ek k, hφ_nn (y k)]
    dsimp [ε] at h1
    rw [div_mul_eq_mul_div, div_le_iff₀ (hd_pos k)] at h1
    have h2 : φ (x k) * (2 * dist (y k) (x k)) ≤ φ (x k) * d k := by linarith
    linarith [le_of_mul_le_mul_left h2 (hφx_pos k)]
  have hy_notMem : ∀ k, y k ∉ K₁ ∩ K₂ := fun k hyk ↦ by
    have h1 := Metric.infDist_le_infDist_add_dist (x := x k) (y := y k) (s := K₁ ∩ K₂)
    rw [Metric.infDist_zero_of_mem hyk, zero_add, dist_comm] at h1
    linarith [hyx_le k, hd_pos k]
  have hy_lim : Tendsto y atTop (𝓝 s) := by
    refine tendsto_iff_dist_tendsto_zero.2 <| squeeze_zero (fun _ ↦ dist_nonneg) (fun k ↦ ?_)
      (by simpa [mul_zero] using tendsto_inv_nat.const_mul 2)
    have hxs : dist (x k) s ≤ (1 : ℝ) / ((k : ℝ) + 1) := Metric.mem_closedBall.1 (hx_ball k)
    have hdk : d k ≤ dist (x k) s := Metric.infDist_le_dist_of_mem hs
    calc dist (y k) s ≤ dist (y k) (x k) + dist (x k) s := dist_triangle _ _ _
      _ ≤ d k / 2 + dist (x k) s := add_le_add (hyx_le k) le_rfl
      _ ≤ (1 : ℝ) / ((k : ℝ) + 1) / 2 + (1 : ℝ) / ((k : ℝ) + 1) := by linarith
      _ ≤ 2 * ((1 : ℝ) / ((k : ℝ) + 1)) := by linarith [inv_nat_pos k]
      _ = 2 * ((k : ℝ) + 1)⁻¹ := by rw [one_div]
  have hsub_step (k : ℕ) : ∃ v₁ ∈ unitTruncNormal K₁ (y k), ∃ v₂ ∈ unitTruncNormal K₂ (y k),
      ‖v₁ + v₂‖ ≤ ε k := by
    let pen : H → ℝ := fun z ↦ ε k * ‖z - y k‖
    have hglob_min : IsLocalMin (fun z ↦ ((φ z + pen z : ℝ) : EReal)) (y k) := by
      refine Filter.Eventually.of_forall fun z ↦ EReal.coe_le_coe_iff.2 ?_
      dsimp [pen]
      by_cases hzy : z = y k
      · subst hzy; simp
      · have hm := (hy_min k z hzy).le
        rw [dist_eq_norm] at hm
        simpa [sub_self, norm_zero, mul_zero, add_zero] using hm
    have h0_mem : (0 : H) ∈ innerLimitingSubdiff (fun z ↦ ((φ z + pen z : ℝ) : EReal)) (y k) := by
      simpa [mem_innerLimitingSubdiff_iff] using
        zero_mem_limitingSubdiff_of_isLocalMin (φ := fun z ↦ ((φ z + pen z : ℝ) : EReal))
          (EReal.coe_ne_bot _) (EReal.coe_ne_top _) hglob_min
    have hφ_lip : IsLocallyLipschitzAt φ (y k) :=
      (isLocallyLipschitzAt_infDist K₁ (y k)).add (isLocallyLipschitzAt_infDist K₂ (y k))
    have hpen_lip : IsLocallyLipschitzAt pen (y k) := by
      refine ⟨ε k, (hε_pos k).le, Set.univ, univ_mem, fun u _ w _ ↦ ?_⟩
      dsimp [pen]; rw [← mul_sub, abs_mul, abs_of_pos (hε_pos k)]
      exact mul_le_mul_of_nonneg_left
        ((abs_norm_sub_norm_le _ _).trans_eq (by rw [sub_sub_sub_cancel_right])) (hε_pos k).le
    obtain ⟨u₁₂, hu₁₂, e, he, hsum0⟩ :=
      innerLimitingSubdiff_add_subset_of_isLocallyLipschitzAt hφ_lip hpen_lip h0_mem
    obtain ⟨v₁, hv₁_lim, v₂, hv₂_lim, hv_eq⟩ :=
      innerLimitingSubdiff_add_subset_of_isLocallyLipschitzAt
        (isLocallyLipschitzAt_infDist K₁ (y k)) (isLocallyLipschitzAt_infDist K₂ (y k)) hu₁₂
    have he_norm : ‖e‖ ≤ ε k := by
      have hpen_eq : (fun z ↦ (pen z : EReal)) =
          fun z ↦ (ε k : EReal) * (‖z - y k‖ : EReal) := funext fun z ↦ EReal.coe_mul _ _
      rw [hpen_eq, innerLimitingSubdiff_smul_of_pos (hε_pos k),
        innerLimitingSubdiff_norm_sub_self_eq_closedBall] at he
      rcases he with ⟨b, hb, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right] at hb
      rw [norm_smul, Real.norm_of_nonneg (hε_pos k).le]
      exact mul_le_of_le_one_right (hε_pos k).le hb
    have hv₁ : v₁ ∈ unitTruncNormal K₁ (y k) :=
      innerLimitingSubdiff_infDist_subset_unitTruncNormal ⟨s, hs.1⟩ hK₁_cl (y k) hv₁_lim
    have hv₂ : v₂ ∈ unitTruncNormal K₂ (y k) :=
      innerLimitingSubdiff_infDist_subset_unitTruncNormal ⟨s, hs.2⟩ hK₂_cl (y k) hv₂_lim
    refine ⟨v₁, hv₁, v₂, hv₂, ?_⟩
    have hve : v₁ + v₂ = -e := by
      rw [← hv_eq] at hsum0
      exact eq_neg_of_add_eq_zero_left hsum0
    rwa [hve, norm_neg]
  choose v₁ hv₁ v₂ hv₂ hv_sum using hsub_step
  have hmax_one : ∀ k, max ‖v₁ k‖ ‖v₂ k‖ = 1 := fun k ↦ by
    refine le_antisymm (max_le (norm_le_one_of_mem_unitTruncNormal (hv₁ k))
      (norm_le_one_of_mem_unitTruncNormal (hv₂ k))) ?_
    by_cases hy₁ : y k ∈ K₁
    · have hy₂ : y k ∉ K₂ := fun hy₂ ↦ hy_notMem k ⟨hy₁, hy₂⟩
      rw [norm_eq_one_of_mem_unitTruncNormal_of_notMem hy₂ (hv₂ k)]
      exact le_max_right _ _
    · rw [norm_eq_one_of_mem_unitTruncNormal_of_notMem hy₁ (hv₁ k)]
      exact le_max_left _ _
  choose p₁ hp₁K hv₁_cone hp₁_dist using fun k ↦
    exists_mem_normalCone_of_mem_unitTruncNormal hs.1 (hv₁ k)
  choose p₂ hp₂K hv₂_cone hp₂_dist using fun k ↦
    exists_mem_normalCone_of_mem_unitTruncNormal hs.2 (hv₂ k)
  obtain ⟨v, _, ψ, hψ, hv_lim⟩ := (isCompact_closedBall (0 : H) 1).tendsto_subseq fun k ↦ by
    simpa [Metric.mem_closedBall, dist_zero_right] using norm_le_one_of_mem_unitTruncNormal (hv₁ k)
  have hsum_lim : Tendsto (fun k ↦ v₁ k + v₂ k) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.2 <| squeeze_zero (fun _ ↦ norm_nonneg _) hv_sum hε_lim
  have hv₂_lim : Tendsto (fun j ↦ v₂ (ψ j)) atTop (𝓝 (-v)) := by
    simpa using (hsum_lim.comp hψ.tendsto_atTop).sub hv_lim
  have hp₁_lim : Tendsto (fun j ↦ p₁ (ψ j)) atTop (𝓝 s) :=
    tendsto_iff_dist_tendsto_zero.2 <| squeeze_zero (fun _ ↦ dist_nonneg)
      (fun j ↦ hp₁_dist (ψ j)) <| by
        simpa [mul_zero] using
          ((tendsto_iff_dist_tendsto_zero.1 hy_lim).comp hψ.tendsto_atTop).const_mul 2
  have hp₂_lim : Tendsto (fun j ↦ p₂ (ψ j)) atTop (𝓝 s) :=
    tendsto_iff_dist_tendsto_zero.2 <| squeeze_zero (fun _ ↦ dist_nonneg)
      (fun j ↦ hp₂_dist (ψ j)) <| by
        simpa [mul_zero] using
          ((tendsto_iff_dist_tendsto_zero.1 hy_lim).comp hψ.tendsto_atTop).const_mul 2
  have hv_in₁ : v ∈ innerLimitingNormalCone K₁ s :=
    mem_innerLimitingNormalCone_of_tendsto (fun j ↦ hv₁_cone (ψ j)) hp₁_lim hv_lim
  have hv_in₂ : -v ∈ innerLimitingNormalCone K₂ s :=
    mem_innerLimitingNormalCone_of_tendsto (fun j ↦ hv₂_cone (ψ j)) hp₂_lim hv₂_lim
  have hv_zero : v = 0 := hqual v hv_in₁ hv_in₂
  have hmax_lim : Tendsto (fun j ↦ max ‖v₁ (ψ j)‖ ‖v₂ (ψ j)‖) atTop (𝓝 (max ‖v‖ ‖-v‖)) :=
    hv_lim.norm.max hv₂_lim.norm
  have hone : max ‖v‖ ‖-v‖ = 1 :=
    tendsto_nhds_unique hmax_lim (tendsto_const_nhds.congr fun j ↦ (hmax_one (ψ j)).symm)
  simp [hv_zero] at hone

/-- **Normal-cone subtransversality criterion**: in a finite-dimensional real inner product space,
if `S₁` and `S₂` are locally closed around `s ∈ S₁ ∩ S₂` and satisfy the pointed normal-cone
qualification condition `∀ v, v ∈ innerLimitingNormalCone S₁ s → -v ∈ innerLimitingNormalCone S₂ s
→ v = 0`, then `AreSubtransversalAt S₁ S₂ s`. -/
theorem areSubtransversalAt_of_innerLimitingNormalCone_inter_neg
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    {S₁ S₂ : Set H} {s : H} (hs : s ∈ S₁ ∩ S₂)
    (hcl₁ : ∃ r > (0 : ℝ), IsClosed (S₁ ∩ Metric.closedBall s r))
    (hcl₂ : ∃ r > (0 : ℝ), IsClosed (S₂ ∩ Metric.closedBall s r))
    (hqual : ∀ v : H,
      v ∈ innerLimitingNormalCone S₁ s → -v ∈ innerLimitingNormalCone S₂ s → v = 0) :
    AreSubtransversalAt S₁ S₂ s := by
  obtain ⟨r₁, hr₁, hcl₁'⟩ := hcl₁
  obtain ⟨r₂, hr₂, hcl₂'⟩ := hcl₂
  let r₀ : ℝ := min r₁ r₂
  have hr₀ : 0 < r₀ := lt_min hr₁ hr₂
  let K₁ : Set H := S₁ ∩ Metric.closedBall s r₀
  let K₂ : Set H := S₂ ∩ Metric.closedBall s r₀
  have hK₁_cl : IsClosed K₁ := by
    have heq : K₁ = (S₁ ∩ Metric.closedBall s r₁) ∩ Metric.closedBall s r₀ := by
      ext z; simp only [K₁, mem_inter_iff, Metric.mem_closedBall]
      exact ⟨fun ⟨hz, hzr⟩ ↦ ⟨⟨hz, hzr.trans (min_le_left _ _)⟩, hzr⟩,
        fun ⟨⟨hz, _⟩, hzr⟩ ↦ ⟨hz, hzr⟩⟩
    rw [heq]; exact hcl₁'.inter Metric.isClosed_closedBall
  have hK₂_cl : IsClosed K₂ := by
    have heq : K₂ = (S₂ ∩ Metric.closedBall s r₂) ∩ Metric.closedBall s r₀ := by
      ext z; simp only [K₂, mem_inter_iff, Metric.mem_closedBall]
      exact ⟨fun ⟨hz, hzr⟩ ↦ ⟨⟨hz, hzr.trans (min_le_right _ _)⟩, hzr⟩,
        fun ⟨⟨hz, _⟩, hzr⟩ ↦ ⟨hz, hzr⟩⟩
    rw [heq]; exact hcl₂'.inter Metric.isClosed_closedBall
  have hcone₁ : innerLimitingNormalCone K₁ s = innerLimitingNormalCone S₁ s := by
    ext v; simp only [mem_innerLimitingNormalCone_iff]
    rw [limitingNormalCone_eq_of_inter_nhds (Metric.ball_mem_nhds s hr₀) (by
      ext z; simp only [K₁, mem_inter_iff, Metric.mem_closedBall, Metric.mem_ball]
      exact ⟨fun ⟨⟨hz, _⟩, hzb⟩ ↦ ⟨hz, hzb⟩, fun ⟨hz, hzb⟩ ↦ ⟨⟨hz, hzb.le⟩, hzb⟩⟩)]
  have hcone₂ : innerLimitingNormalCone K₂ s = innerLimitingNormalCone S₂ s := by
    ext v; simp only [mem_innerLimitingNormalCone_iff]
    rw [limitingNormalCone_eq_of_inter_nhds (Metric.ball_mem_nhds s hr₀) (by
      ext z; simp only [K₂, mem_inter_iff, Metric.mem_closedBall, Metric.mem_ball]
      exact ⟨fun ⟨⟨hz, _⟩, hzb⟩ ↦ ⟨hz, hzb⟩, fun ⟨hz, hzb⟩ ↦ ⟨⟨hz, hzb.le⟩, hzb⟩⟩)]
  have hsubK : AreSubtransversalAt K₁ K₂ s :=
    areSubtransversalAt_of_closed_normalCone
      ⟨⟨hs.1, Metric.mem_closedBall_self hr₀.le⟩, ⟨hs.2, Metric.mem_closedBall_self hr₀.le⟩⟩
      hK₁_cl hK₂_cl (by rwa [hcone₁, hcone₂])
  rcases hsubK with ⟨κ, hκ, δ, hδ, hbound⟩
  refine ⟨κ, hκ, min δ (r₀ / 3), lt_min hδ (by positivity), fun x hx ↦ ?_⟩
  have hxs : dist x s ≤ r₀ / 3 := (Metric.mem_closedBall.1 hx).trans (min_le_right _ _)
  have hinf_eq : ∀ {S : Set H}, s ∈ S → Metric.infDist x (S ∩ Metric.closedBall s r₀) =
      Metric.infDist x S := fun {S} hsS ↦ by
    refine le_antisymm ?_
      (Metric.infDist_le_infDist_of_subset inter_subset_left ⟨s, hsS,
        Metric.mem_closedBall_self hr₀.le⟩)
    refine (Metric.le_infDist ⟨s, hsS⟩).2 fun z hzS ↦ ?_
    by_cases hzr : z ∈ Metric.closedBall s r₀
    · exact Metric.infDist_le_dist_of_mem ⟨hzS, hzr⟩
    · have hgt : r₀ < dist z s := not_le.1 (mt Metric.mem_closedBall.2 hzr)
      have h1 : Metric.infDist x (S ∩ Metric.closedBall s r₀) ≤ dist x s :=
        Metric.infDist_le_dist_of_mem ⟨hsS, Metric.mem_closedBall_self hr₀.le⟩
      linarith [dist_triangle z x s, dist_comm x z]
  have hinter_le : Metric.infDist x (S₁ ∩ S₂) ≤ Metric.infDist x (K₁ ∩ K₂) :=
    Metric.infDist_le_infDist_of_subset (fun z hz ↦ ⟨hz.1.1, hz.2.1⟩)
      ⟨s, ⟨hs.1, Metric.mem_closedBall_self hr₀.le⟩, ⟨hs.2, Metric.mem_closedBall_self hr₀.le⟩⟩
  calc Metric.infDist x (S₁ ∩ S₂) ≤ Metric.infDist x (K₁ ∩ K₂) := hinter_le
    _ ≤ κ * (Metric.infDist x K₁ + Metric.infDist x K₂) :=
      hbound x (Metric.closedBall_subset_closedBall (min_le_left _ _) hx)
    _ = κ * (Metric.infDist x S₁ + Metric.infDist x S₂) := by
      rw [hinf_eq hs.1, hinf_eq hs.2]

end SubtransversalityNormalCone

/-! ### Concrete `[Nontrivial]` Distance and Subtransversality Witnesses -/

section Witnesses

/-- `[Nontrivial]` witness for nonconvex distance subdifferential: on `ℝ` with `S = {-1, 1}`,
`innerLimitingSubdiff (fun z ↦ (Metric.infDist z S : EReal)) 0 = {-1, 1}`. -/
theorem innerLimitingSubdiff_infDist_pair_neg_one_one_zero :
    innerLimitingSubdiff (fun z : ℝ ↦ (Metric.infDist z ({-1, 1} : Set ℝ) : EReal)) 0 =
      ({-1, 1} : Set ℝ) := by
  let S : Set ℝ := {(-1 : ℝ), 1}
  have hSne : S.Nonempty := ⟨1, by simp [S]⟩
  have hScl : IsClosed S := ({(-1 : ℝ), 1} : Set ℝ).toFinite.isClosed
  have h0 : (0 : ℝ) ∉ S := by simp [S]
  have hinf0 : Metric.infDist (0 : ℝ) S = 1 := by
    refine le_antisymm ?_ ((Metric.le_infDist hSne).2 fun p hp ↦ ?_)
    · simpa [Real.dist_eq] using Metric.infDist_le_dist_of_mem (x := (0 : ℝ)) (s := S)
        (show (1 : ℝ) ∈ S by simp [S])
    · rcases hp with rfl | rfl <;> norm_num [Real.dist_eq]
  have hnear : nearestPts S (0 : ℝ) = S := by
    ext p; rw [mem_nearestPts_iff_dist_eq_infDist, hinf0]
    refine ⟨fun h ↦ h.1, fun hp ↦ ⟨hp, ?_⟩⟩
    rcases hp with rfl | rfl <;> norm_num [Real.dist_eq]
  rw [innerLimitingSubdiff_infDist_eq_unitTruncNormal hSne hScl 0,
    unitTruncNormal_of_notMem h0, hinf0, hnear]
  ext v
  simp only [S, Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff, inv_one, one_smul]
  constructor
  · rintro ⟨p, rfl | rfl, rfl⟩ <;> [right; left] <;> ring
  · rintro (rfl | rfl)
    · exact ⟨1, Or.inr rfl, by ring⟩
    · exact ⟨-1, Or.inl rfl, by ring⟩

/-- Negative separation witness: for `S = {-1, 1}` on `ℝ`, the global convex subdifferential at `0`
is empty (hence strictly smaller than `innerLimitingSubdiff`). -/
theorem subdifferential_infDist_pair_neg_one_one_zero :
    TauCeti.subdifferential (innerₗ ℝ)
        (fun z : ℝ ↦ (Metric.infDist z ({-1, 1} : Set ℝ) : EReal)) 0 = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun v hv ↦ ?_
  rw [TauCeti.mem_subdifferential_coe_iff] at hv
  have hinf0 : Metric.infDist (0 : ℝ) ({(-1 : ℝ), 1} : Set ℝ) = 1 := by
    refine le_antisymm ?_ ((Metric.le_infDist ⟨1, by simp⟩).2 fun p hp ↦ ?_)
    · simpa [Real.dist_eq] using Metric.infDist_le_dist_of_mem (x := (0 : ℝ))
        (s := ({(-1 : ℝ), 1} : Set ℝ)) (by simp : (1 : ℝ) ∈ ({-1, 1} : Set ℝ))
    · rcases hp with rfl | rfl <;> norm_num [Real.dist_eq]
  have h1 := hv 1
  have hneg := hv (-1)
  have hd1 : Metric.infDist (1 : ℝ) ({(-1 : ℝ), 1} : Set ℝ) = 0 :=
    Metric.infDist_zero_of_mem (by simp)
  have hdneg : Metric.infDist (-1 : ℝ) ({(-1 : ℝ), 1} : Set ℝ) = 0 :=
    Metric.infDist_zero_of_mem (by simp)
  rw [hinf0, hd1, innerₗ_apply_apply] at h1
  rw [hinf0, hdneg, innerₗ_apply_apply] at hneg
  change 1 + v * (1 - 0) ≤ 0 at h1
  change 1 + v * (-1 - 0) ≤ 0 at hneg
  linarith

/-- `[Nontrivial]` positive witness for normal-cone subtransversality: the two coordinate axes in
`EuclideanSpace ℝ (Fin 2)` are subtransversal at `0`. -/
theorem areSubtransversalAt_coordSubspaces_finTwo :
    AreSubtransversalAt
      {x : EuclideanSpace ℝ (Fin 2) | x 1 = 0}
      {x : EuclideanSpace ℝ (Fin 2) | x 0 = 0} 0 := by
  let W₁ : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) :=
    { carrier := {x | x 1 = 0}
      add_mem' := fun {a b} hx hy ↦ by
        change a 1 + b 1 = 0
        have ha : a 1 = 0 := hx
        have hb : b 1 = 0 := hy
        linarith
      zero_mem' := rfl
      smul_mem' := fun c {x} hx ↦ by
        change c * x 1 = 0
        have h : x 1 = 0 := hx
        rw [h, mul_zero] }
  let W₂ : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) :=
    { carrier := {x | x 0 = 0}
      add_mem' := fun {a b} hx hy ↦ by
        change a 0 + b 0 = 0
        have ha : a 0 = 0 := hx
        have hb : b 0 = 0 := hy
        linarith
      zero_mem' := rfl
      smul_mem' := fun c {x} hx ↦ by
        change c * x 0 = 0
        have h : x 0 = 0 := hx
        rw [h, mul_zero] }
  have hcont : Continuous (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).continuous
  have hW₁_cl : IsClosed (W₁ : Set (EuclideanSpace ℝ (Fin 2))) :=
    isClosed_eq ((continuous_apply 1).comp hcont) continuous_const
  have hW₂_cl : IsClosed (W₂ : Set (EuclideanSpace ℝ (Fin 2))) :=
    isClosed_eq ((continuous_apply 0).comp hcont) continuous_const
  refine areSubtransversalAt_of_innerLimitingNormalCone_inter_neg
    ⟨rfl, rfl⟩ ⟨1, zero_lt_one, hW₁_cl.inter Metric.isClosed_closedBall⟩
    ⟨1, zero_lt_one, hW₂_cl.inter Metric.isClosed_closedBall⟩ fun v hv₁ hv₂ ↦ ?_
  rw [show {x : EuclideanSpace ℝ (Fin 2) | x 1 = 0} = (W₁ : Set _) from rfl,
    mem_innerLimitingNormalCone_submodule_iff hW₁_cl] at hv₁
  rw [show {x : EuclideanSpace ℝ (Fin 2) | x 0 = 0} = (W₂ : Set _) from rfl,
    mem_innerLimitingNormalCone_submodule_iff hW₂_cl] at hv₂
  have h0 : v 0 = 0 := by
    have hmem : EuclideanSpace.single (0 : Fin 2) (1 : ℝ) ∈ W₁ := by
      change (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 1 = 0
      simp
    simpa [EuclideanSpace.inner_single_left] using hv₁.2 _ hmem
  have h1 : v 1 = 0 := by
    have hmem : EuclideanSpace.single (1 : Fin 2) (1 : ℝ) ∈ W₂ := by
      change (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) 0 = 0
      simp
    have h := hv₂.2 _ hmem
    simp only [EuclideanSpace.inner_single_left, PiLp.neg_apply, starRingEnd_apply,
      star_trivial] at h
    linarith
  ext i; fin_cases i <;> [exact h0; exact h1]

end Witnesses

end VariationalAnalysis
