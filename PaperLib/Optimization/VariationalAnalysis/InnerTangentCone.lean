/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.TangentCone.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2

import PaperLib.Optimization.VariationalAnalysis.TangentConeCalculus

/-!
# Inner Tangent Cones and Inner Second-Order Tangent Sets

This module develops the first-order inner (adjacent / derivable) tangent cone and the inner
second-order tangent set (Bonnans–Shapiro Definition 3.28) in real seminormed vector spaces:

1. **Inner tangent cone (`VariationalAnalysis.innerTangentCone`)**:
   defined as
   `{h | x ∈ closure S ∧ Tendsto (fun t ↦ Metric.infDist (x + t • h) S / t) (𝓝[>] 0) (𝓝 0)}`,
   with the explicit `x ∈ closure S` guard against Mathlib's totalized `Metric.infDist _ ∅ = 0`.
   We establish monotonicity, closure invariance, translation invariance, positive homogeneity,
   closedness, curve criteria, continuous linear image inclusions, inclusion in
   `posTangentConeAt S x`, and equality with `posTangentConeAt S x` for convex sets at points
   of `S`.
2. **Inner second-order tangent set (`VariationalAnalysis.innerSecondOrderTangentSet`)**:
   defined as `{w | x ∈ closure S ∧
   Tendsto (fun t ↦ Metric.infDist (x + t • h + (t ^ 2 / 2) • w) S / t ^ 2) (𝓝[>] 0) (𝓝 0)}`.
   We prove monotonicity, closure invariance, translation invariance, closedness, quadratic scaling
   under nonnegative dilation of `h`, continuous linear image inclusions, convexity for convex
   sets, projection to `h ∈ innerTangentCone S x`, second-order curve criteria, and quantitative
   $o(t^2)$ approximation witnesses inside `S`.
3. **Nontrivial witnesses**:
   positive and negative first- and second-order membership on the parabola `{(x, y) | y = x ^ 2}`
   in `EuclideanSpace ℝ (Fin 2)` at `0`, and strict separation `innerTangentCone ⊂ posTangentConeAt`
   on `{0} ∪ {1 / 2 ^ n | n : ℕ}` in `ℝ`.

## Main declarations

- `VariationalAnalysis.innerTangentCone`, `VariationalAnalysis.innerTangentCone_def`,
  `VariationalAnalysis.mem_innerTangentCone_iff`,
  `VariationalAnalysis.mem_closure_of_mem_innerTangentCone`,
  `VariationalAnalysis.zero_mem_innerTangentCone_iff`,
  `VariationalAnalysis.innerTangentCone_empty`,
  `VariationalAnalysis.innerTangentCone_of_notMem_closure`,
  `VariationalAnalysis.innerTangentCone_mono`,
  `VariationalAnalysis.innerTangentCone_closure`,
  `VariationalAnalysis.innerTangentCone_translate`,
  `VariationalAnalysis.smul_mem_innerTangentCone`,
  `VariationalAnalysis.innerTangentCone_subset_posTangentConeAt`,
  `VariationalAnalysis.isClosed_innerTangentCone`,
  `VariationalAnalysis.mem_innerTangentCone_of_curve`,
  `VariationalAnalysis.image_innerTangentCone_subset`,
  `VariationalAnalysis.innerTangentCone_eq_posTangentConeAt_of_convex`.
- `VariationalAnalysis.innerSecondOrderTangentSet`,
  `VariationalAnalysis.innerSecondOrderTangentSet_def`,
  `VariationalAnalysis.mem_innerSecondOrderTangentSet_iff`,
  `VariationalAnalysis.mem_closure_of_mem_innerSecondOrderTangentSet`,
  `VariationalAnalysis.innerSecondOrderTangentSet_empty`,
  `VariationalAnalysis.innerSecondOrderTangentSet_of_notMem_closure`,
  `VariationalAnalysis.innerSecondOrderTangentSet_mono`,
  `VariationalAnalysis.innerSecondOrderTangentSet_closure`,
  `VariationalAnalysis.innerSecondOrderTangentSet_translate`,
  `VariationalAnalysis.mem_innerTangentCone_of_mem_innerSecondOrderTangentSet`,
  `VariationalAnalysis.isClosed_innerSecondOrderTangentSet`,
  `VariationalAnalysis.smul_sq_mem_innerSecondOrderTangentSet_smul`,
  `VariationalAnalysis.mem_innerSecondOrderTangentSet_of_curve`,
  `VariationalAnalysis.eventually_exists_mem_dist_lt_of_mem_innerSecondOrderTangentSet`,
  `VariationalAnalysis.eventually_exists_mem_norm_sub_le_of_mem_innerSecondOrderTangentSet`,
  `VariationalAnalysis.image_innerSecondOrderTangentSet_subset`,
  `VariationalAnalysis.convex_innerSecondOrderTangentSet_of_convex`.
- `VariationalAnalysis.parabolaSet`, `VariationalAnalysis.dyadicZeroSet`, and concrete witness
  theorems in `ℝ` and `EuclideanSpace ℝ (Fin 2)`.

## References

* Tianyun Tang, Kim-Chuan Toh, *A feasible method for solving an SDP relaxation of the quadratic
  knapsack problem*, arXiv:2303.06599 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace VariationalAnalysis

private lemma nonempty_of_mem_closure {E : Type*} [TopologicalSpace E] {S : Set E} {x : E}
    (hx : x ∈ closure S) : S.Nonempty := by
  by_contra hne
  rw [not_nonempty_iff_eq_empty] at hne
  simp [hne] at hx

/-! ### Inner (adjacent) tangent cone -/

section InnerTangentCone

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- The inner (adjacent / derivable) tangent cone to `S` at `x`: directions `h` for which
`x ∈ closure S` and `Metric.infDist (x + t • h) S / t → 0` as `t → 0⁺`. The `x ∈ closure S`
clause guards against Mathlib's totalized `Metric.infDist _ ∅ = 0`. -/
def innerTangentCone (S : Set E) (x : E) : Set E :=
  {h : E | x ∈ closure S ∧
    Tendsto (fun t : ℝ ↦ Metric.infDist (x + t • h) S / t) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ))}

lemma innerTangentCone_def (S : Set E) (x : E) :
    innerTangentCone S x =
      {h : E | x ∈ closure S ∧
        Tendsto (fun t : ℝ ↦ Metric.infDist (x + t • h) S / t) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ))} :=
  rfl

@[simp, grind =]
lemma mem_innerTangentCone_iff {S : Set E} {x h : E} :
    h ∈ innerTangentCone S x ↔
      x ∈ closure S ∧
        Tendsto (fun t : ℝ ↦ Metric.infDist (x + t • h) S / t) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) :=
  Iff.rfl

/-- Membership in `innerTangentCone S x` implies `x ∈ closure S`. -/
theorem mem_closure_of_mem_innerTangentCone {S : Set E} {x h : E}
    (hh : h ∈ innerTangentCone S x) : x ∈ closure S :=
  hh.1

/-- Zero belongs to `innerTangentCone S x` iff `x ∈ closure S`. -/
theorem zero_mem_innerTangentCone_iff {S : Set E} {x : E} :
    (0 : E) ∈ innerTangentCone S x ↔ x ∈ closure S := by
  refine ⟨fun h ↦ h.1, fun hx ↦ ⟨hx, ?_⟩⟩
  have hzero : (fun t : ℝ ↦ Metric.infDist (x + t • (0 : E)) S / t) = 0 := by
    ext t
    simp [Metric.infDist_zero_of_mem_closure hx]
  rw [hzero]
  exact tendsto_const_nhds

/-- The inner tangent cone to the empty set is empty. -/
theorem innerTangentCone_empty (x : E) : innerTangentCone (∅ : Set E) x = ∅ := by
  ext h
  simp

/-- If `x ∉ closure S`, then `innerTangentCone S x` is empty. -/
theorem innerTangentCone_of_notMem_closure {S : Set E} {x : E} (hx : x ∉ closure S) :
    innerTangentCone S x = ∅ := by
  ext h
  simp [hx]

/-- The inner tangent cone is monotone with respect to set inclusion. -/
theorem innerTangentCone_mono {S T : Set E} (hST : S ⊆ T) (x : E) :
    innerTangentCone S x ⊆ innerTangentCone T x := by
  intro h ⟨hx, hlim⟩
  refine ⟨closure_mono hST hx, ?_⟩
  have hS_ne : S.Nonempty := nonempty_of_mem_closure hx
  refine squeeze_zero' ?_ ?_ hlim
  · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    exact div_nonneg Metric.infDist_nonneg ht.le
  · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    exact div_le_div_of_nonneg_right (Metric.infDist_le_infDist_of_subset hST hS_ne) ht.le

/-- Replacing `S` by `closure S` does not change `innerTangentCone S x`. -/
theorem innerTangentCone_closure (S : Set E) (x : E) :
    innerTangentCone (closure S) x = innerTangentCone S x := by
  ext h
  simp [Metric.infDist_closure]

/-- The inner tangent cone is invariant under simultaneous translation of the set and base point. -/
theorem innerTangentCone_translate (S : Set E) (x a : E) :
    innerTangentCone ((· + a) '' S) (x + a) = innerTangentCone S x := by
  ext h
  have hcl : x + a ∈ closure ((· + a) '' S) ↔ x ∈ closure S := by
    have himg : (· + a) '' S = (Homeomorph.addRight a) '' S := rfl
    rw [himg, (Homeomorph.addRight a).isClosedEmbedding.closure_image_eq]
    simp [Homeomorph.addRight]
  have hdist : ∀ t : ℝ, Metric.infDist (x + a + t • h) ((· + a) '' S) =
      Metric.infDist (x + t • h) S := fun t ↦ by
    have hadd : x + a + t • h = (x + t • h) + a := by abel
    rw [hadd]
    exact Metric.infDist_image (isometry_add_right a)
  simp only [mem_innerTangentCone_iff, hcl, hdist]

/-- The inner tangent cone is positively homogeneous: scaling by `c ≥ 0` preserves membership. -/
theorem smul_mem_innerTangentCone {S : Set E} {x h : E} (hh : h ∈ innerTangentCone S x)
    {c : ℝ} (hc : 0 ≤ c) : c • h ∈ innerTangentCone S x := by
  rcases eq_or_lt_of_le hc with rfl | hcpos
  · rw [zero_smul]
    exact zero_mem_innerTangentCone_iff.mpr hh.1
  · refine ⟨hh.1, ?_⟩
    have hmul : Tendsto (fun t : ℝ ↦ t * c) (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have h0 : Tendsto (fun t : ℝ ↦ t) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) :=
          tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
        simpa using h0.mul_const c
      · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
        exact mul_pos ht hcpos
    have hcomp := (hh.2.comp hmul).const_mul c
    rw [mul_zero] at hcomp
    refine hcomp.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    dsimp only [Function.comp_def]
    rw [← mul_smul]
    field_simp [hcpos.ne', ht.ne']

/-- Every inner tangent direction lies in Mathlib's positive (Bouligand) tangent cone
`posTangentConeAt S x`. -/
theorem innerTangentCone_subset_posTangentConeAt (S : Set E) (x : E) :
    innerTangentCone S x ⊆ posTangentConeAt S x := by
  intro h ⟨hx, hlim⟩
  have hS_ne : S.Nonempty := nonempty_of_mem_closure hx
  have hex : ∀ t : ℝ, 0 < t →
      ∃ y ∈ S, dist (x + t • h) y < Metric.infDist (x + t • h) S + t ^ 2 := fun t ht ↦ by
    rw [← Metric.infDist_lt_iff hS_ne]
    linarith [sq_pos_of_pos ht]
  classical
  let γ : ℝ → E := fun t ↦ if ht : 0 < t then Classical.choose (hex t ht) else x
  have hγ_mem : ∀ᶠ t in 𝓝[>] (0 : ℝ), γ t ∈ S := by
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    have hγ_eq : γ t = Classical.choose (hex t ht) := by dsimp [γ]; split_ifs; rfl
    rw [hγ_eq]
    exact (Classical.choose_spec (hex t ht)).1
  refine mem_posTangentConeAt_of_tendsto_nhdsWithin_Ioi hγ_mem ?_
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hrhs : Tendsto (fun t : ℝ ↦ Metric.infDist (x + t • h) S / t + t)
      (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
    simpa using hlim.add ((tendsto_id (α := ℝ)).mono_left nhdsWithin_le_nhds)
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hrhs
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  have hdist := (Classical.choose_spec (hex t ht)).2
  have hnorm_eq : ‖t⁻¹ • (γ t - x) - h‖ = dist (x + t • h) (γ t) / t := by
    have heq : t⁻¹ • (γ t - x) - h = t⁻¹ • (γ t - (x + t • h)) := by
      rw [smul_sub, smul_sub, smul_add, smul_smul, inv_mul_cancel₀ ht.ne', one_smul]
      abel
    rw [heq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht.le), inv_mul_eq_div,
      dist_eq_norm']
  have hγ_eq : γ t = Classical.choose (hex t ht) := by dsimp [γ]; split_ifs; rfl
  rw [hnorm_eq, hγ_eq]
  calc
    dist (x + t • h) (Classical.choose (hex t ht)) / t
      ≤ (Metric.infDist (x + t • h) S + t ^ 2) / t :=
        div_le_div_of_nonneg_right hdist.le ht.le
    _ = Metric.infDist (x + t • h) S / t + t := by field_simp [ht.ne']

/-- The inner tangent cone `innerTangentCone S x` is always closed. -/
theorem isClosed_innerTangentCone (S : Set E) (x : E) : IsClosed (innerTangentCone S x) := by
  by_cases hx : x ∈ closure S
  · rw [← closure_subset_iff_isClosed]
    intro h hh
    refine ⟨hx, Metric.tendsto_nhds.mpr fun ε hε ↦ ?_⟩
    rcases Metric.mem_closure_iff.mp hh (ε / 2) (half_pos hε) with ⟨h', hh'mem, hh'dist⟩
    have hlt : ∀ᶠ t in 𝓝[>] (0 : ℝ), Metric.infDist (x + t • h') S / t < ε / 2 :=
      hh'mem.2.eventually (Iio_mem_nhds (half_pos hε))
    filter_upwards [self_mem_nhdsWithin, hlt] with t (ht : 0 < t) ht_lt
    have htri : Metric.infDist (x + t • h) S ≤
        Metric.infDist (x + t • h') S + t * dist h h' := by
      have hdist_pt : dist (x + t • h) (x + t • h') = t * dist h h' := by
        rw [dist_eq_norm, add_sub_add_left_eq_sub, ← smul_sub, norm_smul,
          Real.norm_of_nonneg ht.le, dist_eq_norm]
      have hinf := Metric.infDist_le_infDist_add_dist (x := x + t • h) (y := x + t • h') (s := S)
      rwa [hdist_pt] at hinf
    have hdiv : Metric.infDist (x + t • h) S / t ≤
        Metric.infDist (x + t • h') S / t + dist h h' := by
      calc
        Metric.infDist (x + t • h) S / t
          ≤ (Metric.infDist (x + t • h') S + t * dist h h') / t :=
            div_le_div_of_nonneg_right htri ht.le
        _ = Metric.infDist (x + t • h') S / t + dist h h' := by field_simp [ht.ne']
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg Metric.infDist_nonneg ht.le)]
    linarith
  · rw [innerTangentCone_of_notMem_closure hx]
    exact isClosed_empty

/-- Sufficient curve criterion for the inner tangent cone: if `γ t ∈ S` eventually along
`𝓝[>] 0` and `‖γ t - (x + t • h)‖ / t → 0` along `𝓝[>] 0`, then `h ∈ innerTangentCone S x`. -/
theorem mem_innerTangentCone_of_curve {S : Set E} {x h : E} {γ : ℝ → E}
    (hS : ∀ᶠ t in 𝓝[>] (0 : ℝ), γ t ∈ S)
    (hγ : Tendsto (fun t : ℝ ↦ ‖γ t - (x + t • h)‖ / t) (𝓝[>] 0) (𝓝 0)) :
    h ∈ innerTangentCone S x := by
  have hγ_tend : Tendsto γ (𝓝[>] (0 : ℝ)) (𝓝 x) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hrhs : Tendsto (fun t : ℝ ↦ t * (‖γ t - (x + t • h)‖ / t) + t * ‖h‖)
        (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
      have ht0 : Tendsto (fun t : ℝ ↦ t) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) :=
        (tendsto_id (α := ℝ)).mono_left nhdsWithin_le_nhds
      simpa using (ht0.mul hγ).add (ht0.mul_const ‖h‖)
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hrhs
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    have hsplit : γ t - x = (γ t - (x + t • h)) + t • h := by abel
    calc
      ‖γ t - x‖ ≤ ‖γ t - (x + t • h)‖ + ‖t • h‖ := by
        rw [hsplit]
        exact norm_add_le _ _
      _ = t * (‖γ t - (x + t • h)‖ / t) + t * ‖h‖ := by
        rw [norm_smul, Real.norm_of_nonneg ht.le]
        field_simp [ht.ne']
  have hx : x ∈ closure S := mem_closure_of_tendsto hγ_tend hS
  refine ⟨hx, squeeze_zero' ?_ ?_ hγ⟩
  · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    exact div_nonneg Metric.infDist_nonneg ht.le
  · filter_upwards [self_mem_nhdsWithin, hS] with t (ht : 0 < t) htS
    calc
      Metric.infDist (x + t • h) S / t
        ≤ dist (x + t • h) (γ t) / t :=
          div_le_div_of_nonneg_right (Metric.infDist_le_dist_of_mem htS) ht.le
      _ = ‖γ t - (x + t • h)‖ / t := by rw [dist_eq_norm']

private lemma infDist_image_clm_le {F : Type*} [SeminormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E →L[ℝ] F) {S : Set E} (hS : S.Nonempty) (y : E) :
    Metric.infDist (L y) (L '' S) ≤ ‖L‖ * Metric.infDist y S := by
  by_contra hlt
  push Not at hlt
  have hlt_eps : ∃ r ∈ S, ‖L‖ * dist y r < Metric.infDist (L y) (L '' S) := by
    by_cases hL : ‖L‖ = 0
    · rcases hS with ⟨r, hr⟩
      exact ⟨r, hr, by simpa [hL] using hlt⟩
    · have hLpos : 0 < ‖L‖ := lt_of_le_of_ne (norm_nonneg L) (Ne.symm hL)
      have hdiv : Metric.infDist y S < Metric.infDist (L y) (L '' S) / ‖L‖ :=
        (lt_div_iff₀' hLpos).mpr hlt
      rcases (Metric.infDist_lt_iff hS).mp hdiv with ⟨r, hr, hdr⟩
      exact ⟨r, hr, (lt_div_iff₀' hLpos).mp hdr⟩
  rcases hlt_eps with ⟨r, hr, hdr⟩
  have hle : Metric.infDist (L y) (L '' S) ≤ dist (L y) (L r) :=
    Metric.infDist_le_dist_of_mem (mem_image_of_mem L hr)
  have hbd : dist (L y) (L r) ≤ ‖L‖ * dist y r := by
    rw [dist_eq_norm, dist_eq_norm, ← L.map_sub]
    exact L.le_opNorm (y - r)
  linarith

/-- A continuous linear map sends `innerTangentCone S x` into `innerTangentCone (L '' S) (L x)`. -/
theorem image_innerTangentCone_subset {F : Type*} [SeminormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E →L[ℝ] F) (S : Set E) (x : E) :
    L '' innerTangentCone S x ⊆ innerTangentCone (L '' S) (L x) := by
  rintro _ ⟨h, hh, rfl⟩
  have hS_ne : S.Nonempty := nonempty_of_mem_closure hh.1
  have hcl : L x ∈ closure (L '' S) :=
    (image_closure_subset_closure_image L.continuous) (mem_image_of_mem L hh.1)
  refine ⟨hcl, squeeze_zero' ?_ ?_ (by simpa using hh.2.const_mul ‖L‖)⟩
  · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    exact div_nonneg Metric.infDist_nonneg ht.le
  · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    have hmap : L x + t • L h = L (x + t • h) := by simp [L.map_add, L.map_smul]
    rw [hmap]
    calc
      Metric.infDist (L (x + t • h)) (L '' S) / t
        ≤ (‖L‖ * Metric.infDist (x + t • h) S) / t :=
          div_le_div_of_nonneg_right (infDist_image_clm_le L hS_ne (x + t • h)) ht.le
      _ = ‖L‖ * (Metric.infDist (x + t • h) S / t) := (mul_div_assoc' _ _ _).symm

/-- For a convex set `S` and `x ∈ S`, the inner tangent cone coincides with the positive
(Bouligand) tangent cone `posTangentConeAt S x`. -/
theorem innerTangentCone_eq_posTangentConeAt_of_convex {S : Set E} (hS : Convex ℝ S)
    {x : E} (hx : x ∈ S) :
    innerTangentCone S x = posTangentConeAt S x := by
  refine Subset.antisymm (innerTangentCone_subset_posTangentConeAt S x) ?_
  rw [posTangentConeAt_eq_closure_cone_of_convex hS hx]
  refine closure_minimal ?_ (isClosed_innerTangentCone S x)
  rintro _ ⟨c, hc, y, hy, rfl⟩
  rcases eq_or_lt_of_le hc with rfl | hcpos
  · rw [zero_smul]
    exact zero_mem_innerTangentCone_iff.mpr (subset_closure hx)
  · refine ⟨subset_closure hx, tendsto_const_nhds.congr' ?_⟩
    filter_upwards [Ioo_mem_nhdsGT (inv_pos.mpr hcpos)] with t ⟨ht0, ht1⟩
    have hmem : x + t • (c • (y - x)) ∈ S := by
      have hconv : x + t • (c • (y - x)) = (1 - t * c) • x + (t * c) • y := by
        rw [smul_smul, smul_sub, sub_smul, one_smul]
        abel
      rw [hconv]
      have htc0 : 0 ≤ t * c := mul_nonneg ht0.le hcpos.le
      have htc1 : t * c ≤ 1 := by
        have hlt : t < c⁻¹ := ht1
        calc
          t * c ≤ c⁻¹ * c := mul_le_mul_of_nonneg_right hlt.le hcpos.le
          _ = 1 := inv_mul_cancel₀ hcpos.ne'
      exact hS hx hy (sub_nonneg.mpr htc1) htc0 (sub_add_cancel 1 (t * c))
    simp [Metric.infDist_zero_of_mem hmem]

end InnerTangentCone

/-! ### Inner second-order tangent set -/

section InnerSecondOrderTangentSet

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- The inner second-order tangent set (Bonnans–Shapiro Definition 3.28) to `S` at `x` in
direction `h`: vectors `w` such that `x ∈ closure S` and
`Metric.infDist (x + t • h + (t ^ 2 / 2) • w) S / t ^ 2 → 0` as `t → 0⁺`. -/
def innerSecondOrderTangentSet (S : Set E) (x h : E) : Set E :=
  {w : E | x ∈ closure S ∧
    Tendsto (fun t : ℝ ↦ Metric.infDist (x + t • h + (t ^ 2 / 2) • w) S / t ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ))}

lemma innerSecondOrderTangentSet_def (S : Set E) (x h : E) :
    innerSecondOrderTangentSet S x h =
      {w : E | x ∈ closure S ∧
        Tendsto (fun t : ℝ ↦ Metric.infDist (x + t • h + (t ^ 2 / 2) • w) S / t ^ 2)
          (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ))} :=
  rfl

@[simp, grind =]
lemma mem_innerSecondOrderTangentSet_iff {S : Set E} {x h w : E} :
    w ∈ innerSecondOrderTangentSet S x h ↔
      x ∈ closure S ∧
        Tendsto (fun t : ℝ ↦ Metric.infDist (x + t • h + (t ^ 2 / 2) • w) S / t ^ 2)
          (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) :=
  Iff.rfl

/-- Membership in `innerSecondOrderTangentSet S x h` implies `x ∈ closure S`. -/
theorem mem_closure_of_mem_innerSecondOrderTangentSet {S : Set E} {x h w : E}
    (hw : w ∈ innerSecondOrderTangentSet S x h) : x ∈ closure S :=
  hw.1

/-- The inner second-order tangent set of the empty set is empty. -/
theorem innerSecondOrderTangentSet_empty (x h : E) :
    innerSecondOrderTangentSet (∅ : Set E) x h = ∅ := by
  ext w
  simp

/-- If `x ∉ closure S`, then `innerSecondOrderTangentSet S x h` is empty. -/
theorem innerSecondOrderTangentSet_of_notMem_closure {S : Set E} {x h : E}
    (hx : x ∉ closure S) : innerSecondOrderTangentSet S x h = ∅ := by
  ext w
  simp [hx]

/-- The inner second-order tangent set is monotone with respect to set inclusion. -/
theorem innerSecondOrderTangentSet_mono {S T : Set E} (hST : S ⊆ T) (x h : E) :
    innerSecondOrderTangentSet S x h ⊆ innerSecondOrderTangentSet T x h := by
  intro w ⟨hx, hlim⟩
  refine ⟨closure_mono hST hx, ?_⟩
  have hS_ne : S.Nonempty := nonempty_of_mem_closure hx
  refine squeeze_zero' (Eventually.of_forall fun t ↦ div_nonneg Metric.infDist_nonneg (sq_nonneg t))
    ?_ hlim
  filter_upwards [self_mem_nhdsWithin] with t _
  exact div_le_div_of_nonneg_right (Metric.infDist_le_infDist_of_subset hST hS_ne) (sq_nonneg t)

/-- Replacing `S` by `closure S` does not change `innerSecondOrderTangentSet S x h`. -/
theorem innerSecondOrderTangentSet_closure (S : Set E) (x h : E) :
    innerSecondOrderTangentSet (closure S) x h = innerSecondOrderTangentSet S x h := by
  ext w
  simp [Metric.infDist_closure]

/-- The inner second-order tangent set is invariant under simultaneous translation of the set and
base point. -/
theorem innerSecondOrderTangentSet_translate (S : Set E) (x a h : E) :
    innerSecondOrderTangentSet ((· + a) '' S) (x + a) h = innerSecondOrderTangentSet S x h := by
  ext w
  have hcl : x + a ∈ closure ((· + a) '' S) ↔ x ∈ closure S := by
    have himg : (· + a) '' S = (Homeomorph.addRight a) '' S := rfl
    rw [himg, (Homeomorph.addRight a).isClosedEmbedding.closure_image_eq]
    simp [Homeomorph.addRight]
  have hdist : ∀ t : ℝ, Metric.infDist (x + a + t • h + (t ^ 2 / 2) • w) ((· + a) '' S) =
      Metric.infDist (x + t • h + (t ^ 2 / 2) • w) S := fun t ↦ by
    have hadd : x + a + t • h + (t ^ 2 / 2) • w = (x + t • h + (t ^ 2 / 2) • w) + a := by abel
    rw [hadd]
    exact Metric.infDist_image (isometry_add_right a)
  simp only [mem_innerSecondOrderTangentSet_iff, hcl, hdist]

/-- Nonemptiness of `innerSecondOrderTangentSet S x h` implies `h ∈ innerTangentCone S x`. -/
theorem mem_innerTangentCone_of_mem_innerSecondOrderTangentSet {S : Set E} {x h w : E}
    (hw : w ∈ innerSecondOrderTangentSet S x h) : h ∈ innerTangentCone S x := by
  refine ⟨hw.1, ?_⟩
  have ht0 : Tendsto (fun t : ℝ ↦ t) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) :=
    (tendsto_id (α := ℝ)).mono_left nhdsWithin_le_nhds
  have hrhs : Tendsto
      (fun t : ℝ ↦ t * (Metric.infDist (x + t • h + (t ^ 2 / 2) • w) S / t ^ 2) +
        (t / 2) * ‖w‖)
      (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
    simpa using (ht0.mul hw.2).add ((ht0.div_const 2).mul_const ‖w‖)
  refine squeeze_zero' ?_ ?_ hrhs
  · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    exact div_nonneg Metric.infDist_nonneg ht.le
  · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    have htri : Metric.infDist (x + t • h) S ≤
        Metric.infDist (x + t • h + (t ^ 2 / 2) • w) S + (t ^ 2 / 2) * ‖w‖ := by
      have hdist_pt :
          dist (x + t • h) (x + t • h + (t ^ 2 / 2) • w) = (t ^ 2 / 2) * ‖w‖ := by
        rw [dist_eq_norm', add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg (by positivity)]
      have hinf := Metric.infDist_le_infDist_add_dist (x := x + t • h)
        (y := x + t • h + (t ^ 2 / 2) • w) (s := S)
      rwa [hdist_pt] at hinf
    calc
      Metric.infDist (x + t • h) S / t
        ≤ (Metric.infDist (x + t • h + (t ^ 2 / 2) • w) S + (t ^ 2 / 2) * ‖w‖) / t :=
          div_le_div_of_nonneg_right htri ht.le
      _ = t * (Metric.infDist (x + t • h + (t ^ 2 / 2) • w) S / t ^ 2) + (t / 2) * ‖w‖ := by
          field_simp [ht.ne']

/-- The inner second-order tangent set `innerSecondOrderTangentSet S x h` is always closed. -/
theorem isClosed_innerSecondOrderTangentSet (S : Set E) (x h : E) :
    IsClosed (innerSecondOrderTangentSet S x h) := by
  by_cases hx : x ∈ closure S
  · rw [← closure_subset_iff_isClosed]
    intro w hw
    refine ⟨hx, Metric.tendsto_nhds.mpr fun ε hε ↦ ?_⟩
    rcases Metric.mem_closure_iff.mp hw ε hε with ⟨w', hw'mem, hw'dist⟩
    have hlt : ∀ᶠ t in 𝓝[>] (0 : ℝ),
        Metric.infDist (x + t • h + (t ^ 2 / 2) • w') S / t ^ 2 < ε / 2 :=
      hw'mem.2.eventually (Iio_mem_nhds (half_pos hε))
    filter_upwards [self_mem_nhdsWithin, hlt] with t (ht : 0 < t) ht_lt
    have htri : Metric.infDist (x + t • h + (t ^ 2 / 2) • w) S ≤
        Metric.infDist (x + t • h + (t ^ 2 / 2) • w') S + (t ^ 2 / 2) * dist w w' := by
      have hdist_pt :
          dist (x + t • h + (t ^ 2 / 2) • w) (x + t • h + (t ^ 2 / 2) • w') =
            (t ^ 2 / 2) * dist w w' := by
        rw [dist_eq_norm, add_sub_add_left_eq_sub, ← smul_sub, norm_smul,
          Real.norm_of_nonneg (by positivity), dist_eq_norm]
      have hinf := Metric.infDist_le_infDist_add_dist (x := x + t • h + (t ^ 2 / 2) • w)
        (y := x + t • h + (t ^ 2 / 2) • w') (s := S)
      rwa [hdist_pt] at hinf
    have hdiv : Metric.infDist (x + t • h + (t ^ 2 / 2) • w) S / t ^ 2 ≤
        Metric.infDist (x + t • h + (t ^ 2 / 2) • w') S / t ^ 2 + dist w w' / 2 := by
      calc
        Metric.infDist (x + t • h + (t ^ 2 / 2) • w) S / t ^ 2
          ≤ (Metric.infDist (x + t • h + (t ^ 2 / 2) • w') S +
              (t ^ 2 / 2) * dist w w') / t ^ 2 :=
            div_le_div_of_nonneg_right htri (sq_nonneg t)
        _ = Metric.infDist (x + t • h + (t ^ 2 / 2) • w') S / t ^ 2 + dist w w' / 2 := by
            field_simp [ht.ne']
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg Metric.infDist_nonneg (sq_nonneg t))]
    linarith
  · rw [innerSecondOrderTangentSet_of_notMem_closure hx]
    exact isClosed_empty

/-- Scaling `h` by `c ≥ 0` scales the inner second-order tangent set quadratically by `c ^ 2`. -/
theorem smul_sq_mem_innerSecondOrderTangentSet_smul {S : Set E} {x h w : E}
    (hw : w ∈ innerSecondOrderTangentSet S x h) {c : ℝ} (hc : 0 ≤ c) :
    (c ^ 2) • w ∈ innerSecondOrderTangentSet S x (c • h) := by
  rcases eq_or_lt_of_le hc with rfl | hcpos
  · refine ⟨hw.1, ?_⟩
    have hzero : (fun t : ℝ ↦
        Metric.infDist (x + t • ((0 : ℝ) • h) + (t ^ 2 / 2) • ((0 : ℝ) ^ 2 • w)) S / t ^ 2) =
        0 := by
      ext t
      simp [Metric.infDist_zero_of_mem_closure hw.1]
    rw [hzero]
    exact tendsto_const_nhds
  · refine ⟨hw.1, ?_⟩
    have hmul : Tendsto (fun t : ℝ ↦ t * c) (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have h0 : Tendsto (fun t : ℝ ↦ t) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) :=
          tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
        simpa using h0.mul_const c
      · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
        exact mul_pos ht hcpos
    have hcomp := (hw.2.comp hmul).const_mul (c ^ 2)
    rw [mul_zero] at hcomp
    refine hcomp.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    dsimp only [Function.comp_def]
    have hpt : x + t • (c • h) + (t ^ 2 / 2) • ((c ^ 2) • w) =
        x + (t * c) • h + ((t * c) ^ 2 / 2) • w := by
      rw [smul_smul, smul_smul, show t ^ 2 / 2 * c ^ 2 = (t * c) ^ 2 / 2 by ring]
    rw [hpt]
    field_simp [hcpos.ne', ht.ne']

/-- Sufficient second-order curve criterion: if `γ t ∈ S` eventually along `𝓝[>] 0` and
`‖γ t - (x + t • h + (t ^ 2 / 2) • w)‖ / t ^ 2 → 0` along `𝓝[>] 0`, then
`h ∈ innerTangentCone S x` and `w ∈ innerSecondOrderTangentSet S x h`. -/
theorem mem_innerSecondOrderTangentSet_of_curve {S : Set E} {x h w : E} {γ : ℝ → E}
    (hS : ∀ᶠ t in 𝓝[>] (0 : ℝ), γ t ∈ S)
    (hγ : Tendsto (fun t : ℝ ↦ ‖γ t - (x + t • h + (t ^ 2 / 2) • w)‖ / t ^ 2)
      (𝓝[>] 0) (𝓝 0)) :
    h ∈ innerTangentCone S x ∧ w ∈ innerSecondOrderTangentSet S x h := by
  have hγ_tend : Tendsto γ (𝓝[>] (0 : ℝ)) (𝓝 x) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have ht0 : Tendsto (fun t : ℝ ↦ t) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) :=
      (tendsto_id (α := ℝ)).mono_left nhdsWithin_le_nhds
    have ht2 : Tendsto (fun t : ℝ ↦ t ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
      simpa using ht0.pow 2
    have hrhs : Tendsto
        (fun t : ℝ ↦ t ^ 2 * (‖γ t - (x + t • h + (t ^ 2 / 2) • w)‖ / t ^ 2) +
          (t * ‖h‖ + (t ^ 2 / 2) * ‖w‖))
        (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
      simpa using (ht2.mul hγ).add ((ht0.mul_const ‖h‖).add ((ht2.div_const 2).mul_const ‖w‖))
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hrhs
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    have hsplit : γ t - x = (γ t - (x + t • h + (t ^ 2 / 2) • w)) +
        (t • h + (t ^ 2 / 2) • w) := by abel
    calc
      ‖γ t - x‖
        ≤ ‖γ t - (x + t • h + (t ^ 2 / 2) • w)‖ + ‖t • h + (t ^ 2 / 2) • w‖ := by
          rw [hsplit]
          exact norm_add_le _ _
      _ ≤ ‖γ t - (x + t • h + (t ^ 2 / 2) • w)‖ + (‖t • h‖ + ‖(t ^ 2 / 2) • w‖) :=
          add_le_add_right (norm_add_le _ _) _
      _ = t ^ 2 * (‖γ t - (x + t • h + (t ^ 2 / 2) • w)‖ / t ^ 2) +
            (t * ‖h‖ + (t ^ 2 / 2) * ‖w‖) := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ht.le,
            Real.norm_of_nonneg (by positivity)]
          field_simp [ht.ne']
  have hx : x ∈ closure S := mem_closure_of_tendsto hγ_tend hS
  have hw : w ∈ innerSecondOrderTangentSet S x h := by
    refine ⟨hx, squeeze_zero' (Eventually.of_forall fun t ↦ ?_) ?_ hγ⟩
    · exact div_nonneg Metric.infDist_nonneg (sq_nonneg t)
    · filter_upwards [self_mem_nhdsWithin, hS] with t _ htS
      calc
        Metric.infDist (x + t • h + (t ^ 2 / 2) • w) S / t ^ 2
          ≤ dist (x + t • h + (t ^ 2 / 2) • w) (γ t) / t ^ 2 :=
            div_le_div_of_nonneg_right (Metric.infDist_le_dist_of_mem htS) (sq_nonneg t)
        _ = ‖γ t - (x + t • h + (t ^ 2 / 2) • w)‖ / t ^ 2 := by rw [dist_eq_norm']
  exact ⟨mem_innerTangentCone_of_mem_innerSecondOrderTangentSet hw, hw⟩

/-- Quantitative $o(t^2)$ strict approximation: for `w ∈ innerSecondOrderTangentSet S x h` and
any `ε > 0`, eventually along `𝓝[>] 0` there exists `r ∈ S` within `< ε * t ^ 2` of
`x + t • h + (t ^ 2 / 2) • w`. -/
theorem eventually_exists_mem_dist_lt_of_mem_innerSecondOrderTangentSet
    {S : Set E} {x h w : E} (hw : w ∈ innerSecondOrderTangentSet S x h)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∃ r ∈ S, ‖x + t • h + (t ^ 2 / 2) • w - r‖ < ε * t ^ 2 := by
  have hS_ne : S.Nonempty := nonempty_of_mem_closure hw.1
  have hlt : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      Metric.infDist (x + t • h + (t ^ 2 / 2) • w) S / t ^ 2 < ε :=
    hw.2.eventually (Iio_mem_nhds hε)
  filter_upwards [self_mem_nhdsWithin, hlt] with t (ht : 0 < t) ht_lt
  have hinf : Metric.infDist (x + t • h + (t ^ 2 / 2) • w) S < ε * t ^ 2 :=
    (div_lt_iff₀ (sq_pos_of_pos ht)).mp ht_lt
  rcases (Metric.infDist_lt_iff hS_ne).mp hinf with ⟨r, hr, hdr⟩
  exact ⟨r, hr, by simpa only [dist_eq_norm] using hdr⟩

/-- Quantitative $o(t^2)$ nonstrict approximation: for `w ∈ innerSecondOrderTangentSet S x h` and
any `ε > 0`, eventually along `𝓝[>] 0` there exists `r ∈ S` within `≤ ε * t ^ 2` of
`x + t • h + (t ^ 2 / 2) • w`. -/
theorem eventually_exists_mem_norm_sub_le_of_mem_innerSecondOrderTangentSet
    {S : Set E} {x h w : E} (hw : w ∈ innerSecondOrderTangentSet S x h)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∃ r ∈ S, ‖x + t • h + (t ^ 2 / 2) • w - r‖ ≤ ε * t ^ 2 :=
  (eventually_exists_mem_dist_lt_of_mem_innerSecondOrderTangentSet hw hε).mono
    fun _ ⟨r, hr, hdr⟩ ↦ ⟨r, hr, hdr.le⟩

/-- A continuous linear map sends `innerSecondOrderTangentSet S x h` into
`innerSecondOrderTangentSet (L '' S) (L x) (L h)`. -/
theorem image_innerSecondOrderTangentSet_subset
    {F : Type*} [SeminormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E →L[ℝ] F) (S : Set E) (x h : E) :
    L '' innerSecondOrderTangentSet S x h ⊆ innerSecondOrderTangentSet (L '' S) (L x) (L h) := by
  rintro _ ⟨w, hw, rfl⟩
  have hS_ne : S.Nonempty := nonempty_of_mem_closure hw.1
  have hcl : L x ∈ closure (L '' S) :=
    (image_closure_subset_closure_image L.continuous) (mem_image_of_mem L hw.1)
  refine ⟨hcl, squeeze_zero' ?_ ?_ (by simpa using hw.2.const_mul ‖L‖)⟩
  · filter_upwards [self_mem_nhdsWithin] with t _
    exact div_nonneg Metric.infDist_nonneg (sq_nonneg t)
  · filter_upwards [self_mem_nhdsWithin] with t _
    have hmap : L x + t • L h + (t ^ 2 / 2) • L w = L (x + t • h + (t ^ 2 / 2) • w) := by
      simp [L.map_add, L.map_smul]
    rw [hmap]
    calc
      Metric.infDist (L (x + t • h + (t ^ 2 / 2) • w)) (L '' S) / t ^ 2
        ≤ (‖L‖ * Metric.infDist (x + t • h + (t ^ 2 / 2) • w) S) / t ^ 2 :=
          div_le_div_of_nonneg_right
            (infDist_image_clm_le L hS_ne (x + t • h + (t ^ 2 / 2) • w)) (sq_nonneg t)
      _ = ‖L‖ * (Metric.infDist (x + t • h + (t ^ 2 / 2) • w) S / t ^ 2) :=
          (mul_div_assoc' _ _ _).symm

/-- If `S` is convex, then `innerSecondOrderTangentSet S x h` is convex for every `x` and `h`. -/
theorem convex_innerSecondOrderTangentSet_of_convex {S : Set E} (hS : Convex ℝ S) (x h : E) :
    Convex ℝ (innerSecondOrderTangentSet S x h) := by
  intro w₁ hw₁ w₂ hw₂ a b ha hb hab
  refine ⟨hw₁.1, ?_⟩
  have hS_ne : S.Nonempty := nonempty_of_mem_closure hw₁.1
  have hcomb : Tendsto
      (fun t : ℝ ↦
        a * (Metric.infDist (x + t • h + (t ^ 2 / 2) • w₁) S / t ^ 2) +
        b * (Metric.infDist (x + t • h + (t ^ 2 / 2) • w₂) S / t ^ 2))
      (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
    simpa using (hw₁.2.const_mul a).add (hw₂.2.const_mul b)
  refine squeeze_zero' (Eventually.of_forall fun t ↦ div_nonneg Metric.infDist_nonneg (sq_nonneg t))
    ?_ hcomb
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  let p₁ : E := x + t • h + (t ^ 2 / 2) • w₁
  let p₂ : E := x + t • h + (t ^ 2 / 2) • w₂
  have hp_eq : x + t • h + (t ^ 2 / 2) • (a • w₁ + b • w₂) = a • p₁ + b • p₂ := by
    dsimp only [p₁, p₂]
    have hxh : x + t • h = a • (x + t • h) + b • (x + t • h) := by
      rw [← add_smul, hab, one_smul]
    conv_lhs => rw [hxh]
    rw [smul_add (t ^ 2 / 2), smul_add a (x + t • h), smul_add b (x + t • h),
      smul_smul, smul_smul, smul_smul, smul_smul, mul_comm (t ^ 2 / 2) a,
      mul_comm (t ^ 2 / 2) b]
    abel
  have hdist_le : Metric.infDist (a • p₁ + b • p₂) S ≤
      a * Metric.infDist p₁ S + b * Metric.infDist p₂ S := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    rcases (Metric.infDist_lt_iff hS_ne).mp
        (show Metric.infDist p₁ S < Metric.infDist p₁ S + ε / 2 by linarith) with
      ⟨r₁, hr₁, hdr₁⟩
    rcases (Metric.infDist_lt_iff hS_ne).mp
        (show Metric.infDist p₂ S < Metric.infDist p₂ S + ε / 2 by linarith) with
      ⟨r₂, hr₂, hdr₂⟩
    have hr_mem : a • r₁ + b • r₂ ∈ S := hS hr₁ hr₂ ha hb hab
    have h1 : Metric.infDist (a • p₁ + b • p₂) S ≤ dist (a • p₁ + b • p₂) (a • r₁ + b • r₂) :=
      Metric.infDist_le_dist_of_mem hr_mem
    have h2 : dist (a • p₁ + b • p₂) (a • r₁ + b • r₂) ≤ a * dist p₁ r₁ + b * dist p₂ r₂ := by
      rw [dist_eq_norm, dist_eq_norm, dist_eq_norm]
      have hdiff : (a • p₁ + b • p₂) - (a • r₁ + b • r₂) = a • (p₁ - r₁) + b • (p₂ - r₂) := by
        rw [smul_sub, smul_sub]
        abel
      rw [hdiff]
      calc
        ‖a • (p₁ - r₁) + b • (p₂ - r₂)‖ ≤ ‖a • (p₁ - r₁)‖ + ‖b • (p₂ - r₂)‖ :=
          norm_add_le _ _
        _ = a * ‖p₁ - r₁‖ + b * ‖p₂ - r₂‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    have h3 : a * dist p₁ r₁ + b * dist p₂ r₂ ≤
        a * (Metric.infDist p₁ S + ε / 2) + b * (Metric.infDist p₂ S + ε / 2) := by
      gcongr
    have h4 : a * (Metric.infDist p₁ S + ε / 2) + b * (Metric.infDist p₂ S + ε / 2) =
        a * Metric.infDist p₁ S + b * Metric.infDist p₂ S + ε / 2 := by
      calc
        a * (Metric.infDist p₁ S + ε / 2) + b * (Metric.infDist p₂ S + ε / 2)
          = a * Metric.infDist p₁ S + b * Metric.infDist p₂ S + (a + b) * (ε / 2) := by ring
        _ = a * Metric.infDist p₁ S + b * Metric.infDist p₂ S + ε / 2 := by rw [hab, one_mul]
    linarith
  rw [hp_eq]
  calc
    Metric.infDist (a • p₁ + b • p₂) S / t ^ 2
      ≤ (a * Metric.infDist p₁ S + b * Metric.infDist p₂ S) / t ^ 2 :=
        div_le_div_of_nonneg_right hdist_le (sq_nonneg t)
    _ = a * (Metric.infDist p₁ S / t ^ 2) + b * (Metric.infDist p₂ S / t ^ 2) := by
        field_simp [ht.ne']

end InnerSecondOrderTangentSet

/-! ### Nontrivial witnesses in `EuclideanSpace ℝ (Fin 2)` and `ℝ` -/

section Witnesses

/-- The parabola `{p : EuclideanSpace ℝ (Fin 2) | p 1 = p 0 ^ 2}` in the Euclidean plane. -/
def parabolaSet : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | p 1 = (p 0) ^ 2}

lemma parabolaSet_def :
    parabolaSet = {p : EuclideanSpace ℝ (Fin 2) | p 1 = (p 0) ^ 2} :=
  rfl

@[simp, grind =]
lemma mem_parabolaSet_iff {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ parabolaSet ↔ p 1 = (p 0) ^ 2 :=
  Iff.rfl

/-- Positive second-order witness on the parabola at `0`: `(0, 2)` lies in
`innerSecondOrderTangentSet parabolaSet 0 (1, 0)`. -/
theorem two_smul_euclideanSingle_one_mem_innerSecondOrderTangentSet_parabolaSet :
    (2 : ℝ) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) ∈
      innerSecondOrderTangentSet parabolaSet 0 (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 (1 : ℝ)
  let γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ (0 : EuclideanSpace ℝ (Fin 2)) +
    t • e₀ + (t ^ 2 / 2) • ((2 : ℝ) • e₁)
  refine (mem_innerSecondOrderTangentSet_of_curve (γ := γ) ?_ ?_).2
  · refine Eventually.of_forall fun t ↦ ?_
    simp only [mem_parabolaSet_iff, γ, e₀, e₁, zero_add, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul, PiLp.single_apply]
    norm_num
  · refine tendsto_const_nhds.congr fun t ↦ ?_
    simp [γ, e₀, e₁]

/-- Positive first-order witness on the parabola at `0`: `(1, 0)` lies in
`innerTangentCone parabolaSet 0`. -/
theorem euclideanSingle_zero_mem_innerTangentCone_parabolaSet :
    EuclideanSpace.single (0 : Fin 2) (1 : ℝ) ∈ innerTangentCone parabolaSet 0 :=
  mem_innerTangentCone_of_mem_innerSecondOrderTangentSet
    two_smul_euclideanSingle_one_mem_innerSecondOrderTangentSet_parabolaSet

/-- Negative second-order witness on the parabola at `0`: `(0, 0)` does not lie in
`innerSecondOrderTangentSet parabolaSet 0 (1, 0)`. -/
theorem zero_notMem_innerSecondOrderTangentSet_parabolaSet :
    (0 : EuclideanSpace ℝ (Fin 2)) ∉
      innerSecondOrderTangentSet parabolaSet 0 (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) := by
  intro hw
  have hzero_mem : (0 : EuclideanSpace ℝ (Fin 2)) ∈ parabolaSet := by
    simp [parabolaSet]
  have hne : parabolaSet.Nonempty := ⟨0, hzero_mem⟩
  have hlt : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      Metric.infDist (0 + t • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) + (t ^ 2 / 2) • 0)
        parabolaSet / t ^ 2 < 1 / 4 :=
    hw.2.eventually (Iio_mem_nhds (by norm_num))
  have hgt0 : ∀ᶠ t in 𝓝[>] (0 : ℝ), (0 : ℝ) < t := self_mem_nhdsWithin
  have hlt1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), t < (1 : ℝ) :=
    nhdsWithin_le_nhds (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num))
  obtain ⟨t, ⟨ht0, ht1⟩, ht_lt⟩ := ((hgt0.and hlt1).and hlt).exists
  have hpt : (0 : EuclideanSpace ℝ (Fin 2)) +
      t • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) + (t ^ 2 / 2) • (0 : EuclideanSpace ℝ (Fin 2)) =
      t • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by
    simp
  rw [hpt] at ht_lt
  have hinf_ge : t ^ 2 / 4 ≤
      Metric.infDist (t • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) parabolaSet := by
    rw [Metric.le_infDist hne]
    intro q hq
    rw [mem_parabolaSet_iff] at hq
    rw [dist_eq_norm]
    have hcoord0 : |t - q 0| ≤ ‖t • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) - q‖ := by
      have h := PiLp.norm_apply_le (p := 2) (t • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) - q) 0
      simpa [Real.norm_eq_abs, PiLp.sub_apply, PiLp.smul_apply, PiLp.single_apply] using h
    have hcoord1 : |q 1| ≤ ‖t • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) - q‖ := by
      have h := PiLp.norm_apply_le (p := 2) (t • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) - q) 1
      simpa [Real.norm_eq_abs, PiLp.sub_apply, PiLp.smul_apply, PiLp.single_apply] using h
    by_cases hcase : t ^ 2 / 4 ≤ |t - q 0|
    · exact hcase.trans hcoord0
    · push Not at hcase
      have hsub : t - q 0 < t ^ 2 / 4 := (le_abs_self (t - q 0)).trans_lt hcase
      have hsq_le : t ^ 2 ≤ t := by nlinarith [ht0.le, ht1.le]
      have hq0_ge : t / 2 ≤ q 0 := by linarith
      have hq1_ge : t ^ 2 / 4 ≤ |q 1| := by
        rw [hq, abs_of_nonneg (sq_nonneg (q 0))]
        nlinarith [ht0.le]
      exact hq1_ge.trans hcoord1
  have hdiv_ge : 1 / 4 ≤
      Metric.infDist (t • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) parabolaSet / t ^ 2 := by
    rw [le_div_iff₀ (sq_pos_of_pos ht0)]
    linarith
  linarith

/-- The dyadic separation set `{0} ∪ {1 / 2 ^ n | n : ℕ}` in `ℝ`. -/
def dyadicZeroSet : Set ℝ :=
  {0} ∪ {x : ℝ | ∃ n : ℕ, x = 1 / (2 : ℝ) ^ n}

lemma dyadicZeroSet_def :
    dyadicZeroSet = {0} ∪ {x : ℝ | ∃ n : ℕ, x = 1 / (2 : ℝ) ^ n} :=
  rfl

@[simp, grind =]
lemma mem_dyadicZeroSet_iff {x : ℝ} :
    x ∈ dyadicZeroSet ↔ x = 0 ∨ ∃ n : ℕ, x = 1 / (2 : ℝ) ^ n :=
  Iff.rfl

/-- `1` lies in the positive Bouligand tangent cone of `dyadicZeroSet` at `0`. -/
theorem one_mem_posTangentConeAt_dyadicZeroSet_zero :
    (1 : ℝ) ∈ posTangentConeAt dyadicZeroSet 0 := by
  rw [mem_posTangentConeAt_iff_exists_seq_pos]
  refine ⟨fun n ↦ 1 / (2 : ℝ) ^ n, fun _ ↦ 1, fun n ↦ by positivity, ?_,
    tendsto_const_nhds, fun n ↦ ?_⟩
  · have hlim : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simpa [one_div, inv_pow] using hlim
  · right
    exact ⟨n, by simp⟩

/-- `1` does not lie in the inner tangent cone of `dyadicZeroSet` at `0`. -/
theorem one_notMem_innerTangentCone_dyadicZeroSet_zero :
    (1 : ℝ) ∉ innerTangentCone dyadicZeroSet 0 := by
  intro hmem
  have hne : dyadicZeroSet.Nonempty := ⟨0, Or.inl rfl⟩
  let tseq : ℕ → ℝ := fun n ↦ (3 / 4 : ℝ) * (1 / 2 : ℝ) ^ n
  have ht_pos : ∀ n, 0 < tseq n := fun n ↦ by positivity
  have ht_tend : Tendsto tseq atTop (𝓝[>] (0 : ℝ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Eventually.of_forall ht_pos⟩
    have hpow : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simpa [tseq] using hpow.const_mul (3 / 4 : ℝ)
  have hcomp : Tendsto (fun n : ℕ ↦ Metric.infDist (0 + tseq n • (1 : ℝ)) dyadicZeroSet / tseq n)
      atTop (𝓝 0) := hmem.2.comp ht_tend
  have hge : ∀ n : ℕ, 1 / 3 ≤
      Metric.infDist (0 + tseq n • (1 : ℝ)) dyadicZeroSet / tseq n := fun n ↦ by
    rw [zero_add, smul_eq_mul, mul_one, le_div_iff₀ (ht_pos n)]
    rw [Metric.le_infDist hne]
    intro y hy
    rw [Real.dist_eq]
    rcases mem_dyadicZeroSet_iff.mp hy with rfl | ⟨k, rfl⟩
    · rw [sub_zero, abs_of_pos (ht_pos n)]
      linarith [ht_pos n]
    · have hinv : ∀ m : ℕ, (1 : ℝ) / (2 : ℝ) ^ m = (1 / 2 : ℝ) ^ m := fun m ↦ by
        rw [one_div, ← inv_pow]
        norm_num
      rw [hinv k]
      by_cases hkn : k ≤ n
      · have hpow_ge : (1 / 2 : ℝ) ^ n ≤ (1 / 2 : ℝ) ^ k :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) hkn
        have h1 : (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ n ≤ (1 / 2 : ℝ) ^ k - tseq n := by
          dsimp only [tseq]
          linarith
        have h2 : (1 / 3 : ℝ) * tseq n ≤ (1 / 2 : ℝ) ^ k - tseq n := by
          dsimp only [tseq] at h1 ⊢
          linarith
        exact h2.trans (le_trans (le_abs_self _) (abs_sub_comm _ _).le)
      · have hnk : n + 1 ≤ k := Nat.lt_of_not_ge hkn
        have hpow_le : (1 / 2 : ℝ) ^ k ≤ (1 / 2 : ℝ) ^ (n + 1) :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) hnk
        have hpow_half : (1 / 2 : ℝ) ^ (n + 1) = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ n := by
          rw [pow_succ']
        have h1 : (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ n ≤ tseq n - (1 / 2 : ℝ) ^ k := by
          dsimp only [tseq]
          linarith
        have h2 : (1 / 3 : ℝ) * tseq n ≤ tseq n - (1 / 2 : ℝ) ^ k := by
          dsimp only [tseq] at h1 ⊢
          linarith
        exact h2.trans (le_abs_self _)
  have hlim_ge : (1 / 3 : ℝ) ≤ 0 :=
    ge_of_tendsto hcomp (Eventually.of_forall hge)
  norm_num at hlim_ge

/-- Strict separation witness: `innerTangentCone dyadicZeroSet 0` is a proper subset of
`posTangentConeAt dyadicZeroSet 0`. -/
theorem innerTangentCone_dyadicZeroSet_ssubset_posTangentConeAt :
    innerTangentCone dyadicZeroSet 0 ⊂ posTangentConeAt dyadicZeroSet 0 :=
  ⟨innerTangentCone_subset_posTangentConeAt dyadicZeroSet 0, fun hsub ↦
    one_notMem_innerTangentCone_dyadicZeroSet_zero
      (hsub one_mem_posTangentConeAt_dyadicZeroSet_zero)⟩

end Witnesses

end VariationalAnalysis
