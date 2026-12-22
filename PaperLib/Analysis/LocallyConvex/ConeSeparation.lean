module

public import TauCeti.Analysis.Convex.KreinMilman
public import Mathlib.Algebra.Order.Monoid.Prod
public import Mathlib.Analysis.Convex.KreinMilman
public import Mathlib.Geometry.Convex.Cone.Basic

import Mathlib.Analysis.Normed.Module.Convex

/-!
# Separation of Locally Compact Salient Cones and Compact Convex Sets

This module develops supporting-hyperplane and separation theory for locally compact closed salient
convex cones and compact convex sets in Hausdorff locally convex real topological vector spaces,
following Bourbaki (*Topological Vector Spaces*, Ch. II, §7.1–§7.2 and §8.3).

## Main declarations

- `IsCompact.exists_strongDual_slice_subset`: every extreme point of a compact convex set has a
  neighborhood basis of open half-space slices (Bourbaki, TVS, Ch. II, §7.1, Prop. 2).
- `ConvexCone.exists_continuousLinearMap_isCompact_base`: every locally compact, closed, pointed,
  salient convex cone admits a continuous linear functional strictly positive on all nonzero
  elements whose level set `{y ∈ C | l y = 1}` is a compact base (sole).
- `ConvexCone.exists_supporting_continuousLinearMap`,
  `ConvexCone.exists_supporting_continuousLinearMap_translate`: every locally compact, closed,
  pointed, salient convex cone (at `0` or translated to a vertex `x`) admits a closed supporting
  hyperplane meeting the cone solely at its vertex (Bourbaki, TVS, Ch. II, §7.2, Ex. 21a).
- `ConvexCone.salient_of_exists_supporting_continuousLinearMap`: converse necessity of salience.
- `ConvexCone.exists_extremePoint_separate_isCompact`,
  `ConvexCone.exists_extremePoint_separate_isCompact_translate`: simultaneous separation of a
  locally compact closed salient convex cone (with vertex `0` or `x`) and a nonempty compact set
  `K`, yielding `y ∈ K.extremePoints ℝ` and a closed hyperplane separating the shifted sets with
  intersection `{0}`.
- Positive and hypothesis-sharpness witnesses on `ℝ × ℝ`:
  `ConvexCone.exists_supporting_continuousLinearMap_positive_prod_real`,
  `ConvexCone.exists_extremePoint_separate_isCompact_positive_prod_real`,
  `ConvexCone.horizontalLineCone`, `ConvexCone.not_salient_horizontalLineCone`,
  `ConvexCone.not_exists_supporting_continuousLinearMap_horizontalLineCone`.

## References

* Malte Leimbach, Walter D. van Suijlekom, *Gromov--Hausdorff Convergence of Spectral
  Truncations for Tori*, arXiv:2302.07877 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Set
open scoped Topology

section MilmanAndSlices

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] [T2Space E]

/-- **Open half-space slice basis at extreme points:** if $x$ is an extreme point of a compact
convex set $K$ in a Hausdorff locally convex real topological vector space and $U$ is an open
neighborhood of $x$, then there exist a continuous linear functional $l \in E'$ and $\alpha \in
\mathbb{R}$ with $l(x) < \alpha$ and $\alpha < l(y)$ for all $y \in K \setminus U$. -/
theorem IsCompact.exists_strongDual_slice_subset {K U : Set E} (hK : IsCompact K)
    (hK_conv : Convex ℝ K) {x : E} (hx : x ∈ K.extremePoints ℝ) (hU : IsOpen U) (hxU : x ∈ U) :
    ∃ (l : E →L[ℝ] ℝ) (α : ℝ), l x < α ∧ ∀ y ∈ K \ U, α < l y := by
  let A : Set E := K \ U
  have hA_comp : IsCompact A := hK.diff hU
  let L : Set E := closure (convexHull ℝ A)
  have hL_sub : L ⊆ K :=
    closure_minimal (convexHull_min sdiff_subset hK_conv) hK.isClosed
  have hL_comp : IsCompact L := hK.of_isClosed_subset isClosed_closure hL_sub
  have hxL : x ∉ L := by
    intro hxL
    have hx_extL : x ∈ L.extremePoints ℝ :=
      ⟨hxL, fun _ hy _ hz hseg ↦ hx.2 (hL_sub hy) (hL_sub hz) hseg⟩
    have hxA : x ∈ A :=
      hA_comp.isClosed.closure_eq ▸
        TauCeti.extremePoints_closure_convexHull_subset_closure hL_comp hx_extL
    exact hxA.2 hxU
  obtain ⟨l, α, hα_lt, hα_gt⟩ :=
    geometric_hahn_banach_point_closed (convex_convexHull ℝ A).closure isClosed_closure hxL
  exact ⟨l, α, hα_lt, fun y hy ↦ hα_gt y (subset_closure (subset_convexHull ℝ A hy))⟩

end MilmanAndSlices

namespace ConvexCone

section SupportingHyperplane

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] [T2Space E]

/-- If a pointed salient convex cone $C$ intersects the closure of an open convex $0$-neighborhood
$U$ in a compact set $K = \overline{U} \cap C$, then every nonzero ray of $C$ exits $U$ at a point
of $K \setminus U$, at a parameter strictly below $1$ when the ray point lies outside
$\overline{U}$. -/
private lemma exists_ray_mem_diff_aux (C : ConvexCone ℝ E) (hC_pointed : C.Pointed)
    {U : Set E} (hU_open : IsOpen U) (h0U : (0 : E) ∈ U) (hU_conv : Convex ℝ U)
    (hK_comp : IsCompact (closure U ∩ (C : Set E)))
    {y : E} (hy : y ∈ C) (hy0 : y ≠ 0) :
    ∃ t₀ : ℝ, 0 < t₀ ∧ t₀ • y ∈ (closure U ∩ (C : Set E)) \ U ∧
      (y ∉ closure U → t₀ < 1) := by
  let K : Set E := closure U ∩ (C : Set E)
  have h0K : (0 : E) ∈ K := ⟨subset_closure h0U, hC_pointed⟩
  let S : Set ℝ := {t : ℝ | 0 ≤ t ∧ t • y ∈ U}
  have h0S : (0 : ℝ) ∈ S := ⟨le_rfl, by simpa using h0U⟩
  have hS_bdd : BddAbove S := by
    obtain ⟨g, hg⟩ := geometric_hahn_banach_point_point hy0.symm
    rw [map_zero] at hg
    obtain ⟨z₀, -, hz₀_max⟩ := hK_comp.exists_isMaxOn ⟨0, h0K⟩ g.continuous.continuousOn
    refine ⟨g z₀ / g y, fun t ht ↦ ?_⟩
    have hty_C : t • y ∈ C := by
      rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
      · rw [zero_smul]
        exact hC_pointed
      · exact C.smul_mem ht_pos hy
    have hty_K : t • y ∈ K := ⟨subset_closure ht.2, hty_C⟩
    have hle : g (t • y) ≤ g z₀ := hz₀_max hty_K
    rw [map_smul, smul_eq_mul] at hle
    exact (le_div_iff₀ hg).mpr hle
  let t₀ : ℝ := sSup S
  have hcont : Continuous (fun t : ℝ ↦ t • y) := continuous_id.smul continuous_const
  have ht₀_pos : 0 < t₀ := by
    have hnhds : (fun t : ℝ ↦ t • y) ⁻¹' U ∈ 𝓝 (0 : ℝ) :=
      hcont.continuousAt.preimage_mem_nhds (by simpa using hU_open.mem_nhds h0U)
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhds_iff.mp hnhds
    have hmem : δ / 2 ∈ S := by
      refine ⟨by linarith, hδ_sub ?_⟩
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ_pos)]
      linarith
    exact (half_pos hδ_pos).trans_le (le_csSup hS_bdd hmem)
  have ht₀_cl : t₀ • y ∈ closure U := by
    have ht₀_mem : t₀ ∈ closure S := csSup_mem_closure ⟨0, h0S⟩ hS_bdd
    have himg : (fun t : ℝ ↦ t • y) '' S ⊆ U := by
      rintro _ ⟨t, ht, rfl⟩
      exact ht.2
    exact closure_mono himg (image_closure_subset_closure_image hcont ⟨t₀, ht₀_mem, rfl⟩)
  have ht₀_C : t₀ • y ∈ C := C.smul_mem ht₀_pos hy
  have ht₀_notU : t₀ • y ∉ U := by
    intro ht₀U
    have hnhds : (fun t : ℝ ↦ t • y) ⁻¹' U ∈ 𝓝 t₀ :=
      hcont.continuousAt.preimage_mem_nhds (hU_open.mem_nhds ht₀U)
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhds_iff.mp hnhds
    have hmem : t₀ + δ / 2 ∈ S := by
      refine ⟨by linarith, hδ_sub ?_⟩
      rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hδ_pos)]
      linarith
    have hle : t₀ + δ / 2 ≤ t₀ := le_csSup hS_bdd hmem
    linarith
  refine ⟨t₀, ht₀_pos, ⟨⟨ht₀_cl, ht₀_C⟩, ht₀_notU⟩, fun hy_not_cl ↦ ?_⟩
  by_contra hge
  push Not at hge
  rcases eq_or_lt_of_le hge with h1 | h1
  · exact hy_not_cl (by simpa [← h1] using ht₀_cl)
  · obtain ⟨t, htS, ht_gt⟩ := exists_lt_of_lt_csSup ⟨0, h0S⟩ h1
    have ht_pos : 0 < t := zero_lt_one.trans ht_gt
    have hyU : y ∈ U := by
      have hcomb : (1 - t⁻¹) • (0 : E) + t⁻¹ • (t • y) = y := by
        rw [smul_zero, zero_add, smul_smul, inv_mul_cancel₀ ht_pos.ne', one_smul]
      rw [← hcomb]
      refine hU_conv h0U htS.2 ?_ (inv_nonneg.mpr ht_pos.le) (by ring)
      have : t⁻¹ ≤ 1 := inv_le_one_of_one_le₀ ht_gt.le
      linarith
    exact hy_not_cl (subset_closure hyU)

/-- **Existence of a compact base (sole) for a locally compact salient cone:** every locally
compact, closed, pointed, salient convex cone $C$ in a Hausdorff locally convex real topological
vector space admits a continuous linear functional $l \in E'$ that is strictly positive on
$C \setminus \{0\}$ and whose unit level set $\{y \in C \mid l(y) = 1\}$ is compact. -/
theorem exists_continuousLinearMap_isCompact_base (C : ConvexCone ℝ E)
    (hC_closed : IsClosed (C : Set E)) (hC_pointed : C.Pointed) (hC_salient : C.Salient)
    (hC_lc : LocallyCompactSpace (C : Set E)) :
    ∃ l : E →L[ℝ] ℝ,
      (∀ y ∈ C, 0 ≤ l y) ∧
      (∀ y ∈ C, l y = 0 → y = 0) ∧
      IsCompact {y ∈ (C : Set E) | l y = 1} := by
  obtain ⟨K₀, hK₀_comp, hK₀_nhds⟩ :=
    exists_compact_mem_nhds (⟨0, hC_pointed⟩ : (C : Set E))
  rw [nhds_induced, Filter.mem_comap] at hK₀_nhds
  obtain ⟨W, hW_nhds, hW_sub⟩ := hK₀_nhds
  obtain ⟨W₁, ⟨hW₁_nhds, hW₁_closed⟩, hW₁_sub⟩ := (closed_nhds_basis (0 : E)).mem_iff.mp hW_nhds
  obtain ⟨V₀, ⟨hV₀_nhds, hV₀_conv⟩, hV₀_sub⟩ :=
    (LocallyConvexSpace.convex_basis_zero ℝ E).mem_iff.mp hW₁_nhds
  let U : Set E := interior V₀
  have hU_open : IsOpen U := isOpen_interior
  have h0U : (0 : E) ∈ U := mem_interior_iff_mem_nhds.mpr hV₀_nhds
  have hU_conv : Convex ℝ U := hV₀_conv.interior
  have hU_cl_sub : closure U ⊆ W :=
    (closure_minimal (interior_subset.trans hV₀_sub) hW₁_closed).trans hW₁_sub
  let K : Set E := closure U ∩ (C : Set E)
  have hK_sub : K ⊆ Subtype.val '' K₀ := by
    rintro x ⟨hxU, hxC⟩
    exact ⟨⟨x, hxC⟩, hW_sub (hU_cl_sub hxU), rfl⟩
  have hK_closed : IsClosed K := isClosed_closure.inter hC_closed
  have hK_comp : IsCompact K :=
    (hK₀_comp.image continuous_subtypeVal).of_isClosed_subset hK_closed hK_sub
  have hK_conv : Convex ℝ K := hU_conv.closure.inter C.convex
  have h0K : (0 : E) ∈ K := ⟨subset_closure h0U, hC_pointed⟩
  have h0_ext : (0 : E) ∈ K.extremePoints ℝ := by
    refine ⟨h0K, fun y hy z hz hseg ↦ ?_⟩
    obtain ⟨a, b, ha, hb, -, hcomb⟩ := hseg
    have hay : a • y ∈ C := C.smul_mem ha hy.2
    have hbz : b • z ∈ C := C.smul_mem hb hz.2
    have hneg : -(a • y) ∈ C := by
      have hEq : -(a • y) = b • z := neg_eq_of_add_eq_zero_right hcomb
      exact hEq ▸ hbz
    have hay0 : a • y = 0 := by
      by_contra hne
      exact hC_salient (a • y) hay hne hneg
    have hy0 : y = 0 := (smul_eq_zero.mp hay0).resolve_left ha.ne'
    exact hy0
  obtain ⟨l₀, α, hα_pos, hslice⟩ :=
    hK_comp.exists_strongDual_slice_subset hK_conv h0_ext hU_open h0U
  rw [map_zero] at hα_pos
  let l : E →L[ℝ] ℝ := α⁻¹ • l₀
  have hpos : ∀ y ∈ C, y ≠ 0 → 0 < l y := by
    intro y hy hy0
    obtain ⟨t₀, ht₀_pos, ht₀_mem, -⟩ :=
      exists_ray_mem_diff_aux C hC_pointed hU_open h0U hU_conv hK_comp hy hy0
    have hgt : α < l₀ (t₀ • y) := hslice (t₀ • y) ht₀_mem
    rw [map_smul, smul_eq_mul] at hgt
    have hl₀_pos : 0 < l₀ y := by
      have hmul : 0 < t₀ * l₀ y := hα_pos.trans hgt
      exact (mul_pos_iff_of_pos_left ht₀_pos).mp hmul
    change 0 < α⁻¹ * l₀ y
    exact mul_pos (inv_pos.mpr hα_pos) hl₀_pos
  have hnonneg : ∀ y ∈ C, 0 ≤ l y := by
    intro y hy
    by_cases hy0 : y = 0
    · simp [hy0]
    · exact (hpos y hy hy0).le
  have hstrict : ∀ y ∈ C, l y = 0 → y = 0 := by
    intro y hy hly
    by_contra hy0
    exact (hpos y hy hy0).ne' hly
  have hbase_sub : {y ∈ (C : Set E) | l y = 1} ⊆ K := by
    rintro y ⟨hyC, hly⟩
    have hl₀y : l₀ y = α := by
      have hmul : α⁻¹ * l₀ y = 1 := hly
      calc l₀ y = α * (α⁻¹ * l₀ y) := by rw [← mul_assoc, mul_inv_cancel₀ hα_pos.ne', one_mul]
        _ = α * 1 := by rw [hmul]
        _ = α := mul_one α
    by_contra hyK
    have hy_not_cl : y ∉ closure U := fun hcl ↦ hyK ⟨hcl, hyC⟩
    have hy0 : y ≠ 0 := fun h0 ↦ hy_not_cl (h0 ▸ subset_closure h0U)
    obtain ⟨t₀, ht₀_pos, ht₀_mem, ht₀_lt⟩ :=
      exists_ray_mem_diff_aux C hC_pointed hU_open h0U hU_conv hK_comp hyC hy0
    have hgt : α < l₀ (t₀ • y) := hslice (t₀ • y) ht₀_mem
    rw [map_smul, smul_eq_mul, hl₀y] at hgt
    have hlt1 : t₀ < 1 := ht₀_lt hy_not_cl
    have hle : t₀ * α < α := by nlinarith
    exact lt_asymm hgt hle
  have hbase_closed : IsClosed {y ∈ (C : Set E) | l y = 1} :=
    hC_closed.inter (isClosed_singleton.preimage l.continuous)
  exact ⟨l, hnonneg, hstrict, hK_comp.of_isClosed_subset hbase_closed hbase_sub⟩

/-- **Supporting hyperplane meeting a locally compact salient cone solely at its vertex `0`**
(Bourbaki, TVS, Ch. II, §7.2, Ex. 21a): every locally compact, closed, pointed, salient convex cone
$C$ in a Hausdorff locally convex real topological vector space admits a continuous linear
functional $l \in E'$ with $0 \le l(y)$ for all $y \in C$ and
$\{y \in C \mid l(y) = 0\} = \{0\}$. -/
theorem exists_supporting_continuousLinearMap (C : ConvexCone ℝ E)
    (hC_closed : IsClosed (C : Set E)) (hC_pointed : C.Pointed) (hC_salient : C.Salient)
    (hC_lc : LocallyCompactSpace (C : Set E)) :
    ∃ l : E →L[ℝ] ℝ, (∀ y ∈ C, 0 ≤ l y) ∧ {y ∈ (C : Set E) | l y = 0} = {0} := by
  obtain ⟨l, hnonneg, hstrict, -⟩ :=
    C.exists_continuousLinearMap_isCompact_base hC_closed hC_pointed hC_salient hC_lc
  refine ⟨l, hnonneg, Subset.antisymm (fun y hy ↦ hstrict y hy.1 hy.2) ?_⟩
  rintro y rfl
  exact ⟨hC_pointed, map_zero l⟩

/-- **Vertex-shifted supporting hyperplane for a locally compact salient cone**
(Bourbaki, TVS, Ch. II, §7.2, Ex. 21a): for a locally compact, closed, pointed, salient convex cone
$C$ translated to vertex $x$, there exists $l \in E'$ with $l(x) \le l(y)$ for all $y \in x + C$
and $\{y \in x + C \mid l(y) = l(x)\} = \{x\}$. -/
theorem exists_supporting_continuousLinearMap_translate (C : ConvexCone ℝ E)
    (hC_closed : IsClosed (C : Set E)) (hC_pointed : C.Pointed) (hC_salient : C.Salient)
    (hC_lc : LocallyCompactSpace (C : Set E)) (x : E) :
    ∃ l : E →L[ℝ] ℝ,
      (∀ y ∈ (x + ·) '' (C : Set E), l x ≤ l y) ∧
      {y ∈ (x + ·) '' (C : Set E) | l y = l x} = {x} := by
  obtain ⟨l, hnonneg, hker⟩ :=
    C.exists_supporting_continuousLinearMap hC_closed hC_pointed hC_salient hC_lc
  refine ⟨l, ?_, Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    rw [map_add]
    linarith [hnonneg z hz]
  · rintro _ ⟨⟨z, hz, rfl⟩, hEq⟩
    have hlz : l z = 0 := by
      rw [map_add] at hEq
      linarith
    have hz0 : z = 0 := by
      have : z ∈ ({0} : Set E) := hker ▸ ⟨hz, hlz⟩
      exact this
    simp [hz0]
  · rintro y rfl
    exact ⟨⟨0, hC_pointed, add_zero y⟩, rfl⟩

/-- **Separation of a locally compact salient cone and a compact set (vertex at `0`):**
given a locally compact, closed, pointed, salient convex cone $C$ and a nonempty compact set $K$ in
a Hausdorff locally convex real topological vector space, there exist an extreme point
$y \in \mathrm{ex}(K)$ and a continuous linear functional $l \in E'$ separating $C$ and $K - y$
such that $C \cap (K - y) = \{0\}$. -/
theorem exists_extremePoint_separate_isCompact (C : ConvexCone ℝ E)
    (hC_closed : IsClosed (C : Set E)) (hC_pointed : C.Pointed) (hC_salient : C.Salient)
    (hC_lc : LocallyCompactSpace (C : Set E))
    {K : Set E} (hK : IsCompact K) (hKne : K.Nonempty) :
    ∃ y ∈ K.extremePoints ℝ, ∃ l : E →L[ℝ] ℝ,
      (∀ c ∈ C, 0 ≤ l c) ∧
      (∀ c ∈ C, l c = 0 → c = 0) ∧
      (∀ k ∈ K, l k ≤ l y) ∧
      (C : Set E) ∩ (fun k ↦ k - y) '' K = {0} := by
  obtain ⟨l, hnonneg, hstrict, -⟩ :=
    C.exists_continuousLinearMap_isCompact_base hC_closed hC_pointed hC_salient hC_lc
  obtain ⟨y, hy_ext, hy_max⟩ := hK.exists_mem_extremePoints_isMaxOn hKne l
  refine ⟨y, hy_ext, l, hnonneg, hstrict, hy_max, Subset.antisymm ?_ ?_⟩
  · rintro w ⟨hwC, k, hkK, rfl⟩
    have hge : 0 ≤ l (k - y) := hnonneg (k - y) hwC
    have hle : l (k - y) ≤ 0 := by
      rw [map_sub]
      exact sub_nonpos.mpr (hy_max hkK)
    exact hstrict (k - y) hwC (le_antisymm hle hge)
  · rintro w rfl
    exact ⟨hC_pointed, y, extremePoints_subset hy_ext, sub_self y⟩

/-- **Separation of a locally compact salient cone with vertex `x` and a compact set:**
given a locally compact, closed, pointed, salient convex cone $C$ translated to vertex $x$ and a
nonempty compact set $K$ in a Hausdorff locally convex real topological vector space, there exist
an extreme point $y \in \mathrm{ex}(K)$ and a continuous linear functional $l \in E'$ such that
$l(x) \le l(c)$ for all $c \in x + C$ (with equality only at $c = x$), $l(k) \le l(y)$ for all
$k \in K$, and $((x + C) - x) \cap (K - y) = \{0\}$. -/
theorem exists_extremePoint_separate_isCompact_translate (C : ConvexCone ℝ E)
    (hC_closed : IsClosed (C : Set E)) (hC_pointed : C.Pointed) (hC_salient : C.Salient)
    (hC_lc : LocallyCompactSpace (C : Set E)) (x : E)
    {K : Set E} (hK : IsCompact K) (hKne : K.Nonempty) :
    ∃ y ∈ K.extremePoints ℝ, ∃ l : E →L[ℝ] ℝ,
      (∀ c ∈ (x + ·) '' (C : Set E), l x ≤ l c) ∧
      (∀ c ∈ (x + ·) '' (C : Set E), l c = l x → c = x) ∧
      (∀ k ∈ K, l k ≤ l y) ∧
      (fun c ↦ c - x) '' ((x + ·) '' (C : Set E)) ∩ (fun k ↦ k - y) '' K = {0} := by
  obtain ⟨y, hy_ext, l, hnonneg, hstrict, hy_max, hinter⟩ :=
    C.exists_extremePoint_separate_isCompact hC_closed hC_pointed hC_salient hC_lc hK hKne
  have hshift : (fun c ↦ c - x) '' ((x + ·) '' (C : Set E)) = (C : Set E) := by
    ext w
    simp only [mem_image, SetLike.mem_coe]
    constructor
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      simpa using hz
    · intro hw
      exact ⟨x + w, ⟨w, hw, rfl⟩, add_sub_cancel_left x w⟩
  refine ⟨y, hy_ext, l, ?_, ?_, hy_max, hshift.symm ▸ hinter⟩
  · rintro _ ⟨z, hz, rfl⟩
    rw [map_add]
    linarith [hnonneg z hz]
  · rintro _ ⟨z, hz, rfl⟩ hEq
    rw [map_add] at hEq
    have hz0 : z = 0 := hstrict z hz (by linarith)
    simp [hz0]

end SupportingHyperplane

section SalientNecessity

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]

/-- Necessity of salience: if a convex cone admits a continuous linear functional that is
nonnegative on the cone and vanishes on the cone only at `0`, then the cone is salient. -/
theorem salient_of_exists_supporting_continuousLinearMap (C : ConvexCone ℝ E)
    (h : ∃ l : E →L[ℝ] ℝ, (∀ y ∈ C, 0 ≤ l y) ∧ ∀ y ∈ C, l y = 0 → y = 0) : C.Salient := by
  obtain ⟨l, hnonneg, hstrict⟩ := h
  intro y hy hy0 hneg
  have h1 : 0 ≤ l y := hnonneg y hy
  have h2 : 0 ≤ l (-y) := hnonneg (-y) hneg
  rw [map_neg] at h2
  exact hy0 (hstrict y hy (by linarith))

end SalientNecessity

section Witnesses

/-- Positive witness in `ℝ × ℝ`: the nonnegative quadrant `ConvexCone.positive ℝ (ℝ × ℝ)` satisfies
all hypotheses of `ConvexCone.exists_supporting_continuousLinearMap` and admits a supporting
hyperplane meeting it solely at `0`. -/
theorem exists_supporting_continuousLinearMap_positive_prod_real :
    ∃ l : (ℝ × ℝ) →L[ℝ] ℝ,
      (∀ y ∈ ConvexCone.positive ℝ (ℝ × ℝ), 0 ≤ l y) ∧
      {y ∈ (ConvexCone.positive ℝ (ℝ × ℝ) : Set (ℝ × ℝ)) | l y = 0} = {0} :=
  (ConvexCone.positive ℝ (ℝ × ℝ)).exists_supporting_continuousLinearMap
    isClosed_Ici ConvexCone.pointed_positive ConvexCone.salient_positive
    isClosed_Ici.locallyCompactSpace

/-- Positive separation witness in `ℝ × ℝ`: the nonnegative quadrant translated to `(1, 1)` and
the unit square `[0, 1] × [0, 1]` satisfy all hypotheses of
`ConvexCone.exists_extremePoint_separate_isCompact_translate`. -/
theorem exists_extremePoint_separate_isCompact_positive_prod_real :
    ∃ y ∈ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1).extremePoints ℝ, ∃ l : (ℝ × ℝ) →L[ℝ] ℝ,
      (∀ c ∈ (((1 : ℝ), (1 : ℝ)) + ·) '' (ConvexCone.positive ℝ (ℝ × ℝ) : Set (ℝ × ℝ)),
        l (1, 1) ≤ l c) ∧
      (∀ c ∈ (((1 : ℝ), (1 : ℝ)) + ·) '' (ConvexCone.positive ℝ (ℝ × ℝ) : Set (ℝ × ℝ)),
        l c = l (1, 1) → c = (1, 1)) ∧
      (∀ k ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, l k ≤ l y) ∧
      (fun c ↦ c - (1, 1)) ''
          ((((1 : ℝ), (1 : ℝ)) + ·) '' (ConvexCone.positive ℝ (ℝ × ℝ) : Set (ℝ × ℝ))) ∩
        (fun k ↦ k - y) '' (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) = {0} :=
  (ConvexCone.positive ℝ (ℝ × ℝ)).exists_extremePoint_separate_isCompact_translate
    isClosed_Ici ConvexCone.pointed_positive ConvexCone.salient_positive
    isClosed_Ici.locallyCompactSpace (1, 1) (isCompact_Icc.prod isCompact_Icc)
    ⟨(0, 0), ⟨left_mem_Icc.mpr zero_le_one, left_mem_Icc.mpr zero_le_one⟩⟩

/-- The horizontal axis `ℝ × {0}` in `ℝ × ℝ` as a closed, pointed, locally compact convex cone
that fails salience. -/
def horizontalLineCone : ConvexCone ℝ (ℝ × ℝ) :=
  (LinearMap.range (LinearMap.inl ℝ ℝ ℝ)).toConvexCone

/-- Definitional unfolding of `ConvexCone.horizontalLineCone`. -/
lemma horizontalLineCone_def :
    horizontalLineCone = (LinearMap.range (LinearMap.inl ℝ ℝ ℝ)).toConvexCone := rfl

@[simp, grind =]
lemma mem_horizontalLineCone (p : ℝ × ℝ) : p ∈ horizontalLineCone ↔ p.2 = 0 := by
  simp only [horizontalLineCone, Submodule.mem_toConvexCone, LinearMap.mem_range,
    LinearMap.inl_apply, Prod.ext_iff]
  exact ⟨fun ⟨_, _, h⟩ ↦ h.symm, fun h ↦ ⟨p.1, rfl, h.symm⟩⟩

/-- The horizontal axis `ℝ × {0}` is closed, pointed, and locally compact, yet not salient. -/
theorem not_salient_horizontalLineCone :
    IsClosed (horizontalLineCone : Set (ℝ × ℝ)) ∧
    horizontalLineCone.Pointed ∧
    LocallyCompactSpace (horizontalLineCone : Set (ℝ × ℝ)) ∧
    ¬ horizontalLineCone.Salient := by
  have hclosed : IsClosed (horizontalLineCone : Set (ℝ × ℝ)) := by
    have heq : (horizontalLineCone : Set (ℝ × ℝ)) = Prod.snd ⁻¹' {0} := by
      ext p
      simp [mem_horizontalLineCone]
    rw [heq]
    exact isClosed_singleton.preimage continuous_snd
  refine ⟨hclosed, Submodule.pointed_toConvexCone _, hclosed.locallyCompactSpace, fun hsal ↦ ?_⟩
  have h1 : ((1 : ℝ), (0 : ℝ)) ∈ horizontalLineCone := (mem_horizontalLineCone _).mpr rfl
  have hne : ((1 : ℝ), (0 : ℝ)) ≠ 0 := by simp
  have hneg : -((1 : ℝ), (0 : ℝ)) ∈ horizontalLineCone := (mem_horizontalLineCone _).mpr (by simp)
  exact hsal _ h1 hne hneg

/-- Hypothesis-sharpness counterexample: dropping salience from
`ConvexCone.exists_supporting_continuousLinearMap` fails on the closed, pointed, locally compact
convex cone `ℝ × {0}` in `ℝ × ℝ`. -/
theorem not_exists_supporting_continuousLinearMap_horizontalLineCone :
    ¬ ∃ l : (ℝ × ℝ) →L[ℝ] ℝ,
      (∀ c ∈ horizontalLineCone, 0 ≤ l c) ∧
      {c ∈ (horizontalLineCone : Set (ℝ × ℝ)) | l c = 0} = {0} := by
  rintro ⟨l, hnonneg, hker⟩
  refine not_salient_horizontalLineCone.2.2.2
    (horizontalLineCone.salient_of_exists_supporting_continuousLinearMap ⟨l, hnonneg, ?_⟩)
  intro y hy hly
  have : y ∈ ({0} : Set (ℝ × ℝ)) := hker ▸ ⟨hy, hly⟩
  exact this

end Witnesses

end ConvexCone
