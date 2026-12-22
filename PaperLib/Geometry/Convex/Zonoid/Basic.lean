module

public import PaperLib.Geometry.Convex.Blaschke
public import PaperLib.Geometry.Convex.Polar

import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# Origin-Symmetric Zonotopes, Zonoids, and Hlawka's Inequality

This module develops the foundational theory of origin-symmetric line segments, centrally symmetric
zonotopes, zonoids (as Hausdorff limits of centrally symmetric zonotopes), Hlawka's support-function
inequality, and the unit-cube and three-dimensional cross-polytope benchmarks over `Mathlib`,
`TauCeti`, and `PaperLib.Geometry.Convex`:

- **Origin-symmetric segments** (`ConvexBody.originSegment`): the convex body $[-v, v]$ with carrier
  `segment ℝ (-v) v`, together with zero, negation, scalar-dilation, origin-symmetry, continuous
  linear image, and dual/inner-product support-function identities (`|f v|` and `|⟪v, u⟫_ℝ|`).
- **Centrally symmetric zonotopes** (`ConvexBody.symmZonotope`): finite Minkowski sums
  $\sum_{i \in s} [-v_i, v_i]$ in `ConvexBody E`, their Finset calculus, origin symmetry,
  functoriality under continuous linear maps, support functions $\sum_{i \in s} |f(v_i)|$ and
  $\sum_{i \in s} |\langle v_i, u \rangle|$, and the finite-dimensional full-dimensionality
  criterion $0 \in \mathrm{int}(P) \iff \mathrm{span}_{\mathbb{R}}\{v_i \mid i \in s\} = E$
  (`ConvexBody.zero_mem_interior_symmZonotope_iff`).
- **Zonoids** (`ConvexBody.IsZonoid`): convex bodies in the Hausdorff closure of centrally symmetric
  zonotopes, with Hausdorff closedness, limit stability (`ConvexBody.IsZonoid.of_tendsto`),
  inclusion of arbitrary Finset zonotopes (`ConvexBody.isZonoid_symmZonotope`), closure under
  Minkowski addition, nonnegative dilation, and continuous linear maps (`ConvexBody.IsZonoid.map`),
  origin symmetry (`ConvexBody.IsZonoid.neg_mem`), and even nonnegativity of `innerSupportFun`.
- **Hlawka's inequality, the unit cube, and the 3D cross-polytope**:
  `ConvexBody.IsZonoid.hlawka_innerSupportFun`, the $n$-dimensional unit cube
  `ConvexBody.unitCubeBody` (a full-dimensional zonoid with $\ell_1$ support function), and its
  polar body `ConvexBody.euclideanCrossPolytope` together with the theorem
  `ConvexBody.not_isZonoid_euclideanCrossPolytope_fin_three` proving that the 3D cross-polytope is
  not a zonoid.

## Main declarations

- `ConvexBody.originSegment`, `ConvexBody.supportFun_originSegment`,
  `ConvexBody.innerSupportFun_originSegment`: origin-symmetric line segments and their support
  functions.
- `ConvexBody.symmZonotope`, `ConvexBody.supportFun_symmZonotope`,
  `ConvexBody.innerSupportFun_symmZonotope`, `ConvexBody.zero_mem_interior_symmZonotope_iff`:
  centrally symmetric zonotopes, support-function sums, and generator-span characterization of
  $0 \in \mathrm{int}(P)$.
- `ConvexBody.IsZonoid`, `ConvexBody.isClosed_setOf_isZonoid`, `ConvexBody.IsZonoid.of_tendsto`,
  `ConvexBody.isZonoid_symmZonotope`, `ConvexBody.IsZonoid.add`,
  `ConvexBody.IsZonoid.smul_of_nonneg`, `ConvexBody.IsZonoid.map`, `ConvexBody.IsZonoid.neg_mem`,
  `ConvexBody.IsZonoid.innerSupportFun_neg`, `ConvexBody.IsZonoid.innerSupportFun_nonneg`:
  Hausdorff-closure definition and structural permanence of zonoids.
- `ConvexBody.IsZonoid.hlawka_innerSupportFun`, `ConvexBody.unitCubeBody`,
  `ConvexBody.isZonoid_unitCubeBody`, `ConvexBody.innerSupportFun_unitCubeBody`,
  `ConvexBody.zero_mem_interior_unitCubeBody`, `ConvexBody.euclideanCrossPolytope`,
  `ConvexBody.not_isZonoid_euclideanCrossPolytope_fin_three`: Hlawka's inequality and
  positive/negative Euclidean witnesses.

## References

* Dmitry Ryabogin, Artem Zvavitch, *Zonoids whose polars are zonoids: the Banach--Mazur distance
  need not tend to one*, arXiv:2609.10852 (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter Metric Set
open scoped InnerProductSpace NNReal Pointwise Topology

namespace ConvexBody

/-! ### Private scalar and convexity helpers -/

/-- Scalar Hlawka inequality on `ℝ`:
`|a + b| + |b + c| + |c + a| ≤ |a| + |b| + |c| + |a + b + c|`. -/
private lemma abs_add_hlawka (a b c : ℝ) :
    |a + b| + |b + c| + |c + a| ≤ |a| + |b| + |c| + |a + b + c| := by
  have ha := le_abs_self a
  have hna := neg_le_abs a
  have hb := le_abs_self b
  have hnb := neg_le_abs b
  have hc := le_abs_self c
  have hnc := neg_le_abs c
  have habc := le_abs_self (a + b + c)
  have hnabc := neg_le_abs (a + b + c)
  rcases le_total 0 (a + b) with hab | hab <;>
    rcases le_total 0 (b + c) with hbc | hbc <;>
    rcases le_total 0 (c + a) with hca | hca
  · rw [abs_of_nonneg hab, abs_of_nonneg hbc, abs_of_nonneg hca]; linarith
  · rw [abs_of_nonneg hab, abs_of_nonneg hbc, abs_of_nonpos hca]; linarith
  · rw [abs_of_nonneg hab, abs_of_nonpos hbc, abs_of_nonneg hca]; linarith
  · rw [abs_of_nonneg hab, abs_of_nonpos hbc, abs_of_nonpos hca]; linarith
  · rw [abs_of_nonpos hab, abs_of_nonneg hbc, abs_of_nonneg hca]; linarith
  · rw [abs_of_nonpos hab, abs_of_nonneg hbc, abs_of_nonpos hca]; linarith
  · rw [abs_of_nonpos hab, abs_of_nonpos hbc, abs_of_nonneg hca]; linarith
  · rw [abs_of_nonpos hab, abs_of_nonpos hbc, abs_of_nonpos hca]; linarith

private lemma mem_segment_neg_self_iff {E : Type*} [AddCommGroup E] [Module ℝ E] {v x : E} :
    x ∈ segment ℝ (-v) v ↔ ∃ c ∈ Icc (-1 : ℝ) 1, c • v = x := by
  constructor
  · rintro ⟨a, b, ha, hb, hab, rfl⟩
    refine ⟨b - a, ⟨by linarith, by linarith⟩, ?_⟩
    rw [sub_smul, smul_neg]
    abel
  · rintro ⟨c, ⟨hc1, hc2⟩, rfl⟩
    refine ⟨(1 - c) / 2, (1 + c) / 2, by linarith, by linarith, by ring, ?_⟩
    rw [smul_neg, ← neg_smul, ← add_smul]
    congr 1
    ring

/-! ### Origin-symmetric segments, centrally symmetric zonotopes, and zonoids -/

section NormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma isCompact_segment_neg_self (v : E) : IsCompact (segment ℝ (-v) v) := by
  rw [segment_eq_image]
  exact isCompact_Icc.image
    (((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const))

/-- The origin-symmetric line segment $[-v, v] = \mathrm{segment}\,\mathbb{R}\,(-v)\,v$ in a real
normed vector space $E$, bundled as a convex body. -/
def originSegment (v : E) : ConvexBody E where
  carrier := segment ℝ (-v) v
  convex' := convex_segment (-v) v
  isCompact' := isCompact_segment_neg_self v
  nonempty' := ⟨-v, left_mem_segment ℝ (-v) v⟩

/-- Definitional unfolding of the carrier of `ConvexBody.originSegment`. -/
theorem originSegment_def (v : E) :
    (originSegment v : Set E) = segment ℝ (-v) v :=
  (rfl)

/-- The underlying set of `ConvexBody.originSegment v` is `segment ℝ (-v) v`. -/
@[simp, grind =]
theorem coe_originSegment (v : E) :
    (originSegment v : Set E) = segment ℝ (-v) v :=
  (rfl)

/-- Membership in `ConvexBody.originSegment v` coincides with membership in `segment ℝ (-v) v`. -/
@[simp, grind =]
theorem mem_originSegment {v x : E} :
    x ∈ originSegment v ↔ x ∈ segment ℝ (-v) v :=
  Iff.rfl

private lemma mem_originSegment_iff_exists {v x : E} :
    x ∈ originSegment v ↔ ∃ c ∈ Icc (-1 : ℝ) 1, c • v = x :=
  mem_segment_neg_self_iff

/-- The origin-symmetric segment generated by `0` is the zero convex body `{0}`. -/
@[simp, grind =]
theorem originSegment_zero :
    originSegment (0 : E) = 0 := by
  apply ConvexBody.ext
  rw [coe_originSegment, neg_zero, segment_same, coe_zero, Set.singleton_zero]

/-- Negating the generator leaves `ConvexBody.originSegment` unchanged: $[-(-v), -v] = [-v, v]$. -/
@[simp, grind =]
theorem originSegment_neg (v : E) :
    originSegment (-v) = originSegment v := by
  apply ConvexBody.ext
  rw [coe_originSegment, coe_originSegment, neg_neg, segment_symm]

/-- Scalar-multiple identity for `ConvexBody.originSegment`: $[-c v, c v] = c [-v, v]$ for every
$c \in \mathbb{R}$. -/
theorem originSegment_smul (c : ℝ) (v : E) :
    originSegment (c • v) = c • originSegment v := by
  apply SetLike.ext
  intro x
  change x ∈ originSegment (c • v) ↔ x ∈ c • (originSegment v : Set E)
  rw [mem_originSegment_iff_exists]
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨t • v, mem_originSegment_iff_exists.mpr ⟨t, ht, rfl⟩, smul_comm c t v⟩
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨t, ht, rfl⟩ := mem_originSegment_iff_exists.mp hy
    exact ⟨t, ht, smul_comm t c v⟩

/-- Dilation of `ConvexBody.originSegment`: $c [-v, v] = [-c v, c v]$ for every
$c \in \mathbb{R}$. -/
theorem smul_originSegment (c : ℝ) (v : E) :
    c • originSegment v = originSegment (c • v) :=
  (originSegment_smul c v).symm

/-- Every origin-symmetric segment `originSegment v` is closed under negation. -/
theorem neg_mem_originSegment {v x : E} (hx : x ∈ originSegment v) :
    -x ∈ originSegment v := by
  obtain ⟨c, ⟨hc1, hc2⟩, rfl⟩ := mem_originSegment_iff_exists.mp hx
  exact mem_originSegment_iff_exists.mpr ⟨-c, ⟨by linarith, by linarith⟩, neg_smul c v⟩

/-- Applying a continuous linear map $T \colon E \to F$ sends `originSegment v` to
`originSegment (T v)`. -/
theorem map_originSegment {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (T : E →L[ℝ] F)
    (v : E) :
    (originSegment v).map T = originSegment (T v) := by
  apply SetLike.ext
  intro y
  rw [mem_map]
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨c, hc, rfl⟩ := mem_originSegment_iff_exists.mp hx
    exact mem_originSegment_iff_exists.mpr ⟨c, hc, (T.map_smul c v).symm⟩
  · intro hy
    obtain ⟨c, hc, rfl⟩ := mem_originSegment_iff_exists.mp hy
    exact ⟨c • v, mem_originSegment_iff_exists.mpr ⟨c, hc, rfl⟩, T.map_smul c v⟩

/-- Dual support function of an origin-symmetric segment: $h_{[-v, v]}(f) = |f(v)|$. -/
@[simp, grind =]
theorem supportFun_originSegment (v : E) (f : StrongDual ℝ E) :
    (originSegment v).supportFun f = |f v| := by
  refine le_antisymm ((originSegment v).supportFun_le_iff.mpr fun x hx ↦ ?_) ?_
  · obtain ⟨c, ⟨hc1, hc2⟩, rfl⟩ := mem_originSegment_iff_exists.mp hx
    rw [map_smul, smul_eq_mul]
    calc c * f v ≤ |c * f v| := le_abs_self _
      _ = |c| * |f v| := abs_mul c (f v)
      _ ≤ 1 * |f v| := mul_le_mul_of_nonneg_right (abs_le.mpr ⟨hc1, hc2⟩) (abs_nonneg _)
      _ = |f v| := one_mul _
  · exact abs_le'.mpr
      ⟨(originSegment v).apply_le_supportFun f (right_mem_segment ℝ (-v) v),
        by simpa using (originSegment v).apply_le_supportFun f (left_mem_segment ℝ (-v) v)⟩

/-- The centrally symmetric zonotope $\sum_{i \in s} [-v_i, v_i]$ generated by a family
$v \colon \iota \to E$ indexed by `s : Finset ι`. -/
noncomputable def symmZonotope {ι : Type*} (s : Finset ι) (v : ι → E) : ConvexBody E :=
  ∑ i ∈ s, originSegment (v i)

/-- Definitional unfolding of `ConvexBody.symmZonotope`. -/
theorem symmZonotope_def {ι : Type*} (s : Finset ι) (v : ι → E) :
    symmZonotope s v = ∑ i ∈ s, originSegment (v i) :=
  (rfl)

/-- The centrally symmetric zonotope over the empty index set is the zero convex body `{0}`. -/
@[simp, grind =]
theorem symmZonotope_empty {ι : Type*} (v : ι → E) :
    symmZonotope (∅ : Finset ι) v = 0 := by
  rw [symmZonotope_def, Finset.sum_empty]

/-- The centrally symmetric zonotope over a singleton `{i}` is `originSegment (v i)`. -/
@[simp, grind =]
theorem symmZonotope_singleton {ι : Type*} (i : ι) (v : ι → E) :
    symmZonotope ({i} : Finset ι) v = originSegment (v i) := by
  rw [symmZonotope_def, Finset.sum_singleton]

/-- Disjoint-union decomposition of `ConvexBody.symmZonotope`:
$P_{s_1 \cup s_2}(v) = P_{s_1}(v) + P_{s_2}(v)$ when $s_1$ and $s_2$ are disjoint. -/
theorem symmZonotope_union {ι : Type*} [DecidableEq ι] {s₁ s₂ : Finset ι} (h : Disjoint s₁ s₂)
    (v : ι → E) :
    symmZonotope (s₁ ∪ s₂) v = symmZonotope s₁ v + symmZonotope s₂ v := by
  rw [symmZonotope_def, symmZonotope_def, symmZonotope_def, Finset.sum_union h]

/-- Every centrally symmetric zonotope `symmZonotope s v` is closed under negation. -/
theorem neg_mem_symmZonotope {ι : Type*} {s : Finset ι} {v : ι → E} {x : E}
    (hx : x ∈ symmZonotope s v) :
    -x ∈ symmZonotope s v := by
  classical
  induction s using Finset.induction_on generalizing x with
  | empty =>
    rw [symmZonotope_empty] at hx ⊢
    change x ∈ (0 : Set E) at hx
    change -x ∈ (0 : Set E)
    rw [Set.mem_zero.mp hx, neg_zero]
    exact Set.zero_mem_zero
  | insert a s ha ih =>
    rw [symmZonotope_def, Finset.sum_insert ha, ← symmZonotope_def] at hx ⊢
    obtain ⟨y, hy, z, hz, rfl⟩ := hx
    rw [neg_add]
    exact add_mem_add (neg_mem_originSegment hy) (ih hz)

private lemma map_zero_body {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (T : E →L[ℝ] F) :
    (0 : ConvexBody E).map T = 0 := by
  apply ConvexBody.ext
  rw [coe_map, coe_zero, coe_zero, ← Set.singleton_zero, image_singleton, map_zero,
    Set.singleton_zero]

private lemma map_add_body {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (T : E →L[ℝ] F) (K L : ConvexBody E) :
    (K + L).map T = K.map T + L.map T := by
  apply ConvexBody.ext
  rw [coe_map, coe_add, coe_add, coe_map, coe_map]
  exact Set.image_add T.toLinearMap.toAddMonoidHom

/-- Continuous linear maps push `symmZonotope s v` forward to
`symmZonotope s (fun i ↦ T (v i))`. -/
theorem map_symmZonotope {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {ι : Type*}
    (T : E →L[ℝ] F) (s : Finset ι) (v : ι → E) :
    (symmZonotope s v).map T = symmZonotope s (fun i ↦ T (v i)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [symmZonotope_empty, symmZonotope_empty, map_zero_body]
  | insert a s ha ih =>
    rw [symmZonotope_def (insert a s) v, Finset.sum_insert ha, ← symmZonotope_def, map_add_body,
      map_originSegment, ih, symmZonotope_def (insert a s) (fun i ↦ T (v i)),
      Finset.sum_insert ha, ← symmZonotope_def]

/-- Dual support function of a centrally symmetric zonotope:
$h_{\sum_{i \in s} [-v_i, v_i]}(f) = \sum_{i \in s} |f(v_i)|$. -/
@[simp, grind =]
theorem supportFun_symmZonotope {ι : Type*} (s : Finset ι) (v : ι → E) (f : StrongDual ℝ E) :
    (symmZonotope s v).supportFun f = ∑ i ∈ s, |f (v i)| := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [symmZonotope_empty, supportFun_zero, Finset.sum_empty]
  | insert a s ha ih =>
    rw [symmZonotope_def, Finset.sum_insert ha, ← symmZonotope_def, supportFun_add,
      supportFun_originSegment, ih, Finset.sum_insert ha]

private lemma coe_symmZonotope_subset_submodule {ι : Type*} (s : Finset ι) (v : ι → E)
    {W : Submodule ℝ E} (hv : ∀ i ∈ s, v i ∈ W) :
    (symmZonotope s v : Set E) ⊆ (W : Set E) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro x hx
    rw [symmZonotope_empty, coe_zero] at hx
    rw [Set.mem_zero.mp hx]
    exact W.zero_mem
  | insert a s ha ih =>
    intro x hx
    rw [symmZonotope_def, Finset.sum_insert ha, ← symmZonotope_def] at hx
    obtain ⟨y, hy, z, hz, rfl⟩ := hx
    obtain ⟨c, -, rfl⟩ := mem_originSegment_iff_exists.mp hy
    exact W.add_mem (W.smul_mem c (hv a (Finset.mem_insert_self a s)))
      (ih (fun i hi ↦ hv i (Finset.mem_insert_of_mem hi)) hz)

/-- In a finite-dimensional real normed space $E$, the origin lies in the interior of the centrally
symmetric zonotope $\sum_{i \in s} [-v_i, v_i]$ if and only if $\{v_i \mid i \in s\}$ spans $E$. -/
theorem zero_mem_interior_symmZonotope_iff [FiniteDimensional ℝ E] {ι : Type*} (s : Finset ι)
    (v : ι → E) :
    (0 : E) ∈ interior (symmZonotope s v : Set E) ↔
      Submodule.span ℝ (v '' (s : Set ι)) = ⊤ := by
  let W : Submodule ℝ E := Submodule.span ℝ (v '' (s : Set ι))
  constructor
  · intro h0
    have hsub : (symmZonotope s v : Set E) ⊆ (W : Set E) :=
      coe_symmZonotope_subset_submodule s v fun i hi ↦
        Submodule.subset_span ⟨i, Finset.mem_coe.mpr hi, rfl⟩
    obtain ⟨r, hr_pos, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h0)
    rw [Submodule.eq_top_iff']
    intro x
    by_cases hx : x = 0
    · rw [hx]
      exact W.zero_mem
    · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
      let t : ℝ := r / (2 * ‖x‖)
      have ht_pos : 0 < t := div_pos hr_pos (by positivity)
      have htx_ball : t • x ∈ Metric.ball (0 : E) r := by
        rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg ht_pos.le,
          show r / (2 * ‖x‖) * ‖x‖ = r / 2 by field_simp [hx_pos.ne']]
        exact half_lt_self hr_pos
      have htx_W : t • x ∈ W := hsub (hball htx_ball)
      simpa [smul_smul, inv_mul_cancel₀ ht_pos.ne'] using W.smul_mem t⁻¹ htx_W
  · intro hspan
    rcases subsingleton_or_nontrivial E with hsub | hnt
    · have huniv : (symmZonotope s v : Set E) = univ := by
        obtain ⟨x₀, hx₀⟩ := (symmZonotope s v).nonempty
        exact eq_univ_of_forall fun x ↦ Subsingleton.elim x₀ x ▸ hx₀
      rw [huniv, interior_univ]
      exact mem_univ 0
    · let S : Set (StrongDual ℝ E) := sphere (0 : StrongDual ℝ E) 1
      have hS_cpt : IsCompact S := isCompact_sphere (0 : StrongDual ℝ E) 1
      have hS_ne : S.Nonempty := by
        obtain ⟨x, hx⟩ := exists_ne (0 : E)
        obtain ⟨f, hf_norm, _⟩ := exists_dual_vector ℝ x (norm_ne_zero_iff.mpr hx)
        exact ⟨f, mem_sphere_zero_iff_norm.mpr hf_norm⟩
      have hcont : Continuous (symmZonotope s v).supportFun := by
        have hlip : LipschitzWith
            ⟨sSup ((‖·‖) '' (symmZonotope s v : Set E)),
              (symmZonotope s v).sSup_norm_image_nonneg⟩
            (symmZonotope s v).supportFun :=
          LipschitzWith.of_dist_le_mul fun f g ↦ by
            rw [Real.dist_eq, dist_eq_norm]
            exact (symmZonotope s v).abs_supportFun_sub_le f g
        exact hlip.continuous
      obtain ⟨f₀, hf₀_S, hf₀_min⟩ := hS_cpt.exists_isMinOn hS_ne hcont.continuousOn
      have hf₀_norm : ‖f₀‖ = 1 := mem_sphere_zero_iff_norm.mp hf₀_S
      set m : ℝ := (symmZonotope s v).supportFun f₀
      have hm_pos : 0 < m := by
        have hm_nonneg : 0 ≤ m := by
          rw [show m = ∑ i ∈ s, |f₀ (v i)| from supportFun_symmZonotope s v f₀]
          exact Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
        rcases hm_nonneg.eq_or_lt with hm0 | hm_pos
        · exfalso
          have hsum0 : ∑ i ∈ s, |f₀ (v i)| = 0 := by
            simpa [m, supportFun_symmZonotope] using hm0.symm
          have hall0 : ∀ i ∈ s, f₀ (v i) = 0 := fun i hi ↦
            abs_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ abs_nonneg _).mp hsum0 i hi)
          have hker : Submodule.span ℝ (v '' (s : Set ι)) ≤ LinearMap.ker f₀.toLinearMap := by
            refine Submodule.span_le.mpr ?_
            rintro _ ⟨i, hi, rfl⟩
            exact hall0 i (Finset.mem_coe.mp hi)
          rw [hspan, top_le_iff] at hker
          have hf₀_zero : f₀ = 0 := by
            ext x
            exact LinearMap.mem_ker.mp (hker ▸ Submodule.mem_top)
          rw [hf₀_zero, norm_zero] at hf₀_norm
          exact zero_ne_one hf₀_norm
        · exact hm_pos
      have hball_le : closedBall (0 : E) _ hm_pos.le ≤ symmZonotope s v := by
        rw [le_iff_forall_supportFun_le]
        intro f
        rw [supportFun_closedBall, map_zero, zero_add]
        by_cases hf : f = 0
        · simp [hf]
        · have hfnorm_pos : 0 < ‖f‖ := norm_pos_iff.mpr hf
          have hunit_S : ‖f‖⁻¹ • f ∈ S := by
            rw [mem_sphere_zero_iff_norm, norm_smul,
              Real.norm_of_nonneg (inv_nonneg.mpr hfnorm_pos.le), inv_mul_cancel₀ hfnorm_pos.ne']
          have hmin_f : m ≤ (symmZonotope s v).supportFun (‖f‖⁻¹ • f) := hf₀_min hunit_S
          rw [(symmZonotope s v).supportFun_smul_of_nonneg f (inv_nonneg.mpr hfnorm_pos.le),
            le_inv_mul_iff₀ hfnorm_pos, mul_comm] at hmin_f
          exact hmin_f
      have hball_nhds : (closedBall (0 : E) _ hm_pos.le : Set E) ∈ 𝓝 (0 : E) := by
        rw [coe_closedBall]
        exact Metric.closedBall_mem_nhds (0 : E) hm_pos
      exact interior_mono hball_le (mem_interior_iff_mem_nhds.mpr hball_nhds)

/-- A convex body $Z \subseteq E$ is a *zonoid* if it lies in the Hausdorff closure of the set of
centrally symmetric zonotopes $\sum_{j = 0}^{N - 1} [-v_j, v_j]$ in `ConvexBody E`. -/
def IsZonoid (Z : ConvexBody E) : Prop :=
  Z ∈ closure {P : ConvexBody E | ∃ (N : ℕ) (v : Fin N → E), P = symmZonotope Finset.univ v}

/-- Definitional unfolding of `ConvexBody.IsZonoid`. -/
theorem isZonoid_def (Z : ConvexBody E) :
    Z.IsZonoid ↔
      Z ∈ closure {P : ConvexBody E | ∃ (N : ℕ) (v : Fin N → E), P = symmZonotope Finset.univ v} :=
  Iff.rfl

/-- Characterization of `ConvexBody.IsZonoid` via Hausdorff closure of centrally symmetric
zonotopes. -/
@[simp, grind =]
theorem isZonoid_iff {Z : ConvexBody E} :
    Z.IsZonoid ↔
      Z ∈ closure {P : ConvexBody E | ∃ (N : ℕ) (v : Fin N → E), P = symmZonotope Finset.univ v} :=
  Iff.rfl

/-- The set of zonoids in `ConvexBody E` is closed with respect to the Hausdorff metric topology. -/
theorem isClosed_setOf_isZonoid :
    IsClosed {Z : ConvexBody E | Z.IsZonoid} :=
  isClosed_closure

/-- Limit stability of zonoids: if `K` eventually consists of zonoids along a nontrivial filter `l`
and converges to `Z` in the Hausdorff metric, then `Z` is a zonoid. -/
theorem IsZonoid.of_tendsto {ι : Type*} {l : Filter ι} [l.NeBot] {K : ι → ConvexBody E}
    {Z : ConvexBody E} (hK : ∀ᶠ i in l, (K i).IsZonoid) (hlim : Tendsto K l (𝓝 Z)) :
    Z.IsZonoid :=
  isClosed_setOf_isZonoid.mem_of_tendsto hlim hK

/-- The zero convex body `{0}` is a zonoid. -/
theorem isZonoid_zero :
    (0 : ConvexBody E).IsZonoid :=
  subset_closure ⟨0, Fin.elim0, by simp [symmZonotope_def]⟩

/-- Every centrally symmetric zonotope `symmZonotope s v` over an arbitrary `Finset` is a zonoid. -/
theorem isZonoid_symmZonotope {ι : Type*} (s : Finset ι) (v : ι → E) :
    (symmZonotope s v).IsZonoid := by
  let e : Fin s.card ≃ s := s.equivFin.symm
  refine subset_closure ⟨s.card, fun j ↦ v (e j), ?_⟩
  rw [symmZonotope_def, symmZonotope_def]
  have h1 : ∑ i ∈ s, originSegment (v i) = ∑ x : s, originSegment (v x.val) :=
    (Finset.sum_coe_sort s fun i ↦ originSegment (v i)).symm
  have h2 : ∑ j : Fin s.card, originSegment (v (e j).val) = ∑ x : s, originSegment (v x.val) :=
    Equiv.sum_comp e fun x : s ↦ originSegment (v x.val)
  exact h1.trans h2.symm

/-- Every origin-symmetric segment `originSegment v` is a zonoid. -/
theorem isZonoid_originSegment (v : E) :
    (originSegment v).IsZonoid := by
  simpa using isZonoid_symmZonotope ({()} : Finset Unit) (fun _ ↦ v)

/-- The Minkowski sum of two zonoids is a zonoid. -/
theorem IsZonoid.add {Z₁ Z₂ : ConvexBody E} (h₁ : Z₁.IsZonoid) (h₂ : Z₂.IsZonoid) :
    (Z₁ + Z₂).IsZonoid := by
  let S₀ : Set (ConvexBody E) :=
    {P : ConvexBody E | ∃ (N : ℕ) (v : Fin N → E), P = symmZonotope Finset.univ v}
  have hmem_prod : (Z₁, Z₂) ∈ closure (S₀ ×ˢ S₀) := by
    rw [closure_prod_eq]
    exact ⟨h₁, h₂⟩
  have himg := image_closure_subset_closure_image continuous_add ⟨(Z₁, Z₂), hmem_prod, rfl⟩
  refine closure_mono ?_ himg
  rintro _ ⟨⟨P₁, P₂⟩, ⟨⟨N₁, v₁, rfl⟩, ⟨N₂, v₂, rfl⟩⟩, rfl⟩
  refine ⟨N₁ + N₂, Fin.append v₁ v₂, ?_⟩
  simp only [symmZonotope_def, Fin.sum_univ_add, Fin.append_left, Fin.append_right]

/-- Nonnegative scalar dilation preserves zonoids: if $Z$ is a zonoid and $c \ge 0$, then
$c \cdot Z$ is a zonoid. -/
theorem IsZonoid.smul_of_nonneg {Z : ConvexBody E} (hZ : Z.IsZonoid) {c : ℝ} (hc : 0 ≤ c) :
    (c • Z).IsZonoid := by
  let S₀ : Set (ConvexBody E) :=
    {P : ConvexBody E | ∃ (N : ℕ) (v : Fin N → E), P = symmZonotope Finset.univ v}
  let c_nn : ℝ≥0 := ⟨c, hc⟩
  have hlip : LipschitzWith c_nn (fun K : ConvexBody E ↦ c • K) :=
    LipschitzWith.of_dist_le_mul fun K L ↦ by
      rw [dist_smul, abs_of_nonneg hc]
      exact le_rfl
  have himg := image_closure_subset_closure_image hlip.continuous ⟨Z, hZ, rfl⟩
  refine closure_mono ?_ himg
  rintro _ ⟨P, ⟨N, v, rfl⟩, rfl⟩
  refine ⟨N, fun j ↦ c • v j, ?_⟩
  simp only [symmZonotope_def, Finset.smul_sum, smul_originSegment]

/-- Pushing convex bodies forward along a continuous linear map $T \colon E \to F$ is
$\|T\|$-Lipschitz in the Hausdorff distance. -/
theorem dist_map_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (T : E →L[ℝ] F)
    (K L : ConvexBody E) :
    dist (K.map T) (L.map T) ≤ ‖T‖ * dist K L := by
  have hdir : ∀ (A B : ConvexBody E) (y : F),
      y ∈ (A.map T : Set F) → ∃ z ∈ (B.map T : Set F), dist y z ≤ ‖T‖ * dist A B := by
    intro A B y hy
    obtain ⟨x, hx, rfl⟩ := mem_map.mp hy
    obtain ⟨x', hx', hxx'⟩ := B.isCompact.exists_infDist_eq_dist B.nonempty x
    refine ⟨T x', mem_map.mpr ⟨x', hx', rfl⟩, ?_⟩
    calc dist (T x) (T x') = ‖T (x - x')‖ := by rw [dist_eq_norm, map_sub]
      _ ≤ ‖T‖ * ‖x - x'‖ := T.le_opNorm (x - x')
      _ = ‖T‖ * infDist x B := by rw [← dist_eq_norm, hxx']
      _ ≤ ‖T‖ * dist A B := mul_le_mul_of_nonneg_left
          (infDist_le_hausdorffDist_of_mem hx hausdorffEDist_ne_top) (norm_nonneg T)
  refine hausdorffDist_le_of_mem_dist (mul_nonneg (norm_nonneg T) dist_nonneg) (hdir K L) ?_
  intro y hy
  rw [dist_comm K L]
  exact hdir L K y hy

/-- Applying a continuous linear map $T \colon E \to F$ sends every zonoid in $E$ to a zonoid in
$F$. -/
theorem IsZonoid.map {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Z : ConvexBody E} (hZ : Z.IsZonoid) (T : E →L[ℝ] F) :
    (Z.map T).IsZonoid := by
  let S₀ : Set (ConvexBody E) :=
    {P : ConvexBody E | ∃ (N : ℕ) (v : Fin N → E), P = symmZonotope Finset.univ v}
  have hlip : LipschitzWith ‖T‖₊ (ConvexBody.map T) :=
    LipschitzWith.of_dist_le_mul fun K L ↦ by
      simpa only [coe_nnNorm] using dist_map_le T K L
  have himg := image_closure_subset_closure_image hlip.continuous ⟨Z, hZ, rfl⟩
  refine closure_mono ?_ himg
  rintro _ ⟨P, ⟨N, v, rfl⟩, rfl⟩
  exact ⟨N, fun j ↦ T (v j), map_symmZonotope T Finset.univ v⟩

/-- Every zonoid is origin-symmetric: $x \in Z \implies -x \in Z$. -/
theorem IsZonoid.neg_mem {Z : ConvexBody E} (hZ : Z.IsZonoid) {x : E} (hx : x ∈ Z) :
    -x ∈ Z := by
  have hcont_neg : Continuous (fun K : ConvexBody E ↦ (-1 : ℝ) • K) :=
    (Isometry.of_dist_eq fun K L ↦ by simp [dist_smul]).continuous
  have hcl : IsClosed {K : ConvexBody E | (-1 : ℝ) • K = K} :=
    isClosed_eq hcont_neg continuous_id
  have hsub : {P : ConvexBody E | ∃ (N : ℕ) (v : Fin N → E), P = symmZonotope Finset.univ v} ⊆
      {K : ConvexBody E | (-1 : ℝ) • K = K} := by
    rintro _ ⟨N, v, rfl⟩
    apply SetLike.ext
    intro y
    change y ∈ (-1 : ℝ) • (symmZonotope Finset.univ v : Set E) ↔ y ∈ symmZonotope Finset.univ v
    constructor
    · rintro ⟨z, hz, rfl⟩
      simpa using neg_mem_symmZonotope hz
    · intro hy
      exact ⟨-y, neg_mem_symmZonotope hy, by simp⟩
  have hfix : (-1 : ℝ) • Z = Z := closure_minimal hsub hcl hZ
  have hmem : (-1 : ℝ) • x ∈ (-1 : ℝ) • (Z : Set E) := smul_mem_smul_set hx
  rw [← coe_smul, hfix] at hmem
  simpa using hmem

/-- Every zonoid contains the origin `0`. -/
theorem IsZonoid.zero_mem {Z : ConvexBody E} (hZ : Z.IsZonoid) :
    (0 : E) ∈ Z :=
  Z.zero_mem_of_symmetric fun _ hx ↦ hZ.neg_mem hx

end NormedSpace

/-! ### Inner-product support functions of segments, zonotopes, and zonoids -/

section InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma innerSupportFun_zero_body (u : E) :
    (0 : ConvexBody E).innerSupportFun u = 0 := by
  rw [innerSupportFun_def, coe_zero, ← Set.singleton_zero, image_singleton, inner_zero_left,
    csSup_singleton]

private lemma innerSupportFun_add_body (K L : ConvexBody E) (u : E) :
    (K + L).innerSupportFun u = K.innerSupportFun u + L.innerSupportFun u := by
  refine le_antisymm ((K + L).innerSupportFun_le_iff.mpr ?_) ?_
  · rintro _ ⟨x, hx, y, hy, rfl⟩
    rw [inner_add_left]
    exact add_le_add (K.inner_le_innerSupportFun u hx) (L.inner_le_innerSupportFun u hy)
  · obtain ⟨x₀, hx₀, hfx₀⟩ := K.exists_mem_inner_eq_innerSupportFun u
    obtain ⟨y₀, hy₀, hfy₀⟩ := L.exists_mem_inner_eq_innerSupportFun u
    calc K.innerSupportFun u + L.innerSupportFun u
        = ⟪x₀ + y₀, u⟫_ℝ := by rw [inner_add_left, hfx₀, hfy₀]
      _ ≤ (K + L).innerSupportFun u := (K + L).inner_le_innerSupportFun u (add_mem_add hx₀ hy₀)

private lemma abs_innerSupportFun_sub_le_dist (K L : ConvexBody E) (u : E) :
    |K.innerSupportFun u - L.innerSupportFun u| ≤ ‖u‖ * dist K L := by
  have hdir : ∀ A B : ConvexBody E, A.innerSupportFun u - B.innerSupportFun u ≤ ‖u‖ * dist A B := by
    intro A B
    rw [sub_le_iff_le_add']
    refine A.innerSupportFun_le_iff.mpr fun x hx ↦ ?_
    obtain ⟨y, hy, hxy⟩ := B.isCompact.exists_infDist_eq_dist B.nonempty x
    have hdist : ‖x - y‖ ≤ dist A B := by
      rw [← dist_eq_norm, ← hxy]
      exact infDist_le_hausdorffDist_of_mem hx hausdorffEDist_ne_top
    rw [show ⟪x, u⟫_ℝ = ⟪y, u⟫_ℝ + ⟪x - y, u⟫_ℝ by rw [inner_sub_left, add_sub_cancel]]
    refine add_le_add (B.inner_le_innerSupportFun u hy) ?_
    calc ⟪x - y, u⟫_ℝ ≤ ‖x - y‖ * ‖u‖ := real_inner_le_norm (x - y) u
      _ ≤ dist A B * ‖u‖ := mul_le_mul_of_nonneg_right hdist (norm_nonneg u)
      _ = ‖u‖ * dist A B := mul_comm _ _
  rw [abs_sub_le_iff]
  exact ⟨hdir K L, by simpa [dist_comm] using hdir L K⟩

private lemma continuous_innerSupportFun_left (u : E) :
    Continuous fun K : ConvexBody E ↦ K.innerSupportFun u := by
  have hlip : LipschitzWith ‖u‖₊ (fun K : ConvexBody E ↦ K.innerSupportFun u) :=
    LipschitzWith.of_dist_le_mul fun K L ↦ by
      rw [Real.dist_eq, coe_nnNorm]
      exact abs_innerSupportFun_sub_le_dist K L u
  exact hlip.continuous

/-- Inner-product support function of an origin-symmetric segment:
$h_{[-v, v]}(u) = |\langle v, u \rangle|$. -/
@[simp, grind =]
theorem innerSupportFun_originSegment (v u : E) :
    (originSegment v).innerSupportFun u = |⟪v, u⟫_ℝ| := by
  refine le_antisymm ((originSegment v).innerSupportFun_le_iff.mpr fun x hx ↦ ?_) ?_
  · obtain ⟨c, ⟨hc1, hc2⟩, rfl⟩ := mem_originSegment_iff_exists.mp hx
    rw [real_inner_smul_left]
    calc c * ⟪v, u⟫_ℝ ≤ |c * ⟪v, u⟫_ℝ| := le_abs_self _
      _ = |c| * |⟪v, u⟫_ℝ| := abs_mul c _
      _ ≤ 1 * |⟪v, u⟫_ℝ| := mul_le_mul_of_nonneg_right (abs_le.mpr ⟨hc1, hc2⟩) (abs_nonneg _)
      _ = |⟪v, u⟫_ℝ| := one_mul _
  · exact abs_le'.mpr
      ⟨(originSegment v).inner_le_innerSupportFun u (right_mem_segment ℝ (-v) v),
        by simpa using (originSegment v).inner_le_innerSupportFun u (left_mem_segment ℝ (-v) v)⟩

/-- Inner-product support function of a centrally symmetric zonotope:
$h_{\sum_{i \in s} [-v_i, v_i]}(u) = \sum_{i \in s} |\langle v_i, u \rangle|$. -/
@[simp, grind =]
theorem innerSupportFun_symmZonotope {ι : Type*} (s : Finset ι) (v : ι → E) (u : E) :
    (symmZonotope s v).innerSupportFun u = ∑ i ∈ s, |⟪v i, u⟫_ℝ| := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [symmZonotope_empty, innerSupportFun_zero_body, Finset.sum_empty]
  | insert a s ha ih =>
    rw [symmZonotope_def, Finset.sum_insert ha, ← symmZonotope_def, innerSupportFun_add_body,
      innerSupportFun_originSegment, ih, Finset.sum_insert ha]

/-- Evenness of the inner-product support function of a zonoid: $h_Z(-u) = h_Z(u)$. -/
theorem IsZonoid.innerSupportFun_neg {Z : ConvexBody E} (hZ : Z.IsZonoid) (u : E) :
    Z.innerSupportFun (-u) = Z.innerSupportFun u := by
  have hle : ∀ w : E, Z.innerSupportFun (-w) ≤ Z.innerSupportFun w := fun w ↦
    Z.innerSupportFun_le_iff.mpr fun x hx ↦ by
      rw [inner_neg_right, ← inner_neg_left]
      exact Z.inner_le_innerSupportFun w (hZ.neg_mem hx)
  exact le_antisymm (hle u) (by simpa using hle (-u))

/-- Nonnegativity of the inner-product support function of a zonoid: $0 \le h_Z(u)$. -/
theorem IsZonoid.innerSupportFun_nonneg {Z : ConvexBody E} (hZ : Z.IsZonoid) (u : E) :
    0 ≤ Z.innerSupportFun u := by
  simpa using Z.inner_le_innerSupportFun u hZ.zero_mem

/-- **Hlawka's Inequality** for zonoids: for every zonoid $Z \subseteq E$ and all
$u_1, u_2, u_3 \in E$,
$h_Z(u_1 + u_2) + h_Z(u_2 + u_3) + h_Z(u_3 + u_1) \le
  h_Z(u_1) + h_Z(u_2) + h_Z(u_3) + h_Z(u_1 + u_2 + u_3)$. -/
theorem IsZonoid.hlawka_innerSupportFun {Z : ConvexBody E} (hZ : Z.IsZonoid) (u₁ u₂ u₃ : E) :
    Z.innerSupportFun (u₁ + u₂) + Z.innerSupportFun (u₂ + u₃) + Z.innerSupportFun (u₃ + u₁) ≤
      Z.innerSupportFun u₁ + Z.innerSupportFun u₂ + Z.innerSupportFun u₃ +
        Z.innerSupportFun (u₁ + u₂ + u₃) := by
  let H : Set (ConvexBody E) :=
    {K : ConvexBody E |
      K.innerSupportFun (u₁ + u₂) + K.innerSupportFun (u₂ + u₃) + K.innerSupportFun (u₃ + u₁) ≤
        K.innerSupportFun u₁ + K.innerSupportFun u₂ + K.innerSupportFun u₃ +
          K.innerSupportFun (u₁ + u₂ + u₃)}
  have hcl : IsClosed H := isClosed_le
    (((continuous_innerSupportFun_left (u₁ + u₂)).add
      (continuous_innerSupportFun_left (u₂ + u₃))).add
      (continuous_innerSupportFun_left (u₃ + u₁)))
    ((((continuous_innerSupportFun_left u₁).add
      (continuous_innerSupportFun_left u₂)).add
      (continuous_innerSupportFun_left u₃)).add
      (continuous_innerSupportFun_left (u₁ + u₂ + u₃)))
  refine closure_minimal ?_ hcl hZ
  rintro _ ⟨N, v, rfl⟩
  simp only [H, mem_ofPred_eq, innerSupportFun_symmZonotope, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  simpa only [inner_add_right] using abs_add_hlawka ⟪v j, u₁⟫_ℝ ⟪v j, u₂⟫_ℝ ⟪v j, u₃⟫_ℝ

end InnerProductSpace

/-! ### The Euclidean unit cube and non-zonoidality of the 3D cross-polytope -/

section EuclideanWitnesses

private lemma sum_abs_single_one {n : ℕ} (i : Fin n) :
    ∑ j : Fin n, |(EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin n)) j| = 1 := by
  simp [apply_ite abs]

private lemma sum_abs_neg_single_one {n : ℕ} (i : Fin n) :
    ∑ j : Fin n, |(-EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin n)) j| = 1 := by
  simp [apply_ite abs]

private lemma euclidean_eq_sum_single {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    x = ∑ i : Fin n, x i • EuclideanSpace.single i (1 : ℝ) := by
  ext j
  simp [Pi.single_apply]

/-- The $n$-dimensional unit cube $[-1, 1]^n \subseteq \mathbb{R}^n$, defined as the centrally
symmetric zonotope $\sum_{i = 0}^{n - 1} [-e_i, e_i]$ in `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def unitCubeBody (n : ℕ) : ConvexBody (EuclideanSpace ℝ (Fin n)) :=
  symmZonotope Finset.univ (fun i : Fin n ↦ EuclideanSpace.single i (1 : ℝ))

/-- Definitional unfolding of `ConvexBody.unitCubeBody`. -/
theorem unitCubeBody_def (n : ℕ) :
    unitCubeBody n = symmZonotope Finset.univ (fun i : Fin n ↦ EuclideanSpace.single i (1 : ℝ)) :=
  (rfl)

/-- For every dimension $n \in \mathbb{N}$, the unit cube `unitCubeBody n` is a zonoid. -/
theorem isZonoid_unitCubeBody (n : ℕ) :
    (unitCubeBody n).IsZonoid :=
  isZonoid_symmZonotope _ _

/-- The inner-product support function of `unitCubeBody n` is the $\ell_1$ norm
$\sum_{i = 0}^{n - 1} |u_i|$. -/
@[simp, grind =]
theorem innerSupportFun_unitCubeBody (n : ℕ) (u : EuclideanSpace ℝ (Fin n)) :
    (unitCubeBody n).innerSupportFun u = ∑ i : Fin n, |u i| := by
  rw [unitCubeBody_def, innerSupportFun_symmZonotope]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [EuclideanSpace.inner_single_left]

/-- For every $n \in \mathbb{N}$, the origin lies in the interior of `unitCubeBody n`. -/
theorem zero_mem_interior_unitCubeBody (n : ℕ) :
    (0 : EuclideanSpace ℝ (Fin n)) ∈
      interior (unitCubeBody n : Set (EuclideanSpace ℝ (Fin n))) := by
  rw [unitCubeBody_def, zero_mem_interior_symmZonotope_iff, Submodule.eq_top_iff']
  intro x
  rw [euclidean_eq_sum_single x]
  exact Submodule.sum_mem _ fun i _ ↦
    Submodule.smul_mem _ (x i)
      (Submodule.subset_span ⟨i, Finset.mem_coe.mpr (Finset.mem_univ i), rfl⟩)

/-- Coordinatewise characterization of membership in `unitCubeBody n`:
$x \in [-1, 1]^n \iff \forall i,\; |x_i| \le 1$. -/
@[simp, grind =]
theorem mem_unitCubeBody {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ unitCubeBody n ↔ ∀ i : Fin n, |x i| ≤ 1 := by
  constructor
  · intro hx i
    have h1 := (unitCubeBody n).inner_le_innerSupportFun (EuclideanSpace.single i (1 : ℝ)) hx
    have h2 := (unitCubeBody n).inner_le_innerSupportFun (-EuclideanSpace.single i (1 : ℝ)) hx
    rw [innerSupportFun_unitCubeBody, sum_abs_single_one, real_inner_comm,
      EuclideanSpace.inner_single_left] at h1
    rw [innerSupportFun_unitCubeBody, sum_abs_neg_single_one, inner_neg_right, real_inner_comm,
      EuclideanSpace.inner_single_left] at h2
    have h1' : x i ≤ 1 := by simpa using h1
    have h2' : -x i ≤ 1 := by simpa using h2
    exact abs_le.mpr ⟨by linarith, h1'⟩
  · intro hx
    have hsum_mem : ∀ s : Finset (Fin n),
        (∑ i ∈ s, x i • EuclideanSpace.single i (1 : ℝ)) ∈
          symmZonotope s (fun i : Fin n ↦ EuclideanSpace.single i (1 : ℝ)) := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        rw [Finset.sum_empty, symmZonotope_empty]
        exact Set.zero_mem_zero
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, symmZonotope_def, Finset.sum_insert ha, ← symmZonotope_def]
        exact add_mem_add (mem_originSegment_iff_exists.mpr ⟨x a, abs_le.mp (hx a), rfl⟩) ih
    rw [euclidean_eq_sum_single x, unitCubeBody_def]
    exact hsum_mem Finset.univ

/-- The $n$-dimensional cross-polytope ($\ell_1^n$ closed unit ball), defined as the polar body
`(unitCubeBody n)°` in `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def euclideanCrossPolytope (n : ℕ) : ConvexBody (EuclideanSpace ℝ (Fin n)) :=
  (unitCubeBody n).polarBody (zero_mem_interior_unitCubeBody n)

/-- Definitional unfolding of `ConvexBody.euclideanCrossPolytope`. -/
theorem euclideanCrossPolytope_def (n : ℕ) :
    euclideanCrossPolytope n = (unitCubeBody n).polarBody (zero_mem_interior_unitCubeBody n) :=
  (rfl)

/-- Membership criterion for `ConvexBody.euclideanCrossPolytope`:
$y \in C_n \iff \sum_{i = 0}^{n - 1} |y_i| \le 1$. -/
@[simp, grind =]
theorem mem_euclideanCrossPolytope {n : ℕ} {y : EuclideanSpace ℝ (Fin n)} :
    y ∈ euclideanCrossPolytope n ↔ ∑ i : Fin n, |y i| ≤ 1 := by
  rw [euclideanCrossPolytope_def, mem_polarBody, ← (unitCubeBody n).innerSupportFun_le_iff,
    innerSupportFun_unitCubeBody]

/-- For every $n \in \mathbb{N}$, the origin lies in the interior of `euclideanCrossPolytope n`. -/
theorem zero_mem_interior_euclideanCrossPolytope (n : ℕ) :
    (0 : EuclideanSpace ℝ (Fin n)) ∈
      interior (euclideanCrossPolytope n : Set (EuclideanSpace ℝ (Fin n))) :=
  (unitCubeBody n).zero_mem_interior_polarBody (zero_mem_interior_unitCubeBody n)

/-- In positive dimension $n + 1$, the inner-product support function of
`euclideanCrossPolytope (n + 1)` equals the $\ell_\infty$ norm $\max_i |u_i|$. -/
theorem innerSupportFun_euclideanCrossPolytope_succ (n : ℕ)
    (u : EuclideanSpace ℝ (Fin (n + 1))) :
    (euclideanCrossPolytope (n + 1)).innerSupportFun u =
      Finset.univ.sup' Finset.univ_nonempty (fun i : Fin (n + 1) ↦ |u i|) := by
  set M : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun i : Fin (n + 1) ↦ |u i|)
  have hM_nonneg : 0 ≤ M :=
    (abs_nonneg (u 0)).trans (Finset.le_sup' (fun i : Fin (n + 1) ↦ |u i|) (Finset.mem_univ 0))
  refine le_antisymm
    ((euclideanCrossPolytope (n + 1)).innerSupportFun_le_iff.mpr fun y hy ↦ ?_) ?_
  · rw [mem_euclideanCrossPolytope] at hy
    calc ⟪y, u⟫_ℝ = ∑ i : Fin (n + 1), u i * y i := rfl
      _ ≤ ∑ i : Fin (n + 1), |u i * y i| := Finset.sum_le_sum fun i _ ↦ le_abs_self _
      _ = ∑ i : Fin (n + 1), |u i| * |y i| :=
          Finset.sum_congr rfl fun i _ ↦ abs_mul (u i) (y i)
      _ ≤ ∑ i : Fin (n + 1), M * |y i| := Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_right
            (Finset.le_sup' (fun j : Fin (n + 1) ↦ |u j|) (Finset.mem_univ i)) (abs_nonneg _)
      _ = M * ∑ i : Fin (n + 1), |y i| := (Finset.mul_sum _ _ _).symm
      _ ≤ M * 1 := mul_le_mul_of_nonneg_left hy hM_nonneg
      _ = M := mul_one M
  · refine Finset.sup'_le Finset.univ_nonempty (fun i : Fin (n + 1) ↦ |u i|) fun i _ ↦ ?_
    have he_pos : EuclideanSpace.single i (1 : ℝ) ∈ euclideanCrossPolytope (n + 1) := by
      rw [mem_euclideanCrossPolytope, sum_abs_single_one]
    have he_neg : -EuclideanSpace.single i (1 : ℝ) ∈ euclideanCrossPolytope (n + 1) := by
      rw [mem_euclideanCrossPolytope, sum_abs_neg_single_one]
    refine abs_le'.mpr ⟨?_, ?_⟩
    · simpa [EuclideanSpace.inner_single_left] using
        (euclideanCrossPolytope (n + 1)).inner_le_innerSupportFun u he_pos
    · simpa [EuclideanSpace.inner_single_left] using
        (euclideanCrossPolytope (n + 1)).inner_le_innerSupportFun u he_neg

/-- Negative witness: in three-dimensional Euclidean space, the cross-polytope
`euclideanCrossPolytope 3` (polar to the zonoid `unitCubeBody 3`) is not a zonoid, refuting closure
of zonoids under polarity via Hlawka's inequality at $(1, 1, -1)$, $(1, -1, 1)$, and
$(-1, 1, 1)$. -/
theorem not_isZonoid_euclideanCrossPolytope_fin_three :
    ¬ (euclideanCrossPolytope 3).IsZonoid := by
  intro hZ
  let u₁ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 1, -1]
  let u₂ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, -1, 1]
  let u₃ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![-1, 1, 1]
  have hhlawka := hZ.hlawka_innerSupportFun u₁ u₂ u₃
  have hub : ∀ w : EuclideanSpace ℝ (Fin 3), (∀ i : Fin 3, |w i| ≤ 1) →
      (euclideanCrossPolytope 3).innerSupportFun w ≤ 1 := by
    intro w hw
    rw [innerSupportFun_euclideanCrossPolytope_succ]
    exact Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ hw i
  have hu₁ : (euclideanCrossPolytope 3).innerSupportFun u₁ ≤ 1 :=
    hub u₁ fun i ↦ by fin_cases i <;> simp [u₁]
  have hu₂ : (euclideanCrossPolytope 3).innerSupportFun u₂ ≤ 1 :=
    hub u₂ fun i ↦ by fin_cases i <;> simp [u₂]
  have hu₃ : (euclideanCrossPolytope 3).innerSupportFun u₃ ≤ 1 :=
    hub u₃ fun i ↦ by fin_cases i <;> simp [u₃]
  have hu₁₂₃ : (euclideanCrossPolytope 3).innerSupportFun (u₁ + u₂ + u₃) ≤ 1 :=
    hub (u₁ + u₂ + u₃) fun i ↦ by fin_cases i <;> norm_num [u₁, u₂, u₃]
  have he₀ : EuclideanSpace.single (0 : Fin 3) (1 : ℝ) ∈ euclideanCrossPolytope 3 := by
    rw [mem_euclideanCrossPolytope, sum_abs_single_one]
  have he₁ : EuclideanSpace.single (1 : Fin 3) (1 : ℝ) ∈ euclideanCrossPolytope 3 := by
    rw [mem_euclideanCrossPolytope, sum_abs_single_one]
  have he₂ : EuclideanSpace.single (2 : Fin 3) (1 : ℝ) ∈ euclideanCrossPolytope 3 := by
    rw [mem_euclideanCrossPolytope, sum_abs_single_one]
  have h₁₂ : 2 ≤ (euclideanCrossPolytope 3).innerSupportFun (u₁ + u₂) := by
    have h := (euclideanCrossPolytope 3).inner_le_innerSupportFun (u₁ + u₂) he₀
    have hval : ⟪EuclideanSpace.single (0 : Fin 3) (1 : ℝ), u₁ + u₂⟫_ℝ = 2 := by
      simp [EuclideanSpace.inner_single_left, u₁, u₂]
      norm_num
    linarith
  have h₂₃ : 2 ≤ (euclideanCrossPolytope 3).innerSupportFun (u₂ + u₃) := by
    have h := (euclideanCrossPolytope 3).inner_le_innerSupportFun (u₂ + u₃) he₂
    have hval : ⟪EuclideanSpace.single (2 : Fin 3) (1 : ℝ), u₂ + u₃⟫_ℝ = 2 := by
      simp [EuclideanSpace.inner_single_left, u₂, u₃]
      norm_num
    linarith
  have h₃₁ : 2 ≤ (euclideanCrossPolytope 3).innerSupportFun (u₃ + u₁) := by
    have h := (euclideanCrossPolytope 3).inner_le_innerSupportFun (u₃ + u₁) he₁
    have hval : ⟪EuclideanSpace.single (1 : Fin 3) (1 : ℝ), u₃ + u₁⟫_ℝ = 2 := by
      simp [EuclideanSpace.inner_single_left, u₃, u₁]
      norm_num
    linarith
  linarith

end EuclideanWitnesses

end ConvexBody

end
