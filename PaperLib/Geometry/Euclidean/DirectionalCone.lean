module

public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Orthogonal Complement Projections, Directional Cones, and Colding's Ball Expansion

Orthogonal projections onto hyperplane complements `(ℝ ∙ u)ᗮ` in arbitrary real inner product
spaces (requiring no completeness hypothesis), closed directional cones and transverse-slope cones,
their Pythagorean norm splitting, convexity, pointedness, and acute-angle equivalence, together
with Colding's boundary-touching ball expansion in proper real normed spaces and inward chordal
cone inclusion in real inner product spaces.

## Main declarations
- `EuclideanGeometry.orthComplProj`: continuous linear orthogonal projection
  `(ℝ ∙ u)ᗮ.starProjection : V →L[ℝ] V` onto `(ℝ ∙ u)ᗮ`.
- `EuclideanGeometry.orthComplProj_apply`,
  `EuclideanGeometry.orthComplProj_apply_of_norm_eq_one`,
  `EuclideanGeometry.inner_orthComplProj_right`,
  `EuclideanGeometry.norm_sq_eq_inner_sq_add_norm_orthComplProj_sq`: explicit formula,
  orthogonality to the axis, and Pythagorean norm-square identity for `orthComplProj`.
- `EuclideanGeometry.directionalCone`: closed directional cone
  `{x : V | ‖x - p‖ * Real.cos θ ≤ ⟪u, x - p⟫_ℝ}` at apex `p` with axis `u` and angle `θ`.
- `EuclideanGeometry.isClosed_directionalCone`, `EuclideanGeometry.convex_directionalCone`,
  `EuclideanGeometry.add_smul_sub_mem_directionalCone`,
  `EuclideanGeometry.directionalCone_inter_neg_eq_singleton`: closedness, convexity on
  `[0, π / 2]`, ray invariance, and pointedness on `[0, π / 2)`.
- `EuclideanGeometry.slopeCone`: transverse-slope cone
  `{x : V | ‖orthComplProj u (x - p)‖ ≤ σ * ⟪u, x - p⟫_ℝ}`.
- `EuclideanGeometry.directionalCone_eq_slopeCone`,
  `EuclideanGeometry.norm_mul_cos_le_inner_iff`,
  `EuclideanGeometry.norm_mul_cos_lt_inner_iff`: directional-to-slope cone identity and
  nonstrict/strict angular-to-transverse-slope bridges for unit `u` and `θ ∈ (0, π / 2)`.
- `EuclideanGeometry.infDist_compl_pos_of_isOpen`,
  `EuclideanGeometry.ball_subset_iff_le_infDist_compl`,
  `EuclideanGeometry.infDist_frontier_eq_infDist_compl`,
  `EuclideanGeometry.exists_mem_frontier_norm_sub_eq_infDist_compl`,
  `EuclideanGeometry.colding_ball_expansion`: Colding's maximal inscribed ball radius, frontier
  distance equality, and boundary contact point in proper real normed spaces.
- `EuclideanGeometry.mem_ball_add_smul_of_mem_directionalCone`,
  `EuclideanGeometry.mem_ball_of_mem_directionalCone`: Colding's chordal cone inclusion into the
  boundary-touching open ball `Metric.ball x₀ ‖x₀ - y₀‖`.
- `EuclideanGeometry.exists_ne_mem_directionalCone_euclideanSpace_fin_two`,
  `EuclideanGeometry.exists_notMem_directionalCone_euclideanSpace_fin_two`,
  `EuclideanGeometry.exists_ne_mem_slopeCone_euclideanSpace_fin_two`,
  `EuclideanGeometry.exists_notMem_slopeCone_euclideanSpace_fin_two`,
  `EuclideanGeometry.exists_colding_chordal_cone_mem_ball_euclideanSpace_fin_two`: positive and
  negative witnesses on `EuclideanSpace ℝ (Fin 2)`.

## References

* Sutanoya Chakraborty, Arijit Ghosh, Soumi Nandi, *A geometric proof of the infinite $(p,
  q)$-theorem for hyperplane piercing*, arXiv:2402.10012 (2024) (source licensed under CC BY
  4.0).
-/

public section

open scoped InnerProductSpace

namespace EuclideanGeometry

section OrthComplProj

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Orthogonal projection onto the orthogonal complement `(ℝ ∙ u)ᗮ` of the line spanned by `u`
in a real inner product space `V`, bundled as a continuous linear map `V →L[ℝ] V`. -/
noncomputable def orthComplProj (u : V) : V →L[ℝ] V :=
  (ℝ ∙ u)ᗮ.starProjection

/-- Definitional unfolding of `orthComplProj` as `(ℝ ∙ u)ᗮ.starProjection`. -/
theorem orthComplProj_def (u : V) : orthComplProj u = (ℝ ∙ u)ᗮ.starProjection := by
  rfl

/-- Explicit vector formula for `orthComplProj u x` on an arbitrary axis vector `u : V`. -/
theorem orthComplProj_apply (u x : V) :
    orthComplProj u x = x - (⟪u, x⟫_ℝ / ‖u‖ ^ 2) • u := by
  rw [orthComplProj_def, Submodule.starProjection_orthogonal_val,
    Submodule.starProjection_singleton ℝ x, RCLike.ofReal_real_eq_id, id_eq]

/-- Projecting orthogonal to the zero vector yields the identity continuous linear map. -/
@[simp, grind =]
theorem orthComplProj_zero : orthComplProj (0 : V) = ContinuousLinearMap.id ℝ V := by
  ext x
  simp [orthComplProj_apply]

/-- Every image vector `orthComplProj u x` lies in `(ℝ ∙ u)ᗮ`. -/
@[simp]
theorem orthComplProj_mem_orthogonal (u x : V) : orthComplProj u x ∈ (ℝ ∙ u)ᗮ :=
  (ℝ ∙ u)ᗮ.starProjection_apply_mem x

/-- The orthogonal complement projection `orthComplProj u` is idempotent in `V →L[ℝ] V`. -/
theorem orthComplProj_idem (u : V) : IsIdempotentElem (orthComplProj u) :=
  (ℝ ∙ u)ᗮ.isIdempotentElem_starProjection

/-- Composition of `orthComplProj u` with itself equals `orthComplProj u`. -/
@[simp, grind =]
theorem orthComplProj_comp_self (u : V) :
    (orthComplProj u).comp (orthComplProj u) = orthComplProj u :=
  orthComplProj_idem u

/-- Applying `orthComplProj u` twice to any vector `x` equals applying it once. -/
@[simp, grind =]
theorem orthComplProj_orthComplProj (u x : V) :
    orthComplProj u (orthComplProj u x) = orthComplProj u x :=
  DFunLike.congr_fun (orthComplProj_idem u) x

/-- The axis vector `u` lies in the kernel of `orthComplProj u`. -/
@[simp, grind =]
theorem orthComplProj_self (u : V) : orthComplProj u u = 0 :=
  Submodule.starProjection_orthogonalComplement_singleton_eq_zero u

/-- Scalar multiples of the axis vector `u` lie in the kernel of `orthComplProj u`. -/
@[grind =]
theorem orthComplProj_smul_self (u : V) (c : ℝ) : orthComplProj u (c • u) = 0 := by
  simp

/-- Reversing the axis direction leaves `orthComplProj` unchanged. -/
@[simp, grind =]
theorem orthComplProj_neg (u : V) : orthComplProj (-u) = orthComplProj u := by
  ext x
  simp only [orthComplProj_apply, inner_neg_left, norm_neg, neg_div, neg_smul, sub_neg_eq_add]
  rw [smul_neg, ← sub_eq_add_neg]

/-- Rescaling the axis vector by a nonzero real scalar leaves `orthComplProj` unchanged. -/
theorem orthComplProj_smul_left {c : ℝ} (hc : c ≠ 0) (u : V) :
    orthComplProj (c • u) = orthComplProj u := by
  ext x
  rw [orthComplProj_apply, orthComplProj_apply, real_inner_smul_left, norm_smul, Real.norm_eq_abs,
    mul_pow, sq_abs, smul_smul]
  congr 2
  have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc
  calc
    c * ⟪u, x⟫_ℝ / (c ^ 2 * ‖u‖ ^ 2) * c
        = (c ^ 2 * ⟪u, x⟫_ℝ) / (c ^ 2 * ‖u‖ ^ 2) := by ring
    _ = ⟪u, x⟫_ℝ / ‖u‖ ^ 2 := mul_div_mul_left _ _ hc2

/-- For a unit vector `u` (`‖u‖ = 1`), `orthComplProj u x = x - ⟪u, x⟫_ℝ • u`. -/
theorem orthComplProj_apply_of_norm_eq_one {u : V} (hu : ‖u‖ = 1) (x : V) :
    orthComplProj u x = x - ⟪u, x⟫_ℝ • u := by
  rw [orthComplProj_apply, hu, one_pow, div_one]

/-- Orthogonal decomposition of `x : V` along a unit vector `u` and `(ℝ ∙ u)ᗮ`. -/
theorem inner_smul_add_orthComplProj_of_norm_eq_one {u : V} (hu : ‖u‖ = 1) (x : V) :
    ⟪u, x⟫_ℝ • u + orthComplProj u x = x := by
  rw [orthComplProj_apply_of_norm_eq_one hu, add_sub_cancel]

/-- For every `u, x : V`, `orthComplProj u x` is orthogonal to `u` on the right. -/
@[simp, grind =]
theorem inner_orthComplProj_right (u x : V) : ⟪u, orthComplProj u x⟫_ℝ = 0 :=
  Submodule.mem_orthogonal_singleton_iff_inner_right.mp (orthComplProj_mem_orthogonal u x)

/-- For every `u, x : V`, `orthComplProj u x` is orthogonal to `u` on the left. -/
@[simp, grind =]
theorem inner_orthComplProj_left (u x : V) : ⟪orthComplProj u x, u⟫_ℝ = 0 :=
  Submodule.mem_orthogonal_singleton_iff_inner_left.mp (orthComplProj_mem_orthogonal u x)

/-- The orthogonal complement projection `orthComplProj u` is self-adjoint with respect to the
real inner product. -/
theorem inner_orthComplProj_eq (u x y : V) :
    ⟪orthComplProj u x, y⟫_ℝ = ⟪x, orthComplProj u y⟫_ℝ :=
  (ℝ ∙ u)ᗮ.inner_starProjection_left_eq_right x y

/-- A vector `x` is fixed by `orthComplProj u` if and only if `x` is orthogonal to `u`. -/
theorem orthComplProj_eq_self_iff (u x : V) : orthComplProj u x = x ↔ ⟪u, x⟫_ℝ = 0 := by
  rw [orthComplProj_def, Submodule.starProjection_eq_self_iff,
    Submodule.mem_orthogonal_singleton_iff_inner_right]

/-- A vector `x` lies in the kernel of `orthComplProj u` if and only if `x ∈ ℝ ∙ u`. -/
theorem orthComplProj_eq_zero_iff (u x : V) : orthComplProj u x = 0 ↔ x ∈ ℝ ∙ u := by
  rw [orthComplProj_def, Submodule.starProjection_orthogonal_val, sub_eq_zero, eq_comm,
    Submodule.starProjection_eq_self_iff]

/-- Pointwise norm contraction for `orthComplProj u`. -/
theorem norm_orthComplProj_apply_le (u x : V) : ‖orthComplProj u x‖ ≤ ‖x‖ :=
  (ℝ ∙ u)ᗮ.norm_starProjection_apply_le x

/-- Operator norm bound `‖orthComplProj u‖ ≤ 1`. -/
theorem opNorm_orthComplProj_le (u : V) : ‖orthComplProj u‖ ≤ 1 :=
  (ℝ ∙ u)ᗮ.starProjection_norm_le

/-- Pythagorean identity for `orthComplProj u` along a unit vector `u` (`‖u‖ = 1`):
`‖x‖ ^ 2 = ⟪u, x⟫_ℝ ^ 2 + ‖orthComplProj u x‖ ^ 2`. -/
theorem norm_sq_eq_inner_sq_add_norm_orthComplProj_sq {u : V} (hu : ‖u‖ = 1) (x : V) :
    ‖x‖ ^ 2 = ⟪u, x⟫_ℝ ^ 2 + ‖orthComplProj u x‖ ^ 2 := by
  rw [Submodule.norm_sq_eq_add_norm_sq_starProjection x (ℝ ∙ u), ← orthComplProj_def,
    Submodule.starProjection_unit_singleton ℝ hu x, norm_smul, Real.norm_eq_abs, hu, mul_one,
    sq_abs]

/-- Unconditional scale-homogeneous Pythagorean identity valid for all `u, x : V` (including
`u = 0`). -/
theorem norm_sq_mul_norm_sq_eq_inner_sq_add_norm_orthComplProj_sq (u x : V) :
    ‖u‖ ^ 2 * ‖x‖ ^ 2 = ⟪u, x⟫_ℝ ^ 2 + ‖u‖ ^ 2 * ‖orthComplProj u x‖ ^ 2 := by
  by_cases hu : u = 0
  · simp [hu]
  · have hnorm : 0 < ‖u‖ := norm_pos_iff.mpr hu
    have hunit : ‖‖u‖⁻¹ • u‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnorm.le), inv_mul_cancel₀ hnorm.ne']
    have hpyth := norm_sq_eq_inner_sq_add_norm_orthComplProj_sq hunit x
    rw [orthComplProj_smul_left (inv_ne_zero hnorm.ne') u, real_inner_smul_left] at hpyth
    have hne2 : ‖u‖ ^ 2 ≠ 0 := pow_ne_zero 2 hnorm.ne'
    calc
      ‖u‖ ^ 2 * ‖x‖ ^ 2
          = ‖u‖ ^ 2 * ((‖u‖⁻¹ * ⟪u, x⟫_ℝ) ^ 2 + ‖orthComplProj u x‖ ^ 2) := by
            rw [hpyth]
      _ = (‖u‖ ^ 2 * (‖u‖⁻¹) ^ 2) * ⟪u, x⟫_ℝ ^ 2 +
            ‖u‖ ^ 2 * ‖orthComplProj u x‖ ^ 2 := by ring
      _ = ⟪u, x⟫_ℝ ^ 2 + ‖u‖ ^ 2 * ‖orthComplProj u x‖ ^ 2 := by
        rw [inv_pow, mul_inv_cancel₀ hne2, one_mul]

end OrthComplProj

section DirectionalAndSlopeCones

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The closed directional cone at apex `p` with axis vector `u` and half-angle parameter `θ` in
a real inner product space `V`: `{x : V | ‖x - p‖ * Real.cos θ ≤ ⟪u, x - p⟫_ℝ}`. -/
def directionalCone (p u : V) (θ : ℝ) : Set V :=
  {x : V | ‖x - p‖ * Real.cos θ ≤ ⟪u, x - p⟫_ℝ}

/-- Definitional set-builder unfolding of `EuclideanGeometry.directionalCone`. -/
theorem directionalCone_def (p u : V) (θ : ℝ) :
    directionalCone p u θ = {x : V | ‖x - p‖ * Real.cos θ ≤ ⟪u, x - p⟫_ℝ} := by
  rfl

/-- Membership characterization of `EuclideanGeometry.directionalCone`. -/
@[simp, grind =]
theorem mem_directionalCone_iff {p u : V} {θ : ℝ} {x : V} :
    x ∈ directionalCone p u θ ↔ ‖x - p‖ * Real.cos θ ≤ ⟪u, x - p⟫_ℝ := by
  rfl

/-- Every directional cone contains its apex `p`. -/
@[grind .]
theorem self_mem_directionalCone (p u : V) (θ : ℝ) : p ∈ directionalCone p u θ := by
  simp

/-- Simultaneous left-translation invariance of `directionalCone`. -/
@[grind =]
theorem add_mem_directionalCone_add_left_iff (v p u : V) (θ : ℝ) (x : V) :
    v + x ∈ directionalCone (v + p) u θ ↔ x ∈ directionalCone p u θ := by
  simp [add_sub_add_left_eq_sub]

/-- Simultaneous right-translation invariance of `directionalCone`. -/
@[grind =]
theorem add_mem_directionalCone_add_right_iff (p v u : V) (θ : ℝ) (x : V) :
    x + v ∈ directionalCone (p + v) u θ ↔ x ∈ directionalCone p u θ := by
  simp [add_sub_add_right_eq_sub]

/-- Apex-centering reduction for membership in `directionalCone p u θ`. -/
@[grind =]
theorem add_mem_directionalCone_iff (p u : V) (θ : ℝ) (v : V) :
    p + v ∈ directionalCone p u θ ↔ v ∈ directionalCone 0 u θ := by
  simp

/-- Preimage translation covariance of `directionalCone` under `(v + ·)`. -/
@[simp, grind =]
theorem preimage_add_left_directionalCone (v p u : V) (θ : ℝ) :
    (v + ·) ⁻¹' directionalCone p u θ = directionalCone (p - v) u θ := by
  ext x
  simp only [Set.mem_preimage, mem_directionalCone_iff]
  have hsub : v + x - p = x - (p - v) := by abel
  rw [hsub]

/-- Image translation covariance of `directionalCone` under `(v + ·)`. -/
@[grind =]
theorem image_add_left_directionalCone (v p u : V) (θ : ℝ) :
    (v + ·) '' directionalCone p u θ = directionalCone (v + p) u θ := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (add_mem_directionalCone_add_left_iff v p u θ x).mpr hx
  · intro hy
    exact ⟨y - v, (add_mem_directionalCone_add_left_iff v p u θ (y - v)).mp
      (by rwa [add_sub_cancel]), add_sub_cancel v y⟩

/-- Nonnegative ray dilation about the apex `p` preserves `directionalCone p u θ`. -/
theorem add_smul_sub_mem_directionalCone {p u x : V} {θ t : ℝ}
    (hx : x ∈ directionalCone p u θ) (ht : 0 ≤ t) :
    p + t • (x - p) ∈ directionalCone p u θ := by
  rw [mem_directionalCone_iff] at hx ⊢
  rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht, mul_assoc, real_inner_smul_right]
  exact mul_le_mul_of_nonneg_left hx ht

/-- Along a unit axis `u` (`‖u‖ = 1`), every forward axial point `p + t • u` (`t ≥ 0`) belongs
to `directionalCone p u θ`. -/
theorem add_smul_self_mem_directionalCone {u : V} (hu : ‖u‖ = 1) (p : V) (θ : ℝ) {t : ℝ}
    (ht : 0 ≤ t) : p + t • u ∈ directionalCone p u θ := by
  rw [mem_directionalCone_iff, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht, hu, mul_one,
    real_inner_smul_right, real_inner_self_eq_norm_sq, hu, one_pow, mul_one]
  exact mul_le_of_le_one_right ht (Real.cos_le_one θ)

/-- Decreasing `Real.cos θ` enlarges `directionalCone p u θ`. -/
theorem directionalCone_subset_of_cos_le {p u : V} {θ₁ θ₂ : ℝ}
    (hcos : Real.cos θ₂ ≤ Real.cos θ₁) :
    directionalCone p u θ₁ ⊆ directionalCone p u θ₂ := by
  intro x hx
  rw [mem_directionalCone_iff] at hx ⊢
  exact (mul_le_mul_of_nonneg_left hcos (norm_nonneg _)).trans hx

/-- On `[0, π]`, `directionalCone p u` is monotone with respect to the half-angle parameter. -/
theorem monotoneOn_directionalCone (p u : V) :
    MonotoneOn (directionalCone p u) (Set.Icc 0 Real.pi) :=
  fun _ hθ₁ _ hθ₂ hle ↦
    directionalCone_subset_of_cos_le (Real.antitoneOn_cos hθ₁ hθ₂ hle)

/-- Explicit inclusion monotonicity of `directionalCone p u` on `Set.Icc 0 Real.pi`. -/
theorem directionalCone_subset_directionalCone {p u : V} {θ₁ θ₂ : ℝ}
    (hθ₁ : θ₁ ∈ Set.Icc 0 Real.pi) (hθ₂ : θ₂ ∈ Set.Icc 0 Real.pi)
    (hle : θ₁ ≤ θ₂) :
    directionalCone p u θ₁ ⊆ directionalCone p u θ₂ :=
  monotoneOn_directionalCone p u hθ₁ hθ₂ hle

/-- Every closed directional cone `directionalCone p u θ` is topologically closed. -/
theorem isClosed_directionalCone (p u : V) (θ : ℝ) : IsClosed (directionalCone p u θ) :=
  isClosed_le (by fun_prop) (by fun_prop)

/-- Whenever `0 ≤ Real.cos θ`, `directionalCone p u θ` is convex over `ℝ`. -/
theorem convex_directionalCone_of_cos_nonneg (p u : V) {θ : ℝ} (hcos : 0 ≤ Real.cos θ) :
    Convex ℝ (directionalCone p u θ) := by
  intro x hx y hy a b ha hb hab
  rw [mem_directionalCone_iff] at hx hy ⊢
  have hsub : a • x + b • y - p = a • (x - p) + b • (y - p) := by
    calc
      a • x + b • y - p = a • x + b • y - (a + b) • p := by rw [hab, one_smul]
      _ = a • (x - p) + b • (y - p) := by
        rw [add_smul, smul_sub, smul_sub]
        abel
  rw [hsub, inner_add_right, real_inner_smul_right, real_inner_smul_right]
  calc
    ‖a • (x - p) + b • (y - p)‖ * Real.cos θ
        ≤ (‖a • (x - p)‖ + ‖b • (y - p)‖) * Real.cos θ :=
      mul_le_mul_of_nonneg_right (norm_add_le _ _) hcos
    _ = a * (‖x - p‖ * Real.cos θ) + b * (‖y - p‖ * Real.cos θ) := by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
      ring
    _ ≤ a * ⟪u, x - p⟫_ℝ + b * ⟪u, y - p⟫_ℝ :=
      add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)

/-- For `θ ∈ [0, π / 2]`, the closed directional cone `directionalCone p u θ` is convex. -/
theorem convex_directionalCone (p u : V) {θ : ℝ} (hθ : θ ∈ Set.Icc 0 (Real.pi / 2)) :
    Convex ℝ (directionalCone p u θ) :=
  convex_directionalCone_of_cos_nonneg p u <|
    Real.cos_nonneg_of_mem_Icc
      (Set.Icc_subset_Icc_left (neg_nonpos.mpr (div_nonneg Real.pi_pos.le zero_le_two)) hθ)

/-- Whenever `0 < Real.cos θ`, opposing directional cones `directionalCone p u θ` and
`directionalCone p (-u) θ` intersect solely at their common apex `{p}`. -/
theorem directionalCone_inter_neg_eq_singleton_of_cos_pos (p u : V) {θ : ℝ}
    (hcos : 0 < Real.cos θ) :
    directionalCone p u θ ∩ directionalCone p (-u) θ = {p} := by
  ext x
  simp only [Set.mem_inter_iff, mem_directionalCone_iff, inner_neg_left, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hx₁, hx₂⟩
    have hprod : ‖x - p‖ * Real.cos θ ≤ 0 := by linarith
    have hnorm : ‖x - p‖ ≤ 0 := nonpos_of_mul_nonpos_left hprod hcos
    exact sub_eq_zero.mp (norm_le_zero_iff.mp hnorm)
  · rintro rfl
    simp

/-- Pointedness on `[0, π / 2)`: opposing directional cones intersect only at `{p}`. -/
theorem directionalCone_inter_neg_eq_singleton (p u : V) {θ : ℝ}
    (hθ : θ ∈ Set.Ico 0 (Real.pi / 2)) :
    directionalCone p u θ ∩ directionalCone p (-u) θ = {p} :=
  directionalCone_inter_neg_eq_singleton_of_cos_pos p u <|
    Real.cos_pos_of_mem_Ioo
      ⟨lt_of_lt_of_le (neg_neg_of_pos (half_pos Real.pi_pos)) hθ.1, hθ.2⟩

/-- The transverse-slope cone at apex `p` with axis vector `u` and slope parameter `σ` in a real
inner product space `V`: `{x : V | ‖orthComplProj u (x - p)‖ ≤ σ * ⟪u, x - p⟫_ℝ}`. -/
def slopeCone (p u : V) (σ : ℝ) : Set V :=
  {x : V | ‖orthComplProj u (x - p)‖ ≤ σ * ⟪u, x - p⟫_ℝ}

/-- Definitional set-builder unfolding of `EuclideanGeometry.slopeCone`. -/
theorem slopeCone_def (p u : V) (σ : ℝ) :
    slopeCone p u σ = {x : V | ‖orthComplProj u (x - p)‖ ≤ σ * ⟪u, x - p⟫_ℝ} := by
  rfl

/-- Membership characterization of `EuclideanGeometry.slopeCone`. -/
@[simp, grind =]
theorem mem_slopeCone_iff {p u : V} {σ : ℝ} {x : V} :
    x ∈ slopeCone p u σ ↔ ‖orthComplProj u (x - p)‖ ≤ σ * ⟪u, x - p⟫_ℝ := by
  rfl

/-- Every transverse-slope cone contains its apex `p`. -/
@[grind .]
theorem self_mem_slopeCone (p u : V) (σ : ℝ) : p ∈ slopeCone p u σ := by
  simp

/-- Simultaneous left-translation invariance of `slopeCone`. -/
@[grind =]
theorem add_mem_slopeCone_add_left_iff (v p u : V) (σ : ℝ) (x : V) :
    v + x ∈ slopeCone (v + p) u σ ↔ x ∈ slopeCone p u σ := by
  simp [add_sub_add_left_eq_sub]

/-- Simultaneous right-translation invariance of `slopeCone`. -/
@[grind =]
theorem add_mem_slopeCone_add_right_iff (p v u : V) (σ : ℝ) (x : V) :
    x + v ∈ slopeCone (p + v) u σ ↔ x ∈ slopeCone p u σ := by
  simp [add_sub_add_right_eq_sub]

/-- Apex-centering reduction for membership in `slopeCone p u σ`. -/
@[grind =]
theorem add_mem_slopeCone_iff (p u : V) (σ : ℝ) (v : V) :
    p + v ∈ slopeCone p u σ ↔ v ∈ slopeCone 0 u σ := by
  simp

/-- Preimage translation covariance of `slopeCone` under `(v + ·)`. -/
@[simp, grind =]
theorem preimage_add_left_slopeCone (v p u : V) (σ : ℝ) :
    (v + ·) ⁻¹' slopeCone p u σ = slopeCone (p - v) u σ := by
  ext x
  simp only [Set.mem_preimage, mem_slopeCone_iff]
  have hsub : v + x - p = x - (p - v) := by abel
  rw [hsub]

/-- Image translation covariance of `slopeCone` under `(v + ·)`. -/
@[grind =]
theorem image_add_left_slopeCone (v p u : V) (σ : ℝ) :
    (v + ·) '' slopeCone p u σ = slopeCone (v + p) u σ := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (add_mem_slopeCone_add_left_iff v p u σ x).mpr hx
  · intro hy
    exact ⟨y - v, (add_mem_slopeCone_add_left_iff v p u σ (y - v)).mp
      (by rwa [add_sub_cancel]), add_sub_cancel v y⟩

/-- Every transverse-slope cone `slopeCone p u σ` is topologically closed. -/
theorem isClosed_slopeCone (p u : V) (σ : ℝ) : IsClosed (slopeCone p u σ) :=
  isClosed_le (by fun_prop) (by fun_prop)

/-- Nonnegative ray dilation about the apex `p` preserves `slopeCone p u σ`. -/
theorem add_smul_sub_mem_slopeCone {p u x : V} {σ t : ℝ}
    (hx : x ∈ slopeCone p u σ) (ht : 0 ≤ t) :
    p + t • (x - p) ∈ slopeCone p u σ := by
  rw [mem_slopeCone_iff] at hx ⊢
  rw [add_sub_cancel_left, map_smul, norm_smul, Real.norm_of_nonneg ht, real_inner_smul_right,
    mul_left_comm σ t]
  exact mul_le_mul_of_nonneg_left hx ht

/-- Every transverse-slope cone `slopeCone p u σ` is convex over `ℝ`. -/
theorem convex_slopeCone (p u : V) (σ : ℝ) : Convex ℝ (slopeCone p u σ) := by
  intro x hx y hy a b ha hb hab
  rw [mem_slopeCone_iff] at hx hy ⊢
  have hsub : a • x + b • y - p = a • (x - p) + b • (y - p) := by
    calc
      a • x + b • y - p = a • x + b • y - (a + b) • p := by rw [hab, one_smul]
      _ = a • (x - p) + b • (y - p) := by
        rw [add_smul, smul_sub, smul_sub]
        abel
  rw [hsub, map_add, map_smul, map_smul, inner_add_right, real_inner_smul_right,
    real_inner_smul_right]
  calc
    ‖a • orthComplProj u (x - p) + b • orthComplProj u (y - p)‖
        ≤ ‖a • orthComplProj u (x - p)‖ +
            ‖b • orthComplProj u (y - p)‖ := norm_add_le _ _
    _ = a * ‖orthComplProj u (x - p)‖ + b * ‖orthComplProj u (y - p)‖ := by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    _ ≤ a * (σ * ⟪u, x - p⟫_ℝ) + b * (σ * ⟪u, y - p⟫_ℝ) :=
      add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
    _ = σ * (a * ⟪u, x - p⟫_ℝ + b * ⟪u, y - p⟫_ℝ) := by ring

/-- Increasing a strictly positive slope parameter enlarges `slopeCone`. -/
theorem slopeCone_subset_slopeCone {p u : V} {σ₁ σ₂ : ℝ}
    (hσ₁ : 0 < σ₁) (hle : σ₁ ≤ σ₂) :
    slopeCone p u σ₁ ⊆ slopeCone p u σ₂ := by
  intro x hx
  rw [mem_slopeCone_iff] at hx ⊢
  have hinner : 0 ≤ ⟪u, x - p⟫_ℝ :=
    nonneg_of_mul_nonneg_right ((norm_nonneg _).trans hx) hσ₁
  exact hx.trans (mul_le_mul_of_nonneg_right hle hinner)

private lemma inner_sq_sub_norm_mul_cos_sq {u : V} (hu : ‖u‖ = 1) {θ : ℝ}
    (hcos : Real.cos θ ≠ 0) (v : V) :
    ⟪u, v⟫_ℝ ^ 2 - (‖v‖ * Real.cos θ) ^ 2 =
      Real.cos θ ^ 2 * ((Real.tan θ * ⟪u, v⟫_ℝ) ^ 2 - ‖orthComplProj u v‖ ^ 2) := by
  have hpyth := norm_sq_eq_inner_sq_add_norm_orthComplProj_sq hu v
  have htrig := Real.cos_sq_add_sin_sq θ
  have htan : Real.tan θ * Real.cos θ = Real.sin θ := by
    rw [Real.tan_eq_sin_div_cos, div_mul_cancel₀ _ hcos]
  calc
    ⟪u, v⟫_ℝ ^ 2 - (‖v‖ * Real.cos θ) ^ 2
        = ⟪u, v⟫_ℝ ^ 2 - ‖v‖ ^ 2 * Real.cos θ ^ 2 := by ring
    _ = ⟪u, v⟫_ℝ ^ 2 -
          (⟪u, v⟫_ℝ ^ 2 + ‖orthComplProj u v‖ ^ 2) * Real.cos θ ^ 2 := by
      rw [hpyth]
    _ = ⟪u, v⟫_ℝ ^ 2 * (1 - Real.cos θ ^ 2) -
          ‖orthComplProj u v‖ ^ 2 * Real.cos θ ^ 2 := by
      ring
    _ = ⟪u, v⟫_ℝ ^ 2 * Real.sin θ ^ 2 - ‖orthComplProj u v‖ ^ 2 * Real.cos θ ^ 2 := by
      have hsin : 1 - Real.cos θ ^ 2 = Real.sin θ ^ 2 := by linarith [htrig]
      rw [hsin]
    _ = ⟪u, v⟫_ℝ ^ 2 * (Real.tan θ * Real.cos θ) ^ 2 -
          ‖orthComplProj u v‖ ^ 2 * Real.cos θ ^ 2 := by rw [htan]
    _ = Real.cos θ ^ 2 *
          ((Real.tan θ * ⟪u, v⟫_ℝ) ^ 2 - ‖orthComplProj u v‖ ^ 2) := by ring

/-- For a unit vector `u` (`‖u‖ = 1`) and acute half-angle `θ ∈ (0, π / 2)`, the nonstrict
directional inequality `‖v‖ * Real.cos θ ≤ ⟪u, v⟫_ℝ` is equivalent to
`‖orthComplProj u v‖ ≤ Real.tan θ * ⟪u, v⟫_ℝ`. -/
theorem norm_mul_cos_le_inner_iff {u : V} (hu : ‖u‖ = 1) {θ : ℝ}
    (hθ : θ ∈ Set.Ioo 0 (Real.pi / 2)) (v : V) :
    ‖v‖ * Real.cos θ ≤ ⟪u, v⟫_ℝ ↔
      ‖orthComplProj u v‖ ≤ Real.tan θ * ⟪u, v⟫_ℝ := by
  have hcos : 0 < Real.cos θ :=
    Real.cos_pos_of_mem_Ioo ⟨lt_trans (neg_neg_of_pos (half_pos Real.pi_pos)) hθ.1, hθ.2⟩
  have htan : 0 < Real.tan θ := Real.tan_pos_of_pos_of_lt_pi_div_two hθ.1 hθ.2
  have hid := inner_sq_sub_norm_mul_cos_sq hu hcos.ne' v
  have hcos2 : 0 < Real.cos θ ^ 2 := sq_pos_of_pos hcos
  constructor
  · intro h
    have hinner : 0 ≤ ⟪u, v⟫_ℝ := (mul_nonneg (norm_nonneg v) hcos.le).trans h
    have hsq : (‖v‖ * Real.cos θ) ^ 2 ≤ ⟪u, v⟫_ℝ ^ 2 :=
      (sq_le_sq₀ (mul_nonneg (norm_nonneg v) hcos.le) hinner).mpr h
    have hdiff :
        0 ≤ Real.cos θ ^ 2 * ((Real.tan θ * ⟪u, v⟫_ℝ) ^ 2 - ‖orthComplProj u v‖ ^ 2) := by
      linarith [hid]
    have hsub : 0 ≤ (Real.tan θ * ⟪u, v⟫_ℝ) ^ 2 - ‖orthComplProj u v‖ ^ 2 :=
      nonneg_of_mul_nonneg_right hdiff hcos2
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg htan.le hinner)).mp (by linarith)
  · intro h
    have hprod : 0 ≤ Real.tan θ * ⟪u, v⟫_ℝ := (norm_nonneg _).trans h
    have hinner : 0 ≤ ⟪u, v⟫_ℝ := nonneg_of_mul_nonneg_right hprod htan
    have hsq : ‖orthComplProj u v‖ ^ 2 ≤ (Real.tan θ * ⟪u, v⟫_ℝ) ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) hprod).mpr h
    have hdiff : 0 ≤ ⟪u, v⟫_ℝ ^ 2 - (‖v‖ * Real.cos θ) ^ 2 := by
      rw [hid]
      exact mul_nonneg hcos2.le (sub_nonneg.mpr hsq)
    exact (sq_le_sq₀ (mul_nonneg (norm_nonneg v) hcos.le) hinner).mp (by linarith)

/-- For a unit vector `u` (`‖u‖ = 1`) and `θ ∈ (0, π / 2)`, the closed directional cone
coincides with the transverse-slope cone of slope `Real.tan θ`. -/
theorem directionalCone_eq_slopeCone (p : V) {u : V} (hu : ‖u‖ = 1) {θ : ℝ}
    (hθ : θ ∈ Set.Ioo 0 (Real.pi / 2)) :
    directionalCone p u θ = slopeCone p u (Real.tan θ) := by
  ext x
  exact norm_mul_cos_le_inner_iff hu hθ (x - p)

/-- For a unit vector `u` (`‖u‖ = 1`) and acute half-angle `θ ∈ (0, π / 2)`, the strict
directional inequality `‖v‖ * Real.cos θ < ⟪u, v⟫_ℝ` is equivalent to `0 < ⟪u, v⟫_ℝ` together
with the strict transverse-slope bound `‖orthComplProj u v‖ < Real.tan θ * ⟪u, v⟫_ℝ`. -/
theorem norm_mul_cos_lt_inner_iff {u : V} (hu : ‖u‖ = 1) {θ : ℝ}
    (hθ : θ ∈ Set.Ioo 0 (Real.pi / 2)) (v : V) :
    ‖v‖ * Real.cos θ < ⟪u, v⟫_ℝ ↔
      0 < ⟪u, v⟫_ℝ ∧ ‖orthComplProj u v‖ < Real.tan θ * ⟪u, v⟫_ℝ := by
  have hcos : 0 < Real.cos θ :=
    Real.cos_pos_of_mem_Ioo ⟨lt_trans (neg_neg_of_pos (half_pos Real.pi_pos)) hθ.1, hθ.2⟩
  have htan : 0 < Real.tan θ := Real.tan_pos_of_pos_of_lt_pi_div_two hθ.1 hθ.2
  have hid := inner_sq_sub_norm_mul_cos_sq hu hcos.ne' v
  have hcos2 : 0 < Real.cos θ ^ 2 := sq_pos_of_pos hcos
  constructor
  · intro h
    have hinner : 0 < ⟪u, v⟫_ℝ := (mul_nonneg (norm_nonneg v) hcos.le).trans_lt h
    refine ⟨hinner, ?_⟩
    have hsq : (‖v‖ * Real.cos θ) ^ 2 < ⟪u, v⟫_ℝ ^ 2 :=
      (sq_lt_sq₀ (mul_nonneg (norm_nonneg v) hcos.le) hinner.le).mpr h
    have hdiff :
        0 < Real.cos θ ^ 2 * ((Real.tan θ * ⟪u, v⟫_ℝ) ^ 2 - ‖orthComplProj u v‖ ^ 2) := by
      linarith [hid]
    have hsub : 0 < (Real.tan θ * ⟪u, v⟫_ℝ) ^ 2 - ‖orthComplProj u v‖ ^ 2 :=
      pos_of_mul_pos_right hdiff hcos2.le
    exact (sq_lt_sq₀ (norm_nonneg _) (mul_pos htan hinner).le).mp (by linarith)
  · rintro ⟨hinner, h⟩
    have hprod : 0 ≤ Real.tan θ * ⟪u, v⟫_ℝ := mul_nonneg htan.le hinner.le
    have hsq : ‖orthComplProj u v‖ ^ 2 < (Real.tan θ * ⟪u, v⟫_ℝ) ^ 2 :=
      (sq_lt_sq₀ (norm_nonneg _) hprod).mpr h
    have hdiff : 0 < ⟪u, v⟫_ℝ ^ 2 - (‖v‖ * Real.cos θ) ^ 2 := by
      rw [hid]
      exact mul_pos hcos2 (sub_pos.mpr hsq)
    exact (sq_lt_sq₀ (mul_nonneg (norm_nonneg v) hcos.le) hinner.le).mp (by linarith)

/-- Single-inequality form of the strict directional-to-slope equivalence for unit `u` and
`θ ∈ (0, π / 2)` (since `‖orthComplProj u v‖ < Real.tan θ * ⟪u, v⟫_ℝ` forces `0 < ⟪u, v⟫_ℝ`). -/
theorem norm_mul_cos_lt_inner_iff_norm_orthComplProj_lt {u : V} (hu : ‖u‖ = 1) {θ : ℝ}
    (hθ : θ ∈ Set.Ioo 0 (Real.pi / 2)) (v : V) :
    ‖v‖ * Real.cos θ < ⟪u, v⟫_ℝ ↔
      ‖orthComplProj u v‖ < Real.tan θ * ⟪u, v⟫_ℝ := by
  rw [norm_mul_cos_lt_inner_iff hu hθ v]
  have htan : 0 < Real.tan θ := Real.tan_pos_of_pos_of_lt_pi_div_two hθ.1 hθ.2
  exact ⟨And.right,
    fun h ↦ ⟨pos_of_mul_pos_right ((norm_nonneg _).trans_lt h) htan.le, h⟩⟩

end DirectionalAndSlopeCones

section ColdingPseudoMetric

variable {X : Type*} [PseudoMetricSpace X]

/-- In any pseudometric space, the distance from an interior point `x₀ ∈ Ω` of an open proper
subset `Ω ≠ Set.univ` to the complement `Ωᶜ` is strictly positive. -/
theorem infDist_compl_pos_of_isOpen {Ω : Set X} (hΩ_open : IsOpen Ω) (hΩ_ne : Ω ≠ Set.univ)
    {x₀ : X} (hx₀ : x₀ ∈ Ω) :
    0 < Metric.infDist x₀ Ωᶜ :=
  (hΩ_open.isClosed_compl.notMem_iff_infDist_pos (Set.nonempty_compl.mpr hΩ_ne)).mp
    (Set.notMem_compl_iff.mpr hx₀)

/-- For any proper subset `Ω ≠ Set.univ` of a pseudometric space and any radius `r : ℝ`, the
open ball `Metric.ball x₀ r` is contained in `Ω` if and only if `r ≤ Metric.infDist x₀ Ωᶜ`. -/
theorem ball_subset_iff_le_infDist_compl {Ω : Set X} (hΩ_ne : Ω ≠ Set.univ)
    (x₀ : X) (r : ℝ) :
    Metric.ball x₀ r ⊆ Ω ↔ r ≤ Metric.infDist x₀ Ωᶜ := by
  constructor
  · intro hsub
    refine (Metric.le_infDist (Set.nonempty_compl.mpr hΩ_ne)).mpr fun y hy ↦ ?_
    by_contra! hlt
    exact hy (hsub (Metric.mem_ball'.mpr hlt))
  · intro hr
    exact (Metric.ball_subset_ball hr).trans Metric.ball_infDist_compl_subset

end ColdingPseudoMetric

section ColdingSeminormed

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- Along the closed affine segment from `x ∈ Ω` to `y ∉ Ω` in a real seminormed space, some
convex combination `(1 - t) • x + t • y` (`t ∈ [0, 1]`) lies on `frontier Ω`. -/
theorem exists_mem_Icc_line_mem_frontier {Ω : Set E} {x y : E} (hx : x ∈ Ω) (hy : y ∉ Ω) :
    ∃ t ∈ Set.Icc (0 : ℝ) 1, (1 - t) • x + t • y ∈ frontier Ω := by
  let γ : Set.Icc (0 : ℝ) 1 → E := fun t ↦ (1 - (t : ℝ)) • x + (t : ℝ) • y
  have hγ : Continuous γ := by fun_prop
  have : PreconnectedSpace (Set.Icc (0 : ℝ) 1) := Subtype.preconnectedSpace isPreconnected_Icc
  let S : Set (Set.Icc (0 : ℝ) 1) := γ ⁻¹' Ω
  have h0 : (⟨0, Set.left_mem_Icc.mpr zero_le_one⟩ : Set.Icc (0 : ℝ) 1) ∈ S := by
    simpa [S, γ] using hx
  have h1 : (⟨1, Set.right_mem_Icc.mpr zero_le_one⟩ : Set.Icc (0 : ℝ) 1) ∉ S := by
    simpa [S, γ] using hy
  have hSne : S ≠ Set.univ := fun h ↦ h1 (h ▸ Set.mem_univ _)
  obtain ⟨t, ht⟩ := nonempty_frontier_iff.mpr ⟨⟨_, h0⟩, hSne⟩
  exact ⟨t.val, t.property, hγ.frontier_preimage_subset Ω ht⟩

/-- For any subset `Ω` of a real seminormed space and any `x₀ ∈ Ω`, the infimum distance from
`x₀` to `frontier Ω` equals the infimum distance from `x₀` to `Ωᶜ`. -/
theorem infDist_frontier_eq_infDist_compl {Ω : Set E} {x₀ : E} (hx₀ : x₀ ∈ Ω) :
    Metric.infDist x₀ (frontier Ω) = Metric.infDist x₀ Ωᶜ := by
  by_cases hΩ : Ω = Set.univ
  · subst hΩ
    simp
  · have hseg : ∀ y ∈ Ωᶜ, ∃ z ∈ frontier Ω, dist x₀ z ≤ dist x₀ y :=
      fun y hy ↦ by
        obtain ⟨t, ht, hfr⟩ := exists_mem_Icc_line_mem_frontier hx₀ hy
        refine ⟨(1 - t) • x₀ + t • y, hfr, ?_⟩
        have hsub : x₀ - ((1 - t) • x₀ + t • y) = t • (x₀ - y) := by
          rw [sub_smul, one_smul, smul_sub]
          abel
        rw [dist_eq_norm, dist_eq_norm, hsub, norm_smul, Real.norm_of_nonneg ht.1]
        exact mul_le_of_le_one_left (norm_nonneg _) ht.2
    obtain ⟨y₁, hy₁⟩ := Set.nonempty_compl.mpr hΩ
    obtain ⟨z₁, hz₁, -⟩ := hseg y₁ hy₁
    have hfr_sub : frontier Ω ⊆ closure Ωᶜ := by
      rw [frontier_eq_closure_inter_closure]
      exact Set.inter_subset_right
    refine le_antisymm ?_ ?_
    · refine (Metric.le_infDist (Set.nonempty_compl.mpr hΩ)).mpr fun y hy ↦ ?_
      obtain ⟨z, hz, hdz⟩ := hseg y hy
      exact (Metric.infDist_le_dist_of_mem hz).trans hdz
    · rw [← Metric.infDist_closure (x := x₀) (s := Ωᶜ)]
      exact Metric.infDist_le_infDist_of_subset hfr_sub ⟨z₁, hz₁⟩

end ColdingSeminormed

section ColdingProperNormed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]

/-- In a proper real normed space, for an open proper subset `Ω ≠ Set.univ` and `x₀ ∈ Ω`,
there exists a boundary contact point `y₀ ∈ frontier Ω` realizing
`R = Metric.infDist x₀ Ωᶜ = Metric.infDist x₀ (frontier Ω)` whose half-open segment `[x₀, y₀)`
lies inside `Metric.ball x₀ R ⊆ Ω`. -/
theorem exists_mem_frontier_norm_sub_eq_infDist_compl {Ω : Set E} (hΩ_open : IsOpen Ω)
    (hΩ_ne : Ω ≠ Set.univ) {x₀ : E} (hx₀ : x₀ ∈ Ω) :
    ∃ y₀ ∈ frontier Ω,
      ‖x₀ - y₀‖ = Metric.infDist x₀ Ωᶜ ∧
        Metric.infDist x₀ Ωᶜ = Metric.infDist x₀ (frontier Ω) ∧
        ∀ t ∈ Set.Ico (0 : ℝ) 1,
          (1 - t) • x₀ + t • y₀ ∈ Metric.ball x₀ (Metric.infDist x₀ Ωᶜ) ∧
            (1 - t) • x₀ + t • y₀ ∈ Ω := by
  have hR_pos : 0 < Metric.infDist x₀ Ωᶜ := infDist_compl_pos_of_isOpen hΩ_open hΩ_ne hx₀
  obtain ⟨y₀, hy₀_cl, hR_dist⟩ :=
    Metric.exists_mem_closure_infDist_eq_dist (Set.nonempty_compl.mpr hΩ_ne) x₀
  have hy₀_cb : y₀ ∈ Metric.closedBall x₀ (Metric.infDist x₀ Ωᶜ) := by
    rw [Metric.mem_closedBall, dist_comm, ← hR_dist]
  have hy₀_fr : y₀ ∈ frontier Ω := by
    rw [frontier_eq_closure_inter_closure]
    exact ⟨Metric.closedBall_infDist_compl_subset_closure hx₀ hy₀_cb, hy₀_cl⟩
  have hnorm : ‖x₀ - y₀‖ = Metric.infDist x₀ Ωᶜ := by
    rw [← dist_eq_norm, hR_dist]
  refine ⟨y₀, hy₀_fr, hnorm, (infDist_frontier_eq_infDist_compl hx₀).symm,
    fun t ht ↦ ?_⟩
  have hball : (1 - t) • x₀ + t • y₀ ∈ Metric.ball x₀ (Metric.infDist x₀ Ωᶜ) := by
    rw [Metric.mem_ball, dist_eq_norm]
    have hsub : (1 - t) • x₀ + t • y₀ - x₀ = t • (y₀ - x₀) := by
      rw [sub_smul, one_smul, smul_sub]
      abel
    rw [hsub, norm_smul, Real.norm_of_nonneg ht.1, norm_sub_rev, hnorm]
    exact mul_lt_of_lt_one_left hR_pos ht.2
  exact ⟨hball, Metric.ball_infDist_compl_subset hball⟩

/-- Colding's boundary-touching ball expansion in a proper real normed space `E`: for an open
proper subset `Ω ≠ Set.univ` and `x₀ ∈ Ω`, `R = Metric.infDist x₀ Ωᶜ` is strictly positive,
characterizes all open balls around `x₀` contained in `Ω`, equals
`Metric.infDist x₀ (frontier Ω)`, and is attained at a frontier contact point `y₀ ∈ frontier Ω`
whose radial segment `(1 - t) x₀ + t y₀` (`t ∈ [0, 1)`) lies in `Metric.ball x₀ R ⊆ Ω`. -/
theorem colding_ball_expansion {Ω : Set E} (hΩ_open : IsOpen Ω) (hΩ_ne : Ω ≠ Set.univ)
    {x₀ : E} (hx₀ : x₀ ∈ Ω) :
    let R := Metric.infDist x₀ Ωᶜ
    0 < R ∧ Metric.ball x₀ R ⊆ Ω ∧ (∀ r ≥ 0, Metric.ball x₀ r ⊆ Ω ↔ r ≤ R) ∧
      Metric.infDist x₀ (frontier Ω) = R ∧
      ∃ y₀ ∈ frontier Ω, ‖x₀ - y₀‖ = R ∧ R = Metric.infDist x₀ (frontier Ω) ∧
        ∀ t ∈ Set.Ico (0 : ℝ) 1,
          (1 - t) • x₀ + t • y₀ ∈ Metric.ball x₀ R ∧
            (1 - t) • x₀ + t • y₀ ∈ Ω := by
  dsimp only
  refine ⟨infDist_compl_pos_of_isOpen hΩ_open hΩ_ne hx₀, Metric.ball_infDist_compl_subset,
    fun r _ ↦ ball_subset_iff_le_infDist_compl hΩ_ne x₀ r,
    infDist_frontier_eq_infDist_compl hx₀,
    exists_mem_frontier_norm_sub_eq_infDist_compl hΩ_open hΩ_ne hx₀⟩

end ColdingProperNormed

section ColdingChordalCone

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Chordal cone inclusion into a ball of radius `R > 0` along a unit inward axis `u`:
every point `x ∈ directionalCone y₀ u θ` satisfying `0 < ‖x - y₀‖ < 2 * R * Real.cos θ`
belongs strictly to `Metric.ball (y₀ + R • u) R`. -/
theorem mem_ball_add_smul_of_mem_directionalCone {y₀ u x : V} (hu : ‖u‖ = 1) {R θ : ℝ}
    (hR : 0 < R) (hx : x ∈ directionalCone y₀ u θ) (hpos : 0 < ‖x - y₀‖)
    (hlt : ‖x - y₀‖ < 2 * R * Real.cos θ) :
    x ∈ Metric.ball (y₀ + R • u) R := by
  rw [mem_directionalCone_iff] at hx
  rw [Metric.mem_ball, dist_eq_norm]
  have hsub : x - (y₀ + R • u) = (x - y₀) - R • u := sub_add_eq_sub_sub x y₀ (R • u)
  rw [hsub]
  refine (sq_lt_sq₀ (norm_nonneg _) hR.le).mp ?_
  have hexpand :
      ‖(x - y₀) - R • u‖ ^ 2 = ‖x - y₀‖ ^ 2 - 2 * R * ⟪u, x - y₀⟫_ℝ + R ^ 2 := by
    rw [norm_sub_sq_real, real_inner_smul_right, real_inner_comm, norm_smul,
      Real.norm_of_nonneg hR.le, hu, mul_one]
    ring
  have hinner_le : 2 * R * (‖x - y₀‖ * Real.cos θ) ≤ 2 * R * ⟪u, x - y₀⟫_ℝ :=
    mul_le_mul_of_nonneg_left hx (by positivity)
  have hchord_lt : ‖x - y₀‖ ^ 2 < 2 * R * (‖x - y₀‖ * Real.cos θ) := by
    calc
      ‖x - y₀‖ ^ 2 = ‖x - y₀‖ * ‖x - y₀‖ := sq _
      _ < ‖x - y₀‖ * (2 * R * Real.cos θ) := mul_lt_mul_of_pos_left hlt hpos
      _ = 2 * R * (‖x - y₀‖ * Real.cos θ) := by ring
  linarith

/-- Colding's chordal cone inclusion: for `x₀, y₀ : V` with `R = ‖x₀ - y₀‖ > 0` and unit
inward vector `u = R⁻¹ • (x₀ - y₀)`, every `x ∈ directionalCone y₀ u θ` satisfying
`0 < ‖x - y₀‖` and `‖x - y₀‖ < 2 * R * Real.cos θ` belongs strictly to `Metric.ball x₀ R`. -/
theorem mem_ball_of_mem_directionalCone {x₀ y₀ x : V} (hR : 0 < ‖x₀ - y₀‖) {θ : ℝ}
    (hx : x ∈ directionalCone y₀ (‖x₀ - y₀‖⁻¹ • (x₀ - y₀)) θ)
    (hpos : 0 < ‖x - y₀‖) (hlt : ‖x - y₀‖ < 2 * ‖x₀ - y₀‖ * Real.cos θ) :
    x ∈ Metric.ball x₀ ‖x₀ - y₀‖ := by
  have hu : ‖‖x₀ - y₀‖⁻¹ • (x₀ - y₀)‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le), inv_mul_cancel₀ hR.ne']
  have hcenter : y₀ + ‖x₀ - y₀‖ • (‖x₀ - y₀‖⁻¹ • (x₀ - y₀)) = x₀ := by
    rw [smul_smul, mul_inv_cancel₀ hR.ne', one_smul, add_sub_cancel]
  simpa [hcenter] using mem_ball_add_smul_of_mem_directionalCone hu hR hx hpos hlt

end ColdingChordalCone

section EuclideanFinTwoWitnesses

/-- Non-vacuity witness on `EuclideanSpace ℝ (Fin 2)`: there exist an apex `p`, a unit axis `u`,
and an off-axis non-apex point `x ≠ p` (`orthComplProj u (x - p) ≠ 0`) belonging to
`directionalCone p u (Real.pi / 4)`. -/
theorem exists_ne_mem_directionalCone_euclideanSpace_fin_two :
    ∃ p u x : EuclideanSpace ℝ (Fin 2),
      ‖u‖ = 1 ∧ x ≠ p ∧ orthComplProj u (x - p) ≠ 0 ∧
        x ∈ directionalCone p u (Real.pi / 4) := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
  have he₁_norm : ‖e₁‖ = 1 := by simp [e₁, PiLp.norm_single]
  have he₀₁ : ⟪e₀, e₁⟫_ℝ = 0 := by
    simp [e₀, e₁, EuclideanSpace.inner_single_right]
  refine ⟨0, e₀, (2 : ℝ) • e₀ + e₁, he₀_norm, ?_, ?_, ?_⟩
  · intro h
    have hinner : ⟪e₀, (2 : ℝ) • e₀ + e₁⟫_ℝ = 0 := by simp [h]
    rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, he₀_norm, he₀₁]
      at hinner
    norm_num at hinner
  · rw [sub_zero, map_add, orthComplProj_smul_self, zero_add,
      (orthComplProj_eq_self_iff e₀ e₁).mpr he₀₁]
    intro h
    have hn : ‖e₁‖ = 0 := by simp [h]
    linarith
  · have hθ : Real.pi / 4 ∈ Set.Ioo 0 (Real.pi / 2) :=
      ⟨by positivity, by linarith [Real.pi_pos]⟩
    rw [directionalCone_eq_slopeCone 0 he₀_norm hθ, mem_slopeCone_iff, sub_zero, map_add,
      orthComplProj_smul_self, zero_add, (orthComplProj_eq_self_iff e₀ e₁).mpr he₀₁,
      he₁_norm, Real.tan_pi_div_four, one_mul, inner_add_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, he₀_norm, he₀₁]
    norm_num

/-- Non-tautology witness on `EuclideanSpace ℝ (Fin 2)`: there exist an apex `p`, a unit axis
`u`, and a point `x` outside `directionalCone p u (Real.pi / 4)`. -/
theorem exists_notMem_directionalCone_euclideanSpace_fin_two :
    ∃ p u x : EuclideanSpace ℝ (Fin 2),
      ‖u‖ = 1 ∧ x ∉ directionalCone p u (Real.pi / 4) := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
  have he₁_norm : ‖e₁‖ = 1 := by simp [e₁, PiLp.norm_single]
  have he₀₁ : ⟪e₀, e₁⟫_ℝ = 0 := by
    simp [e₀, e₁, EuclideanSpace.inner_single_right]
  refine ⟨0, e₀, e₁, he₀_norm, ?_⟩
  rw [mem_directionalCone_iff, sub_zero, he₁_norm, one_mul, he₀₁, Real.cos_pi_div_four]
  have hpos : 0 < √2 / 2 := by positivity
  linarith

/-- Non-vacuity witness on `EuclideanSpace ℝ (Fin 2)`: there exist an apex `p`, a unit axis `u`,
and an off-axis non-apex point `x ≠ p` (`orthComplProj u (x - p) ≠ 0`) belonging to
`slopeCone p u 1`. -/
theorem exists_ne_mem_slopeCone_euclideanSpace_fin_two :
    ∃ p u x : EuclideanSpace ℝ (Fin 2),
      ‖u‖ = 1 ∧ x ≠ p ∧ orthComplProj u (x - p) ≠ 0 ∧ x ∈ slopeCone p u 1 := by
  obtain ⟨p, u, x, hu, hne, horth, hx⟩ := exists_ne_mem_directionalCone_euclideanSpace_fin_two
  have hθ : Real.pi / 4 ∈ Set.Ioo 0 (Real.pi / 2) :=
    ⟨by positivity, by linarith [Real.pi_pos]⟩
  rw [directionalCone_eq_slopeCone p hu hθ, Real.tan_pi_div_four] at hx
  exact ⟨p, u, x, hu, hne, horth, hx⟩

/-- Non-tautology witness on `EuclideanSpace ℝ (Fin 2)`: there exist an apex `p`, a unit axis
`u`, and a point `x` outside `slopeCone p u 1`. -/
theorem exists_notMem_slopeCone_euclideanSpace_fin_two :
    ∃ p u x : EuclideanSpace ℝ (Fin 2),
      ‖u‖ = 1 ∧ x ∉ slopeCone p u 1 := by
  obtain ⟨p, u, x, hu, hx⟩ := exists_notMem_directionalCone_euclideanSpace_fin_two
  have hθ : Real.pi / 4 ∈ Set.Ioo 0 (Real.pi / 2) :=
    ⟨by positivity, by linarith [Real.pi_pos]⟩
  rw [directionalCone_eq_slopeCone p hu hθ, Real.tan_pi_div_four] at hx
  exact ⟨p, u, x, hu, hx⟩

/-- Active non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` simultaneously satisfying all
hypotheses and the open-ball conclusion of `mem_ball_of_mem_directionalCone`. -/
theorem exists_colding_chordal_cone_mem_ball_euclideanSpace_fin_two :
    ∃ x₀ y₀ x : EuclideanSpace ℝ (Fin 2),
      0 < ‖x₀ - y₀‖ ∧
        x ∈ directionalCone y₀ (‖x₀ - y₀‖⁻¹ • (x₀ - y₀)) (Real.pi / 4) ∧
        0 < ‖x - y₀‖ ∧
        ‖x - y₀‖ < 2 * ‖x₀ - y₀‖ * Real.cos (Real.pi / 4) ∧
        x ∈ Metric.ball x₀ ‖x₀ - y₀‖ := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
  refine ⟨e₀, 0, (1 / 2 : ℝ) • e₀, ?_, ?_, ?_, ?_, ?_⟩
  · simp [he₀_norm]
  · have hu : ‖e₀ - 0‖⁻¹ • (e₀ - 0) = e₀ := by simp [he₀_norm]
    rw [hu]
    simpa using add_smul_self_mem_directionalCone he₀_norm 0 (Real.pi / 4) (t := 1 / 2)
      (by positivity)
  · rw [sub_zero, norm_smul, he₀_norm]
    norm_num
  · rw [sub_zero, sub_zero, norm_smul, he₀_norm, Real.cos_pi_div_four]
    have hgt : 1 < √2 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt zero_le_one one_lt_two
    norm_num
    linarith
  · refine mem_ball_of_mem_directionalCone (θ := Real.pi / 4) (by simp [he₀_norm]) ?_ ?_ ?_
    · have hu : ‖e₀ - 0‖⁻¹ • (e₀ - 0) = e₀ := by simp [he₀_norm]
      rw [hu]
      simpa using add_smul_self_mem_directionalCone he₀_norm 0 (Real.pi / 4) (t := 1 / 2)
        (by positivity)
    · rw [sub_zero, norm_smul, he₀_norm]
      norm_num
    · rw [sub_zero, sub_zero, norm_smul, he₀_norm, Real.cos_pi_div_four]
      have hgt : 1 < √2 := by
        rw [← Real.sqrt_one]
        exact Real.sqrt_lt_sqrt zero_le_one one_lt_two
      norm_num
      linarith

end EuclideanFinTwoWitnesses

end EuclideanGeometry
