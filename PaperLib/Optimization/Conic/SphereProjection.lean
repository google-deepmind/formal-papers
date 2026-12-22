module

public import PaperLib.Optimization.Conic.FinitelyGenerated
public import PaperLib.Optimization.Conic.ProperCone
public import TauCeti.Analysis.Convex.Subdifferential.Basic

import Mathlib.Analysis.LocallyConvex.Separation
import TauCeti.Analysis.Convex.Caratheodory

/-!
# Cone-Sphere Sections, Support Functions, Projections, and Polyhedral Dichotomy

This module develops the real inner product space theory of unit-sphere sections of closed convex
cones (`ProperCone`), their support functions, metric projections onto cone-sphere intersections,
exact convex subdifferentials, the Bauschke–Bui–Wang projection formula outside the polar cone, and
the three-case polyhedral cone-sphere projection characterization:

1. **Unit-sphere sections (`ProperCone.unitSection`)**: `Q.unitSection = (Q : Set E) ∩ sphere 0 1`,
   closedness, compactness in finite dimension, nonemptiness iff `Q ≠ ⊥`, order/equality
   reflection, and isometric image transformation under `E ≃ₗᵢ[ℝ] E`.
2. **Cone-sphere support function (`ProperCone.sphereSupport`)**:
   `sSup ((inner ℝ u ·) '' Q.unitSection)`, boundedness by `‖u‖`, sublinearity, positive
   homogeneity, convexity, `1`-Lipschitz continuity, and finite-dimensional attainment.
3. **Cone-sphere projection (`ProperCone.sphereProj`)**: set-valued metric projection onto
   `Q.unitSection`, distance-infimum and inner-product argmax characterizations,
   `Q.sphereSupport u = (1 + ‖u‖ ^ 2 - Metric.infDist u Q.unitSection ^ 2) / 2`, outer
   semicontinuity (`ProperCone.mem_sphereProj_of_tendsto`), and finite-dimensional compactness and
   nonemptiness.
4. **Subdifferential of `sphereSupport`**: exact Danskin-type identity
   `TauCeti.subdifferential (innerₗ E) (fun x ↦ (Q.sphereSupport x : EReal)) u` equals
   `convexHull ℝ (Q.sphereProj u)`.
5. **Bauschke–Bui–Wang projection formula**: for `u ∉ Q.polar`, `Q.sphereSupport u = ‖Q.proj u‖`,
   `Q.sphereProj u = {‖Q.proj u‖⁻¹ • Q.proj u}`, and the subdifferential collapses to the same
   singleton.
6. **Polyhedral cone-sphere projection (Bauschke–Bui–Wang Corollary 8.6)**: three-way dichotomy
   (`m > 0`, `m = 0`, `m < 0`) for `ProperCone.fgSpan h` with unit generators `‖h j‖ = 1`.
7. **Nontrivial planar witnesses**: `ProperCone.nonnegOrthant (Fin 2)` witnesses for both
   `u ∉ polar` and `u ∈ polar` (multi-valued `sphereProj` and strictly larger subdifferential).

## Main declarations

- `ProperCone.unitSection`, `ProperCone.nonempty_unitSection_iff`,
  `ProperCone.unitSection_subset_unitSection_iff`, `ProperCone.unitSection_eq_iff`,
  `ProperCone.isCompact_unitSection`, `ProperCone.unitSection_comap_linearIsometryEquiv`.
- `ProperCone.sphereSupport`, `ProperCone.lipschitzWith_one_sphereSupport`,
  `ProperCone.convexOn_sphereSupport`, `ProperCone.exists_mem_unitSection_inner_eq_sphereSupport`.
- `ProperCone.sphereProj`, `ProperCone.mem_sphereProj_iff_norm_eq_infDist`,
  `ProperCone.sphereSupport_eq_half_one_add_norm_sq_sub_infDist_sq`,
  `ProperCone.mem_sphereProj_iff_inner_eq_sphereSupport`, `ProperCone.mem_sphereProj_of_tendsto`,
  `ProperCone.nonempty_sphereProj`, `ProperCone.isCompact_sphereProj`.
- `ProperCone.subdifferential_sphereSupport_eq_convexHull_sphereProj`.
- `ProperCone.sphereSupport_of_notMem_polar`, `ProperCone.sphereProj_of_notMem_polar`,
  `ProperCone.subdifferential_sphereSupport_of_notMem_polar`.
- `ProperCone.fgSpan_ne_bot_of_forall_norm_eq_one`, `ProperCone.notMem_polar_fgSpan_iff`,
  `ProperCone.sphereProj_fgSpan_of_pos`, `ProperCone.sphereProj_fgSpan_of_eq_zero`,
  `ProperCone.sphereProj_fgSpan_of_neg`.

## References

* Welington de Oliveira, Valentina Sessa, David Sossa, *Measuring dissimilarity between convex
  cones by means of max-min angles*, arXiv:2511.10483 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped InnerProductSpace

namespace ProperCone

/-! ### Unit-sphere sections of proper cones -/

section UnitSection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The unit-sphere section `Q ∩ Metric.sphere 0 1` of a proper cone `Q`. -/
def unitSection (Q : ProperCone ℝ E) : Set E :=
  (Q : Set E) ∩ Metric.sphere (0 : E) 1

/-- Definitional equality for `ProperCone.unitSection`. -/
lemma unitSection_def (Q : ProperCone ℝ E) :
    Q.unitSection = (Q : Set E) ∩ Metric.sphere (0 : E) 1 := rfl

/-- Membership in `Q.unitSection` means `v ∈ Q` and `‖v‖ = 1`. -/
@[simp, grind =] lemma mem_unitSection_iff {Q : ProperCone ℝ E} {v : E} :
    v ∈ Q.unitSection ↔ v ∈ Q ∧ ‖v‖ = 1 := by
  rw [unitSection_def, Set.mem_inter_iff, SetLike.mem_coe, mem_sphere_zero_iff_norm]

/-- Every vector in `Q.unitSection` belongs to `Q`. -/
theorem unitSection_subset_coe (Q : ProperCone ℝ E) : Q.unitSection ⊆ (Q : Set E) :=
  fun _ hv ↦ hv.1

/-- Every vector in `Q.unitSection` lies on the unit sphere `Metric.sphere 0 1`. -/
theorem unitSection_subset_sphere (Q : ProperCone ℝ E) :
    Q.unitSection ⊆ Metric.sphere (0 : E) 1 :=
  fun _ hv ↦ hv.2

/-- The unit-sphere section `Q.unitSection` is always closed. -/
theorem isClosed_unitSection (Q : ProperCone ℝ E) : IsClosed Q.unitSection :=
  Q.isClosed.inter Metric.isClosed_sphere

/-- `Q.unitSection` is nonempty if and only if `Q ≠ ⊥`. -/
theorem nonempty_unitSection_iff {Q : ProperCone ℝ E} : Q.unitSection.Nonempty ↔ Q ≠ ⊥ := by
  constructor
  · rintro ⟨v, hv⟩ hbot
    rw [mem_unitSection_iff, hbot, ClosedSubmodule.mem_bot] at hv
    have h0 : ‖(0 : E)‖ = 1 := hv.1 ▸ hv.2
    simp at h0
  · intro hne
    have hex : ∃ x ∈ Q, x ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hne
      ext x
      rw [ClosedSubmodule.mem_bot]
      exact ⟨fun hx ↦ hall x hx, fun hx ↦ hx ▸ Q.zero_mem⟩
    obtain ⟨x, hxQ, hx0⟩ := hex
    have hnorm : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    refine ⟨‖x‖⁻¹ • x, mem_unitSection_iff.mpr ⟨Q.smul_mem hxQ (inv_nonneg.mpr hnorm.le), ?_⟩⟩
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnorm.le), inv_mul_cancel₀ hnorm.ne']

/-- `P.unitSection ⊆ Q.unitSection` if and only if `P ≤ Q`. -/
theorem unitSection_subset_unitSection_iff {P Q : ProperCone ℝ E} :
    P.unitSection ⊆ Q.unitSection ↔ P ≤ Q := by
  refine ⟨fun hsub x hx ↦ ?_, fun hle x hx ↦ ⟨hle hx.1, hx.2⟩⟩
  rcases eq_or_ne x 0 with rfl | hx0
  · exact Q.zero_mem
  · have hnorm : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    have hunit : ‖x‖⁻¹ • x ∈ P.unitSection := by
      rw [mem_unitSection_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnorm.le),
        inv_mul_cancel₀ hnorm.ne']
      exact ⟨P.smul_mem hx (inv_nonneg.mpr hnorm.le), rfl⟩
    have hunitQ := (mem_unitSection_iff.mp (hsub hunit)).1
    have hmul := Q.smul_mem hunitQ hnorm.le
    rwa [smul_inv_smul₀ hnorm.ne'] at hmul

/-- Two proper cones coincide if and only if their unit-sphere sections coincide. -/
theorem unitSection_eq_iff {P Q : ProperCone ℝ E} : P.unitSection = Q.unitSection ↔ P = Q := by
  rw [Set.Subset.antisymm_iff, le_antisymm_iff, unitSection_subset_unitSection_iff,
    unitSection_subset_unitSection_iff]

/-- The unit-sphere section of `Q.comap V.symm.toLinearIsometry.toContinuousLinearMap` equals
`V '' Q.unitSection`. -/
theorem unitSection_comap_linearIsometryEquiv (V : E ≃ₗᵢ[ℝ] E) (Q : ProperCone ℝ E) :
    (Q.comap V.symm.toLinearIsometry.toContinuousLinearMap).unitSection = V '' Q.unitSection := by
  ext x
  simp only [mem_unitSection_iff, mem_comap, LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometryEquiv.coe_toLinearIsometry, Set.mem_image]
  refine ⟨fun ⟨hx, hn⟩ ↦ ⟨V.symm x, ⟨hx, by simpa using hn⟩, V.apply_symm_apply x⟩, ?_⟩
  rintro ⟨y, ⟨hy, hn⟩, rfl⟩
  exact ⟨by simpa using hy, by simpa using hn⟩

/-- In finite dimension, `Q.unitSection` is compact for every proper cone `Q`. -/
theorem isCompact_unitSection [FiniteDimensional ℝ E] (Q : ProperCone ℝ E) :
    IsCompact Q.unitSection :=
  (isCompact_sphere (0 : E) 1).inter_left Q.isClosed

end UnitSection

/-! ### Cone-sphere support function -/

section SphereSupport

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The cone-sphere support function `σ_{Q ∩ S}(u) = sSup ((inner ℝ u ·) '' Q.unitSection)`. -/
noncomputable def sphereSupport (Q : ProperCone ℝ E) (u : E) : ℝ :=
  sSup ((fun v ↦ inner ℝ u v) '' Q.unitSection)

/-- Definitional equality for `ProperCone.sphereSupport`. -/
lemma sphereSupport_def (Q : ProperCone ℝ E) (u : E) :
    Q.sphereSupport u = sSup ((fun v ↦ inner ℝ u v) '' Q.unitSection) := rfl

private lemma bddAbove_inner_unitSection (Q : ProperCone ℝ E) (u : E) :
    BddAbove ((fun v ↦ inner ℝ u v) '' Q.unitSection) := by
  refine ⟨‖u‖, ?_⟩
  rintro _ ⟨v, hv, rfl⟩
  simpa [(mem_unitSection_iff.mp hv).2] using real_inner_le_norm u v

/-- For every `v ∈ Q.unitSection`, `inner ℝ u v ≤ Q.sphereSupport u`. -/
theorem inner_le_sphereSupport {Q : ProperCone ℝ E} {u v : E} (hv : v ∈ Q.unitSection) :
    inner ℝ u v ≤ Q.sphereSupport u :=
  le_csSup (bddAbove_inner_unitSection Q u) ⟨v, hv, rfl⟩

/-- For `Q ≠ ⊥`, `Q.sphereSupport u ≤ r` if and only if `inner ℝ u v ≤ r` for all
`v ∈ Q.unitSection`. -/
theorem sphereSupport_le_iff {Q : ProperCone ℝ E} (hQ : Q ≠ ⊥) {u : E} {r : ℝ} :
    Q.sphereSupport u ≤ r ↔ ∀ v ∈ Q.unitSection, inner ℝ u v ≤ r := by
  rw [sphereSupport_def,
    csSup_le_iff (bddAbove_inner_unitSection Q u) ((nonempty_unitSection_iff.mpr hQ).image _)]
  exact Set.forall_mem_image

/-- For `Q ≠ ⊥`, `Q.sphereSupport u ≤ ‖u‖`. -/
theorem sphereSupport_le_norm {Q : ProperCone ℝ E} (hQ : Q ≠ ⊥) (u : E) :
    Q.sphereSupport u ≤ ‖u‖ :=
  (sphereSupport_le_iff hQ).mpr fun v hv ↦ by
    simpa [(mem_unitSection_iff.mp hv).2] using real_inner_le_norm u v

/-- For `Q ≠ ⊥`, `-‖u‖ ≤ Q.sphereSupport u`. -/
theorem neg_norm_le_sphereSupport {Q : ProperCone ℝ E} (hQ : Q ≠ ⊥) (u : E) :
    -‖u‖ ≤ Q.sphereSupport u := by
  obtain ⟨v, hv⟩ := nonempty_unitSection_iff.mpr hQ
  have hcs := abs_real_inner_le_norm u v
  rw [(mem_unitSection_iff.mp hv).2, mul_one] at hcs
  exact (abs_le.mp hcs).1.trans (inner_le_sphereSupport hv)

/-- For `Q ≠ ⊥`, `|Q.sphereSupport u| ≤ ‖u‖`. -/
theorem abs_sphereSupport_le_norm {Q : ProperCone ℝ E} (hQ : Q ≠ ⊥) (u : E) :
    |Q.sphereSupport u| ≤ ‖u‖ :=
  abs_le.mpr ⟨neg_norm_le_sphereSupport hQ u, sphereSupport_le_norm hQ u⟩

/-- The cone-sphere support function vanishes at `0`. -/
@[simp] theorem sphereSupport_zero (Q : ProperCone ℝ E) : Q.sphereSupport 0 = 0 := by
  by_cases hQ : Q = ⊥
  · have hbot : Q.unitSection = ∅ :=
      Set.not_nonempty_iff_eq_empty.mp (nonempty_unitSection_iff.not.mpr (not_not.mpr hQ))
    simp [sphereSupport_def, hbot]
  · refine le_antisymm ((sphereSupport_le_iff hQ).mpr fun _ _ ↦ by simp) ?_
    obtain ⟨v, hv⟩ := nonempty_unitSection_iff.mpr hQ
    simpa using inner_le_sphereSupport (u := (0 : E)) hv

/-- Positive homogeneity of `ProperCone.sphereSupport`: for `c ≥ 0`,
`Q.sphereSupport (c • u) = c * Q.sphereSupport u`. -/
theorem sphereSupport_smul_of_nonneg {Q : ProperCone ℝ E} {c : ℝ} (hc : 0 ≤ c) (u : E) :
    Q.sphereSupport (c • u) = c * Q.sphereSupport u := by
  by_cases hQ : Q = ⊥
  · have hbot : Q.unitSection = ∅ :=
      Set.not_nonempty_iff_eq_empty.mp (nonempty_unitSection_iff.not.mpr (not_not.mpr hQ))
    simp [sphereSupport_def, hbot]
  · rcases eq_or_lt_of_le hc with rfl | hcpos
    · simp
    · refine le_antisymm ((sphereSupport_le_iff hQ).mpr fun v hv ↦ ?_) ?_
      · rw [real_inner_smul_left]
        exact mul_le_mul_of_nonneg_left (inner_le_sphereSupport hv) hc
      · have hle : Q.sphereSupport u ≤ c⁻¹ * Q.sphereSupport (c • u) :=
          (sphereSupport_le_iff hQ).mpr fun v hv ↦ by
            rw [le_inv_mul_iff₀ hcpos, ← real_inner_smul_left]
            exact inner_le_sphereSupport hv
        calc c * Q.sphereSupport u
            ≤ c * (c⁻¹ * Q.sphereSupport (c • u)) := mul_le_mul_of_nonneg_left hle hc
          _ = Q.sphereSupport (c • u) := by
            rw [← mul_assoc, mul_inv_cancel₀ hcpos.ne', one_mul]

/-- Subadditivity of `ProperCone.sphereSupport` when `Q ≠ ⊥`. -/
theorem sphereSupport_add_le {Q : ProperCone ℝ E} (hQ : Q ≠ ⊥) (u₁ u₂ : E) :
    Q.sphereSupport (u₁ + u₂) ≤ Q.sphereSupport u₁ + Q.sphereSupport u₂ :=
  (sphereSupport_le_iff hQ).mpr fun v hv ↦ by
    rw [inner_add_left]
    exact add_le_add (inner_le_sphereSupport hv) (inner_le_sphereSupport hv)

/-- `Q.sphereSupport` is convex on `Set.univ`. -/
theorem convexOn_sphereSupport (Q : ProperCone ℝ E) : ConvexOn ℝ Set.univ Q.sphereSupport := by
  refine ⟨convex_univ, fun u₁ _ u₂ _ a b ha hb _ ↦ ?_⟩
  by_cases hQ : Q = ⊥
  · have hbot : Q.unitSection = ∅ :=
      Set.not_nonempty_iff_eq_empty.mp (nonempty_unitSection_iff.not.mpr (not_not.mpr hQ))
    simp [sphereSupport_def, hbot]
  · calc Q.sphereSupport (a • u₁ + b • u₂)
        ≤ Q.sphereSupport (a • u₁) + Q.sphereSupport (b • u₂) := sphereSupport_add_le hQ _ _
      _ = a * Q.sphereSupport u₁ + b * Q.sphereSupport u₂ := by
          rw [sphereSupport_smul_of_nonneg ha, sphereSupport_smul_of_nonneg hb]

/-- When `Q ≠ ⊥`, `Q.sphereSupport` is `1`-Lipschitz. -/
theorem lipschitzWith_one_sphereSupport {Q : ProperCone ℝ E} (hQ : Q ≠ ⊥) :
    LipschitzWith 1 Q.sphereSupport := by
  refine lipschitzWith_iff_dist_le_mul.mpr fun u₁ u₂ ↦ ?_
  rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm, abs_sub_le_iff]
  have hle (x y : E) : Q.sphereSupport x - Q.sphereSupport y ≤ ‖x - y‖ := by
    have hadd := sphereSupport_add_le hQ (x - y) y
    rw [sub_add_cancel] at hadd
    linarith [sphereSupport_le_norm hQ (x - y)]
  exact ⟨hle u₁ u₂, (norm_sub_rev u₂ u₁) ▸ hle u₂ u₁⟩

/-- `Q.sphereSupport` is continuous on `E`. -/
theorem continuous_sphereSupport (Q : ProperCone ℝ E) : Continuous Q.sphereSupport := by
  by_cases hQ : Q = ⊥
  · have hbot : Q.unitSection = ∅ :=
      Set.not_nonempty_iff_eq_empty.mp (nonempty_unitSection_iff.not.mpr (not_not.mpr hQ))
    have hfun : Q.sphereSupport = fun _ ↦ 0 := funext fun _ ↦ by simp [sphereSupport_def, hbot]
    rw [hfun]
    exact continuous_const
  · exact (lipschitzWith_one_sphereSupport hQ).continuous

/-- Isometric invariance of `ProperCone.sphereSupport`:
`(Q.comap V.symm.toLinearIsometry.toContinuousLinearMap).sphereSupport u` equals
`Q.sphereSupport (V.symm u)`. -/
theorem sphereSupport_comap_linearIsometryEquiv (V : E ≃ₗᵢ[ℝ] E) (Q : ProperCone ℝ E) (u : E) :
    (Q.comap V.symm.toLinearIsometry.toContinuousLinearMap).sphereSupport u =
      Q.sphereSupport (V.symm u) := by
  rw [sphereSupport_def, sphereSupport_def, unitSection_comap_linearIsometryEquiv]
  congr 1; ext r; simp only [Set.mem_image]
  refine ⟨?_, ?_⟩
  · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    exact ⟨w, hw, by rw [← V.inner_map_map (V.symm u) w, V.apply_symm_apply]⟩
  · rintro ⟨w, hw, rfl⟩
    exact ⟨V w, ⟨w, hw, rfl⟩, by rw [← V.inner_map_map (V.symm u) w, V.apply_symm_apply]⟩

/-- In finite dimension, for `Q ≠ ⊥`, `Q.sphereSupport u` is attained at some
`v ∈ Q.unitSection`. -/
theorem exists_mem_unitSection_inner_eq_sphereSupport [FiniteDimensional ℝ E]
    {Q : ProperCone ℝ E} (hQ : Q ≠ ⊥) (u : E) :
    ∃ v ∈ Q.unitSection, inner ℝ u v = Q.sphereSupport u := by
  obtain ⟨v, hv, hmax⟩ := (isCompact_unitSection Q).exists_isMaxOn
    (nonempty_unitSection_iff.mpr hQ)
    (Continuous.inner (𝕜 := ℝ) continuous_const continuous_id).continuousOn
  exact ⟨v, hv, le_antisymm (inner_le_sphereSupport hv)
    ((sphereSupport_le_iff hQ).mpr fun w hw ↦ hmax hw)⟩

end SphereSupport

/-! ### Metric projection onto `Q ∩ S` -/

section SphereProj

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Metric projection of `u` onto the unit-sphere section `Q.unitSection`: the set of nearest points
`{v ∈ Q.unitSection | ∀ w ∈ Q.unitSection, ‖u - v‖ ≤ ‖u - w‖}`. -/
def sphereProj (Q : ProperCone ℝ E) (u : E) : Set E :=
  {v ∈ Q.unitSection | ∀ w ∈ Q.unitSection, ‖u - v‖ ≤ ‖u - w‖}

/-- Definitional equality for `ProperCone.sphereProj`. -/
lemma sphereProj_def (Q : ProperCone ℝ E) (u : E) :
    Q.sphereProj u = {v ∈ Q.unitSection | ∀ w ∈ Q.unitSection, ‖u - v‖ ≤ ‖u - w‖} := rfl

/-- Membership in `Q.sphereProj u` means `v ∈ Q.unitSection` and `‖u - v‖ ≤ ‖u - w‖` for all
`w ∈ Q.unitSection`. -/
@[simp, grind =] lemma mem_sphereProj_iff {Q : ProperCone ℝ E} {u v : E} :
    v ∈ Q.sphereProj u ↔ v ∈ Q.unitSection ∧ ∀ w ∈ Q.unitSection, ‖u - v‖ ≤ ‖u - w‖ := .rfl

/-- Every element of `Q.sphereProj u` belongs to `Q.unitSection`. -/
theorem sphereProj_subset_unitSection (Q : ProperCone ℝ E) (u : E) :
    Q.sphereProj u ⊆ Q.unitSection :=
  fun _ hv ↦ hv.1

/-- Every element of `Q.sphereProj u` belongs to `Q`. -/
theorem sphereProj_subset_coe (Q : ProperCone ℝ E) (u : E) : Q.sphereProj u ⊆ (Q : Set E) :=
  (sphereProj_subset_unitSection Q u).trans (unitSection_subset_coe Q)

/-- `Q.sphereProj u` is always closed. -/
theorem isClosed_sphereProj (Q : ProperCone ℝ E) (u : E) : IsClosed (Q.sphereProj u) := by
  have hEq : Q.sphereProj u =
      Q.unitSection ∩ ⋂ w ∈ Q.unitSection, {v : E | ‖u - v‖ ≤ ‖u - w‖} := by
    ext v; simp [mem_sphereProj_iff]
  rw [hEq]
  exact (isClosed_unitSection Q).inter <| isClosed_biInter fun w _ ↦
    isClosed_le (continuous_const.sub continuous_id).norm continuous_const

/-- `v ∈ Q.sphereProj u` if and only if `v ∈ Q.unitSection` and
`‖u - v‖ = Metric.infDist u Q.unitSection`. -/
theorem mem_sphereProj_iff_norm_eq_infDist {Q : ProperCone ℝ E} {u v : E} :
    v ∈ Q.sphereProj u ↔ v ∈ Q.unitSection ∧ ‖u - v‖ = Metric.infDist u Q.unitSection := by
  rw [mem_sphereProj_iff]
  refine and_congr_right fun hv ↦ ?_
  let _ : Nonempty Q.unitSection := ⟨⟨v, hv⟩⟩
  have hle : Metric.infDist u Q.unitSection ≤ ‖u - v‖ :=
    dist_eq_norm u v ▸ Metric.infDist_le_dist_of_mem hv
  constructor
  · intro hmin
    refine le_antisymm ?_ hle
    rw [← dist_eq_norm, Metric.infDist_eq_iInf]
    refine le_ciInf fun w ↦ ?_
    simpa [dist_eq_norm] using hmin w.val w.property
  · intro heq w hw
    rw [heq, ← dist_eq_norm u w]
    exact Metric.infDist_le_dist_of_mem hw

private lemma norm_sub_sq_of_norm_eq_one {u v : E} (hv : ‖v‖ = 1) :
    ‖u - v‖ ^ 2 = 1 + ‖u‖ ^ 2 - 2 * inner ℝ u v := by
  rw [norm_sub_sq_real, hv, one_pow]; ring

/-- Argmax characterization of `Q.sphereProj u`: `v ∈ Q.sphereProj u` if and only if
`v ∈ Q.unitSection` and `inner ℝ u v = Q.sphereSupport u`. -/
theorem mem_sphereProj_iff_inner_eq_sphereSupport {Q : ProperCone ℝ E} {u v : E} :
    v ∈ Q.sphereProj u ↔ v ∈ Q.unitSection ∧ inner ℝ u v = Q.sphereSupport u := by
  rw [mem_sphereProj_iff]
  refine and_congr_right fun hv ↦ ?_
  have hQ : Q ≠ ⊥ := nonempty_unitSection_iff.mp ⟨v, hv⟩
  have hnv : ‖v‖ = 1 := (mem_unitSection_iff.mp hv).2
  constructor
  · intro hmin
    refine le_antisymm (inner_le_sphereSupport hv) ((sphereSupport_le_iff hQ).mpr fun w hw ↦ ?_)
    have hnw : ‖w‖ = 1 := (mem_unitSection_iff.mp hw).2
    have hsq : ‖u - v‖ ^ 2 ≤ ‖u - w‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hmin w hw) 2
    rw [norm_sub_sq_of_norm_eq_one hnv, norm_sub_sq_of_norm_eq_one hnw] at hsq
    linarith
  · intro heq w hw
    have hnw : ‖w‖ = 1 := (mem_unitSection_iff.mp hw).2
    have hle : inner ℝ u w ≤ inner ℝ u v := heq ▸ inner_le_sphereSupport hw
    have hsq : ‖u - v‖ ^ 2 ≤ ‖u - w‖ ^ 2 := by
      rw [norm_sub_sq_of_norm_eq_one hnv, norm_sub_sq_of_norm_eq_one hnw]
      linarith
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Every point `v ∈ Q.sphereProj u` satisfies `inner ℝ u v = Q.sphereSupport u`. -/
theorem inner_eq_sphereSupport_of_mem_sphereProj {Q : ProperCone ℝ E} {u v : E}
    (hv : v ∈ Q.sphereProj u) : inner ℝ u v = Q.sphereSupport u :=
  (mem_sphereProj_iff_inner_eq_sphereSupport.mp hv).2

/-- Outer semicontinuity (closed graph) of `Q.sphereProj`: if `u_seq → u`, `v_seq → v`, and
`v_seq k ∈ Q.sphereProj (u_seq k)` for all `k`, then `v ∈ Q.sphereProj u`. -/
theorem mem_sphereProj_of_tendsto {Q : ProperCone ℝ E} {u_seq v_seq : ℕ → E} {u v : E}
    (hu : Filter.Tendsto u_seq Filter.atTop (nhds u))
    (hv : Filter.Tendsto v_seq Filter.atTop (nhds v))
    (hmem : ∀ k, v_seq k ∈ Q.sphereProj (u_seq k)) : v ∈ Q.sphereProj u := by
  refine mem_sphereProj_iff.mpr ⟨(isClosed_unitSection Q).mem_of_tendsto hv
    (Filter.Eventually.of_forall fun k ↦ (hmem k).1), fun w hw ↦ ?_⟩
  exact le_of_tendsto_of_tendsto (hu.sub hv).norm (hu.sub tendsto_const_nhds).norm
    (Filter.Eventually.of_forall fun k ↦ (hmem k).2 w hw)

/-- Isometric equivariance of `ProperCone.sphereProj`. -/
theorem sphereProj_comap_linearIsometryEquiv (V : E ≃ₗᵢ[ℝ] E) (Q : ProperCone ℝ E) (u : E) :
    (Q.comap V.symm.toLinearIsometry.toContinuousLinearMap).sphereProj u =
      V '' Q.sphereProj (V.symm u) := by
  ext x
  simp only [mem_sphereProj_iff_inner_eq_sphereSupport, unitSection_comap_linearIsometryEquiv,
    sphereSupport_comap_linearIsometryEquiv, Set.mem_image]
  constructor
  · rintro ⟨⟨y, hy, rfl⟩, hinner⟩
    refine ⟨y, ⟨hy, ?_⟩, rfl⟩
    rwa [← V.inner_map_map (V.symm u) y, V.apply_symm_apply]
  · rintro ⟨y, ⟨hy, hinner⟩, rfl⟩
    refine ⟨⟨y, hy, rfl⟩, ?_⟩
    rwa [← V.inner_map_map (V.symm u) y, V.apply_symm_apply] at hinner

/-- In finite dimension, `Q.sphereProj u` is compact for every `Q` and `u`. -/
theorem isCompact_sphereProj [FiniteDimensional ℝ E] (Q : ProperCone ℝ E) (u : E) :
    IsCompact (Q.sphereProj u) :=
  (isCompact_unitSection Q).of_isClosed_subset (isClosed_sphereProj Q u)
    (sphereProj_subset_unitSection Q u)

/-- In finite dimension, for `Q ≠ ⊥`, `Q.sphereProj u` is nonempty for every `u`. -/
theorem nonempty_sphereProj [FiniteDimensional ℝ E] {Q : ProperCone ℝ E} (hQ : Q ≠ ⊥) (u : E) :
    (Q.sphereProj u).Nonempty := by
  obtain ⟨v, hv, hinner⟩ := exists_mem_unitSection_inner_eq_sphereSupport hQ u
  exact ⟨v, mem_sphereProj_iff_inner_eq_sphereSupport.mpr ⟨hv, hinner⟩⟩

/-- Support–squared-distance identity: in finite dimension, for `Q ≠ ⊥`,
`Q.sphereSupport u = (1 + ‖u‖ ^ 2 - Metric.infDist u Q.unitSection ^ 2) / 2`. -/
theorem sphereSupport_eq_half_one_add_norm_sq_sub_infDist_sq [FiniteDimensional ℝ E]
    {Q : ProperCone ℝ E} (hQ : Q ≠ ⊥) (u : E) :
    Q.sphereSupport u = (1 + ‖u‖ ^ 2 - Metric.infDist u Q.unitSection ^ 2) / 2 := by
  obtain ⟨v, hv⟩ := nonempty_sphereProj hQ u
  have hdist : ‖u - v‖ = Metric.infDist u Q.unitSection :=
    (mem_sphereProj_iff_norm_eq_infDist.mp hv).2
  have hinner : inner ℝ u v = Q.sphereSupport u := inner_eq_sphereSupport_of_mem_sphereProj hv
  have hnv : ‖v‖ = 1 := (mem_unitSection_iff.mp (sphereProj_subset_unitSection Q u hv)).2
  have hsq := norm_sub_sq_of_norm_eq_one hnv (u := u)
  rw [hdist, hinner] at hsq; linarith

end SphereProj

/-! ### Subdifferential of `sphereSupport` -/

section Subdifferential

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Exact Danskin subdifferential of `sphereSupport`**: for `Q ≠ ⊥` and `u : E`,
`TauCeti.subdifferential (innerₗ E) (fun x ↦ (Q.sphereSupport x : EReal)) u` equals
`convexHull ℝ (Q.sphereProj u)`. -/
theorem subdifferential_sphereSupport_eq_convexHull_sphereProj {Q : ProperCone ℝ E}
    (hQ : Q ≠ ⊥) (u : E) :
    TauCeti.subdifferential (innerₗ E) (fun x ↦ (Q.sphereSupport x : EReal)) u =
      convexHull ℝ (Q.sphereProj u) := by
  refine subset_antisymm (fun g hg ↦ ?_) ?_
  · by_contra hg_not
    have hcompHull : IsCompact (convexHull ℝ (Q.sphereProj u)) :=
      (isCompact_sphereProj Q u).convexHull
    obtain ⟨f, r, hfr, hfg⟩ :=
      geometric_hahn_banach_closed_point (convex_convexHull ℝ _) hcompHull.isClosed hg_not
    set d : E := (InnerProductSpace.toDual ℝ E).symm f
    have hd_eval : ∀ x, inner ℝ d x = f x := fun _ ↦ InnerProductSpace.toDual_symm_apply
    have hdg : r < inner ℝ d g := by simpa [hd_eval] using hfg
    have hd_hull : ∀ w ∈ convexHull ℝ (Q.sphereProj u), inner ℝ d w < r := fun w hw ↦ by
      simpa [hd_eval] using hfr w hw
    let uSeq : ℕ → E := fun k ↦ u + ((k : ℝ) + 1)⁻¹ • d
    have hproj (k : ℕ) : ∃ v, v ∈ Q.sphereProj (uSeq k) := nonempty_sphereProj hQ (uSeq k)
    choose v hv_proj using hproj
    have hv_unit (k : ℕ) : v k ∈ Q.unitSection := sphereProj_subset_unitSection Q _ (hv_proj k)
    have hsub (k : ℕ) : inner ℝ d g ≤ inner ℝ d (v k) := by
      have hkpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have hsubgrad := (TauCeti.mem_subdifferential_coe_iff (innerₗ E) Q.sphereSupport).mp
        hg (uSeq k)
      have hdiff : uSeq k - u = ((k : ℝ) + 1)⁻¹ • d := by simp [uSeq]
      rw [hdiff, innerₗ_apply_apply, real_inner_smul_left] at hsubgrad
      rw [← inner_eq_sphereSupport_of_mem_sphereProj (hv_proj k), inner_add_left,
        real_inner_smul_left] at hsubgrad
      have hle_u : inner ℝ u (v k) ≤ Q.sphereSupport u := inner_le_sphereSupport (hv_unit k)
      have hinv : ((k : ℝ) + 1)⁻¹ * inner ℝ d g ≤ ((k : ℝ) + 1)⁻¹ * inner ℝ d (v k) := by
        linarith
      exact (mul_le_mul_iff_of_pos_left (inv_pos.mpr hkpos)).mp hinv
    obtain ⟨vLim, -, φ, hφ_mono, hφ_lim⟩ := (isCompact_unitSection Q).tendsto_subseq hv_unit
    have hinv_lim : Filter.Tendsto (fun j : ℕ ↦ ((φ j : ℝ) + 1)⁻¹) Filter.atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp
        (Filter.tendsto_atTop_add_const_right _ 1
          (tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop))
    have hu_lim : Filter.Tendsto (fun j ↦ uSeq (φ j)) Filter.atTop (nhds u) := by
      simpa [uSeq] using tendsto_const_nhds.add (hinv_lim.smul (tendsto_const_nhds (x := d)))
    have hvLim_proj : vLim ∈ Q.sphereProj u :=
      mem_sphereProj_of_tendsto hu_lim hφ_lim fun j ↦ hv_proj (φ j)
    have hdg_lim : inner ℝ d g ≤ inner ℝ d vLim :=
      ge_of_tendsto (Filter.Tendsto.inner (tendsto_const_nhds (x := d)) hφ_lim)
        (Filter.Eventually.of_forall fun j ↦ hsub (φ j))
    have hlt : inner ℝ d vLim < r := hd_hull vLim (subset_convexHull ℝ _ hvLim_proj)
    linarith
  · refine convexHull_min (fun v hv ↦ ?_) (TauCeti.convex_subdifferential (innerₗ E) _ u)
    rw [TauCeti.mem_subdifferential_coe_iff]
    intro x'
    rw [innerₗ_apply_apply, inner_sub_left, inner_eq_sphereSupport_of_mem_sphereProj hv]
    linarith [inner_le_sphereSupport (sphereProj_subset_unitSection Q u hv) (u := x')]

end Subdifferential

/-! ### Bauschke–Bui–Wang projection formula outside the polar cone -/

section BauschkeBuiWang

section Complete

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- **Bauschke–Bui–Wang (2018) Theorem 8.1 (value)**: if `u ∉ Q.polar`, then
`Q.sphereSupport u = ‖Q.proj u‖`. -/
theorem sphereSupport_of_notMem_polar {Q : ProperCone ℝ E} {u : E} (hu : u ∉ Q.polar) :
    Q.sphereSupport u = ‖Q.proj u‖ := by
  have hp0 : Q.proj u ≠ 0 := fun h ↦ hu (Q.proj_eq_zero_iff.mp h)
  have hpnorm : 0 < ‖Q.proj u‖ := norm_pos_iff.mpr hp0
  have hv₀ : ‖Q.proj u‖⁻¹ • Q.proj u ∈ Q.unitSection := by
    refine mem_unitSection_iff.mpr ⟨Q.smul_mem (Q.proj_mem u) (inv_nonneg.mpr hpnorm.le), ?_⟩
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpnorm.le), inv_mul_cancel₀ hpnorm.ne']
  have hQ : Q ≠ ⊥ := nonempty_unitSection_iff.mp ⟨_, hv₀⟩
  refine le_antisymm ((sphereSupport_le_iff hQ).mpr fun v hv ↦ ?_) ?_
  · have hvQ : v ∈ Q := (mem_unitSection_iff.mp hv).1
    have hnv : ‖v‖ = 1 := (mem_unitSection_iff.mp hv).2
    have hpol : inner ℝ (Q.polar.proj u) v ≤ 0 := by
      rw [real_inner_comm]; exact (mem_polar_iff.mp (Q.polar.proj_mem u)) v hvQ
    have hcs : inner ℝ (Q.proj u) v ≤ ‖Q.proj u‖ := by
      simpa [hnv] using real_inner_le_norm (Q.proj u) v
    have hsum : inner ℝ u v = inner ℝ (Q.proj u) v + inner ℝ (Q.polar.proj u) v := by
      rw [← inner_add_left, Q.add_polar_proj_eq_self u]
    linarith
  · have h0 : inner ℝ (Q.polar.proj u) (Q.proj u) = 0 := by
      rw [real_inner_comm]; exact Q.inner_proj_polar_proj u
    have hval : inner ℝ u (‖Q.proj u‖⁻¹ • Q.proj u) = ‖Q.proj u‖ := by
      calc inner ℝ u (‖Q.proj u‖⁻¹ • Q.proj u)
          = inner ℝ (Q.proj u + Q.polar.proj u) (‖Q.proj u‖⁻¹ • Q.proj u) := by
              rw [Q.add_polar_proj_eq_self u]
        _ = ‖Q.proj u‖⁻¹ * inner ℝ (Q.proj u) (Q.proj u) +
              ‖Q.proj u‖⁻¹ * inner ℝ (Q.polar.proj u) (Q.proj u) := by
              rw [inner_add_left, real_inner_smul_right, real_inner_smul_right]
        _ = ‖Q.proj u‖⁻¹ * ‖Q.proj u‖ ^ 2 := by
              rw [h0, mul_zero, add_zero, real_inner_self_eq_norm_sq]
        _ = ‖Q.proj u‖ := by rw [sq, ← mul_assoc, inv_mul_cancel₀ hpnorm.ne', one_mul]
    exact hval ▸ inner_le_sphereSupport hv₀

/-- **Bauschke–Bui–Wang (2018) Theorem 8.1 (projection)**: if `u ∉ Q.polar`, then
`Q.sphereProj u = {‖Q.proj u‖⁻¹ • Q.proj u}`. -/
theorem sphereProj_of_notMem_polar {Q : ProperCone ℝ E} {u : E} (hu : u ∉ Q.polar) :
    Q.sphereProj u = {‖Q.proj u‖⁻¹ • Q.proj u} := by
  have hp0 : Q.proj u ≠ 0 := fun h ↦ hu (Q.proj_eq_zero_iff.mp h)
  have hpnorm : 0 < ‖Q.proj u‖ := norm_pos_iff.mpr hp0
  set v₀ : E := ‖Q.proj u‖⁻¹ • Q.proj u
  have hv₀_unit : v₀ ∈ Q.unitSection := by
    refine mem_unitSection_iff.mpr ⟨Q.smul_mem (Q.proj_mem u) (inv_nonneg.mpr hpnorm.le), ?_⟩
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpnorm.le), inv_mul_cancel₀ hpnorm.ne']
  have h0 : inner ℝ (Q.polar.proj u) (Q.proj u) = 0 := by
    rw [real_inner_comm]; exact Q.inner_proj_polar_proj u
  have hv₀_val : inner ℝ u v₀ = ‖Q.proj u‖ := by
    calc inner ℝ u v₀
        = inner ℝ (Q.proj u + Q.polar.proj u) (‖Q.proj u‖⁻¹ • Q.proj u) := by
            rw [Q.add_polar_proj_eq_self u]
      _ = ‖Q.proj u‖⁻¹ * inner ℝ (Q.proj u) (Q.proj u) +
            ‖Q.proj u‖⁻¹ * inner ℝ (Q.polar.proj u) (Q.proj u) := by
            rw [inner_add_left, real_inner_smul_right, real_inner_smul_right]
      _ = ‖Q.proj u‖ := by
            rw [h0, mul_zero, add_zero, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
              inv_mul_cancel₀ hpnorm.ne', one_mul]
  rw [Set.eq_singleton_iff_unique_mem]
  refine ⟨?_, fun v hv ↦ ?_⟩
  · rw [mem_sphereProj_iff_inner_eq_sphereSupport]
    exact ⟨hv₀_unit, hv₀_val.trans (sphereSupport_of_notMem_polar hu).symm⟩
  · obtain ⟨hv_unit, hinner_u⟩ := mem_sphereProj_iff_inner_eq_sphereSupport.mp hv
    rw [sphereSupport_of_notMem_polar hu] at hinner_u
    have hvQ : v ∈ Q := (mem_unitSection_iff.mp hv_unit).1
    have hnv : ‖v‖ = 1 := (mem_unitSection_iff.mp hv_unit).2
    have hpol : inner ℝ (Q.polar.proj u) v ≤ 0 := by
      rw [real_inner_comm]; exact (mem_polar_iff.mp (Q.polar.proj_mem u)) v hvQ
    have hcs : inner ℝ (Q.proj u) v ≤ ‖Q.proj u‖ := by
      simpa [hnv] using real_inner_le_norm (Q.proj u) v
    have hsum : inner ℝ u v = inner ℝ (Q.proj u) v + inner ℝ (Q.polar.proj u) v := by
      rw [← inner_add_left, Q.add_polar_proj_eq_self u]
    have hinner_p : inner ℝ (Q.proj u) v = ‖Q.proj u‖ := by linarith
    have hv_inner : inner ℝ v (Q.proj u) = ‖Q.proj u‖ := by
      rw [real_inner_comm]; exact hinner_p
    have hnv₀ : ‖v₀‖ = 1 := (mem_unitSection_iff.mp hv₀_unit).2
    have hdiff_sq : ‖v - v₀‖ ^ 2 = 0 := by
      rw [norm_sub_sq_real, hnv, hnv₀, one_pow]
      have hvv₀ : inner ℝ v v₀ = 1 := by
        simp only [v₀, real_inner_smul_right, hv_inner]
        exact inv_mul_cancel₀ hpnorm.ne'
      linarith
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hdiff_sq))

end Complete

/-- **Bauschke–Bui–Wang (2018) Theorem 8.1 (subdifferential)**: in finite dimension, if
`u ∉ Q.polar`, then the subdifferential of `Q.sphereSupport` at `u` is the singleton
`{‖Q.proj u‖⁻¹ • Q.proj u}`. -/
theorem subdifferential_sphereSupport_of_notMem_polar {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {Q : ProperCone ℝ E} {u : E}
    (hu : u ∉ Q.polar) :
    TauCeti.subdifferential (innerₗ E) (fun x ↦ (Q.sphereSupport x : EReal)) u =
      {‖Q.proj u‖⁻¹ • Q.proj u} := by
  have hQ : Q ≠ ⊥ := fun h ↦ hu (by simp [h])
  rw [subdifferential_sphereSupport_eq_convexHull_sphereProj hQ u,
    sphereProj_of_notMem_polar hu, convexHull_singleton]

end BauschkeBuiWang

/-! ### Polyhedral cone-sphere projection (Bauschke–Bui–Wang Corollary 8.6) -/

section PolyhedralConeSphere

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- A finitely generated proper cone with a nonempty family of unit generators is nontrivial. -/
theorem fgSpan_ne_bot_of_forall_norm_eq_one {ι : Type*} [Fintype ι] [Nonempty ι] {h : ι → E}
    (hunit : ∀ j, ‖h j‖ = 1) : ProperCone.fgSpan h ≠ ⊥ := by
  obtain ⟨j₀⟩ := ‹Nonempty ι›
  exact nonempty_unitSection_iff.mp
    ⟨h j₀, mem_unitSection_iff.mpr ⟨gen_mem_fgSpan h j₀, hunit j₀⟩⟩

/-- For `Q = ProperCone.fgSpan h` with nonempty index type `ι`, `u ∉ Q.polar` if and only if
`max_j inner ℝ u (h j) > 0`. -/
theorem notMem_polar_fgSpan_iff {ι : Type*} [Fintype ι] [Nonempty ι] {h : ι → E} (u : E) :
    u ∉ (ProperCone.fgSpan h).polar ↔
      0 < Finset.univ.sup' Finset.univ_nonempty (fun j ↦ inner ℝ u (h j)) := by
  rw [mem_polar_iff]; push Not
  constructor
  · rintro ⟨x, hx, hpos⟩
    obtain ⟨lam, hlam, rfl⟩ := mem_fgSpan_iff.mp hx
    by_contra hle; push Not at hle
    have hnonpos : inner ℝ (∑ j, lam j • h j) u ≤ 0 := by
      rw [sum_inner]
      refine Finset.sum_nonpos fun j _ ↦ ?_
      rw [real_inner_smul_left, real_inner_comm]
      exact mul_nonpos_of_nonneg_of_nonpos (hlam j)
        ((Finset.le_sup' (fun j ↦ inner ℝ u (h j)) (Finset.mem_univ j)).trans hle)
    linarith
  · intro hm
    obtain ⟨j₀, -, hj₀⟩ :=
      Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun j ↦ inner ℝ u (h j))
    refine ⟨h j₀, gen_mem_fgSpan h j₀, ?_⟩
    rw [real_inner_comm, ← hj₀]; exact hm

/-- **Bauschke–Bui–Wang Corollary 8.6 (case `m > 0`)**: when the maximal generator inner product
`m = max_j inner ℝ u (h j)` is strictly positive (even without unit normalization on `h`),
the cone-sphere projection is `{‖Q.proj u‖⁻¹ • Q.proj u}`. -/
theorem sphereProj_fgSpan_of_pos {ι : Type*} [Fintype ι] [Nonempty ι] {h : ι → E} {u : E}
    (hm : 0 < Finset.univ.sup' Finset.univ_nonempty (fun j ↦ inner ℝ u (h j))) :
    (ProperCone.fgSpan h).sphereProj u =
      {‖(ProperCone.fgSpan h).proj u‖⁻¹ • (ProperCone.fgSpan h).proj u} :=
  sphereProj_of_notMem_polar ((notMem_polar_fgSpan_iff u).mpr hm)

/-- **Bauschke–Bui–Wang Corollary 8.6 (case `m = 0`)**: when `max_j inner ℝ u (h j) = 0`, the
cone-sphere projection equals the unit-sphere section of the subcone generated by
`{h j | inner ℝ u (h j) = 0}`. -/
theorem sphereProj_fgSpan_of_eq_zero {ι : Type*} [Fintype ι] [Nonempty ι] {h : ι → E}
    (hunit : ∀ j, ‖h j‖ = 1) {u : E}
    (hm : Finset.univ.sup' Finset.univ_nonempty (fun j ↦ inner ℝ u (h j)) = 0) :
    (ProperCone.fgSpan h).sphereProj u =
      ((PointedCone.hull ℝ (h '' {j : ι | inner ℝ u (h j) = 0}) : Set E) ∩
        Metric.sphere (0 : E) 1) := by
  classical
  let J : Set ι := {j : ι | inner ℝ u (h j) = 0}
  have hQ : ProperCone.fgSpan h ≠ ⊥ := fgSpan_ne_bot_of_forall_norm_eq_one hunit
  have hj_le : ∀ j, inner ℝ u (h j) ≤ 0 := fun j ↦
    hm ▸ Finset.le_sup' (fun j ↦ inner ℝ u (h j)) (Finset.mem_univ j)
  obtain ⟨j₀, -, hj₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun j ↦ inner ℝ u (h j))
  have hj₀_zero : inner ℝ u (h j₀) = 0 := hj₀.symm.trans hm
  have hsup_zero : (ProperCone.fgSpan h).sphereSupport u = 0 := by
    refine le_antisymm ((sphereSupport_le_iff hQ).mpr fun v hv ↦ ?_) ?_
    · obtain ⟨lam, hlam, rfl⟩ := mem_fgSpan_iff.mp (mem_unitSection_iff.mp hv).1
      rw [inner_sum]
      exact Finset.sum_nonpos fun j _ ↦ by
        rw [real_inner_smul_right]; exact mul_nonpos_of_nonneg_of_nonpos (hlam j) (hj_le j)
    · rw [← hj₀_zero]
      exact inner_le_sphereSupport (mem_unitSection_iff.mpr ⟨gen_mem_fgSpan h j₀, hunit j₀⟩)
  ext v
  simp only [mem_sphereProj_iff_inner_eq_sphereSupport, mem_unitSection_iff, hsup_zero,
    Set.mem_inter_iff, SetLike.mem_coe, mem_sphere_zero_iff_norm]
  constructor
  · rintro ⟨⟨hvQ, hnv⟩, hinner⟩
    obtain ⟨lam, hlam, rfl⟩ := mem_fgSpan_iff.mp hvQ
    have hnonpos : ∀ j ∈ Finset.univ, lam j * inner ℝ u (h j) ≤ 0 := fun j _ ↦
      mul_nonpos_of_nonneg_of_nonpos (hlam j) (hj_le j)
    have hsum_nonneg : ∑ j : ι, -(lam j * inner ℝ u (h j)) = 0 := by
      rw [Finset.sum_neg_distrib, neg_eq_zero]
      simpa [inner_sum, real_inner_smul_right] using hinner
    have hterm_zero : ∀ j, lam j * inner ℝ u (h j) = 0 := fun j ↦ by
      have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun k hk ↦
        neg_nonneg.mpr (hnonpos k hk)).mp hsum_nonneg j (Finset.mem_univ j)
      linarith
    have hvanish : ∀ j, j ∉ J → lam j = 0 := fun j hj ↦
      (mul_eq_zero.mp (hterm_zero j)).resolve_right hj
    refine ⟨?_, hnv⟩
    have heq : ∑ j : ι, lam j • h j =
        ∑ j ∈ Finset.univ.filter (· ∈ J), lam j • h j := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ J) (fun j ↦ lam j • h j)]
      have h0 : ∑ j ∈ Finset.univ.filter (fun j ↦ ¬j ∈ J), lam j • h j = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by
          rw [hvanish j (Finset.mem_filter.mp hj).2, zero_smul]
      rw [h0, add_zero]
    rw [heq]
    exact Submodule.sum_mem _ fun j hj ↦ (PointedCone.hull ℝ (h '' J)).smul_mem (hlam j)
      (PointedCone.subset_hull ⟨j, (Finset.mem_filter.mp hj).2, rfl⟩)
  · rintro ⟨hv_hull, hnv⟩
    obtain ⟨c, hc_supp, hc_nonneg, hc_sum⟩ := PointedCone.mem_hull_set.mp hv_hull
    refine ⟨⟨?_, hnv⟩, ?_⟩
    · rw [fgSpan_def, mem_ofFG_iff]
      exact Submodule.span_mono (Set.image_subset_range h J) hv_hull
    · rw [← hc_sum, Finsupp.sum, inner_sum]
      refine Finset.sum_eq_zero fun x hx ↦ ?_
      obtain ⟨j, hj, rfl⟩ := hc_supp (Finset.mem_coe.mpr hx)
      rw [real_inner_smul_right, show inner ℝ u (h j) = 0 from hj, mul_zero]

/-- **Bauschke–Bui–Wang Corollary 8.6 (case `m < 0`)**: when `m = max_j inner ℝ u (h j) < 0`,
the cone-sphere projection equals the set of maximizing generators
`{h j | inner ℝ u (h j) = m}`. -/
theorem sphereProj_fgSpan_of_neg {ι : Type*} [Fintype ι] [Nonempty ι] {h : ι → E}
    (hunit : ∀ j, ‖h j‖ = 1) {u : E}
    (hm : Finset.univ.sup' Finset.univ_nonempty (fun j ↦ inner ℝ u (h j)) < 0) :
    (ProperCone.fgSpan h).sphereProj u =
      h '' {j : ι | inner ℝ u (h j) =
        Finset.univ.sup' Finset.univ_nonempty (fun j ↦ inner ℝ u (h j))} := by
  let m : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun j ↦ inner ℝ u (h j))
  let J : Set ι := {j : ι | inner ℝ u (h j) = m}
  have hQ : ProperCone.fgSpan h ≠ ⊥ := fgSpan_ne_bot_of_forall_norm_eq_one hunit
  have hj_le : ∀ j, inner ℝ u (h j) ≤ m := fun j ↦
    Finset.le_sup' (fun j ↦ inner ℝ u (h j)) (Finset.mem_univ j)
  obtain ⟨j₀, -, hj₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun j ↦ inner ℝ u (h j))
  have hsup_eq : (ProperCone.fgSpan h).sphereSupport u = m := by
    refine le_antisymm ((sphereSupport_le_iff hQ).mpr fun v hv ↦ ?_) ?_
    · obtain ⟨lam, hlam, rfl⟩ := mem_fgSpan_iff.mp (mem_unitSection_iff.mp hv).1
      have hnv : ‖∑ j, lam j • h j‖ = 1 := (mem_unitSection_iff.mp hv).2
      have hsum_ge : 1 ≤ ∑ j, lam j := by
        calc (1 : ℝ) = ‖∑ j, lam j • h j‖ := hnv.symm
          _ ≤ ∑ j, ‖lam j • h j‖ := norm_sum_le _ _
          _ = ∑ j, lam j := Finset.sum_congr rfl fun j _ ↦ by
            rw [norm_smul, Real.norm_of_nonneg (hlam j), hunit j, mul_one]
      have hstep₁ : inner ℝ u (∑ j, lam j • h j) ≤ (∑ j, lam j) * m := by
        rw [inner_sum, Finset.sum_mul]
        exact Finset.sum_le_sum fun j _ ↦ by
          rw [real_inner_smul_right]; exact mul_le_mul_of_nonneg_left (hj_le j) (hlam j)
      have hstep₂ : (∑ j, lam j) * m ≤ 1 * m := mul_le_mul_of_nonpos_right hsum_ge hm.le
      linarith
    · rw [show m = inner ℝ u (h j₀) from hj₀]
      exact inner_le_sphereSupport (mem_unitSection_iff.mpr ⟨gen_mem_fgSpan h j₀, hunit j₀⟩)
  ext v
  simp only [mem_sphereProj_iff_inner_eq_sphereSupport, mem_unitSection_iff, hsup_eq, Set.mem_image]
  constructor
  · rintro ⟨⟨hvQ, hnv⟩, hinner⟩
    obtain ⟨lam, hlam, rfl⟩ := mem_fgSpan_iff.mp hvQ
    have hsum_ge : 1 ≤ ∑ j, lam j := by
      calc (1 : ℝ) = ‖∑ j, lam j • h j‖ := hnv.symm
        _ ≤ ∑ j, ‖lam j • h j‖ := norm_sum_le _ _
        _ = ∑ j, lam j := Finset.sum_congr rfl fun j _ ↦ by
          rw [norm_smul, Real.norm_of_nonneg (hlam j), hunit j, mul_one]
    have hstep₁ : m ≤ (∑ j, lam j) * m := by
      calc m = inner ℝ u (∑ j, lam j • h j) := hinner.symm
        _ ≤ (∑ j, lam j) * m := by
          rw [inner_sum, Finset.sum_mul]
          exact Finset.sum_le_sum fun j _ ↦ by
            rw [real_inner_smul_right]; exact mul_le_mul_of_nonneg_left (hj_le j) (hlam j)
    have hsum_le : ∑ j, lam j ≤ 1 := by nlinarith
    have hsum_one : ∑ j, lam j = 1 := le_antisymm hsum_le hsum_ge
    have hdiff_zero : ∑ j : ι, lam j * (m - inner ℝ u (h j)) = 0 := by
      have h1 : ∑ j : ι, lam j * m - ∑ j : ι, lam j * inner ℝ u (h j) = 0 := by
        rw [← Finset.sum_mul, hsum_one, one_mul]
        rw [inner_sum] at hinner; simp_rw [real_inner_smul_right] at hinner; linarith
      simpa [mul_sub, Finset.sum_sub_distrib] using h1
    have hJ_of_pos : ∀ j, 0 < lam j → j ∈ J := fun j hjpos ↦ by
      have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
        mul_nonneg (hlam k) (sub_nonneg.mpr (hj_le k))).mp hdiff_zero j (Finset.mem_univ j)
      have hsub : m - inner ℝ u (h j) = 0 := (mul_eq_zero.mp hterm).resolve_left hjpos.ne'
      exact show inner ℝ u (h j) = m by linarith
    set w : E := ∑ j, lam j • h j
    have hw_sq : 1 = ∑ j : ι, lam j * inner ℝ w (h j) := by
      have h1 : ‖w‖ ^ 2 = 1 := by rw [hnv, one_pow]
      rw [← real_inner_self_eq_norm_sq] at h1
      conv_lhs at h1 => rw [show w = ∑ j, lam j • h j from rfl]
      rw [inner_sum] at h1; simp_rw [real_inner_smul_right] at h1; exact h1.symm
    have hw_le : ∀ j : ι, inner ℝ w (h j) ≤ 1 := fun j ↦ by
      simpa [hnv, hunit j] using real_inner_le_norm w (h j)
    have hnorm_diff_zero : ∑ j : ι, lam j * (1 - inner ℝ w (h j)) = 0 := by
      simp only [mul_sub, mul_one, Finset.sum_sub_distrib, hsum_one, ← hw_sq, sub_self]
    have hex_pos : ∃ j₁ : ι, 0 < lam j₁ := by
      by_contra hall; push Not at hall
      have h0 : ∑ j : ι, lam j ≤ 0 := Finset.sum_nonpos fun j _ ↦ hall j; linarith
    obtain ⟨j₁, hj₁pos⟩ := hex_pos
    have hj₁_eq : inner ℝ w (h j₁) = 1 := by
      have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
        mul_nonneg (hlam k) (sub_nonneg.mpr (hw_le k))).mp hnorm_diff_zero j₁ (Finset.mem_univ j₁)
      have hsub : 1 - inner ℝ w (h j₁) = 0 := (mul_eq_zero.mp hterm).resolve_left hj₁pos.ne'
      linarith
    have hw_eq : w = h j₁ := by
      have hsq : ‖w - h j₁‖ ^ 2 = 0 := by rw [norm_sub_sq_real, hnv, hunit j₁, hj₁_eq]; ring
      exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))
    exact ⟨j₁, hJ_of_pos j₁ hj₁pos, hw_eq.symm⟩
  · rintro ⟨j, hj, rfl⟩
    exact ⟨⟨gen_mem_fgSpan h j, hunit j⟩, hj⟩

end PolyhedralConeSphere

/-! ### Nontrivial planar witnesses on `EuclideanSpace ℝ (Fin 2)` -/

section PlanarWitnesses

private lemma nonnegOrthant_fin2_eq_fgSpan :
    nonnegOrthant (Fin 2) = fgSpan (fun i : Fin 2 ↦ EuclideanSpace.single i (1 : ℝ)) := by
  ext x; rw [mem_nonnegOrthant_iff, mem_fgSpan_iff]
  refine ⟨fun hx ↦ ⟨fun i ↦ x.ofLp i, hx, ?_⟩, fun ⟨lam, hlam, hx⟩ i ↦ ?_⟩
  · ext k
    simp only [Fin.sum_univ_two, Fin.isValue, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    fin_cases k <;> simp [EuclideanSpace.single]
  · rw [← hx]
    simp only [Fin.sum_univ_two, Fin.isValue, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    fin_cases i <;> simp [EuclideanSpace.single, hlam 0, hlam 1]

private lemma norm_euclideanSpace_single_fin2 (i : Fin 2) :
    ‖(EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
  rw [EuclideanSpace.norm_eq]
  simp only [Fin.sum_univ_two, Fin.isValue, EuclideanSpace.single, Real.norm_eq_abs, sq_abs]
  fin_cases i <;> norm_num

private lemma norm_fin2_three_four : ‖(!₂[3, 4] : EuclideanSpace ℝ (Fin 2))‖ = 5 := by
  rw [EuclideanSpace.norm_eq]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
  rw [show ((3 : ℝ) ^ 2 + (4 : ℝ) ^ 2) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- Positive `Fin 2` witness: `!₂[3, 4] ∉ (ProperCone.nonnegOrthant (Fin 2)).polar`. -/
theorem nonnegOrthant_fin2_notMem_polar_witness :
    (!₂[3, 4] : EuclideanSpace ℝ (Fin 2)) ∉ (nonnegOrthant (Fin 2)).polar := by
  intro hpol
  have hle := mem_polar_iff.mp hpol !₂[1, 0] (by intro i; fin_cases i <;> norm_num)
  simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, RCLike.conj_to_real,
    Matrix.cons_val_zero, Matrix.cons_val_one] at hle
  linarith

/-- Positive `Fin 2` witness outside the polar cone: for `Q = ProperCone.nonnegOrthant (Fin 2)`
and `u = !₂[3, 4]`, `Q.sphereProj u = {!₂[3 / 5, 4 / 5]}`. -/
theorem nonnegOrthant_fin2_sphereProj_pos_witness :
    (nonnegOrthant (Fin 2)).sphereProj (!₂[3, 4] : EuclideanSpace ℝ (Fin 2)) =
      {(!₂[3 / 5, 4 / 5] : EuclideanSpace ℝ (Fin 2))} := by
  have hproj : (nonnegOrthant (Fin 2)).proj (!₂[3, 4] : EuclideanSpace ℝ (Fin 2)) = !₂[3, 4] :=
    proj_of_mem (by intro i; fin_cases i <;> norm_num)
  rw [sphereProj_of_notMem_polar nonnegOrthant_fin2_notMem_polar_witness, hproj,
    norm_fin2_three_four]
  congr 1; ext i; fin_cases i <;> norm_num

/-- Positive `Fin 2` support value witness: `(nonnegOrthant (Fin 2)).sphereSupport !₂[3, 4] = 5`. -/
theorem nonnegOrthant_fin2_sphereSupport_pos_witness :
    (nonnegOrthant (Fin 2)).sphereSupport (!₂[3, 4] : EuclideanSpace ℝ (Fin 2)) = 5 := by
  have hproj : (nonnegOrthant (Fin 2)).proj (!₂[3, 4] : EuclideanSpace ℝ (Fin 2)) = !₂[3, 4] :=
    proj_of_mem (by intro i; fin_cases i <;> norm_num)
  rw [sphereSupport_of_notMem_polar nonnegOrthant_fin2_notMem_polar_witness, hproj,
    norm_fin2_three_four]

/-- Positive `Fin 2` subdifferential witness outside the polar cone: at `u = !₂[3, 4]`, the
subdifferential of `(nonnegOrthant (Fin 2)).sphereSupport` is `{!₂[3 / 5, 4 / 5]}`. -/
theorem nonnegOrthant_fin2_subdifferential_pos_witness :
    TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2)))
        (fun x ↦ ((nonnegOrthant (Fin 2)).sphereSupport x : EReal)) !₂[3, 4] =
      {(!₂[3 / 5, 4 / 5] : EuclideanSpace ℝ (Fin 2))} := by
  have hproj : (nonnegOrthant (Fin 2)).proj (!₂[3, 4] : EuclideanSpace ℝ (Fin 2)) = !₂[3, 4] :=
    proj_of_mem (by intro i; fin_cases i <;> norm_num)
  rw [subdifferential_sphereSupport_of_notMem_polar nonnegOrthant_fin2_notMem_polar_witness, hproj,
    norm_fin2_three_four]
  congr 1; ext i; fin_cases i <;> norm_num

/-- Negative `Fin 2` witness: `!₂[-1, -1] ∈ (ProperCone.nonnegOrthant (Fin 2)).polar`. -/
theorem nonnegOrthant_fin2_mem_polar_witness :
    (!₂[-1, -1] : EuclideanSpace ℝ (Fin 2)) ∈ (nonnegOrthant (Fin 2)).polar := by
  rw [mem_polar_iff]; intro x hx
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, RCLike.conj_to_real, Matrix.cons_val_zero, Matrix.cons_val_one,
    Fin.isValue]
  linarith [hx 0, hx 1]

/-- Negative `Fin 2` witness inside the polar cone: for `Q = ProperCone.nonnegOrthant (Fin 2)` and
`u = !₂[-1, -1]`, `Q.sphereProj u = {!₂[1, 0], !₂[0, 1]}` (multi-valued). -/
theorem nonnegOrthant_fin2_sphereProj_neg_witness :
    (nonnegOrthant (Fin 2)).sphereProj (!₂[-1, -1] : EuclideanSpace ℝ (Fin 2)) =
      {(!₂[1, 0] : EuclideanSpace ℝ (Fin 2)), !₂[0, 1]} := by
  let e : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun i ↦ EuclideanSpace.single i (1 : ℝ)
  have hinner : ∀ j : Fin 2, inner ℝ (!₂[-1, -1] : EuclideanSpace ℝ (Fin 2)) (e j) = -1 := by
    intro j; fin_cases j <;> simp [e, EuclideanSpace.inner_single_right]
  have hm : Finset.univ.sup' Finset.univ_nonempty
      (fun j : Fin 2 ↦ inner ℝ (!₂[-1, -1] : EuclideanSpace ℝ (Fin 2)) (e j)) = -1 := by
    simp [hinner]
  rw [nonnegOrthant_fin2_eq_fgSpan,
    sphereProj_fgSpan_of_neg norm_euclideanSpace_single_fin2 (by rw [hm]; norm_num), hm]
  have hJ :
      {j : Fin 2 | inner ℝ (!₂[-1, -1] : EuclideanSpace ℝ (Fin 2)) (e j) = -1} = Set.univ := by
    ext j; simp [hinner j]
  change (fun i : Fin 2 ↦ e i) '' _ = _
  rw [hJ, Set.image_univ]
  have he0 : e 0 = (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)) := by ext i; fin_cases i <;> simp [e]
  have he1 : e 1 = (!₂[0, 1] : EuclideanSpace ℝ (Fin 2)) := by ext i; fin_cases i <;> simp [e]
  ext x
  simp only [Set.mem_range, Fin.exists_fin_two, Set.mem_insert_iff, Set.mem_singleton_iff]
  exact ⟨by rintro (rfl | rfl) <;> [exact Or.inl he0; exact Or.inr he1],
    by rintro (rfl | rfl) <;> [exact Or.inl he0; exact Or.inr he1]⟩

/-- Inside the polar cone at `u = !₂[-1, -1]`, the subdifferential of
`(nonnegOrthant (Fin 2)).sphereSupport` is `convexHull ℝ {!₂[1, 0], !₂[0, 1]}`. -/
theorem nonnegOrthant_fin2_subdifferential_neg_witness :
    TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2)))
        (fun x ↦ ((nonnegOrthant (Fin 2)).sphereSupport x : EReal)) !₂[-1, -1] =
      convexHull ℝ {(!₂[1, 0] : EuclideanSpace ℝ (Fin 2)), !₂[0, 1]} := by
  have hne : nonnegOrthant (Fin 2) ≠ ⊥ := by
    rw [nonnegOrthant_fin2_eq_fgSpan]
    exact fgSpan_ne_bot_of_forall_norm_eq_one norm_euclideanSpace_single_fin2
  rw [subdifferential_sphereSupport_eq_convexHull_sphereProj hne,
    nonnegOrthant_fin2_sphereProj_neg_witness]

/-- Non-singleton subdifferential witness at `u = !₂[-1, -1]`: `!₂[1 / 2, 1 / 2]` belongs to
`TauCeti.subdifferential (innerₗ _) (fun x ↦ ((nonnegOrthant (Fin 2)).sphereSupport x : EReal))`
at `!₂[-1, -1]` but not to `(nonnegOrthant (Fin 2)).sphereProj !₂[-1, -1]`. -/
theorem nonnegOrthant_fin2_subdifferential_non_singleton_witness :
    (!₂[1 / 2, 1 / 2] : EuclideanSpace ℝ (Fin 2)) ∈
      TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2)))
        (fun x ↦ ((nonnegOrthant (Fin 2)).sphereSupport x : EReal)) !₂[-1, -1] ∧
      (!₂[1 / 2, 1 / 2] : EuclideanSpace ℝ (Fin 2)) ∉
        (nonnegOrthant (Fin 2)).sphereProj !₂[-1, -1] := by
  rw [nonnegOrthant_fin2_subdifferential_neg_witness, nonnegOrthant_fin2_sphereProj_neg_witness]
  refine ⟨?_, ?_⟩
  · have hcomb : (1 / 2 : ℝ) • (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)) +
        (1 / 2 : ℝ) • (!₂[0, 1] : EuclideanSpace ℝ (Fin 2)) = !₂[1 / 2, 1 / 2] := by
      ext i; fin_cases i <;> norm_num
    rw [← hcomb]
    exact (convex_convexHull ℝ _ (subset_convexHull ℝ _ (by simp))
      (subset_convexHull ℝ _ (by simp)) (by norm_num) (by norm_num) (by norm_num))
  · rintro (h | h) <;>
      have hc := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) h <;> norm_num at hc

end PlanarWitnesses

end ProperCone
