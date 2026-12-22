module

public import PaperLib.Topology.Grassmannian.GapMetric
public import PaperLib.Topology.MetricSpace.ProductBoxDimension

/-!
# Affine Grassmannians, Standard-Form Coordinates, and Geometric Separation

This module develops the canonical metric carrier `EuclideanGeometry.AffineGrassmannian d k` of
nonempty `k`-dimensional affine subspaces of `EuclideanSpace ℝ (Fin d)`, equipped with the `d₁`
product metric `dist L₁ L₂ = ‖L₁.directionProj - L₂.directionProj‖ + ‖L₁.basePoint - L₂.basePoint‖`
combining the Kato projection-gap metric on directions and the Euclidean distance between canonical
orthogonal basepoints.

## Main declarations

* `EuclideanGeometry.AffineGrassmannian`: nonempty `k`-dimensional affine subspaces of
  `EuclideanSpace ℝ (Fin d)` with `SetLike` membership.
* `EuclideanGeometry.AffineGrassmannian.direction`, `directionProj`, `directionGrassmannian`,
  `basePoint`, `mkOfDirectionPoint`: standard-form decomposition `L = V + a` with `a ∈ Vᗮ`,
  canonical constructor, and uniqueness (`basePoint_unique`, `mem_iff_standardForm`,
  `ext_standardForm`).
* `EuclideanGeometry.AffineGrassmannian.instMetricSpace`, `dist_eq`, `dist_eq_gapDist_add`,
  `isometry_toProd`, `instProperSpace`, `instCompleteSpace`: canonical `d₁` metric space, isometric
  embedding onto the closed projection-kernel locus in `WithGap ℝ k d × EuclideanSpace ℝ (Fin d)`,
  metric properness, and completeness.
* `EuclideanGeometry.AffineGrassmannian.mapLinearIsometryEquiv`, `translate`,
  `isometry_mapLinearIsometryEquiv`, `biLipschitzWith_translate`: linear-isometry and bi-Lipschitz
  translation actions on `AffineGrassmannian d k`.
* `EuclideanGeometry.AffineGrassmannian.norm_basePoint_sub_le`,
  `EuclideanGeometry.norm_starProjection_span_sub_eq_sqrt`,
  `EuclideanGeometry.AffineGrassmannian.exists_unitDir_of_affineLine`,
  `EuclideanGeometry.AffineGrassmannian.dist_le_of_mem_mem_of_sep`: basepoint and two-point
  line separation estimates.
* `EuclideanGeometry.AffineGrassmannian.planarXAxis`, `planarYAxis`, `planarHorizontalLineOne`:
  planar line witnesses in `AffineGrassmannian 2 1` and non-isometry witness for translation.

## References

* Jonathan M. Fraser, *On variants of the Furstenberg set problem*, arXiv:2409.03678 (2024)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open Module Set
open scoped InnerProductSpace

namespace EuclideanGeometry

noncomputable section

/-! ### 1. Affine Grassmannian carrier and standard-form representation -/

/-- The affine Grassmannian of nonempty `k`-dimensional affine subspaces of
`EuclideanSpace ℝ (Fin d)`. -/
@[ext]
structure AffineGrassmannian (d k : ℕ) where
  /-- The underlying affine subspace of `EuclideanSpace ℝ (Fin d)`. -/
  toAffineSubspace : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d))
  /-- Proof that the affine subspace is nonempty. -/
  nonempty : (toAffineSubspace : Set (EuclideanSpace ℝ (Fin d))).Nonempty
  /-- The linear direction of the affine subspace has dimension `k`. -/
  finrank_direction : Module.finrank ℝ toAffineSubspace.direction = k

namespace AffineGrassmannian

section StandardForm

variable {d k : ℕ}

instance instSetLike : SetLike (AffineGrassmannian d k) (EuclideanSpace ℝ (Fin d)) where
  coe L := (L.toAffineSubspace : Set (EuclideanSpace ℝ (Fin d)))
  coe_injective _ _ h := AffineGrassmannian.ext (AffineSubspace.coe_injective h)

/-- Coercing `L.toAffineSubspace` to a set agrees with coercing `L` to a set. -/
@[simp] theorem coe_toAffineSubspace (L : AffineGrassmannian d k) :
    (L.toAffineSubspace : Set (EuclideanSpace ℝ (Fin d))) = L := rfl

/-- Membership in `L.toAffineSubspace` coincides with membership in `L`. -/
@[simp] theorem mem_toAffineSubspace {L : AffineGrassmannian d k} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ L.toAffineSubspace ↔ x ∈ L := Iff.rfl

/-- Every element of `AffineGrassmannian d k` is nonempty as a subset of `ℝ^d`. -/
theorem coe_nonempty (L : AffineGrassmannian d k) :
    (L : Set (EuclideanSpace ℝ (Fin d))).Nonempty := L.nonempty

/-- The underlying `AffineSubspace` of `L : AffineGrassmannian d k` is nonempty as a subtype. -/
theorem nonempty_toAffineSubspace (L : AffineGrassmannian d k) : Nonempty L.toAffineSubspace :=
  L.nonempty.to_subtype

/-- The linear direction subspace `V ⊆ EuclideanSpace ℝ (Fin d)` of `L`. -/
def direction (L : AffineGrassmannian d k) : Submodule ℝ (EuclideanSpace ℝ (Fin d)) :=
  L.toAffineSubspace.direction

/-- Definitional unfolding of `AffineGrassmannian.direction`. -/
theorem direction_def (L : AffineGrassmannian d k) :
    L.direction = L.toAffineSubspace.direction := rfl

/-- The direction subspace of `L : AffineGrassmannian d k` has dimension `k`. -/
@[simp] theorem finrank_direction_eq (L : AffineGrassmannian d k) :
    Module.finrank ℝ L.direction = k := L.finrank_direction

/-- The orthogonal projection onto the direction subspace `L.direction`. -/
def directionProj (L : AffineGrassmannian d k) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) := L.direction.starProjection

/-- Definitional unfolding of `AffineGrassmannian.directionProj`. -/
theorem directionProj_def (L : AffineGrassmannian d k) :
    L.directionProj = L.direction.starProjection := rfl

/-- Canonical transfer from a `k`-dimensional subspace `V ⊆ EuclideanSpace ℝ (Fin d)` to
`TauCeti.finiteGrassmannian.WithGap ℝ k d`. -/
def toDirectionGrassmannian (V : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
    (hV : Module.finrank ℝ V = k) : TauCeti.finiteGrassmannian.WithGap ℝ k d :=
  TauCeti.finiteGrassmannian.toWithGap
    ⟨V.comap (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm.toLinearMap, by
      rw [Submodule.comap_equiv_eq_map_symm, LinearEquiv.symm_symm]
      exact ((WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).finrank_map_eq V).trans hV⟩

/-- Definitional unfolding of `AffineGrassmannian.toDirectionGrassmannian`. -/
theorem toDirectionGrassmannian_def (V : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
    (hV : Module.finrank ℝ V = k) :
    toDirectionGrassmannian V hV =
      TauCeti.finiteGrassmannian.toWithGap
        ⟨V.comap (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm.toLinearMap, by
          rw [Submodule.comap_equiv_eq_map_symm, LinearEquiv.symm_symm]
          exact ((WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).finrank_map_eq V).trans hV⟩ := rfl

/-- Transporting `ofWithGap (toDirectionGrassmannian V hV)` back to `EuclideanSpace ℝ (Fin d)`
recovers `V`. -/
@[simp, grind =] theorem toEuclidean_ofWithGap_toDirectionGrassmannian
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin d))) (hV : Module.finrank ℝ V = k) :
    (TauCeti.finiteGrassmannian.ofWithGap (toDirectionGrassmannian V hV)).toEuclidean = V := by
  ext x; rw [TauCeti.finiteGrassmannian.mem_toEuclidean, toDirectionGrassmannian,
    TauCeti.finiteGrassmannian.ofWithGap_toWithGap]; rfl

/-- The Grassmannian projection operator associated to `toDirectionGrassmannian V hV` is
`V.starProjection`. -/
@[simp, grind =] theorem starProjectionMap_ofWithGap_toDirectionGrassmannian
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin d))) (hV : Module.finrank ℝ V = k) :
    TauCeti.finiteGrassmannian.starProjectionMap
        (TauCeti.finiteGrassmannian.ofWithGap (toDirectionGrassmannian V hV)) =
      V.starProjection := by
  rw [TauCeti.finiteGrassmannian.starProjectionMap_def,
    toEuclidean_ofWithGap_toDirectionGrassmannian]

/-- Equality criterion for `toDirectionGrassmannian`. -/
theorem toDirectionGrassmannian_eq_iff {V₁ V₂ : Submodule ℝ (EuclideanSpace ℝ (Fin d))}
    (h₁ : Module.finrank ℝ V₁ = k) (h₂ : Module.finrank ℝ V₂ = k) :
    toDirectionGrassmannian V₁ h₁ = toDirectionGrassmannian V₂ h₂ ↔ V₁ = V₂ := by
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; rfl⟩
  have h' := congrArg (fun W ↦ (TauCeti.finiteGrassmannian.ofWithGap W).toEuclidean) h
  simpa only [toEuclidean_ofWithGap_toDirectionGrassmannian] using h'

/-- Gap-metric distance between `toDirectionGrassmannian` images equals operator-norm difference
of orthogonal projections. -/
theorem dist_toDirectionGrassmannian {V₁ V₂ : Submodule ℝ (EuclideanSpace ℝ (Fin d))}
    (h₁ : Module.finrank ℝ V₁ = k) (h₂ : Module.finrank ℝ V₂ = k) :
    dist (toDirectionGrassmannian V₁ h₁) (toDirectionGrassmannian V₂ h₂) =
      ‖V₁.starProjection - V₂.starProjection‖ := by
  rw [TauCeti.finiteGrassmannian.dist_withGap, TauCeti.finiteGrassmannian.gapDist_eq_norm_sub,
    starProjectionMap_ofWithGap_toDirectionGrassmannian,
    starProjectionMap_ofWithGap_toDirectionGrassmannian]

/-- Applying `toDirectionGrassmannian` to `(ofWithGap W).toEuclidean` recovers `W`. -/
@[simp] theorem toDirectionGrassmannian_ofWithGap (W : TauCeti.finiteGrassmannian.WithGap ℝ k d) :
    toDirectionGrassmannian (TauCeti.finiteGrassmannian.ofWithGap W).toEuclidean
        (TauCeti.finiteGrassmannian.finrank_toEuclidean _) = W := by
  apply TauCeti.finiteGrassmannian.ofWithGap.injective
  apply TauCeti.finiteGrassmannian.toEuclidean_injective
  rw [toEuclidean_ofWithGap_toDirectionGrassmannian]

/-- The direction of `L : AffineGrassmannian d k` in `TauCeti.finiteGrassmannian.WithGap ℝ k d`.
-/
def directionGrassmannian (L : AffineGrassmannian d k) :
    TauCeti.finiteGrassmannian.WithGap ℝ k d :=
  toDirectionGrassmannian L.direction L.finrank_direction_eq

/-- Definitional unfolding of `AffineGrassmannian.directionGrassmannian`. -/
theorem directionGrassmannian_def (L : AffineGrassmannian d k) :
    L.directionGrassmannian = toDirectionGrassmannian L.direction L.finrank_direction_eq := rfl

/-- The Euclidean subspace of `ofWithGap L.directionGrassmannian` is `L.direction`. -/
@[simp, grind =] theorem toEuclidean_ofWithGap_directionGrassmannian (L : AffineGrassmannian d k) :
    (TauCeti.finiteGrassmannian.ofWithGap L.directionGrassmannian).toEuclidean = L.direction :=
  toEuclidean_ofWithGap_toDirectionGrassmannian L.direction L.finrank_direction_eq

/-- The Grassmannian projection operator of `L.directionGrassmannian` equals `L.directionProj`. -/
@[simp, grind =] theorem starProjectionMap_ofWithGap_directionGrassmannian
    (L : AffineGrassmannian d k) :
    TauCeti.finiteGrassmannian.starProjectionMap
        (TauCeti.finiteGrassmannian.ofWithGap L.directionGrassmannian) = L.directionProj := by
  rw [directionGrassmannian_def, starProjectionMap_ofWithGap_toDirectionGrassmannian,
    directionProj_def]

/-- Two affine `k`-planes have equal `directionGrassmannian` iff they have equal directions. -/
theorem directionGrassmannian_eq_iff {L₁ L₂ : AffineGrassmannian d k} :
    L₁.directionGrassmannian = L₂.directionGrassmannian ↔ L₁.direction = L₂.direction :=
  toDirectionGrassmannian_eq_iff L₁.finrank_direction_eq L₂.finrank_direction_eq

/-- The canonical orthogonal basepoint `a ∈ L ∩ L.directionᗮ` of `L : AffineGrassmannian d k`. -/
def basePoint (L : AffineGrassmannian d k) : EuclideanSpace ℝ (Fin d) :=
  L.directionᗮ.starProjection L.nonempty.some

/-- Definitional unfolding of `AffineGrassmannian.basePoint`. -/
theorem basePoint_def (L : AffineGrassmannian d k) :
    L.basePoint = L.directionᗮ.starProjection L.nonempty.some := rfl

/-- The canonical orthogonal basepoint `L.basePoint` lies on `L`. -/
theorem basePoint_mem (L : AffineGrassmannian d k) : L.basePoint ∈ L := by
  have hx₀ : L.nonempty.some ∈ L.toAffineSubspace := L.nonempty.some_mem
  have hneg : -L.direction.starProjection L.nonempty.some ∈ L.direction :=
    L.direction.neg_mem (L.direction.starProjection_apply_mem _)
  have hvadd :
      (-L.direction.starProjection L.nonempty.some) +ᵥ L.nonempty.some ∈ L.toAffineSubspace :=
    AffineSubspace.vadd_mem_of_mem_direction hneg hx₀
  rwa [vadd_eq_add, neg_add_eq_sub, ← Submodule.starProjection_orthogonal_val] at hvadd

/-- The canonical orthogonal basepoint `L.basePoint` lies in `L.directionᗮ`. -/
theorem basePoint_mem_orthogonal (L : AffineGrassmannian d k) : L.basePoint ∈ L.directionᗮ :=
  L.directionᗮ.starProjection_apply_mem _

/-- Projecting `L.basePoint` onto `L.direction` yields `0`. -/
@[simp] theorem directionProj_basePoint (L : AffineGrassmannian d k) :
    L.directionProj L.basePoint = 0 := by
  rw [directionProj_def, Submodule.starProjection_apply_eq_zero_iff]
  exact L.basePoint_mem_orthogonal

/-- For any `x ∈ L`, the orthogonal basepoint `L.basePoint` equals `L.directionᗮ.starProjection x`.
-/
theorem basePoint_eq_starProjection_of_mem {L : AffineGrassmannian d k}
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ L) :
    L.basePoint = L.directionᗮ.starProjection x := by
  have hdiff : x - L.nonempty.some ∈ L.direction :=
    AffineSubspace.vsub_mem_direction hx L.nonempty.some_mem
  have hzero : L.directionᗮ.starProjection (x - L.nonempty.some) = 0 := by
    rw [Submodule.starProjection_apply_eq_zero_iff, Submodule.orthogonal_orthogonal]; exact hdiff
  rw [map_sub, sub_eq_zero] at hzero; exact hzero.symm.trans rfl

/-- Uniqueness of the standard-form basepoint: any `a ∈ L ∩ L.directionᗮ` equals `L.basePoint`. -/
theorem basePoint_unique {L : AffineGrassmannian d k} {a : EuclideanSpace ℝ (Fin d)}
    (haL : a ∈ L) (ha_orth : a ∈ L.directionᗮ) : a = L.basePoint := by
  rw [basePoint_eq_starProjection_of_mem haL]
  exact (Submodule.starProjection_eq_self_iff.mpr ha_orth).symm

/-- Standard-form membership characterization: `x ∈ L ↔ x - L.basePoint ∈ L.direction`. -/
theorem mem_iff_standardForm {L : AffineGrassmannian d k} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ L ↔ x - L.basePoint ∈ L.direction := by
  rw [← mem_toAffineSubspace, ← AffineSubspace.vsub_right_mem_direction_iff_mem L.basePoint_mem x,
    vsub_eq_sub, direction_def]

/-- Orthogonal-projection membership characterization:
`x ∈ L ↔ L.directionᗮ.starProjection x = L.basePoint`. -/
theorem mem_iff_starProjection_orthogonal {L : AffineGrassmannian d k}
    {x : EuclideanSpace ℝ (Fin d)} : x ∈ L ↔ L.directionᗮ.starProjection x = L.basePoint := by
  rw [mem_iff_standardForm]
  nth_rw 1 [← Submodule.orthogonal_orthogonal (K := L.direction)]
  rw [← Submodule.starProjection_apply_eq_zero_iff, map_sub, sub_eq_zero,
    Submodule.starProjection_eq_self_iff.mpr L.basePoint_mem_orthogonal]

/-- Standard-form extensionality: two affine `k`-planes with equal direction subspace and equal
orthogonal basepoint are equal. -/
theorem ext_standardForm {L₁ L₂ : AffineGrassmannian d k}
    (hdir : L₁.direction = L₂.direction) (hbase : L₁.basePoint = L₂.basePoint) : L₁ = L₂ :=
  AffineGrassmannian.ext <| AffineSubspace.ext_of_direction_eq hdir
    ⟨L₁.basePoint, L₁.basePoint_mem, hbase ▸ L₂.basePoint_mem⟩

/-- Constructs an affine `k`-plane from a `k`-dimensional direction subspace `V` and a point `p`.
-/
def mkOfDirectionPoint (V : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
    (hV : Module.finrank ℝ V = k) (p : EuclideanSpace ℝ (Fin d)) : AffineGrassmannian d k where
  toAffineSubspace := AffineSubspace.mk' p V
  nonempty := AffineSubspace.mk'_nonempty p V
  finrank_direction := by rw [AffineSubspace.direction_mk']; exact hV

/-- Definitional unfolding of `AffineGrassmannian.mkOfDirectionPoint`. -/
theorem mkOfDirectionPoint_def (V : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
    (hV : Module.finrank ℝ V = k) (p : EuclideanSpace ℝ (Fin d)) :
    mkOfDirectionPoint V hV p =
      ⟨AffineSubspace.mk' p V, AffineSubspace.mk'_nonempty p V, by
        rw [AffineSubspace.direction_mk']; exact hV⟩ := rfl

/-- The direction subspace of `mkOfDirectionPoint V hV p` is `V`. -/
@[simp, grind =] theorem direction_mkOfDirectionPoint (V : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
    (hV : Module.finrank ℝ V = k) (p : EuclideanSpace ℝ (Fin d)) :
    (mkOfDirectionPoint V hV p).direction = V := by
  rw [direction_def, mkOfDirectionPoint_def, AffineSubspace.direction_mk']

/-- The direction projection of `mkOfDirectionPoint V hV p` is `V.starProjection`. -/
@[simp, grind =] theorem directionProj_mkOfDirectionPoint
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin d))) (hV : Module.finrank ℝ V = k)
    (p : EuclideanSpace ℝ (Fin d)) :
    (mkOfDirectionPoint V hV p).directionProj = V.starProjection := by
  rw [directionProj_def, direction_mkOfDirectionPoint]

/-- The Grassmannian direction of `mkOfDirectionPoint V hV p` is `toDirectionGrassmannian V hV`.
-/
@[simp, grind =] theorem directionGrassmannian_mkOfDirectionPoint
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin d))) (hV : Module.finrank ℝ V = k)
    (p : EuclideanSpace ℝ (Fin d)) :
    (mkOfDirectionPoint V hV p).directionGrassmannian = toDirectionGrassmannian V hV := by
  rw [directionGrassmannian_def, toDirectionGrassmannian_eq_iff, direction_mkOfDirectionPoint]

/-- Membership characterization for `mkOfDirectionPoint V hV p`. -/
@[simp, grind =] theorem mem_mkOfDirectionPoint_iff (V : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
    (hV : Module.finrank ℝ V = k) (p x : EuclideanSpace ℝ (Fin d)) :
    x ∈ mkOfDirectionPoint V hV p ↔ x - p ∈ V := by
  rw [← mem_toAffineSubspace, mkOfDirectionPoint_def, AffineSubspace.mem_mk', vsub_eq_sub]

/-- The defining point `p` belongs to `mkOfDirectionPoint V hV p`. -/
theorem point_mem_mkOfDirectionPoint (V : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
    (hV : Module.finrank ℝ V = k) (p : EuclideanSpace ℝ (Fin d)) :
    p ∈ mkOfDirectionPoint V hV p := by
  rw [mem_mkOfDirectionPoint_iff, sub_self]; exact V.zero_mem

/-- The orthogonal basepoint of `mkOfDirectionPoint V hV p` is `Vᗮ.starProjection p`. -/
@[simp, grind =] theorem basePoint_mkOfDirectionPoint (V : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
    (hV : Module.finrank ℝ V = k) (p : EuclideanSpace ℝ (Fin d)) :
    (mkOfDirectionPoint V hV p).basePoint = Vᗮ.starProjection p := by
  rw [basePoint_eq_starProjection_of_mem (point_mem_mkOfDirectionPoint V hV p),
    direction_mkOfDirectionPoint]

/-- Reconstructing `L` from `L.direction` and `L.basePoint` recovers `L`. -/
@[simp] theorem mkOfDirectionPoint_standardForm (L : AffineGrassmannian d k) :
    mkOfDirectionPoint L.direction L.finrank_direction_eq L.basePoint = L :=
  ext_standardForm (direction_mkOfDirectionPoint _ _ _)
    (by simp [Submodule.starProjection_eq_self_iff.mpr L.basePoint_mem_orthogonal])

end StandardForm

/-! ### 2. Canonical `d₁` metric space, properness, and completeness -/

section MetricSpace

variable {d k : ℕ}

/-- The canonical `d₁` metric on `AffineGrassmannian d k`:
`dist L₁ L₂ = ‖L₁.directionProj - L₂.directionProj‖ + ‖L₁.basePoint - L₂.basePoint‖`. -/
instance instMetricSpace : MetricSpace (AffineGrassmannian d k) where
  dist L₁ L₂ := ‖L₁.directionProj - L₂.directionProj‖ + ‖L₁.basePoint - L₂.basePoint‖
  dist_self L := by simp
  dist_comm L₁ L₂ := by
    rw [norm_sub_rev L₁.directionProj L₂.directionProj, norm_sub_rev L₁.basePoint L₂.basePoint]
  dist_triangle L₁ L₂ L₃ := by
    linarith [norm_sub_le_norm_sub_add_norm_sub L₁.directionProj L₂.directionProj L₃.directionProj,
      norm_sub_le_norm_sub_add_norm_sub L₁.basePoint L₂.basePoint L₃.basePoint]
  eq_of_dist_eq_zero {L₁ L₂} h := by
    have hdir0 : ‖L₁.directionProj - L₂.directionProj‖ = 0 :=
      le_antisymm (by linarith [norm_nonneg (L₁.basePoint - L₂.basePoint)]) (norm_nonneg _)
    have hbase0 : ‖L₁.basePoint - L₂.basePoint‖ = 0 :=
      le_antisymm (by linarith [norm_nonneg (L₁.directionProj - L₂.directionProj)]) (norm_nonneg _)
    have hP : L₁.directionProj = L₂.directionProj := sub_eq_zero.mp (norm_eq_zero.mp hdir0)
    have ha : L₁.basePoint = L₂.basePoint := sub_eq_zero.mp (norm_eq_zero.mp hbase0)
    have hdir : L₁.direction = L₂.direction := by
      rw [← L₁.direction.range_starProjection, ← L₂.direction.range_starProjection,
        ← directionProj_def, ← directionProj_def, hP]
    exact ext_standardForm hdir ha

/-- Distance formula on `AffineGrassmannian d k`. -/
theorem dist_eq (L₁ L₂ : AffineGrassmannian d k) :
    dist L₁ L₂ = ‖L₁.directionProj - L₂.directionProj‖ + ‖L₁.basePoint - L₂.basePoint‖ := rfl

/-- Distance formula in terms of `TauCeti.finiteGrassmannian.gapDist` and orthogonal basepoints.
-/
theorem dist_eq_gapDist_add (L₁ L₂ : AffineGrassmannian d k) :
    dist L₁ L₂ =
      TauCeti.finiteGrassmannian.gapDist
          (TauCeti.finiteGrassmannian.ofWithGap L₁.directionGrassmannian)
          (TauCeti.finiteGrassmannian.ofWithGap L₂.directionGrassmannian) +
        ‖L₁.basePoint - L₂.basePoint‖ := by
  rw [dist_eq, TauCeti.finiteGrassmannian.gapDist_eq_norm_sub,
    starProjectionMap_ofWithGap_directionGrassmannian,
    starProjectionMap_ofWithGap_directionGrassmannian]

/-- The direction distance is bounded above by the `d₁` distance. -/
theorem dist_directionGrassmannian_le (L₁ L₂ : AffineGrassmannian d k) :
    dist L₁.directionGrassmannian L₂.directionGrassmannian ≤ dist L₁ L₂ := by
  rw [dist_eq_gapDist_add, TauCeti.finiteGrassmannian.dist_withGap]
  exact le_add_of_nonneg_right (norm_nonneg _)

/-- The basepoint distance is bounded above by the `d₁` distance. -/
theorem dist_basePoint_le (L₁ L₂ : AffineGrassmannian d k) :
    dist L₁.basePoint L₂.basePoint ≤ dist L₁ L₂ := by
  rw [dist_eq, dist_eq_norm]; exact le_add_of_nonneg_left (norm_nonneg _)

/-- The standard-form embedding `L ↦ (L.directionGrassmannian, L.basePoint)` is an isometry
into the `ℓ¹` sum product metric `@Metric.sumProdMetricSpace` on
`WithGap ℝ k d × EuclideanSpace ℝ (Fin d)`. -/
theorem isometry_toProd :
    @Isometry (AffineGrassmannian d k)
      (TauCeti.finiteGrassmannian.WithGap ℝ k d × EuclideanSpace ℝ (Fin d))
      inferInstance (Metric.sumProdMetricSpace _ _).toPseudoEMetricSpace
      (fun L ↦ (L.directionGrassmannian, L.basePoint)) := by
  refine @Isometry.of_dist_eq _ _ inferInstance
    (Metric.sumProdMetricSpace _ _).toPseudoMetricSpace _ fun L₁ L₂ ↦ ?_
  rw [Metric.sumProdMetricSpace_toPseudoMetricSpace, Metric.sumProdPseudoMetricSpace_dist,
    dist_eq_gapDist_add, TauCeti.finiteGrassmannian.dist_withGap, dist_eq_norm]

/-- The image of `L ↦ (L.directionGrassmannian, L.basePoint)` is the kernel locus
`{(V, a) | starProjectionMap (ofWithGap V) a = 0}`. -/
theorem range_toProd_eq :
    Set.range (fun L : AffineGrassmannian d k ↦ (L.directionGrassmannian, L.basePoint)) =
      {p : TauCeti.finiteGrassmannian.WithGap ℝ k d × EuclideanSpace ℝ (Fin d) |
        TauCeti.finiteGrassmannian.starProjectionMap
          (TauCeti.finiteGrassmannian.ofWithGap p.1) p.2 = 0} := by
  ext ⟨V, a⟩; simp only [Set.mem_range, Set.mem_ofPred_eq]; constructor
  · rintro ⟨L, hL⟩; obtain ⟨rfl, rfl⟩ := Prod.mk.inj hL
    rw [starProjectionMap_ofWithGap_directionGrassmannian]; exact L.directionProj_basePoint
  · intro ha; let W := (TauCeti.finiteGrassmannian.ofWithGap V).toEuclidean
    have hW : Module.finrank ℝ W = k := TauCeti.finiteGrassmannian.finrank_toEuclidean _
    refine ⟨mkOfDirectionPoint W hW a, Prod.ext ?_ ?_⟩
    · rw [directionGrassmannian_mkOfDirectionPoint, toDirectionGrassmannian_ofWithGap]
    · rw [basePoint_mkOfDirectionPoint, Submodule.starProjection_orthogonal_val]
      have haW : W.starProjection a = 0 := by
        rwa [← TauCeti.finiteGrassmannian.starProjectionMap_def]
      rw [haW, sub_zero]

/-- The image of the standard-form embedding is closed in
`TauCeti.finiteGrassmannian.WithGap ℝ k d × EuclideanSpace ℝ (Fin d)`. -/
theorem isClosed_range_toProd :
    IsClosed
      (Set.range (fun L : AffineGrassmannian d k ↦ (L.directionGrassmannian, L.basePoint))) := by
  rw [range_toProd_eq]
  have hcont_proj : Continuous (fun p : TauCeti.finiteGrassmannian.WithGap ℝ k d ×
      EuclideanSpace ℝ (Fin d) ↦
      TauCeti.finiteGrassmannian.starProjectionMap
        (TauCeti.finiteGrassmannian.ofWithGap p.1)) :=
    TauCeti.finiteGrassmannian.isometry_starProjectionMap_withGap.continuous.comp continuous_fst
  exact isClosed_singleton.preimage (hcont_proj.clm_apply continuous_snd)

/-- Every closed ball in `AffineGrassmannian d k` is compact (`ProperSpace`). -/
noncomputable instance instProperSpace : ProperSpace (AffineGrassmannian d k) where
  isCompact_closedBall L₀ r := by
    let f : AffineGrassmannian d k →
        TauCeti.finiteGrassmannian.WithGap ℝ k d × EuclideanSpace ℝ (Fin d) :=
      fun L ↦ (L.directionGrassmannian, L.basePoint)
    have hclosed_range : IsClosed (Set.range f) := isClosed_range_toProd
    have hcompact_outer : IsCompact (Set.range f ∩ Metric.closedBall (f L₀) r) :=
      (ProperSpace.isCompact_closedBall (f L₀) r).inter_left hclosed_range
    have heq_img : f '' Metric.closedBall L₀ r =
        Set.range f ∩ {p | dist p.1 (f L₀).1 + dist p.2 (f L₀).2 ≤ r} := by
      ext ⟨V, a⟩; constructor
      · rintro ⟨L, hL, hLa⟩; obtain ⟨rfl, rfl⟩ := Prod.mk.inj hLa
        refine ⟨Set.mem_range_self L, ?_⟩
        rwa [Metric.mem_closedBall, dist_eq_gapDist_add,
          ← TauCeti.finiteGrassmannian.dist_withGap, ← dist_eq_norm] at hL
      · rintro ⟨⟨L, hL⟩, hdist⟩; obtain ⟨rfl, rfl⟩ := Prod.mk.inj hL; refine ⟨L, ?_, rfl⟩
        rwa [Metric.mem_closedBall, dist_eq_gapDist_add,
          ← TauCeti.finiteGrassmannian.dist_withGap, ← dist_eq_norm]
    have hclosed_sum : IsClosed {p : TauCeti.finiteGrassmannian.WithGap ℝ k d ×
        EuclideanSpace ℝ (Fin d) | dist p.1 (f L₀).1 + dist p.2 (f L₀).2 ≤ r} :=
      isClosed_le ((continuous_fst.dist continuous_const).add
        (continuous_snd.dist continuous_const)) continuous_const
    have hcompact_img : IsCompact (f '' Metric.closedBall L₀ r) := by
      rw [heq_img]
      refine IsCompact.of_isClosed_subset hcompact_outer (hclosed_range.inter hclosed_sum) ?_
      rintro ⟨V, a⟩ ⟨hmem, hdist⟩; refine ⟨hmem, ?_⟩
      rw [Metric.mem_closedBall, Prod.dist_eq, max_le_iff]
      exact ⟨le_trans (le_add_of_nonneg_right dist_nonneg) hdist,
        le_trans (le_add_of_nonneg_left dist_nonneg) hdist⟩
    have hemb : Topology.IsEmbedding f :=
      @Isometry.isEmbedding _ _ inferInstance
        (Metric.sumProdMetricSpace _ _).toPseudoEMetricSpace f isometry_toProd
    exact hemb.isCompact_iff.mpr hcompact_img

/-- `AffineGrassmannian d k` is a complete metric space. -/
instance instCompleteSpace : CompleteSpace (AffineGrassmannian d k) := inferInstance
end MetricSpace
/-! ### 3. Linear-isometry and translation actions -/
section Actions
variable {d k : ℕ}
/-- Pushforward of an affine `k`-plane `L` along a Euclidean linear isometry equivalence `U`. -/
def mapLinearIsometryEquiv (U : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (L : AffineGrassmannian d k) : AffineGrassmannian d k where
  toAffineSubspace := L.toAffineSubspace.map U.toLinearEquiv.toAffineEquiv.toAffineMap
  nonempty := by
    obtain ⟨x, hx⟩ := L.nonempty; exact ⟨U x, AffineSubspace.mem_map.mpr ⟨x, hx, rfl⟩⟩
  finrank_direction := by
    rw [AffineSubspace.map_direction]
    exact (U.toLinearEquiv.finrank_map_eq _).trans L.finrank_direction

/-- Membership characterization for `mapLinearIsometryEquiv U L`. -/
@[simp, grind =] theorem mem_mapLinearIsometryEquiv_iff
    (U : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (L : AffineGrassmannian d k) (x : EuclideanSpace ℝ (Fin d)) :
    x ∈ mapLinearIsometryEquiv U L ↔ U.symm x ∈ L := by
  change x ∈ L.toAffineSubspace.map U.toLinearEquiv.toAffineEquiv.toAffineMap ↔ _
  rw [AffineSubspace.mem_map]
  exact ⟨fun ⟨y, hy, hyx⟩ ↦ by subst hyx; simpa using hy, fun hx ↦ ⟨U.symm x, hx, by simp⟩⟩

/-- Direction subspace of `mapLinearIsometryEquiv U L`. -/
@[simp, grind =] theorem direction_mapLinearIsometryEquiv
    (U : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (L : AffineGrassmannian d k) :
    (mapLinearIsometryEquiv U L).direction = L.direction.map U.toLinearMap := by
  rw [direction_def]
  change (L.toAffineSubspace.map U.toLinearEquiv.toAffineEquiv.toAffineMap).direction = _
  rw [AffineSubspace.map_direction]; rfl

/-- Direction projection of `mapLinearIsometryEquiv U L` conjugates `L.directionProj` by `U`. -/
theorem directionProj_mapLinearIsometryEquiv
    (U : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (L : AffineGrassmannian d k) :
    (mapLinearIsometryEquiv U L).directionProj =
      U.toContinuousLinearEquiv.toContinuousLinearMap ∘L
        L.directionProj ∘L U.symm.toContinuousLinearEquiv.toContinuousLinearMap := by
  refine ContinuousLinearMap.ext fun y ↦ ?_
  rw [directionProj_def, direction_mapLinearIsometryEquiv]
  exact L.direction.starProjection_map_apply U y

/-- `mapLinearIsometryEquiv U` acts on `directionGrassmannian` by
`TauCeti.finiteGrassmannian.mapLinearIsometryEquiv U`. -/
theorem directionGrassmannian_mapLinearIsometryEquiv
    (U : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (L : AffineGrassmannian d k) :
    (mapLinearIsometryEquiv U L).directionGrassmannian =
      TauCeti.finiteGrassmannian.toWithGap
        (TauCeti.finiteGrassmannian.mapLinearIsometryEquiv U
          (TauCeti.finiteGrassmannian.ofWithGap L.directionGrassmannian)) := by
  apply TauCeti.finiteGrassmannian.ofWithGap.injective
  apply TauCeti.finiteGrassmannian.toEuclidean_injective
  rw [toEuclidean_ofWithGap_directionGrassmannian, TauCeti.finiteGrassmannian.ofWithGap_toWithGap,
    TauCeti.finiteGrassmannian.mapLinearIsometryEquiv_apply,
    TauCeti.finiteGrassmannian.toEuclidean_mapLinearIsometry,
    toEuclidean_ofWithGap_directionGrassmannian, direction_mapLinearIsometryEquiv]; rfl

/-- Orthogonal basepoint of `mapLinearIsometryEquiv U L` equals `U L.basePoint`. -/
@[simp, grind =] theorem basePoint_mapLinearIsometryEquiv
    (U : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (L : AffineGrassmannian d k) : (mapLinearIsometryEquiv U L).basePoint = U L.basePoint := by
  refine (basePoint_unique ?_ ?_).symm
  · rw [mem_mapLinearIsometryEquiv_iff, U.symm_apply_apply]; exact L.basePoint_mem
  · rw [direction_mapLinearIsometryEquiv, Submodule.mem_orthogonal]
    rintro _ ⟨y, hy, rfl⟩; change ⟪U y, U L.basePoint⟫_ℝ = 0
    rw [U.inner_map_map]; exact (Submodule.mem_orthogonal _ _).mp L.basePoint_mem_orthogonal y hy

/-- Applying `mapLinearIsometryEquiv` along the identity linear isometry fixes every plane. -/
@[simp] theorem mapLinearIsometryEquiv_refl (L : AffineGrassmannian d k) :
    mapLinearIsometryEquiv (LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin d))) L = L :=
  SetLike.ext fun x ↦ by rw [mem_mapLinearIsometryEquiv_iff]; rfl

/-- Composition law for `mapLinearIsometryEquiv`. -/
@[simp] theorem mapLinearIsometryEquiv_trans
    (U₁ U₂ : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (L : AffineGrassmannian d k) :
    mapLinearIsometryEquiv U₂ (mapLinearIsometryEquiv U₁ L) =
      mapLinearIsometryEquiv (U₁.trans U₂) L := by ext x; simp

/-- `mapLinearIsometryEquiv U` preserves the `d₁` metric on `AffineGrassmannian d k`. -/
theorem dist_mapLinearIsometryEquiv
    (U : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (L₁ L₂ : AffineGrassmannian d k) :
    dist (mapLinearIsometryEquiv U L₁) (mapLinearIsometryEquiv U L₂) = dist L₁ L₂ := by
  rw [dist_eq_gapDist_add, dist_eq_gapDist_add,
    directionGrassmannian_mapLinearIsometryEquiv, directionGrassmannian_mapLinearIsometryEquiv,
    TauCeti.finiteGrassmannian.ofWithGap_toWithGap,
    TauCeti.finiteGrassmannian.ofWithGap_toWithGap,
    TauCeti.finiteGrassmannian.gapDist_mapLinearIsometryEquiv,
    basePoint_mapLinearIsometryEquiv, basePoint_mapLinearIsometryEquiv, ← map_sub, U.norm_map]

/-- Every Euclidean linear isometry equivalence `U` induces an isometry on
`AffineGrassmannian d k`. -/
theorem isometry_mapLinearIsometryEquiv
    (U : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)) :
    Isometry (mapLinearIsometryEquiv (d := d) (k := k) U) :=
  Isometry.of_dist_eq (dist_mapLinearIsometryEquiv U)

/-- Translation of an affine `k`-plane `L` by a vector `v : EuclideanSpace ℝ (Fin d)`. -/
def translate (v : EuclideanSpace ℝ (Fin d)) (L : AffineGrassmannian d k) :
    AffineGrassmannian d k where
  toAffineSubspace :=
    L.toAffineSubspace.map (AffineEquiv.constVAdd ℝ (EuclideanSpace ℝ (Fin d)) v).toAffineMap
  nonempty := by
    obtain ⟨x, hx⟩ := L.nonempty; exact ⟨v + x, AffineSubspace.mem_map.mpr ⟨x, hx, rfl⟩⟩
  finrank_direction := by
    rw [AffineSubspace.map_direction,
      show (↑(AffineEquiv.constVAdd ℝ (EuclideanSpace ℝ (Fin d)) v) :
          EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] EuclideanSpace ℝ (Fin d)).linear = LinearMap.id from
        congrArg LinearEquiv.toLinearMap
          (AffineEquiv.linear_constVAdd ℝ (EuclideanSpace ℝ (Fin d)) v), Submodule.map_id]
    exact L.finrank_direction

/-- Membership characterization for `translate v L`. -/
@[simp, grind =] theorem mem_translate_iff (v : EuclideanSpace ℝ (Fin d))
    (L : AffineGrassmannian d k) (x : EuclideanSpace ℝ (Fin d)) :
    x ∈ translate v L ↔ x - v ∈ L := by
  change x ∈ L.toAffineSubspace.map
    (AffineEquiv.constVAdd ℝ (EuclideanSpace ℝ (Fin d)) v).toAffineMap ↔ _
  rw [AffineSubspace.mem_map]
  exact ⟨fun ⟨y, hy, hyx⟩ ↦ by subst hyx; simpa [vadd_eq_add] using hy,
    fun hx ↦ ⟨x - v, hx, by simp [vadd_eq_add]⟩⟩

/-- Translation preserves the direction subspace. -/
@[simp, grind =] theorem direction_translate (v : EuclideanSpace ℝ (Fin d))
    (L : AffineGrassmannian d k) : (translate v L).direction = L.direction := by
  rw [direction_def]
  change (L.toAffineSubspace.map
    (AffineEquiv.constVAdd ℝ (EuclideanSpace ℝ (Fin d)) v).toAffineMap).direction = _
  simp [AffineSubspace.map_direction, direction_def]

/-- Translation preserves the direction projection operator. -/
@[simp, grind =] theorem directionProj_translate (v : EuclideanSpace ℝ (Fin d))
    (L : AffineGrassmannian d k) : (translate v L).directionProj = L.directionProj := by
  rw [directionProj_def, direction_translate, directionProj_def]

/-- Translation preserves `directionGrassmannian`. -/
@[simp, grind =] theorem directionGrassmannian_translate (v : EuclideanSpace ℝ (Fin d))
    (L : AffineGrassmannian d k) :
    (translate v L).directionGrassmannian = L.directionGrassmannian := by
  rw [directionGrassmannian_def, directionGrassmannian_def, toDirectionGrassmannian_eq_iff,
    direction_translate]

/-- Orthogonal basepoint of `translate v L` equals `L.basePoint + L.directionᗮ.starProjection v`.
-/
@[simp, grind =] theorem basePoint_translate (v : EuclideanSpace ℝ (Fin d))
    (L : AffineGrassmannian d k) :
    (translate v L).basePoint = L.basePoint + L.directionᗮ.starProjection v := by
  have hmem : L.basePoint + v ∈ translate v L := by
    rw [mem_translate_iff, add_sub_cancel_right]; exact L.basePoint_mem
  rw [basePoint_eq_starProjection_of_mem hmem, direction_translate, map_add,
    Submodule.starProjection_eq_self_iff.mpr L.basePoint_mem_orthogonal]

/-- Translating by `0` fixes every plane. -/
@[simp] theorem translate_zero (L : AffineGrassmannian d k) : translate 0 L = L := by ext x; simp

/-- Composition law for translations. -/
theorem translate_add (v₁ v₂ : EuclideanSpace ℝ (Fin d)) (L : AffineGrassmannian d k) :
    translate (v₁ + v₂) L = translate v₁ (translate v₂ L) := by ext x; simp [sub_sub]

/-- Quantitative distortion bound for translation under the `d₁` metric:
`dist (translate v L₁) (translate v L₂) ≤ dist L₁ L₂ + ‖L₁.directionProj - L₂.directionProj‖ * ‖v‖`.
-/
theorem dist_translate_le (v : EuclideanSpace ℝ (Fin d)) (L₁ L₂ : AffineGrassmannian d k) :
    dist (translate v L₁) (translate v L₂) ≤
      dist L₁ L₂ + ‖L₁.directionProj - L₂.directionProj‖ * ‖v‖ := by
  rw [dist_eq, directionProj_translate, directionProj_translate, basePoint_translate,
    basePoint_translate, Submodule.starProjection_orthogonal_val,
    Submodule.starProjection_orthogonal_val]
  have hbase_diff :
      (L₁.basePoint + (v - L₁.direction.starProjection v)) -
          (L₂.basePoint + (v - L₂.direction.starProjection v)) =
        (L₁.basePoint - L₂.basePoint) + (L₂.directionProj - L₁.directionProj) v := by
    rw [directionProj_def, directionProj_def, sub_apply]; abel
  have hnorm_base :
      ‖(L₁.basePoint + (v - L₁.direction.starProjection v)) -
          (L₂.basePoint + (v - L₂.direction.starProjection v))‖ ≤
        ‖L₁.basePoint - L₂.basePoint‖ + ‖L₁.directionProj - L₂.directionProj‖ * ‖v‖ := by
    rw [hbase_diff]; refine (norm_add_le _ _).trans ?_; rw [add_le_add_iff_left]
    exact (ContinuousLinearMap.le_opNorm _ v).trans_eq (by rw [norm_sub_rev])
  rw [dist_eq]; linarith

/-- Translation is an exact `d₁` isometry on parallel planes with equal direction subspaces. -/
theorem dist_translate_eq_of_direction_eq (v : EuclideanSpace ℝ (Fin d))
    {L₁ L₂ : AffineGrassmannian d k} (hdir : L₁.direction = L₂.direction) :
    dist (translate v L₁) (translate v L₂) = dist L₁ L₂ := by
  rw [dist_eq, directionProj_translate, directionProj_translate, basePoint_translate,
    basePoint_translate, hdir, add_sub_add_right_eq_sub, dist_eq]

/-- Every translation `translate v` is `(1 + ‖v‖₊, 1 + ‖v‖₊)`-bi-Lipschitz on
`AffineGrassmannian d k`. -/
theorem biLipschitzWith_translate (v : EuclideanSpace ℝ (Fin d)) :
    BiLipschitzWith (1 + ‖v‖₊) (1 + ‖v‖₊) (translate (d := d) (k := k) v) := by
  have hlip : ∀ u : EuclideanSpace ℝ (Fin d),
      LipschitzWith (1 + ‖u‖₊) (translate (d := d) (k := k) u) := fun u ↦ by
    refine LipschitzWith.of_dist_le_mul fun L₁ L₂ ↦ ?_
    have h1 := dist_translate_le u L₁ L₂
    have hP : ‖L₁.directionProj - L₂.directionProj‖ ≤ dist L₁ L₂ := by
      rw [dist_eq]; exact le_add_of_nonneg_right (norm_nonneg _)
    have hmul := mul_le_mul_of_nonneg_right hP (norm_nonneg u)
    push_cast; linarith
  refine ⟨antilipschitzWith_iff_le_mul_dist.mpr fun L₁ L₂ ↦ ?_, hlip v⟩
  have hback := (hlip (-v)).dist_le_mul (translate v L₁) (translate v L₂)
  simp_rw [← translate_add, neg_add_cancel, translate_zero] at hback
  rwa [nnNorm_neg] at hback

end Actions

end AffineGrassmannian

/-! ### 4. Geometric separation estimates -/

section Separation

/-- Operator-norm gap between two rank-one orthogonal projections onto unit vectors `u₁, u₂`
equals `√(1 - ⟪u₁, u₂⟫_ℝ ^ 2)`. -/
theorem norm_starProjection_span_sub_eq_sqrt {d : ℕ} {u₁ u₂ : EuclideanSpace ℝ (Fin d)}
    (hu₁ : ‖u₁‖ = 1) (hu₂ : ‖u₂‖ = 1) :
    ‖(Submodule.span ℝ {u₁}).starProjection - (Submodule.span ℝ {u₂}).starProjection‖ =
      Real.sqrt (1 - ⟪u₁, u₂⟫_ℝ ^ 2) := by
  let U₁ : Submodule ℝ (EuclideanSpace ℝ (Fin d)) := Submodule.span ℝ {u₁}
  let U₂ : Submodule ℝ (EuclideanSpace ℝ (Fin d)) := Submodule.span ℝ {u₂}
  have hu₁_ne : u₁ ≠ 0 := fun h ↦ by simp [h] at hu₁
  have hu₂_ne : u₂ ≠ 0 := fun h ↦ by simp [h] at hu₂
  have hfin : Module.finrank ℝ U₁ = Module.finrank ℝ U₂ := by
    rw [finrank_span_singleton hu₁_ne, finrank_span_singleton hu₂_ne]
  have hgap : ‖U₁.starProjection - U₂.starProjection‖ =
      ‖U₂ᗮ.starProjection ∘L U₁.starProjection‖ := by
    rw [← Submodule.projectionGap_def,
      Submodule.projectionGap_eq_directedProjectionGap_of_finrank_eq U₁ U₂ hfin,
      Submodule.directedProjectionGap_def]
  rw [hgap]
  have hproj₁ : ∀ x : EuclideanSpace ℝ (Fin d), U₁.starProjection x = ⟪u₁, x⟫_ℝ • u₁ := fun x ↦ by
    simpa [U₁, hu₁] using Submodule.smul_starProjection_singleton ℝ (v := u₁) x
  have hproj₂ : ∀ y : EuclideanSpace ℝ (Fin d), U₂.starProjection y = ⟪u₂, y⟫_ℝ • u₂ := fun y ↦ by
    simpa [U₂, hu₂] using Submodule.smul_starProjection_singleton ℝ (v := u₂) y
  let w : EuclideanSpace ℝ (Fin d) := u₁ - ⟪u₂, u₁⟫_ℝ • u₂
  have hw_sq : ‖w‖ ^ 2 = 1 - ⟪u₁, u₂⟫_ℝ ^ 2 := by
    dsimp [w]
    rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, hu₁, hu₂, one_pow, mul_one,
      inner_smul_right, real_inner_comm u₁ u₂, sq_abs]; ring
  have hw_norm : ‖w‖ = Real.sqrt (1 - ⟪u₁, u₂⟫_ℝ ^ 2) := by
    rw [← hw_sq, Real.sqrt_sq (norm_nonneg w)]
  have hcomp : ∀ x : EuclideanSpace ℝ (Fin d),
      (U₂ᗮ.starProjection ∘L U₁.starProjection) x = ⟪u₁, x⟫_ℝ • w := fun x ↦ by
    rw [ContinuousLinearMap.comp_apply, hproj₁ x, Submodule.starProjection_orthogonal_val,
      hproj₂ (⟪u₁, x⟫_ℝ • u₁), inner_smul_right, smul_sub, smul_smul, mul_comm ⟪u₁, x⟫_ℝ]
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun x ↦ ?_
    rw [hcomp x, norm_smul, Real.norm_eq_abs, hw_norm]
    have hcs : |⟪u₁, x⟫_ℝ| ≤ ‖x‖ := by simpa [hu₁] using abs_real_inner_le_norm u₁ x
    exact (mul_le_mul_of_nonneg_right hcs (Real.sqrt_nonneg _)).trans_eq (mul_comm _ _)
  · have hratio := ContinuousLinearMap.ratio_le_opNorm (U₂ᗮ.starProjection ∘L U₁.starProjection) u₁
    rwa [hcomp u₁, hu₁, div_one, real_inner_self_eq_norm_sq, hu₁, one_pow, one_smul, hw_norm]
      at hratio

namespace AffineGrassmannian

variable {d k : ℕ}

/-- Quantitative basepoint comparison: for any `x₁ ∈ L₁` and `x₂ ∈ L₂`,
`‖L₁.basePoint - L₂.basePoint‖ ≤ ‖x₁ - x₂‖ + ‖L₁.directionProj - L₂.directionProj‖ * ‖x₂‖`. -/
theorem norm_basePoint_sub_le {L₁ L₂ : AffineGrassmannian d k}
    {x₁ x₂ : EuclideanSpace ℝ (Fin d)} (hx₁ : x₁ ∈ L₁) (hx₂ : x₂ ∈ L₂) :
    ‖L₁.basePoint - L₂.basePoint‖ ≤
      ‖x₁ - x₂‖ + ‖L₁.directionProj - L₂.directionProj‖ * ‖x₂‖ := by
  rw [basePoint_eq_starProjection_of_mem hx₁, basePoint_eq_starProjection_of_mem hx₂,
    Submodule.starProjection_orthogonal_val, Submodule.starProjection_orthogonal_val]
  have hsplit :
      (x₁ - L₁.direction.starProjection x₁) - (x₂ - L₂.direction.starProjection x₂) =
        L₁.directionᗮ.starProjection (x₁ - x₂) + (L₂.directionProj - L₁.directionProj) x₂ := by
    rw [Submodule.starProjection_orthogonal_val, map_sub, directionProj_def, directionProj_def,
      sub_apply]; abel
  rw [hsplit]; refine (norm_add_le _ _).trans ?_
  exact add_le_add (L₁.directionᗮ.norm_starProjection_apply_le _)
    ((ContinuousLinearMap.le_opNorm _ x₂).trans_eq (by rw [norm_sub_rev]))

/-- Every affine line `L : AffineGrassmannian d 1` is spanned by a unit direction vector `u`. -/
theorem exists_unitDir_of_affineLine (L : AffineGrassmannian d 1) :
    ∃ u : EuclideanSpace ℝ (Fin d), ‖u‖ = 1 ∧ L.direction = Submodule.span ℝ {u} := by
  have hne : L.direction ≠ ⊥ := by
    intro hbot; have hfin := L.finrank_direction_eq; rw [hbot, finrank_bot] at hfin; omega
  obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  let u : EuclideanSpace ℝ (Fin d) := ‖v‖⁻¹ • v
  have hu_norm : ‖u‖ = 1 := norm_smul_inv_norm hv_ne
  have hu_ne : u ≠ 0 := fun h ↦ by simp [h] at hu_norm
  have hle : Submodule.span ℝ {u} ≤ L.direction :=
    Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (L.direction.smul_mem _ hv_mem))
  have hfin : Module.finrank ℝ (Submodule.span ℝ {u}) = Module.finrank ℝ L.direction := by
    rw [finrank_span_singleton hu_ne, L.finrank_direction_eq]
  exact ⟨u, hu_norm, (Submodule.eq_of_le_of_finrank_eq hle hfin).symm⟩

/-- Quantitative two-point separation bound for affine lines: if `x₁, y₁ ∈ L₁` and `x₂, y₂ ∈ L₂`
each have separation at least `r > 0`, then
`dist L₁ L₂ ≤ (1 + 4 * (1 + ‖x₂‖) / r) * (‖x₁ - x₂‖ + ‖y₁ - y₂‖)`. -/
theorem dist_le_of_mem_mem_of_sep {L₁ L₂ : AffineGrassmannian d 1}
    {x₁ y₁ x₂ y₂ : EuclideanSpace ℝ (Fin d)}
    (hx₁ : x₁ ∈ L₁) (hy₁ : y₁ ∈ L₁) (hx₂ : x₂ ∈ L₂) (hy₂ : y₂ ∈ L₂)
    {r : ℝ} (hr : 0 < r) (hr₁ : r ≤ ‖y₁ - x₁‖) (hr₂ : r ≤ ‖y₂ - x₂‖) :
    dist L₁ L₂ ≤ (1 + 4 * (1 + ‖x₂‖) / r) * (‖x₁ - x₂‖ + ‖y₁ - y₂‖) := by
  let v₁ := y₁ - x₁; let v₂ := y₂ - x₂
  have hv₁_pos : 0 < ‖v₁‖ := hr.trans_le hr₁; have hv₂_pos : 0 < ‖v₂‖ := hr.trans_le hr₂
  let u₁ := ‖v₁‖⁻¹ • v₁; let u₂ := ‖v₂‖⁻¹ • v₂
  have hu₁_norm : ‖u₁‖ = 1 := norm_smul_inv_norm (norm_ne_zero_iff.mp hv₁_pos.ne')
  have hu₂_norm : ‖u₂‖ = 1 := norm_smul_inv_norm (norm_ne_zero_iff.mp hv₂_pos.ne')
  have hu₁_ne : u₁ ≠ 0 := fun h ↦ by simp [h] at hu₁_norm
  have hu₂_ne : u₂ ≠ 0 := fun h ↦ by simp [h] at hu₂_norm
  have hv₁_mem : v₁ ∈ L₁.direction := by
    dsimp [v₁]; rw [direction_def, ← vsub_eq_sub]; exact AffineSubspace.vsub_mem_direction hy₁ hx₁
  have hv₂_mem : v₂ ∈ L₂.direction := by
    dsimp [v₂]; rw [direction_def, ← vsub_eq_sub]; exact AffineSubspace.vsub_mem_direction hy₂ hx₂
  have hdir₁ : L₁.direction = Submodule.span ℝ {u₁} := by
    refine (Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr
      (Set.singleton_subset_iff.mpr (L₁.direction.smul_mem _ hv₁_mem))) ?_).symm
    rw [finrank_span_singleton hu₁_ne, L₁.finrank_direction_eq]
  have hdir₂ : L₂.direction = Submodule.span ℝ {u₂} := by
    refine (Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr
      (Set.singleton_subset_iff.mpr (L₂.direction.smul_mem _ hv₂_mem))) ?_).symm
    rw [finrank_span_singleton hu₂_ne, L₂.finrank_direction_eq]
  have hv_diff : ‖v₁ - v₂‖ ≤ ‖x₁ - x₂‖ + ‖y₁ - y₂‖ := by
    rw [show v₁ - v₂ = (y₁ - y₂) + (x₂ - x₁) by dsimp [v₁, v₂]; abel, add_comm (‖x₁ - x₂‖)]
    refine (norm_add_le _ _).trans ?_; rw [norm_sub_rev x₂ x₁]
  have hu_diff : ‖u₁ - u₂‖ ≤ 2 * (‖x₁ - x₂‖ + ‖y₁ - y₂‖) / r := by
    have hsplit : u₁ - u₂ = ‖v₁‖⁻¹ • (v₁ - v₂) + (‖v₁‖⁻¹ - ‖v₂‖⁻¹) • v₂ := by
      simp only [u₁, u₂, smul_sub, sub_smul]; abel
    have hterm₂ : ‖(‖v₁‖⁻¹ - ‖v₂‖⁻¹) • v₂‖ ≤ ‖v₁‖⁻¹ * ‖v₁ - v₂‖ := by
      rw [norm_smul, Real.norm_eq_abs, show (‖v₁‖⁻¹ - ‖v₂‖⁻¹) = (‖v₂‖ - ‖v₁‖) / (‖v₁‖ * ‖v₂‖)
        by field_simp [hv₁_pos.ne', hv₂_pos.ne'], abs_div, abs_of_pos (mul_pos hv₁_pos hv₂_pos)]
      calc |‖v₂‖ - ‖v₁‖| / (‖v₁‖ * ‖v₂‖) * ‖v₂‖ = ‖v₁‖⁻¹ * |‖v₂‖ - ‖v₁‖| := by
            field_simp [hv₁_pos.ne', hv₂_pos.ne']
        _ ≤ ‖v₁‖⁻¹ * ‖v₁ - v₂‖ := mul_le_mul_of_nonneg_left
            ((abs_norm_sub_norm_le v₂ v₁).trans_eq (norm_sub_rev v₂ v₁)) (inv_nonneg.mpr hv₁_pos.le)
    have hle_v₁ : ‖u₁ - u₂‖ ≤ 2 * ‖v₁ - v₂‖ / ‖v₁‖ := by
      rw [hsplit]; refine (norm_add_le _ _).trans ?_
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hv₁_pos)]
      have hdiv : ‖v₁‖⁻¹ * ‖v₁ - v₂‖ = ‖v₁ - v₂‖ / ‖v₁‖ := inv_mul_eq_div _ _
      linarith [show 2 * ‖v₁ - v₂‖ / ‖v₁‖ = ‖v₁ - v₂‖ / ‖v₁‖ + ‖v₁ - v₂‖ / ‖v₁‖ by ring]
    exact hle_v₁.trans (div_le_div₀ (by positivity) (by gcongr) hr hr₁)
  have hproj_le : ‖L₁.directionProj - L₂.directionProj‖ ≤ ‖u₁ - u₂‖ := by
    let U₁ := Submodule.span ℝ {u₁}; let U₂ := Submodule.span ℝ {u₂}
    have hgap : ‖L₁.directionProj - L₂.directionProj‖ =
        ‖U₂ᗮ.starProjection ∘L U₁.starProjection‖ := by
      rw [directionProj_def, directionProj_def, hdir₁, hdir₂, ← Submodule.projectionGap_def,
        Submodule.projectionGap_eq_directedProjectionGap_of_finrank_eq U₁ U₂
          (by rw [finrank_span_singleton hu₁_ne, finrank_span_singleton hu₂_ne]),
        Submodule.directedProjectionGap_def]
    rw [hgap]; refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
    have hpx : U₁.starProjection x = ⟪u₁, x⟫_ℝ • u₁ := by
      simpa [U₁, hu₁_norm] using Submodule.smul_starProjection_singleton ℝ (v := u₁) x
    have hu₂_zero : U₂ᗮ.starProjection u₂ = 0 := by
      rw [Submodule.starProjection_apply_eq_zero_iff, Submodule.orthogonal_orthogonal]
      exact Submodule.mem_span_singleton_self u₂
    rw [ContinuousLinearMap.comp_apply, hpx, map_smul, norm_smul, Real.norm_eq_abs,
      show U₂ᗮ.starProjection u₁ = U₂ᗮ.starProjection (u₁ - u₂) by rw [map_sub, hu₂_zero, sub_zero]]
    have h1 : |⟪u₁, x⟫_ℝ| ≤ ‖x‖ := by simpa [hu₁_norm] using abs_real_inner_le_norm u₁ x
    have h2 : ‖U₂ᗮ.starProjection (u₁ - u₂)‖ ≤ ‖u₁ - u₂‖ := U₂ᗮ.norm_starProjection_apply_le _
    exact (mul_le_mul h1 h2 (norm_nonneg _) (norm_nonneg _)).trans_eq (mul_comm _ _)
  have hP_bound := hproj_le.trans hu_diff
  have hbase := norm_basePoint_sub_le hx₁ hx₂
  have hdist : dist L₁ L₂ ≤ (1 + 2 * (1 + ‖x₂‖) / r) * (‖x₁ - x₂‖ + ‖y₁ - y₂‖) := by
    rw [dist_eq]
    have hcomb : ‖L₁.directionProj - L₂.directionProj‖ + ‖L₁.basePoint - L₂.basePoint‖ ≤
        ‖x₁ - x₂‖ + (1 + ‖x₂‖) * ‖L₁.directionProj - L₂.directionProj‖ := by linarith
    have hmul := mul_le_mul_of_nonneg_left hP_bound (show (0 : ℝ) ≤ 1 + ‖x₂‖ by positivity)
    have hx_le : ‖x₁ - x₂‖ ≤ ‖x₁ - x₂‖ + ‖y₁ - y₂‖ := le_add_of_nonneg_right (norm_nonneg _)
    calc ‖L₁.directionProj - L₂.directionProj‖ + ‖L₁.basePoint - L₂.basePoint‖
      _ ≤ ‖x₁ - x₂‖ + (1 + ‖x₂‖) * ‖L₁.directionProj - L₂.directionProj‖ := hcomb
      _ ≤ (‖x₁ - x₂‖ + ‖y₁ - y₂‖) + (1 + ‖x₂‖) * (2 * (‖x₁ - x₂‖ + ‖y₁ - y₂‖) / r) :=
          add_le_add hx_le hmul
      _ = (1 + 2 * (1 + ‖x₂‖) / r) * (‖x₁ - x₂‖ + ‖y₁ - y₂‖) := by ring
  refine hdist.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  have hnonneg : 0 ≤ (1 + ‖x₂‖) / r := by positivity
  linarith [show 2 * ((1 + ‖x₂‖) / r) = 2 * (1 + ‖x₂‖) / r by ring,
    show 4 * ((1 + ‖x₂‖) / r) = 4 * (1 + ‖x₂‖) / r by ring]

end AffineGrassmannian

end Separation

/-! ### 5. Concrete planar witnesses in `AffineGrassmannian 2 1` -/

namespace AffineGrassmannian

section PlanarWitnesses

private lemma single_fin2_norm_one (i : Fin 2) :
    ‖(EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin 2))‖ = 1 := by simp

/-- The horizontal x-axis in `ℝ²` as an element of `AffineGrassmannian 2 1`. -/
def planarXAxis : AffineGrassmannian 2 1 :=
  mkOfDirectionPoint (Submodule.span ℝ {(EuclideanSpace.single (0 : Fin 2) (1 : ℝ))})
    (finrank_span_singleton fun h0 ↦ by have hn := congrArg norm h0; simp at hn) 0

/-- The vertical y-axis in `ℝ²` as an element of `AffineGrassmannian 2 1`. -/
def planarYAxis : AffineGrassmannian 2 1 :=
  mkOfDirectionPoint (Submodule.span ℝ {(EuclideanSpace.single (1 : Fin 2) (1 : ℝ))})
    (finrank_span_singleton fun h0 ↦ by have hn := congrArg norm h0; simp at hn) 0

/-- The horizontal line `y = 1` in `ℝ²` as an element of `AffineGrassmannian 2 1`. -/
def planarHorizontalLineOne : AffineGrassmannian 2 1 :=
  mkOfDirectionPoint (Submodule.span ℝ {(EuclideanSpace.single (0 : Fin 2) (1 : ℝ))})
    (finrank_span_singleton fun h0 ↦ by have hn := congrArg norm h0; simp at hn)
    (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))

/-- `planarXAxis` and `planarYAxis` are distinct and have `d₁` distance `1`. -/
theorem dist_planarXAxis_planarYAxis :
    planarXAxis ≠ planarYAxis ∧ dist planarXAxis planarYAxis = 1 := by
  have hdist : dist planarXAxis planarYAxis = 1 := by
    rw [dist_eq, planarXAxis, planarYAxis, directionProj_mkOfDirectionPoint,
      directionProj_mkOfDirectionPoint, basePoint_mkOfDirectionPoint,
      basePoint_mkOfDirectionPoint, map_zero, map_zero, sub_zero, norm_zero, add_zero,
      norm_starProjection_span_sub_eq_sqrt (single_fin2_norm_one 0) (single_fin2_norm_one 1)]
    simp [EuclideanSpace.inner_single_right]
  refine ⟨fun h ↦ ?_, hdist⟩; rw [h, dist_self] at hdist; norm_num at hdist

/-- `planarXAxis` and `planarHorizontalLineOne` are distinct parallel lines at `d₁` distance `1`.
-/
theorem dist_planarXAxis_planarHorizontalLineOne :
    planarXAxis ≠ planarHorizontalLineOne ∧ dist planarXAxis planarHorizontalLineOne = 1 := by
  have hbase₁ : planarXAxis.basePoint = 0 := by
    rw [planarXAxis, basePoint_mkOfDirectionPoint, map_zero]
  have hbase₂ : planarHorizontalLineOne.basePoint = EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
    rw [planarHorizontalLineOne, basePoint_mkOfDirectionPoint, Submodule.starProjection_eq_self_iff,
      Submodule.mem_orthogonal]
    rintro _ hx; obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
    simp [inner_smul_left, EuclideanSpace.inner_single_right]
  have hbase_dist : ‖planarXAxis.basePoint - planarHorizontalLineOne.basePoint‖ = 1 := by
    rw [hbase₁, hbase₂, zero_sub, norm_neg, single_fin2_norm_one]
  have hdir_eq : planarXAxis.directionProj = planarHorizontalLineOne.directionProj := by
    rw [planarXAxis, planarHorizontalLineOne, directionProj_mkOfDirectionPoint,
      directionProj_mkOfDirectionPoint]
  have hdist : dist planarXAxis planarHorizontalLineOne = 1 := by
    rw [dist_eq, hdir_eq, sub_self, norm_zero, zero_add, hbase_dist]
  refine ⟨fun h ↦ ?_, hdist⟩; rw [h, dist_self] at hdist; norm_num at hdist

/-- Translation does not preserve the `d₁` metric on `AffineGrassmannian 2 1`: translating
`planarXAxis` and `planarYAxis` by `e₀` increases their distance from `1` to `2`. -/
theorem not_isometry_translate_fin_two :
    ¬ Isometry (translate (d := 2) (k := 1) (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))) := by
  intro hiso; let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have h1 : dist (translate e₀ planarXAxis) (translate e₀ planarYAxis) = 1 :=
    (hiso.dist_eq planarXAxis planarYAxis).trans dist_planarXAxis_planarYAxis.2
  have hb₁ : (translate e₀ planarXAxis).basePoint = 0 := by
    rw [basePoint_translate, planarXAxis, basePoint_mkOfDirectionPoint, map_zero, zero_add,
      direction_mkOfDirectionPoint, Submodule.starProjection_apply_eq_zero_iff,
      Submodule.orthogonal_orthogonal]
    exact Submodule.subset_span (Set.mem_singleton e₀)
  have hb₂ : (translate e₀ planarYAxis).basePoint = e₀ := by
    rw [basePoint_translate, planarYAxis, basePoint_mkOfDirectionPoint, map_zero, zero_add,
      direction_mkOfDirectionPoint, Submodule.starProjection_eq_self_iff, Submodule.mem_orthogonal]
    rintro _ hx; obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
    simp [e₀, inner_smul_left, EuclideanSpace.inner_single_right]
  have h2 : dist (translate e₀ planarXAxis) (translate e₀ planarYAxis) = 2 := by
    rw [dist_eq, directionProj_translate, directionProj_translate, hb₁, hb₂, zero_sub, norm_neg,
      single_fin2_norm_one, planarXAxis, planarYAxis, directionProj_mkOfDirectionPoint,
      directionProj_mkOfDirectionPoint,
      norm_starProjection_span_sub_eq_sqrt (single_fin2_norm_one 0) (single_fin2_norm_one 1)]
    simp only [EuclideanSpace.inner_single_right]; norm_num
  linarith

end PlanarWitnesses

end AffineGrassmannian

end

end EuclideanGeometry
