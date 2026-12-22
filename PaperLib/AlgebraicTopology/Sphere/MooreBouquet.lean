module

public import PaperLib.AlgebraicTopology.Duality.HurewiczWhitehead
public import PaperLib.AlgebraicTopology.Sphere.BouquetCohomology
public import TauCeti.Topology.CWComplex.Classical.Sphere.Basic

import PaperLib.AlgebraicTopology.Homotopy.HomologyWhitehead
import Mathlib.Algebra.Category.ModuleCat.Products
import Mathlib.Algebra.DirectSum.Finsupp
import TauCeti.AlgebraicTopology.Homotopy.Hurewicz.Absolute
import TauCeti.AlgebraicTopology.Homotopy.Relative.Skeleton
import TauCeti.AlgebraicTopology.Singular.Kunneth.Basic
import TauCeti.Topology.CWComplex.Classical.Product
import TauCeti.Topology.CWComplex.Classical.Skeleton.Basic

/-!
# CW Structure, Connectivity, and Homotopy Recognition of Bouquets of Spheres

This module constructs the classical CW complex structure on arbitrary wedges of spheres
`TopCat.sphereWedge dim = ⋁_{j : J} S^{dim j}`, establishes their homotopical connectivity and
simple connectivity in arbitrary universes, and proves the **simply connected free Moore space
recognition theorem**: every simply connected space `X` of CW type whose integral singular
homology above degree `1` is concentrated in a single degree `d ≥ 2` and is free abelian of rank
indexed by `J` is homotopy equivalent to `⋁_{j : J} S^d`.

## Main declarations

- Pole-to-basepoint reflection homeomorphism and CW structure:
  `TopCat.spherePoleHomeomorph`, `TopCat.spherePoleHomeomorph_pole`,
  `TopCat.spherePoleHomeomorph_sphereBasepoint`, `TopCat.t2Space_sphereWedge`,
  `TopCat.sphereWedgeCWComplex`, `TopCat.cwType_sphereWedge`, `TopCat.cwType_sphereBouquet`,
  `TopCat.sphereWedgeIndexHomeomorph`.
- Skeletal filtration, connectivity, and contractibility:
  `TopCat.skeletonLT_sphereWedgeCWComplex`, `TopCat.isNConnected_sphereWedge`,
  `TopCat.simplyConnectedSpace_sphereWedge`, `TopCat.isNConnected_sphereWedge_const`,
  `TopCat.simplyConnectedSpace_sphereWedge_const`, `TopCat.isNConnected_sphereBouquet`,
  `TopCat.simplyConnectedSpace_sphereBouquet`, `TopCat.contractibleSpace_sphereWedge_of_isEmpty`,
  `TopCat.contractibleSpace_sphereBouquet_zero`.
- Simply connected free Moore space / sphere-bouquet recognition:
  `TopCat.homotopyEquivSphereWedgeOfHomologyEquiv`,
  `TopCat.nonempty_homotopyEquiv_sphereWedge_of_homologyEquiv`,
  `TopCat.nonempty_homotopyEquiv_sphereWedge_chooseBasisIndex`,
  `TopCat.exists_homotopyEquiv_sphereWedge_of_free_homology`,
  `TopCat.nonempty_homotopyEquiv_sphereWedge_nat_of_basis`,
  `TopCat.nonempty_homotopyEquiv_sphereWedge_nat_of_countable_not_finite`,
  `TopCat.nonempty_homotopyEquiv_sphereBouquet_of_fintype`,
  `TopCat.nonempty_homotopyEquiv_sphereBouquet_finrank`.
- Non-vacuity and sharpness witnesses:
  `TopCat.nonempty_homotopyEquiv_sphere_sphereBouquet_one`,
  `TopCat.not_contractibleSpace_sphereBouquet_of_pos`,
  `TopCat.sphereTwoProd_not_homotopyEquiv_sphereBouquet_two`.

## References

* Raju Kumar Gupta, Sourav Sarkar, Samir Shukla, *On the Vietoris-Rips Complexes of Integer
  Lattices*, arXiv:2511.04238 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open CategoryTheory Limits AlgebraicTopology Topology Topology.RelCWComplex Metric Set Module
open scoped Topology.Homotopy ContinuousMap MonoidalCategory

universe w

namespace TopCat

local instance instT2SpaceTopCatSphere (d : ℕ) : T2Space (TopCat.sphere.{w} d) :=
  TauCeti.t2Space_diskBoundary (d + 1)

/-! ### 1. Pole-to-basepoint reflection homeomorphism and CW structure on `TopCat.sphereWedge` -/

section CWStructure

private def householderFun {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u x : E) : E :=
  x - (2 * inner ℝ u x / ‖u‖ ^ 2) • u

private lemma householderFun_involutive {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u x : E) : householderFun u (householderFun u x) = x := by
  rcases eq_or_ne u 0 with rfl | hu0
  · simp [householderFun]
  · have hu : ‖u‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hu0)
    have hinner : inner ℝ u (householderFun u x) = -inner ℝ u x := by
      simp only [householderFun, inner_sub_right, real_inner_smul_right,
        real_inner_self_eq_norm_sq, div_mul_cancel₀ _ hu]
      ring
    change householderFun u x - (2 * inner ℝ u (householderFun u x) / ‖u‖ ^ 2) • u = x
    rw [hinner, householderFun]
    have hcoeff : 2 * -inner ℝ u x / ‖u‖ ^ 2 = -(2 * inner ℝ u x / ‖u‖ ^ 2) := by ring
    rw [hcoeff, neg_smul, sub_neg_eq_add, sub_add_cancel]

private lemma norm_householderFun {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u x : E) : ‖householderFun u x‖ = ‖x‖ := by
  rcases eq_or_ne u 0 with rfl | hu0
  · simp [householderFun]
  · have hu : ‖u‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hu0)
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    simp only [householderFun, inner_sub_left, inner_sub_right, real_inner_smul_left,
      real_inner_smul_right, real_inner_comm x u]
    simp only [real_inner_self_eq_norm_sq]
    field_simp [hu]
    ring

private def householderLinearIsometryEquiv {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (u : E) : E ≃ₗᵢ[ℝ] E where
  toFun := householderFun u
  map_add' x y := by
    simp only [householderFun, inner_add_right, mul_add, add_div, add_smul]
    abel
  map_smul' r x := by
    simp only [householderFun, real_inner_smul_right, RingHom.id_apply, smul_sub]
    have hmul : 2 * (r * inner ℝ u x) / ‖u‖ ^ 2 = r * (2 * inner ℝ u x / ‖u‖ ^ 2) := by ring
    rw [hmul, mul_smul]
  invFun := householderFun u
  left_inv := householderFun_involutive u
  right_inv := householderFun_involutive u
  norm_map' := norm_householderFun u

private lemma householderLinearIsometryEquiv_sub_apply {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {p q : E} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) :
    householderLinearIsometryEquiv (p - q) p = q := by
  change householderFun (p - q) p = q
  rcases eq_or_ne (p - q) 0 with h0 | h0
  · have hpq : p = q := sub_eq_zero.1 h0
    simp [householderFun, hpq]
  · have hu : ‖p - q‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 h0)
    have hnum : 2 * inner ℝ (p - q) p = ‖p - q‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_left, inner_sub_right,
        inner_sub_right, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
        real_inner_comm p q, hp, hq]
      ring
    simp only [householderFun, hnum, div_self hu, one_smul, sub_sub_cancel]

private def spherePoleLinearIsometry (d : ℕ) :
    EuclideanSpace ℝ (Fin (d + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d + 1)) :=
  householderLinearIsometryEquiv
    (TauCeti.spherePole (Fintype.card_fin (d + 1)) -
      EuclideanSpace.single (0 : Fin (d + 1)) (1 : ℝ))

private lemma spherePoleLinearIsometry_involutive (d : ℕ)
    (v : EuclideanSpace ℝ (Fin (d + 1))) :
    spherePoleLinearIsometry d (spherePoleLinearIsometry d v) = v :=
  householderFun_involutive _ v

private lemma spherePoleLinearIsometry_pole (d : ℕ) :
    spherePoleLinearIsometry d (TauCeti.spherePole (Fintype.card_fin (d + 1))) =
      EuclideanSpace.single (0 : Fin (d + 1)) (1 : ℝ) :=
  householderLinearIsometryEquiv_sub_apply
    (mem_sphere_zero_iff_norm.1 (TauCeti.spherePole_mem_sphere (Fintype.card_fin (d + 1))))
    (by simp)

/-- Involutive orthogonal reflection homeomorphism on `TopCat.sphere.{w} d` exchanging the CW pole
`TauCeti.spherePole (Fintype.card_fin (d + 1))` and `TopCat.sphereBasepoint.{w} d`. -/
def spherePoleHomeomorph (d : ℕ) : TopCat.sphere.{w} d ≃ₜ TopCat.sphere.{w} d where
  toFun x := ULift.up ⟨spherePoleLinearIsometry d x.down.val, by
    rw [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map]
    exact mem_sphere_zero_iff_norm.1 x.down.property⟩
  invFun x := ULift.up ⟨spherePoleLinearIsometry d x.down.val, by
    rw [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map]
    exact mem_sphere_zero_iff_norm.1 x.down.property⟩
  left_inv x := ULift.ext (Subtype.ext (spherePoleLinearIsometry_involutive d x.down.val))
  right_inv x := ULift.ext (Subtype.ext (spherePoleLinearIsometry_involutive d x.down.val))
  continuous_toFun := continuous_uliftUp.comp
    (((spherePoleLinearIsometry d).continuous.comp
      (continuous_subtypeVal.comp continuous_uliftDown)).subtype_mk _)
  continuous_invFun := continuous_uliftUp.comp
    (((spherePoleLinearIsometry d).continuous.comp
      (continuous_subtypeVal.comp continuous_uliftDown)).subtype_mk _)

/-- `TopCat.spherePoleHomeomorph` is involutive, so its inverse equals itself. -/
@[simp, grind =]
theorem spherePoleHomeomorph_symm (d : ℕ) :
    (spherePoleHomeomorph.{w} d).symm = spherePoleHomeomorph.{w} d :=
  (rfl)

/-- `TopCat.spherePoleHomeomorph` transports `TauCeti.spherePole` to `TopCat.sphereBasepoint`. -/
@[simp, grind =]
theorem spherePoleHomeomorph_pole (d : ℕ) :
    spherePoleHomeomorph.{w} d
        (ULift.up ⟨TauCeti.spherePole (Fintype.card_fin (d + 1)),
          TauCeti.spherePole_mem_sphere (Fintype.card_fin (d + 1))⟩) =
      sphereBasepoint.{w} d := by
  rw [sphereBasepoint_def]
  exact ULift.ext (Subtype.ext (spherePoleLinearIsometry_pole d))

/-- `TopCat.spherePoleHomeomorph` transports `TopCat.sphereBasepoint` to `TauCeti.spherePole`. -/
@[simp, grind =]
theorem spherePoleHomeomorph_sphereBasepoint (d : ℕ) :
    spherePoleHomeomorph.{w} d (sphereBasepoint.{w} d) =
      ULift.up ⟨TauCeti.spherePole (Fintype.card_fin (d + 1)),
        TauCeti.spherePole_mem_sphere (Fintype.card_fin (d + 1))⟩ := by
  rw [← spherePoleHomeomorph_pole.{w} d]
  exact (spherePoleHomeomorph.{w} d).symm_apply_apply _

private def sphereTopCell (d : ℕ) : PartialEquiv (Fin d → ℝ) (TopCat.sphere.{w} d) where
  toFun x := spherePoleHomeomorph.{w} d
    (ULift.up ⟨TauCeti.sphereTopCellMap (Fintype.card_fin (d + 1)) x,
      TauCeti.sphereTopCellMap_mem_sphere (Fintype.card_fin (d + 1)) x⟩)
  invFun y := (TauCeti.sphereTopCellMap (Fintype.card_fin (d + 1))).symm
    (((spherePoleHomeomorph.{w} d y).down : Metric.sphere _ 1) : EuclideanSpace ℝ (Fin (d + 1)))
  source := Metric.ball 0 1
  target := {y : TopCat.sphere.{w} d | y ≠ sphereBasepoint.{w} d}
  map_source' x hx := by
    have hmem := (TauCeti.sphereTopCellMap (Fintype.card_fin (d + 1))).map_source
      (by rwa [TauCeti.sphereTopCellMap_source])
    rw [TauCeti.sphereTopCellMap_target] at hmem
    intro heq
    rw [← spherePoleHomeomorph_pole.{w} d] at heq
    have hval :=
      congrArg (fun z : TopCat.sphere.{w} d ↦ (z.down : EuclideanSpace ℝ (Fin (d + 1))))
        ((spherePoleHomeomorph.{w} d).injective heq)
    exact hmem.2 hval
  map_target' y hy := by
    have hmem : (((spherePoleHomeomorph.{w} d y).down : Metric.sphere _ 1) :
        EuclideanSpace ℝ (Fin (d + 1))) ∈
        (TauCeti.sphereTopCellMap (Fintype.card_fin (d + 1))).target := by
      rw [TauCeti.sphereTopCellMap_target]
      refine ⟨(spherePoleHomeomorph.{w} d y).down.property, fun hpole ↦ hy ?_⟩
      have hu : spherePoleHomeomorph.{w} d y =
          ULift.up ⟨TauCeti.spherePole (Fintype.card_fin (d + 1)),
            TauCeti.spherePole_mem_sphere (Fintype.card_fin (d + 1))⟩ :=
        ULift.ext (Subtype.ext hpole)
      rw [← spherePoleHomeomorph_sphereBasepoint.{w} d] at hu
      exact (spherePoleHomeomorph.{w} d).injective hu
    simpa [TauCeti.sphereTopCellMap_source] using
      (TauCeti.sphereTopCellMap (Fintype.card_fin (d + 1))).map_target hmem
  left_inv' x hx := by
    have hinv : spherePoleHomeomorph.{w} d (spherePoleHomeomorph.{w} d
        (ULift.up ⟨TauCeti.sphereTopCellMap (Fintype.card_fin (d + 1)) x,
          TauCeti.sphereTopCellMap_mem_sphere (Fintype.card_fin (d + 1)) x⟩)) =
        ULift.up ⟨TauCeti.sphereTopCellMap (Fintype.card_fin (d + 1)) x,
          TauCeti.sphereTopCellMap_mem_sphere (Fintype.card_fin (d + 1)) x⟩ :=
      Homeomorph.symm_apply_apply (spherePoleHomeomorph.{w} d) _
    rw [hinv]
    exact (TauCeti.sphereTopCellMap (Fintype.card_fin (d + 1))).left_inv
      (by rwa [TauCeti.sphereTopCellMap_source])
  right_inv' y hy := by
    have hmem : (((spherePoleHomeomorph.{w} d y).down : Metric.sphere _ 1) :
        EuclideanSpace ℝ (Fin (d + 1))) ∈
        (TauCeti.sphereTopCellMap (Fintype.card_fin (d + 1))).target := by
      rw [TauCeti.sphereTopCellMap_target]
      refine ⟨(spherePoleHomeomorph.{w} d y).down.property, fun hpole ↦ hy ?_⟩
      have hu : spherePoleHomeomorph.{w} d y =
          ULift.up ⟨TauCeti.spherePole (Fintype.card_fin (d + 1)),
            TauCeti.spherePole_mem_sphere (Fintype.card_fin (d + 1))⟩ :=
        ULift.ext (Subtype.ext hpole)
      rw [← spherePoleHomeomorph_sphereBasepoint.{w} d] at hu
      exact (spherePoleHomeomorph.{w} d).injective hu
    have hr := (TauCeti.sphereTopCellMap (Fintype.card_fin (d + 1))).right_inv hmem
    have hu : (ULift.up ⟨TauCeti.sphereTopCellMap (Fintype.card_fin (d + 1))
        ((TauCeti.sphereTopCellMap (Fintype.card_fin (d + 1))).symm
          ((spherePoleHomeomorph.{w} d y).down : EuclideanSpace ℝ (Fin (d + 1)))),
        TauCeti.sphereTopCellMap_mem_sphere (Fintype.card_fin (d + 1)) _⟩ : TopCat.sphere.{w} d) =
        spherePoleHomeomorph.{w} d y :=
      ULift.ext (Subtype.ext hr)
    rw [hu]
    exact Homeomorph.symm_apply_apply (spherePoleHomeomorph.{w} d) y

private lemma continuousOn_sphereTopCell (d : ℕ) :
    ContinuousOn (sphereTopCell.{w} d) (Metric.closedBall 0 1) := by
  have hsub : ContinuousOn
      (fun x : Fin d → ℝ ↦ (⟨TauCeti.sphereTopCellMap (Fintype.card_fin (d + 1)) x,
        TauCeti.sphereTopCellMap_mem_sphere (Fintype.card_fin (d + 1)) x⟩ :
        Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)) (Metric.closedBall 0 1) :=
    continuousOn_iff_continuous_domRestrict.2
      ((continuousOn_iff_continuous_domRestrict.1
        (TauCeti.continuousOn_sphereTopCellMap (Fintype.card_fin (d + 1)))).subtype_mk _)
  exact ((spherePoleHomeomorph.{w} d).continuous.comp continuous_uliftUp).comp_continuousOn hsub

private lemma continuousOn_sphereTopCell_symm (d : ℕ) :
    ContinuousOn (sphereTopCell.{w} d).symm (sphereTopCell.{w} d).target := by
  have hcont : Continuous fun y : TopCat.sphere.{w} d ↦
      (((spherePoleHomeomorph.{w} d y).down : Metric.sphere _ 1) :
        EuclideanSpace ℝ (Fin (d + 1))) :=
    continuous_subtypeVal.comp
      (continuous_uliftDown.comp (spherePoleHomeomorph.{w} d).continuous)
  refine (TauCeti.continuousOn_sphereTopCellMap_symm (Fintype.card_fin (d + 1))).comp
    hcont.continuousOn fun y hy ↦ ?_
  rw [TauCeti.sphereTopCellMap_target]
  refine ⟨(spherePoleHomeomorph.{w} d y).down.property, fun hpole ↦ hy ?_⟩
  have hu : spherePoleHomeomorph.{w} d y =
      ULift.up ⟨TauCeti.spherePole (Fintype.card_fin (d + 1)),
        TauCeti.spherePole_mem_sphere (Fintype.card_fin (d + 1))⟩ :=
    ULift.ext (Subtype.ext hpole)
  rw [← spherePoleHomeomorph_sphereBasepoint.{w} d] at hu
  exact (spherePoleHomeomorph.{w} d).injective hu

private lemma sphereTopCell_of_mem_sphere (d : ℕ) {x : Fin d → ℝ} (hx : x ∈ Metric.sphere 0 1) :
    sphereTopCell.{w} d x = sphereBasepoint.{w} d := by
  change spherePoleHomeomorph.{w} d (ULift.up ⟨_, _⟩) = sphereBasepoint.{w} d
  have hnorm : ‖x‖ = 1 := mem_sphere_zero_iff_norm.1 hx
  have hp := TauCeti.sphereTopCellMap_apply_of_norm_eq_one (Fintype.card_fin (d + 1)) hnorm
  have hu : (ULift.up ⟨TauCeti.sphereTopCellMap (Fintype.card_fin (d + 1)) x,
      TauCeti.sphereTopCellMap_mem_sphere (Fintype.card_fin (d + 1)) x⟩ : TopCat.sphere.{w} d) =
      ULift.up ⟨TauCeti.spherePole (Fintype.card_fin (d + 1)),
        TauCeti.spherePole_mem_sphere (Fintype.card_fin (d + 1))⟩ :=
    ULift.ext (Subtype.ext hp)
  rw [hu, spherePoleHomeomorph_pole]

private def sphereWedgeCellMap {J : Type w} (dim : J → ℕ) (j : J) :
    PartialEquiv (Fin (dim j) → ℝ)
      (TauCeti.WedgeSum (fun i : J ↦ sphereBasepoint.{w} (dim i))) where
  toFun x := TauCeti.WedgeSum.incl (fun i : J ↦ sphereBasepoint.{w} (dim i)) j
    (sphereTopCell.{w} (dim j) x)
  invFun y := (sphereTopCell.{w} (dim j)).symm
    (TauCeti.WedgeSum.proj (fun i : J ↦ sphereBasepoint.{w} (dim i)) j y)
  source := Metric.ball 0 1
  target := range (TauCeti.WedgeSum.incl (fun i : J ↦ sphereBasepoint.{w} (dim i)) j) \
    {TauCeti.WedgeSum.base (fun i : J ↦ sphereBasepoint.{w} (dim i))}
  map_source' x hx := by
    refine ⟨⟨_, rfl⟩, ?_⟩
    rw [mem_singleton_iff, TauCeti.WedgeSum.incl_eq_base_iff]
    exact (sphereTopCell.{w} (dim j)).map_source hx
  map_target' y hy := by
    obtain ⟨z, rfl⟩ := hy.1
    have hz : z ≠ sphereBasepoint.{w} (dim j) := by
      intro h
      exact hy.2 (by rw [mem_singleton_iff, TauCeti.WedgeSum.incl_eq_base_iff]; exact h)
    rw [TauCeti.WedgeSum.proj_incl_self]
    exact (sphereTopCell.{w} (dim j)).map_target hz
  left_inv' x hx := by
    rw [TauCeti.WedgeSum.proj_incl_self]
    exact (sphereTopCell.{w} (dim j)).left_inv hx
  right_inv' y hy := by
    obtain ⟨z, rfl⟩ := hy.1
    have hz : z ≠ sphereBasepoint.{w} (dim j) := by
      intro h
      exact hy.2 (by rw [mem_singleton_iff, TauCeti.WedgeSum.incl_eq_base_iff]; exact h)
    rw [TauCeti.WedgeSum.proj_incl_self, (sphereTopCell.{w} (dim j)).right_inv hz]

private def sphereWedgeCellMapAux {J : Type w} (dim : J → ℕ) {n : ℕ} (j : J) (hj : dim j = n) :
    PartialEquiv (Fin n → ℝ) (TauCeti.WedgeSum (fun i : J ↦ sphereBasepoint.{w} (dim i))) :=
  hj ▸ sphereWedgeCellMap dim j

private lemma sphereWedgeCellMapAux_source {J : Type w} (dim : J → ℕ) {n : ℕ} (j : J)
    (hj : dim j = n) :
    (sphereWedgeCellMapAux dim j hj).source = Metric.ball 0 1 := by
  subst hj; rfl

private lemma continuousOn_sphereWedgeCellMapAux {J : Type w} (dim : J → ℕ) {n : ℕ} (j : J)
    (hj : dim j = n) :
    ContinuousOn (sphereWedgeCellMapAux dim j hj) (Metric.closedBall 0 1) := by
  subst hj
  exact (TauCeti.WedgeSum.incl (fun i : J ↦ sphereBasepoint.{w} (dim i)) j).continuous
    |>.comp_continuousOn (continuousOn_sphereTopCell (dim j))

private lemma continuousOn_sphereWedgeCellMapAux_symm {J : Type w} (dim : J → ℕ) {n : ℕ} (j : J)
    (hj : dim j = n) :
    ContinuousOn (sphereWedgeCellMapAux dim j hj).symm
      (sphereWedgeCellMapAux dim j hj).target := by
  subst hj
  refine (continuousOn_sphereTopCell_symm (dim j)).comp
    (TauCeti.WedgeSum.proj (fun i : J ↦ sphereBasepoint.{w} (dim i)) j).continuous.continuousOn
    fun y hy ↦ ?_
  obtain ⟨z, rfl⟩ := hy.1
  rw [TauCeti.WedgeSum.proj_incl_self]
  intro hz
  exact hy.2 (by rw [mem_singleton_iff, TauCeti.WedgeSum.incl_eq_base_iff]; exact hz)

private lemma image_sphereWedgeCellMapAux_ball {J : Type w} (dim : J → ℕ) {n : ℕ} (j : J)
    (hj : dim j = n) :
    sphereWedgeCellMapAux dim j hj '' Metric.ball 0 1 =
      range (TauCeti.WedgeSum.incl (fun i : J ↦ sphereBasepoint.{w} (dim i)) j) \
        {TauCeti.WedgeSum.base (fun i : J ↦ sphereBasepoint.{w} (dim i))} := by
  subst hj
  exact (sphereWedgeCellMap dim j).image_source_eq_target

private lemma image_sphereWedgeCellMapAux_subset_range {J : Type w} (dim : J → ℕ) {n : ℕ} (j : J)
    (hj : dim j = n) (s : Set (Fin n → ℝ)) :
    sphereWedgeCellMapAux dim j hj '' s ⊆
      range (TauCeti.WedgeSum.incl (fun i : J ↦ sphereBasepoint.{w} (dim i)) j) := by
  subst hj
  rintro _ ⟨x, -, rfl⟩
  exact ⟨_, rfl⟩

private lemma sphereWedgeCellMapAux_of_mem_sphere {J : Type w} (dim : J → ℕ) {n : ℕ} (j : J)
    (hj : dim j = n) {x : Fin n → ℝ} (hx : x ∈ Metric.sphere 0 1) :
    sphereWedgeCellMapAux dim j hj x =
      TauCeti.WedgeSum.base (fun i : J ↦ sphereBasepoint.{w} (dim i)) := by
  subst hj
  change TauCeti.WedgeSum.incl (fun i : J ↦ sphereBasepoint.{w} (dim i)) j
    (sphereTopCell.{w} (dim j) x) = _
  rw [sphereTopCell_of_mem_sphere (dim j) hx, TauCeti.WedgeSum.incl_apply_self]

private lemma image_sphereWedgeCellMapAux_closedBall_zero {J : Type w} (dim : J → ℕ) (j : J)
    (hj : dim j = 0) :
    sphereWedgeCellMapAux dim j hj '' Metric.closedBall 0 1 =
      range (TauCeti.WedgeSum.incl (fun i : J ↦ sphereBasepoint.{w} (dim i)) j) \
        {TauCeti.WedgeSum.base (fun i : J ↦ sphereBasepoint.{w} (dim i))} := by
  have hcb : (Metric.closedBall (0 : Fin 0 → ℝ) 1) = Metric.ball 0 1 := by
    ext x; simp [Subsingleton.elim x 0]
  rw [hcb, image_sphereWedgeCellMapAux_ball]

private lemma image_sphereWedgeCellMapAux_closedBall_succ {J : Type w} (dim : J → ℕ) (n : ℕ)
    (j : J) (hj : dim j = n + 1) :
    sphereWedgeCellMapAux dim j hj '' Metric.closedBall 0 1 =
      range (TauCeti.WedgeSum.incl (fun i : J ↦ sphereBasepoint.{w} (dim i)) j) := by
  refine subset_antisymm (image_sphereWedgeCellMapAux_subset_range dim j hj _) fun y hy ↦ ?_
  by_cases hyb : y = TauCeti.WedgeSum.base (fun i : J ↦ sphereBasepoint.{w} (dim i))
  · subst hyb
    have h1 : (fun _ : Fin (n + 1) ↦ (1 : ℝ)) ∈ Metric.sphere (0 : Fin (n + 1) → ℝ) 1 := by
      rw [mem_sphere_zero_iff_norm, pi_norm_const]
      simp
    exact ⟨fun _ ↦ 1, Metric.sphere_subset_closedBall h1,
      sphereWedgeCellMapAux_of_mem_sphere dim j hj h1⟩
  · have hmem : y ∈ sphereWedgeCellMapAux dim j hj '' Metric.ball 0 1 := by
      rw [image_sphereWedgeCellMapAux_ball]
      exact ⟨hy, hyb⟩
    exact image_mono Metric.ball_subset_closedBall hmem

private lemma disjoint_range_incl_diff_base {J : Type w} (dim : J → ℕ) {j₁ j₂ : J}
    (hne : j₁ ≠ j₂) :
    Disjoint
      (range (TauCeti.WedgeSum.incl (fun i : J ↦ sphereBasepoint.{w} (dim i)) j₁) \
        {TauCeti.WedgeSum.base (fun i : J ↦ sphereBasepoint.{w} (dim i))})
      (range (TauCeti.WedgeSum.incl (fun i : J ↦ sphereBasepoint.{w} (dim i)) j₂) \
        {TauCeti.WedgeSum.base (fun i : J ↦ sphereBasepoint.{w} (dim i))}) := by
  rw [disjoint_left]
  rintro _ ⟨⟨y₁, rfl⟩, hy₁⟩ ⟨⟨y₂, hy₂⟩, -⟩
  rcases TauCeti.WedgeSum.incl_eq_incl_iff.1 hy₂ with ⟨-, rfl⟩ | h
  · exact hy₁ (by simp)
  · exact hne (Sigma.mk.inj h).1.symm

@[reducible]
private def SphereWedgeCell {J : Type w} (dim : J → ℕ) : ℕ → Type w
  | 0 => PUnit.{w + 1} ⊕ {j : J // dim j = 0}
  | n + 1 => {j : J // dim j = n + 1}

private def sphereWedgeCellMaps {J : Type w} (dim : J → ℕ) :
    (n : ℕ) → SphereWedgeCell dim n →
      PartialEquiv (Fin n → ℝ) (TauCeti.WedgeSum (fun i : J ↦ sphereBasepoint.{w} (dim i)))
  | 0, .inl _ => .single 0 (TauCeti.WedgeSum.base (fun i : J ↦ sphereBasepoint.{w} (dim i)))
  | 0, .inr ⟨j, hj⟩ => sphereWedgeCellMapAux dim j hj
  | _ + 1, ⟨j, hj⟩ => sphereWedgeCellMapAux dim j hj

private lemma pairwiseDisjoint_sphereWedgeCellMaps {J : Type w} (dim : J → ℕ) :
    (univ : Set (Σ n, SphereWedgeCell dim n)).PairwiseDisjoint
      fun ni ↦ sphereWedgeCellMaps dim ni.1 ni.2 '' Metric.ball 0 1 := by
  rintro ⟨m, i⟩ - ⟨n, k⟩ - hne
  match m, i, n, k with
  | 0, .inl ⟨⟩, 0, .inl ⟨⟩ => exact absurd rfl hne
  | 0, .inl ⟨⟩, 0, .inr ⟨j, hj⟩ =>
    simp only [Function.onFun, sphereWedgeCellMaps]
    rw [image_sphereWedgeCellMapAux_ball]
    refine disjoint_left.2 ?_
    rintro _ ⟨_, -, rfl⟩ h; exact h.2 rfl
  | 0, .inl ⟨⟩, n + 1, ⟨j, hj⟩ =>
    simp only [Function.onFun, sphereWedgeCellMaps]
    rw [image_sphereWedgeCellMapAux_ball]
    refine disjoint_left.2 ?_
    rintro _ ⟨_, -, rfl⟩ h; exact h.2 rfl
  | 0, .inr ⟨j, hj⟩, 0, .inl ⟨⟩ =>
    simp only [Function.onFun, sphereWedgeCellMaps]
    rw [image_sphereWedgeCellMapAux_ball]
    refine disjoint_right.2 ?_
    rintro _ ⟨_, -, rfl⟩ h; exact h.2 rfl
  | n + 1, ⟨j, hj⟩, 0, .inl ⟨⟩ =>
    simp only [Function.onFun, sphereWedgeCellMaps]
    rw [image_sphereWedgeCellMapAux_ball]
    refine disjoint_right.2 ?_
    rintro _ ⟨_, -, rfl⟩ h; exact h.2 rfl
  | 0, .inr ⟨j₁, hj₁⟩, 0, .inr ⟨j₂, hj₂⟩ =>
    simp only [Function.onFun, sphereWedgeCellMaps]
    rw [image_sphereWedgeCellMapAux_ball, image_sphereWedgeCellMapAux_ball]
    refine disjoint_range_incl_diff_base dim fun h ↦ hne ?_
    subst h; rfl
  | 0, .inr ⟨j₁, hj₁⟩, n + 1, ⟨j₂, hj₂⟩ =>
    simp only [Function.onFun, sphereWedgeCellMaps]
    rw [image_sphereWedgeCellMapAux_ball, image_sphereWedgeCellMapAux_ball]
    exact disjoint_range_incl_diff_base dim fun h ↦ by subst h; omega
  | m + 1, ⟨j₁, hj₁⟩, 0, .inr ⟨j₂, hj₂⟩ =>
    simp only [Function.onFun, sphereWedgeCellMaps]
    rw [image_sphereWedgeCellMapAux_ball, image_sphereWedgeCellMapAux_ball]
    exact disjoint_range_incl_diff_base dim fun h ↦ by subst h; omega
  | m + 1, ⟨j₁, hj₁⟩, n + 1, ⟨j₂, hj₂⟩ =>
    simp only [Function.onFun, sphereWedgeCellMaps]
    rw [image_sphereWedgeCellMapAux_ball, image_sphereWedgeCellMapAux_ball]
    refine disjoint_range_incl_diff_base dim fun h ↦ hne ?_
    subst h
    have hmn : m + 1 = n + 1 := hj₁.symm.trans hj₂
    cases hmn; rfl

private lemma mapsTo_sphereWedgeCellMaps {J : Type w} (dim : J → ℕ) (n : ℕ)
    (i : SphereWedgeCell dim n) :
    ∃ I : Π m, Finset (SphereWedgeCell dim m),
      MapsTo (sphereWedgeCellMaps dim n i) (Metric.sphere 0 1)
        (⋃ (m < n) (j ∈ I m), sphereWedgeCellMaps dim m j '' Metric.closedBall 0 1) := by
  match n, i with
  | 0, _ =>
    exact ⟨fun _ ↦ ∅,
      fun _ hx ↦ ((Metric.sphere_eq_empty_of_subsingleton one_ne_zero).subset hx).elim⟩
  | n + 1, ⟨j, hj⟩ =>
    refine ⟨fun m ↦ match m with | 0 => {.inl PUnit.unit} | _ + 1 => ∅, fun x hx ↦ ?_⟩
    refine mem_iUnion₂.2 ⟨0, Nat.succ_pos n,
      mem_iUnion₂.2 ⟨.inl PUnit.unit, Finset.mem_singleton_self _, ?_⟩⟩
    exact ⟨0, by simp, (sphereWedgeCellMapAux_of_mem_sphere dim j hj hx).symm⟩

/-- Every wedge of spheres `TopCat.sphereWedge dim` is a Hausdorff topological space. -/
theorem t2Space_sphereWedge {J : Type w} (dim : J → ℕ) : T2Space (TopCat.sphereWedge dim) :=
  inferInstanceAs (T2Space (TauCeti.WedgeSum (fun j : J ↦ sphereBasepoint.{w} (dim j))))

@[instance_reducible]
private def wedgeSumCWComplex {J : Type w} (dim : J → ℕ) :
    CWComplex (univ : Set (TauCeti.WedgeSum (fun i : J ↦ sphereBasepoint.{w} (dim i)))) where
  cell := SphereWedgeCell dim
  map := sphereWedgeCellMaps dim
  source_eq
    | 0, .inl _ => by
      ext x
      simp [sphereWedgeCellMaps, PartialEquiv.single, Subsingleton.elim x 0]
    | 0, .inr ⟨j, hj⟩ => sphereWedgeCellMapAux_source dim j hj
    | _ + 1, ⟨j, hj⟩ => sphereWedgeCellMapAux_source dim j hj
  continuousOn
    | 0, .inl _ => continuousOn_const
    | 0, .inr ⟨j, hj⟩ => continuousOn_sphereWedgeCellMapAux dim j hj
    | _ + 1, ⟨j, hj⟩ => continuousOn_sphereWedgeCellMapAux dim j hj
  continuousOn_symm
    | 0, .inl _ => continuousOn_const
    | 0, .inr ⟨j, hj⟩ => continuousOn_sphereWedgeCellMapAux_symm dim j hj
    | _ + 1, ⟨j, hj⟩ => continuousOn_sphereWedgeCellMapAux_symm dim j hj
  pairwiseDisjoint' := pairwiseDisjoint_sphereWedgeCellMaps dim
  mapsTo' := mapsTo_sphereWedgeCellMaps dim
  closed' A _ hA := TauCeti.WedgeSum.isClosed_iff.2 fun j ↦ by
    have hrange : IsClosed
        (A ∩ range (TauCeti.WedgeSum.incl (fun i : J ↦ sphereBasepoint.{w} (dim i)) j)) := by
      rcases Nat.eq_zero_or_pos (dim j) with hdj | hdj_pos
      · have h1 : IsClosed
            (A ∩ (range (TauCeti.WedgeSum.incl (fun i : J ↦ sphereBasepoint.{w} (dim i)) j) \
              {TauCeti.WedgeSum.base (fun i : J ↦ sphereBasepoint.{w} (dim i))})) := by
          have h1' := hA 0 (.inr ⟨j, hdj⟩)
          dsimp only [sphereWedgeCellMaps] at h1'
          rwa [image_sphereWedgeCellMapAux_closedBall_zero dim j hdj] at h1'
        have hbase_img :
            sphereWedgeCellMaps dim 0 (.inl PUnit.unit) '' Metric.closedBall 0 1 =
              {TauCeti.WedgeSum.base (fun i : J ↦ sphereBasepoint.{w} (dim i))} := by
          refine subset_antisymm ?_ ?_
          · rintro _ ⟨_, -, rfl⟩; rfl
          · rintro _ rfl; exact ⟨0, by simp, rfl⟩
        have h2 : IsClosed
            (A ∩ {TauCeti.WedgeSum.base (fun i : J ↦ sphereBasepoint.{w} (dim i))}) := by
          have h2' := hA 0 (.inl PUnit.unit)
          rwa [hbase_img] at h2'
        have hunion :
            (range (TauCeti.WedgeSum.incl (fun i : J ↦ sphereBasepoint.{w} (dim i)) j) \
              {TauCeti.WedgeSum.base (fun i : J ↦ sphereBasepoint.{w} (dim i))}) ∪
              {TauCeti.WedgeSum.base (fun i : J ↦ sphereBasepoint.{w} (dim i))} =
              range (TauCeti.WedgeSum.incl (fun i : J ↦ sphereBasepoint.{w} (dim i)) j) :=
          sdiff_union_of_subset (singleton_subset_iff.2
            ⟨sphereBasepoint.{w} (dim j), TauCeti.WedgeSum.incl_apply_self j⟩)
        rw [← hunion, inter_union_distrib_left]
        exact h1.union h2
      · obtain ⟨n, hdj⟩ := Nat.exists_eq_succ_of_ne_zero hdj_pos.ne'
        simpa [sphereWedgeCellMaps, image_sphereWedgeCellMapAux_closedBall_succ dim n j hdj]
          using hA (n + 1) ⟨j, hdj⟩
    simpa [preimage_inter_range] using
      hrange.preimage
        (TauCeti.WedgeSum.incl (fun i : J ↦ sphereBasepoint.{w} (dim i)) j).continuous
  union' := by
    refine eq_univ_of_forall fun w ↦ ?_
    induction w using TauCeti.WedgeSum.ind with
    | base => exact mem_iUnion₂.2 ⟨0, .inl PUnit.unit, 0, by simp, rfl⟩
    | incl j z =>
      by_cases hz : z = sphereBasepoint.{w} (dim j)
      · rw [hz, TauCeti.WedgeSum.incl_apply_self]
        exact mem_iUnion₂.2 ⟨0, .inl PUnit.unit, 0, by simp, rfl⟩
      · have hne : TauCeti.WedgeSum.incl (fun i : J ↦ sphereBasepoint.{w} (dim i)) j z ≠
            TauCeti.WedgeSum.base _ := by
          rwa [ne_eq, TauCeti.WedgeSum.incl_eq_base_iff]
        rcases Nat.eq_zero_or_pos (dim j) with hdj | hdj_pos
        · obtain ⟨x, hx, hxz⟩ :
              TauCeti.WedgeSum.incl _ j z ∈
                sphereWedgeCellMapAux dim j hdj '' Metric.ball 0 1 := by
            rw [image_sphereWedgeCellMapAux_ball]
            exact ⟨⟨z, rfl⟩, hne⟩
          exact mem_iUnion₂.2 ⟨0, .inr ⟨j, hdj⟩, x, Metric.ball_subset_closedBall hx, hxz⟩
        · obtain ⟨n, hdj⟩ := Nat.exists_eq_succ_of_ne_zero hdj_pos.ne'
          obtain ⟨x, hx, hxz⟩ :
              TauCeti.WedgeSum.incl _ j z ∈
                sphereWedgeCellMapAux dim j hdj '' Metric.ball 0 1 := by
            rw [image_sphereWedgeCellMapAux_ball]
            exact ⟨⟨z, rfl⟩, hne⟩
          exact mem_iUnion₂.2 ⟨n + 1, ⟨j, hdj⟩, x, Metric.ball_subset_closedBall hx, hxz⟩

/-- **Classical CW complex structure on an arbitrary wedge of spheres `TopCat.sphereWedge dim`.**
The `0`-cells are the wedge point together with one additional `0`-cell for each `0`-sphere
summand `{j : J // dim j = 0}`, and the `(n + 1)`-cells are indexed by `{j : J // dim j = n + 1}`.
-/
@[instance_reducible]
def sphereWedgeCWComplex {J : Type w} (dim : J → ℕ) :
    CWComplex (univ : Set (TopCat.sphereWedge dim)) :=
  wedgeSumCWComplex dim

/-- Every wedge of spheres `TopCat.sphereWedge dim` has CW type (`TauCeti.CWType`). -/
theorem cwType_sphereWedge {J : Type w} (dim : J → ℕ) :
    TauCeti.CWType (TopCat.sphereWedge dim) := by
  let _ := t2Space_sphereWedge dim
  let _ := sphereWedgeCWComplex dim
  exact TauCeti.CWType.of_cwComplex_univ (TopCat.sphereWedge dim)

/-- Every finite bouquet of `d`-spheres `TopCat.sphereBouquet m d` has CW type (`TauCeti.CWType`).
-/
theorem cwType_sphereBouquet (m d : ℕ) : TauCeti.CWType (TopCat.sphereBouquet m d) := by
  rw [sphereBouquet_def]
  exact cwType_sphereWedge (fun _ : Fin m ↦ d)

/-- Reindexing homeomorphism `⋁_{i : I} S^d ≃ₜ ⋁_{j : J} S^d` induced by an equivalence
`σ : I ≃ J`. -/
def sphereWedgeIndexHomeomorph {I J : Type w} (σ : I ≃ J) (d : ℕ) :
    TopCat.sphereWedge (fun _ : I ↦ d) ≃ₜ TopCat.sphereWedge (fun _ : J ↦ d) where
  toFun := TauCeti.WedgeSum.lift
    (fun i : I ↦ TauCeti.WedgeSum.incl (fun _ : J ↦ sphereBasepoint.{w} d) (σ i))
    (TauCeti.WedgeSum.base _) (fun i ↦ TauCeti.WedgeSum.incl_apply_self (σ i))
  invFun := TauCeti.WedgeSum.lift
    (fun j : J ↦ TauCeti.WedgeSum.incl (fun _ : I ↦ sphereBasepoint.{w} d) (σ.symm j))
    (TauCeti.WedgeSum.base _) (fun j ↦ TauCeti.WedgeSum.incl_apply_self (σ.symm j))
  left_inv w := by
    induction w using TauCeti.WedgeSum.ind <;> · simp; rfl
  right_inv w := by
    induction w using TauCeti.WedgeSum.ind <;> · simp; rfl
  continuous_toFun := (TauCeti.WedgeSum.lift _ _ _).continuous
  continuous_invFun := (TauCeti.WedgeSum.lift _ _ _).continuous

@[simp, grind =]
theorem sphereWedgeIndexHomeomorph_base {I J : Type w} (σ : I ≃ J) (d : ℕ) :
    sphereWedgeIndexHomeomorph σ d
        (TauCeti.WedgeSum.base _ : TopCat.sphereWedge (fun _ : I ↦ d)) =
      (TauCeti.WedgeSum.base _ : TopCat.sphereWedge (fun _ : J ↦ d)) :=
  TauCeti.WedgeSum.lift_base _ _ _

@[simp, grind =]
theorem sphereWedgeIndexHomeomorph_incl {I J : Type w} (σ : I ≃ J) (d : ℕ) (i : I)
    (x : TopCat.sphere.{w} d) :
    sphereWedgeIndexHomeomorph σ d
        (TauCeti.WedgeSum.incl (fun _ : I ↦ sphereBasepoint.{w} d) i x :
          TopCat.sphereWedge (fun _ : I ↦ d)) =
      (TauCeti.WedgeSum.incl (fun _ : J ↦ sphereBasepoint.{w} d) (σ i) x :
        TopCat.sphereWedge (fun _ : J ↦ d)) :=
  TauCeti.WedgeSum.lift_incl
    (fun i : I ↦ TauCeti.WedgeSum.incl (fun _ : J ↦ sphereBasepoint.{w} d) (σ i))
    (TauCeti.WedgeSum.base _) (fun i ↦ TauCeti.WedgeSum.incl_apply_self (σ i)) i x

@[simp, grind =]
theorem sphereWedgeIndexHomeomorph_symm {I J : Type w} (σ : I ≃ J) (d : ℕ) :
    (sphereWedgeIndexHomeomorph σ d).symm = sphereWedgeIndexHomeomorph σ.symm d :=
  (rfl)

end CWStructure

/-! ### 2. Skeletal filtration, connectivity, and simple connectivity of `TopCat.sphereWedge` -/

section Connectivity

/-- When `1 ≤ d` and every summand of `TopCat.sphereWedge dim` has dimension at least `d`, the
`(d - 1)`-skeleton `skeletonLT univ d` of `TopCat.sphereWedgeCWComplex dim` is the singleton wedge
point `{base}`. -/
theorem skeletonLT_sphereWedgeCWComplex {J : Type w} {dim : J → ℕ} {d : ℕ} (hd : 1 ≤ d)
    (hdim : ∀ j : J, d ≤ dim j) :
    let _ := t2Space_sphereWedge dim
    let _ := sphereWedgeCWComplex dim
    (skeletonLT (univ : Set (TopCat.sphereWedge dim)) (d : ℕ∞) :
      Set (TopCat.sphereWedge dim)) =
      {(TauCeti.WedgeSum.base (fun i : J ↦ sphereBasepoint.{w} (dim i)) :
        TopCat.sphereWedge dim)} := by
  let _ := t2Space_sphereWedge dim
  let _ := sphereWedgeCWComplex dim
  let b₀ : TopCat.sphereWedge dim :=
    TauCeti.WedgeSum.base (fun i : J ↦ sphereBasepoint.{w} (dim i))
  refine subset_antisymm (fun y hy ↦ ?_) (singleton_subset_iff.2 ?_)
  · obtain ⟨⟨⟩⟩ | ⟨m, hm, i, hy⟩ := mem_skeletonLT_iff.1 hy
    have hmd : m < d := by exact_mod_cast hm
    match m, i with
    | 0, .inl ⟨⟩ =>
      rwa [openCell_zero_eq_singleton] at hy
    | 0, .inr ⟨j, hj⟩ =>
      exact absurd (hdim j) (by omega)
    | n + 1, ⟨j, hj⟩ =>
      have : n + 1 < d := hmd
      exact absurd (hdim j) (by omega)
  · have hb : b₀ ∈ closedCell (C := (univ : Set (TopCat.sphereWedge dim))) 0
        (.inl PUnit.unit : SphereWedgeCell dim 0) := by
      rw [closedCell_zero_eq_singleton]
      exact mem_singleton _
    have hle : ((0 : ℕ∞) + 1) ≤ (d : ℕ∞) := by exact_mod_cast hd
    exact skeletonLT_mono (X := TopCat.sphereWedge dim) hle
      (closedCell_subset_skeletonLT (X := TopCat.sphereWedge dim) 0 _ hb)

/-- **Connectivity of a wedge of spheres**: if `1 ≤ d` and `d ≤ dim j` for every `j : J`, then
`TopCat.sphereWedge dim` is `(d - 1)`-connected (`TopologicalSpace.IsNConnected (d - 1)`). -/
theorem isNConnected_sphereWedge {J : Type w} {dim : J → ℕ} {d : ℕ} (hd : 1 ≤ d)
    (hdim : ∀ j : J, d ≤ dim j) :
    TopologicalSpace.IsNConnected (d - 1) (TopCat.sphereWedge dim) := by
  let X := TopCat.sphereWedge dim
  let _ : CWComplex (univ : Set X) := sphereWedgeCWComplex dim
  have : T2Space X := t2Space_sphereWedge dim
  let b₀ : X := TauCeti.WedgeSum.base (fun i : J ↦ sphereBasepoint.{w} (dim i))
  let A : Set X := {b₀}
  have hAC : A ⊆ (univ : Set X) := subset_univ A
  have hskel : (skeletonLT (univ : Set X) (((d - 1 : ℕ) : ℕ∞) + 1) : Set X) = A := by
    have hd_eq : ((d - 1 : ℕ) : ℕ∞) + 1 = (d : ℕ∞) := by
      exact_mod_cast Nat.sub_add_cancel hd
    rw [hd_eq]
    exact skeletonLT_sphereWedgeCWComplex hd hdim
  have hsub_base : ∀ k ≤ d - 1, Subsingleton (π_ k X b₀) := by
    intro k hk
    have hsurj := TauCeti.surjective_homotopyGroupMap_skeletonLT (N := Fin k)
      (n := d - 1) (by simpa using hk) hskel hAC ⟨b₀, rfl⟩
    have : Unique A := ⟨⟨⟨b₀, rfl⟩⟩, fun ⟨_, hx⟩ ↦ Subtype.ext hx⟩
    have hsubA : Subsingleton (π_ k A ⟨b₀, rfl⟩) := inferInstance
    have hsubC : Subsingleton (π_ k (univ : Set X) ⟨b₀, mem_univ b₀⟩) := hsurj.subsingleton
    exact (HomotopyGroup.equivOfHomotopyEquiv (Homeomorph.Set.univ X).toHomotopyEquiv
      ⟨b₀, mem_univ b₀⟩).symm.subsingleton
  have hpc : PathConnectedSpace X :=
    (TauCeti.pathConnectedSpace_iff_subsingleton_homotopyGroup_zero b₀).2
      (hsub_base 0 (Nat.zero_le _))
  refine TopologicalSpace.isNConnected_iff.2 ⟨⟨b₀⟩, fun k hk x₀ ↦ ?_⟩
  have := hsub_base k hk
  exact (TauCeti.homotopyGroupEquivOfPath (PathConnectedSpace.joined b₀ x₀).somePath).symm
    |>.subsingleton

/-- **Simple connectivity of a wedge of spheres of dimensions `≥ 2`**: if `2 ≤ dim j` for every
`j : J`, then `TopCat.sphereWedge dim` is simply connected. -/
theorem simplyConnectedSpace_sphereWedge {J : Type w} {dim : J → ℕ} (hdim : ∀ j : J, 2 ≤ dim j) :
    SimplyConnectedSpace (TopCat.sphereWedge dim) :=
  (isNConnected_sphereWedge (d := 2) (by decide) hdim).simplyConnectedSpace le_rfl

/-- Constant-dimension wedge specialization: `⋁_{j : J} S^d` is `(d - 1)`-connected for `1 ≤ d`.
-/
theorem isNConnected_sphereWedge_const (J : Type w) {d : ℕ} (hd : 1 ≤ d) :
    TopologicalSpace.IsNConnected (d - 1) (TopCat.sphereWedge (fun _ : J ↦ d)) :=
  isNConnected_sphereWedge hd (fun _ ↦ le_rfl)

/-- Constant-dimension wedge specialization: `⋁_{j : J} S^d` is simply connected for `2 ≤ d`. -/
theorem simplyConnectedSpace_sphereWedge_const (J : Type w) {d : ℕ} (hd : 2 ≤ d) :
    SimplyConnectedSpace (TopCat.sphereWedge (fun _ : J ↦ d)) :=
  simplyConnectedSpace_sphereWedge (fun _ ↦ hd)

/-- Every finite bouquet `TopCat.sphereBouquet m d` is `(d - 1)`-connected for `1 ≤ d`. -/
theorem isNConnected_sphereBouquet (m : ℕ) {d : ℕ} (hd : 1 ≤ d) :
    TopologicalSpace.IsNConnected (d - 1) (TopCat.sphereBouquet m d) := by
  rw [sphereBouquet_def]
  exact isNConnected_sphereWedge_const (Fin m) hd

/-- Every finite bouquet `TopCat.sphereBouquet m d` is simply connected for `2 ≤ d`. -/
theorem simplyConnectedSpace_sphereBouquet (m : ℕ) {d : ℕ} (hd : 2 ≤ d) :
    SimplyConnectedSpace (TopCat.sphereBouquet m d) := by
  rw [sphereBouquet_def]
  exact simplyConnectedSpace_sphereWedge_const (Fin m) hd

/-- Over an empty index type `J`, `TopCat.sphereWedge dim` is a one-point space and hence
contractible. -/
theorem contractibleSpace_sphereWedge_of_isEmpty {J : Type w} [IsEmpty J] (dim : J → ℕ) :
    ContractibleSpace (TopCat.sphereWedge dim) := by
  have : Subsingleton (TopCat.sphereWedge dim) :=
    inferInstanceAs (Subsingleton (TauCeti.WedgeSum (fun j : J ↦ sphereBasepoint.{w} (dim j))))
  have : Unique (TopCat.sphereWedge dim) :=
    ⟨⟨TauCeti.WedgeSum.base _⟩, fun x ↦ Subsingleton.elim x _⟩
  infer_instance

/-- The empty bouquet `TopCat.sphereBouquet 0 d` is contractible for every `d : ℕ`. -/
theorem contractibleSpace_sphereBouquet_zero (d : ℕ) :
    ContractibleSpace (TopCat.sphereBouquet 0 d) := by
  rw [sphereBouquet_def]
  exact contractibleSpace_sphereWedge_of_isEmpty (fun _ : Fin 0 ↦ d)

end Connectivity

/-! ### 3. Simply connected free Moore space / sphere-bouquet recognition theorem -/

section Recognition

private def sphereBasepointToNorthPoleHomeomorph (n : ℕ) :
    TopCat.sphere.{0} (n + 2) ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 3))) 1 where
  toFun x := ⟨LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
      (Equiv.swap (0 : Fin (n + 3)) (Fin.last (n + 2))) x.down.val, by
    rw [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map]
    exact mem_sphere_zero_iff_norm.1 x.down.property⟩
  invFun y := ULift.up ⟨LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
      (Equiv.swap (0 : Fin (n + 3)) (Fin.last (n + 2))) y.val, by
    rw [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map]
    exact mem_sphere_zero_iff_norm.1 y.property⟩
  left_inv x := by
    apply ULift.ext ∘ Subtype.ext
    ext i
    simp [Equiv.swap_apply_self]
  right_inv y := by
    apply Subtype.ext
    ext i
    simp [Equiv.swap_apply_self]
  continuous_toFun :=
    ((LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ _).continuous.comp
      (continuous_subtypeVal.comp continuous_uliftDown)).subtype_mk _
  continuous_invFun := continuous_uliftUp.comp
    (((LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ _).continuous.comp
      continuous_subtypeVal).subtype_mk _)

private lemma sphereBasepointToNorthPoleHomeomorph_basepoint (n : ℕ) :
    sphereBasepointToNorthPoleHomeomorph n (sphereBasepoint.{0} (n + 2)) =
      TauCeti.sphereNorthPole (n + 2) := by
  apply Subtype.ext
  ext i
  change ((sphereBasepoint.{0} (n + 2)).down : EuclideanSpace ℝ (Fin (n + 3)))
      ((Equiv.swap (0 : Fin (n + 3)) (Fin.last (n + 2))).symm i) =
    (TauCeti.sphereNorthPole (n + 2) : EuclideanSpace ℝ (Fin (n + 3))) i
  rw [sphereBasepoint_down_val, TauCeti.coe_sphereNorthPole]
  simp only [Equiv.symm_swap, PiLp.single_apply]
  by_cases hi : i = Fin.last (n + 2)
  · subst hi; simp
  · have hne : Equiv.swap (0 : Fin (n + 3)) (Fin.last (n + 2)) i ≠ 0 := by
      intro h0
      have := congrArg (Equiv.swap (0 : Fin (n + 3)) (Fin.last (n + 2))) h0
      rw [Equiv.swap_apply_self, Equiv.swap_apply_left] at this
      exact hi this
    simp [hi, hne]

private lemma exists_pointed_sphere_map_homology {X : Type} [TopologicalSpace X] {x₀ : X} {n : ℕ}
    (hsub : ∀ k < n + 2, Subsingleton (HomotopyGroup (Fin k) X x₀))
    (c : (((singularHomologyFunctor (ModuleCat.{0} ℤ) (n + 2)).obj (ModuleCat.of ℤ ℤ)).obj
      (TopCat.of X))) :
    ∃ g : C(TopCat.sphere.{0} (n + 2), X),
      g (sphereBasepoint.{0} (n + 2)) = x₀ ∧
        (((singularHomologyFunctor (ModuleCat.{0} ℤ) (n + 2)).obj (ModuleCat.of ℤ ℤ)).map
          (TopCat.ofHom g)).hom
          ((TauCeti.reducedSingularHomologyι (ModuleCat.of ℤ ℤ) (n + 2)).app
            (TopCat.sphere.{0} (n + 2))
            ((TauCeti.reducedSingularHomologyTopCatSphereIso (ModuleCat.of ℤ ℤ) (n + 2)).inv 1)) =
          c := by
  let ZZ := ModuleCat.of ℤ ℤ
  let H := (singularHomologyFunctor (ModuleCat.{0} ℤ) (n + 2)).obj ZZ
  let S := Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 3))) 1
  let ψ := sphereBasepointToNorthPoleHomeomorph n
  let h₀ := GenLoop.hurewicz ZZ (TauCeti.sphereGenLoop (n + 2))
  let isoTop : ZZ ≅ H.obj (TopCat.sphere.{0} (n + 2)) :=
    (TauCeti.reducedSingularHomologyTopCatSphereIso ZZ (n + 2)).symm ≪≫
      (TauCeti.reducedSingularHomologySuccIso ZZ (n + 1)).app (TopCat.sphere.{0} (n + 2))
  let isoΨ : H.obj (TopCat.sphere.{0} (n + 2)) ≅ H.obj (TopCat.of S) :=
    H.mapIso (TopCat.isoOfHomeo ψ)
  let φ : ZZ ≅ ZZ := isoTop ≪≫ isoΨ ≪≫ (asIso h₀).symm
  let eφ : ℤ ≃ₗ[ℤ] ℤ := φ.toLinearEquiv
  let δ : ℤ := eφ 1
  let δ_inv : ℤ := eφ.symm 1
  have hδ_mul : δ * δ_inv = 1 := by
    rw [mul_comm, ← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one, eφ.apply_symm_apply]
  obtain ⟨a, ha⟩ := (HomotopyGroup.bijective_hurewicz hsub).2 (δ_inv • c)
  induction a using Quotient.inductionOn with | h p => ?_
  have ha' : (GenLoop.hurewicz ZZ p).hom 1 = δ_inv • c :=
    (congrArg (fun k ↦ ModuleCat.Hom.hom k (1 : ℤ))
      (HomotopyGroup.hurewicz_mk ZZ (n + 1) p)).symm.trans ha
  let g : C(TopCat.sphere.{0} (n + 2), X) := (GenLoop.toSphere p).comp ψ.toContinuousMap
  refine ⟨g, ?_, ?_⟩
  · change GenLoop.toSphere p (ψ (sphereBasepoint.{0} (n + 2))) = x₀
    rw [sphereBasepointToNorthPoleHomeomorph_basepoint, GenLoop.toSphere_sphereNorthPole]
  · have hψ_gen : (H.map (TopCat.ofHom ψ.toContinuousMap)).hom
        ((TauCeti.reducedSingularHomologyι ZZ (n + 2)).app (TopCat.sphere.{0} (n + 2))
          ((TauCeti.reducedSingularHomologyTopCatSphereIso ZZ (n + 2)).inv 1)) =
        δ • h₀.hom 1 := by
      have h1 : isoTop.hom 1 = (TauCeti.reducedSingularHomologyι ZZ (n + 2)).app
          (TopCat.sphere.{0} (n + 2))
          ((TauCeti.reducedSingularHomologyTopCatSphereIso ZZ (n + 2)).inv 1) := by
        simp [isoTop, TauCeti.reducedSingularHomologySuccIso_hom]
      rw [← h1]
      have h2 : h₀.hom δ = (isoTop ≪≫ isoΨ).hom 1 := by
        change ((isoTop ≪≫ isoΨ) ≪≫ (asIso h₀).symm ≪≫ asIso h₀).hom 1 = _
        simp
      have h3 : h₀.hom δ = δ • h₀.hom 1 := by
        simpa using map_zsmul h₀.hom δ (1 : ℤ)
      exact h2.symm.trans h3
    have hcomp : TopCat.ofHom g =
        TopCat.ofHom ψ.toContinuousMap ≫ TopCat.ofHom (GenLoop.toSphere p) :=
      rfl
    rw [hcomp, Functor.map_comp, ModuleCat.hom_comp, LinearMap.comp_apply, hψ_gen, map_zsmul]
    have hp_hur : (H.map (TopCat.ofHom (GenLoop.toSphere p))).hom (h₀.hom 1) =
        (GenLoop.hurewicz ZZ p).hom 1 := by
      rw [GenLoop.hurewicz_eq_hurewicz_sphereGenLoop_comp, ModuleCat.hom_comp,
        LinearMap.comp_apply]
    rw [hp_hur, ha', smul_smul, hδ_mul, one_smul]

private def homotopyEquivSphereWedgeSuccTwo {X : Type} [TopologicalSpace X]
    [SimplyConnectedSpace X] [TauCeti.CWType X] (n : ℕ) {J : Type}
    (hzero : ∀ k : ℕ, 2 ≤ k → k ≠ n + 2 →
      IsZero (((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj (ModuleCat.of ℤ ℤ)).obj
        (TopCat.of X)))
    (e : (((singularHomologyFunctor (ModuleCat.{0} ℤ) (n + 2)).obj (ModuleCat.of ℤ ℤ)).obj
        (TopCat.of X)) ≃ₗ[ℤ] (J →₀ ℤ)) :
    X ≃ₕ TopCat.sphereWedge.{0} (fun _ : J ↦ n + 2) := by
  classical
  let ZZ := ModuleCat.of ℤ ℤ
  let W := TopCat.sphereWedge.{0} (fun _ : J ↦ n + 2)
  have hW_sc : SimplyConnectedSpace W := simplyConnectedSpace_sphereWedge_const J (by omega)
  have hW_cw : TauCeti.CWType W := cwType_sphereWedge (fun _ : J ↦ n + 2)
  have hX_conn : TopologicalSpace.IsNConnected (n + 1) X :=
    (TopologicalSpace.isNConnected_iff_forall_isZero_singularHomology_of_simplyConnectedSpace
      (X := X) (n := n + 1) (by omega)).2 fun k hk1 hk2 ↦ hzero k hk1 (by omega)
  let x₀ : X := Classical.arbitrary X
  have hsub : ∀ k < n + 2, Subsingleton (HomotopyGroup (Fin k) X x₀) :=
    fun k hk ↦ hX_conn.subsingleton_homotopyGroup (by omega) x₀
  choose g hg_base hg_hom using fun j : J ↦
    exists_pointed_sphere_map_homology hsub (e.symm (Finsupp.single j 1))
  let f : C(W, X) := TauCeti.WedgeSum.lift g x₀ hg_base
  have hiso : ∀ k ≥ 2,
      IsIso (((singularHomologyFunctor.{0} (ModuleCat.{0} ℤ) k).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom f)) := by
    intro k hk
    suffices hiso0 :
        IsIso (((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj ZZ).map (TopCat.ofHom f)) by
      let eCoeff : ZZ ≅ ModuleCat.of ℤ (ULift.{0} ℤ) :=
        { hom := ModuleCat.ofHom
            { toFun := ULift.up, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
          inv := ModuleCat.ofHom
            { toFun := ULift.down, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } }
      let natIso := (singularHomologyFunctor (ModuleCat.{0} ℤ) k).mapIso eCoeff
      rw [← NatIso.naturality_1 natIso (TopCat.ofHom f)]
      infer_instance
    by_cases hkd : k = n + 2
    · subst hkd
      let H := (singularHomologyFunctor (ModuleCat.{0} ℤ) (n + 2)).obj ZZ
      let isoS := TauCeti.reducedSingularHomologyTopCatSphereIso ZZ (n + 2)
      let isoW := reducedSingularHomologySphereWedgeIso ZZ (fun _ : J ↦ n + 2) (n + 2)
      let isoSucc := (TauCeti.reducedSingularHomologySuccIso ZZ (n + 1)).app W
      let preIso : (∐ fun _ : J ↦ ZZ) ≅ H.obj W :=
        Sigma.mapIso (fun _ : J ↦ isoS.symm) ≪≫ isoW.symm ≪≫ isoSucc
      let targetIso : (∐ fun _ : J ↦ ZZ) ≅ H.obj (TopCat.of X) :=
        ModuleCat.coprodIsoDirectSum (fun _ : J ↦ ZZ) ≪≫
          (finsuppLEquivDirectSum ℤ ℤ J).symm.toModuleIso ≪≫ e.symm.toModuleIso
      have hEq : preIso.hom ≫ H.map (TopCat.ofHom f) = targetIso.hom := by
        apply Sigma.hom_ext
        intro j
        apply ModuleCat.hom_ext
        apply LinearMap.ext_ring
        have hL : (Sigma.ι (fun _ : J ↦ ZZ) j ≫ preIso.hom ≫ H.map (TopCat.ofHom f)).hom 1 =
            e.symm (Finsupp.single j 1) := by
          have hfac : Sigma.ι (fun _ : J ↦ ZZ) j ≫ preIso.hom ≫ H.map (TopCat.ofHom f) =
              isoS.inv ≫ (TauCeti.reducedSingularHomologyι ZZ (n + 2)).app
                (TopCat.sphere.{0} (n + 2)) ≫ H.map (TopCat.ofHom (g j)) := by
            simp only [preIso, Iso.trans_hom, Category.assoc]
            rw [reassoc_of% (Sigma.ι_mapIso_hom (fun _ : J ↦ isoS.symm) j)]
            simp only [Iso.symm_hom]
            rw [reducedSingularHomologySphereWedgeIso_inv, Sigma.ι_comp_desc_assoc]
            have hnat := (TauCeti.reducedSingularHomologyι ZZ (n + 2)).naturality
              (sphereWedgeIncl (fun _ : J ↦ n + 2) j)
            have hsucc : isoSucc.hom = (TauCeti.reducedSingularHomologyι ZZ (n + 2)).app W :=
              congrArg (fun α ↦ α.app W) (TauCeti.reducedSingularHomologySuccIso_hom ZZ (n + 1))
            rw [hsucc, reassoc_of% hnat]
            have hgf : sphereWedgeIncl (fun _ : J ↦ n + 2) j ≫ TopCat.ofHom f =
                TopCat.ofHom (g j) := by
              ext z
              change f (sphereWedgeIncl (fun _ : J ↦ n + 2) j z) = g j z
              rw [sphereWedgeIncl_apply]
              exact TauCeti.WedgeSum.lift_incl g x₀ hg_base j z
            exact congrArg
              (isoS.inv ≫ (TauCeti.reducedSingularHomologyι ZZ (n + 2)).app
                (TopCat.sphere.{0} (n + 2)) ≫ ·)
              ((H.map_comp _ _).symm.trans (congrArg H.map hgf))
          rw [hfac, ModuleCat.hom_comp, ModuleCat.hom_comp, LinearMap.comp_apply,
            LinearMap.comp_apply]
          exact hg_hom j
        have hR : (Sigma.ι (fun _ : J ↦ ZZ) j ≫ targetIso.hom).hom 1 =
            e.symm (Finsupp.single j 1) := by
          simp only [targetIso, Iso.trans_hom]
          rw [reassoc_of% (ModuleCat.ι_coprodIsoDirectSum_hom (fun _ : J ↦ ZZ) j)]
          change e.symm ((finsuppLEquivDirectSum ℤ ℤ J).symm
            (DirectSum.lof ℤ J (fun _ ↦ ℤ) j 1)) = _
          rw [finsuppLEquivDirectSum_symm_lof]
        exact hL.trans hR.symm
      have : IsIso (preIso.hom ≫ H.map (TopCat.ofHom f)) := by
        rw [hEq]; infer_instance
      exact IsIso.of_isIso_fac_left hEq
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      have hW_zero :
          IsZero (((singularHomologyFunctor (ModuleCat.{0} ℤ) (m + 1)).obj ZZ).obj W) :=
        (isZero_reducedSingularHomology_sphereWedge_of_forall_ne (K := ℤ)
          (dim := fun _ : J ↦ n + 2) (q := m + 1) (fun _ ↦ Ne.symm hkd)).of_iso
          ((TauCeti.reducedSingularHomologySuccIso ZZ m).app W).symm
      have hX_zero := hzero (m + 1) hk hkd
      exact ⟨0, hW_zero.eq_of_src _ _, hX_zero.eq_of_src _ _⟩
  exact (ContinuousMap.homotopyEquivOfSingularHomology f hiso).symm

/-- **Simply Connected Free Moore Space Recognition Equivalence**: if `X : Type` is a simply
connected space of CW type whose integral singular homology `H_k(X; ℤ)` vanishes for every `k ≥ 2`
with `k ≠ d` (`d ≥ 2`) and satisfies `H_d(X; ℤ) ≃ₗ[ℤ] (J →₀ ℤ)`, then `X` is homotopy equivalent
to the `J`-indexed wedge of `d`-spheres `TopCat.sphereWedge.{0} (fun _ : J ↦ d)`. -/
def homotopyEquivSphereWedgeOfHomologyEquiv {X : Type} [TopologicalSpace X]
    [SimplyConnectedSpace X] [TauCeti.CWType X] {d : ℕ} (hd : 2 ≤ d) {J : Type}
    (hzero : ∀ k : ℕ, 2 ≤ k → k ≠ d →
      IsZero (((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj (ModuleCat.of ℤ ℤ)).obj
        (TopCat.of X)))
    (e : (((singularHomologyFunctor (ModuleCat.{0} ℤ) d).obj (ModuleCat.of ℤ ℤ)).obj
        (TopCat.of X)) ≃ₗ[ℤ] (J →₀ ℤ)) :
    X ≃ₕ TopCat.sphereWedge.{0} (fun _ : J ↦ d) :=
  match d, hd, hzero, e with
  | n + 2, _, hzero', e' => homotopyEquivSphereWedgeSuccTwo n hzero' e'

/-- **Simply Connected Free Moore Space Recognition Theorem (`Nonempty` form)**: if `X : Type` is
a simply connected space of CW type with `H_k(X; ℤ) = 0` for `k ≥ 2`, `k ≠ d` (`d ≥ 2`) and
`H_d(X; ℤ) ≃ₗ[ℤ] (J →₀ ℤ)`, then `Nonempty (X ≃ₕ TopCat.sphereWedge.{0} (fun _ : J ↦ d))`. -/
theorem nonempty_homotopyEquiv_sphereWedge_of_homologyEquiv {X : Type} [TopologicalSpace X]
    [SimplyConnectedSpace X] [TauCeti.CWType X] {d : ℕ} (hd : 2 ≤ d) {J : Type}
    (hzero : ∀ k : ℕ, 2 ≤ k → k ≠ d →
      IsZero (((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj (ModuleCat.of ℤ ℤ)).obj
        (TopCat.of X)))
    (e : (((singularHomologyFunctor (ModuleCat.{0} ℤ) d).obj (ModuleCat.of ℤ ℤ)).obj
        (TopCat.of X)) ≃ₗ[ℤ] (J →₀ ℤ)) :
    Nonempty (X ≃ₕ TopCat.sphereWedge.{0} (fun _ : J ↦ d)) :=
  ⟨homotopyEquivSphereWedgeOfHomologyEquiv hd hzero e⟩

/-- When `H_d(X; ℤ)` is a free `ℤ`-module and `H_k(X; ℤ) = 0` for `k ≥ 2`, `k ≠ d` (`d ≥ 2`), `X`
is homotopy equivalent to the wedge of `d`-spheres indexed by `Module.Free.ChooseBasisIndex`. -/
theorem nonempty_homotopyEquiv_sphereWedge_chooseBasisIndex {X : Type} [TopologicalSpace X]
    [SimplyConnectedSpace X] [TauCeti.CWType X] {d : ℕ} (hd : 2 ≤ d)
    (hzero : ∀ k : ℕ, 2 ≤ k → k ≠ d →
      IsZero (((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj (ModuleCat.of ℤ ℤ)).obj
        (TopCat.of X)))
    [Module.Free ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) d).obj (ModuleCat.of ℤ ℤ)).obj
      (TopCat.of X))] :
    Nonempty (X ≃ₕ TopCat.sphereWedge.{0}
      (fun _ : Module.Free.ChooseBasisIndex ℤ
        (((singularHomologyFunctor (ModuleCat.{0} ℤ) d).obj (ModuleCat.of ℤ ℤ)).obj
          (TopCat.of X)) ↦ d)) :=
  nonempty_homotopyEquiv_sphereWedge_of_homologyEquiv hd hzero
    (Module.Free.chooseBasis ℤ _).repr

/-- Existential free-homology corollary: every simply connected CW-type space whose integral
homology above degree `1` is concentrated in degree `d ≥ 2` and free over `ℤ` is homotopy
equivalent to some wedge of `d`-spheres. -/
theorem exists_homotopyEquiv_sphereWedge_of_free_homology {X : Type} [TopologicalSpace X]
    [SimplyConnectedSpace X] [TauCeti.CWType X] {d : ℕ} (hd : 2 ≤ d)
    (hzero : ∀ k : ℕ, 2 ≤ k → k ≠ d →
      IsZero (((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj (ModuleCat.of ℤ ℤ)).obj
        (TopCat.of X)))
    [Module.Free ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) d).obj (ModuleCat.of ℤ ℤ)).obj
      (TopCat.of X))] :
    ∃ J : Type, Nonempty (X ≃ₕ TopCat.sphereWedge.{0} (fun _ : J ↦ d)) :=
  ⟨_, nonempty_homotopyEquiv_sphereWedge_chooseBasisIndex hd hzero⟩

/-- Countable-basis corollary: if `H_d(X; ℤ)` admits a `ℤ`-basis indexed by `ℕ`, then `X` is
homotopy equivalent to `⋁_{i : ℕ} S^d`. -/
theorem nonempty_homotopyEquiv_sphereWedge_nat_of_basis {X : Type} [TopologicalSpace X]
    [SimplyConnectedSpace X] [TauCeti.CWType X] {d : ℕ} (hd : 2 ≤ d)
    (hzero : ∀ k : ℕ, 2 ≤ k → k ≠ d →
      IsZero (((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj (ModuleCat.of ℤ ℤ)).obj
        (TopCat.of X)))
    (b : Module.Basis ℕ ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) d).obj
      (ModuleCat.of ℤ ℤ)).obj (TopCat.of X))) :
    Nonempty (X ≃ₕ TopCat.sphereWedge.{0} (fun _ : ℕ ↦ d)) :=
  nonempty_homotopyEquiv_sphereWedge_of_homologyEquiv hd hzero b.repr

/-- Countably-infinite-rank free-homology corollary: if `H_d(X; ℤ)` is free, countable, and not
finitely generated over `ℤ` (with `H_k(X; ℤ) = 0` for `k ≥ 2`, `k ≠ d`, `d ≥ 2`), then `X` is
homotopy equivalent to `⋁_{i : ℕ} S^d`. -/
theorem nonempty_homotopyEquiv_sphereWedge_nat_of_countable_not_finite {X : Type}
    [TopologicalSpace X] [SimplyConnectedSpace X] [TauCeti.CWType X] {d : ℕ} (hd : 2 ≤ d)
    (hzero : ∀ k : ℕ, 2 ≤ k → k ≠ d →
      IsZero (((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj (ModuleCat.of ℤ ℤ)).obj
        (TopCat.of X)))
    [Module.Free ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) d).obj (ModuleCat.of ℤ ℤ)).obj
      (TopCat.of X))]
    [Countable (((singularHomologyFunctor (ModuleCat.{0} ℤ) d).obj (ModuleCat.of ℤ ℤ)).obj
      (TopCat.of X))]
    (hinf : ¬ Module.Finite ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) d).obj
      (ModuleCat.of ℤ ℤ)).obj (TopCat.of X))) :
    Nonempty (X ≃ₕ TopCat.sphereWedge.{0} (fun _ : ℕ ↦ d)) := by
  let Hd := ((singularHomologyFunctor (ModuleCat.{0} ℤ) d).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of X)
  let b := Module.Free.chooseBasis ℤ Hd
  let J := Module.Free.ChooseBasisIndex ℤ Hd
  have hcount : Countable J := b.injective.countable
  have hinfJ : Infinite J := by
    refine ⟨fun hfin ↦ hinf ?_⟩
    have : Fintype J := Fintype.ofFinite J
    exact Module.Finite.of_basis b
  obtain ⟨eJ⟩ : Nonempty (J ≃ ℕ) := nonempty_equiv_of_countable
  exact nonempty_homotopyEquiv_sphereWedge_of_homologyEquiv hd hzero
    (b.repr.trans (Finsupp.domLCongr eJ))

/-- Finite-rank recognition corollary (`[Fintype J]`): if `H_d(X; ℤ) ≃ₗ[ℤ] (J →₀ ℤ)` for a finite
index type `J` and `H_k(X; ℤ) = 0` for `k ≥ 2`, `k ≠ d` (`d ≥ 2`), then `X` is homotopy equivalent
to the finite sphere bouquet `TopCat.sphereBouquet (Fintype.card J) d`. -/
theorem nonempty_homotopyEquiv_sphereBouquet_of_fintype {X : Type} [TopologicalSpace X]
    [SimplyConnectedSpace X] [TauCeti.CWType X] {d : ℕ} (hd : 2 ≤ d) {J : Type*} [Fintype J]
    (hzero : ∀ k : ℕ, 2 ≤ k → k ≠ d →
      IsZero (((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj (ModuleCat.of ℤ ℤ)).obj
        (TopCat.of X)))
    (e : (((singularHomologyFunctor (ModuleCat.{0} ℤ) d).obj (ModuleCat.of ℤ ℤ)).obj
        (TopCat.of X)) ≃ₗ[ℤ] (J →₀ ℤ)) :
    Nonempty (X ≃ₕ TopCat.sphereBouquet (Fintype.card J) d) := by
  rw [sphereBouquet_def]
  exact nonempty_homotopyEquiv_sphereWedge_of_homologyEquiv hd hzero
    (e.trans (Finsupp.domLCongr (Fintype.equivFin J)))

/-- Finite-rank free-homology recognition corollary (`Module.finrank`): if `H_d(X; ℤ)` is a
finitely generated free `ℤ`-module and `H_k(X; ℤ) = 0` for `k ≥ 2`, `k ≠ d` (`d ≥ 2`), then `X` is
homotopy equivalent to `TopCat.sphereBouquet (Module.finrank ℤ H_d(X; ℤ)) d`. -/
theorem nonempty_homotopyEquiv_sphereBouquet_finrank {X : Type} [TopologicalSpace X]
    [SimplyConnectedSpace X] [TauCeti.CWType X] {d : ℕ} (hd : 2 ≤ d)
    (hzero : ∀ k : ℕ, 2 ≤ k → k ≠ d →
      IsZero (((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj (ModuleCat.of ℤ ℤ)).obj
        (TopCat.of X)))
    [Module.Free ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) d).obj (ModuleCat.of ℤ ℤ)).obj
      (TopCat.of X))]
    [Module.Finite ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) d).obj (ModuleCat.of ℤ ℤ)).obj
      (TopCat.of X))] :
    Nonempty (X ≃ₕ TopCat.sphereBouquet
      (Module.finrank ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) d).obj
        (ModuleCat.of ℤ ℤ)).obj (TopCat.of X))) d) := by
  classical
  let Hd := ((singularHomologyFunctor (ModuleCat.{0} ℤ) d).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of X)
  rw [Module.finrank_eq_card_chooseBasisIndex]
  exact nonempty_homotopyEquiv_sphereBouquet_of_fintype hd hzero
    (Module.Free.chooseBasis ℤ Hd).repr

end Recognition

/-! ### 4. Non-vacuity and hypothesis-sharpness witnesses -/

section Witnesses

/-- Positive intended-domain non-vacuity witness: for every `d ≥ 2`, `TopCat.sphere.{0} d`
satisfies all hypotheses of `nonempty_homotopyEquiv_sphereBouquet_of_fintype` (`J = Unit`) and is
homotopy equivalent to the one-summand bouquet `TopCat.sphereBouquet 1 d`. -/
theorem nonempty_homotopyEquiv_sphere_sphereBouquet_one {d : ℕ} (hd : 2 ≤ d) :
    Nontrivial (TopCat.sphere.{0} d) ∧
      Nonempty (TopCat.sphere.{0} d ≃ₕ TopCat.sphereBouquet 1 d) := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, d = n + 2 := ⟨d - 2, by omega⟩
  have hnt : Nontrivial (TopCat.sphere.{0} (n + 2)) :=
    ⟨sphereBasepoint.{0} (n + 2), ULift.up (-(sphereBasepoint.{0} (n + 2)).down),
      mem_sphereBasepointNbhd_iff.1 (sphereBasepoint_mem_sphereBasepointNbhd.{0} (n + 2))⟩
  have hconn : TopologicalSpace.IsNConnected (n + 1) (TopCat.sphere.{0} (n + 2)) :=
    (Homeomorph.ulift.{0, 0}.isNConnected_space_iff).2
      (TopologicalSpace.isNConnected_sphere (n + 1))
  have : SimplyConnectedSpace (TopCat.sphere.{0} (n + 2)) :=
    hconn.simplyConnectedSpace (by omega)
  have : TauCeti.CWType (TopCat.sphere.{0} (n + 2)) :=
    Homeomorph.ulift.{0, 0}.cwType
  let ZZ := ModuleCat.of ℤ ℤ
  have hzero : ∀ k : ℕ, 2 ≤ k → k ≠ n + 2 →
      IsZero (((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj ZZ).obj
        (TopCat.of (TopCat.sphere.{0} (n + 2)))) := by
    intro k hk hne
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    exact (TauCeti.isZero_reducedSingularHomologyFunctor_topCatSphere_of_ne ZZ hne).of_iso
      ((TauCeti.reducedSingularHomologySuccIso ZZ m).app (TopCat.sphere.{0} (n + 2))).symm
  let e1 : (((singularHomologyFunctor (ModuleCat.{0} ℤ) (n + 2)).obj ZZ).obj
      (TopCat.of (TopCat.sphere.{0} (n + 2)))) ≃ₗ[ℤ] (Unit →₀ ℤ) :=
    (((TauCeti.reducedSingularHomologySuccIso ZZ (n + 1)).app
      (TopCat.sphere.{0} (n + 2))).symm ≪≫
      TauCeti.reducedSingularHomologyTopCatSphereIso ZZ (n + 2)).toLinearEquiv.trans
      (Finsupp.uniqueLinearEquiv ℤ ℤ ()).symm
  exact ⟨hnt, nonempty_homotopyEquiv_sphereBouquet_of_fintype (by omega) hzero e1⟩

/-- Sharpness of `m = 0` in `contractibleSpace_sphereBouquet_zero`: whenever `1 ≤ m` and `1 ≤ d`,
`TopCat.sphereBouquet m d` has positive rational cohomology rank in degree `d` and is therefore
not contractible. -/
theorem not_contractibleSpace_sphereBouquet_of_pos {m d : ℕ} (hm : 1 ≤ m) (hd : 1 ≤ d) :
    ¬ ContractibleSpace (TopCat.sphereBouquet m d) := by
  intro hcontr
  obtain ⟨e⟩ := ContractibleSpace.hequiv_unit (TopCat.sphereBouquet m d)
  have hfin := e.finrank_singularCohomology_eq (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) d
  rw [finrank_singularCohomology_sphereBouquet ℚ m d d] at hfin
  have hpt : IsZero ((TopCat.of Unit).singularCohomology (ModuleCat.of ℚ ℚ) ℚ
      (ModuleCat.of ℚ ℚ) d) := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
    have hconnUnit : TopologicalSpace.IsNConnected (k + 1) Unit :=
      TopologicalSpace.isNConnected_iff.2 ⟨⟨()⟩, fun _ _ _ ↦ inferInstance⟩
    have hH : IsZero (((singularHomologyFunctor (ModuleCat.{0} ℚ) (k + 1)).obj
        (ModuleCat.of ℚ ℚ)).obj (TopCat.of Unit)) :=
      hconnUnit.isZero_singularHomology ℚ (by omega) le_rfl
    have : Subsingleton (((singularHomologyFunctor (ModuleCat.{0} ℚ) (k + 1)).obj
        (ModuleCat.of ℚ ℚ)).obj (TopCat.of Unit)) := ModuleCat.isZero_iff_subsingleton.1 hH
    have : Subsingleton (Dual ℚ (((singularHomologyFunctor (ModuleCat.{0} ℚ) (k + 1)).obj
        (ModuleCat.of ℚ ℚ)).obj (TopCat.of Unit))) :=
      ⟨fun f g ↦ LinearMap.ext fun x ↦ by rw [Subsingleton.elim x 0, map_zero, map_zero]⟩
    have : Subsingleton ((TopCat.of Unit).singularCohomology (ModuleCat.of ℚ ℚ) ℚ
        (ModuleCat.of ℚ ℚ) (k + 1)) :=
      ((TopCat.of Unit).singularCohomologyDualEquiv (k := ℚ) (k + 1)).toEquiv.subsingleton_congr.2
        inferInstance
    exact ModuleCat.isZero_of_subsingleton _
  have : Subsingleton ((TopCat.of Unit).singularCohomology (ModuleCat.of ℚ ℚ) ℚ
      (ModuleCat.of ℚ ℚ) d) := ModuleCat.isZero_iff_subsingleton.1 hpt
  rw [Module.finrank_zero_of_subsingleton] at hfin
  simp [show d ≠ 0 by omega] at hfin
  omega

/-- Sharpness of the higher-degree vanishing hypothesis (`k ≠ d`) in the Moore-space recognition
theorem: the product `S^2 × S^2` (`S^2 = TopCat.sphere.{0} 2`) is nontrivial, simply connected,
and of CW type with `H_2(S^2 × S^2; ℤ) ≃ₗ[ℤ] (Fin 2 →₀ ℤ)`, yet `H_4(S^2 × S^2; ℤ)` is nonzero
and `S^2 × S^2` is *not* homotopy equivalent to `TopCat.sphereBouquet 2 2`. -/
theorem sphereTwoProd_not_homotopyEquiv_sphereBouquet_two :
    let S2 := TopCat.sphere.{0} 2
    Nontrivial (S2 × S2) ∧ SimplyConnectedSpace (S2 × S2) ∧ TauCeti.CWType (S2 × S2) ∧
      Nonempty ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
        (TopCat.of (S2 × S2))) ≃ₗ[ℤ] (Fin 2 →₀ ℤ)) ∧
      ¬ IsZero (((singularHomologyFunctor (ModuleCat.{0} ℤ) 4).obj (ModuleCat.of ℤ ℤ)).obj
        (TopCat.of (S2 × S2))) ∧
      ¬ Nonempty ((S2 × S2) ≃ₕ TopCat.sphereBouquet 2 2) := by
  let S2 := TopCat.sphere.{0} 2
  have hntS2 : Nontrivial S2 :=
    (nonempty_homotopyEquiv_sphere_sphereBouquet_one (d := 2) le_rfl).1
  have hnt : Nontrivial (S2 × S2) := inferInstance
  have hconnS2 : TopologicalSpace.IsNConnected 1 S2 :=
    (Homeomorph.ulift.{0, 0}.isNConnected_space_iff).2
      (TopologicalSpace.isNConnected_sphere 1)
  have hsc : SimplyConnectedSpace (S2 × S2) :=
    ((TopologicalSpace.isNConnected_prod_iff.2 ⟨hconnS2, hconnS2⟩).simplyConnectedSpace le_rfl)
  have hfinS2 : TauCeti.FiniteCWType S2 := Homeomorph.ulift.{0, 0}.finiteCWType
  have hcw : TauCeti.CWType (S2 × S2) := inferInstance
  let ZZ := ModuleCat.of ℤ ℤ
  let isoTensor : ZZ ⊗ ZZ ≅ ZZ := λ_ ZZ
  let isoH (q : ℕ) :
      ((singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj (ZZ ⊗ ZZ)).obj (S2 ⊗ S2) ≅
        ((singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj ZZ).obj (TopCat.of (S2 × S2)) :=
    ((singularHomologyFunctor (ModuleCat.{0} ℤ) q).mapIso isoTensor).app (S2 ⊗ S2)
  have hfree2 : Module.Free ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj ZZ).obj
      (TopCat.of (S2 × S2))) :=
    Module.Free.of_equiv (isoH 2).toLinearEquiv
  have hfin2 : Module.Finite ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj ZZ).obj
      (TopCat.of (S2 × S2))) :=
    Module.Finite.equiv (isoH 2).toLinearEquiv
  have hrank2 : Module.finrank ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj ZZ).obj
      (TopCat.of (S2 × S2))) = 2 := by
    rw [← (isoH 2).toLinearEquiv.finrank_eq, TopCat.finrank_singularHomology_tensor]
    have hanti2 : Finset.antidiagonal 2 = {(0, 2), (1, 1), (2, 0)} := by decide
    rw [hanti2]
    simp [S2, ZZ]
  have he2 : Nonempty ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj ZZ).obj
      (TopCat.of (S2 × S2))) ≃ₗ[ℤ] (Fin 2 →₀ ℤ)) := by
    classical
    let H2 := ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj ZZ).obj (TopCat.of (S2 × S2))
    let b := Module.Free.chooseBasis ℤ H2
    have hcard : Fintype.card (Module.Free.ChooseBasisIndex ℤ H2) = 2 := by
      rw [← Module.finrank_eq_card_chooseBasisIndex]
      exact hrank2
    exact ⟨b.repr.trans (Finsupp.domLCongr (Fintype.equivFinOfCardEq hcard))⟩
  have hrank4 : Module.finrank ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) 4).obj ZZ).obj
      (TopCat.of (S2 × S2))) = 1 := by
    rw [← (isoH 4).toLinearEquiv.finrank_eq, TopCat.finrank_singularHomology_tensor]
    have hanti4 : Finset.antidiagonal 4 = {(0, 4), (1, 3), (2, 2), (3, 1), (4, 0)} := by decide
    rw [hanti4]
    simp [S2, ZZ]
  have hnz4 : ¬ IsZero (((singularHomologyFunctor (ModuleCat.{0} ℤ) 4).obj ZZ).obj
      (TopCat.of (S2 × S2))) := by
    intro hz
    have : Subsingleton (((singularHomologyFunctor (ModuleCat.{0} ℤ) 4).obj ZZ).obj
        (TopCat.of (S2 × S2))) := ModuleCat.isZero_iff_subsingleton.1 hz
    have h0 : Module.finrank ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) 4).obj ZZ).obj
        (TopCat.of (S2 × S2))) = 0 := Module.finrank_zero_of_subsingleton
    omega
  have hnot_heq : ¬ Nonempty ((S2 × S2) ≃ₕ TopCat.sphereBouquet 2 2) := by
    rintro ⟨e⟩
    have hbij := e.bijective_singularHomologyMap ℤ 4
    have hB_zero : IsZero (((singularHomologyFunctor (ModuleCat.{0} ℤ) 4).obj ZZ).obj
        (TopCat.sphereBouquet 2 2)) := by
      rw [sphereBouquet_def]
      exact (isZero_reducedSingularHomology_sphereWedge_of_forall_ne (K := ℤ)
        (dim := fun _ : Fin 2 ↦ 2) (q := 4) (by decide)).of_iso
        ((TauCeti.reducedSingularHomologySuccIso ZZ 3).app
          (TopCat.sphereWedge.{0} (fun _ : Fin 2 ↦ 2))).symm
    have hsubB : Subsingleton (((TauCeti.singularChains ℤ).obj
        (TopCat.sphereBouquet 2 2)).homology 4) :=
      ModuleCat.isZero_iff_subsingleton.1 hB_zero
    have hsubP : Subsingleton (((singularHomologyFunctor (ModuleCat.{0} ℤ) 4).obj ZZ).obj
        (TopCat.of (S2 × S2))) := hbij.injective.subsingleton
    exact hnz4 (ModuleCat.isZero_of_subsingleton _)
  exact ⟨hnt, hsc, hcw, he2, hnz4, hnot_heq⟩

end Witnesses

end TopCat
