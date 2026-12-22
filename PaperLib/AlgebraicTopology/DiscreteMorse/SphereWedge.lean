module

public import PaperLib.AlgebraicTopology.Sphere.BouquetCohomology
public import Mathlib.Topology.CWComplex.Classical.Basic

import Mathlib.Topology.CWComplex.Classical.Subcomplex
import TauCeti.AlgebraicTopology.Sphere.Zero
import TauCeti.Topology.CWComplex.Classical.Skeleton.Basic
import TauCeti.Topology.CWComplex.Classical.Sphere.Basic
import TauCeti.Topology.CWComplex.Classical.WedgeSum.Circles
import TauCeti.Topology.CWComplex.Classical.Zero
import TauCeti.Topology.Compactification.OnePoint.Sphere
import TauCeti.Topology.Compactification.OnePoint.UnitBall

/-!
# CW Complexes Concentrated in One Dimension as Wedges of Spheres

This module proves that any Hausdorff CW complex whose cells consist of a single `0`-cell together
with an arbitrary indexed family of `d`-cells (`d ≥ 1`), or solely of an `Option J`-indexed family
of `0`-cells (`d = 0`), is homeomorphic to the corresponding wedge of spheres
`TopCat.sphereWedge (fun _ : J ↦ d)` — with no finiteness assumption on `J`.

For `d = 0`, both the CW complex and `⋁_{j : J} S^0` carry the discrete topology, and the unique
antipodal points of the `S^0` summands together with the wedge point match the `0`-cells
bijectively. For `d ≥ 1`, the `(d - 1)`-skeleton collapses to the unique `0`-cell `w₀`, so each
`d`-cell characteristic map factors through the boundary-collapse quotient map
`closedBall (0 : Fin d → ℝ) 1 → OnePoint (Fin d → ℝ) ≃ₜ TopCat.sphere d` sending `∞` to
`TopCat.sphereBasepoint d`. Assembling these sphere maps via `TauCeti.WedgeSum.lift` produces a
continuous closed bijection onto the CW complex (using compactness of `TopCat.sphere d` and the weak
topology with respect to closed cells), hence a homeomorphism for arbitrary `J : Type u`.

Specializing to finite cell counts yields a uniform homeomorphism theorem onto
`TopCat.sphereBouquet k d` covering all `(k, d) : ℕ × ℕ` (including `d = 0` and `k = 0`),
providing the CW-to-sphere-wedge identification for the sphere-wedge corollary of discrete Morse
theory.

## Main declarations

- `Topology.CWComplex.discreteTopology_of_isEmpty_cell_pos`: a Hausdorff CW complex with no cells of
  dimension `≥ 1` has the discrete topology.
- `Topology.CWComplex.discreteTopology_sphereWedgeZero`,
  `Topology.CWComplex.optionEquivSphereWedgeZero`: a wedge of `0`-spheres `⋁_{j : J} S^0` is
  discrete and in explicit bijection with `Option J`.
- `Topology.CWComplex.subspaceHomeomorphSphereWedgeZero`,
  `Topology.CWComplex.homeomorphSphereWedgeZero`: homeomorphism `C ≃ₜ ⋁_{j : J} S^0` (respectively
  `W ≃ₜ ⋁_{j : J} S^0`) for a Hausdorff CW complex with `Option J`-many `0`-cells and no higher
  cells.
- `Topology.CWComplex.subspaceHomeomorphSphereWedge`,
  `Topology.CWComplex.homeomorphSphereWedge`: homeomorphism `C ≃ₜ ⋁_{j : J} S^d` (respectively
  `W ≃ₜ ⋁_{j : J} S^d`) for a Hausdorff CW complex with one `0`-cell, `J`-many `d`-cells (`d ≠ 0`),
  and no other cells.
- `Topology.CWComplex.homeomorphSphereBouquetZero`,
  `Topology.CWComplex.homeomorphSphereBouquet`: constructive specializations to
  `TopCat.sphereBouquet k d`.
- `Topology.CWComplex.exists_subspaceHomeomorph_sphereBouquet_of_cell_card`,
  `Topology.CWComplex.exists_homeomorph_sphereBouquet_of_cell_card`: unified existence of a
  homeomorphism onto `TopCat.sphereBouquet k d` for all `k, d : ℕ` from the single cell-cardinality
  formula `Nat.card (cell C p) = (if p = 0 then 1 else 0) + (if p = d then k else 0)`.
- Positive witnesses: `Topology.CWComplex.subsingleton_sphereBouquet_zero`,
  `Topology.CWComplex.nat_card_sphereBouquet_two_zero`,
  `Topology.CWComplex.nonempty_sphere_homeomorph_sphereBouquet_one`,
  `Topology.CWComplex.nonempty_sphereOne_homeomorph_sphereBouquet_one_one`,
  `Topology.CWComplex.nonempty_wedgeCircles_homeomorph_sphereBouquet_two_one`.

## References

* Anupam Mondal, Pritam Chandra Pramanik, *A note on an application of discrete Morse theoretic
  techniques on the complex of disconnected graphs*, arXiv:2305.08086 (2023) (source licensed
  under CC BY 4.0).
-/

public section

noncomputable section

open Metric Set Topology Topology.RelCWComplex

universe u

namespace Topology.CWComplex

/-! ### 1. Zero-dimensional CW complexes and wedges of `0`-spheres -/

section ZeroDimensional

private def sphereZeroAntipode : TopCat.sphere.{u} 0 :=
  ULift.up (-(TopCat.sphereBasepoint.{u} 0).down)

private lemma sphereZeroAntipode_ne_basepoint :
    sphereZeroAntipode.{u} ≠ TopCat.sphereBasepoint.{u} 0 := by
  intro h
  exact ne_neg_of_mem_unit_sphere ℝ (TopCat.sphereBasepoint.{u} 0).down
    (congrArg ULift.down h).symm

private lemma eq_basepoint_or_antipode (x : TopCat.sphere.{u} 0) :
    x = TopCat.sphereBasepoint.{u} 0 ∨ x = sphereZeroAntipode.{u} := by
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) = 1 := by simp
  have hpair := TauCeti.sphere_eq_pair_of_finrank_eq_one hfin
    (TopCat.sphereBasepoint.{u} 0).down.property
  let v : EuclideanSpace ℝ (Fin 1) := x.down
  have hv : v ∈ sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 := x.down.property
  rw [hpair] at hv
  rcases hv with hv | hv
  · exact Or.inl (ULift.ext (Subtype.ext hv))
  · exact Or.inr (ULift.ext (Subtype.ext hv))

private def optionToWedgeZero (J : Type u) :
    Option J → TauCeti.WedgeSum (fun _ : J ↦ TopCat.sphereBasepoint.{u} 0)
  | none => TauCeti.WedgeSum.base (fun _ : J ↦ TopCat.sphereBasepoint.{u} 0)
  | some j => TauCeti.WedgeSum.incl (fun _ : J ↦ TopCat.sphereBasepoint.{u} 0) j
      sphereZeroAntipode.{u}

private lemma bijective_optionToWedgeZero (J : Type u) :
    Function.Bijective (optionToWedgeZero J) := by
  constructor
  · rintro (_ | i) (_ | j) h
    · rfl
    · exact absurd (TauCeti.WedgeSum.incl_eq_base_iff.1 h.symm)
        sphereZeroAntipode_ne_basepoint.{u}
    · exact absurd (TauCeti.WedgeSum.incl_eq_base_iff.1 h)
        sphereZeroAntipode_ne_basepoint.{u}
    · rcases TauCeti.WedgeSum.incl_eq_incl_iff.1 h with ⟨ha, _⟩ | hsig
      · exact absurd ha sphereZeroAntipode_ne_basepoint.{u}
      · exact congrArg some (Sigma.mk.inj hsig).1
  · intro w
    induction w using TauCeti.WedgeSum.ind with
    | base => exact ⟨none, rfl⟩
    | incl j y =>
      rcases eq_basepoint_or_antipode.{u} y with rfl | rfl
      · exact ⟨none, (TauCeti.WedgeSum.incl_apply_self j).symm⟩
      · exact ⟨some j, rfl⟩

/-- The wedge sum `⋁_{j : J} S^0` of `0`-spheres has the discrete topology for every index type
`J : Type u`. -/
theorem discreteTopology_sphereWedgeZero (J : Type u) :
    DiscreteTopology (TopCat.sphereWedge.{u} (fun _ : J ↦ 0)) := by
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) = 1 := by simp
  have hS0 : DiscreteTopology (Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1) :=
    TauCeti.discreteTopology_sphere_of_finrank_eq_one hfin 0 1
  have hTopS0 : DiscreteTopology (TopCat.sphere.{u} 0) :=
    Homeomorph.ulift.symm.discreteTopology
  refine discreteTopology_iff_forall_isOpen.2 fun S ↦ ?_
  exact TauCeti.WedgeSum.isOpen_iff.2 fun _ ↦ isOpen_discrete _

/-- Explicit bijection between `Option J` and the wedge sum `⋁_{j : J} S^0`, sending `none` to the
wedge basepoint and `some j` to the antipodal point in the `j`-th `S^0` summand. -/
def optionEquivSphereWedgeZero (J : Type u) :
    Option J ≃ TopCat.sphereWedge.{u} (fun _ : J ↦ 0) :=
  Equiv.ofBijective (optionToWedgeZero J) (bijective_optionToWedgeZero J)

/-- `optionEquivSphereWedgeZero J` sends `none` to the wedge basepoint. -/
@[simp, grind =]
theorem optionEquivSphereWedgeZero_none (J : Type u) :
    optionEquivSphereWedgeZero J none =
      TauCeti.WedgeSum.base (fun _ : J ↦ TopCat.sphereBasepoint.{u} 0) :=
  Equiv.ofBijective_apply (optionToWedgeZero J) (bijective_optionToWedgeZero J) none

/-- `optionEquivSphereWedgeZero J` sends `some j` to the antipode in the `j`-th `S^0` summand. -/
@[simp, grind =]
theorem optionEquivSphereWedgeZero_some (J : Type u) (j : J) :
    optionEquivSphereWedgeZero J (some j) =
      TauCeti.WedgeSum.incl (fun _ : J ↦ TopCat.sphereBasepoint.{u} 0) j
        (ULift.up (-(TopCat.sphereBasepoint.{u} 0).down)) :=
  Equiv.ofBijective_apply (optionToWedgeZero J) (bijective_optionToWedgeZero J) (some j)

/-- A Hausdorff CW complex `C` with no cells of dimension `≥ 1` carries the discrete topology. -/
theorem discreteTopology_of_isEmpty_cell_pos {X : Type u} [TopologicalSpace X] [T2Space X]
    (C : Set X) [CWComplex C] (hhigh : ∀ p, 1 ≤ p → IsEmpty (cell C p)) :
    DiscreteTopology C := by
  have hsk : (skeletonLT C ((1 : ℕ) : ℕ∞) : Set X) = C :=
    TauCeti.skeletonLT_eq_complex_of_isEmpty_cell C 1 hhigh
  have : DiscreteTopology (↑(skeletonLT C ((1 : ℕ) : ℕ∞))) :=
    TauCeti.zeroSkeletonDiscreteTopology C
  exact (Homeomorph.setCongr hsk).discreteTopology

/-- Direct equivalence between `cell C 0` and `C` when `C` has no positive-dimensional cells. -/
private def zeroCellEquivSubspace {X : Type u} [TopologicalSpace X] [T2Space X]
    (C : Set X) [CWComplex C] (hhigh : ∀ p, 1 ≤ p → IsEmpty (cell C p)) : cell C 0 ≃ C :=
  Equiv.ofBijective
    (fun c ↦ ⟨map (C := C) 0 c ![],
      closedCell_subset_complex 0 c (by simp [closedCell_zero_eq_singleton])⟩)
    ⟨fun _ _ h ↦ injective_map_zero C (congrArg Subtype.val h), fun ⟨x, hx⟩ ↦ by
      have hx' : x ∈ (skeletonLT C ((1 : ℕ) : ℕ∞) : Set X) := by
        rwa [TauCeti.skeletonLT_eq_complex_of_isEmpty_cell C 1 hhigh]
      obtain ⟨m, hm, i, hi⟩ := CWComplex.mem_skeletonLT_iff.1 hx'
      obtain rfl : m = 0 := by simpa using hm
      rw [openCell_zero_eq_singleton] at hi
      exact ⟨i, Subtype.ext hi.symm⟩⟩

/-- **Zero-dimensional CW complex as a wedge of `0`-spheres (subspace form).** A Hausdorff CW
complex `C` whose cells consist of `Option J`-many `0`-cells and no positive-dimensional cells is
homeomorphic to `⋁_{j : J} S^0` for any index type `J : Type u`. -/
def subspaceHomeomorphSphereWedgeZero {X : Type u} [TopologicalSpace X] [T2Space X]
    (C : Set X) [CWComplex C] {J : Type u} (e₀ : cell C 0 ≃ Option J)
    (hhigh : ∀ p, 1 ≤ p → IsEmpty (cell C p)) :
    C ≃ₜ TopCat.sphereWedge.{u} (fun _ : J ↦ 0) := by
  have : DiscreteTopology C := discreteTopology_of_isEmpty_cell_pos C hhigh
  have : DiscreteTopology (TopCat.sphereWedge.{u} (fun _ : J ↦ 0)) :=
    discreteTopology_sphereWedgeZero J
  exact
    { toEquiv :=
        (zeroCellEquivSubspace C hhigh).symm.trans (e₀.trans (optionEquivSphereWedgeZero J))
      continuous_toFun := continuous_of_discreteTopology
      continuous_invFun := continuous_of_discreteTopology }

/-- `subspaceHomeomorphSphereWedgeZero` maps each `0`-cell point `map 0 c ![]` to the corresponding
point of `⋁_{j : J} S^0` under `e₀`. -/
@[simp, grind =]
theorem subspaceHomeomorphSphereWedgeZero_apply_zeroCell {X : Type u} [TopologicalSpace X]
    [T2Space X] (C : Set X) [CWComplex C] {J : Type u} (e₀ : cell C 0 ≃ Option J)
    (hhigh : ∀ p, 1 ≤ p → IsEmpty (cell C p)) (c : cell C 0) :
    subspaceHomeomorphSphereWedgeZero C e₀ hhigh
        ⟨map (C := C) 0 c ![],
          closedCell_subset_complex 0 c (by simp [closedCell_zero_eq_singleton])⟩ =
      optionEquivSphereWedgeZero J (e₀ c) := by
  simp only [subspaceHomeomorphSphereWedgeZero, Homeomorph.homeomorph_mk_coe, Equiv.trans_apply]
  have hpt : (zeroCellEquivSubspace C hhigh).symm
      ⟨map (C := C) 0 c ![],
        closedCell_subset_complex 0 c (by simp [closedCell_zero_eq_singleton])⟩ = c :=
    Equiv.symm_apply_apply (zeroCellEquivSubspace C hhigh) c
  rw [hpt]

/-- The inverse of `subspaceHomeomorphSphereWedgeZero` maps the wedge basepoint to the `0`-cell
indexed by `e₀.symm none`. -/
@[simp, grind =]
theorem subspaceHomeomorphSphereWedgeZero_symm_base {X : Type u} [TopologicalSpace X]
    [T2Space X] (C : Set X) [CWComplex C] {J : Type u} (e₀ : cell C 0 ≃ Option J)
    (hhigh : ∀ p, 1 ≤ p → IsEmpty (cell C p)) :
    ((subspaceHomeomorphSphereWedgeZero C e₀ hhigh).symm
        (TauCeti.WedgeSum.base (fun _ : J ↦ TopCat.sphereBasepoint.{u} 0)) : X) =
      map (C := C) 0 (e₀.symm none) ![] := by
  have hbase : optionEquivSphereWedgeZero J (e₀ (e₀.symm none)) =
      TauCeti.WedgeSum.base (fun _ : J ↦ TopCat.sphereBasepoint.{u} 0) := by
    rw [Equiv.apply_symm_apply, optionEquivSphereWedgeZero_none]
  rw [← hbase, ← subspaceHomeomorphSphereWedgeZero_apply_zeroCell C e₀ hhigh (e₀.symm none),
    Homeomorph.symm_apply_apply]

/-- **Zero-dimensional CW complex as a wedge of `0`-spheres.** A Hausdorff CW complex
`W` (`CWComplex (Set.univ : Set W)`) whose cells consist of `Option J`-many `0`-cells and no
positive-dimensional cells is homeomorphic to `⋁_{j : J} S^0` for any index type `J : Type u`. -/
def homeomorphSphereWedgeZero {W : Type u} [TopologicalSpace W] [T2Space W]
    [CWComplex (univ : Set W)] {J : Type u} (e₀ : cell (univ : Set W) 0 ≃ Option J)
    (hhigh : ∀ p, 1 ≤ p → IsEmpty (cell (univ : Set W) p)) :
    W ≃ₜ TopCat.sphereWedge.{u} (fun _ : J ↦ 0) :=
  (Homeomorph.Set.univ W).symm.trans (subspaceHomeomorphSphereWedgeZero (univ : Set W) e₀ hhigh)

/-- `homeomorphSphereWedgeZero` maps each `0`-cell `map 0 c ![]` to the corresponding point of
`⋁_{j : J} S^0` under `e₀`. -/
@[simp, grind =]
theorem homeomorphSphereWedgeZero_apply_zeroCell {W : Type u} [TopologicalSpace W] [T2Space W]
    [CWComplex (univ : Set W)] {J : Type u} (e₀ : cell (univ : Set W) 0 ≃ Option J)
    (hhigh : ∀ p, 1 ≤ p → IsEmpty (cell (univ : Set W) p)) (c : cell (univ : Set W) 0) :
    homeomorphSphereWedgeZero e₀ hhigh (map (C := (univ : Set W)) 0 c ![]) =
      optionEquivSphereWedgeZero J (e₀ c) :=
  subspaceHomeomorphSphereWedgeZero_apply_zeroCell (univ : Set W) e₀ hhigh c

/-- The inverse of `homeomorphSphereWedgeZero` maps the wedge basepoint to the `0`-cell
`e₀.symm none`. -/
@[simp, grind =]
theorem homeomorphSphereWedgeZero_symm_base {W : Type u} [TopologicalSpace W] [T2Space W]
    [CWComplex (univ : Set W)] {J : Type u} (e₀ : cell (univ : Set W) 0 ≃ Option J)
    (hhigh : ∀ p, 1 ≤ p → IsEmpty (cell (univ : Set W) p)) :
    (homeomorphSphereWedgeZero e₀ hhigh).symm
        (TauCeti.WedgeSum.base (fun _ : J ↦ TopCat.sphereBasepoint.{u} 0)) =
      map (C := (univ : Set W)) 0 (e₀.symm none) ![] :=
  subspaceHomeomorphSphereWedgeZero_symm_base (univ : Set W) e₀ hhigh

end ZeroDimensional

/-! ### 2. Positive-dimensional CW complexes with one `0`-cell and `d`-cells -/

section PositiveDimensional

/-- Homeomorphism `OnePoint (Fin d → ℝ) ≃ₜ TopCat.sphere.{u} d` sending `∞` to the canonical
basepoint `TopCat.sphereBasepoint.{u} d`. -/
private def onePointHomeomorphTopCatSphere (d : ℕ) :
    OnePoint (Fin d → ℝ) ≃ₜ TopCat.sphere.{u} d :=
  (TauCeti.onePointHomeomorphSphere d (TopCat.sphereBasepoint.{u} d).down).trans
    Homeomorph.ulift.symm

private lemma onePointHomeomorphTopCatSphere_infty (d : ℕ) :
    onePointHomeomorphTopCatSphere.{u} d OnePoint.infty = TopCat.sphereBasepoint.{u} d :=
  ULift.ext (TauCeti.onePointHomeomorphSphere_infty d (TopCat.sphereBasepoint.{u} d).down)

/-- Collapse map `closedBall (0 : Fin d → ℝ) 1 → TopCat.sphere.{u} d` sending the boundary sphere
to `TopCat.sphereBasepoint.{u} d` and the open ball bijectively onto its complement. -/
private def closedBallToTopCatSphere (d : ℕ) (x : closedBall (0 : Fin d → ℝ) 1) :
    TopCat.sphere.{u} d :=
  onePointHomeomorphTopCatSphere.{u} d (TauCeti.unitBallToOnePoint x.val)

private lemma continuous_closedBallToTopCatSphere (d : ℕ) :
    Continuous (closedBallToTopCatSphere.{u} d) :=
  (onePointHomeomorphTopCatSphere.{u} d).continuous.comp
    (TauCeti.continuous_unitBallToOnePoint.comp continuous_subtypeVal)

private lemma surjective_closedBallToTopCatSphere {d : ℕ} (hd : d ≠ 0) :
    Function.Surjective (closedBallToTopCatSphere.{u} d) := by
  intro s
  induction h : (onePointHomeomorphTopCatSphere.{u} d).symm s using OnePoint.rec with
  | infty =>
    let x₀ : Fin d → ℝ := Pi.single (⟨0, Nat.pos_of_ne_zero hd⟩ : Fin d) 1
    have hx₀ : ‖x₀‖ = 1 := by simp [x₀, Pi.norm_single]
    refine ⟨⟨x₀, mem_closedBall_zero_iff.2 hx₀.le⟩, ?_⟩
    rw [closedBallToTopCatSphere, TauCeti.unitBallToOnePoint_apply_of_one_le_norm hx₀.ge, ← h,
      Homeomorph.apply_symm_apply]
  | coe z =>
    have hz : OpenPartialHomeomorph.univUnitBall z ∈ ball (0 : Fin d → ℝ) 1 :=
      OpenPartialHomeomorph.univUnitBall.map_source (mem_univ z)
    refine ⟨⟨OpenPartialHomeomorph.univUnitBall z, ball_subset_closedBall hz⟩, ?_⟩
    rw [closedBallToTopCatSphere,
      TauCeti.unitBallToOnePoint_apply_of_norm_lt (mem_ball_zero_iff.1 hz),
      OpenPartialHomeomorph.univUnitBall.left_inv (mem_univ z), ← h, Homeomorph.apply_symm_apply]

private lemma isQuotientMap_closedBallToTopCatSphere {d : ℕ} (hd : d ≠ 0) :
    IsQuotientMap (closedBallToTopCatSphere.{u} d) := by
  have : CompactSpace (closedBall (0 : Fin d → ℝ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
  have : T2Space (TopCat.sphere.{u} d) := TauCeti.t2Space_diskBoundary (d + 1)
  exact (continuous_closedBallToTopCatSphere.{u} d).isClosedMap.isQuotientMap
    (continuous_closedBallToTopCatSphere.{u} d) (surjective_closedBallToTopCatSphere.{u} hd)

section SubspacePositiveCore

variable {X : Type u} [TopologicalSpace X] (C : Set X) [CWComplex C] [Unique (cell C 0)] {d : ℕ}

private def uniqueZeroCellPoint : C :=
  ⟨map (C := C) 0 default ![],
    closedCell_subset_complex 0 default (by simp [closedCell_zero_eq_singleton])⟩

private def cellSphereFun (c : cell C d) (s : TopCat.sphere.{u} d) : C :=
  ((onePointHomeomorphTopCatSphere.{u} d).symm s).elim (uniqueZeroCellPoint C) fun z ↦
    ⟨map (C := C) d c (OpenPartialHomeomorph.univUnitBall z),
      openCell_subset_complex d c
        ⟨OpenPartialHomeomorph.univUnitBall z,
          OpenPartialHomeomorph.univUnitBall.map_source (mem_univ z), rfl⟩⟩

private lemma cellSphereFun_basepoint (c : cell C d) :
    cellSphereFun C c (TopCat.sphereBasepoint.{u} d) = uniqueZeroCellPoint C := by
  rw [cellSphereFun, ← onePointHomeomorphTopCatSphere_infty.{u} d, Homeomorph.symm_apply_apply]
  rfl

private lemma cellSphereFun_mem_openCell {c : cell C d} {s : TopCat.sphere.{u} d}
    (hs : s ≠ TopCat.sphereBasepoint.{u} d) :
    (cellSphereFun C c s : X) ∈ openCell (C := C) d c := by
  induction h : (onePointHomeomorphTopCatSphere.{u} d).symm s using OnePoint.rec with
  | infty =>
    exfalso
    apply hs
    rw [← Homeomorph.apply_symm_apply (onePointHomeomorphTopCatSphere.{u} d) s, h,
      onePointHomeomorphTopCatSphere_infty]
  | coe z =>
    rw [cellSphereFun, h]
    exact ⟨OpenPartialHomeomorph.univUnitBall z,
      OpenPartialHomeomorph.univUnitBall.map_source (mem_univ z), rfl⟩

private lemma cellSphereFun_injOn {c : cell C d} {r s : TopCat.sphere.{u} d}
    (hr : r ≠ TopCat.sphereBasepoint.{u} d) (hs : s ≠ TopCat.sphereBasepoint.{u} d)
    (heq : cellSphereFun C c r = cellSphereFun C c s) : r = s := by
  induction hr' : (onePointHomeomorphTopCatSphere.{u} d).symm r using OnePoint.rec with
  | infty =>
    exfalso; apply hr
    rw [← Homeomorph.apply_symm_apply (onePointHomeomorphTopCatSphere.{u} d) r, hr',
      onePointHomeomorphTopCatSphere_infty]
  | coe z₁ =>
    induction hs' : (onePointHomeomorphTopCatSphere.{u} d).symm s using OnePoint.rec with
    | infty =>
      exfalso; apply hs
      rw [← Homeomorph.apply_symm_apply (onePointHomeomorphTopCatSphere.{u} d) s, hs',
        onePointHomeomorphTopCatSphere_infty]
    | coe z₂ =>
      have hval : map (C := C) d c (OpenPartialHomeomorph.univUnitBall z₁) =
          map (C := C) d c (OpenPartialHomeomorph.univUnitBall z₂) := by
        have h' := congrArg Subtype.val heq
        simpa [cellSphereFun, hr', hs'] using h'
      have hz : OpenPartialHomeomorph.univUnitBall z₁ = OpenPartialHomeomorph.univUnitBall z₂ :=
        (map (C := C) d c).injOn
          (by rw [source_eq]; exact OpenPartialHomeomorph.univUnitBall.map_source (mem_univ z₁))
          (by rw [source_eq]; exact OpenPartialHomeomorph.univUnitBall.map_source (mem_univ z₂))
          hval
      have hz12 : z₁ = z₂ :=
        OpenPartialHomeomorph.univUnitBall.injOn (mem_univ z₁) (mem_univ z₂) hz
      exact (onePointHomeomorphTopCatSphere.{u} d).symm.injective (by rw [hr', hs', hz12])

end SubspacePositiveCore

section SubspacePositive

variable {X : Type u} [TopologicalSpace X] [T2Space X] (C : Set X) [CWComplex C]
  [Unique (cell C 0)] {d : ℕ}

private lemma skeletonLT_eq_singleton_zeroCell (hd : d ≠ 0)
    (hother : ∀ p, p ≠ 0 → p ≠ d → IsEmpty (cell C p)) :
    (skeletonLT C (d : ℕ∞) : Set X) = {(uniqueZeroCellPoint C : X)} := by
  refine subset_antisymm (fun x hx ↦ ?_) (singleton_subset_iff.2 ?_)
  · obtain ⟨p, hp, c, hxc⟩ := CWComplex.mem_skeletonLT_iff.1 hx
    have hpd : p ≠ d := (ENat.natCast_lt_natCast.1 hp).ne
    have hp0 : p = 0 := by
      by_contra h0
      exact (hother p h0 hpd).false c
    subst hp0
    rw [Subsingleton.elim c default, openCell_zero_eq_singleton] at hxc
    exact hxc
  · have hmem : (uniqueZeroCellPoint C : X) ∈ closedCell (C := C) 0 default := by
      simp [uniqueZeroCellPoint, closedCell_zero_eq_singleton]
    have h1d : ((1 : ℕ) : ℕ∞) ≤ (d : ℕ∞) := by
      exact_mod_cast Nat.pos_of_ne_zero hd
    exact skeletonLT_mono h1d (closedCell_subset_skeletonLT 0 default hmem)

private lemma map_eq_zeroCell_of_mem_sphere (hd : d ≠ 0)
    (hother : ∀ p, p ≠ 0 → p ≠ d → IsEmpty (cell C p)) (c : cell C d)
    {x : Fin d → ℝ} (hx : x ∈ sphere (0 : Fin d → ℝ) 1) :
    map (C := C) d c x = (uniqueZeroCellPoint C : X) := by
  have hmem : map (C := C) d c x ∈ (skeletonLT C (d : ℕ∞) : Set X) :=
    cellFrontier_subset_skeletonLT d c ⟨x, hx, rfl⟩
  rw [skeletonLT_eq_singleton_zeroCell C hd hother] at hmem
  exact hmem

private lemma cellSphereFun_closedBallToTopCatSphere (hd : d ≠ 0)
    (hother : ∀ p, p ≠ 0 → p ≠ d → IsEmpty (cell C p)) (c : cell C d)
    (x : closedBall (0 : Fin d → ℝ) 1) :
    cellSphereFun C c (closedBallToTopCatSphere.{u} d x) = TauCeti.cellMap c x := by
  apply Subtype.ext
  rw [cellSphereFun, closedBallToTopCatSphere, Homeomorph.symm_apply_apply,
    TauCeti.coe_cellMap_apply]
  rcases (mem_closedBall_zero_iff.1 x.property).lt_or_eq with hx | hx
  · rw [TauCeti.unitBallToOnePoint_apply_of_norm_lt hx]
    exact congrArg (map (C := C) d c)
      (OpenPartialHomeomorph.univUnitBall.right_inv (mem_ball_zero_iff.2 hx))
  · rw [TauCeti.unitBallToOnePoint_apply_of_one_le_norm hx.ge]
    exact (map_eq_zeroCell_of_mem_sphere C hd hother c (mem_sphere_zero_iff_norm.2 hx)).symm

private def cellSphereMap (hd : d ≠ 0) (hother : ∀ p, p ≠ 0 → p ≠ d → IsEmpty (cell C p))
    (c : cell C d) : C(TopCat.sphere.{u} d, C) :=
  ⟨cellSphereFun C c, by
    rw [(isQuotientMap_closedBallToTopCatSphere.{u} hd).continuous_iff]
    have hcomp : cellSphereFun C c ∘ closedBallToTopCatSphere.{u} d = TauCeti.cellMap c :=
      funext (cellSphereFun_closedBallToTopCatSphere C hd hother c)
    rw [hcomp]
    exact (TauCeti.cellMap c).continuous⟩

private lemma range_val_cellSphereMap (hd : d ≠ 0)
    (hother : ∀ p, p ≠ 0 → p ≠ d → IsEmpty (cell C p)) (c : cell C d) :
    range (fun s : TopCat.sphere.{u} d ↦ (cellSphereMap C hd hother c s : X)) =
      closedCell (C := C) d c := by
  have hcomp : (fun s ↦ (cellSphereMap C hd hother c s : X)) ∘
      closedBallToTopCatSphere.{u} d = fun x ↦ map (C := C) d c x.val := by
    funext x
    change (cellSphereFun C c (closedBallToTopCatSphere.{u} d x) : X) = _
    rw [cellSphereFun_closedBallToTopCatSphere C hd hother c x, TauCeti.coe_cellMap_apply]
  rw [← (surjective_closedBallToTopCatSphere.{u} hd).range_comp, hcomp]
  ext y
  simp [closedCell]

private def wedgeSumToSubspace (hd : d ≠ 0) {J : Type u} (e : cell C d ≃ J)
    (hother : ∀ p, p ≠ 0 → p ≠ d → IsEmpty (cell C p)) :
    C(TauCeti.WedgeSum (fun _ : J ↦ TopCat.sphereBasepoint.{u} d), C) :=
  TauCeti.WedgeSum.lift
    (fun j : J ↦ cellSphereMap C hd hother (e.symm j))
    (uniqueZeroCellPoint C)
    (fun j ↦ cellSphereFun_basepoint C (e.symm j))

private lemma wedgeSumToSubspace_base (hd : d ≠ 0) {J : Type u} (e : cell C d ≃ J)
    (hother : ∀ p, p ≠ 0 → p ≠ d → IsEmpty (cell C p)) :
    wedgeSumToSubspace C hd e hother
        (TauCeti.WedgeSum.base (fun _ : J ↦ TopCat.sphereBasepoint.{u} d)) =
      uniqueZeroCellPoint C :=
  TauCeti.WedgeSum.lift_base _ _ _

private lemma wedgeSumToSubspace_incl (hd : d ≠ 0) {J : Type u} (e : cell C d ≃ J)
    (hother : ∀ p, p ≠ 0 → p ≠ d → IsEmpty (cell C p)) (j : J) (s : TopCat.sphere.{u} d) :
    wedgeSumToSubspace C hd e hother
        (TauCeti.WedgeSum.incl (fun _ : J ↦ TopCat.sphereBasepoint.{u} d) j s) =
      cellSphereFun C (e.symm j) s :=
  TauCeti.WedgeSum.lift_incl
    (fun j : J ↦ cellSphereMap C hd hother (e.symm j))
    (uniqueZeroCellPoint C)
    (fun j ↦ cellSphereFun_basepoint C (e.symm j)) j s

private lemma wedgeSumToSubspace_injective (hd : d ≠ 0) {J : Type u} (e : cell C d ≃ J)
    (hother : ∀ p, p ≠ 0 → p ≠ d → IsEmpty (cell C p)) :
    Function.Injective (wedgeSumToSubspace C hd e hother) := by
  have hdisj0 (j : J) {s : TopCat.sphere.{u} d} (hs : s ≠ TopCat.sphereBasepoint.{u} d) :
      cellSphereFun C (e.symm j) s ≠ uniqueZeroCellPoint C := by
    intro h
    have hmem0 : (uniqueZeroCellPoint C : X) ∈ openCell (C := C) 0 default := by
      simp [uniqueZeroCellPoint, openCell_zero_eq_singleton]
    have hmemd : (uniqueZeroCellPoint C : X) ∈ openCell (C := C) d (e.symm j) := by
      rw [← congrArg Subtype.val h]
      exact cellSphereFun_mem_openCell C hs
    exact (disjoint_openCell_of_ne (by simp [hd.symm] :
      (⟨0, (default : cell C 0)⟩ : Σ n, cell C n) ≠ ⟨d, e.symm j⟩)).ne_of_mem hmem0 hmemd rfl
  intro u v huv
  induction u using TauCeti.WedgeSum.ind with
  | base =>
    induction v using TauCeti.WedgeSum.ind with
    | base => rfl
    | incl j s =>
      rw [wedgeSumToSubspace_base, wedgeSumToSubspace_incl] at huv
      by_cases hs : s = TopCat.sphereBasepoint.{u} d
      · rw [hs, TauCeti.WedgeSum.incl_apply_self]
      · exact absurd huv.symm (hdisj0 j hs)
  | incl i r =>
    by_cases hr : r = TopCat.sphereBasepoint.{u} d
    · rw [hr, TauCeti.WedgeSum.incl_apply_self] at huv ⊢
      induction v using TauCeti.WedgeSum.ind with
      | base => rfl
      | incl j s =>
        rw [wedgeSumToSubspace_base, wedgeSumToSubspace_incl] at huv
        by_cases hs : s = TopCat.sphereBasepoint.{u} d
        · rw [hs, TauCeti.WedgeSum.incl_apply_self]
        · exact absurd huv.symm (hdisj0 j hs)
    · induction v using TauCeti.WedgeSum.ind with
      | base =>
        rw [wedgeSumToSubspace_incl, wedgeSumToSubspace_base] at huv
        exact absurd huv (hdisj0 i hr)
      | incl j s =>
        by_cases hs : s = TopCat.sphereBasepoint.{u} d
        · rw [hs, TauCeti.WedgeSum.incl_apply_self, wedgeSumToSubspace_incl,
            wedgeSumToSubspace_base] at huv
          exact absurd huv (hdisj0 i hr)
        · rw [wedgeSumToSubspace_incl, wedgeSumToSubspace_incl] at huv
          have hi : (cellSphereFun C (e.symm i) r : X) ∈ openCell (C := C) d (e.symm i) :=
            cellSphereFun_mem_openCell C hr
          have hj : (cellSphereFun C (e.symm i) r : X) ∈ openCell (C := C) d (e.symm j) := by
            rw [congrArg Subtype.val huv]
            exact cellSphereFun_mem_openCell C hs
          have hij : e.symm i = e.symm j := by
            have hsig := eq_of_not_disjoint_openCell (not_disjoint_iff.2 ⟨_, hi, hj⟩)
            exact eq_of_heq (Sigma.mk.inj hsig).2
          obtain rfl : i = j := e.symm.injective hij
          exact congrArg (TauCeti.WedgeSum.incl _ i) (cellSphereFun_injOn C hr hs huv)

private lemma wedgeSumToSubspace_surjective (hd : d ≠ 0) {J : Type u} (e : cell C d ≃ J)
    (hother : ∀ p, p ≠ 0 → p ≠ d → IsEmpty (cell C p)) :
    Function.Surjective (wedgeSumToSubspace C hd e hother) := by
  intro y
  have hy : (y : X) ∈ ⋃ (p : ℕ) (c : cell C p), openCell (C := C) p c := by
    rw [CWComplex.iUnion_openCell_eq_complex]
    exact y.property
  obtain ⟨p, c, hpc⟩ := mem_iUnion₂.1 hy
  by_cases hp0 : p = 0
  · subst hp0
    rw [Subsingleton.elim c default, openCell_zero_eq_singleton] at hpc
    refine ⟨TauCeti.WedgeSum.base _, ?_⟩
    rw [wedgeSumToSubspace_base]
    exact Subtype.ext hpc.symm
  · by_cases hpd : p = d
    · subst hpd
      have hmem : (y : X) ∈
          range (fun s : TopCat.sphere.{u} p ↦ (cellSphereMap C hd hother c s : X)) := by
        rw [range_val_cellSphereMap]
        exact openCell_subset_closedCell p c hpc
      obtain ⟨s, hs⟩ := hmem
      refine ⟨TauCeti.WedgeSum.incl _ (e c) s, Subtype.ext ?_⟩
      rw [wedgeSumToSubspace_incl, Equiv.symm_apply_apply]
      exact hs
    · exact (hother p hp0 hpd).elim c

private lemma isClosedMap_wedgeSumToSubspace (hd : d ≠ 0) {J : Type u} (e : cell C d ≃ J)
    (hother : ∀ p, p ≠ 0 → p ≠ d → IsEmpty (cell C p)) :
    IsClosedMap (wedgeSumToSubspace C hd e hother) := by
  let F := wedgeSumToSubspace C hd e hother
  have hFinj : Function.Injective F := wedgeSumToSubspace_injective C hd e hother
  intro A hA
  have hval_emb : IsClosedEmbedding (Subtype.val : C → X) :=
    (RelCWComplex.isClosed (C := C)).isClosedEmbedding_subtypeVal
  rw [hval_emb.isClosed_iff_image_isClosed]
  refine (CWComplex.closed C (Subtype.val '' (F '' A))
    (Subtype.coe_image_subset C _)).2 fun p c ↦ ?_
  by_cases hp0 : p = 0
  · subst hp0
    rw [closedCell_zero_eq_singleton]
    exact ((Set.finite_singleton _).subset inter_subset_right).isClosed
  · by_cases hpd : p = d
    · subst hpd
      let j : J := e c
      let ιj := TauCeti.WedgeSum.incl (fun _ : J ↦ TopCat.sphereBasepoint.{u} p) j
      have hc_eq : e.symm j = c := Equiv.symm_apply_apply e c
      have hrange : closedCell (C := C) p c = range (fun s ↦ (F (ιj s) : X)) := by
        rw [← range_val_cellSphereMap C hd hother c]
        congr 1
        funext s
        simp only [F, ιj, wedgeSumToSubspace_incl, hc_eq]
        rfl
      have hinter : Subtype.val '' (F '' A) ∩ closedCell (C := C) p c =
          (fun s ↦ (F (ιj s) : X)) '' (ιj ⁻¹' A) := by
        ext x
        constructor
        · rintro ⟨⟨_, ⟨a, ha, rfl⟩, rfl⟩, hx⟩
          rw [hrange] at hx
          obtain ⟨s, hs⟩ := hx
          have hsa : ιj s = a := hFinj (Subtype.ext hs)
          exact ⟨s, by rwa [mem_preimage, hsa], hs⟩
        · rintro ⟨s, hs, rfl⟩
          exact ⟨⟨F (ιj s), ⟨ιj s, hs, rfl⟩, rfl⟩, hrange ▸ mem_range_self s⟩
      rw [hinter]
      have : CompactSpace (TopCat.sphere.{u} p) :=
        inferInstanceAs (CompactSpace (TopCat.diskBoundary.{u} (p + 1)))
      have hcomp_cont : Continuous (fun s : TopCat.sphere.{u} p ↦ (F (ιj s) : X)) :=
        continuous_subtypeVal.comp (F.continuous.comp ιj.continuous)
      exact ((hA.preimage ιj.continuous).isCompact.image hcomp_cont).isClosed
    · exact (hother p hp0 hpd).elim c

/-- **Positive-dimensional CW complex as a wedge of spheres (subspace form).** A Hausdorff CW
complex `C` with a unique `0`-cell, `J`-many `d`-cells (`d ≠ 0`), and no cells in any other
dimension is homeomorphic to `⋁_{j : J} S^d` for any index type `J : Type u`. -/
def subspaceHomeomorphSphereWedge (hd : d ≠ 0) {J : Type u} (e : cell C d ≃ J)
    (hother : ∀ p, p ≠ 0 → p ≠ d → IsEmpty (cell C p)) :
    C ≃ₜ TopCat.sphereWedge.{u} (fun _ : J ↦ d) :=
  let F := wedgeSumToSubspace C hd e hother
  let eF : TopCat.sphereWedge.{u} (fun _ : J ↦ d) ≃ C :=
    Equiv.ofBijective F
      ⟨wedgeSumToSubspace_injective C hd e hother,
        wedgeSumToSubspace_surjective C hd e hother⟩
  Homeomorph.symm
    { toEquiv := eF
      continuous_toFun := F.continuous
      continuous_invFun := continuous_iff_isClosed.2 fun A hA ↦ by
        change IsClosed (eF.symm ⁻¹' A)
        rw [← Equiv.image_eq_preimage_symm eF A]
        exact isClosedMap_wedgeSumToSubspace C hd e hother A hA }

/-- The inverse of `subspaceHomeomorphSphereWedge` sends the wedge basepoint to the unique `0`-cell
of `C`. -/
@[simp, grind =]
theorem subspaceHomeomorphSphereWedge_symm_base (hd : d ≠ 0) {J : Type u} (e : cell C d ≃ J)
    (hother : ∀ p, p ≠ 0 → p ≠ d → IsEmpty (cell C p)) :
    ((subspaceHomeomorphSphereWedge C hd e hother).symm
        (TauCeti.WedgeSum.base (fun _ : J ↦ TopCat.sphereBasepoint.{u} d)) : X) =
      map (C := C) 0 default ![] := by
  change (wedgeSumToSubspace C hd e hother
    (TauCeti.WedgeSum.base (fun _ : J ↦ TopCat.sphereBasepoint.{u} d)) : X) = _
  rw [wedgeSumToSubspace_base]
  rfl

/-- `subspaceHomeomorphSphereWedge` sends the unique `0`-cell of `C` to the wedge basepoint. -/
@[simp, grind =]
theorem subspaceHomeomorphSphereWedge_apply_zeroCell (hd : d ≠ 0) {J : Type u} (e : cell C d ≃ J)
    (hother : ∀ p, p ≠ 0 → p ≠ d → IsEmpty (cell C p)) :
    subspaceHomeomorphSphereWedge C hd e hother
        ⟨map (C := C) 0 default ![],
          closedCell_subset_complex 0 default (by simp [closedCell_zero_eq_singleton])⟩ =
      TauCeti.WedgeSum.base (fun _ : J ↦ TopCat.sphereBasepoint.{u} d) := by
  let h := subspaceHomeomorphSphereWedge C hd e hother
  let b : TopCat.sphereWedge.{u} (fun _ : J ↦ d) :=
    TauCeti.WedgeSum.base (fun _ : J ↦ TopCat.sphereBasepoint.{u} d)
  have h1 : h.symm b = uniqueZeroCellPoint C :=
    Subtype.ext (subspaceHomeomorphSphereWedge_symm_base C hd e hother)
  have h2 := congrArg h h1
  rw [h.apply_symm_apply] at h2
  exact h2.symm

end SubspacePositive

/-- **Positive-dimensional CW complex as a wedge of spheres.** A Hausdorff CW complex
`W` (`CWComplex (Set.univ : Set W)`) with a unique `0`-cell, `J`-many `d`-cells (`d ≠ 0`), and no
cells in any other dimension is homeomorphic to `⋁_{j : J} S^d` for any index type `J : Type u`. -/
def homeomorphSphereWedge {W : Type u} [TopologicalSpace W] [T2Space W]
    [CWComplex (univ : Set W)] [Unique (cell (univ : Set W) 0)] {d : ℕ} (hd : d ≠ 0)
    {J : Type u} (e : cell (univ : Set W) d ≃ J)
    (hother : ∀ p, p ≠ 0 → p ≠ d → IsEmpty (cell (univ : Set W) p)) :
    W ≃ₜ TopCat.sphereWedge.{u} (fun _ : J ↦ d) :=
  (Homeomorph.Set.univ W).symm.trans (subspaceHomeomorphSphereWedge (univ : Set W) hd e hother)

/-- The inverse of `homeomorphSphereWedge` sends the wedge basepoint to the unique `0`-cell of
`W`. -/
@[simp, grind =]
theorem homeomorphSphereWedge_symm_base {W : Type u} [TopologicalSpace W] [T2Space W]
    [CWComplex (univ : Set W)] [Unique (cell (univ : Set W) 0)] {d : ℕ} (hd : d ≠ 0)
    {J : Type u} (e : cell (univ : Set W) d ≃ J)
    (hother : ∀ p, p ≠ 0 → p ≠ d → IsEmpty (cell (univ : Set W) p)) :
    (homeomorphSphereWedge hd e hother).symm
        (TauCeti.WedgeSum.base (fun _ : J ↦ TopCat.sphereBasepoint.{u} d)) =
      map (C := (univ : Set W)) 0 default ![] :=
  subspaceHomeomorphSphereWedge_symm_base (univ : Set W) hd e hother

/-- `homeomorphSphereWedge` sends the unique `0`-cell of `W` to the wedge basepoint. -/
@[simp, grind =]
theorem homeomorphSphereWedge_apply_zeroCell {W : Type u} [TopologicalSpace W] [T2Space W]
    [CWComplex (univ : Set W)] [Unique (cell (univ : Set W) 0)] {d : ℕ} (hd : d ≠ 0)
    {J : Type u} (e : cell (univ : Set W) d ≃ J)
    (hother : ∀ p, p ≠ 0 → p ≠ d → IsEmpty (cell (univ : Set W) p)) :
    homeomorphSphereWedge hd e hother (map (C := (univ : Set W)) 0 default ![]) =
      TauCeti.WedgeSum.base (fun _ : J ↦ TopCat.sphereBasepoint.{u} d) :=
  subspaceHomeomorphSphereWedge_apply_zeroCell (univ : Set W) hd e hother

end PositiveDimensional

/-! ### 3. Unified finite sphere-bouquet homeomorphisms -/

section SphereBouquet

private def sphereHomeomorphLift (d : ℕ) :
    TopCat.sphere.{u} d ≃ₜ TopCat.sphere.{0} d :=
  Homeomorph.ulift.trans Homeomorph.ulift.symm

private lemma sphereHomeomorphLift_basepoint (d : ℕ) :
    sphereHomeomorphLift.{u} d (TopCat.sphereBasepoint.{u} d) =
      TopCat.sphereBasepoint.{0} d := by
  rw [sphereHomeomorphLift, TopCat.sphereBasepoint_def, TopCat.sphereBasepoint_def]
  rfl

private def sphereWedgeULiftHomeomorphBouquet (k d : ℕ) :
    TopCat.sphereWedge.{u} (fun _ : ULift.{u} (Fin k) ↦ d) ≃ₜ
      TopCat.sphereBouquet k d := by
  have hdef : TopCat.sphereBouquet k d = TopCat.sphereWedge.{0} (fun _ : Fin k ↦ d) :=
    TopCat.sphereBouquet_def k d
  rw [hdef]
  let S_u := fun _ : ULift.{u} (Fin k) ↦ TopCat.sphereBasepoint.{u} d
  let S_0 := fun _ : Fin k ↦ TopCat.sphereBasepoint.{0} d
  let liftMap : C(TopCat.sphere.{u} d, TopCat.sphere.{0} d) :=
    ⟨sphereHomeomorphLift.{u} d, (sphereHomeomorphLift.{u} d).continuous⟩
  let unliftMap : C(TopCat.sphere.{0} d, TopCat.sphere.{u} d) :=
    ⟨(sphereHomeomorphLift.{u} d).symm, (sphereHomeomorphLift.{u} d).symm.continuous⟩
  let fwd : C(TauCeti.WedgeSum S_u, TauCeti.WedgeSum S_0) :=
    TauCeti.WedgeSum.lift
      (fun i : ULift.{u} (Fin k) ↦ (TauCeti.WedgeSum.incl S_0 i.down).comp liftMap)
      (TauCeti.WedgeSum.base S_0)
      (fun i ↦ by
        change TauCeti.WedgeSum.incl S_0 i.down
            (sphereHomeomorphLift.{u} d (TopCat.sphereBasepoint.{u} d)) =
          TauCeti.WedgeSum.base S_0
        rw [sphereHomeomorphLift_basepoint.{u} d, TauCeti.WedgeSum.incl_apply_self])
  let bwd : C(TauCeti.WedgeSum S_0, TauCeti.WedgeSum S_u) :=
    TauCeti.WedgeSum.lift
      (fun i : Fin k ↦ (TauCeti.WedgeSum.incl S_u (ULift.up i)).comp unliftMap)
      (TauCeti.WedgeSum.base S_u)
      (fun i ↦ by
        change TauCeti.WedgeSum.incl S_u (ULift.up i)
            ((sphereHomeomorphLift.{u} d).symm (TopCat.sphereBasepoint.{0} d)) =
          TauCeti.WedgeSum.base S_u
        have hbp : (sphereHomeomorphLift.{u} d).symm (TopCat.sphereBasepoint.{0} d) =
            TopCat.sphereBasepoint.{u} d :=
          (sphereHomeomorphLift.{u} d).symm_apply_eq.mpr
            (sphereHomeomorphLift_basepoint.{u} d).symm
        rw [hbp, TauCeti.WedgeSum.incl_apply_self])
  refine
    { toFun := fwd
      invFun := bwd
      left_inv := fun x ↦ by
        change (bwd.comp fwd) x = ContinuousMap.id _ x
        congr 1
        refine TauCeti.WedgeSum.hom_ext
          (by simp only [ContinuousMap.comp_apply, fwd, bwd, TauCeti.WedgeSum.lift_base]; rfl)
          fun i ↦ ?_
        ext s
        simp only [ContinuousMap.comp_apply, fwd, bwd, TauCeti.WedgeSum.lift_incl, liftMap,
          unliftMap, ContinuousMap.coe_mk, Homeomorph.symm_apply_apply]
        rfl
      right_inv := fun y ↦ by
        change (fwd.comp bwd) y = ContinuousMap.id _ y
        congr 1
        refine TauCeti.WedgeSum.hom_ext
          (by simp only [ContinuousMap.comp_apply, fwd, bwd, TauCeti.WedgeSum.lift_base]; rfl)
          fun i ↦ ?_
        ext s
        simp only [ContinuousMap.comp_apply, fwd, bwd, TauCeti.WedgeSum.lift_incl, liftMap,
          unliftMap, ContinuousMap.coe_mk, Homeomorph.apply_symm_apply]
        rfl
      continuous_toFun := fwd.continuous
      continuous_invFun := bwd.continuous }

/-- Constructive homeomorphism `W ≃ₜ TopCat.sphereBouquet k 0` for a Hausdorff CW complex `W` with
`Option (Fin k)`-many `0`-cells and no positive-dimensional cells. -/
def homeomorphSphereBouquetZero {W : Type u} [TopologicalSpace W] [T2Space W]
    [CWComplex (univ : Set W)] {k : ℕ} (e₀ : cell (univ : Set W) 0 ≃ Option (Fin k))
    (hhigh : ∀ p, 1 ≤ p → IsEmpty (cell (univ : Set W) p)) :
    W ≃ₜ TopCat.sphereBouquet k 0 :=
  (homeomorphSphereWedgeZero (e₀.trans (Equiv.optionCongr Equiv.ulift.symm)) hhigh).trans
    (sphereWedgeULiftHomeomorphBouquet.{u} k 0)

/-- Constructive homeomorphism `W ≃ₜ TopCat.sphereBouquet k d` (`d ≠ 0`) for a Hausdorff CW complex
`W` with a unique `0`-cell, `Fin k`-many `d`-cells, and no cells in any other dimension. -/
def homeomorphSphereBouquet {W : Type u} [TopologicalSpace W] [T2Space W]
    [CWComplex (univ : Set W)] [Unique (cell (univ : Set W) 0)] {k d : ℕ} (hd : d ≠ 0)
    (e : cell (univ : Set W) d ≃ Fin k)
    (hother : ∀ p, p ≠ 0 → p ≠ d → IsEmpty (cell (univ : Set W) p)) :
    W ≃ₜ TopCat.sphereBouquet k d :=
  (homeomorphSphereWedge hd (e.trans Equiv.ulift.symm) hother).trans
    (sphereWedgeULiftHomeomorphBouquet.{u} k d)

/-- **Unified sphere-bouquet homeomorphism from cell cardinalities (subspace form).** If a
Hausdorff CW complex `C` has finite cell types in every dimension with
`Nat.card (cell C p) = (if p = 0 then 1 else 0) + (if p = d then k else 0)`, then `C` is
homeomorphic to `TopCat.sphereBouquet k d` (covering all `k, d : ℕ`, including `d = 0` and
`k = 0`). -/
theorem exists_subspaceHomeomorph_sphereBouquet_of_cell_card {X : Type u} [TopologicalSpace X]
    [T2Space X] (C : Set X) [CWComplex C] (k d : ℕ) (hfin : ∀ p, _root_.Finite (cell C p))
    (hcard : ∀ p : ℕ, Nat.card (cell C p) = (if p = 0 then 1 else 0) + if p = d then k else 0) :
    Nonempty (C ≃ₜ TopCat.sphereBouquet k d) := by
  by_cases hd : d = 0
  · subst hd
    have : _root_.Finite (cell C 0) := hfin 0
    let _ : Fintype (cell C 0) := Fintype.ofFinite (cell C 0)
    have h0 : Fintype.card (cell C 0) = Fintype.card (Option (ULift.{u} (Fin k))) := by
      rw [← Nat.card_eq_fintype_card, hcard 0]
      simp [Nat.add_comm]
    let e₀ : cell C 0 ≃ Option (ULift.{u} (Fin k)) := Fintype.equivOfCardEq h0
    have hhigh : ∀ p, 1 ≤ p → IsEmpty (cell C p) := fun p hp ↦ by
      have hp0 : p ≠ 0 := by omega
      have : _root_.Finite (cell C p) := hfin p
      let _ : Fintype (cell C p) := Fintype.ofFinite (cell C p)
      exact Fintype.card_eq_zero_iff.1
        (by rw [← Nat.card_eq_fintype_card]; simpa [hp0] using hcard p)
    exact ⟨(subspaceHomeomorphSphereWedgeZero C e₀ hhigh).trans
      (sphereWedgeULiftHomeomorphBouquet.{u} k 0)⟩
  · have h0 : Nat.card (cell C 0) = 1 := by
      simpa [Ne.symm hd] using hcard 0
    have : _root_.Finite (cell C 0) := hfin 0
    obtain ⟨hsub, hne⟩ := Nat.card_eq_one_iff_unique.1 h0
    let _ : Unique (cell C 0) := uniqueOfSubsingleton (Classical.choice hne)
    have : _root_.Finite (cell C d) := hfin d
    let _ : Fintype (cell C d) := Fintype.ofFinite (cell C d)
    have hd_card : Fintype.card (cell C d) = Fintype.card (ULift.{u} (Fin k)) := by
      rw [← Nat.card_eq_fintype_card, hcard d]
      simp [hd]
    let ed : cell C d ≃ ULift.{u} (Fin k) := Fintype.equivOfCardEq hd_card
    have hother : ∀ p, p ≠ 0 → p ≠ d → IsEmpty (cell C p) := fun p hp0 hpd ↦ by
      have : _root_.Finite (cell C p) := hfin p
      let _ : Fintype (cell C p) := Fintype.ofFinite (cell C p)
      exact Fintype.card_eq_zero_iff.1
        (by rw [← Nat.card_eq_fintype_card]; simpa [hp0, hpd] using hcard p)
    exact ⟨(subspaceHomeomorphSphereWedge C hd ed hother).trans
      (sphereWedgeULiftHomeomorphBouquet.{u} k d)⟩

/-- **Unified sphere-bouquet homeomorphism from cell cardinalities.** If a Hausdorff CW complex
`W` (`CWComplex (Set.univ : Set W)`) has finite cell types in every dimension with
`Nat.card (cell (univ : Set W) p) = (if p = 0 then 1 else 0) + (if p = d then k else 0)`, then `W`
is homeomorphic to `TopCat.sphereBouquet k d` (covering all `k, d : ℕ`, including `d = 0` and
`k = 0`). -/
theorem exists_homeomorph_sphereBouquet_of_cell_card {W : Type u} [TopologicalSpace W] [T2Space W]
    [CWComplex (univ : Set W)] (k d : ℕ) (hfin : ∀ p, _root_.Finite (cell (univ : Set W) p))
    (hcard : ∀ p : ℕ,
      Nat.card (cell (univ : Set W) p) = (if p = 0 then 1 else 0) + if p = d then k else 0) :
    Nonempty (W ≃ₜ TopCat.sphereBouquet k d) := by
  obtain ⟨e⟩ := exists_subspaceHomeomorph_sphereBouquet_of_cell_card (univ : Set W) k d hfin hcard
  exact ⟨(Homeomorph.Set.univ W).symm.trans e⟩

end SphereBouquet

/-! ### 4. Concrete positive witnesses -/

section Witnesses

/-- Concrete witness: the empty sphere bouquet `TopCat.sphereBouquet 0 d` is a one-point space. -/
theorem subsingleton_sphereBouquet_zero (d : ℕ) : Subsingleton (TopCat.sphereBouquet 0 d) := by
  rw [TopCat.sphereBouquet_def, TopCat.sphereWedge_def]
  exact inferInstance

/-- Concrete witness: `TopCat.sphereBouquet 2 0` (the wedge of two `0`-spheres) has cardinality
`3`. -/
theorem nat_card_sphereBouquet_two_zero : Nat.card (TopCat.sphereBouquet 2 0) = 3 := by
  rw [TopCat.sphereBouquet_def, ← Nat.card_congr (optionEquivSphereWedgeZero (Fin 2)),
    Nat.card_eq_fintype_card]
  simp

/-- Concrete witness: for every `d : ℕ`, the Euclidean `d`-sphere with its minimal CW structure
`TauCeti.sphereCWComplex` is homeomorphic to `TopCat.sphereBouquet 1 d`. -/
theorem nonempty_sphere_homeomorph_sphereBouquet_one (d : ℕ) :
    Nonempty
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 ≃ₜ TopCat.sphereBouquet 1 d) := by
  have h : Fintype.card (Fin (d + 1)) = d + 1 := Fintype.card_fin (d + 1)
  let _ := TauCeti.sphereCWComplex h
  have hfin : RelCWComplex.Finite (Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :=
    TauCeti.finite_sphereCWComplex h
  exact exists_subspaceHomeomorph_sphereBouquet_of_cell_card
    (Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) 1 d
    (fun p ↦ hfin.finite_cell p)
    (fun p ↦ TauCeti.nat_card_cell_sphereCWComplex h p)

/-- Concrete witness: the unit circle `S^1 ⊆ ℝ^2` is homeomorphic to `TopCat.sphereBouquet 1 1`. -/
theorem nonempty_sphereOne_homeomorph_sphereBouquet_one_one :
    Nonempty (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ≃ₜ TopCat.sphereBouquet 1 1) :=
  nonempty_sphere_homeomorph_sphereBouquet_one 1

/-- Concrete whole-space witness: the CW wedge of two circles `TauCeti.WedgeSum.circleCWComplex` is
homeomorphic to `TopCat.sphereBouquet 2 1`. -/
theorem nonempty_wedgeCircles_homeomorph_sphereBouquet_two_one :
    Nonempty (TauCeti.WedgeSum (fun _ : Fin 2 ↦ (1 : Circle)) ≃ₜ TopCat.sphereBouquet 2 1) :=
  ⟨homeomorphSphereBouquet (k := 2) (d := 1) one_ne_zero
    TauCeti.WedgeSum.circleCellOneEquiv
    (fun p hp0 hp1 ↦ TauCeti.WedgeSum.isEmpty_cell_circleCWComplex (by omega))⟩

end Witnesses

end Topology.CWComplex
