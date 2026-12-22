module

public import PaperLib.Analysis.PolyhedralBanach.Polytope
public import PaperLib.Geometry.RandomPolytope.HausdorffAttainment
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Convex.ConvexSpace.Defs
public import Mathlib.Topology.MetricSpace.CoveringNumbers

import Mathlib.Analysis.Normed.Operator.LinearIsometry
import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Hausdorff Distance of Convex Hulls, Polytope Sections, and Simplex Covering Numbers

Three foundational results in finite-dimensional convex geometry and metric entropy:
1. **Hausdorff non-expansiveness of the convex hull** (`Metric`): in any real normed space,
   taking convex hulls cannot increase the Hausdorff distance between nonempty bounded sets,
   with finite-family and finite-type vertex-perturbation corollaries.
2. **Polytope–affine intersections and affine dimension drop** (`Convex`): every affine subspace
   of a finite-dimensional real normed space is a closed convex polyhedron, intersecting a
   polytope with an affine subspace preserves being a polytope whenever nonempty, and the
   intersection of two affine subspaces drops in dimension unless one is contained in the other.
3. **Standard Euclidean simplex and covering numbers** (`Metric`): the standard simplex
   `euclideanStdSimplex d` in `EuclideanSpace ℝ (Fin d)`, `ℓ¹`/`ℓ²` norm comparisons, explicit
   external and internal covering-number upper bounds `(⌈2d/ε⌉)^{d-1}` and `(3d/ε)^{d-1}`,
   the singleton case `d = 1`, and concrete `d = 2` lower/upper sharpness witnesses.

## Main declarations

- **Hausdorff distance under convex hull** (`Metric`):
  `Metric.hausdorffDist_convexHull_le_hausdorffDist`,
  `Metric.hausdorffDist_convexHull_finset_image_le`,
  `Metric.hausdorffDist_convexHull_image_le`.
- **Polytope–affine sections and affine dimension drop** (`Convex`):
  `Convex.isConvexPolyhedron_affineSubspace`, `Convex.isClosed_affineSubspace`,
  `Convex.IsCompactPolyhedron.inter_affineSubspace`, `Convex.IsPolytope.inter_affineSubspace`,
  `Convex.affineSubspace_inf_finrank_lt_or_le`, `Convex.affineSubspace_inf_finrank_lt_or_eq`.
- **Standard Euclidean simplex and covering numbers** (`Metric`):
  `Metric.euclideanStdSimplex`, `Metric.euclideanStdSimplex_def`,
  `Metric.mem_euclideanStdSimplex_iff`, `Metric.mem_euclideanStdSimplex_iff_exists_stdSimplex`,
  `Metric.euclideanStdSimplex_eq_range_stdSimplex`, `Metric.euclideanStdSimplex_zero`,
  `Metric.euclideanStdSimplex_one`, `Metric.euclideanStdSimplex_nonempty`,
  `Metric.convex_euclideanStdSimplex`, `Metric.isCompact_euclideanStdSimplex`,
  `Metric.norm_le_sum_abs`, `Metric.norm_sub_le_sum_abs`, `Metric.sum_abs_le_sqrt_mul_norm`,
  `Metric.coveringNumber_euclideanStdSimplex_one_eq`,
  `Metric.externalCoveringNumber_euclideanStdSimplex_le`,
  `Metric.coveringNumber_euclideanStdSimplex_le`,
  `Metric.coveringNumber_euclideanStdSimplex_le_add_one`,
  `Metric.coveringNumber_euclideanStdSimplex_ne_top`,
  `Metric.toNat_coveringNumber_euclideanStdSimplex_le`,
  `Metric.two_le_coveringNumber_euclideanStdSimplex_two`,
  `Metric.coveringNumber_euclideanStdSimplex_two_le`,
  `Metric.coveringNumber_euclideanStdSimplex_two_large_eq`.

## References

* Sunrit Chakraborty, Rayleigh Lei, XuanLong Nguyen, *Learning topic hierarchies by
  tree-directed latent variable models*, arXiv:2408.14327 (2024) (source licensed under CC BY
  4.0).
-/

public section

open Set
open scoped NNReal

/-! ### 1. Hausdorff distance under convex hull -/

namespace Metric

section HausdorffConvexHull

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma infDist_convexHull_le_hausdorffDist {s t : Set E}
    (hs_ne : s.Nonempty) (ht_ne : t.Nonempty)
    (hs_bdd : Bornology.IsBounded s) (ht_bdd : Bornology.IsBounded t)
    {x : E} (hx : x ∈ convexHull ℝ s) :
    Metric.infDist x (convexHull ℝ t) ≤ Metric.hausdorffDist s t := by
  have hne_top : Metric.hausdorffEDist s t ≠ ⊤ :=
    Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded hs_ne ht_ne hs_bdd ht_bdd
  have hconv : Convex ℝ {y : E | Metric.infDist y (convexHull ℝ t) ≤ Metric.hausdorffDist s t} :=
    by
      have h := (Metric.convexOn_infDist (convex_convexHull ℝ t)).convex_le
        (Metric.hausdorffDist s t)
      simpa using h
  refine convexHull_min ?_ hconv hx
  intro a ha
  exact (Metric.infDist_le_infDist_of_subset (subset_convexHull ℝ t) ht_ne).trans
    (Metric.infDist_le_hausdorffDist_of_mem ha hne_top)

/-- Taking convex hulls is non-expansive for the Hausdorff distance between nonempty bounded sets
in any real normed space. -/
theorem hausdorffDist_convexHull_le_hausdorffDist {s t : Set E}
    (hs_ne : s.Nonempty) (ht_ne : t.Nonempty)
    (hs_bdd : Bornology.IsBounded s) (ht_bdd : Bornology.IsBounded t) :
    Metric.hausdorffDist (convexHull ℝ s) (convexHull ℝ t) ≤ Metric.hausdorffDist s t := by
  refine Metric.hausdorffDist_le_of_infDist Metric.hausdorffDist_nonneg ?_ ?_
  · intro x hx
    exact infDist_convexHull_le_hausdorffDist hs_ne ht_ne hs_bdd ht_bdd hx
  · intro y hy
    rw [Metric.hausdorffDist_comm]
    exact infDist_convexHull_le_hausdorffDist ht_ne hs_ne ht_bdd hs_bdd hy

/-- **Vertex-perturbation bound (Finset form)**: the Hausdorff distance between the convex hulls
of two finite indexed point families is at most the maximum pointwise distance. -/
theorem hausdorffDist_convexHull_finset_image_le {ι : Type*} {I : Finset ι} (hI : I.Nonempty)
    (f g : ι → E) :
    Metric.hausdorffDist (convexHull ℝ (f '' (I : Set ι))) (convexHull ℝ (g '' (I : Set ι))) ≤
      I.sup' hI (fun i ↦ dist (f i) (g i)) := by
  have hfs_ne : (f '' (I : Set ι)).Nonempty := hI.to_set.image f
  have hgs_ne : (g '' (I : Set ι)).Nonempty := hI.to_set.image g
  have hfs_bdd : Bornology.IsBounded (f '' (I : Set ι)) :=
    (I.finite_toSet.image f).isBounded
  have hgs_bdd : Bornology.IsBounded (g '' (I : Set ι)) :=
    (I.finite_toSet.image g).isBounded
  refine (hausdorffDist_convexHull_le_hausdorffDist hfs_ne hgs_ne hfs_bdd hgs_bdd).trans ?_
  have hr_nonneg : 0 ≤ I.sup' hI (fun i ↦ dist (f i) (g i)) :=
    Finset.le_sup'_of_le _ hI.choose_spec dist_nonneg
  refine Metric.hausdorffDist_le_of_infDist hr_nonneg ?_ ?_
  · rintro _ ⟨i, hi, rfl⟩
    have hmem : g i ∈ g '' (I : Set ι) := ⟨i, hi, rfl⟩
    exact (Metric.infDist_le_dist_of_mem hmem).trans
      (Finset.le_sup' (fun j ↦ dist (f j) (g j)) hi)
  · rintro _ ⟨i, hi, rfl⟩
    have hmem : f i ∈ f '' (I : Set ι) := ⟨i, hi, rfl⟩
    calc Metric.infDist (g i) (f '' (I : Set ι))
        ≤ dist (g i) (f i) := Metric.infDist_le_dist_of_mem hmem
      _ = dist (f i) (g i) := dist_comm _ _
      _ ≤ I.sup' hI (fun j ↦ dist (f j) (g j)) :=
        Finset.le_sup' (fun j ↦ dist (f j) (g j)) hi

/-- **Vertex-perturbation bound (finite-type form)**: the Hausdorff distance between the convex
hulls of the ranges of two maps from a nonempty finite type is at most `⨆ i, dist (f i) (g i)`. -/
theorem hausdorffDist_convexHull_image_le {ι : Type*} [Finite ι] [Nonempty ι] (f g : ι → E) :
    Metric.hausdorffDist (convexHull ℝ (Set.range f)) (convexHull ℝ (Set.range g)) ≤
      ⨆ i, dist (f i) (g i) := by
  have : Fintype ι := Fintype.ofFinite ι
  have hrf : Set.range f = f '' ((Finset.univ : Finset ι) : Set ι) := by
    rw [Finset.coe_univ, Set.image_univ]
  have hrg : Set.range g = g '' ((Finset.univ : Finset ι) : Set ι) := by
    rw [Finset.coe_univ, Set.image_univ]
  rw [hrf, hrg]
  refine (hausdorffDist_convexHull_finset_image_le Finset.univ_nonempty f g).trans ?_
  exact Finset.sup'_le _ _ fun i _ ↦
    le_ciSup (Set.finite_range (fun j ↦ dist (f j) (g j))).bddAbove i

end HausdorffConvexHull

end Metric

/-! ### 2. Polytope–affine intersections and affine dimension drop -/

namespace Convex

section PolytopeAffine

variable {E : Type*}

private lemma isConvexPolyhedron_empty [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] :
    TauCeti.IsConvexPolyhedron (∅ : Set E) := by
  have hempty : (∅ : Set E) =
      {x : E | ∀ _ : Fin 1, ContinuousAffineMap.const ℝ E (1 : ℝ) x ≤ 0} := by
    ext x
    simp
  rw [hempty]
  exact TauCeti.isConvexPolyhedron_setOf_forall _

private def continuousAffineSubConst [NormedAddCommGroup E] [NormedSpace ℝ E]
    (φ : E →L[ℝ] ℝ) (c : ℝ) : E →ᴬ[ℝ] ℝ where
  toFun x := φ x - c
  linear := φ.toLinearMap
  map_vadd' p v := by
    simp only [vadd_eq_add, ContinuousLinearMap.coe_coe, map_add]
    ring
  cont := φ.continuous.sub continuous_const

/-- Every affine subspace of a finite-dimensional real normed space is a convex polyhedron. -/
theorem isConvexPolyhedron_affineSubspace [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (A : AffineSubspace ℝ E) :
    TauCeti.IsConvexPolyhedron (A : Set E) := by
  rcases (A : Set E).eq_empty_or_nonempty with hA | ⟨p, hp⟩
  · rw [hA]
    exact isConvexPolyhedron_empty
  · let W : Submodule ℝ E := A.direction
    let k : ℕ := Module.finrank ℝ (E ⧸ W)
    let b : Module.Basis (Fin k) ℝ (E ⧸ W) := Module.finBasis ℝ (E ⧸ W)
    let φ : Fin k → (E →L[ℝ] ℝ) := fun i ↦
      ((b.coord i).comp W.mkQ).toContinuousLinearMap
    let g : Fin k ⊕ Fin k → (E →ᴬ[ℝ] ℝ) := Sum.elim
      (fun i ↦ continuousAffineSubConst (φ i) (φ i p))
      (fun i ↦ continuousAffineSubConst (-(φ i)) (-(φ i p)))
    have hset : (A : Set E) = {x : E | ∀ j : Fin k ⊕ Fin k, g j x ≤ 0} := by
      ext x
      simp only [SetLike.mem_coe, Set.mem_ofPred_eq, Sum.forall]
      have hcoord : (∀ i : Fin k, φ i (x - p) = 0) ↔ x ∈ A := by
        constructor
        · intro hzero
          have hq : W.mkQ (x - p) = 0 := b.ext_elem fun i ↦ by
            simpa [φ] using hzero i
          have hmemW : x -ᵥ p ∈ A.direction := by
            rwa [vsub_eq_sub, ← Submodule.Quotient.mk_eq_zero]
          have hadd : (x -ᵥ p) +ᵥ p ∈ A := AffineSubspace.vadd_mem_of_mem_direction hmemW hp
          simpa using hadd
        · intro hx i
          have hmemW : x - p ∈ W := by
            simpa [vsub_eq_sub, W] using AffineSubspace.vsub_mem_direction hx hp
          have hq : W.mkQ (x - p) = 0 := (Submodule.Quotient.mk_eq_zero W).mpr hmemW
          simp [φ, hq]
      rw [← hcoord]
      constructor
      · intro h
        exact ⟨fun i ↦ by
          have := h i
          rw [map_sub] at this
          change φ i x - φ i p ≤ 0
          linarith,
          fun i ↦ by
          have := h i
          rw [map_sub] at this
          change -(φ i x) - -(φ i p) ≤ 0
          linarith⟩
      · intro ⟨h1, h2⟩ i
        have h1' : φ i x - φ i p ≤ 0 := h1 i
        have h2' : -(φ i x) - -(φ i p) ≤ 0 := h2 i
        rw [map_sub]
        linarith
    rw [hset]
    exact TauCeti.isConvexPolyhedron_setOf_forall g

/-- Every affine subspace of a finite-dimensional real normed space is closed. -/
theorem isClosed_affineSubspace [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (A : AffineSubspace ℝ E) :
    IsClosed (A : Set E) :=
  (isConvexPolyhedron_affineSubspace A).isClosed

/-- Intersecting a compact convex polyhedron with an affine subspace produces a compact convex
polyhedron whenever the intersection is nonempty. -/
theorem IsCompactPolyhedron.inter_affineSubspace [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {P : Set E} (hP : IsCompactPolyhedron P)
    (A : AffineSubspace ℝ E) (hne : (P ∩ (A : Set E)).Nonempty) :
    IsCompactPolyhedron (P ∩ (A : Set E)) :=
  ⟨hne, hP.isCompact.inter_right (isClosed_affineSubspace A),
    hP.isConvexPolyhedron.inter (isConvexPolyhedron_affineSubspace A)⟩

/-- Intersecting a polytope with an affine subspace produces a polytope whenever the intersection
is nonempty. -/
theorem IsPolytope.inter_affineSubspace [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {P : Set E} (hP : IsPolytope P)
    (A : AffineSubspace ℝ E) (hne : (P ∩ (A : Set E)).Nonempty) :
    IsPolytope (P ∩ (A : Set E)) := by
  have hPne : P.Nonempty := hne.mono inter_subset_left
  have hPc : IsCompactPolyhedron P :=
    isCompactPolyhedron_iff_nonempty_and_isPolytope.mpr ⟨hPne, hP⟩
  exact (isCompactPolyhedron_iff_nonempty_and_isPolytope.mp
    (hPc.inter_affineSubspace A hne)).2

/-- **Affine dimension drop (containment form)**: for two affine subspaces `A₁, A₂` of a
finite-dimensional real vector space, either they are disjoint, or `A₁ ⊓ A₂` has strictly smaller
direction dimension than `A₁`, or `A₁ ≤ A₂`. -/
theorem affineSubspace_inf_finrank_lt_or_le [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] (A₁ A₂ : AffineSubspace ℝ E) :
    (A₁ : Set E) ∩ (A₂ : Set E) = ∅ ∨
      Module.finrank ℝ (A₁ ⊓ A₂).direction < Module.finrank ℝ A₁.direction ∨
      A₁ ≤ A₂ := by
  rcases ((A₁ : Set E) ∩ (A₂ : Set E)).eq_empty_or_nonempty with hempty | ⟨p, hp₁, hp₂⟩
  · exact Or.inl hempty
  · right
    have hdir : (A₁ ⊓ A₂).direction = A₁.direction ⊓ A₂.direction :=
      AffineSubspace.direction_inf_of_mem hp₁ hp₂
    have hle_dir : (A₁ ⊓ A₂).direction ≤ A₁.direction := by
      rw [hdir]
      exact inf_le_left
    have hfin_le : Module.finrank ℝ (A₁ ⊓ A₂).direction ≤ Module.finrank ℝ A₁.direction :=
      Submodule.finrank_mono hle_dir
    rcases lt_or_eq_of_le hfin_le with hlt | heq
    · exact Or.inl hlt
    · right
      have hdir_eq : (A₁ ⊓ A₂).direction = A₁.direction :=
        Submodule.eq_of_le_of_finrank_eq hle_dir heq
      have hdir_le : A₁.direction ≤ A₂.direction := by
        rw [← hdir_eq, hdir]
        exact inf_le_right
      intro x hx₁
      have hvsub : x -ᵥ p ∈ A₂.direction :=
        hdir_le (AffineSubspace.vsub_mem_direction hx₁ hp₁)
      have hadd : (x -ᵥ p) +ᵥ p ∈ A₂ :=
        AffineSubspace.vadd_mem_of_mem_direction hvsub hp₂
      simpa using hadd

/-- **Affine dimension drop (equal-dimension form)**: if two affine subspaces `A₁, A₂` of a
finite-dimensional real vector space have equal direction dimension, then either they are
disjoint, or `A₁ ⊓ A₂` has strictly smaller direction dimension, or `A₁ = A₂`. -/
theorem affineSubspace_inf_finrank_lt_or_eq [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] {A₁ A₂ : AffineSubspace ℝ E}
    (hdim : Module.finrank ℝ A₁.direction = Module.finrank ℝ A₂.direction) :
    (A₁ : Set E) ∩ (A₂ : Set E) = ∅ ∨
      Module.finrank ℝ (A₁ ⊓ A₂).direction < Module.finrank ℝ A₁.direction ∨
      A₁ = A₂ := by
  rcases affineSubspace_inf_finrank_lt_or_le A₁ A₂ with hempty | hlt | hle
  · exact Or.inl hempty
  · exact Or.inr (Or.inl hlt)
  · rcases (A₁ : Set E).eq_empty_or_nonempty with hA₁ | ⟨p, hp₁⟩
    · exact Or.inl (by simp [hA₁])
    · right; right
      have hp₂ : p ∈ A₂ := hle hp₁
      have hdir_le : A₁.direction ≤ A₂.direction := AffineSubspace.direction_le hle
      have hdir_eq : A₁.direction = A₂.direction :=
        Submodule.eq_of_le_of_finrank_eq hdir_le hdim
      ext x
      constructor
      · exact fun hx ↦ hle hx
      · intro hx₂
        have hvsub : x -ᵥ p ∈ A₁.direction := by
          rw [hdir_eq]
          exact AffineSubspace.vsub_mem_direction hx₂ hp₂
        have hadd : (x -ᵥ p) +ᵥ p ∈ A₁ :=
          AffineSubspace.vadd_mem_of_mem_direction hvsub hp₁
        simpa using hadd

end PolytopeAffine

end Convex

/-! ### 3. Standard Euclidean simplex and covering number bounds -/

namespace Metric

section EuclideanSimplex

/-- The standard probability simplex in `EuclideanSpace ℝ (Fin d)`. -/
def euclideanStdSimplex (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1}

theorem euclideanStdSimplex_def (d : ℕ) :
    euclideanStdSimplex d = {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1} := by rfl

@[simp, grind =]
theorem mem_euclideanStdSimplex_iff {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ euclideanStdSimplex d ↔ (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1 := by rfl

/-- Membership in `euclideanStdSimplex d` coincides with being the `WithLp.toLp 2` embedding
of an element of `Convexity.StdSimplex ℝ (Fin d)`. -/
theorem mem_euclideanStdSimplex_iff_exists_stdSimplex {d : ℕ}
    {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ euclideanStdSimplex d ↔
      ∃ t : Convexity.StdSimplex ℝ (Fin d),
        WithLp.toLp 2 (t.weights : Fin d → ℝ) = x := by
  have hrange :
      (WithLp.ofLp x : Fin d → ℝ) ∈
        Set.range (fun t : Convexity.StdSimplex ℝ (Fin d) ↦ (t.weights : Fin d → ℝ)) ↔
      x ∈ euclideanStdSimplex d := by
    rw [Convexity.StdSimplex.range_toFun_comp_weights]
    simp [mem_euclideanStdSimplex_iff]
  rw [← hrange]
  constructor
  · rintro ⟨t, ht⟩
    exact ⟨t, by ext i; exact congrFun ht i⟩
  · rintro ⟨t, rfl⟩
    exact ⟨t, rfl⟩

theorem euclideanStdSimplex_eq_range_stdSimplex (d : ℕ) :
    euclideanStdSimplex d =
      Set.range
        (fun t : Convexity.StdSimplex ℝ (Fin d) ↦
          WithLp.toLp 2 (t.weights : Fin d → ℝ)) := by
  ext x
  exact mem_euclideanStdSimplex_iff_exists_stdSimplex

@[simp]
theorem euclideanStdSimplex_zero : euclideanStdSimplex 0 = ∅ := by
  ext x
  simp [mem_euclideanStdSimplex_iff]

theorem euclideanStdSimplex_one :
    euclideanStdSimplex 1 = {WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))} := by
  ext x
  simp only [mem_euclideanStdSimplex_iff, Fin.forall_fin_one, Fin.sum_univ_one, mem_singleton_iff]
  constructor
  · rintro ⟨_, hx⟩
    ext i
    fin_cases i
    exact hx
  · rintro rfl
    exact ⟨by norm_num, rfl⟩

theorem euclideanStdSimplex_nonempty (d : ℕ) [NeZero d] :
    (euclideanStdSimplex d).Nonempty := by
  rw [euclideanStdSimplex_eq_range_stdSimplex]
  exact ⟨_, Set.mem_range_self (Convexity.StdSimplex.single (R := ℝ) (0 : Fin d))⟩

theorem convex_euclideanStdSimplex (d : ℕ) : Convex ℝ (euclideanStdSimplex d) := by
  intro x hx y hy a b ha hb hab
  rw [mem_euclideanStdSimplex_iff] at hx hy ⊢
  refine ⟨fun i ↦ add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i)), ?_⟩
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
    ← Finset.mul_sum, hx.2, hy.2, mul_one, hab]

theorem isCompact_euclideanStdSimplex (d : ℕ) : IsCompact (euclideanStdSimplex d) := by
  rw [euclideanStdSimplex_eq_range_stdSimplex]
  refine isCompact_range ?_
  exact (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).comp
    (Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin d)).continuous

end EuclideanSimplex

section NormComparison

private lemma sum_sq_le_sq_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    ∑ i ∈ s, f i ^ 2 ≤ (∑ i ∈ s, f i) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have ha0 : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hs0 : ∀ i ∈ s, 0 ≤ f i := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hsum0 : 0 ≤ ∑ i ∈ s, f i := Finset.sum_nonneg hs0
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have hih := ih hs0
    nlinarith

/-- In `EuclideanSpace ℝ (Fin d)`, the Euclidean `ℓ²` norm is bounded above by the `ℓ¹` norm. -/
theorem norm_le_sum_abs {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    ‖x‖ ≤ ∑ i, |x i| := by
  rw [EuclideanSpace.norm_eq]
  refine Real.sqrt_le_iff.mpr ⟨Finset.sum_nonneg fun i _ ↦ abs_nonneg (x i), ?_⟩
  simpa only [Real.norm_eq_abs] using
    sum_sq_le_sq_sum Finset.univ (f := fun i ↦ |x i|) (fun i _ ↦ abs_nonneg (x i))

/-- In `EuclideanSpace ℝ (Fin d)`, the Euclidean distance `‖x - y‖` is bounded above by the `ℓ¹`
distance `∑ i, |x i - y i|`. -/
theorem norm_sub_le_sum_abs {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) :
    ‖x - y‖ ≤ ∑ i, |x i - y i| := by
  simpa [PiLp.sub_apply] using norm_le_sum_abs (x - y)

/-- In `EuclideanSpace ℝ (Fin d)`, the `ℓ¹` norm is at most `√d` times the Euclidean `ℓ²` norm. -/
theorem sum_abs_le_sqrt_mul_norm {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    ∑ i, |x i| ≤ Real.sqrt d * ‖x‖ := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin d))
    (fun i ↦ |x i|) (fun _ ↦ (1 : ℝ))
  have hsq : (∑ i : Fin d, |x i|) ^ 2 ≤ (Real.sqrt d * ‖x‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg d), EuclideanSpace.norm_eq,
      Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)]
    simpa [Real.norm_eq_abs, mul_comm] using hcs
  have h1 : 0 ≤ ∑ i : Fin d, |x i| := Finset.sum_nonneg fun i _ ↦ abs_nonneg _
  have h2 : 0 ≤ Real.sqrt d * ‖x‖ := mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
  nlinarith

end NormComparison

section CoveringBounds

private lemma exists_grid_midpoint {M : ℕ} (hM : 0 < M) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ∃ k : Fin M, |t - ((k : ℝ) + 1 / 2) / (M : ℝ)| ≤ 1 / (2 * (M : ℝ)) := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  let k : ℕ := min (Nat.floor (t * (M : ℝ))) (M - 1)
  have hk_lt : k < M := lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt hM Nat.one_pos)
  refine ⟨⟨k, hk_lt⟩, ?_⟩
  have hk_le : (k : ℝ) ≤ t * (M : ℝ) := by
    have h1 : (k : ℝ) ≤ (Nat.floor (t * (M : ℝ)) : ℝ) := by
      exact_mod_cast min_le_left _ _
    exact h1.trans (Nat.floor_le (mul_nonneg ht0 hM_pos.le))
  have hle_k1 : t * (M : ℝ) ≤ (k : ℝ) + 1 := by
    by_cases hcmp : Nat.floor (t * (M : ℝ)) ≤ M - 1
    · have hk_eq : k = Nat.floor (t * (M : ℝ)) := min_eq_left hcmp
      rw [hk_eq]
      exact (Nat.lt_floor_add_one (t * (M : ℝ))).le
    · have hk_eq : k = M - 1 := min_eq_right (le_of_not_ge hcmp)
      rw [hk_eq, Nat.cast_sub (Nat.succ_le_of_lt hM), Nat.cast_one]
      have htm : t * (M : ℝ) ≤ (M : ℝ) := by nlinarith
      linarith
  have habs : |t * (M : ℝ) - ((k : ℝ) + 1 / 2)| ≤ 1 / 2 := by
    rw [abs_le]
    constructor <;> linarith
  have hdiv :
      |t - ((k : ℝ) + 1 / 2) / (M : ℝ)| = |t * (M : ℝ) - ((k : ℝ) + 1 / 2)| / (M : ℝ) := by
    calc |t - ((k : ℝ) + 1 / 2) / (M : ℝ)|
        = |(t * (M : ℝ) - ((k : ℝ) + 1 / 2)) / (M : ℝ)| := by
          congr 1
          field_simp
      _ = |t * (M : ℝ) - ((k : ℝ) + 1 / 2)| / |(M : ℝ)| := abs_div _ _
      _ = |t * (M : ℝ) - ((k : ℝ) + 1 / 2)| / (M : ℝ) := by rw [abs_of_pos hM_pos]
  rw [hdiv]
  calc |t * (M : ℝ) - ((k : ℝ) + 1 / 2)| / (M : ℝ)
      ≤ (1 / 2) / (M : ℝ) := div_le_div_of_nonneg_right habs hM_pos.le
    _ = 1 / (2 * (M : ℝ)) := by ring

private noncomputable def simplexGridLift (n M : ℕ) (k : Fin n → Fin M) :
    EuclideanSpace ℝ (Fin (n + 1)) :=
  WithLp.toLp 2 (Fin.cons
    (1 - ∑ j : Fin n, ((k j : ℝ) + 1 / 2) / (M : ℝ))
    (fun j : Fin n ↦ ((k j : ℝ) + 1 / 2) / (M : ℝ)))

/-- For `d = 1`, `euclideanStdSimplex 1` is a singleton, so its covering number at any radius is
`1`. -/
@[simp]
theorem coveringNumber_euclideanStdSimplex_one_eq (ε : ℝ≥0) :
    Metric.coveringNumber ε (euclideanStdSimplex 1) = 1 := by
  rw [euclideanStdSimplex_one, Metric.coveringNumber_singleton]

/-- **External covering number of the standard Euclidean simplex**: for every `d : ℕ` and
`ε > 0`, `externalCoveringNumber ε (euclideanStdSimplex d) ≤ ⌈d / ε⌉^{d - 1}`. -/
theorem externalCoveringNumber_euclideanStdSimplex_le {d : ℕ} {ε : ℝ≥0} (hε : 0 < ε) :
    Metric.externalCoveringNumber ε (euclideanStdSimplex d) ≤
      ((Nat.ceil ((d : ℝ) / (ε : ℝ)) : ℕ) ^ (d - 1) : ℕ∞) := by
  cases d with
  | zero =>
    simp [euclideanStdSimplex_zero]
  | succ n =>
    simp only [Nat.add_sub_cancel]
    set M : ℕ := Nat.ceil (((n + 1 : ℕ) : ℝ) / (ε : ℝ))
    have hε_pos : (0 : ℝ) < (ε : ℝ) := NNReal.coe_pos.mpr hε
    have hd_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
    have hM_pos_nat : 0 < M := Nat.ceil_pos.mpr (div_pos hd_pos hε_pos)
    have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos_nat
    have hM_ge : ((n + 1 : ℕ) : ℝ) / (ε : ℝ) ≤ (M : ℝ) := Nat.le_ceil _
    let C : Set (EuclideanSpace ℝ (Fin (n + 1))) := Set.range (simplexGridLift n M)
    have hcover : Metric.IsCover ε (euclideanStdSimplex (n + 1)) C := by
      rw [Metric.isCover_iff_subset_iUnion_closedBall]
      intro x hx
      rw [mem_euclideanStdSimplex_iff] at hx
      have hcoord_le : ∀ j : Fin n, x j.succ ≤ 1 := by
        intro j
        have hmem : j.succ ∈ (Finset.univ : Finset (Fin (n + 1))) := Finset.mem_univ _
        have hle := Finset.single_le_sum (fun i _ ↦ hx.1 i) hmem
        linarith [hx.2]
      have hgrid : ∀ j : Fin n,
          ∃ k : Fin M, |x j.succ - ((k : ℝ) + 1 / 2) / (M : ℝ)| ≤ 1 / (2 * (M : ℝ)) :=
        fun j ↦ exists_grid_midpoint hM_pos_nat (hx.1 j.succ) (hcoord_le j)
      choose k hk using hgrid
      refine mem_iUnion₂.mpr ⟨simplexGridLift n M k, ⟨k, rfl⟩, ?_⟩
      rw [Metric.mem_closedBall, dist_eq_norm]
      have hx0 : x 0 = 1 - ∑ j : Fin n, x j.succ := by
        have hsum := hx.2
        rw [Fin.sum_univ_succ] at hsum
        linarith
      have h0diff :
          |x 0 - simplexGridLift n M k 0| ≤
            ∑ j : Fin n, |x j.succ - simplexGridLift n M k j.succ| := by
        have hsub : x 0 - simplexGridLift n M k 0 =
            ∑ j : Fin n, (simplexGridLift n M k j.succ - x j.succ) := by
          simp only [simplexGridLift, hx0, Fin.cons_zero, Fin.cons_succ]
          rw [Finset.sum_sub_distrib]
          ring
        rw [hsub]
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        refine le_of_eq (Finset.sum_congr rfl fun j _ ↦ ?_)
        rw [abs_sub_comm]
      have htail :
          ∑ j : Fin n, |x j.succ - simplexGridLift n M k j.succ| ≤ (n : ℝ) / (2 * (M : ℝ)) := by
        calc ∑ j : Fin n, |x j.succ - simplexGridLift n M k j.succ|
            ≤ ∑ _j : Fin n, (1 / (2 * (M : ℝ))) := Finset.sum_le_sum fun j _ ↦ by
              simpa [simplexGridLift] using hk j
          _ = (n : ℝ) / (2 * (M : ℝ)) := by
              simp [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
      have hnorm : ‖x - simplexGridLift n M k‖ ≤ (n : ℝ) / (M : ℝ) := by
        calc ‖x - simplexGridLift n M k‖
            ≤ ∑ i : Fin (n + 1), |x i - simplexGridLift n M k i| := norm_sub_le_sum_abs _ _
          _ = |x 0 - simplexGridLift n M k 0| +
                ∑ j : Fin n, |x j.succ - simplexGridLift n M k j.succ| := Fin.sum_univ_succ _
          _ ≤ 2 * ∑ j : Fin n, |x j.succ - simplexGridLift n M k j.succ| := by linarith
          _ ≤ 2 * ((n : ℝ) / (2 * (M : ℝ))) := by linarith
          _ = (n : ℝ) / (M : ℝ) := by ring
      have hbound : (n : ℝ) / (M : ℝ) ≤ (ε : ℝ) := by
        have hstep : ((n + 1 : ℕ) : ℝ) / (M : ℝ) ≤ (ε : ℝ) :=
          (div_le_iff₀ hM_pos).mpr ((div_le_iff₀ hε_pos).mp hM_ge |>.trans_eq (mul_comm _ _))
        have hn_le : (n : ℝ) / (M : ℝ) ≤ ((n + 1 : ℕ) : ℝ) / (M : ℝ) := by
          gcongr
          exact_mod_cast Nat.le_succ n
        exact hn_le.trans hstep
      exact hnorm.trans hbound
    have hcard : C.encard ≤ (M ^ n : ℕ∞) := by
      have hC : C = (simplexGridLift n M) '' (Set.univ : Set (Fin n → Fin M)) := by
        simp [C]
      rw [hC]
      calc ((simplexGridLift n M) '' (Set.univ : Set (Fin n → Fin M))).encard
          ≤ (Set.univ : Set (Fin n → Fin M)).encard := Set.encard_image_le _ _
        _ = ENat.card (Fin n → Fin M) := Set.encard_univ _
        _ = (Fintype.card (Fin n → Fin M) : ℕ∞) := ENat.card_eq_coe_fintype_card
        _ = (M ^ n : ℕ∞) := by simp
    exact hcover.externalCoveringNumber_le_encard.trans hcard

/-- **Internal covering number of the standard Euclidean simplex**: for every `d : ℕ` and `ε > 0`,
`coveringNumber ε (euclideanStdSimplex d) ≤ ⌈2d / ε⌉^{d - 1}`. -/
theorem coveringNumber_euclideanStdSimplex_le {d : ℕ} {ε : ℝ≥0} (hε : 0 < ε) :
    Metric.coveringNumber ε (euclideanStdSimplex d) ≤
      ((Nat.ceil (2 * (d : ℝ) / (ε : ℝ)) : ℕ) ^ (d - 1) : ℕ∞) := by
  have hhalf : (0 : ℝ≥0) < ε / 2 := half_pos hε
  have htwo : (2 : ℝ≥0) * (ε / 2) = ε := by
    ext
    push_cast
    ring
  have hdiv : (d : ℝ) / ((ε / 2 : ℝ≥0) : ℝ) = 2 * (d : ℝ) / (ε : ℝ) := by
    push_cast
    ring
  calc Metric.coveringNumber ε (euclideanStdSimplex d)
      = Metric.coveringNumber (2 * (ε / 2)) (euclideanStdSimplex d) := by rw [htwo]
    _ ≤ Metric.externalCoveringNumber (ε / 2) (euclideanStdSimplex d) :=
        Metric.coveringNumber_two_mul_le_externalCoveringNumber (ε / 2) _
    _ ≤ ((Nat.ceil ((d : ℝ) / ((ε / 2 : ℝ≥0) : ℝ)) : ℕ) ^ (d - 1) : ℕ∞) :=
        externalCoveringNumber_euclideanStdSimplex_le hhalf
    _ = ((Nat.ceil (2 * (d : ℝ) / (ε : ℝ)) : ℕ) ^ (d - 1) : ℕ∞) := by rw [hdiv]

/-- Variant of `coveringNumber_euclideanStdSimplex_le` with `+ 1` inside the ceiling base. -/
theorem coveringNumber_euclideanStdSimplex_le_add_one {d : ℕ} {ε : ℝ≥0} (hε : 0 < ε) :
    Metric.coveringNumber ε (euclideanStdSimplex d) ≤
      (((Nat.ceil (2 * (d : ℝ) / (ε : ℝ)) + 1 : ℕ) ^ (d - 1) : ℕ) : ℕ∞) := by
  refine (coveringNumber_euclideanStdSimplex_le hε).trans ?_
  exact_mod_cast Nat.pow_le_pow_left (Nat.le_succ _) (d - 1)

theorem coveringNumber_euclideanStdSimplex_ne_top {d : ℕ} {ε : ℝ≥0} (hε : 0 < ε) :
    Metric.coveringNumber ε (euclideanStdSimplex d) ≠ ⊤ :=
  ne_top_of_le_ne_top (ENat.natCast_ne_top _) (coveringNumber_euclideanStdSimplex_le hε)

/-- Real-valued covering number bound: for `d ≥ 1` and `0 < ε ≤ 1`,
`(coveringNumber ε (euclideanStdSimplex d)).toNat ≤ (3 d / ε)^{d - 1}`. -/
theorem toNat_coveringNumber_euclideanStdSimplex_le {d : ℕ} [NeZero d] {ε : ℝ≥0}
    (hε : 0 < ε) (hε1 : (ε : ℝ) ≤ 1) :
    ((Metric.coveringNumber ε (euclideanStdSimplex d)).toNat : ℝ) ≤
      (3 * (d : ℝ) / (ε : ℝ)) ^ (d - 1) := by
  have hε_pos : (0 : ℝ) < (ε : ℝ) := NNReal.coe_pos.mpr hε
  have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
  have hnat : (Metric.coveringNumber ε (euclideanStdSimplex d)).toNat ≤
      (Nat.ceil (2 * (d : ℝ) / (ε : ℝ))) ^ (d - 1) := by
    have hle := coveringNumber_euclideanStdSimplex_le (d := d) hε
    exact_mod_cast ENat.toNat_le_of_le_natCast hle
  have hbase : ((Nat.ceil (2 * (d : ℝ) / (ε : ℝ)) : ℕ) : ℝ) ≤ 3 * (d : ℝ) / (ε : ℝ) := by
    have hceil : ((Nat.ceil (2 * (d : ℝ) / (ε : ℝ)) : ℕ) : ℝ) <
        2 * (d : ℝ) / (ε : ℝ) + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have hone : (1 : ℝ) ≤ (d : ℝ) / (ε : ℝ) := (one_le_div hε_pos).mpr (hε1.trans hd_ge1)
    have hsum : 2 * (d : ℝ) / (ε : ℝ) + 1 ≤ 3 * (d : ℝ) / (ε : ℝ) := by
      calc 2 * (d : ℝ) / (ε : ℝ) + 1
          ≤ 2 * (d : ℝ) / (ε : ℝ) + (d : ℝ) / (ε : ℝ) := by gcongr
        _ = 3 * (d : ℝ) / (ε : ℝ) := by ring
    exact hceil.le.trans hsum
  calc ((Metric.coveringNumber ε (euclideanStdSimplex d)).toNat : ℝ)
      ≤ ((Nat.ceil (2 * (d : ℝ) / (ε : ℝ)) : ℕ) : ℝ) ^ (d - 1) := by exact_mod_cast hnat
    _ ≤ (3 * (d : ℝ) / (ε : ℝ)) ^ (d - 1) := by
        gcongr

end CoveringBounds

section Witnesses

/-- Non-vacuity and sharpness lower bound for `d = 2`: the standard 1-simplex in `ℝ²` has
diameter `√2 > 1`, so any `(1/2)`-cover requires at least `2` points. -/
theorem two_le_coveringNumber_euclideanStdSimplex_two :
    (2 : ℕ∞) ≤ Metric.coveringNumber (1 / 2 : ℝ≥0) (euclideanStdSimplex 2) := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (Pi.single (0 : Fin 2) (1 : ℝ))
  let e₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (Pi.single (1 : Fin 2) (1 : ℝ))
  have he₀ : e₀ ∈ euclideanStdSimplex 2 :=
    mem_euclideanStdSimplex_iff_exists_stdSimplex.mpr
      ⟨Convexity.StdSimplex.single (0 : Fin 2), by ext i; fin_cases i <;> simp [e₀]⟩
  have he₁ : e₁ ∈ euclideanStdSimplex 2 :=
    mem_euclideanStdSimplex_iff_exists_stdSimplex.mpr
      ⟨Convexity.StdSimplex.single (1 : Fin 2), by ext i; fin_cases i <;> simp [e₁]⟩
  have hdist : dist e₀ e₁ = Real.sqrt 2 := by
    rw [dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp [e₀, e₁]
    norm_num
  have hne : e₀ ≠ e₁ := by
    intro h
    have h0 : dist e₀ e₁ = 0 := by rw [h, dist_self]
    rw [hdist] at h0
    have : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    linarith
  have hgt : (1 : ℝ) < dist e₀ e₁ := by
    rw [hdist]
    have hsq : (1 : ℝ) ^ 2 < (Real.sqrt 2) ^ 2 := by norm_num
    nlinarith [Real.sqrt_nonneg 2]
  have hsep : Metric.IsSeparated (1 : ℝ≥0) ({e₀, e₁} : Set (EuclideanSpace ℝ (Fin 2))) := by
    intro x hx y hy hxy
    rw [edist_dist, show ((1 : ℝ≥0) : ENNReal) = ENNReal.ofReal 1 by simp]
    have hxy_dist : (1 : ℝ) < dist x y := by
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact (hxy rfl).elim
      · exact hgt
      · rwa [dist_comm]
      · exact (hxy rfl).elim
    exact ENNReal.ofReal_lt_ofReal_iff (lt_trans zero_lt_one hxy_dist) |>.mpr hxy_dist
  have hsub : ({e₀, e₁} : Set (EuclideanSpace ℝ (Fin 2))) ⊆ euclideanStdSimplex 2 := by
    intro x hx
    rcases hx with rfl | rfl
    · exact he₀
    · exact he₁
  have hcard : ({e₀, e₁} : Set (EuclideanSpace ℝ (Fin 2))).encard = 2 :=
    Set.encard_pair hne
  have htwo : (2 : ℝ≥0) * (1 / 2 : ℝ≥0) = 1 := by
    ext
    push_cast
    norm_num
  calc (2 : ℕ∞) = ({e₀, e₁} : Set (EuclideanSpace ℝ (Fin 2))).encard := hcard.symm
    _ ≤ Metric.packingNumber (1 : ℝ≥0) (euclideanStdSimplex 2) :=
        hsep.encard_le_packingNumber hsub
    _ = Metric.packingNumber (2 * (1 / 2 : ℝ≥0)) (euclideanStdSimplex 2) := by rw [htwo]
    _ ≤ Metric.externalCoveringNumber (1 / 2 : ℝ≥0) (euclideanStdSimplex 2) :=
        Metric.packingNumber_two_mul_le_externalCoveringNumber (1 / 2 : ℝ≥0) _
    _ ≤ Metric.coveringNumber (1 / 2 : ℝ≥0) (euclideanStdSimplex 2) :=
        Metric.externalCoveringNumber_le_coveringNumber (1 / 2 : ℝ≥0) _

/-- Concrete upper bound witness for `d = 2` at radius `ε = 1 / 2`. -/
theorem coveringNumber_euclideanStdSimplex_two_le :
    Metric.coveringNumber (1 / 2 : ℝ≥0) (euclideanStdSimplex 2) ≤ 8 := by
  have h := coveringNumber_euclideanStdSimplex_le (d := 2) (ε := (1 / 2 : ℝ≥0)) (by norm_num)
  have hle :
      ((Nat.ceil (2 * ((2 : ℕ) : ℝ) / ((1 / 2 : ℝ≥0) : ℝ)) : ℕ) ^ (2 - 1) : ℕ∞) = 8 := by
    norm_num
  exact h.trans_eq hle

/-- At radius `ε = 2`, the standard 1-simplex in `ℝ²` has covering number `1`. -/
theorem coveringNumber_euclideanStdSimplex_two_large_eq :
    Metric.coveringNumber (2 : ℝ≥0) (euclideanStdSimplex 2) = 1 := by
  refine Metric.coveringNumber_eq_one_of_ediam_le (euclideanStdSimplex_nonempty 2) ?_
  refine Metric.ediam_le fun x hx y hy ↦ ?_
  rw [edist_dist]
  have hdist : dist x y ≤ 2 := by
    rw [dist_eq_norm]
    rw [mem_euclideanStdSimplex_iff] at hx hy
    calc ‖x - y‖ ≤ ∑ i : Fin 2, |x i - y i| := norm_sub_le_sum_abs x y
      _ ≤ ∑ i : Fin 2, (x i + y i) := Finset.sum_le_sum fun i _ ↦ by
          rw [abs_le]
          constructor <;> linarith [hx.1 i, hy.1 i]
      _ = (∑ i : Fin 2, x i) + (∑ i : Fin 2, y i) := Finset.sum_add_distrib
      _ = 2 := by linarith [hx.2, hy.2]
  exact ENNReal.ofReal_le_of_le_toReal (by simpa using hdist)

end Witnesses

end Metric
