/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.FixedPoint.BrowderGohdeKirk
public import PaperLib.Topology.FixedPoint.TrianglePerimeter
public import Mathlib.Analysis.RCLike.Lemmas

import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Edelstein Triangle-Perimeter Contractions and Perimetric Nonexpansive Mappings

This module extends metric triangle-perimeter theory
(`PaperLib.Topology.FixedPoint.TrianglePerimeter`) and uniformly convex Banach fixed-point theory
(`PaperLib.Analysis.FixedPoint.BrowderGohdeKirk`) in three directions:

- Petrov's period-two converse: any triangle-perimeter contraction (or Edelstein triangle-perimeter
  contraction) admitting a fixed point has no periodic points of minimal period $2$, yielding an
  exact characterization of fixed-point existence on nonempty complete metric spaces.
- Bey–Petrov–Salimov's (2025) Edelstein-type triangle-perimeter contractions
  (`PaperLib.Topology.FixedPoint.IsEdelsteinTrianglePerimeterContraction`), their automatic
  continuity, the sharp fixed-point cardinality bound $|\mathrm{Fix}(T)| \le 2$, and the
  orbit-subsequence fixed-point theorem on metric spaces without completeness, together with its
  compact-space corollary.
- Perimetric nonexpansive mappings (`PaperLib.Topology.FixedPoint.IsPerimetricNonexpansive` and
  `PaperLib.Topology.FixedPoint.IsPerimetricNonexpansiveOn`), automatic continuity on metric spaces
  and subsets, closedness of fixed-point loci, collapse to `IsNonexpansiveOn` on convex subsets of
  normed spaces, fixed-point existence on compact convex subsets without prime-period-$2$ points in
  arbitrary normed spaces, unconditional fixed-point existence on nonempty closed bounded convex
  subsets of uniformly convex Banach and Hilbert spaces, and concrete separating examples.

All public declarations in this module live in `namespace PaperLib.Topology.FixedPoint`. All
results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

- `IsEdelsteinTrianglePerimeterContraction`: strict triangle-perimeter contraction predicate
  $p(Tx, Ty, Tz) < p(x, y, z)$ on pairwise distinct points of a pseudometric space.
- `IsPerimetricNonexpansive`: global perimetric nonexpansiveness $p(Tx, Ty, Tz) \le p(x, y, z)$ on
  pairwise distinct points of a pseudometric space.
- `IsPerimetricNonexpansiveOn`: subset perimetric nonexpansiveness on a subset $C \subseteq X$.
- `threePointPerimetricMap`: concrete self-map on $\{0, 1, 2\} \subseteq \mathbb{R}$ separating
  perimetric nonexpansiveness from nonexpansiveness and quasi-nonexpansiveness.

## Main results

- `IsEdelsteinTrianglePerimeterContraction.minimalPeriod_ne_two_of_isFixedPt`,
  `IsTrianglePerimeterContractionWith.exists_isFixedPt_iff_forall_minimalPeriod_ne_two`,
  `IsTrianglePerimeterContraction.exists_isFixedPt_iff_forall_minimalPeriod_ne_two`:
  Petrov's period-two converse and exact fixed-point characterization on nonempty complete metric
  spaces.
- `IsEdelsteinTrianglePerimeterContraction.continuous`,
  `IsEdelsteinTrianglePerimeterContraction.encard_fixedPoints_le_two`,
  `IsEdelsteinTrianglePerimeterContraction.isFixedPt_of_tendsto_subseq`,
  `IsEdelsteinTrianglePerimeterContraction.exists_isFixedPt_of_compactSpace`:
  continuity, cardinality bound $|\mathrm{Fix}(T)| \le 2$, and Bey–Petrov–Salimov's
  orbit-subsequence and compact-space fixed-point theorems.
- `IsPerimetricNonexpansiveOn.dist_le_of_accPt`,
  `IsPerimetricNonexpansive.continuous`,
  `IsPerimetricNonexpansiveOn.continuousOn`,
  `IsPerimetricNonexpansiveOn.isClosed_fixedPointsOn`,
  `isNonexpansiveOn_iff_isPerimetricNonexpansiveOn`,
  `isNonexpansiveOn_iff_isPerimetricNonexpansiveOn_of_rclike`:
  accumulation-point nonexpansiveness, automatic continuity, closed fixed-point loci, and convexity
  collapse over $\mathbb{R}$ and `RCLike 𝕜`.
- `IsPerimetricNonexpansiveOn.exists_isFixedPt_of_isCompact_of_convex`,
  `IsPerimetricNonexpansiveOn.exists_isFixedPt_of_isCompact_of_convex_of_rclike`,
  `IsPerimetricNonexpansiveOn.nonempty_fixedPointsOn_of_uniformConvexSpace`,
  `IsPerimetricNonexpansiveOn.nonempty_fixedPointsOn_of_innerProductSpace`,
  `IsPerimetricNonexpansiveOn.nonempty_fixedPointsOn_of_innerProductSpace_of_rclike`:
  fixed-point theorems on compact convex domains and on bounded closed convex domains in uniformly
  convex Banach and Hilbert spaces.
- `exists_isPerimetricNonexpansiveOn_not_isNonexpansiveOn_not_isQuasiNonexpansiveOn`:
  three-point example separating perimetric nonexpansiveness from nonexpansiveness and
  quasi-nonexpansive mappings.

## References

- M. Edelstein, *On fixed and periodic points under contractive mappings* (1962), Journal of the
  London Mathematical Society **s1-37**(1), 74–79, `doi:10.1112/jlms/s1-37.1.74`.
- W. A. Kirk, *A fixed point theorem for mappings which do not increase distances* (1965),
  American Mathematical Monthly **72**(9), 1004–1006, `doi:10.2307/2313345`.
- K. Goebel and W. A. Kirk, *Topics in Metric Fixed Point Theory* (1990), Cambridge University
  Press, ISBN 9780521382892, `doi:10.1017/cbo9780511526152`.
- A. Granas and J. Dugundji, *Fixed Point Theory* (2003), Springer, ISBN 9781441918055,
  `doi:10.1007/978-0-387-21593-8`.
- E. Petrov, *Fixed point theorem for mappings contracting perimeters of triangles* (2023),
  Journal of Fixed Point Theory and Applications **25**, `doi:10.1007/s11784-023-01078-4`,
  `arXiv:2308.01003`.
- A. Banerjee, H. Garai, P. Mondal, and L. K. Dey, *On a novel approach to nonexpansive mappings*
  (2025), `arXiv:2508.06821`, `doi:10.48550/arxiv.2508.06821`.

## Tags

fixed point, triangle perimeter, Edelstein contraction, perimetric nonexpansive, Browder-Gohde-Kirk
-/

public section

open Set Filter Function
open scoped Topology

namespace PaperLib.Topology.FixedPoint

section PerimetricDefinitions

variable {X : Type*} [PseudoMetricSpace X]

/-- A self-mapping $T : X \to X$ on a pseudometric space is an *Edelstein triangle-perimeter
contraction* if $p(Tx, Ty, Tz) < p(x, y, z)$ for all pairwise distinct $x, y, z \in X$. -/
def IsEdelsteinTrianglePerimeterContraction (T : X → X) : Prop :=
  ∀ ⦃x y z : X⦄, x ≠ y → y ≠ z → x ≠ z →
    trianglePerimeter (T x) (T y) (T z) < trianglePerimeter x y z

/-- Unfolding equivalence for `IsEdelsteinTrianglePerimeterContraction T`. -/
@[grind =]
theorem isEdelsteinTrianglePerimeterContraction_iff {T : X → X} :
    IsEdelsteinTrianglePerimeterContraction T ↔
      ∀ ⦃x y z : X⦄, x ≠ y → y ≠ z → x ≠ z →
        trianglePerimeter (T x) (T y) (T z) < trianglePerimeter x y z :=
  Iff.rfl

/-- Strict triangle-perimeter decrease $p(Tx, Ty, Tz) < p(x, y, z)$ on pairwise distinct
points. -/
theorem IsEdelsteinTrianglePerimeterContraction.lt {T : X → X}
    (hT : IsEdelsteinTrianglePerimeterContraction T) {x y z : X}
    (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z) :
    trianglePerimeter (T x) (T y) (T z) < trianglePerimeter x y z :=
  hT hxy hyz hxz

/-- A self-mapping $T : X \to X$ on a pseudometric space is *perimetric nonexpansive* if
$p(Tx, Ty, Tz) \le p(x, y, z)$ for all pairwise distinct $x, y, z \in X$. -/
def IsPerimetricNonexpansive (T : X → X) : Prop :=
  ∀ ⦃x y z : X⦄, x ≠ y → y ≠ z → x ≠ z →
    trianglePerimeter (T x) (T y) (T z) ≤ trianglePerimeter x y z

/-- Unfolding equivalence for `IsPerimetricNonexpansive T`. -/
@[grind =]
theorem isPerimetricNonexpansive_iff {T : X → X} :
    IsPerimetricNonexpansive T ↔
      ∀ ⦃x y z : X⦄, x ≠ y → y ≠ z → x ≠ z →
        trianglePerimeter (T x) (T y) (T z) ≤ trianglePerimeter x y z :=
  Iff.rfl

/-- Nonincreasing triangle perimeter $p(Tx, Ty, Tz) \le p(x, y, z)$ on pairwise distinct
points. -/
theorem IsPerimetricNonexpansive.le {T : X → X} (hT : IsPerimetricNonexpansive T)
    {x y z : X} (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z) :
    trianglePerimeter (T x) (T y) (T z) ≤ trianglePerimeter x y z :=
  hT hxy hyz hxz

/-- A mapping $T : X \to X$ on a pseudometric space is *perimetric nonexpansive on $C \subseteq X$*
if $p(Tx, Ty, Tz) \le p(x, y, z)$ for all pairwise distinct $x, y, z \in C$. -/
def IsPerimetricNonexpansiveOn (C : Set X) (T : X → X) : Prop :=
  ∀ ⦃x⦄, x ∈ C → ∀ ⦃y⦄, y ∈ C → ∀ ⦃z⦄, z ∈ C →
    x ≠ y → y ≠ z → x ≠ z →
      trianglePerimeter (T x) (T y) (T z) ≤ trianglePerimeter x y z

/-- Unfolding equivalence for `IsPerimetricNonexpansiveOn C T`. -/
@[grind =]
theorem isPerimetricNonexpansiveOn_iff {C : Set X} {T : X → X} :
    IsPerimetricNonexpansiveOn C T ↔
      ∀ ⦃x⦄, x ∈ C → ∀ ⦃y⦄, y ∈ C → ∀ ⦃z⦄, z ∈ C →
        x ≠ y → y ≠ z → x ≠ z →
          trianglePerimeter (T x) (T y) (T z) ≤ trianglePerimeter x y z :=
  Iff.rfl

/-- Nonincreasing triangle perimeter $p(Tx, Ty, Tz) \le p(x, y, z)$ for pairwise distinct points
in $C$. -/
theorem IsPerimetricNonexpansiveOn.le {C : Set X} {T : X → X}
    (hT : IsPerimetricNonexpansiveOn C T) {x y z : X} (hx : x ∈ C) (hy : y ∈ C) (hz : z ∈ C)
    (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z) :
    trianglePerimeter (T x) (T y) (T z) ≤ trianglePerimeter x y z :=
  hT hx hy hz hxy hyz hxz

/-- Antitonicity of `IsPerimetricNonexpansiveOn` with respect to subset inclusion. -/
theorem IsPerimetricNonexpansiveOn.mono {C D : Set X} {T : X → X}
    (hT : IsPerimetricNonexpansiveOn C T) (hDC : D ⊆ C) : IsPerimetricNonexpansiveOn D T :=
  fun _ hx _ hy _ hz hxy hyz hxz ↦ hT (hDC hx) (hDC hy) (hDC hz) hxy hyz hxz

/-- On `Set.univ`, `IsPerimetricNonexpansiveOn Set.univ T` coincides with
`IsPerimetricNonexpansive T`. -/
@[simp]
theorem isPerimetricNonexpansiveOn_univ {T : X → X} :
    IsPerimetricNonexpansiveOn Set.univ T ↔ IsPerimetricNonexpansive T :=
  ⟨fun h _ _ _ hxy hyz hxz ↦ h (mem_univ _) (mem_univ _) (mem_univ _) hxy hyz hxz,
   fun h _ _ _ _ _ _ hxy hyz hxz ↦ h hxy hyz hxz⟩

/-- Every globally perimetric nonexpansive map is perimetric nonexpansive on every subset $C$. -/
theorem IsPerimetricNonexpansive.isPerimetricNonexpansiveOn {T : X → X}
    (hT : IsPerimetricNonexpansive T) (C : Set X) : IsPerimetricNonexpansiveOn C T :=
  (isPerimetricNonexpansiveOn_univ.mpr hT).mono (subset_univ C)

private lemma trianglePerimeter_coe {C : Set X} (x y z : C) :
    trianglePerimeter x y z = trianglePerimeter x.val y.val z.val := by
  simp only [trianglePerimeter_def, Subtype.dist_eq]

/-- Restricting a perimetric nonexpansive self-map on $C$ to the subtype $C$ yields a globally
perimetric nonexpansive self-map on $C$. -/
theorem IsPerimetricNonexpansiveOn.isPerimetricNonexpansive_restrict {C : Set X} {T : X → X}
    (hT : IsPerimetricNonexpansiveOn C T) (hMaps : MapsTo T C C) :
    IsPerimetricNonexpansive (hMaps.restrict T C C) := by
  intro x y z hxy hyz hxz
  rw [trianglePerimeter_coe, trianglePerimeter_coe]
  exact hT x.property y.property z.property (Subtype.coe_ne_coe.mpr hxy)
      (Subtype.coe_ne_coe.mpr hyz)
    (Subtype.coe_ne_coe.mpr hxz)

/-- Conversely, if the restriction of $T$ to an invariant subset $C$ is perimetric nonexpansive on
the subtype $C$, then $T$ is perimetric nonexpansive on $C$. -/
theorem IsPerimetricNonexpansiveOn.of_restrict {C : Set X} {T : X → X} (hMaps : MapsTo T C C)
    (h : IsPerimetricNonexpansive (hMaps.restrict T C C)) :
    IsPerimetricNonexpansiveOn C T := by
  intro x hx y hy z hz hxy hyz hxz
  have hle := h (x := ⟨x, hx⟩) (y := ⟨y, hy⟩) (z := ⟨z, hz⟩)
    (fun heq ↦ hxy (congrArg Subtype.val heq))
    (fun heq ↦ hyz (congrArg Subtype.val heq))
    (fun heq ↦ hxz (congrArg Subtype.val heq))
  simpa only [trianglePerimeter_coe, MapsTo.val_restrict_apply] using hle

/-- Equivalence between `IsPerimetricNonexpansiveOn C T` and `IsPerimetricNonexpansive` of the
restricted map on the subtype $C$. -/
theorem isPerimetricNonexpansiveOn_iff_isPerimetricNonexpansive_restrict {C : Set X} {T : X → X}
    (hMaps : MapsTo T C C) :
    IsPerimetricNonexpansiveOn C T ↔ IsPerimetricNonexpansive (hMaps.restrict T C C) :=
  ⟨fun h ↦ h.isPerimetricNonexpansive_restrict hMaps,
   fun h ↦ IsPerimetricNonexpansiveOn.of_restrict hMaps h⟩

end PerimetricDefinitions

section PerimetricHierarchyAndBasic

section PseudoMetric

variable {X : Type*} [PseudoMetricSpace X] {T : X → X}

/-- Every Edelstein contractive map on a pseudometric space is an Edelstein triangle-perimeter
contraction. -/
theorem IsEdelsteinContractive.isEdelsteinTrianglePerimeterContraction
    (hT : IsEdelsteinContractive T) : IsEdelsteinTrianglePerimeterContraction T := by
  intro x y z hxy hyz hxz
  rw [trianglePerimeter_def, trianglePerimeter_def]
  exact add_lt_add (add_lt_add (hT hxy) (hT hyz)) (hT hxz)

/-- Every Edelstein triangle-perimeter contraction is perimetric nonexpansive. -/
theorem IsEdelsteinTrianglePerimeterContraction.isPerimetricNonexpansive
    (hT : IsEdelsteinTrianglePerimeterContraction T) : IsPerimetricNonexpansive T :=
  fun _ _ _ hxy hyz hxz ↦ (hT hxy hyz hxz).le

/-- Every Edelstein triangle-perimeter contraction is perimetric nonexpansive on every subset
$C$. -/
theorem IsEdelsteinTrianglePerimeterContraction.isPerimetricNonexpansiveOn
    (hT : IsEdelsteinTrianglePerimeterContraction T) (C : Set X) :
    IsPerimetricNonexpansiveOn C T :=
  hT.isPerimetricNonexpansive.isPerimetricNonexpansiveOn C

/-- Every $1$-Lipschitz (nonexpansive) map on a pseudometric space is perimetric nonexpansive. -/
theorem IsPerimetricNonexpansive.of_dist_le (hT : ∀ x y : X, dist (T x) (T y) ≤ dist x y) :
    IsPerimetricNonexpansive T := by
  intro x y z _ _ _
  rw [trianglePerimeter_def, trianglePerimeter_def]
  linarith [hT x y, hT y z, hT x z]

/-- Among any three fixed points of an Edelstein triangle-perimeter contraction on a pseudometric
space, at least two coincide. -/
theorem IsEdelsteinTrianglePerimeterContraction.eq_or_eq_or_eq_of_isFixedPt
    (hT : IsEdelsteinTrianglePerimeterContraction T) {x y z : X}
    (hx : IsFixedPt T x) (hy : IsFixedPt T y) (hz : IsFixedPt T z) :
    x = y ∨ y = z ∨ x = z := by
  by_contra h
  push Not at h
  obtain ⟨hxy, hyz, hxz⟩ := h
  have hlt := hT.lt hxy hyz hxz
  rw [hx.eq, hy.eq, hz.eq] at hlt
  exact lt_irrefl _ hlt

/-- Unconditional fixed-point cardinality bound: an Edelstein triangle-perimeter contraction on
any pseudometric space has at most two fixed points (`encard ≤ 2`). -/
theorem IsEdelsteinTrianglePerimeterContraction.encard_fixedPoints_le_two
    (hT : IsEdelsteinTrianglePerimeterContraction T) : (fixedPoints T).encard ≤ 2 :=
  encard_le_two_of_forall_eq_or_eq_or_eq fun _ _ _ hx hy hz ↦
    hT.eq_or_eq_or_eq_of_isFixedPt hx hy hz

/-- The fixed-point set of an Edelstein triangle-perimeter contraction on any pseudometric space is
finite. -/
theorem IsEdelsteinTrianglePerimeterContraction.finite_fixedPoints
    (hT : IsEdelsteinTrianglePerimeterContraction T) : (fixedPoints T).Finite :=
  Set.finite_of_encard_le_coe hT.encard_fixedPoints_le_two

/-- Unconditional natural-number fixed-point cardinality bound `(fixedPoints T).ncard ≤ 2` for an
Edelstein triangle-perimeter contraction. -/
theorem IsEdelsteinTrianglePerimeterContraction.ncard_fixedPoints_le_two
    (hT : IsEdelsteinTrianglePerimeterContraction T) : (fixedPoints T).ncard ≤ 2 := by
  rw [Set.ncard_def]
  exact ENat.toNat_le_of_le_natCast hT.encard_fixedPoints_le_two

end PseudoMetric

section Metric

variable {X : Type*} [MetricSpace X] {T : X → X}

/-- Every triangle-perimeter contraction with constant $\alpha \in [0, 1)$ on a metric space is an
Edelstein triangle-perimeter contraction. -/
theorem IsTrianglePerimeterContractionWith.isEdelsteinTrianglePerimeterContraction
    {α : ℝ} (hT : IsTrianglePerimeterContractionWith α T) :
    IsEdelsteinTrianglePerimeterContraction T := by
  intro x y z hxy hyz hxz
  have hpos := trianglePerimeter_pos_of_ne_left (z := z) hxy
  calc trianglePerimeter (T x) (T y) (T z)
      ≤ α * trianglePerimeter x y z := hT.bound hxy hyz hxz
    _ < 1 * trianglePerimeter x y z := mul_lt_mul_of_pos_right hT.alpha_lt_one hpos
    _ = trianglePerimeter x y z := one_mul _

/-- Every triangle-perimeter contraction on a metric space is an Edelstein triangle-perimeter
contraction. -/
theorem IsTrianglePerimeterContraction.isEdelsteinTrianglePerimeterContraction
    (hT : IsTrianglePerimeterContraction T) : IsEdelsteinTrianglePerimeterContraction T := by
  obtain ⟨_, hα⟩ := hT
  exact IsTrianglePerimeterContractionWith.isEdelsteinTrianglePerimeterContraction hα

/-- **Petrov Period-Two Converse** for Edelstein triangle-perimeter contractions: if $T$ admits a
fixed point, then $T$ has no periodic points of minimal period $2$. -/
theorem IsEdelsteinTrianglePerimeterContraction.minimalPeriod_ne_two_of_isFixedPt
    (hT : IsEdelsteinTrianglePerimeterContraction T) (hp : ∃ p : X, IsFixedPt T p)
    (y : X) : minimalPeriod T y ≠ 2 := by
  obtain ⟨p, hp⟩ := hp
  rw [Function.minimalPeriod_ne_two_iff]
  intro hy2
  by_contra hne
  have hpy : p ≠ y := by
    rintro rfl
    exact hne hp.eq
  have hpTy : p ≠ T y := by
    intro h
    apply hne
    calc T y = p := h.symm
      _ = T p := hp.eq.symm
      _ = T (T y) := congrArg T h
      _ = y := hy2
  have hlt := hT.lt hpy (Ne.symm hne) hpTy
  rw [hp.eq, hy2, trianglePerimeter_comm_right p (T y) y] at hlt
  exact lt_irrefl _ hlt

/-- **Petrov Period-Two Converse**: if a triangle-perimeter contraction with constant $\alpha$ on a
metric space admits a fixed point, then it has no periodic points of minimal period $2$. -/
theorem IsTrianglePerimeterContractionWith.minimalPeriod_ne_two_of_isFixedPt
    {α : ℝ} (hT : IsTrianglePerimeterContractionWith α T) (hp : ∃ p : X, IsFixedPt T p)
    (y : X) : minimalPeriod T y ≠ 2 :=
  (IsTrianglePerimeterContractionWith.isEdelsteinTrianglePerimeterContraction
    hT).minimalPeriod_ne_two_of_isFixedPt hp y

/-- **Petrov Period-Two Converse**: if a triangle-perimeter contraction on a metric space admits a
fixed point, then it has no periodic points of minimal period $2$. -/
theorem IsTrianglePerimeterContraction.minimalPeriod_ne_two_of_isFixedPt
    (hT : IsTrianglePerimeterContraction T) (hp : ∃ p : X, IsFixedPt T p)
    (y : X) : minimalPeriod T y ≠ 2 :=
  (IsTrianglePerimeterContraction.isEdelsteinTrianglePerimeterContraction
    hT).minimalPeriod_ne_two_of_isFixedPt hp y

/-- Exact fixed-point characterization for a triangle-perimeter contraction with constant $\alpha$
on a nonempty complete metric space: $T$ admits a fixed point if and only if $T$ has no periodic
points of minimal period $2$. -/
theorem IsTrianglePerimeterContractionWith.exists_isFixedPt_iff_forall_minimalPeriod_ne_two
    [CompleteSpace X] [Nonempty X] {α : ℝ} (hT : IsTrianglePerimeterContractionWith α T) :
    (∃ p : X, IsFixedPt T p) ↔ ∀ z : X, minimalPeriod T z ≠ 2 :=
  ⟨fun hp ↦ IsTrianglePerimeterContractionWith.minimalPeriod_ne_two_of_isFixedPt hT hp,
   fun hper ↦ hT.exists_isFixedPt hper⟩

/-- Exact fixed-point characterization for a triangle-perimeter contraction on a nonempty complete
metric space: $T$ admits a fixed point if and only if $T$ has no periodic points of minimal period
$2$. -/
theorem IsTrianglePerimeterContraction.exists_isFixedPt_iff_forall_minimalPeriod_ne_two
    [CompleteSpace X] [Nonempty X] (hT : IsTrianglePerimeterContraction T) :
    (∃ p : X, IsFixedPt T p) ↔ ∀ z : X, minimalPeriod T z ≠ 2 :=
  ⟨fun hp ↦ IsTrianglePerimeterContraction.minimalPeriod_ne_two_of_isFixedPt hT hp,
   fun hper ↦ hT.exists_isFixedPt hper⟩

private lemma exists_seq_mem_ne_ne_tendsto_of_accPt {C : Set X} {x : X}
    (hacc : AccPt x (𝓟 C)) {y : X} (hxy : y ≠ x) :
    ∃ z : ℕ → X, (∀ n, z n ∈ C) ∧ (∀ n, z n ≠ x) ∧ (∀ n, z n ≠ y) ∧ Tendsto z atTop (𝓝 x) := by
  have hex : ∀ n : ℕ, ∃ z ∈ C, z ≠ x ∧ z ≠ y ∧ dist x z < 1 / ((n : ℝ) + 1) := by
    intro n
    let r : ℝ := min (1 / ((n : ℝ) + 1)) (dist x y)
    have hr : 0 < r := lt_min (by positivity) (dist_pos.mpr (Ne.symm hxy))
    rw [accPt_iff_nhds] at hacc
    obtain ⟨z, ⟨hzball, hzC⟩, hzx⟩ := hacc (Metric.ball x r) (Metric.ball_mem_nhds x hr)
    have hzr : dist x z < r := by simpa [Metric.mem_ball, dist_comm] using hzball
    have hzy : z ≠ y := by
      rintro rfl
      exact lt_irrefl _ (hzr.trans_le (min_le_right _ _))
    exact ⟨z, hzC, hzx, hzy, hzr.trans_le (min_le_left _ _)⟩
  choose z hzC hzx hzy hzdist using hex
  refine ⟨z, hzC, hzx, hzy, ?_⟩
  rw [Metric.tendsto_atTop]
  intro δ hδ
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
  refine ⟨N, fun n hn ↦ ?_⟩
  have hle1 : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)
  rw [dist_comm]
  exact ((hzdist n).trans_le hle1).trans hN

/-- At any accumulation point $x \in C$ of a subset $C$ (`AccPt x (𝓟 C)`), a map that is
perimetric nonexpansive on $C$ satisfies $d(Tx, Ty) \le d(x, y)$ for every $y \in C$. -/
theorem IsPerimetricNonexpansiveOn.dist_le_of_accPt {C : Set X} {T : X → X}
    (hT : IsPerimetricNonexpansiveOn C T) {x : X} (hxC : x ∈ C) (hx : AccPt x (𝓟 C))
    {y : X} (hyC : y ∈ C) : dist (T x) (T y) ≤ dist x y := by
  by_cases hxy : y = x
  · subst hxy; simp
  · obtain ⟨z, hzC, hzx, hzy, hzlim⟩ := exists_seq_mem_ne_ne_tendsto_of_accPt hx hxy
    have hle : ∀ n : ℕ, 2 * dist (T x) (T y) ≤ trianglePerimeter x y (z n) := fun n ↦
      (two_mul_dist_le_trianglePerimeter (T x) (T y) (T (z n))).trans
        (hT.le hxC hyC (hzC n) (Ne.symm hxy) (Ne.symm (hzy n)) (Ne.symm (hzx n)))
    have h2 : 2 * dist (T x) (T y) ≤ 2 * dist x y :=
      ge_of_tendsto (tendsto_trianglePerimeter_of_tendsto hzlim) (Eventually.of_forall hle)
    linarith

/-- At any accumulation point $x$ of a metric space (`AccPt x ⊤`), a perimetric nonexpansive map
satisfies $d(Tx, Ty) \le d(x, y)$ for every $y \in X$. -/
theorem IsPerimetricNonexpansive.dist_le_of_accPt (hT : IsPerimetricNonexpansive T) {x : X}
    (hx : AccPt x (⊤ : Filter X)) (y : X) : dist (T x) (T y) ≤ dist x y :=
  (hT.isPerimetricNonexpansiveOn Set.univ).dist_le_of_accPt (mem_univ x)
    (by simpa [principal_univ] using hx) (mem_univ y)

/-- Every perimetric nonexpansive map on a metric space is continuous at every point. -/
@[fun_prop]
theorem IsPerimetricNonexpansive.continuousAt (hT : IsPerimetricNonexpansive T) (x : X) :
    ContinuousAt T x := by
  by_cases hx : AccPt x (⊤ : Filter X)
  · rw [Metric.continuousAt_iff]
    intro ε hε
    refine ⟨ε, hε, fun {y} hy ↦ ?_⟩
    calc dist (T y) (T x) = dist (T x) (T y) := dist_comm _ _
      _ ≤ dist x y := hT.dist_le_of_accPt hx y
      _ = dist y x := dist_comm _ _
      _ < ε := hy
  · exact Metric.continuousAt_of_not_accPt_top hx

/-- Every perimetric nonexpansive map on a metric space is continuous. -/
@[fun_prop]
theorem IsPerimetricNonexpansive.continuous (hT : IsPerimetricNonexpansive T) : Continuous T :=
  continuous_iff_continuousAt.mpr hT.continuousAt

/-- The fixed-point set of a perimetric nonexpansive map on a metric space is closed. -/
theorem IsPerimetricNonexpansive.isClosed_fixedPoints (hT : IsPerimetricNonexpansive T) :
    IsClosed (fixedPoints T) :=
  isClosed_eq hT.continuous continuous_id

/-- At any accumulation point $x$ of a metric space (`AccPt x ⊤`), an Edelstein
triangle-perimeter contraction satisfies $d(Tx, Ty) \le d(x, y)$ for every $y \in X$. -/
theorem IsEdelsteinTrianglePerimeterContraction.dist_le_of_accPt
    (hT : IsEdelsteinTrianglePerimeterContraction T) {x : X} (hx : AccPt x (⊤ : Filter X))
    (y : X) : dist (T x) (T y) ≤ dist x y :=
  hT.isPerimetricNonexpansive.dist_le_of_accPt hx y

/-- Every Edelstein triangle-perimeter contraction on a metric space is continuous at every
point. -/
@[fun_prop]
theorem IsEdelsteinTrianglePerimeterContraction.continuousAt
    (hT : IsEdelsteinTrianglePerimeterContraction T) (x : X) : ContinuousAt T x :=
  hT.isPerimetricNonexpansive.continuousAt x

/-- Every Edelstein triangle-perimeter contraction on a metric space is continuous. -/
@[fun_prop]
theorem IsEdelsteinTrianglePerimeterContraction.continuous
    (hT : IsEdelsteinTrianglePerimeterContraction T) : Continuous T :=
  hT.isPerimetricNonexpansive.continuous

/-- **Bey–Petrov–Salimov Fixed-Point Theorem (2025)**: on a metric space (without completeness),
if an Edelstein triangle-perimeter contraction $T$ has no periodic points of minimal period $2$ and
some Picard orbit $(T^{[n]}(x))_{n \ge 0}$ admits a subsequence converging to $\xi \in X$, then
$\xi$ is a fixed point of $T$. -/
theorem IsEdelsteinTrianglePerimeterContraction.isFixedPt_of_tendsto_subseq
    (hT : IsEdelsteinTrianglePerimeterContraction T) (hper : ∀ w : X, minimalPeriod T w ≠ 2)
    {x ξ : X} {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hlim : Tendsto (fun k ↦ T^[φ k] x) atTop (𝓝 ξ)) : IsFixedPt T ξ := by
  -- Step 1: If some iterate is already fixed, the orbit tail is constant and converges to it.
  by_cases hfix : ∃ m : ℕ, IsFixedPt T (T^[m] x)
  · obtain ⟨m, hm⟩ := hfix
    have hev : ∀ᶠ k in atTop, T^[φ k] x = T^[m] x := by
      refine (Filter.eventually_ge_atTop m).mono fun k hk ↦ ?_
      have hmk : φ k = (φ k - m) + m := (Nat.sub_add_cancel (hk.trans (hφ.id_le k))).symm
      rw [hmk, iterate_add_apply, hm.iterate]
    have hξ : ξ = T^[m] x :=
      tendsto_nhds_unique hlim (tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm))
    exact hξ ▸ hm
  · -- Step 2: Otherwise consecutive orbit perimeters strictly decrease to a finite infimum `L`,
    -- forcing `F (T ξ) = F ξ` by continuity of `T` and `trianglePerimeter`.
    push Not at hfix
    let p : ℕ → ℝ := fun n ↦ trianglePerimeter (T^[n] x) (T^[n + 1] x) (T^[n + 2] x)
    have hp_anti : StrictAnti p :=
      strictAnti_triple_of_not_isFixedPt_of_minimalPeriod_ne_two
        (fun _ _ _ huv hvw huw ↦ hT.lt huv hvw huw) hfix hper
    have hp_bdd : BddBelow (range p) :=
      ⟨0, by rintro _ ⟨n, rfl⟩; exact trianglePerimeter_nonneg _ _ _⟩
    let L : ℝ := ⨅ n, p n
    have hp_lim : Tendsto p atTop (𝓝 L) := tendsto_atTop_ciInf hp_anti.antitone hp_bdd
    let F : X → ℝ := fun u ↦ trianglePerimeter u (T u) (T^[2] u)
    have hF_cont : Continuous F := by
      have hpair : Continuous (fun u : X ↦ (u, T u, T (T u))) :=
        continuous_id.prodMk (hT.continuous.prodMk (hT.continuous.comp hT.continuous))
      have hcomp := continuous_trianglePerimeter.comp hpair
      simpa only [F, Function.comp_def, iterate_succ_apply', Function.iterate_zero, id_eq] using
        hcomp
    have hF_eq : ∀ n : ℕ, p n = F (T^[n] x) := fun n ↦ by
      simp [p, F, iterate_succ_apply']
    have hF_lim0 : Tendsto (fun k ↦ p (φ k)) atTop (𝓝 (F ξ)) := by
      simpa only [hF_eq, Function.comp_def] using (hF_cont.tendsto ξ).comp hlim
    have hF_lim1 : Tendsto (fun k ↦ p (φ k + 1)) atTop (𝓝 (F (T ξ))) := by
      have hlim1 : Tendsto (fun k ↦ T^[φ k + 1] x) atTop (𝓝 (T ξ)) := by
        simpa only [iterate_succ_apply', Function.comp_def] using
          (hT.continuous.tendsto ξ).comp hlim
      simpa only [hF_eq, Function.comp_def] using (hF_cont.tendsto (T ξ)).comp hlim1
    have hL0 : F ξ = L := tendsto_nhds_unique hF_lim0 (hp_lim.comp hφ.tendsto_atTop)
    have hL1 : F (T ξ) = L :=
      tendsto_nhds_unique hF_lim1 (hp_lim.comp ((tendsto_add_atTop_nat 1).comp hφ.tendsto_atTop))
    have hFeq : F (T ξ) = F ξ := hL1.trans hL0.symm
    -- Step 3: If `T ξ ≠ ξ`, then `ξ, T ξ, T^[2] ξ` are pairwise distinct,
    -- contradicting `F (T ξ) = F ξ`.
    by_contra hne
    have h01 : ξ ≠ T ξ := Ne.symm hne
    have h02 : ξ ≠ T^[2] ξ := by
      intro heq
      exact hne (Function.minimalPeriod_ne_two_iff.mp (hper ξ)
        (by simpa [iterate_succ_apply'] using heq.symm))
    have h12 : T ξ ≠ T^[2] ξ := by
      intro heq
      have hT2 : T (T ξ) = T ξ := by simpa [iterate_succ_apply'] using heq.symm
      have hFT0 : F (T ξ) = 0 := by
        simp only [F, iterate_succ_apply', Function.iterate_zero, id_eq, hT2,
          trianglePerimeter_self]
      have hFpos : 0 < F ξ := by
        simpa only [F] using trianglePerimeter_pos_of_ne_left (z := T^[2] ξ) h01
      exact hFpos.ne' (hFeq.symm.trans hFT0)
    have hlt := hT.lt h01 h12 h02
    have hFT_lt : F (T ξ) < F ξ := by
      simpa only [F, iterate_succ_apply', Function.iterate_zero, id_eq] using hlt
    exact hFT_lt.ne hFeq

/-- Compact-space Bey–Petrov–Salimov fixed-point theorem: every Edelstein triangle-perimeter
contraction on a nonempty compact metric space without periodic points of minimal period $2$ admits
a fixed point. -/
theorem IsEdelsteinTrianglePerimeterContraction.exists_isFixedPt_of_compactSpace
    [CompactSpace X] [Nonempty X] (hT : IsEdelsteinTrianglePerimeterContraction T)
    (hper : ∀ w : X, minimalPeriod T w ≠ 2) : ∃ ξ : X, IsFixedPt T ξ := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  obtain ⟨ξ, φ, hφ, hlim⟩ := CompactSpace.tendsto_subseq (fun n ↦ T^[n] x₀)
  exact ⟨ξ, hT.isFixedPt_of_tendsto_subseq hper hφ hlim⟩

/-- Every perimetric nonexpansive map on a subset $C$ of a metric space is continuous on $C$. -/
@[fun_prop]
theorem IsPerimetricNonexpansiveOn.continuousOn {C : Set X} {T : X → X}
    (hT : IsPerimetricNonexpansiveOn C T) : ContinuousOn T C := by
  intro x hx
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  by_cases hacc : AccPt x (𝓟 C)
  · refine ⟨ε, hε, fun {y} hyC hy ↦ ?_⟩
    calc dist (T y) (T x) = dist (T x) (T y) := dist_comm _ _
      _ ≤ dist x y := hT.dist_le_of_accPt hx hacc hyC
      _ = dist y x := dist_comm _ _
      _ < ε := hy
  · rw [accPt_iff_nhds] at hacc
    push Not at hacc
    obtain ⟨U, hU, hdis⟩ := hacc
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hU
    refine ⟨δ, hδ, fun {y} hyC hy ↦ ?_⟩
    by_cases hyx : y = x
    · subst hyx; simpa using hε
    · exfalso
      have hyU : y ∈ U := hball (by simpa [Metric.mem_ball] using hy)
      exact hyx (hdis y ⟨hyU, hyC⟩)

/-- If $C$ is closed in a metric space and $T$ is perimetric nonexpansive on $C$, then
`fixedPointsOn C T` is closed. -/
theorem IsPerimetricNonexpansiveOn.isClosed_fixedPointsOn {C : Set X} {T : X → X}
    (hT : IsPerimetricNonexpansiveOn C T) (hC : IsClosed C) : IsClosed (fixedPointsOn C T) := by
  have heq : fixedPointsOn C T = C ∩ (fun x ↦ (T x, x)) ⁻¹' diagonal X := by
    ext x
    simp [mem_fixedPointsOn_iff, Function.IsFixedPt]
  rw [heq]
  exact (hT.continuousOn.prodMk continuousOn_id).preimage_isClosed_of_isClosed hC isClosed_diagonal

end Metric

section Normed

variable {E : Type*} [NormedAddCommGroup E]

/-- Every nonexpansive map on a subset $C$ of a normed additive commutative group is perimetric
nonexpansive on $C$. -/
theorem IsNonexpansiveOn.isPerimetricNonexpansiveOn {C : Set E} {T : E → E}
    (hT : IsNonexpansiveOn C T) : IsPerimetricNonexpansiveOn C T := by
  intro x hx y hy z hz _ _ _
  rw [trianglePerimeter_def, trianglePerimeter_def, dist_eq_norm, dist_eq_norm, dist_eq_norm,
    dist_eq_norm, dist_eq_norm, dist_eq_norm]
  linarith [hT hx hy, hT hy hz, hT hx hz]

/-- Restricting a nonexpansive self-map on $C$ to the subtype $C$ yields a perimetric nonexpansive
self-map on $C$. -/
theorem IsNonexpansiveOn.isPerimetricNonexpansive_restrict {C : Set E} {T : E → E}
    (hT : IsNonexpansiveOn C T) (hMaps : MapsTo T C C) :
    IsPerimetricNonexpansive (hMaps.restrict T C C) :=
  (IsNonexpansiveOn.isPerimetricNonexpansiveOn hT).isPerimetricNonexpansive_restrict hMaps

/-- **Convexity collapse**: on a convex subset $C$ of a real normed space, every perimetric
nonexpansive map on $C$ is nonexpansive on $C$. -/
theorem IsPerimetricNonexpansiveOn.isNonexpansiveOn [NormedSpace ℝ E] {C : Set E}
    (hC : Convex ℝ C) {T : E → E} (hT : IsPerimetricNonexpansiveOn C T) :
    IsNonexpansiveOn C T := by
  intro x hx y hy
  by_cases hxy : x = y
  · subst hxy; simp
  · let m : E := (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y
    have hmC : m ∈ C := hC hx hy (by norm_num) (by norm_num) (by norm_num)
    have hxm : dist x m = (1 / 2 : ℝ) * ‖x - y‖ := by
      rw [dist_eq_norm, show x - m = (1 / 2 : ℝ) • (x - y) by dsimp [m]; module,
        norm_smul_of_nonneg (by norm_num)]
    have hym : dist y m = (1 / 2 : ℝ) * ‖x - y‖ := by
      rw [dist_eq_norm, show y - m = (1 / 2 : ℝ) • (y - x) by dsimp [m]; module,
        norm_smul_of_nonneg (by norm_num), norm_sub_rev]
    have hpos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
    have hxm_ne : x ≠ m := dist_ne_zero.mp (by rw [hxm]; positivity)
    have hym_ne : y ≠ m := dist_ne_zero.mp (by rw [hym]; positivity)
    have h2 := (two_mul_dist_le_trianglePerimeter (T x) (T y) (T m)).trans
      (hT.le hx hy hmC hxy hym_ne hxm_ne)
    rw [trianglePerimeter_def, hxm, hym, dist_eq_norm (T x) (T y), dist_eq_norm x y] at h2
    linarith

/-- On a convex subset $C$ of a real normed space, perimetric nonexpansiveness on $C$ is
equivalent to nonexpansiveness on $C$. -/
theorem isNonexpansiveOn_iff_isPerimetricNonexpansiveOn [NormedSpace ℝ E] {C : Set E}
    (hC : Convex ℝ C) {T : E → E} :
    IsNonexpansiveOn C T ↔ IsPerimetricNonexpansiveOn C T :=
  ⟨fun h ↦ IsNonexpansiveOn.isPerimetricNonexpansiveOn h, fun h ↦ h.isNonexpansiveOn hC⟩

section RCLikeCollapse

open scoped ComplexOrder

/-- **Convexity collapse (`RCLike` form)**: on a $\mathbb{k}$-convex subset $C$ of a normed space
over `RCLike 𝕜`, every perimetric nonexpansive map on $C$ is nonexpansive on $C$. -/
theorem IsPerimetricNonexpansiveOn.isNonexpansiveOn_of_rclike {𝕜 : Type*} [RCLike 𝕜]
    [NormedSpace 𝕜 E] {C : Set E} (hC : Convex 𝕜 C) {T : E → E}
    (hT : IsPerimetricNonexpansiveOn C T) : IsNonexpansiveOn C T := by
  let _ : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ 𝕜 E
  exact hT.isNonexpansiveOn (hC.lift ℝ)

/-- On a $\mathbb{k}$-convex subset $C$ of a normed space over `RCLike 𝕜`, perimetric
nonexpansiveness on $C$ is equivalent to nonexpansiveness on $C$. -/
theorem isNonexpansiveOn_iff_isPerimetricNonexpansiveOn_of_rclike {𝕜 : Type*} [RCLike 𝕜]
    [NormedSpace 𝕜 E] {C : Set E} (hC : Convex 𝕜 C) {T : E → E} :
    IsNonexpansiveOn C T ↔ IsPerimetricNonexpansiveOn C T :=
  ⟨fun h ↦ IsNonexpansiveOn.isPerimetricNonexpansiveOn h, fun h ↦ h.isNonexpansiveOn_of_rclike hC⟩

end RCLikeCollapse

end Normed

end PerimetricHierarchyAndBasic

section PerimetricFixedPointTheorems

private lemma dampedRestrict_isTrianglePerimeterContractionWith
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Set E} {T : E → E}
    (hT : IsPerimetricNonexpansiveOn K T) (x₀ : E) {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t < 1)
    (hMaps : MapsTo (fun x ↦ (1 - t) • x₀ + t • T x) K K) :
    IsTrianglePerimeterContractionWith t
      (hMaps.restrict (fun x ↦ (1 - t) • x₀ + t • T x) K K) := by
  refine ⟨ht₀, ht₁, fun x y z hxy hyz hxz ↦ ?_⟩
  have hdist : ∀ u v : K,
      dist (hMaps.restrict (fun w ↦ (1 - t) • x₀ + t • T w) K K u)
        (hMaps.restrict (fun w ↦ (1 - t) • x₀ + t • T w) K K v) =
        t * dist (T u.val) (T v.val) := by
    intro u v
    rw [Subtype.dist_eq, MapsTo.val_restrict_apply, MapsTo.val_restrict_apply, dist_eq_norm,
      dist_eq_norm,
      show ((1 - t) • x₀ + t • T u.val) - ((1 - t) • x₀ + t • T v.val) =
          t • (T u.val - T v.val) by module,
      norm_smul_of_nonneg ht₀]
  have hperim :
      trianglePerimeter
        (hMaps.restrict (fun w ↦ (1 - t) • x₀ + t • T w) K K x)
        (hMaps.restrict (fun w ↦ (1 - t) • x₀ + t • T w) K K y)
        (hMaps.restrict (fun w ↦ (1 - t) • x₀ + t • T w) K K z) =
        t * trianglePerimeter (T x.val) (T y.val) (T z.val) := by
    rw [trianglePerimeter_def, trianglePerimeter_def, hdist x y, hdist y z, hdist x z]
    ring
  rw [hperim, trianglePerimeter_coe x y z]
  exact mul_le_mul_of_nonneg_left
    (hT.le x.property y.property z.property (Subtype.coe_ne_coe.mpr hxy)
        (Subtype.coe_ne_coe.mpr hyz)
      (Subtype.coe_ne_coe.mpr hxz))
    ht₀

private lemma tendsto_one_div_add_two_mul_subseq {ψ : ℕ → ℕ} (hψ : StrictMono ψ) (R : ℝ) :
    Tendsto (fun k ↦ (1 / ((ψ k : ℝ) + 2)) * R) atTop (𝓝 0) := by
  have hinv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) := by
    have heq : (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) =
        (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) ∘ fun n : ℕ ↦ n + 1 := by
      ext n
      simp only [Function.comp_def, Nat.cast_add, Nat.cast_one]
      ring
    rw [heq]
    exact (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
  simpa using (hinv.comp hψ.tendsto_atTop).mul_const R

/-- **Compact Convex Fixed-Point Theorem for Perimetric Nonexpansive Mappings**: in any real
normed space, if $K \subseteq E$ is nonempty, compact, and convex, $T(K) \subseteq K$, $T$ is
perimetric nonexpansive on $K$, and $T$ has no periodic points of prime period $2$ in $K$, then
$T$ admits a fixed point in $K$. -/
theorem IsPerimetricNonexpansiveOn.exists_isFixedPt_of_isCompact_of_convex
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Set E}
    (hKne : K.Nonempty) (hKcpt : IsCompact K) (hKconv : Convex ℝ K) {T : E → E}
    (hMaps : MapsTo T K K) (hT : IsPerimetricNonexpansiveOn K T)
    (hper : ∀ x ∈ K, T (T x) = x → T x = x) :
    ∃ ξ ∈ K, IsFixedPt T ξ := by
  -- Step 1: Build the damped triangle-perimeter contractions `S n x = (1 - t n) • x₀ + t n • T x`
  -- on the compact complete subspace `K`, converging uniformly to `T` on `K`.
  obtain ⟨x₀, hx₀⟩ := hKne
  have hcomplete : CompleteSpace K := hKcpt.isComplete.completeSpace_coe
  have hneK : Nonempty K := ⟨⟨x₀, hx₀⟩⟩
  obtain ⟨R, hR⟩ := Metric.isBounded_iff.mp hKcpt.isBounded
  let t : ℕ → ℝ := fun n ↦ 1 - 1 / ((n : ℝ) + 2)
  have ht_pos : ∀ n : ℕ, 0 < t n := fun n ↦ by
    dsimp [t]
    have h1 : (1 : ℝ) / ((n : ℝ) + 2) ≤ 1 / 2 := by gcongr; linarith
    linarith
  have ht_lt : ∀ n : ℕ, t n < 1 := fun n ↦ by
    dsimp [t]
    linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 2) by positivity]
  have ht_one_sub : ∀ n : ℕ, 1 - t n = 1 / ((n : ℝ) + 2) := fun n ↦ by dsimp [t]; ring
  let S : ℕ → E → E := fun n x ↦ (1 - t n) • x₀ + t n • T x
  have hMaps_S : ∀ n : ℕ, MapsTo (S n) K K := fun n x hx ↦
    hKconv hx₀ (hMaps hx) (sub_nonneg.mpr (ht_lt n).le) (ht_pos n).le (sub_add_cancel 1 (t n))
  let S_sub : ℕ → K → K := fun n ↦ (hMaps_S n).restrict (S n) K K
  have hSn : ∀ n : ℕ, IsTrianglePerimeterContractionWith (t n) (S_sub n) := fun n ↦
    dampedRestrict_isTrianglePerimeterContractionWith hT x₀ (ht_pos n).le (ht_lt n) (hMaps_S n)
  have hST_dist : ∀ n : ℕ, ∀ x ∈ K, dist (S n x) (T x) ≤ (1 - t n) * R := by
    intro n x hx
    rw [dist_eq_norm, show S n x - T x = (1 - t n) • (x₀ - T x) by dsimp [S]; module,
      norm_smul_of_nonneg (sub_nonneg.mpr (ht_lt n).le), ← dist_eq_norm]
    exact mul_le_mul_of_nonneg_left (hR hx₀ (hMaps hx)) (sub_nonneg.mpr (ht_lt n).le)
  have h1sub_tend : ∀ {ψ : ℕ → ℕ}, StrictMono ψ →
      Tendsto (fun k ↦ (1 - t (ψ k)) * R) atTop (𝓝 0) := by
    intro ψ hψ
    simpa only [ht_one_sub] using tendsto_one_div_add_two_mul_subseq hψ R
  -- Step 2: Case 1 — infinitely many `S_sub n` admit a fixed point; pass to a cluster point.
  by_cases hinf : ∀ N : ℕ, ∃ n ≥ N, ∃ x : K, IsFixedPt (S_sub n) x
  · obtain ⟨φ, hφ, hφ_fix⟩ :=
      Filter.extraction_of_frequently_atTop (Filter.frequently_atTop.mpr hinf)
    choose x hx_fix using hφ_fix
    obtain ⟨ξ, hξK, ψ, hψ, hlim⟩ := hKcpt.tendsto_subseq (fun k ↦ (x k).property)
    have hTlim : Tendsto (fun k ↦ T (x (ψ k)).val) atTop (𝓝 (T ξ)) :=
      (hT.continuousOn ξ hξK).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hlim
          (Eventually.of_forall fun k ↦ (x (ψ k)).property))
    have hdist_tend : Tendsto (fun k ↦ dist (T (x (ψ k)).val) (x (ψ k)).val) atTop
        (𝓝 (dist (T ξ) ξ)) :=
      hTlim.dist hlim
    have hdist_le : ∀ k : ℕ, dist (T (x (ψ k)).val) (x (ψ k)).val ≤ (1 - t (φ (ψ k))) * R := by
      intro k
      have hfixk : S (φ (ψ k)) (x (ψ k)).val = (x (ψ k)).val :=
        congrArg Subtype.val (hx_fix (ψ k))
      nth_rw 2 [← hfixk]
      rw [dist_comm]
      exact hST_dist (φ (ψ k)) (x (ψ k)).val (x (ψ k)).property
    have hdist_zero : dist (T ξ) ξ ≤ 0 :=
      le_of_tendsto_of_tendsto hdist_tend (h1sub_tend (hφ.comp hψ))
        (Eventually.of_forall hdist_le)
    exact ⟨ξ, hξK, dist_le_zero.mp hdist_zero⟩
  · -- Step 3: Case 2 — eventually `S_sub n` has no fixed point, so Petrov's theorem gives
    -- prime-period-2 points whose cluster point satisfies `T (T ξ) = ξ`, hence `T ξ = ξ`.
    push Not at hinf
    obtain ⟨N, hN⟩ := hinf
    have hp_ex : ∀ k : ℕ, ∃ p : K, minimalPeriod (S_sub (N + k)) p = 2 := by
      intro k
      have hno : ¬ ∃ p : K, IsFixedPt (S_sub (N + k)) p := by
        rintro ⟨p, hp⟩
        exact hN (N + k) (Nat.le_add_right N k) p hp
      by_contra hno2
      push Not at hno2
      exact hno ((hSn (N + k)).exists_isFixedPt hno2)
    choose p hp using hp_ex
    obtain ⟨ξ, hξK, ψ, hψ, hlim⟩ := hKcpt.tendsto_subseq (fun k ↦ (p k).property)
    have hNE : IsNonexpansiveOn K T := hT.isNonexpansiveOn hKconv
    let u : ℕ → E := fun k ↦ (p (ψ k)).val
    let m : ℕ → ℕ := fun k ↦ N + ψ k
    have hm_mono : StrictMono m := fun _ _ h ↦ Nat.add_lt_add_left (hψ h) N
    have hu_mem : ∀ k : ℕ, u k ∈ K := fun k ↦ (p (ψ k)).property
    have hu2 : ∀ k : ℕ, S (m k) (S (m k) (u k)) = u k := fun k ↦
      congrArg Subtype.val (Function.minimalPeriod_eq_two_iff.mp (hp (ψ k))).1
    have hT2_cont : ContinuousOn (fun y : E ↦ T (T y)) K :=
      hT.continuousOn.comp hT.continuousOn hMaps
    have hT2_lim : Tendsto (fun k ↦ T (T (u k))) atTop (𝓝 (T (T ξ))) :=
      (hT2_cont ξ hξK).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hlim
          (Eventually.of_forall hu_mem))
    have hdist_tend : Tendsto (fun k ↦ dist (u k) (T (T (u k)))) atTop (𝓝 (dist ξ (T (T ξ)))) :=
      hlim.dist hT2_lim
    have hdist_le : ∀ k : ℕ, dist (u k) (T (T (u k))) ≤ 2 * ((1 - t (m k)) * R) := by
      intro k
      have h1 : dist (u k) (T (S (m k) (u k))) ≤ (1 - t (m k)) * R := by
        nth_rw 1 [← hu2 k]
        exact hST_dist (m k) (S (m k) (u k)) (hMaps_S (m k) (hu_mem k))
      have h2 : dist (T (S (m k) (u k))) (T (T (u k))) ≤ (1 - t (m k)) * R := by
        have hne := hNE (hMaps_S (m k) (hu_mem k)) (hMaps (hu_mem k))
        rw [← dist_eq_norm, ← dist_eq_norm] at hne
        exact hne.trans (hST_dist (m k) (u k) (hu_mem k))
      calc dist (u k) (T (T (u k)))
          ≤ dist (u k) (T (S (m k) (u k))) + dist (T (S (m k) (u k))) (T (T (u k))) :=
            dist_triangle _ _ _
        _ ≤ 2 * ((1 - t (m k)) * R) := by linarith
    have h2tend : Tendsto (fun k ↦ 2 * ((1 - t (m k)) * R)) atTop (𝓝 0) := by
      simpa using (h1sub_tend hm_mono).const_mul 2
    have hdist_zero : dist ξ (T (T ξ)) ≤ 0 :=
      le_of_tendsto_of_tendsto hdist_tend h2tend (Eventually.of_forall hdist_le)
    have hT2ξ : T (T ξ) = ξ := (dist_le_zero.mp hdist_zero).symm
    exact ⟨ξ, hξK, hper ξ hξK hT2ξ⟩

section CompactConvexRCLike

open scoped ComplexOrder

/-- **Compact Convex Fixed-Point Theorem (`RCLike` form)**: in a normed space over `RCLike 𝕜`, if
$K \subseteq E$ is nonempty, compact, and $\mathbb{k}$-convex, $T(K) \subseteq K$, $T$ is
perimetric nonexpansive on $K$, and $T$ has no periodic points of prime period $2$ in $K$, then
$T$ admits a fixed point in $K$. -/
theorem IsPerimetricNonexpansiveOn.exists_isFixedPt_of_isCompact_of_convex_of_rclike
    {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] {K : Set E}
    (hKne : K.Nonempty) (hKcpt : IsCompact K) (hKconv : Convex 𝕜 K) {T : E → E}
    (hMaps : MapsTo T K K) (hT : IsPerimetricNonexpansiveOn K T)
    (hper : ∀ x ∈ K, T (T x) = x → T x = x) :
    ∃ ξ ∈ K, IsFixedPt T ξ := by
  let _ : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ 𝕜 E
  exact hT.exists_isFixedPt_of_isCompact_of_convex hKne hKcpt (hKconv.lift ℝ) hMaps hper

end CompactConvexRCLike

/-- **Uniformly Convex Banach Fixed-Point Theorem for Perimetric Nonexpansive Mappings**: in a
uniformly convex real Banach space, every perimetric nonexpansive self-map on a nonempty, bounded,
closed, convex subset $K$ admits a fixed point in $K$. -/
theorem IsPerimetricNonexpansiveOn.nonempty_fixedPointsOn_of_uniformConvexSpace
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [UniformConvexSpace E]
    {K : Set E} (hKne : K.Nonempty) (hKbdd : Bornology.IsBounded K) (hKcl : IsClosed K)
    (hKconv : Convex ℝ K) {T : E → E} (hMaps : MapsTo T K K)
    (hT : IsPerimetricNonexpansiveOn K T) : (fixedPointsOn K T).Nonempty :=
  (hT.isNonexpansiveOn hKconv).nonempty_fixedPointsOn hKne hKbdd hKcl hKconv hMaps

/-- **Hilbert-Space Fixed-Point Theorem for Perimetric Nonexpansive Mappings**: in a real
Hilbert space, every perimetric nonexpansive self-map on a nonempty, bounded, closed, convex
subset $K$ admits a fixed point in $K$. -/
theorem IsPerimetricNonexpansiveOn.nonempty_fixedPointsOn_of_innerProductSpace
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {K : Set H}
    (hKne : K.Nonempty) (hKbdd : Bornology.IsBounded K) (hKcl : IsClosed K)
    (hKconv : Convex ℝ K) {T : H → H} (hMaps : MapsTo T K K)
    (hT : IsPerimetricNonexpansiveOn K T) : (fixedPointsOn K T).Nonempty :=
  hT.nonempty_fixedPointsOn_of_uniformConvexSpace hKne hKbdd hKcl hKconv hMaps

section InnerProductRCLike

open scoped ComplexOrder

/-- **Hilbert-Space Fixed-Point Theorem (`RCLike` convexity form)**: in a Hilbert space over
`RCLike 𝕜`, every perimetric nonexpansive self-map on a nonempty, bounded, closed,
$\mathbb{k}$-convex subset $K$ admits a fixed point in $K$. -/
theorem IsPerimetricNonexpansiveOn.nonempty_fixedPointsOn_of_innerProductSpace_of_rclike
    {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    [CompleteSpace H] {K : Set H} (hKne : K.Nonempty) (hKbdd : Bornology.IsBounded K)
    (hKcl : IsClosed K) (hKconv : Convex 𝕜 K) {T : H → H} (hMaps : MapsTo T K K)
    (hT : IsPerimetricNonexpansiveOn K T) : (fixedPointsOn K T).Nonempty := by
  let _ : NormedSpace ℝ H := NormedSpace.restrictScalars ℝ 𝕜 H
  let _ : UniformConvexSpace H :=
    @InnerProductSpace.toUniformConvexSpace H _ (InnerProductSpace.rclikeToReal 𝕜 H)
  exact hT.nonempty_fixedPointsOn_of_uniformConvexSpace hKne hKbdd hKcl (hKconv.lift ℝ) hMaps

end InnerProductRCLike

end PerimetricFixedPointTheorems

section PerimetricNonexpansiveExamples

/-- Positive example: translation $x \mapsto x + 1$ on $\mathbb{R}$ is perimetric
nonexpansive. -/
theorem add_one_isPerimetricNonexpansive :
    IsPerimetricNonexpansive (fun x : ℝ ↦ x + 1) :=
  IsPerimetricNonexpansive.of_dist_le fun x y ↦ by simp [Real.dist_eq]

/-- The translation $x \mapsto x + 1$ on $\mathbb{R}$ has no fixed points. -/
theorem not_isFixedPt_add_one (x : ℝ) : ¬ IsFixedPt (fun y : ℝ ↦ y + 1) x := by
  intro h
  have heq : x + 1 = x := h
  linarith

/-- The fixed-point set of $x \mapsto x + 1$ on $\mathbb{R}$ is empty. -/
theorem fixedPoints_add_one_eq_empty : fixedPoints (fun y : ℝ ↦ y + 1) = ∅ :=
  Set.eq_empty_iff_forall_notMem.mpr not_isFixedPt_add_one

/-- Negative example: the dilation $x \mapsto 2x$ on $\mathbb{R}$ is not perimetric
nonexpansive. -/
theorem not_isPerimetricNonexpansive_two_mul :
    ¬ IsPerimetricNonexpansive (fun x : ℝ ↦ 2 * x) := by
  intro h
  have hle := h.le (x := (0 : ℝ)) (y := 1) (z := 2) (by norm_num) (by norm_num) (by norm_num)
  norm_num [trianglePerimeter_def, Real.dist_eq] at hle

/-- Separating map on $\{0, 1, 2\} \subseteq \mathbb{R}$ sending $0 \mapsto 0$, $1 \mapsto 2$,
and $2 \mapsto 2$. -/
noncomputable def threePointPerimetricMap (x : ℝ) : ℝ := if x = 0 then 0 else 2

/-- Pointwise evaluation formula for `threePointPerimetricMap`. -/
@[grind =]
theorem threePointPerimetricMap_apply (x : ℝ) :
    threePointPerimetricMap x = if x = 0 then 0 else 2 := by
  rfl

/-- Evaluation of `threePointPerimetricMap` at `0`. -/
@[simp]
theorem threePointPerimetricMap_zero : threePointPerimetricMap 0 = 0 := by
  simp [threePointPerimetricMap_apply]

/-- Evaluation of `threePointPerimetricMap` at any nonzero real number. -/
@[simp]
theorem threePointPerimetricMap_of_ne_zero {x : ℝ} (hx : x ≠ 0) :
    threePointPerimetricMap x = 2 := by
  simp [threePointPerimetricMap_apply, hx]

/-- `threePointPerimetricMap` maps $\{0, 1, 2\} \subseteq \mathbb{R}$ into itself. -/
theorem mapsTo_threePointPerimetricMap :
    MapsTo threePointPerimetricMap ({0, 1, 2} : Set ℝ) {0, 1, 2} := by
  intro x _
  by_cases hx : x = 0
  · simp [hx]
  · simp [hx]

/-- `threePointPerimetricMap` is perimetric nonexpansive on $\{0, 1, 2\} \subseteq \mathbb{R}$. -/
theorem isPerimetricNonexpansiveOn_threePointPerimetricMap :
    IsPerimetricNonexpansiveOn ({0, 1, 2} : Set ℝ) threePointPerimetricMap := by
  intro x hx y hy z hz hxy hyz hxz
  rcases hx with rfl | rfl | rfl <;>
    rcases hy with rfl | rfl | rfl <;>
    rcases hz with rfl | rfl | rfl
  all_goals
    first
    | exact absurd rfl hxy
    | exact absurd rfl hyz
    | exact absurd rfl hxz
    | norm_num [trianglePerimeter_def, Real.dist_eq, threePointPerimetricMap_apply]

/-- `threePointPerimetricMap` is not nonexpansive on $\{0, 1, 2\} \subseteq \mathbb{R}$. -/
theorem not_isNonexpansiveOn_threePointPerimetricMap :
    ¬ IsNonexpansiveOn ({0, 1, 2} : Set ℝ) threePointPerimetricMap := by
  intro h
  have hle := h (by simp : (1 : ℝ) ∈ ({0, 1, 2} : Set ℝ))
    (by simp : (0 : ℝ) ∈ ({0, 1, 2} : Set ℝ))
  norm_num [threePointPerimetricMap_apply] at hle

/-- `threePointPerimetricMap` is not quasi-nonexpansive on $\{0, 1, 2\} \subseteq \mathbb{R}$. -/
theorem not_isQuasiNonexpansiveOn_threePointPerimetricMap :
    ¬ IsQuasiNonexpansiveOn ({0, 1, 2} : Set ℝ) threePointPerimetricMap := by
  rintro ⟨_, hq⟩
  have h0 : (0 : ℝ) ∈ fixedPointsOn ({0, 1, 2} : Set ℝ) threePointPerimetricMap :=
    ⟨by simp, by simp [IsFixedPt]⟩
  have hle := hq (by simp : (1 : ℝ) ∈ ({0, 1, 2} : Set ℝ)) h0
  norm_num [threePointPerimetricMap_apply] at hle

/-- Separating example on $\{0, 1, 2\} \subseteq \mathbb{R}$: there exists a self-map of
$\{0, 1, 2\}$ that is perimetric nonexpansive on $\{0, 1, 2\}$, yet neither nonexpansive nor
quasi-nonexpansive on $\{0, 1, 2\}$. -/
theorem exists_isPerimetricNonexpansiveOn_not_isNonexpansiveOn_not_isQuasiNonexpansiveOn :
    ∃ T : ℝ → ℝ, MapsTo T ({0, 1, 2} : Set ℝ) {0, 1, 2} ∧
      IsPerimetricNonexpansiveOn ({0, 1, 2} : Set ℝ) T ∧
      ¬ IsNonexpansiveOn ({0, 1, 2} : Set ℝ) T ∧
      ¬ IsQuasiNonexpansiveOn ({0, 1, 2} : Set ℝ) T :=
  ⟨threePointPerimetricMap, mapsTo_threePointPerimetricMap,
    isPerimetricNonexpansiveOn_threePointPerimetricMap,
    not_isNonexpansiveOn_threePointPerimetricMap,
    not_isQuasiNonexpansiveOn_threePointPerimetricMap⟩

example : IsPerimetricNonexpansive (fun x : ℝ ↦ x + 1) ∧
    ¬ IsPerimetricNonexpansive (fun x : ℝ ↦ 2 * x) :=
  ⟨add_one_isPerimetricNonexpansive, not_isPerimetricNonexpansive_two_mul⟩

example : IsEdelsteinTrianglePerimeterContraction (fun x : ℝ ↦ x / 2) ∧
    ¬ IsEdelsteinTrianglePerimeterContraction (fun x : ℝ ↦ x + 1) :=
  ⟨IsEdelsteinContractive.isEdelsteinTrianglePerimeterContraction isEdelsteinContractive_half,
    fun h ↦ by
      have hlt := h.lt (x := (0 : ℝ)) (y := 1) (z := 2) (by norm_num) (by norm_num) (by norm_num)
      norm_num [trianglePerimeter_def, Real.dist_eq] at hlt⟩

end PerimetricNonexpansiveExamples

end PaperLib.Topology.FixedPoint
