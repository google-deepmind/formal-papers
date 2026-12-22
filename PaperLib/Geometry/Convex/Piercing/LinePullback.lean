/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Convex.Piercing.DInterval
public import PaperLib.Geometry.Convex.Piercing.LinePiercing

import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Affine-Line Union Pullbacks to Separated $d$-Intervals

This module develops the affine-line pullback reduction from point-piercing of compact convex
families in Hausdorff real topological vector spaces whose pairwise intersections are pierced by
$d$ affine lines to separated $d$-interval transversals on `Fin d × ℝ`. All results are proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Parameterized line unions and pullback families**: `SetFamily.lineUnionParam` and
   `SetFamily.pullbackDIntervalFamily`, range characterization as unions of affine lines, fiber
   preimages, preservation of member nonemptiness under `SetFamily.HasNoIsolatedSets`,
   `SetFamily.matchingNumber` monotonicity, `SetFamily.HasPQProperty (p + 1) 2` preservation, and
   `SetFamily.piercingNumber` upper bounds.
2. **Topological pullback and pairwise-intersection piercing bounds**: in any Hausdorff real
   topological vector space, pulling back compact convex sets along nonzero-direction lines yields
   separated $d$-intervals (`SetFamily.isSeparatedDInterval_preimage_lineUnionParam`), giving
   `SetFamily.exists_isSeparatedDInterval_of_isPiercedByLines_pairwiseIntersections`,
   `SetFamily.piercingNumber_le_of_isPiercedByLines_pairwiseIntersections` ($\tau(\mathcal{F}) \le
   (d^2 - d) p$ for $d \ge 2$), and
   `SetFamily.piercingNumber_le_of_isPiercedByLines_pairwiseIntersections_one` ($\tau(\mathcal{F})
   \le p$ for $d = 1$).
3. **Planar sharpness and isolated-set boundary check**: exact verification on
   `SetFamily.planarTriangleEdges` in `EuclideanSpace ℝ (Fin 2)` ($d = 2, p = 1$, attaining
   $\tau = 2 = (2^2 - 2) \cdot 1$) and an isolated-singleton pullback counterexample showing
   `HasNoIsolatedSets` is essential for pullback nonemptiness.

## Main definitions

* `SetFamily.lineUnionParam`: affine-line union parameterization `Fin d × ℝ → E` sending
  `(j, t)` to `t • v j + p j`.
* `SetFamily.pullbackDIntervalFamily`: pullback family `{ lineUnionParam p v ⁻¹' S | S ∈ ℱ }` on
  `Fin d × ℝ`.

## Main results

* `SetFamily.range_lineUnionParam`, `SetFamily.preimage_prodMk_preimage_lineUnionParam`,
  `SetFamily.nonempty_preimage_lineUnionParam_iff`: range, fiber, and nonemptiness
  characterizations of `SetFamily.lineUnionParam`.
* `SetFamily.nonempty_of_mem_pullbackDIntervalFamily`,
  `SetFamily.piercingNumber_le_piercingNumber_pullbackDIntervalFamily`,
  `SetFamily.matchingNumber_pullbackDIntervalFamily_le`,
  `SetFamily.hasPQProperty_succ_two_pullbackDIntervalFamily`: combinatorial preservation under
  line-union pullback.
* `SetFamily.isSeparatedDInterval_preimage_lineUnionParam`,
  `SetFamily.isSeparatedDInterval_of_mem_pullbackDIntervalFamily`,
  `SetFamily.exists_isSeparatedDInterval_of_isPiercedByLines_pairwiseIntersections`: topological
  pullback reduction to separated $d$-intervals.
* `SetFamily.piercingNumber_le_of_isPiercedByLines_pairwiseIntersections`,
  `SetFamily.natPiercingNumber_le_of_isPiercedByLines_pairwiseIntersections`,
  `SetFamily.piercingNumber_le_of_isPiercedByLines_pairwiseIntersections_one`,
  `SetFamily.natPiercingNumber_le_of_isPiercedByLines_pairwiseIntersections_one`,
  `SetFamily.eq_empty_of_hasNoIsolatedSets_of_isPiercedByLines_pairwiseIntersections_zero`:
  combined line-piercing-to-point-piercing bounds for $d \ge 2$, $d = 1$, and $d = 0$.
* `SetFamily.pairwiseIntersections_planarTriangleEdges_eq`,
  `SetFamily.planarTriangleEdges_linePullback_sharpness`,
  `SetFamily.empty_mem_pullbackDIntervalFamily_singleton_zero`: planar sharpness at $(d, p) =
  (2, 1)$ and necessity of `HasNoIsolatedSets`.

## References

* J. Matoušek, *Lectures on Discrete Geometry*, Graduate Texts in Mathematics 212, Springer,
  2002, `doi:10.1007/978-1-4613-0039-7`, ISBN `978-0-387-95373-1`.
* P. Brass, W. Moser, and J. Pach, *Research Problems in Discrete Geometry*, Springer, 2005,
  `doi:10.1007/0-387-29929-7`, ISBN `978-0-387-23815-9`.
* J. E. Goodman, R. Pollack, and R. Wenger, *Geometric Transversal Theory*, in *New Trends in
  Discrete and Computational Geometry*, Algorithms and Combinatorics 10, Springer, 1993,
  163–198, `doi:10.1007/978-3-642-58043-7_8`.
* G. Tardos, *Transversals of 2-intervals, a topological approach*, Combinatorica 15 (1995),
  no. 1, 123–134, `doi:10.1007/bf01294464`.
* T. Kaiser, *Transversals of $d$-intervals*, Discrete & Computational Geometry 18 (1997), no. 2,
  195–203, `doi:10.1007/pl00009315`.
* Shira Zerbib, *Bounds on piercing and line-piercing numbers in families of convex sets in the
  plane*, arXiv:2303.16240 (2023) (source licensed under CC0 1.0).

## Tags

convex geometry, Hadwiger-Debrunner, transversal theory, d-intervals, affine-line piercing
-/

public section

open scoped Affine

namespace SetFamily

/-! ### 1. Parameterized line unions and pullback set families -/

section LineUnionPullback

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Parameterization `Fin d × ℝ → E` of `d` affine lines `q ↦ q.2 • v q.1 + p q.1`. -/
@[expose] def lineUnionParam {d : ℕ} (p v : Fin d → E) (q : Fin d × ℝ) : E :=
  q.2 • v q.1 + p q.1

/-- Definitional unfolding of `SetFamily.lineUnionParam`. -/
theorem lineUnionParam_def {d : ℕ} (p v : Fin d → E) :
    lineUnionParam p v = fun q : Fin d × ℝ ↦ q.2 • v q.1 + p q.1 := by rfl

@[simp, grind =] theorem lineUnionParam_apply {d : ℕ} (p v : Fin d → E) (q : Fin d × ℝ) :
    lineUnionParam p v q = q.2 • v q.1 + p q.1 := by rfl

/-- The range of `lineUnionParam p v` is the union of the `d` affine subspaces
`AffineSubspace.mk' (p j) (ℝ ∙ v j)`. -/
theorem range_lineUnionParam {d : ℕ} (p v : Fin d → E) :
    Set.range (lineUnionParam p v) =
      ⋃ j : Fin d, (AffineSubspace.mk' (p j) (ℝ ∙ v j) : Set E) := by
  ext x
  simp only [Set.mem_range, Prod.exists, lineUnionParam_apply, Set.mem_iUnion, SetLike.mem_coe,
    AffineSubspace.mem_mk', vsub_eq_sub, Submodule.mem_span_singleton]
  refine exists_congr fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨t, rfl⟩; exact ⟨t, by abel⟩
  · rintro ⟨t, ht⟩; exact ⟨t, by rw [ht]; abel⟩

/-- The `j`-th fiber of `lineUnionParam p v ⁻¹' S` is the affine-line preimage
`(fun t : ℝ ↦ t • v j + p j) ⁻¹' S`. -/
theorem preimage_prodMk_preimage_lineUnionParam {d : ℕ} (p v : Fin d → E) (S : Set E)
    (j : Fin d) :
    Prod.mk j ⁻¹' (lineUnionParam p v ⁻¹' S) = (fun t : ℝ ↦ t • v j + p j) ⁻¹' S := by
  ext t; simp

/-- Pullback family `{ lineUnionParam p v ⁻¹' S | S ∈ ℱ }` on `Fin d × ℝ`. -/
@[expose] noncomputable def pullbackDIntervalFamily {d : ℕ} (p v : Fin d → E)
    (ℱ : Finset (Set E)) : Finset (Set (Fin d × ℝ)) := by
  classical exact ℱ.image fun S ↦ lineUnionParam p v ⁻¹' S

/-- Definitional unfolding of `SetFamily.pullbackDIntervalFamily`. -/
theorem pullbackDIntervalFamily_def {d : ℕ} [DecidableEq (Set (Fin d × ℝ))]
    (p v : Fin d → E) (ℱ : Finset (Set E)) :
    pullbackDIntervalFamily p v ℱ = ℱ.image fun S ↦ lineUnionParam p v ⁻¹' S := by
  classical ext U; simp [pullbackDIntervalFamily]

@[simp, grind =] theorem mem_pullbackDIntervalFamily_iff {d : ℕ} {p v : Fin d → E}
    {ℱ : Finset (Set E)} {U : Set (Fin d × ℝ)} :
    U ∈ pullbackDIntervalFamily p v ℱ ↔ ∃ S ∈ ℱ, lineUnionParam p v ⁻¹' S = U := by
  classical simp [pullbackDIntervalFamily]

@[simp] theorem pullbackDIntervalFamily_empty {d : ℕ} (p v : Fin d → E) :
    pullbackDIntervalFamily p v (∅ : Finset (Set E)) = ∅ := by ext U; simp

/-- Pulling back along `lineUnionParam p v` never increases family cardinality. -/
theorem card_pullbackDIntervalFamily_le {d : ℕ} (p v : Fin d → E) (ℱ : Finset (Set E)) :
    (pullbackDIntervalFamily p v ℱ).card ≤ ℱ.card := by
  classical rw [pullbackDIntervalFamily_def]; exact Finset.card_image_le

/-- Nonemptiness of `lineUnionParam p v ⁻¹' S` is equivalent to `S` meeting the union
`Set.range (lineUnionParam p v)`. -/
theorem nonempty_preimage_lineUnionParam_iff {d : ℕ} (p v : Fin d → E) (S : Set E) :
    (lineUnionParam p v ⁻¹' S).Nonempty ↔ (S ∩ Set.range (lineUnionParam p v)).Nonempty := by
  refine ⟨?_, ?_⟩
  · rintro ⟨q, hq⟩; exact ⟨lineUnionParam p v q, hq, q, rfl⟩
  · rintro ⟨_, hxS, q, rfl⟩; exact ⟨q, hxS⟩

/-- If `ℱ` has no isolated sets and `Set.range (lineUnionParam p v)` meets every member of
`pairwiseIntersections ℱ`, then every member of `pullbackDIntervalFamily p v ℱ` is nonempty. -/
theorem nonempty_of_mem_pullbackDIntervalFamily {d : ℕ} {p v : Fin d → E} {ℱ : Finset (Set E)}
    (hno : HasNoIsolatedSets ℱ)
    (hhit : ∀ T ∈ pairwiseIntersections ℱ, (T ∩ Set.range (lineUnionParam p v)).Nonempty)
    {U : Set (Fin d × ℝ)} (hU : U ∈ pullbackDIntervalFamily p v ℱ) : U.Nonempty := by
  obtain ⟨S, hS, rfl⟩ := mem_pullbackDIntervalFamily_iff.mp hU
  rw [nonempty_preimage_lineUnionParam_iff]
  obtain ⟨S', hS', hne, hinter⟩ := hasNoIsolatedSets_iff.mp hno S hS
  exact (hhit (S ∩ S') (mem_pairwiseIntersections_iff.mpr ⟨S, hS, S', hS', hne.symm, hinter, rfl⟩)
    ).mono (Set.inter_subset_inter_left _ Set.inter_subset_left)

/-- Under `HasNoIsolatedSets ℱ` and pairwise-intersection hitting, `∅` does not belong to
`pullbackDIntervalFamily p v ℱ`. -/
theorem empty_notMem_pullbackDIntervalFamily {d : ℕ} {p v : Fin d → E} {ℱ : Finset (Set E)}
    (hno : HasNoIsolatedSets ℱ)
    (hhit : ∀ T ∈ pairwiseIntersections ℱ, (T ∩ Set.range (lineUnionParam p v)).Nonempty) :
    ∅ ∉ pullbackDIntervalFamily p v ℱ := fun h ↦
  Set.not_nonempty_empty (nonempty_of_mem_pullbackDIntervalFamily hno hhit h)

/-- Piercing monotonicity under `pullbackDIntervalFamily`:
`piercingNumber ℱ ≤ piercingNumber (pullbackDIntervalFamily p v ℱ)`. -/
theorem piercingNumber_le_piercingNumber_pullbackDIntervalFamily {d : ℕ} (p v : Fin d → E)
    (ℱ : Finset (Set E)) :
    piercingNumber ℱ ≤ piercingNumber (pullbackDIntervalFamily p v ℱ) :=
  piercingNumber_le_of_forall_exists_image_subset (f := lineUnionParam p v) fun S hS ↦
    ⟨lineUnionParam p v ⁻¹' S, mem_pullbackDIntervalFamily_iff.mpr ⟨S, hS, rfl⟩,
      Set.image_preimage_subset _ _⟩

/-- If `Set.range (lineUnionParam pt dir)` meets every member of `pairwiseIntersections ℱ`, then
`matchingNumber (pullbackDIntervalFamily pt dir ℱ) ≤ matchingNumber ℱ`. -/
theorem matchingNumber_pullbackDIntervalFamily_le {d : ℕ} {pt dir : Fin d → E}
    {ℱ : Finset (Set E)}
    (hhit : ∀ T ∈ pairwiseIntersections ℱ, (T ∩ Set.range (lineUnionParam pt dir)).Nonempty) :
    matchingNumber (pullbackDIntervalFamily pt dir ℱ) ≤ matchingNumber ℱ := by
  classical
  rw [matchingNumber_le_iff]; intro ℳ hℳ hdisj
  choose g hg_mem hg_eq using fun M : ℳ ↦ mem_pullbackDIntervalFamily_iff.mp (hℳ M.property)
  have hinj : Function.Injective g := fun M₁ M₂ hEq ↦
    Subtype.ext (by rw [← hg_eq M₁, ← hg_eq M₂, hEq])
  let 𝒩 : Finset (Set E) := ℳ.attach.image g
  have h𝒩_sub : 𝒩 ⊆ ℱ := fun S hS ↦ by
    obtain ⟨M, -, rfl⟩ := Finset.mem_image.mp hS; exact hg_mem M
  have h𝒩_disj : (𝒩 : Set (Set E)).Pairwise Disjoint := fun S₁ hS₁ S₂ hS₂ hneS ↦ by
    obtain ⟨M₁, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hS₁)
    obtain ⟨M₂, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hS₂)
    by_contra hnd; rw [Set.not_disjoint_iff_nonempty_inter] at hnd
    obtain ⟨_, ⟨hx₁, hx₂⟩, q, rfl⟩ := hhit (g M₁ ∩ g M₂)
      (mem_pairwiseIntersections_iff.mpr ⟨g M₁, hg_mem M₁, g M₂, hg_mem M₂, hneS, hnd, rfl⟩)
    exact Set.not_disjoint_iff_nonempty_inter.mpr
      ⟨q, hg_eq M₁ ▸ hx₁, hg_eq M₂ ▸ hx₂⟩
      (hdisj M₁.property M₂.property fun hv ↦ hneS (congrArg g (Subtype.ext hv)))
  have hcard : 𝒩.card = ℳ.card := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_attach]
  exact hcard ▸ card_le_matchingNumber_of_pairwiseDisjoint h𝒩_sub h𝒩_disj

/-- If `ℱ` satisfies the `(p + 1, 2)` property and `Set.range (lineUnionParam pt dir)` meets every
member of `pairwiseIntersections ℱ`, then `pullbackDIntervalFamily pt dir ℱ` also satisfies the
`(p + 1, 2)` property. -/
theorem hasPQProperty_succ_two_pullbackDIntervalFamily {d p : ℕ} {pt dir : Fin d → E}
    {ℱ : Finset (Set E)} (hpq : HasPQProperty (p + 1) 2 ℱ)
    (hhit : ∀ T ∈ pairwiseIntersections ℱ, (T ∩ Set.range (lineUnionParam pt dir)).Nonempty) :
    HasPQProperty (p + 1) 2 (pullbackDIntervalFamily pt dir ℱ) := by
  rw [hasPQProperty_succ_two_iff_matchingNumber_le] at hpq ⊢
  exact (matchingNumber_pullbackDIntervalFamily_le hhit).trans hpq

/-! ### 2. Topological pullback and pairwise-intersection piercing bounds -/

section TopologicalPullback

variable [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [T2Space E]

/-- In a Hausdorff real topological vector space `E`, pulling back a compact convex set `S` along
`lineUnionParam p v` with nonzero direction vectors `v j ≠ 0` yields a separated `d`-interval. -/
theorem isSeparatedDInterval_preimage_lineUnionParam {d : ℕ} {p v : Fin d → E}
    (hv : ∀ j : Fin d, v j ≠ 0) {S : Set E} (hcomp : IsCompact S) (hconv : Convex ℝ S) :
    IsSeparatedDInterval d (lineUnionParam p v ⁻¹' S) := by
  rw [isSeparatedDInterval_iff]; intro j
  rw [preimage_prodMk_preimage_lineUnionParam]
  have hemb : Topology.IsClosedEmbedding (fun t : ℝ ↦ t • v j + p j) :=
    (Homeomorph.addRight (p j)).isClosedEmbedding.comp (isClosedEmbedding_smul_left (hv j))
  refine ⟨hemb.isCompact_preimage hcomp, fun t₁ ht₁ t₂ ht₂ a b ha hb hab ↦ ?_⟩
  change (a • t₁ + b • t₂) • v j + p j ∈ S
  have hEq : (a • t₁ + b • t₂) • v j + p j =
      a • (t₁ • v j + p j) + b • (t₂ • v j + p j) := by
    calc
      (a • t₁ + b • t₂) • v j + p j
        = a • (t₁ • v j) + b • (t₂ • v j) + (a + b) • p j := by
          rw [hab, one_smul, add_smul, smul_eq_mul, smul_eq_mul, mul_smul, mul_smul]
      _ = a • (t₁ • v j + p j) + b • (t₂ • v j + p j) := by
          rw [smul_add, smul_add, add_smul]; abel
  exact hEq ▸ hconv ht₁ ht₂ ha hb hab

/-- Every member of `pullbackDIntervalFamily p v ℱ` for compact convex members of `ℱ` and nonzero
direction vectors `v j ≠ 0` is a separated `d`-interval. -/
theorem isSeparatedDInterval_of_mem_pullbackDIntervalFamily {d : ℕ} {p v : Fin d → E}
    (hv : ∀ j : Fin d, v j ≠ 0) {ℱ : Finset (Set E)}
    (hcomp : ∀ S ∈ ℱ, IsCompact S) (hconv : ∀ S ∈ ℱ, Convex ℝ S)
    {U : Set (Fin d × ℝ)} (hU : U ∈ pullbackDIntervalFamily p v ℱ) :
    IsSeparatedDInterval d U := by
  obtain ⟨S, hS, rfl⟩ := mem_pullbackDIntervalFamily_iff.mp hU
  exact isSeparatedDInterval_preimage_lineUnionParam hv (hcomp S hS) (hconv S hS)

/-- **Affine-Line Union Pullback Lemma.** In a Hausdorff real topological vector space `E`, if a
finite family `ℱ` of compact convex sets has no isolated sets, satisfies the `(p + 1, 2)`
property, and `pairwiseIntersections ℱ` is pierced by `d` affine lines, then there exists a finite
family `𝒢` of nonempty separated `d`-intervals on `Fin d × ℝ` satisfying the `(p + 1, 2)` property
with `piercingNumber ℱ ≤ piercingNumber 𝒢`. -/
theorem exists_isSeparatedDInterval_of_isPiercedByLines_pairwiseIntersections
    {d p : ℕ} {ℱ : Finset (Set E)} (hcomp : ∀ S ∈ ℱ, IsCompact S)
    (hconv : ∀ S ∈ ℱ, Convex ℝ S) (hno : HasNoIsolatedSets ℱ)
    (hpq : HasPQProperty (p + 1) 2 ℱ) (hlines : IsPiercedByLines (pairwiseIntersections ℱ) d) :
    ∃ 𝒢 : Finset (Set (Fin d × ℝ)),
      (∀ U ∈ 𝒢, IsSeparatedDInterval d U) ∧
      (∀ U ∈ 𝒢, U.Nonempty) ∧
      HasPQProperty (p + 1) 2 𝒢 ∧
      piercingNumber ℱ ≤ piercingNumber 𝒢 := by
  classical
  obtain ⟨ℒ, hcard, hℒ_lines, hhit⟩ := isPiercedByLines_iff.mp hlines
  let e : Fin d ≃ ℒ := (Finset.equivFinOfCardEq hcard).symm
  choose pt dir hdir_ne hℓ_eq using fun j : Fin d ↦
    isAffineLine_iff_exists_mk'_span_singleton.mp (hℒ_lines (e j).val (e j).property)
  have hrange_hit :
      ∀ T ∈ pairwiseIntersections ℱ, (T ∩ Set.range (lineUnionParam pt dir)).Nonempty :=
    fun T hT ↦ by
      obtain ⟨x, hxT, hxU⟩ := hhit T hT
      obtain ⟨L, hL, hxL⟩ := Set.mem_iUnion₂.mp hxU
      let j : Fin d := e.symm ⟨L, hL⟩
      have hj_eq : (e j).val = L := congrArg Subtype.val (e.apply_symm_apply ⟨L, hL⟩)
      rw [range_lineUnionParam]
      exact ⟨x, hxT, Set.mem_iUnion.mpr ⟨j, by rwa [← hℓ_eq j, hj_eq]⟩⟩
  exact ⟨pullbackDIntervalFamily pt dir ℱ,
    fun U hU ↦ isSeparatedDInterval_of_mem_pullbackDIntervalFamily hdir_ne hcomp hconv hU,
    fun U hU ↦ nonempty_of_mem_pullbackDIntervalFamily hno hrange_hit hU,
    hasPQProperty_succ_two_pullbackDIntervalFamily hpq hrange_hit,
    piercingNumber_le_piercingNumber_pullbackDIntervalFamily pt dir ℱ⟩

/-- Combined line-piercing-to-point-piercing bound (`2 ≤ d`, `ℕ∞` form): if `ℱ` is a finite family
of compact convex sets in a Hausdorff real topological vector space `E` with no isolated sets, `ℱ`
has the `(p + 1, 2)` property, and `pairwiseIntersections ℱ` is pierced by `d` affine lines
(`2 ≤ d`), then `piercingNumber ℱ ≤ (d^2 - d) * p`. -/
theorem piercingNumber_le_of_isPiercedByLines_pairwiseIntersections
    {d p : ℕ} (hd : 2 ≤ d) {ℱ : Finset (Set E)} (hcomp : ∀ S ∈ ℱ, IsCompact S)
    (hconv : ∀ S ∈ ℱ, Convex ℝ S) (hno : HasNoIsolatedSets ℱ)
    (hpq : HasPQProperty (p + 1) 2 ℱ) (hlines : IsPiercedByLines (pairwiseIntersections ℱ) d) :
    piercingNumber ℱ ≤ (((d ^ 2 - d) * p : ℕ) : ℕ∞) := by
  obtain ⟨𝒢, hdint, hne, hpq𝒢, hle⟩ :=
    exists_isSeparatedDInterval_of_isPiercedByLines_pairwiseIntersections
      hcomp hconv hno hpq hlines
  exact hle.trans (piercingNumber_le_of_isSeparatedDInterval hd hdint hne hpq𝒢)

/-- Natural-valued combined line-piercing-to-point-piercing bound (`2 ≤ d`). -/
theorem natPiercingNumber_le_of_isPiercedByLines_pairwiseIntersections
    {d p : ℕ} (hd : 2 ≤ d) {ℱ : Finset (Set E)} (hcomp : ∀ S ∈ ℱ, IsCompact S)
    (hconv : ∀ S ∈ ℱ, Convex ℝ S) (hno : HasNoIsolatedSets ℱ)
    (hpq : HasPQProperty (p + 1) 2 ℱ) (hlines : IsPiercedByLines (pairwiseIntersections ℱ) d) :
    natPiercingNumber ℱ ≤ (d ^ 2 - d) * p := by
  rw [← Nat.cast_le (α := ℕ∞), coe_natPiercingNumber hno.empty_notMem]
  exact piercingNumber_le_of_isPiercedByLines_pairwiseIntersections hd hcomp hconv hno hpq hlines

/-- One-line companion (`d = 1`, `ℕ∞` form): if `ℱ` is a finite family of compact convex sets in a
Hausdorff real topological vector space `E` with no isolated sets, `ℱ` has the `(p + 1, 2)`
property, and `pairwiseIntersections ℱ` is pierced by `1` affine line, then `piercingNumber ℱ ≤
p`. -/
theorem piercingNumber_le_of_isPiercedByLines_pairwiseIntersections_one
    {p : ℕ} {ℱ : Finset (Set E)} (hcomp : ∀ S ∈ ℱ, IsCompact S)
    (hconv : ∀ S ∈ ℱ, Convex ℝ S) (hno : HasNoIsolatedSets ℱ)
    (hpq : HasPQProperty (p + 1) 2 ℱ) (hlines : IsPiercedByLines (pairwiseIntersections ℱ) 1) :
    piercingNumber ℱ ≤ (p : ℕ∞) := by
  obtain ⟨𝒢, hdint, hne, hpq𝒢, hle⟩ :=
    exists_isSeparatedDInterval_of_isPiercedByLines_pairwiseIntersections
      hcomp hconv hno hpq hlines
  exact hle.trans (piercingNumber_le_of_isSeparatedDInterval_one hdint hne hpq𝒢)

/-- Natural-valued one-line companion (`d = 1`): `natPiercingNumber ℱ ≤ p`. -/
theorem natPiercingNumber_le_of_isPiercedByLines_pairwiseIntersections_one
    {p : ℕ} {ℱ : Finset (Set E)} (hcomp : ∀ S ∈ ℱ, IsCompact S)
    (hconv : ∀ S ∈ ℱ, Convex ℝ S) (hno : HasNoIsolatedSets ℱ)
    (hpq : HasPQProperty (p + 1) 2 ℱ) (hlines : IsPiercedByLines (pairwiseIntersections ℱ) 1) :
    natPiercingNumber ℱ ≤ p := by
  rw [← Nat.cast_le (α := ℕ∞), coe_natPiercingNumber hno.empty_notMem]
  exact piercingNumber_le_of_isPiercedByLines_pairwiseIntersections_one hcomp hconv hno hpq hlines

end TopologicalPullback

/-- Zero-line boundary case (`d = 0`): if `ℱ` has no isolated sets and `pairwiseIntersections ℱ`
is pierced by `0` lines, then `ℱ = ∅` (so `piercingNumber ℱ = 0`). -/
theorem eq_empty_of_hasNoIsolatedSets_of_isPiercedByLines_pairwiseIntersections_zero
    {ℱ : Finset (Set E)} (hno : HasNoIsolatedSets ℱ)
    (hlines : IsPiercedByLines (pairwiseIntersections ℱ) 0) : ℱ = ∅ := by
  have hemp_pair : pairwiseIntersections ℱ = ∅ := isPiercedByLines_zero_iff.mp hlines
  ext S; simp only [Finset.notMem_empty, iff_false]; intro hS
  obtain ⟨S', hS', hne, hinter⟩ := hasNoIsolatedSets_iff.mp hno S hS
  have hmem : S ∩ S' ∈ pairwiseIntersections ℱ :=
    mem_pairwiseIntersections_iff.mpr ⟨S, hS, S', hS', hne.symm, hinter, rfl⟩
  rw [hemp_pair] at hmem; exact Finset.notMem_empty _ hmem

end LineUnionPullback

/-! ### 3. Planar triangle sharpness and isolated-set boundary check -/

section PlanarPullbackWitness

private lemma inter_edge01_edge02 :
    segment ℝ (0 : EuclideanSpace ℝ (Fin 2)) planarBasisZero ∩
      segment ℝ (0 : EuclideanSpace ℝ (Fin 2)) planarBasisOne = {0} := by
  refine Set.Subset.antisymm (fun x ⟨hx₁, hx₂⟩ ↦ ?_)
    (Set.singleton_subset_iff.mpr ⟨left_mem_segment ℝ _ _, left_mem_segment ℝ _ _⟩)
  rw [segment_eq_image] at hx₁ hx₂
  rcases hx₁ with ⟨t₁, -, rfl⟩; rcases hx₂ with ⟨t₂, -, ht₂⟩
  have ht₁0 : t₁ = 0 := by
    simpa using (congrArg (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0) ht₂).symm
  simp [ht₁0]

private lemma inter_edge01_edge12 :
    segment ℝ (0 : EuclideanSpace ℝ (Fin 2)) planarBasisZero ∩
      segment ℝ planarBasisZero planarBasisOne = {planarBasisZero} := by
  refine Set.Subset.antisymm (fun x ⟨hx₁, hx₂⟩ ↦ ?_)
    (Set.singleton_subset_iff.mpr ⟨right_mem_segment ℝ _ _, left_mem_segment ℝ _ _⟩)
  rw [segment_eq_image] at hx₁ hx₂
  rcases hx₁ with ⟨t₁, -, ht₁⟩; rcases hx₂ with ⟨t₂, -, rfl⟩
  have ht₂0 : t₂ = 0 := by
    simpa using (congrArg (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1) ht₁).symm
  simp [ht₂0]

private lemma inter_edge02_edge12 :
    segment ℝ (0 : EuclideanSpace ℝ (Fin 2)) planarBasisOne ∩
      segment ℝ planarBasisZero planarBasisOne = {planarBasisOne} := by
  refine Set.Subset.antisymm (fun x ⟨hx₁, hx₂⟩ ↦ ?_)
    (Set.singleton_subset_iff.mpr ⟨right_mem_segment ℝ _ _, right_mem_segment ℝ _ _⟩)
  rw [segment_eq_image] at hx₁ hx₂
  rcases hx₁ with ⟨t₁, -, ht₁⟩; rcases hx₂ with ⟨t₂, -, rfl⟩
  have hc0 := congrArg (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0) ht₁
  have ht₂1 : t₂ = 1 := by simp at hc0; linarith
  simp [ht₂1]

/-- The nonempty pairwise intersections of distinct edges in `SetFamily.planarTriangleEdges` are
precisely the three vertex singletons `SetFamily.planarTriangleVertices`. -/
theorem pairwiseIntersections_planarTriangleEdges_eq :
    pairwiseIntersections planarTriangleEdges = planarTriangleVertices := by
  let E01 := segment ℝ (0 : EuclideanSpace ℝ (Fin 2)) planarBasisZero
  let E02 := segment ℝ (0 : EuclideanSpace ℝ (Fin 2)) planarBasisOne
  let E12 := segment ℝ planarBasisZero planarBasisOne
  have hE01_ne_E02 : E01 ≠ E02 := fun h ↦ by
    have hm : planarBasisZero ∈ E01 ∩ E02 :=
      ⟨right_mem_segment ℝ _ _, h ▸ right_mem_segment ℝ _ _⟩
    rw [inter_edge01_edge02, Set.mem_singleton_iff] at hm
    have hc := congrArg (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0) hm; simp at hc
  have hE01_ne_E12 : E01 ≠ E12 := fun h ↦ by
    have hm : (0 : EuclideanSpace ℝ (Fin 2)) ∈ E01 ∩ E12 :=
      ⟨left_mem_segment ℝ _ _, h ▸ left_mem_segment ℝ _ _⟩
    rw [inter_edge01_edge12, Set.mem_singleton_iff] at hm
    have hc := congrArg (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0) hm; simp at hc
  have hE02_ne_E12 : E02 ≠ E12 := fun h ↦ by
    have hm : (0 : EuclideanSpace ℝ (Fin 2)) ∈ E02 ∩ E12 :=
      ⟨left_mem_segment ℝ _ _, h ▸ left_mem_segment ℝ _ _⟩
    rw [inter_edge02_edge12, Set.mem_singleton_iff] at hm
    have hc := congrArg (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1) hm; simp at hc
  ext T; rw [mem_pairwiseIntersections_iff, mem_planarTriangleVertices_iff]
  constructor
  · rintro ⟨S, hS, S', hS', hne, -, rfl⟩
    rcases mem_planarTriangleEdges_iff.mp hS with rfl | rfl | rfl <;>
      rcases mem_planarTriangleEdges_iff.mp hS' with rfl | rfl | rfl
    · exact (hne rfl).elim
    · exact Or.inl inter_edge01_edge02
    · exact Or.inr (Or.inl inter_edge01_edge12)
    · rw [Set.inter_comm]; exact Or.inl inter_edge01_edge02
    · exact (hne rfl).elim
    · exact Or.inr (Or.inr inter_edge02_edge12)
    · rw [Set.inter_comm]; exact Or.inr (Or.inl inter_edge01_edge12)
    · rw [Set.inter_comm]; exact Or.inr (Or.inr inter_edge02_edge12)
    · exact (hne rfl).elim
  · rintro (rfl | rfl | rfl)
    · exact ⟨E01, mem_planarTriangleEdges_iff.mpr (Or.inl rfl),
        E02, mem_planarTriangleEdges_iff.mpr (Or.inr (Or.inl rfl)),
        hE01_ne_E02, ⟨0, inter_edge01_edge02 ▸ Set.mem_singleton 0⟩, inter_edge01_edge02.symm⟩
    · exact ⟨E01, mem_planarTriangleEdges_iff.mpr (Or.inl rfl),
        E12, mem_planarTriangleEdges_iff.mpr (Or.inr (Or.inr rfl)),
        hE01_ne_E12, ⟨planarBasisZero, inter_edge01_edge12 ▸ Set.mem_singleton _⟩,
        inter_edge01_edge12.symm⟩
    · exact ⟨E02, mem_planarTriangleEdges_iff.mpr (Or.inr (Or.inl rfl)),
        E12, mem_planarTriangleEdges_iff.mpr (Or.inr (Or.inr rfl)),
        hE02_ne_E12, ⟨planarBasisOne, inter_edge02_edge12 ▸ Set.mem_singleton _⟩,
        inter_edge02_edge12.symm⟩

/-- Non-degenerate planar sharpness check (`d = 2, p = 1`): `SetFamily.planarTriangleEdges`
satisfies all hypotheses of
`SetFamily.piercingNumber_le_of_isPiercedByLines_pairwiseIntersections` with minimal line count
`d = 2` (`¬ IsPiercedByLines (pairwiseIntersections planarTriangleEdges) 1`) and attains the bound
`(2^2 - 2) * 1 = 2` with equality. -/
theorem planarTriangleEdges_linePullback_sharpness :
    (∀ S ∈ planarTriangleEdges, IsCompact S ∧ Convex ℝ S) ∧
      HasNoIsolatedSets planarTriangleEdges ∧
      HasPQProperty 2 2 planarTriangleEdges ∧
      IsPiercedByLines (pairwiseIntersections planarTriangleEdges) 2 ∧
      ¬ IsPiercedByLines (pairwiseIntersections planarTriangleEdges) 1 ∧
      piercingNumber planarTriangleEdges = (((2 ^ 2 - 2) * 1 : ℕ) : ℕ∞) := by
  obtain ⟨hcc, hno, hpq, -, hτ⟩ := piercingNumber_planarTriangleEdges
  obtain ⟨hl2, hnl1, -⟩ := linePiercingNumber_planarTriangleVertices
  rw [pairwiseIntersections_planarTriangleEdges_eq]
  exact ⟨hcc, hno, hpq, hl2, hnl1, by simpa using hτ⟩

/-- Boundary check showing `HasNoIsolatedSets` is essential in
`SetFamily.nonempty_of_mem_pullbackDIntervalFamily`: the singleton family `{{0}}` in
`EuclideanSpace ℝ (Fin 2)` consists of a nonempty compact convex set whose empty
`pairwiseIntersections` is pierced by the line `planarBasisOne + ℝ ∙ planarBasisZero`, yet pulling
back along that line produces `∅` (`piercingNumber = ⊤`). -/
theorem empty_mem_pullbackDIntervalFamily_singleton_zero :
    (∀ T ∈ pairwiseIntersections ({{(0 : EuclideanSpace ℝ (Fin 2))}} :
        Finset (Set (EuclideanSpace ℝ (Fin 2)))),
      (T ∩ Set.range (lineUnionParam ![planarBasisOne] ![planarBasisZero])).Nonempty) ∧
      ∅ ∈ pullbackDIntervalFamily ![planarBasisOne] ![planarBasisZero]
        ({{(0 : EuclideanSpace ℝ (Fin 2))}} : Finset (Set (EuclideanSpace ℝ (Fin 2)))) ∧
      piercingNumber (pullbackDIntervalFamily ![planarBasisOne] ![planarBasisZero]
        ({{(0 : EuclideanSpace ℝ (Fin 2))}} : Finset (Set (EuclideanSpace ℝ (Fin 2))))) = ⊤ := by
  have hemp_pair : pairwiseIntersections ({{(0 : EuclideanSpace ℝ (Fin 2))}} :
      Finset (Set (EuclideanSpace ℝ (Fin 2)))) = ∅ := by
    ext T; simp
  have hemp_pre : lineUnionParam ![planarBasisOne] ![planarBasisZero] ⁻¹'
      ({(0 : EuclideanSpace ℝ (Fin 2))} : Set (EuclideanSpace ℝ (Fin 2))) = ∅ := by
    ext ⟨j, t⟩; fin_cases j
    simp only [Set.mem_preimage, lineUnionParam_apply, Set.mem_singleton_iff,
      Set.mem_empty_iff_false, iff_false]
    intro h
    have hc1 := congrArg (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1) h; simp at hc1
  have hmem : ∅ ∈ pullbackDIntervalFamily ![planarBasisOne] ![planarBasisZero]
      ({{(0 : EuclideanSpace ℝ (Fin 2))}} : Finset (Set (EuclideanSpace ℝ (Fin 2)))) :=
    mem_pullbackDIntervalFamily_iff.mpr ⟨{0}, Finset.mem_singleton_self _, hemp_pre⟩
  exact ⟨by rw [hemp_pair]; simp, hmem, piercingNumber_eq_top_iff.mpr hmem⟩

end PlanarPullbackWitness

end SetFamily
