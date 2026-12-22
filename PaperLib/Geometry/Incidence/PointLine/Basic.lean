/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.Additive.RadialProjection.Basic
public import PaperLib.Geometry.Incidence.AffineLinePencil
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Finset.Nat

import PaperLib.LinearAlgebra.FiniteDimensional.SubspaceCount
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Point–Line Incidences, Discrete Radial Projections, and $L^2$ Discrepancy

Foundational point–line incidence theory for affine lines (`AffineSubspace.IsLine` from
`PaperLib.Geometry.Incidence.AffineLinePencil`) in arbitrary vector spaces over division rings
and in finite vector spaces over finite division rings:

- **Affine lines and determined sets**: `AffineSubspace.subsingleton_inter_of_isLine_ne`,
  `AffineSubspace.isLine_iff_exists_ne_eq_affineSpan`, `AffineSubspace.map_injective`,
  `AffineSubspace.pointCount`, `AffineSubspace.incidences`, `AffineSubspace.determinedLines`,
  `AffineSubspace.richLines`, `AffineSubspace.exactRichLines`,
  `AffineSubspace.richLinesFinset`, `AffineSubspace.exactRichLinesFinset`, and discrete radial
  projection `AffineSubspace.radialProjFinset` (bridged to `PaperLib.AffineSubspace.radialProj` via
  `AffineSubspace.coe_radialProjFinset`).
- **Universal Cauchy–Schwarz incidence bounds**: quadratic pair-counting bound
  `AffineSubspace.sum_pointCount_mul_sub_one_le`, primal bound
  `AffineSubspace.incidences_le_card_lines_add_mul_sqrt`, and dual bound
  `AffineSubspace.incidences_le_card_points_add_mul_sqrt`.
- **Finite-space line enumeration, Murphy–Petridis variance, and Vinh–Haemers bound**:
  `AffineSubspace.pointCount_univ_of_isLine`, `AffineSubspace.card_linesThrough_eq_qBinom`,
  `AffineSubspace.cast_card_lines`, `AffineSubspace.sum_pointCount_lines`,
  `AffineSubspace.sum_pointCount_sq_lines`, `AffineSubspace.sum_pointCount_sub_mean_sq_le`,
  `AffineSubspace.abs_incidences_sub_div_le_sqrt_of_finrank_two`, and
  `AffineSubspace.incidences_le_div_add_sqrt_of_finrank_two`, paired with concrete affine
  plane witnesses on `Fin 2 → ZMod p`.

## Main declarations

- `AffineSubspace.subsingleton_inter_of_isLine_ne`,
  `AffineSubspace.isLine_iff_exists_ne_eq_affineSpan`, `AffineSubspace.map_injective`.
- `AffineSubspace.pointCount`, `AffineSubspace.incidences`, `AffineSubspace.determinedLines`,
  `AffineSubspace.richLines`, `AffineSubspace.exactRichLines`,
  `AffineSubspace.richLinesFinset`, `AffineSubspace.exactRichLinesFinset`,
  `AffineSubspace.sum_sq_card_exactRichLinesFinset_le`,
  `AffineSubspace.radialProjFinset`, `AffineSubspace.coe_radialProjFinset`,
  `AffineSubspace.sum_pointCount_mul_sub_one_determinedLines`,
  `AffineSubspace.sum_pointCount_erase_radialProjFinset`.
- `AffineSubspace.sum_pointCount_mul_sub_one_le`,
  `AffineSubspace.incidences_le_card_lines_add_sqrt`,
  `AffineSubspace.incidences_le_card_lines_add_mul_sqrt`,
  `AffineSubspace.incidences_le_card_points_add_sqrt`,
  `AffineSubspace.incidences_le_card_points_add_mul_sqrt`.
- `AffineSubspace.pointCount_univ_of_isLine`, `AffineSubspace.card_linesThrough_eq_qBinom`,
  `AffineSubspace.cast_card_lines`, `AffineSubspace.card_lines_of_pos`,
  `AffineSubspace.card_lines_of_finrank_two`, `AffineSubspace.sum_pointCount_lines`,
  `AffineSubspace.sum_pointCount_sq_lines`, `AffineSubspace.sum_pointCount_sub_mean_sq_le`,
  `AffineSubspace.sum_pointCount_sub_mean_sq_of_finrank_two`,
  `AffineSubspace.abs_incidences_sub_div_le_sqrt_of_finrank_two`,
  `AffineSubspace.incidences_le_div_add_sqrt_of_finrank_two`,
  `AffineSubspace.card_lines_zmod_fin_two`,
  `AffineSubspace.nontrivial_isLine_zmod_fin_two`.
- `AffineSubspace.FiniteFieldRadialProjConjectureAt`,
  `AffineSubspace.FiniteFieldRadialProjConjecture`,
  `AffineSubspace.finiteFieldRadialProjConjectureAt_def`,
  `AffineSubspace.finiteFieldRadialProjConjecture_def`,
  `AffineSubspace.finiteFieldRadialProjConjectureAt_iff`,
  `AffineSubspace.finiteFieldRadialProjConjecture_iff`,
  `AffineSubspace.finiteFieldRadialProjConjecture_dim_one`,
  `AffineSubspace.PrimeFieldLinearRadialProjConjectureAt`,
  `AffineSubspace.PrimeFieldLinearRadialProjConjecture`,
  `AffineSubspace.primeFieldLinearRadialProjConjectureAt_def`,
  `AffineSubspace.primeFieldLinearRadialProjConjecture_def`,
  `AffineSubspace.primeFieldLinearRadialProjConjectureAt_iff`,
  `AffineSubspace.primeFieldLinearRadialProjConjecture_iff`,
  `AffineSubspace.card_filter_radialProjFinset_lt_eq_zero_of_le_one`,
  `AffineSubspace.primeFieldLinearRadialProjConjectureAt_lt_of_card_le_sq`.

## References

* Ben Lund, Thang Pham, Vu Thi Huong Thu, *Radial projection theorems in finite spaces*,
  arXiv:2205.07431 (2022) (source licensed under CC BY 4.0).
-/

public section

open scoped Affine

namespace AffineSubspace

/-! ### 1. Affine Lines -/

section AffineLines

variable {K V W : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]

/-- Two distinct affine lines meet in at most one point. -/
theorem subsingleton_inter_of_isLine_ne {ℓ₁ ℓ₂ : AffineSubspace K V} (h₁ : ℓ₁.IsLine)
    (h₂ : ℓ₂.IsLine) (hne : ℓ₁ ≠ ℓ₂) : ((ℓ₁ : Set V) ∩ (ℓ₂ : Set V)).Subsingleton := by
  rintro x ⟨hx₁, hx₂⟩ y ⟨hy₁, hy₂⟩
  by_contra hxy
  exact hne (h₁.eq_of_mem_of_ne h₂ hxy hx₁ hy₁ hx₂ hy₂)

/-- An affine subspace is a line if and only if it is spanned by some pair of distinct points. -/
theorem isLine_iff_exists_ne_eq_affineSpan {ℓ : AffineSubspace K V} :
    ℓ.IsLine ↔ ∃ x y : V, x ≠ y ∧ line[K, x, y] = ℓ := by
  constructor
  · intro hℓ
    obtain ⟨⟨x, hx⟩, ⟨y, hy⟩, hne⟩ := hℓ.nontrivial
    have hxy : x ≠ y := fun h ↦ hne (Subtype.ext h)
    exact ⟨x, y, hxy, hℓ.eq_affineSpan_pair hx hy hxy⟩
  · rintro ⟨x, y, hxy, rfl⟩
    exact isLine_affineSpan_pair hxy

/-- An injective affine map induces an injective map on affine subspaces. -/
theorem map_injective {f : V →ᵃ[K] W} (hf : Function.Injective f) :
    Function.Injective (AffineSubspace.map f) := fun _ _ h ↦
  coe_injective (Set.image_injective.mpr hf (by simpa only [coe_map] using congrArg SetLike.coe h))

end AffineLines

/-! ### 2. Point Counts, Incidences, Determined Lines, and Radial Projections -/

section IncidenceDefinitions

variable {K V W : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]

/-- Number of points of a finite set `P` lying on an affine subspace `ℓ`. -/
noncomputable def pointCount (P : Finset V) (ℓ : AffineSubspace K V) : ℕ := by
  classical exact (P.filter (· ∈ ℓ)).card

/-- Expansion of `AffineSubspace.pointCount` for any decidable membership instance. -/
theorem pointCount_def (P : Finset V) (ℓ : AffineSubspace K V) [DecidablePred (· ∈ ℓ)] :
    pointCount P ℓ = (P.filter (· ∈ ℓ)).card := by
  classical
  dsimp only [pointCount]
  congr 1; ext x; simp

/-- `pointCount P ℓ` never exceeds `P.card`. -/
theorem pointCount_le_card (P : Finset V) (ℓ : AffineSubspace K V) :
    pointCount P ℓ ≤ P.card := by
  classical
  rw [pointCount_def]
  exact Finset.card_filter_le _ _

/-- `pointCount` is monotone in the point set `P`. -/
theorem pointCount_mono {P₁ P₂ : Finset V} (h : P₁ ⊆ P₂) (ℓ : AffineSubspace K V) :
    pointCount P₁ ℓ ≤ pointCount P₂ ℓ := by
  classical
  rw [pointCount_def, pointCount_def]
  exact Finset.card_le_card (Finset.filter_subset_filter _ h)

/-- An affine subspace contains zero points of the empty point set. -/
@[simp, grind =]
theorem pointCount_empty (ℓ : AffineSubspace K V) : pointCount (∅ : Finset V) ℓ = 0 := by
  classical
  simp [pointCount_def]

/-- `pointCount` is invariant under affine equivalences. -/
@[simp, grind =]
theorem pointCount_map_affineEquiv (e : V ≃ᵃ[K] W) (P : Finset V) (ℓ : AffineSubspace K V) :
    pointCount (P.map e.toEquiv.toEmbedding) (ℓ.map e.toAffineMap) = pointCount P ℓ := by
  classical
  rw [pointCount_def, pointCount_def]
  refine Finset.card_bij (fun w _ ↦ e.symm w) ?_ ?_ ?_
  · intro w hw
    simp only [Finset.mem_filter, Finset.mem_map, Equiv.coe_toEmbedding] at hw ⊢
    rcases hw with ⟨⟨x, hx, rfl⟩, hxℓ⟩
    refine ⟨by simpa using hx, ?_⟩
    simpa [Equiv.coe_toEmbedding] using
      (mem_map_iff_mem_of_injective (f := e.toAffineMap) e.injective).mp hxℓ
  · intro w₁ _ w₂ _ h
    exact e.symm.injective h
  · intro x hx
    simp only [Finset.mem_filter] at hx
    refine ⟨e x, Finset.mem_filter.mpr ⟨Finset.mem_map.mpr ⟨x, hx.1, rfl⟩,
      mem_map_of_mem _ hx.2⟩, e.symm_apply_apply x⟩

/-- `2 ≤ pointCount P ℓ` if and only if `P` has two distinct points lying on `ℓ`. -/
theorem two_le_pointCount_iff (P : Finset V) (ℓ : AffineSubspace K V) :
    2 ≤ pointCount P ℓ ↔ ∃ x ∈ P, ∃ y ∈ P, x ≠ y ∧ x ∈ ℓ ∧ y ∈ ℓ := by
  classical
  rw [pointCount_def, show (2 : ℕ) ≤ (P.filter (· ∈ ℓ)).card ↔ 1 < (P.filter (· ∈ ℓ)).card by omega,
    Finset.one_lt_card_iff]
  constructor
  · rintro ⟨x, y, hx, hy, hxy⟩
    simp only [Finset.mem_filter] at hx hy
    exact ⟨x, hx.1, y, hy.1, hxy, hx.2, hy.2⟩
  · rintro ⟨x, hx, y, hy, hxy, hxℓ, hyℓ⟩
    exact ⟨x, y, Finset.mem_filter.mpr ⟨hx, hxℓ⟩, Finset.mem_filter.mpr ⟨hy, hyℓ⟩, hxy⟩

/-- Number of point–line incidences between a finite point set `P` and a finite set `L` of affine
subspaces. -/
noncomputable def incidences (P : Finset V) (L : Finset (AffineSubspace K V)) : ℕ :=
  ∑ ℓ ∈ L, ℓ.pointCount P

/-- Defining formula for `AffineSubspace.incidences`. -/
theorem incidences_def (P : Finset V) (L : Finset (AffineSubspace K V)) :
    incidences P L = ∑ ℓ ∈ L, ℓ.pointCount P := by
  unfold incidences
  rfl

/-- Incidences equal the cardinality of `{(p, ℓ) ∈ P × L | p ∈ ℓ}`. -/
theorem incidences_eq_card_filter_product (P : Finset V) (L : Finset (AffineSubspace K V))
    [DecidableRel (fun (p : V) (ℓ : AffineSubspace K V) ↦ p ∈ ℓ)] :
    incidences P L = ((P ×ˢ L).filter fun pℓ ↦ pℓ.1 ∈ pℓ.2).card := by
  classical
  have hfib : ((P ×ˢ L).filter fun pℓ ↦ pℓ.1 ∈ pℓ.2).card =
      ∑ ℓ ∈ L, (((P ×ˢ L).filter fun pℓ ↦ pℓ.1 ∈ pℓ.2).filter fun pℓ ↦ pℓ.2 = ℓ).card :=
    Finset.card_eq_sum_card_fiberwise
      (fun ⟨_, ℓ⟩ h ↦ (Finset.mem_product.mp (Finset.mem_filter.mp h).1).2)
  rw [incidences_def, hfib]
  refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
  rw [pointCount_def]
  refine Finset.card_bij (fun p _ ↦ (p, ℓ)) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter] at hp
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp.1, hℓ⟩, hp.2⟩, rfl⟩
  · intro p₁ _ p₂ _ h
    exact (Prod.ext_iff.mp h).1
  · rintro ⟨p, ℓ'⟩ h
    simp only [Finset.mem_filter, Finset.mem_product] at h
    rcases h with ⟨⟨⟨hp, _⟩, hpℓ⟩, rfl⟩
    exact ⟨p, Finset.mem_filter.mpr ⟨hp, hpℓ⟩, rfl⟩

/-- Incidences expressed by summing line degrees over points `p ∈ P`. -/
theorem incidences_eq_sum_points (P : Finset V) (L : Finset (AffineSubspace K V))
    [DecidableRel (fun (p : V) (ℓ : AffineSubspace K V) ↦ p ∈ ℓ)] :
    incidences P L = ∑ p ∈ P, (L.filter (p ∈ ·)).card := by
  classical
  rw [incidences_eq_card_filter_product]
  have hfib := Finset.card_eq_sum_card_fiberwise (f := Prod.fst)
    (s := (P ×ˢ L).filter fun pℓ ↦ pℓ.1 ∈ pℓ.2) (t := P)
    (fun ⟨_, _⟩ h ↦ (Finset.mem_product.mp (Finset.mem_filter.mp h).1).1)
  rw [hfib]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  refine Finset.card_bij (fun ⟨_, ℓ⟩ _ ↦ ℓ) ?_ ?_ ?_
  · rintro ⟨p', ℓ⟩ h
    simp only [Finset.mem_filter, Finset.mem_product] at h
    rcases h with ⟨⟨⟨_, hℓ⟩, hpℓ⟩, rfl⟩
    exact Finset.mem_filter.mpr ⟨hℓ, hpℓ⟩
  · rintro ⟨p₁, ℓ₁⟩ h₁ ⟨p₂, ℓ₂⟩ h₂ h
    simp only [Finset.mem_filter] at h₁ h₂
    exact Prod.ext (h₁.2.trans h₂.2.symm) h
  · intro ℓ hℓ
    simp only [Finset.mem_filter] at hℓ
    exact ⟨(p, ℓ), Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp, hℓ.1⟩, hℓ.2⟩, rfl⟩, rfl⟩

/-- Additivity of `incidences` across disjoint unions of line families. -/
theorem incidences_union_right_of_disjoint [DecidableEq (AffineSubspace K V)] (P : Finset V)
    {L₁ L₂ : Finset (AffineSubspace K V)} (hd : Disjoint L₁ L₂) :
    incidences P (L₁ ∪ L₂) = incidences P L₁ + incidences P L₂ := by
  simp only [incidences_def]
  exact Finset.sum_union hd

/-- Additivity of `incidences` across disjoint unions of point sets. -/
theorem incidences_union_left_of_disjoint [DecidableEq V] {P₁ P₂ : Finset V} (hd : Disjoint P₁ P₂)
    (L : Finset (AffineSubspace K V)) :
    incidences (P₁ ∪ P₂) L = incidences P₁ L + incidences P₂ L := by
  classical
  simp only [incidences_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  simp only [pointCount_def]
  rw [Finset.filter_union]
  exact Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hd)

/-- `incidences` is monotone in the point set `P`. -/
theorem incidences_mono_left {P₁ P₂ : Finset V} (h : P₁ ⊆ P₂)
    (L : Finset (AffineSubspace K V)) :
    incidences P₁ L ≤ incidences P₂ L :=
  Finset.sum_le_sum fun ℓ _ ↦ pointCount_mono h ℓ

/-- `incidences` is monotone in the line set `L`. -/
theorem incidences_mono_right (P : Finset V) {L₁ L₂ : Finset (AffineSubspace K V)}
    (h : L₁ ⊆ L₂) :
    incidences P L₁ ≤ incidences P L₂ :=
  Finset.sum_le_sum_of_subset h

/-- The empty point set has zero incidences with any family of lines. -/
@[simp, grind =]
theorem incidences_empty_left (L : Finset (AffineSubspace K V)) :
    incidences (∅ : Finset V) L = 0 := by
  simp [incidences_def]

/-- Any point set has zero incidences with the empty family of lines. -/
@[simp, grind =]
theorem incidences_empty_right (P : Finset V) :
    incidences P (∅ : Finset (AffineSubspace K V)) = 0 := by
  unfold incidences
  simp

/-- `incidences` is invariant under affine equivalences. -/
@[simp, grind =]
theorem incidences_map_affineEquiv (e : V ≃ᵃ[K] W) (P : Finset V)
    (L : Finset (AffineSubspace K V)) :
    incidences (P.map e.toEquiv.toEmbedding)
      (L.map ⟨fun ℓ ↦ ℓ.map e.toAffineMap,
        AffineSubspace.map_injective e.injective⟩) = incidences P L := by
  rw [incidences_def, incidences_def, Finset.sum_map]
  exact Finset.sum_congr rfl fun ℓ _ ↦ pointCount_map_affineEquiv e P ℓ

end IncidenceDefinitions

section DeterminedAndRadial

/-- Finite set of affine lines determined by pairs of distinct points of `P`. -/
noncomputable def determinedLines (K : Type*) [DivisionRing K] {V : Type*}
    [AddCommGroup V] [Module K V] (P : Finset V) : Finset (AffineSubspace K V) := by
  classical exact P.offDiag.image fun xy ↦ line[K, xy.1, xy.2]

/-- Defining formula for `AffineSubspace.determinedLines`. -/
theorem determinedLines_def (K : Type*) [DivisionRing K] {V : Type*} [AddCommGroup V]
    [Module K V] [DecidableEq (AffineSubspace K V)] (P : Finset V) :
    determinedLines K P = P.offDiag.image fun xy ↦ line[K, xy.1, xy.2] := by
  ext ℓ
  classical
  simp [determinedLines]

/-- An affine subspace lies in `determinedLines K P` if and only if it is an affine line
containing at least two points of `P`. -/
@[simp, grind =]
theorem mem_determinedLines_iff (K : Type*) [DivisionRing K] {V : Type*} [AddCommGroup V]
    [Module K V] (P : Finset V) (ℓ : AffineSubspace K V) :
    ℓ ∈ determinedLines K P ↔ ℓ.IsLine ∧ 2 ≤ ℓ.pointCount P := by
  classical
  rw [determinedLines_def, Finset.mem_image, two_le_pointCount_iff]
  constructor
  · rintro ⟨⟨x, y⟩, hxy, rfl⟩
    rcases Finset.mem_offDiag.mp hxy with ⟨hx, hy, hne⟩
    exact ⟨isLine_affineSpan_pair hne, x, hx, y, hy, hne,
      left_mem_affineSpan_pair K x y, right_mem_affineSpan_pair K x y⟩
  · rintro ⟨hℓ, x, hx, y, hy, hne, hxℓ, hyℓ⟩
    exact ⟨(x, y), Finset.mem_offDiag.mpr ⟨hx, hy, hne⟩,
      hℓ.eq_affineSpan_pair hxℓ hyℓ hne⟩

/-- At most `P.card * (P.card - 1)` affine lines are determined by `P`. -/
theorem card_determinedLines_le (K : Type*) [DivisionRing K] {V : Type*} [AddCommGroup V]
    [Module K V] (P : Finset V) :
    (determinedLines K P).card ≤ P.card * (P.card - 1) := by
  classical
  rw [determinedLines_def]
  exact (Finset.card_image_le).trans_eq
    (by rw [Finset.offDiag_card, Nat.mul_sub_left_distrib, mul_one])

/-- Pair-counting identity over determined lines:
`∑ ℓ ∈ determinedLines K P, pointCount P ℓ * (pointCount P ℓ - 1) = P.card * (P.card - 1)`. -/
theorem sum_pointCount_mul_sub_one_determinedLines (K : Type*) [DivisionRing K] {V : Type*}
    [AddCommGroup V] [Module K V] (P : Finset V) :
    ∑ ℓ ∈ determinedLines K P, ℓ.pointCount P * (ℓ.pointCount P - 1) =
      P.card * (P.card - 1) := by
  classical
  have hmaps : ∀ xy ∈ P.offDiag, line[K, xy.1, xy.2] ∈ determinedLines K P := by
    intro xy hxy
    rw [determinedLines_def]
    exact Finset.mem_image.mpr ⟨xy, hxy, rfl⟩
  have hfib : ∀ ℓ ∈ determinedLines K P,
      (P.offDiag.filter fun xy ↦ line[K, xy.1, xy.2] = ℓ).card =
        ℓ.pointCount P * (ℓ.pointCount P - 1) := by
    intro ℓ hℓ
    have hline : ℓ.IsLine := ((mem_determinedLines_iff K P ℓ).mp hℓ).1
    rw [pointCount_def, Nat.mul_sub_left_distrib, mul_one, ← Finset.offDiag_card]
    refine congrArg Finset.card (Finset.ext fun ⟨x, y⟩ ↦ ?_)
    simp only [Finset.mem_filter, Finset.mem_offDiag]
    constructor
    · rintro ⟨⟨hx, hy, hne⟩, rfl⟩
      exact ⟨⟨hx, left_mem_affineSpan_pair K x y⟩,
        ⟨hy, right_mem_affineSpan_pair K x y⟩, hne⟩
    · rintro ⟨⟨hx, hxℓ⟩, ⟨hy, hyℓ⟩, hne⟩
      exact ⟨⟨hx, hy, hne⟩, hline.eq_affineSpan_pair hxℓ hyℓ hne⟩
  rw [Nat.mul_sub_left_distrib, mul_one, ← Finset.offDiag_card P,
    Finset.card_eq_sum_card_fiberwise hmaps]
  exact Finset.sum_congr rfl fun ℓ hℓ ↦ (hfib ℓ hℓ).symm

/-- Set of `k`-rich affine lines for a finite point set `P`. -/
def richLines (K : Type*) [DivisionRing K] {V : Type*} [AddCommGroup V] [Module K V]
    (P : Finset V) (k : ℕ) : Set (AffineSubspace K V) :=
  {ℓ | ℓ.IsLine ∧ k ≤ ℓ.pointCount P}

/-- Set of exact `k`-rich affine lines for a finite point set `P`. -/
def exactRichLines (K : Type*) [DivisionRing K] {V : Type*} [AddCommGroup V] [Module K V]
    (P : Finset V) (k : ℕ) : Set (AffineSubspace K V) :=
  {ℓ | ℓ.IsLine ∧ ℓ.pointCount P = k}

/-- Finset of `k`-rich determined affine lines for `P`. -/
noncomputable def richLinesFinset (K : Type*) [DivisionRing K] {V : Type*}
    [AddCommGroup V] [Module K V] (P : Finset V) (k : ℕ) :
    Finset (AffineSubspace K V) := by
  classical exact (determinedLines K P).filter fun ℓ ↦ k ≤ ℓ.pointCount P

/-- Finset of exact `k`-rich determined affine lines for `P`. -/
noncomputable def exactRichLinesFinset (K : Type*) [DivisionRing K] {V : Type*}
    [AddCommGroup V] [Module K V] (P : Finset V) (k : ℕ) :
    Finset (AffineSubspace K V) := by
  classical exact (determinedLines K P).filter fun ℓ ↦ ℓ.pointCount P = k

/-- Defining formula for `AffineSubspace.richLinesFinset`. -/
theorem richLinesFinset_def (K : Type*) [DivisionRing K] {V : Type*} [AddCommGroup V]
    [Module K V] (P : Finset V) (k : ℕ) :
    richLinesFinset K P k = (determinedLines K P).filter fun ℓ ↦ k ≤ ℓ.pointCount P := by
  unfold richLinesFinset
  rfl

/-- Defining formula for `AffineSubspace.exactRichLinesFinset`. -/
theorem exactRichLinesFinset_def (K : Type*) [DivisionRing K] {V : Type*} [AddCommGroup V]
    [Module K V] (P : Finset V) (k : ℕ) :
    exactRichLinesFinset K P k =
      (determinedLines K P).filter fun ℓ ↦ ℓ.pointCount P = k := by
  unfold exactRichLinesFinset
  rfl

/-- Membership characterization for `AffineSubspace.richLines`. -/
@[simp, grind =]
theorem mem_richLines_iff (K : Type*) [DivisionRing K] {V : Type*} [AddCommGroup V]
    [Module K V] (P : Finset V) (k : ℕ) (ℓ : AffineSubspace K V) :
    ℓ ∈ richLines K P k ↔ ℓ.IsLine ∧ k ≤ ℓ.pointCount P := Iff.rfl

/-- Membership characterization for `AffineSubspace.exactRichLines`. -/
@[simp, grind =]
theorem mem_exactRichLines_iff (K : Type*) [DivisionRing K] {V : Type*} [AddCommGroup V]
    [Module K V] (P : Finset V) (k : ℕ) (ℓ : AffineSubspace K V) :
    ℓ ∈ exactRichLines K P k ↔ ℓ.IsLine ∧ ℓ.pointCount P = k := Iff.rfl

/-- Membership characterization for `AffineSubspace.richLinesFinset`. -/
@[simp, grind =]
theorem mem_richLinesFinset_iff (K : Type*) [DivisionRing K] {V : Type*} [AddCommGroup V]
    [Module K V] (P : Finset V) (k : ℕ) (ℓ : AffineSubspace K V) :
    ℓ ∈ richLinesFinset K P k ↔ ℓ.IsLine ∧ 2 ≤ ℓ.pointCount P ∧ k ≤ ℓ.pointCount P := by
  classical
  rw [richLinesFinset_def, Finset.mem_filter, mem_determinedLines_iff, and_assoc]

/-- Membership characterization for `AffineSubspace.exactRichLinesFinset`. -/
@[simp, grind =]
theorem mem_exactRichLinesFinset_iff (K : Type*) [DivisionRing K] {V : Type*}
    [AddCommGroup V] [Module K V] (P : Finset V) (k : ℕ) (ℓ : AffineSubspace K V) :
    ℓ ∈ exactRichLinesFinset K P k ↔
      ℓ.IsLine ∧ 2 ≤ ℓ.pointCount P ∧ ℓ.pointCount P = k := by
  classical
  rw [exactRichLinesFinset_def, Finset.mem_filter, mem_determinedLines_iff, and_assoc]

/-- For `k ≥ 2`, `richLinesFinset K P k` coerces to `richLines K P k`. -/
theorem coe_richLinesFinset_eq_richLines (K : Type*) [DivisionRing K] {V : Type*}
    [AddCommGroup V] [Module K V] (P : Finset V) {k : ℕ} (hk : 2 ≤ k) :
    (richLinesFinset K P k : Set (AffineSubspace K V)) = richLines K P k := by
  ext ℓ
  simp only [Finset.mem_coe, mem_richLinesFinset_iff, mem_richLines_iff]
  exact ⟨fun h ↦ ⟨h.1, h.2.2⟩, fun h ↦ ⟨h.1, hk.trans h.2, h.2⟩⟩

/-- For `k ≥ 2`, the set of `k`-rich affine lines is finite. -/
theorem finite_richLines_of_two_le (K : Type*) [DivisionRing K] {V : Type*}
    [AddCommGroup V] [Module K V] (P : Finset V) {k : ℕ} (hk : 2 ≤ k) :
    (richLines K P k).Finite := by
  rw [← coe_richLinesFinset_eq_richLines K P hk]
  exact (richLinesFinset K P k).finite_toSet

/-- For `k ≥ 2`, `(richLines K P k).ncard = (richLinesFinset K P k).card`. -/
theorem ncard_richLines_eq_card_richLinesFinset (K : Type*) [DivisionRing K] {V : Type*}
    [AddCommGroup V] [Module K V] (P : Finset V) {k : ℕ} (hk : 2 ≤ k) :
    (richLines K P k).ncard = (richLinesFinset K P k).card := by
  rw [← coe_richLinesFinset_eq_richLines K P hk, Set.ncard_coe_finset]

/-- For `k ≥ 2`, `exactRichLinesFinset K P k` coerces to `exactRichLines K P k`. -/
theorem coe_exactRichLinesFinset_eq_exactRichLines (K : Type*) [DivisionRing K] {V : Type*}
    [AddCommGroup V] [Module K V] (P : Finset V) {k : ℕ} (hk : 2 ≤ k) :
    (exactRichLinesFinset K P k : Set (AffineSubspace K V)) = exactRichLines K P k := by
  ext ℓ
  simp only [Finset.mem_coe, mem_exactRichLinesFinset_iff, mem_exactRichLines_iff]
  exact ⟨fun h ↦ ⟨h.1, h.2.2⟩, fun h ↦ ⟨h.1, h.2 ▸ hk, h.2⟩⟩

/-- For `k ≥ 2`, the set of exact `k`-rich affine lines is finite. -/
theorem finite_exactRichLines_of_two_le (K : Type*) [DivisionRing K] {V : Type*}
    [AddCommGroup V] [Module K V] (P : Finset V) {k : ℕ} (hk : 2 ≤ k) :
    (exactRichLines K P k).Finite := by
  rw [← coe_exactRichLinesFinset_eq_exactRichLines K P hk]
  exact (exactRichLinesFinset K P k).finite_toSet

/-- For `k ≥ 2`, `(exactRichLines K P k).ncard = (exactRichLinesFinset K P k).card`. -/
theorem ncard_exactRichLines_eq_card_exactRichLinesFinset (K : Type*) [DivisionRing K]
    {V : Type*} [AddCommGroup V] [Module K V] (P : Finset V) {k : ℕ} (hk : 2 ≤ k) :
    (exactRichLines K P k).ncard = (exactRichLinesFinset K P k).card := by
  rw [← coe_exactRichLinesFinset_eq_exactRichLines K P hk, Set.ncard_coe_finset]

/-- `richLinesFinset` is antitone in the threshold `k`. -/
theorem richLinesFinset_subset_of_le (K : Type*) [DivisionRing K] {V : Type*}
    [AddCommGroup V] [Module K V] (P : Finset V) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    richLinesFinset K P k₂ ⊆ richLinesFinset K P k₁ := by
  intro ℓ hℓ
  simp only [mem_richLinesFinset_iff] at hℓ ⊢
  exact ⟨hℓ.1, hℓ.2.1, hk.trans hℓ.2.2⟩

/-- For all `k`, `(exactRichLinesFinset K P k).card` equals
`(richLinesFinset K P k).card - (richLinesFinset K P (k + 1)).card`. -/
theorem card_exactRichLinesFinset_eq_sub (K : Type*) [DivisionRing K] {V : Type*}
    [AddCommGroup V] [Module K V] (P : Finset V) (k : ℕ) :
    (exactRichLinesFinset K P k).card =
      (richLinesFinset K P k).card - (richLinesFinset K P (k + 1)).card := by
  classical
  have hsdiff :
      exactRichLinesFinset K P k =
        richLinesFinset K P k \ richLinesFinset K P (k + 1) := by
    ext ℓ
    simp only [Finset.mem_sdiff, mem_exactRichLinesFinset_iff, mem_richLinesFinset_iff]
    constructor
    · rintro ⟨h1, h2, rfl⟩
      exact ⟨⟨h1, h2, le_rfl⟩, fun h ↦ by omega⟩
    · rintro ⟨⟨h1, h2, hle⟩, hnot⟩
      refine ⟨h1, h2, ?_⟩
      by_contra hne
      exact hnot ⟨h1, h2, by omega⟩
  rw [hsdiff, Finset.card_sdiff_of_subset
    (richLinesFinset_subset_of_le K P (Nat.le_succ k))]

/-- Abel summation upper bound for exact `k`-rich line second moments on `Finset.Icc A B`. -/
theorem sum_sq_card_exactRichLinesFinset_le (K : Type*) [DivisionRing K] {V : Type*}
    [AddCommGroup V] [Module K V] (P : Finset V) {A B : ℕ} (hAB : A ≤ B) :
    ∑ k ∈ Finset.Icc A B, (k : ℝ) ^ 2 * ((exactRichLinesFinset K P k).card : ℝ) ≤
      (A : ℝ) ^ 2 * ((richLinesFinset K P A).card : ℝ) +
        ∑ k ∈ Finset.Icc (A + 1) B, 2 * (k : ℝ) * ((richLinesFinset K P k).card : ℝ) := by
  have hexact : ∀ B : ℕ, A ≤ B →
      ∑ k ∈ Finset.Icc A B, (k : ℝ) ^ 2 * ((exactRichLinesFinset K P k).card : ℝ) =
        (A : ℝ) ^ 2 * ((richLinesFinset K P A).card : ℝ) -
          (B : ℝ) ^ 2 * ((richLinesFinset K P (B + 1)).card : ℝ) +
          ∑ k ∈ Finset.Icc (A + 1) B, (2 * (k : ℝ) - 1) * ((richLinesFinset K P k).card : ℝ) := by
    refine Nat.le_induction ?_ ?_
    · rw [Finset.Icc_self, Finset.sum_singleton, Finset.Icc_eq_empty_of_lt (Nat.lt_succ_self A),
        Finset.sum_empty, add_zero, card_exactRichLinesFinset_eq_sub,
        Nat.cast_sub (Finset.card_le_card (richLinesFinset_subset_of_le K P (Nat.le_succ A)))]
      ring
    · intro b hab ih
      rw [Finset.sum_Icc_succ_top (by omega : A ≤ b + 1), ih,
        Finset.sum_Icc_succ_top (Nat.succ_le_succ hab),
        card_exactRichLinesFinset_eq_sub K P (b + 1),
        Nat.cast_sub (Finset.card_le_card (richLinesFinset_subset_of_le K P (Nat.le_succ _)))]
      push_cast
      ring
  have hsum :
      ∑ k ∈ Finset.Icc (A + 1) B, (2 * (k : ℝ) - 1) * ((richLinesFinset K P k).card : ℝ) ≤
        ∑ k ∈ Finset.Icc (A + 1) B, 2 * (k : ℝ) * ((richLinesFinset K P k).card : ℝ) := by
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have hk : (0 : ℝ) ≤ ((richLinesFinset K P k).card : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hdrop : (0 : ℝ) ≤ (B : ℝ) ^ 2 * ((richLinesFinset K P (B + 1)).card : ℝ) := by
    positivity
  linarith [hexact B hAB]

/-- Discrete radial projection of a finite point set `P` from center `y`: the finite pencil of
affine lines joining `y` to points of `P \ {y}`. -/
noncomputable def radialProjFinset (K : Type*) [DivisionRing K] {V : Type*} [AddCommGroup V]
    [Module K V] (y : V) (P : Finset V) : Finset (AffineSubspace K V) := by
  classical exact (P.erase y).image fun x ↦ line[K, y, x]

/-- Defining formula for `AffineSubspace.radialProjFinset`. -/
theorem radialProjFinset_def (K : Type*) [DivisionRing K] {V : Type*} [AddCommGroup V]
    [Module K V] [DecidableEq V] [DecidableEq (AffineSubspace K V)] (y : V) (P : Finset V) :
    radialProjFinset K y P = (P.erase y).image fun x ↦ line[K, y, x] := by
  ext ℓ
  classical
  simp [radialProjFinset]

/-- Membership characterization for `AffineSubspace.radialProjFinset`. -/
@[simp, grind =]
theorem mem_radialProjFinset_iff (K : Type*) [DivisionRing K] {V : Type*} [AddCommGroup V]
    [Module K V] (y : V) (P : Finset V) (ℓ : AffineSubspace K V) :
    ℓ ∈ radialProjFinset K y P ↔ ℓ.IsLine ∧ y ∈ ℓ ∧ ∃ x ∈ P, x ≠ y ∧ x ∈ ℓ := by
  classical
  rw [radialProjFinset_def, Finset.mem_image]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [Finset.mem_erase] at hx
    exact ⟨isLine_affineSpan_pair hx.1.symm, left_mem_affineSpan_pair K y x,
      x, hx.2, hx.1, right_mem_affineSpan_pair K y x⟩
  · rintro ⟨hℓ, hy, x, hx, hxy, hxℓ⟩
    exact ⟨x, Finset.mem_erase.mpr ⟨hxy, hx⟩, hℓ.eq_affineSpan_pair hy hxℓ hxy.symm⟩

/-- Coercing `AffineSubspace.radialProjFinset K y P` to a set yields
`PaperLib.AffineSubspace.radialProj K y (P : Set V)`. -/
theorem coe_radialProjFinset (K : Type*) [DivisionRing K] {V : Type*} [AddCommGroup V]
    [Module K V] (y : V) (P : Finset V) :
    (radialProjFinset K y P : Set (AffineSubspace K V)) =
      PaperLib.AffineSubspace.radialProj K y (P : Set V) := by
  ext ℓ
  rw [Finset.mem_coe, mem_radialProjFinset_iff, PaperLib.AffineSubspace.mem_radialProj_iff]
  constructor
  · rintro ⟨hℓ, hy, x, hxP, hxy, hxℓ⟩
    exact ⟨x, hxP, hxy, hℓ.eq_affineSpan_pair hy hxℓ hxy.symm⟩
  · rintro ⟨x, hxP, hxy, rfl⟩
    exact ⟨isLine_affineSpan_pair hxy.symm, left_mem_affineSpan_pair K y x,
      x, hxP, hxy, right_mem_affineSpan_pair K y x⟩

/-- `radialProjFinset K y` is monotone in `P`. -/
theorem radialProjFinset_mono (K : Type*) [DivisionRing K] {V : Type*} [AddCommGroup V]
    [Module K V] (y : V) {P₁ P₂ : Finset V} (h : P₁ ⊆ P₂) :
    radialProjFinset K y P₁ ⊆ radialProjFinset K y P₂ := by
  classical
  rw [radialProjFinset_def, radialProjFinset_def]
  exact Finset.image_subset_image (Finset.erase_subset_erase y h)

/-- Radial projection of the empty point set is empty. -/
@[simp, grind =]
theorem radialProjFinset_empty (K : Type*) [DivisionRing K] {V : Type*} [AddCommGroup V]
    [Module K V] (y : V) : radialProjFinset K y (∅ : Finset V) = ∅ := by
  classical
  simp [radialProjFinset_def]

/-- Radial projection of `{y}` from `y` is empty. -/
@[simp, grind =]
theorem radialProjFinset_singleton_self (K : Type*) [DivisionRing K] {V : Type*}
    [AddCommGroup V] [Module K V] (y : V) : radialProjFinset K y ({y} : Finset V) = ∅ := by
  classical
  simp [radialProjFinset_def]

/-- The radial projection lines from `y` partition `P.erase y`. -/
theorem sum_pointCount_erase_radialProjFinset (K : Type*) [DivisionRing K] {V : Type*}
    [AddCommGroup V] [Module K V] [DecidableEq V] (y : V) (P : Finset V) :
    ∑ ℓ ∈ radialProjFinset K y P, ℓ.pointCount (P.erase y) = (P.erase y).card := by
  classical
  have hmaps : ∀ x ∈ P.erase y, line[K, y, x] ∈ radialProjFinset K y P := fun x hx ↦ by
    rw [radialProjFinset_def]
    exact Finset.mem_image.mpr ⟨x, hx, rfl⟩
  have hfib : ∀ ℓ ∈ radialProjFinset K y P,
      ((P.erase y).filter fun x ↦ line[K, y, x] = ℓ).card = ℓ.pointCount (P.erase y) := by
    intro ℓ hℓ
    obtain ⟨hℓ_line, hyℓ, _⟩ := (mem_radialProjFinset_iff K y P ℓ).mp hℓ
    rw [pointCount_def]
    refine congrArg Finset.card (Finset.ext fun x ↦ ?_)
    simp only [Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro ⟨⟨hxy, hxP⟩, rfl⟩
      exact ⟨⟨hxy, hxP⟩, right_mem_affineSpan_pair K y x⟩
    · rintro ⟨⟨hxy, hxP⟩, hxℓ⟩
      exact ⟨⟨hxy, hxP⟩, hℓ_line.eq_affineSpan_pair hyℓ hxℓ hxy.symm⟩
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  exact Finset.sum_congr rfl fun ℓ hℓ ↦ (hfib ℓ hℓ).symm

end DeterminedAndRadial

section EraseCount

variable {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]

/-- For any affine subspace `ℓ` containing `y`, erasing `y` from `P` reduces `pointCount` by
`1` when `y ∈ P` and leaves it unchanged otherwise. -/
theorem pointCount_erase_eq_sub_ite [DecidableEq V] {y : V} {ℓ : AffineSubspace K V} (hy : y ∈ ℓ)
    (P : Finset V) [DecidablePred (· ∈ P)] :
    ℓ.pointCount (P.erase y) = ℓ.pointCount P - (if y ∈ P then 1 else 0) := by
  classical
  rw [pointCount_def, pointCount_def]
  have hfilt : (P.erase y).filter (· ∈ ℓ) = (P.filter (· ∈ ℓ)).erase y := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_erase]
    tauto
  rw [hfilt]
  split_ifs with hyP
  · rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hyP, hy⟩)]
  · rw [Finset.erase_eq_self.mpr (by simp [hyP]), Nat.sub_zero]

end EraseCount

/-! ### 3. Universal Cauchy–Schwarz Incidence Bounds -/

section CauchySchwarz

variable {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]

/-- For any finite family `L` of affine lines,
`∑ ℓ ∈ L, pointCount P ℓ * (pointCount P ℓ - 1) ≤ P.card * (P.card - 1)`. -/
theorem sum_pointCount_mul_sub_one_le (P : Finset V) {L : Finset (AffineSubspace K V)}
    (hL : ∀ ℓ ∈ L, ℓ.IsLine) :
    ∑ ℓ ∈ L, ℓ.pointCount P * (ℓ.pointCount P - 1) ≤ P.card * (P.card - 1) := by
  classical
  let L₂ : Finset (AffineSubspace K V) := L.filter fun ℓ ↦ 2 ≤ ℓ.pointCount P
  have hL₂_sub : L₂ ⊆ determinedLines K P := by
    intro ℓ hℓ
    simp only [L₂, Finset.mem_filter] at hℓ
    exact (mem_determinedLines_iff K P ℓ).mpr ⟨hL ℓ hℓ.1, hℓ.2⟩
  have hsplit : ∑ ℓ ∈ L, ℓ.pointCount P * (ℓ.pointCount P - 1) =
      ∑ ℓ ∈ L₂, ℓ.pointCount P * (ℓ.pointCount P - 1) := by
    rw [← Finset.sum_filter_add_sum_filter_not L (fun ℓ ↦ 2 ≤ ℓ.pointCount P)]
    have hzero : ∑ ℓ ∈ L.filter (fun ℓ ↦ ¬ 2 ≤ ℓ.pointCount P),
        ℓ.pointCount P * (ℓ.pointCount P - 1) = 0 := by
      refine Finset.sum_eq_zero fun ℓ hℓ ↦ ?_
      have hlt : ℓ.pointCount P ≤ 1 := by
        have := (Finset.mem_filter.mp hℓ).2
        omega
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hlt with h0 | h0 <;> simp [h0]
    rw [hzero, add_zero]
  rw [hsplit]
  calc ∑ ℓ ∈ L₂, ℓ.pointCount P * (ℓ.pointCount P - 1)
      ≤ ∑ ℓ ∈ determinedLines K P, ℓ.pointCount P * (ℓ.pointCount P - 1) :=
        Finset.sum_le_sum_of_subset hL₂_sub
    _ = P.card * (P.card - 1) := sum_pointCount_mul_sub_one_determinedLines K P

/-- Helper: Cauchy–Schwarz bound for natural-valued counts with quadratic pair sum bound. -/
private theorem sum_le_card_add_sqrt_of_pair_bound {α : Type*} (S : Finset α) (f : α → ℕ)
    {B : ℕ} (hB : ∑ i ∈ S, f i * (f i - 1) ≤ B) :
    (∑ i ∈ S, (f i : ℝ)) ≤ (S.card : ℝ) + Real.sqrt ((S.card : ℝ) * (B : ℝ)) := by
  let g : α → ℝ := fun i ↦ if f i = 0 then 0 else (f i : ℝ) - 1
  have hfg : ∀ i ∈ S, (f i : ℝ) - 1 ≤ g i := by
    intro i _
    dsimp [g]
    split_ifs with h0
    · simp [h0]
    · exact le_rfl
  have hgsq : ∀ i ∈ S, g i ^ 2 ≤ ((f i * (f i - 1) : ℕ) : ℝ) := by
    intro i _
    dsimp [g]
    split_ifs with h0
    · simp [h0]
    · have hf1 : 1 ≤ f i := Nat.pos_of_ne_zero h0
      rw [Nat.cast_mul, Nat.cast_sub hf1, Nat.cast_one]
      have h1 : (1 : ℝ) ≤ (f i : ℝ) := by exact_mod_cast hf1
      nlinarith
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq S (fun _ ↦ (1 : ℝ)) g
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
  have hsum_sq : ∑ i ∈ S, g i ^ 2 ≤ (B : ℝ) := by
    calc ∑ i ∈ S, g i ^ 2
        ≤ ∑ i ∈ S, ((f i * (f i - 1) : ℕ) : ℝ) := Finset.sum_le_sum hgsq
      _ ≤ (B : ℝ) := by exact_mod_cast hB
  have hsq : (∑ i ∈ S, g i) ^ 2 ≤ (S.card : ℝ) * (B : ℝ) :=
    hcs.trans (mul_le_mul_of_nonneg_left hsum_sq (Nat.cast_nonneg _))
  have hlin : ∑ i ∈ S, ((f i : ℝ) - 1) ≤ ∑ i ∈ S, g i :=
    Finset.sum_le_sum hfg
  have hsqrt : ∑ i ∈ S, g i ≤ Real.sqrt ((S.card : ℝ) * (B : ℝ)) :=
    Real.le_sqrt_of_sq_le hsq
  have hsub : ∑ i ∈ S, ((f i : ℝ) - 1) = (∑ i ∈ S, (f i : ℝ)) - (S.card : ℝ) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
  linarith

/-- Universal primal Cauchy–Schwarz incidence bound:
`incidences P L ≤ L.card + √(L.card * P.card * (P.card - 1))`. -/
theorem incidences_le_card_lines_add_sqrt (P : Finset V) {L : Finset (AffineSubspace K V)}
    (hL : ∀ ℓ ∈ L, ℓ.IsLine) :
    (incidences P L : ℝ) ≤
      (L.card : ℝ) + Real.sqrt ((L.card : ℝ) * (P.card : ℝ) * ((P.card - 1 : ℕ) : ℝ)) := by
  have h := sum_le_card_add_sqrt_of_pair_bound L (fun ℓ ↦ ℓ.pointCount P)
    (sum_pointCount_mul_sub_one_le P hL)
  rw [incidences_def]
  push_cast at h ⊢
  rwa [mul_assoc]

/-- Universal primal Cauchy–Schwarz incidence bound:
`incidences P L ≤ L.card + P.card * √L.card`. -/
theorem incidences_le_card_lines_add_mul_sqrt (P : Finset V)
    {L : Finset (AffineSubspace K V)} (hL : ∀ ℓ ∈ L, ℓ.IsLine) :
    (incidences P L : ℝ) ≤ (L.card : ℝ) + (P.card : ℝ) * Real.sqrt (L.card : ℝ) := by
  have h1 := incidences_le_card_lines_add_sqrt P hL
  have hpred : ((P.card - 1 : ℕ) : ℝ) ≤ (P.card : ℝ) := by exact_mod_cast Nat.sub_le P.card 1
  have h2 : (L.card : ℝ) * (P.card : ℝ) * ((P.card - 1 : ℕ) : ℝ) ≤
      (P.card : ℝ) ^ 2 * (L.card : ℝ) := by
    nlinarith [show (0 : ℝ) ≤ (L.card : ℝ) * (P.card : ℝ) by positivity]
  calc (incidences P L : ℝ)
      ≤ (L.card : ℝ) + Real.sqrt ((L.card : ℝ) * (P.card : ℝ) * ((P.card - 1 : ℕ) : ℝ)) := h1
    _ ≤ (L.card : ℝ) + Real.sqrt ((P.card : ℝ) ^ 2 * (L.card : ℝ)) :=
        add_le_add le_rfl (Real.sqrt_le_sqrt h2)
    _ = (L.card : ℝ) + (P.card : ℝ) * Real.sqrt (L.card : ℝ) := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Nat.cast_nonneg _)]

/-- Universal dual Cauchy–Schwarz incidence bound:
`incidences P L ≤ P.card + √(P.card * L.card * (L.card - 1))`. -/
theorem incidences_le_card_points_add_sqrt (P : Finset V) {L : Finset (AffineSubspace K V)}
    (hL : ∀ ℓ ∈ L, ℓ.IsLine) :
    (incidences P L : ℝ) ≤
      (P.card : ℝ) + Real.sqrt ((P.card : ℝ) * (L.card : ℝ) * ((L.card - 1 : ℕ) : ℝ)) := by
  classical
  let deg : V → ℕ := fun p ↦ (L.filter (p ∈ ·)).card
  have hmaps : ∀ ℓ₁₂ ∈ L.offDiag,
      ((P.filter fun p ↦ p ∈ ℓ₁₂.1 ∧ p ∈ ℓ₁₂.2)).card ≤ 1 := by
    intro ⟨ℓ₁, ℓ₂⟩ hℓ₁₂
    rcases Finset.mem_offDiag.mp hℓ₁₂ with ⟨h1, h2, hne⟩
    rw [Finset.card_le_one]
    intro x hx y hy
    simp only [Finset.mem_filter] at hx hy
    exact subsingleton_inter_of_isLine_ne (hL ℓ₁ h1) (hL ℓ₂ h2) hne
      ⟨hx.2.1, hx.2.2⟩ ⟨hy.2.1, hy.2.2⟩
  have hpair_eq : ∑ p ∈ P, deg p * (deg p - 1) =
      ∑ ℓ₁₂ ∈ L.offDiag, (P.filter fun p ↦ p ∈ ℓ₁₂.1 ∧ p ∈ ℓ₁₂.2).card := by
    have lhs_eq : ∑ p ∈ P, deg p * (deg p - 1) =
        ∑ p ∈ P, ((L.filter (p ∈ ·)).offDiag).card := by
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [Finset.offDiag_card, Nat.mul_sub_left_distrib, mul_one]
    rw [lhs_eq]
    trans ((P ×ˢ L.offDiag).filter fun x ↦ x.1 ∈ x.2.1 ∧ x.1 ∈ x.2.2).card
    · have hfib := Finset.card_eq_sum_card_fiberwise (f := Prod.fst)
        (s := (P ×ˢ L.offDiag).filter fun x ↦ x.1 ∈ x.2.1 ∧ x.1 ∈ x.2.2) (t := P)
        (fun ⟨_, _⟩ h ↦ (Finset.mem_product.mp (Finset.mem_filter.mp h).1).1)
      rw [hfib]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      refine Finset.card_bij (fun xy _ ↦ (p, xy)) ?_ ?_ ?_
      · rintro ⟨ℓ₁, ℓ₂⟩ h
        simp only [Finset.mem_offDiag, Finset.mem_filter] at h
        rcases h with ⟨⟨hL1, hp1⟩, ⟨hL2, hp2⟩, hne⟩
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr
            ⟨Finset.mem_product.mpr ⟨hp, Finset.mem_offDiag.mpr ⟨hL1, hL2, hne⟩⟩, hp1, hp2⟩, rfl⟩
      · rintro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ h
        exact (Prod.ext_iff.mp h).2
      · rintro ⟨p', ⟨ℓ₁, ℓ₂⟩⟩ h
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_offDiag] at h
        rcases h with ⟨⟨⟨hp', hL1, hL2, hne⟩, hp1, hp2⟩, rfl⟩
        exact ⟨(ℓ₁, ℓ₂), Finset.mem_offDiag.mpr ⟨Finset.mem_filter.mpr ⟨hL1, hp1⟩,
          Finset.mem_filter.mpr ⟨hL2, hp2⟩, hne⟩, rfl⟩
    · have hfib := Finset.card_eq_sum_card_fiberwise (f := Prod.snd)
        (s := (P ×ˢ L.offDiag).filter fun x ↦ x.1 ∈ x.2.1 ∧ x.1 ∈ x.2.2) (t := L.offDiag)
        (fun ⟨_, _⟩ h ↦ (Finset.mem_product.mp (Finset.mem_filter.mp h).1).2)
      rw [hfib]
      refine Finset.sum_congr rfl fun ⟨ℓ₁, ℓ₂⟩ hℓ ↦ ?_
      refine Finset.card_bij (fun pxy _ ↦ pxy.1) ?_ ?_ ?_
      · rintro ⟨p, xy⟩ h
        simp only [Finset.mem_filter, Finset.mem_product] at h
        rcases h with ⟨⟨⟨hp, _⟩, hp1, hp2⟩, rfl⟩
        exact Finset.mem_filter.mpr ⟨hp, hp1, hp2⟩
      · rintro ⟨p₁, xy₁⟩ h₁ ⟨p₂, xy₂⟩ h₂ h
        simp only [Finset.mem_filter] at h₁ h₂
        exact Prod.ext h (h₁.2.trans h₂.2.symm)
      · intro p hp
        simp only [Finset.mem_filter] at hp
        exact ⟨(p, (ℓ₁, ℓ₂)), Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp.1, hℓ⟩, hp.2⟩, rfl⟩, rfl⟩
  have hsum_pair : ∑ p ∈ P, deg p * (deg p - 1) ≤ L.card * (L.card - 1) := by
    rw [hpair_eq]
    calc ∑ ℓ₁₂ ∈ L.offDiag, (P.filter fun p ↦ p ∈ ℓ₁₂.1 ∧ p ∈ ℓ₁₂.2).card
        ≤ ∑ _ ∈ L.offDiag, 1 := Finset.sum_le_sum hmaps
      _ = L.card * (L.card - 1) := by simp [Finset.offDiag_card, Nat.mul_sub_left_distrib]
  have h := sum_le_card_add_sqrt_of_pair_bound P deg hsum_pair
  rw [incidences_eq_sum_points P L]
  push_cast at h ⊢
  rwa [mul_assoc]

/-- Universal dual Cauchy–Schwarz incidence bound:
`incidences P L ≤ P.card + L.card * √P.card`. -/
theorem incidences_le_card_points_add_mul_sqrt (P : Finset V)
    {L : Finset (AffineSubspace K V)} (hL : ∀ ℓ ∈ L, ℓ.IsLine) :
    (incidences P L : ℝ) ≤ (P.card : ℝ) + (L.card : ℝ) * Real.sqrt (P.card : ℝ) := by
  have h1 := incidences_le_card_points_add_sqrt P hL
  have hpred : ((L.card - 1 : ℕ) : ℝ) ≤ (L.card : ℝ) := by exact_mod_cast Nat.sub_le L.card 1
  have h2 : (P.card : ℝ) * (L.card : ℝ) * ((L.card - 1 : ℕ) : ℝ) ≤
      (L.card : ℝ) ^ 2 * (P.card : ℝ) := by
    nlinarith [show (0 : ℝ) ≤ (P.card : ℝ) * (L.card : ℝ) by positivity]
  calc (incidences P L : ℝ)
      ≤ (P.card : ℝ) + Real.sqrt ((P.card : ℝ) * (L.card : ℝ) * ((L.card - 1 : ℕ) : ℝ)) := h1
    _ ≤ (P.card : ℝ) + Real.sqrt ((L.card : ℝ) ^ 2 * (P.card : ℝ)) :=
        add_le_add le_rfl (Real.sqrt_le_sqrt h2)
    _ = (P.card : ℝ) + (L.card : ℝ) * Real.sqrt (P.card : ℝ) := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Nat.cast_nonneg _)]

end CauchySchwarz

/-! ### 4. Finite-Space Line Enumeration, Murphy–Petridis Variance, and Vinh–Haemers Bound -/

section FiniteSpaceIncidence

variable {F V : Type*} [DivisionRing F] [AddCommGroup V] [Module F V]

section FiniteSpaceUniv

variable [Fintype F] [Fintype V]

/-- Every affine line in a finite vector space over `F` contains `Fintype.card F` points. -/
theorem pointCount_univ_of_isLine {ℓ : AffineSubspace F V} (hℓ : ℓ.IsLine) :
    ℓ.pointCount (Finset.univ : Finset V) = Fintype.card F := by
  classical
  have : Module.Finite F ℓ.direction := hℓ.finite_direction
  have hcard := AffineSubspace.card_eq_pow_finrank_direction (K := F) hℓ.nonempty
  rw [hℓ.finrank_direction, pow_one] at hcard
  rw [pointCount_def, ← hcard, Nat.card_eq_fintype_card]
  refine Finset.card_bij (fun x hx ↦ ⟨x, (Finset.mem_filter.mp hx).2⟩) ?_ ?_ ?_
  · intro x _; exact Finset.mem_univ _
  · intro x₁ _ x₂ _ h; exact congrArg Subtype.val h
  · rintro ⟨x, hx⟩ _; exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩, rfl⟩

end FiniteSpaceUniv

section FiniteSpaceCount

variable [Fintype F] [Finite V]

/-- The number of affine lines passing through any fixed point `x ∈ V` equals
`qBinom (Fintype.card F) (Module.finrank F V) 1`. -/
theorem card_linesThrough_eq_qBinom (x : V) :
    (linesThrough F x).card = qBinom (Fintype.card F) (Module.finrank F V) 1 := by
  cases nonempty_fintype V
  have : Module.Finite F V := Module.Finite.of_finite
  classical
  rw [← Submodule.card_finrank_eq (F := F) (V := V) 1]
  refine Finset.card_bij (fun ℓ _ ↦ ℓ.direction) ?_ ?_ ?_
  · intro ℓ hℓ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_linesThrough_iff,
      isLine_iff] at hℓ ⊢
    exact hℓ.1
  · intro ℓ₁ h₁ ℓ₂ h₂ hd
    simp only [mem_linesThrough_iff] at h₁ h₂
    exact AffineSubspace.ext_of_direction_eq hd ⟨x, h₁.2, h₂.2⟩
  · intro W hW
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hW ⊢
    refine ⟨AffineSubspace.mk' x W, ?_, direction_mk' x W⟩
    rw [mem_linesThrough_iff, isLine_iff]
    exact ⟨(LinearEquiv.ofEq _ _ (direction_mk' x W)).finrank_eq.trans hW, self_mem_mk' x W⟩

/-- Filtered `lines` formulation of `AffineSubspace.card_linesThrough_eq_qBinom`. -/
theorem card_lines_filter_mem (x : V)
    [DecidablePred (x ∈ · : AffineSubspace F V → Prop)] :
    ((lines F V).filter (x ∈ ·)).card = qBinom (Fintype.card F) (Module.finrank F V) 1 := by
  classical
  have hfilter : (lines F V).filter (x ∈ ·) = linesThrough F x := by
    rw [linesThrough_eq_filter_lines]
    ext ℓ
    simp
  rw [hfilter, card_linesThrough_eq_qBinom]

/-- Total number of affine lines in `V` as a real number for all dimensions `finrank F V ≥ 0`:
`((lines F V).card : ℝ) = |F| ^ (dim V - 1) * qBinom |F| (dim V) 1`. -/
theorem cast_card_lines :
    ((lines F V).card : ℝ) =
      (Fintype.card F : ℝ) ^ ((Module.finrank F V : ℤ) - 1) *
        (qBinom (Fintype.card F) (Module.finrank F V) 1 : ℝ) := by
  cases nonempty_fintype V
  classical
  rcases Nat.eq_zero_or_pos (Module.finrank F V) with h0 | hpos
  · have hempty : lines F V = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro ℓ hℓ
      rw [mem_lines_iff, isLine_iff] at hℓ
      have hle : Module.finrank F ℓ.direction ≤ Module.finrank F V := Submodule.finrank_le _
      omega
    rw [hempty, Finset.card_empty, Nat.cast_zero, h0, qBinom_one_right, Finset.range_zero,
      Finset.sum_empty, Nat.cast_zero, mul_zero]
  · have hdouble :
        (lines F V).card * Fintype.card F =
          Fintype.card V * qBinom (Fintype.card F) (Module.finrank F V) 1 := by
      let S := ((Finset.univ : Finset V) ×ˢ lines F V).filter fun pℓ ↦ pℓ.1 ∈ pℓ.2
      have h1 : S.card = (lines F V).card * Fintype.card F := by
        have hfib := Finset.card_eq_sum_card_fiberwise (f := Prod.snd) (s := S) (t := lines F V)
          (fun ⟨_, ℓ⟩ h ↦ (Finset.mem_product.mp (Finset.mem_filter.mp h).1).2)
        rw [hfib, ← smul_eq_mul, ← Finset.sum_const]
        refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
        rw [← pointCount_univ_of_isLine (mem_lines_iff.mp hℓ), pointCount_def]
        refine Finset.card_bij (fun pℓ _ ↦ pℓ.1) ?_ ?_ ?_
        · rintro ⟨x, ℓ'⟩ h
          simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at h
          rcases h with ⟨⟨_, hxℓ⟩, rfl⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, hxℓ⟩
        · rintro ⟨x₁, ℓ₁⟩ h₁ ⟨x₂, ℓ₂⟩ h₂ hx
          simp only [Finset.mem_filter] at h₁ h₂
          exact Prod.ext hx (h₁.2.trans h₂.2.symm)
        · intro x hx
          simp only [Finset.mem_filter] at hx
          exact ⟨(x, ℓ), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
            ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, hℓ⟩, hx.2⟩, rfl⟩, rfl⟩
      have h2 : S.card = Fintype.card V * qBinom (Fintype.card F) (Module.finrank F V) 1 := by
        have hfib := Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (s := S)
          (t := (Finset.univ : Finset V))
          (fun ⟨x, _⟩ _ ↦ Finset.mem_univ x)
        rw [hfib, ← Finset.card_univ, ← smul_eq_mul, ← Finset.sum_const]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [← card_lines_filter_mem (F := F) (V := V) x]
        refine Finset.card_bij (fun pℓ _ ↦ pℓ.2) ?_ ?_ ?_
        · rintro ⟨x', ℓ⟩ h
          simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at h
          rcases h with ⟨⟨hℓ, hxℓ⟩, rfl⟩
          exact Finset.mem_filter.mpr ⟨hℓ, hxℓ⟩
        · rintro ⟨x₁, ℓ₁⟩ h₁ ⟨x₂, ℓ₂⟩ h₂ hℓ
          simp only [Finset.mem_filter] at h₁ h₂
          exact Prod.ext (h₁.2.trans h₂.2.symm) hℓ
        · intro ℓ hℓ
          simp only [Finset.mem_filter] at hℓ
          exact ⟨(x, ℓ), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
            ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, hℓ.1⟩, hℓ.2⟩, rfl⟩, rfl⟩
      exact h1.symm.trans h2
    have hcardV : Fintype.card V = Fintype.card F ^ Module.finrank F V := by
      have : Module.Finite F V := Module.Finite.of_finite
      rw [← Nat.card_eq_fintype_card, Module.natCard_eq_pow_finrank (K := F),
        Nat.card_eq_fintype_card]
    have hqpos : (0 : ℝ) < Fintype.card F := Nat.cast_pos.mpr Fintype.card_pos
    have hpow : (Fintype.card F : ℝ) ^ (Module.finrank F V) =
        (Fintype.card F : ℝ) ^ ((Module.finrank F V : ℤ) - 1) * (Fintype.card F : ℝ) := by
      rw [← zpow_natCast, ← zpow_add_one₀ hqpos.ne', sub_add_cancel]
    have hqbc :
        ((qBinom (Fintype.card F) (Module.finrank F V) 1 : ℕ) : ℝ) =
          qBinom (Fintype.card F : ℝ) (Module.finrank F V) 1 :=
      RingHom.map_qBinom (Nat.castRingHom ℝ) (Fintype.card F) (Module.finrank F V) 1
    have hreal : ((lines F V).card : ℝ) * (Fintype.card F : ℝ) =
        (Fintype.card F : ℝ) ^ ((Module.finrank F V : ℤ) - 1) *
          (qBinom (Fintype.card F) (Module.finrank F V) 1 : ℝ) * (Fintype.card F : ℝ) := by
      have hcast : ((lines F V).card : ℝ) * (Fintype.card F : ℝ) =
          (Fintype.card V : ℝ) * (qBinom (Fintype.card F) (Module.finrank F V) 1 : ℝ) := by
        rw [← hqbc]
        simpa only [Nat.cast_mul] using congrArg (Nat.cast : ℕ → ℝ) hdouble
      rw [hcast, hcardV, Nat.cast_pow, hpow]
      ring
    exact mul_right_cancel₀ hqpos.ne' hreal

/-- Integral line count in positive dimension `1 ≤ finrank F V`:
`(lines F V).card = |F| ^ (dim V - 1) * qBinom |F| (dim V) 1`. -/
theorem card_lines_of_pos (hdim : 1 ≤ Module.finrank F V) :
    (lines F V).card =
      Fintype.card F ^ (Module.finrank F V - 1) *
        qBinom (Fintype.card F) (Module.finrank F V) 1 := by
  have hqbc :
      ((qBinom (Fintype.card F) (Module.finrank F V) 1 : ℕ) : ℝ) =
        qBinom (Fintype.card F : ℝ) (Module.finrank F V) 1 :=
    RingHom.map_qBinom (Nat.castRingHom ℝ) (Fintype.card F) (Module.finrank F V) 1
  apply Nat.cast_injective (R := ℝ)
  rw [cast_card_lines, Nat.cast_mul, Nat.cast_pow, ← zpow_natCast, Nat.cast_sub hdim,
    Nat.cast_one, hqbc]

/-- In a `2`-dimensional vector space over a finite division ring of order `q`, the total
number of affine lines is `q * (q + 1)`. -/
theorem card_lines_of_finrank_two (hdim : Module.finrank F V = 2) :
    (lines F V).card = Fintype.card F * (Fintype.card F + 1) := by
  rw [card_lines_of_pos (by omega), hdim, show 2 - 1 = 1 from rfl, pow_one,
    qBinom_one_right, Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one, add_comm]

/-- First moment of point counts over all affine lines in `V`:
`∑ ℓ ∈ lines F V, ℓ.pointCount E = qBinom |F| (dim V) 1 * E.card`. -/
theorem sum_pointCount_lines (E : Finset V) :
    ∑ ℓ ∈ lines F V, ℓ.pointCount E =
      qBinom (Fintype.card F) (Module.finrank F V) 1 * E.card := by
  classical
  change incidences E (lines F V) = _
  rw [incidences_eq_sum_points E (lines F V)]
  trans ∑ _x ∈ E, qBinom (Fintype.card F) (Module.finrank F V) 1
  · exact Finset.sum_congr rfl fun x _ ↦ card_lines_filter_mem x
  · rw [Finset.sum_const, smul_eq_mul, mul_comm]

/-- **Murphy–Petridis second-moment identity**:
`∑ ℓ ∈ lines F V, (ℓ.pointCount E) ^ 2 = qBinom |F| (dim V) 1 * E.card + E.card * (E.card - 1)`. -/
theorem sum_pointCount_sq_lines (E : Finset V) :
    ∑ ℓ ∈ lines F V, ℓ.pointCount E ^ 2 =
      qBinom (Fintype.card F) (Module.finrank F V) 1 * E.card +
        E.card * (E.card - 1) := by
  classical
  have hsq : ∀ n : ℕ, n ^ 2 = n + n * (n - 1) := fun n ↦ by
    cases n with
    | zero => simp
    | succ k => simp; ring
  simp_rw [hsq, Finset.sum_add_distrib, sum_pointCount_lines]
  congr 1
  have hsub : determinedLines F E ⊆ lines F V := fun ℓ hℓ ↦
    mem_lines_iff.mpr ((mem_determinedLines_iff F E ℓ).mp hℓ).1
  rw [← Finset.sum_filter_add_sum_filter_not (lines F V) (· ∈ determinedLines F E)]
  have hzero : ∑ ℓ ∈ (lines F V).filter (· ∉ determinedLines F E),
      ℓ.pointCount E * (ℓ.pointCount E - 1) = 0 := by
    refine Finset.sum_eq_zero fun ℓ hℓ ↦ ?_
    simp only [Finset.mem_filter, mem_lines_iff, mem_determinedLines_iff, not_and] at hℓ
    have hlt : ℓ.pointCount E ≤ 1 := Nat.lt_succ_iff.mp (lt_of_not_ge (hℓ.2 hℓ.1))
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hlt with h0 | h0 <;> simp [h0]
  have hfilt : (lines F V).filter (· ∈ determinedLines F E) = determinedLines F E := by
    ext ℓ
    simp only [Finset.mem_filter]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨hsub h, h⟩⟩
  rw [hfilt, hzero, add_zero, sum_pointCount_mul_sub_one_determinedLines]

/-- Exact expansion of the variance of line multiplicities around `E.card * |F| ^ (1 - dim V)`. -/
private theorem sum_pointCount_sub_mean_sq_eq (E : Finset V) :
    ∑ ℓ ∈ lines F V,
        ((ℓ.pointCount E : ℝ) -
          (E.card : ℝ) * (Fintype.card F : ℝ) ^ (1 - (Module.finrank F V : ℤ))) ^ 2 =
      (qBinom (Fintype.card F) (Module.finrank F V) 1 : ℝ) * (E.card : ℝ) - (E.card : ℝ) +
        (E.card : ℝ) ^ 2 *
          (1 - (Fintype.card F : ℝ) ^ (1 - (Module.finrank F V : ℤ)) *
            (qBinom (Fintype.card F) (Module.finrank F V) 1 : ℝ)) := by
  let q : ℝ := Fintype.card F
  let m : ℝ := (E.card : ℝ) * q ^ (1 - (Module.finrank F V : ℤ))
  have hqbc :
      ((qBinom (Fintype.card F) (Module.finrank F V) 1 : ℕ) : ℝ) =
        qBinom (Fintype.card F : ℝ) (Module.finrank F V) 1 :=
    RingHom.map_qBinom (Nat.castRingHom ℝ) (Fintype.card F) (Module.finrank F V) 1
  have hexp : ∀ ℓ : AffineSubspace F V,
      ((ℓ.pointCount E : ℝ) - m) ^ 2 =
        ((ℓ.pointCount E : ℝ) ^ 2) - 2 * m * (ℓ.pointCount E : ℝ) + m ^ 2 := fun ℓ ↦ by ring
  have hsum :
      ∑ ℓ ∈ lines F V, ((ℓ.pointCount E : ℝ) - m) ^ 2 =
        (∑ ℓ ∈ lines F V, (ℓ.pointCount E : ℝ) ^ 2) -
          2 * m * (∑ ℓ ∈ lines F V, (ℓ.pointCount E : ℝ)) +
          ((lines F V).card : ℝ) * m ^ 2 := by
    calc ∑ ℓ ∈ lines F V, ((ℓ.pointCount E : ℝ) - m) ^ 2
        = ∑ ℓ ∈ lines F V,
            ((ℓ.pointCount E : ℝ) ^ 2 - 2 * m * (ℓ.pointCount E : ℝ) + m ^ 2) :=
          Finset.sum_congr rfl fun ℓ _ ↦ hexp ℓ
      _ = (∑ ℓ ∈ lines F V, ((ℓ.pointCount E : ℝ) ^ 2 - 2 * m * (ℓ.pointCount E : ℝ))) +
            ∑ _ℓ ∈ lines F V, m ^ 2 := Finset.sum_add_distrib
      _ = (∑ ℓ ∈ lines F V, (ℓ.pointCount E : ℝ) ^ 2) -
            (∑ ℓ ∈ lines F V, 2 * m * (ℓ.pointCount E : ℝ)) +
            ((lines F V).card : ℝ) * m ^ 2 := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
      _ = (∑ ℓ ∈ lines F V, (ℓ.pointCount E : ℝ) ^ 2) -
            2 * m * (∑ ℓ ∈ lines F V, (ℓ.pointCount E : ℝ)) +
            ((lines F V).card : ℝ) * m ^ 2 := by
          simp_rw [mul_assoc, ← Finset.mul_sum]
  have hs1 : ∑ ℓ ∈ lines F V, (ℓ.pointCount E : ℝ) =
      (qBinom (Fintype.card F) (Module.finrank F V) 1 : ℝ) * (E.card : ℝ) := by
    rw [← hqbc]
    simpa only [Nat.cast_sum, Nat.cast_mul] using
      congrArg (Nat.cast : ℕ → ℝ) (sum_pointCount_lines (F := F) E)
  have hs2 : ∑ ℓ ∈ lines F V, (ℓ.pointCount E : ℝ) ^ 2 =
      (qBinom (Fintype.card F) (Module.finrank F V) 1 : ℝ) * (E.card : ℝ) +
        ((E.card * (E.card - 1) : ℕ) : ℝ) := by
    rw [← hqbc]
    simpa only [Nat.cast_sum, Nat.cast_pow, Nat.cast_add, Nat.cast_mul] using
      congrArg (Nat.cast : ℕ → ℝ) (sum_pointCount_sq_lines (F := F) E)
  have hcast_pred : ((E.card * (E.card - 1) : ℕ) : ℝ) = (E.card : ℝ) ^ 2 - (E.card : ℝ) := by
    cases E.card with
    | zero => simp
    | succ k => simp; ring
  have hq0 : q ≠ 0 := (Nat.cast_pos.mpr Fintype.card_pos).ne'
  have hzpow : q ^ ((Module.finrank F V : ℤ) - 1) * (q ^ (1 - (Module.finrank F V : ℤ))) ^ 2 =
      q ^ (1 - (Module.finrank F V : ℤ)) := by
    rw [sq, ← mul_assoc, ← zpow_add₀ hq0, sub_add_sub_cancel, sub_self, zpow_zero, one_mul]
  change ∑ ℓ ∈ lines F V, ((ℓ.pointCount E : ℝ) - m) ^ 2 = _
  rw [hsum, hs1, hs2, hcast_pred, cast_card_lines]
  dsimp [m, q]
  calc (qBinom (Fintype.card F) (Module.finrank F V) 1 : ℝ) * (E.card : ℝ) +
          ((E.card : ℝ) ^ 2 - (E.card : ℝ)) -
        2 * ((E.card : ℝ) * (Fintype.card F : ℝ) ^ (1 - (Module.finrank F V : ℤ))) *
          ((qBinom (Fintype.card F) (Module.finrank F V) 1 : ℝ) * (E.card : ℝ)) +
        (Fintype.card F : ℝ) ^ ((Module.finrank F V : ℤ) - 1) *
          (qBinom (Fintype.card F) (Module.finrank F V) 1 : ℝ) *
          ((E.card : ℝ) * (Fintype.card F : ℝ) ^ (1 - (Module.finrank F V : ℤ))) ^ 2
      = (qBinom (Fintype.card F) (Module.finrank F V) 1 : ℝ) * (E.card : ℝ) - (E.card : ℝ) +
          (E.card : ℝ) ^ 2 -
        2 * (E.card : ℝ) ^ 2 *
          ((Fintype.card F : ℝ) ^ (1 - (Module.finrank F V : ℤ)) *
            (qBinom (Fintype.card F) (Module.finrank F V) 1 : ℝ)) +
        (E.card : ℝ) ^ 2 *
          ((Fintype.card F : ℝ) ^ ((Module.finrank F V : ℤ) - 1) *
            ((Fintype.card F : ℝ) ^ (1 - (Module.finrank F V : ℤ))) ^ 2 *
            (qBinom (Fintype.card F) (Module.finrank F V) 1 : ℝ)) := by ring
    _ = (qBinom (Fintype.card F) (Module.finrank F V) 1 : ℝ) * (E.card : ℝ) - (E.card : ℝ) +
          (E.card : ℝ) ^ 2 *
            (1 - (Fintype.card F : ℝ) ^ (1 - (Module.finrank F V : ℤ)) *
              (qBinom (Fintype.card F) (Module.finrank F V) 1 : ℝ)) := by
        rw [hzpow]; ring

/-- **Murphy–Petridis variance inequality**: for every `E : Finset V`,
`∑ ℓ ∈ lines F V, (pointCount E ℓ - |E| * |F| ^ (1 - dim V)) ^ 2 ≤ qBinom |F| (dim V) 1 * |E|`. -/
theorem sum_pointCount_sub_mean_sq_le (E : Finset V) :
    ∑ ℓ ∈ lines F V,
        ((ℓ.pointCount E : ℝ) -
          (E.card : ℝ) * (Fintype.card F : ℝ) ^ (1 - (Module.finrank F V : ℤ))) ^ 2 ≤
      (qBinom (Fintype.card F) (Module.finrank F V) 1 : ℝ) * (E.card : ℝ) := by
  cases nonempty_fintype V
  rcases Nat.eq_zero_or_pos (Module.finrank F V) with h0 | hpos
  · have hempty : lines F V = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro ℓ hℓ
      rw [mem_lines_iff, isLine_iff] at hℓ
      have hle : Module.finrank F ℓ.direction ≤ Module.finrank F V := Submodule.finrank_le _
      omega
    rw [hempty, Finset.sum_empty, h0, qBinom_one_right, Finset.range_zero, Finset.sum_empty,
      zero_mul]
  · rw [sum_pointCount_sub_mean_sq_eq]
    have hq0 : (0 : ℝ) < Fintype.card F := Nat.cast_pos.mpr Fintype.card_pos
    have hge : Fintype.card F ^ (Module.finrank F V - 1) ≤
        qBinom (Fintype.card F) (Module.finrank F V) 1 := by
      rw [qBinom_one_right]
      have hmem : Module.finrank F V - 1 ∈ Finset.range (Module.finrank F V) :=
        Finset.mem_range.mpr (Nat.sub_lt hpos zero_lt_one)
      exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hmem
    have hqbc :
        ((qBinom (Fintype.card F) (Module.finrank F V) 1 : ℕ) : ℝ) =
          qBinom (Fintype.card F : ℝ) (Module.finrank F V) 1 :=
      RingHom.map_qBinom (Nat.castRingHom ℝ) (Fintype.card F) (Module.finrank F V) 1
    have hge_real : (Fintype.card F : ℝ) ^ ((Module.finrank F V : ℤ) - 1) ≤
        (qBinom (Fintype.card F) (Module.finrank F V) 1 : ℝ) := by
      calc (Fintype.card F : ℝ) ^ ((Module.finrank F V : ℤ) - 1)
          = ((Fintype.card F ^ (Module.finrank F V - 1) : ℕ) : ℝ) := by
              rw [Nat.cast_pow, ← zpow_natCast, Nat.cast_sub hpos, Nat.cast_one]
        _ ≤ ((qBinom (Fintype.card F) (Module.finrank F V) 1 : ℕ) : ℝ) := Nat.cast_le.mpr hge
        _ = (qBinom (Fintype.card F) (Module.finrank F V) 1 : ℝ) := hqbc
    have hmul : 1 ≤ (Fintype.card F : ℝ) ^ (1 - (Module.finrank F V : ℤ)) *
        (qBinom (Fintype.card F) (Module.finrank F V) 1 : ℝ) := by
      have hposz : 0 ≤ (Fintype.card F : ℝ) ^ (1 - (Module.finrank F V : ℤ)) :=
        zpow_nonneg (Nat.cast_nonneg _) _
      calc (1 : ℝ)
          = (Fintype.card F : ℝ) ^ (1 - (Module.finrank F V : ℤ)) *
              (Fintype.card F : ℝ) ^ ((Module.finrank F V : ℤ) - 1) := by
            rw [← zpow_add₀ hq0.ne', sub_add_sub_cancel, sub_self, zpow_zero]
        _ ≤ (Fintype.card F : ℝ) ^ (1 - (Module.finrank F V : ℤ)) *
              (qBinom (Fintype.card F) (Module.finrank F V) 1 : ℝ) :=
            mul_le_mul_of_nonneg_left hge_real hposz
    have hnonpos :
        (E.card : ℝ) ^ 2 *
          (1 - (Fintype.card F : ℝ) ^ (1 - (Module.finrank F V : ℤ)) *
            (qBinom (Fintype.card F) (Module.finrank F V) 1 : ℝ)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (sub_nonpos.mpr hmul)
    linarith [show (0 : ℝ) ≤ (E.card : ℝ) from Nat.cast_nonneg _]

/-- Exact planar variance formula when `Module.finrank F V = 2`:
`∑ ℓ ∈ lines F V, (pointCount E ℓ - |E| / |F|) ^ 2 = |F| * |E| - |E| ^ 2 / |F|`. -/
theorem sum_pointCount_sub_mean_sq_of_finrank_two (hdim : Module.finrank F V = 2)
    (E : Finset V) :
    ∑ ℓ ∈ lines F V, ((ℓ.pointCount E : ℝ) - (E.card : ℝ) / (Fintype.card F : ℝ)) ^ 2 =
      (Fintype.card F : ℝ) * (E.card : ℝ) - (E.card : ℝ) ^ 2 / (Fintype.card F : ℝ) := by
  have hpow : (Fintype.card F : ℝ) ^ (1 - ((2 : ℕ) : ℤ)) = (Fintype.card F : ℝ)⁻¹ := by
    rw [show (1 - ((2 : ℕ) : ℤ)) = (-1 : ℤ) by norm_num, zpow_neg_one]
  have hqb : (qBinom (Fintype.card F) 2 1 : ℝ) = (Fintype.card F : ℝ) + 1 := by
    rw [qBinom_one_right, Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one, add_comm]
  have hq0 : (Fintype.card F : ℝ) ≠ 0 := (Nat.cast_pos.mpr Fintype.card_pos).ne'
  have h0 := sum_pointCount_sub_mean_sq_eq (F := F) (V := V) E
  rw [hdim, hpow, hqb] at h0
  rw [show ((E.card : ℝ) / (Fintype.card F : ℝ)) = (E.card : ℝ) * (Fintype.card F : ℝ)⁻¹ from
    div_eq_mul_inv _ _]
  rw [h0, div_eq_mul_inv]
  have hq1 : ((Fintype.card F : ℝ)⁻¹ * ((Fintype.card F : ℝ) + 1)) =
      1 + (Fintype.card F : ℝ)⁻¹ := by field_simp
  rw [hq1]
  ring

/-- **Vinh–Haemers planar finite-field incidence discrepancy**: in a `2`-dimensional vector space
over a finite division ring `F` of cardinality `q`, any `P : Finset V` and set `L` of affine lines
satisfy `|incidences P L - |P| * |L| / q| ≤ √(q * |P| * |L|)`. -/
theorem abs_incidences_sub_div_le_sqrt_of_finrank_two (hdim : Module.finrank F V = 2)
    (P : Finset V) {L : Finset (AffineSubspace F V)} (hL : ∀ ℓ ∈ L, ℓ.IsLine) :
    |(incidences P L : ℝ) - (P.card : ℝ) * (L.card : ℝ) / (Fintype.card F : ℝ)| ≤
      Real.sqrt ((Fintype.card F : ℝ) * (P.card : ℝ) * (L.card : ℝ)) := by
  have hLsub : L ⊆ lines F V := fun ℓ hℓ ↦ mem_lines_iff.mpr (hL ℓ hℓ)
  let q : ℝ := Fintype.card F
  let f : AffineSubspace F V → ℝ := fun ℓ ↦ (ℓ.pointCount P : ℝ) - (P.card : ℝ) / q
  have hdiff : (incidences P L : ℝ) - (P.card : ℝ) * (L.card : ℝ) / q = ∑ ℓ ∈ L, f ℓ := by
    dsimp [f]
    rw [incidences_def]
    push_cast
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    ring
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq L (fun _ ↦ (1 : ℝ)) f
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
  have hvar : ∑ ℓ ∈ L, f ℓ ^ 2 ≤ q * (P.card : ℝ) := by
    calc ∑ ℓ ∈ L, f ℓ ^ 2
        ≤ ∑ ℓ ∈ lines F V, f ℓ ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hLsub fun _ _ _ ↦ sq_nonneg _
      _ = q * (P.card : ℝ) - (P.card : ℝ) ^ 2 / q :=
          sum_pointCount_sub_mean_sq_of_finrank_two hdim P
      _ ≤ q * (P.card : ℝ) := sub_le_self _ (by positivity)
  have hsq : (∑ ℓ ∈ L, f ℓ) ^ 2 ≤ q * (P.card : ℝ) * (L.card : ℝ) := by
    calc (∑ ℓ ∈ L, f ℓ) ^ 2
        ≤ (L.card : ℝ) * ∑ ℓ ∈ L, f ℓ ^ 2 := hcs
      _ ≤ (L.card : ℝ) * (q * (P.card : ℝ)) :=
          mul_le_mul_of_nonneg_left hvar (Nat.cast_nonneg _)
      _ = q * (P.card : ℝ) * (L.card : ℝ) := by ring
  rw [hdiff, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt hsq

/-- **Vinh–Haemers planar finite-field incidence upper bound**:
`incidences P L ≤ |P| * |L| / q + √(q * |P| * |L|)`. -/
theorem incidences_le_div_add_sqrt_of_finrank_two (hdim : Module.finrank F V = 2)
    (P : Finset V) {L : Finset (AffineSubspace F V)} (hL : ∀ ℓ ∈ L, ℓ.IsLine) :
    (incidences P L : ℝ) ≤
      (P.card : ℝ) * (L.card : ℝ) / (Fintype.card F : ℝ) +
        Real.sqrt ((Fintype.card F : ℝ) * (P.card : ℝ) * (L.card : ℝ)) := by
  have h := (abs_le.mp (abs_incidences_sub_div_le_sqrt_of_finrank_two hdim P hL)).2
  linarith

/-- Concrete prime-field planar line count: `(Fin 2 → ZMod p)` contains `p * (p + 1)` affine lines.
-/
theorem card_lines_zmod_fin_two (p : ℕ) [Fact p.Prime] :
    (lines (ZMod p) (Fin 2 → ZMod p)).card = p * (p + 1) := by
  rw [card_lines_of_finrank_two (by simp), ZMod.card]

/-- Non-triviality witness: for any prime `p`, the type of affine lines in `(Fin 2 → ZMod p)` is
nontrivial. -/
theorem nontrivial_isLine_zmod_fin_two (p : ℕ) [Fact p.Prime] :
    Nontrivial {ℓ : AffineSubspace (ZMod p) (Fin 2 → ZMod p) // ℓ.IsLine} := by
  classical
  have hp2 : 2 ≤ p := (Fact.out : Nat.Prime p).two_le
  have h : 1 < (lines (ZMod p) (Fin 2 → ZMod p)).card := by
    rw [card_lines_zmod_fin_two p]
    nlinarith
  obtain ⟨ℓ₁, ℓ₂, h₁, h₂, hne⟩ := Finset.one_lt_card_iff.mp h
  rw [mem_lines_iff] at h₁ h₂
  exact ⟨⟨⟨ℓ₁, h₁⟩, ⟨ℓ₂, h₂⟩, fun heq ↦ hne (congrArg Subtype.val heq)⟩⟩

end FiniteSpaceCount

end FiniteSpaceIncidence

/-! ### 5. Canonical Open Finite-Field Radial Projection Conjecture -/

section FiniteFieldConjecture

universe u v

/-- **Finite-field radial projection conjecture at `(d, k)`** (Lund–Pham–Thu 2025,
*Proc. Amer. Math. Soc.*): for every finite field `F` of cardinality `q`, every `d`-dimensional
`F`-vector space `V`, and every finite subset `E : Finset V` satisfying `q ^ (k - 1) < |E| ≤ q ^ k`,
at most `10 * q ^ k` centers `y ∈ V` satisfy `|radialProjFinset F y E| < |E| / 10`. -/
def FiniteFieldRadialProjConjectureAt (d k : ℕ) : Prop :=
  ∀ (F : Type u) (V : Type v) [Field F] [Fintype F] [AddCommGroup V] [Module F V] [Fintype V],
    Module.finrank F V = d →
    ∀ E : Finset V,
      Fintype.card F ^ (k - 1) < E.card →
      E.card ≤ Fintype.card F ^ k →
      ∀ [DecidablePred fun y : V ↦ ((radialProjFinset F y E).card : ℝ) < (E.card : ℝ) / 10],
        (Finset.univ.filter fun y : V ↦
          ((radialProjFinset F y E).card : ℝ) < (E.card : ℝ) / 10).card ≤
          10 * Fintype.card F ^ k

/-- **Finite-field radial projection conjecture** (Lund–Pham–Thu 2025, *Proc. Amer. Math. Soc.*):
`FiniteFieldRadialProjConjectureAt d k` holds for all integers `1 ≤ k < d`. -/
def FiniteFieldRadialProjConjecture : Prop :=
  ∀ d k : ℕ, 1 ≤ k → k < d → FiniteFieldRadialProjConjectureAt.{u, v} d k

/-- Unfolding lemma for `AffineSubspace.FiniteFieldRadialProjConjectureAt`. -/
theorem finiteFieldRadialProjConjectureAt_def (d k : ℕ) :
    FiniteFieldRadialProjConjectureAt.{u, v} d k =
      (∀ (F : Type u) (V : Type v) [Field F] [Fintype F] [AddCommGroup V] [Module F V] [Fintype V],
        Module.finrank F V = d → ∀ E : Finset V, Fintype.card F ^ (k - 1) < E.card →
        E.card ≤ Fintype.card F ^ k →
        ∀ [DecidablePred fun y : V ↦ ((radialProjFinset F y E).card : ℝ) < (E.card : ℝ) / 10],
          (Finset.univ.filter fun y : V ↦
            ((radialProjFinset F y E).card : ℝ) < (E.card : ℝ) / 10).card ≤
            10 * Fintype.card F ^ k) := by unfold FiniteFieldRadialProjConjectureAt; rfl

/-- Unfolding lemma for `AffineSubspace.FiniteFieldRadialProjConjecture`. -/
theorem finiteFieldRadialProjConjecture_def : FiniteFieldRadialProjConjecture.{u, v} =
    (∀ d k : ℕ, 1 ≤ k → k < d → FiniteFieldRadialProjConjectureAt.{u, v} d k) := by
  unfold FiniteFieldRadialProjConjecture; rfl

/-- Characterization of `AffineSubspace.FiniteFieldRadialProjConjectureAt`. -/
@[simp, grind =]
theorem finiteFieldRadialProjConjectureAt_iff (d k : ℕ) :
    FiniteFieldRadialProjConjectureAt.{u, v} d k ↔
      ∀ (F : Type u) (V : Type v) [Field F] [Fintype F] [AddCommGroup V] [Module F V] [Fintype V],
        Module.finrank F V = d → ∀ E : Finset V, Fintype.card F ^ (k - 1) < E.card →
        E.card ≤ Fintype.card F ^ k →
        ∀ [DecidablePred fun y : V ↦ ((radialProjFinset F y E).card : ℝ) < (E.card : ℝ) / 10],
          (Finset.univ.filter fun y : V ↦
            ((radialProjFinset F y E).card : ℝ) < (E.card : ℝ) / 10).card ≤
            10 * Fintype.card F ^ k := by unfold FiniteFieldRadialProjConjectureAt; exact Iff.rfl

/-- Characterization of `AffineSubspace.FiniteFieldRadialProjConjecture`. -/
@[simp, grind =]
theorem finiteFieldRadialProjConjecture_iff : FiniteFieldRadialProjConjecture.{u, v} ↔
    ∀ d k : ℕ, 1 ≤ k → k < d → FiniteFieldRadialProjConjectureAt.{u, v} d k := by
  unfold FiniteFieldRadialProjConjecture; exact Iff.rfl

/-- Unconditional dimension-`1` base case: no integer `k` satisfies `1 ≤ k < 1`. -/
theorem finiteFieldRadialProjConjecture_dim_one {k : ℕ} (hk1 : 1 ≤ k) (hkd : k < 1) :
    FiniteFieldRadialProjConjectureAt.{u, v} 1 k :=
  absurd (lt_of_le_of_lt hk1 hkd) (lt_irrefl 1)

/-- **Prime-field linear-size radial projection conjecture at scale `C₀`** (Lund–Pham–Thu 2025,
*Proc. Amer. Math. Soc.*): for every prime `p`, every `2`-dim `(ZMod p)`-space `V`, and every `E`
with `|E| ≤ C₀ * p`, `< c₁ * |E|` points per line, and `M ≤ c₂ * |E|`, at most `C * (M²/|E| + 1)`
centers `y` have `|radialProjFinset (ZMod p) y E| < M`. -/
def PrimeFieldLinearRadialProjConjectureAt (C₀ : ℝ) : Prop :=
  ∃ (c₁ c₂ C : ℝ), 0 < c₁ ∧ c₁ < 1 ∧ 0 < c₂ ∧ c₂ < 1 ∧ 0 < C ∧
    ∀ (p : ℕ) [Fact p.Prime] {V : Type u} [AddCommGroup V] [Module (ZMod p) V] [Fintype V],
      Module.finrank (ZMod p) V = 2 → ∀ (E : Finset V) (M : ℝ), (E.card : ℝ) ≤ C₀ * (p : ℝ) →
        (∀ ℓ : AffineSubspace (ZMod p) V, ℓ.IsLine →
          (ℓ.pointCount E : ℝ) < c₁ * (E.card : ℝ)) → M ≤ c₂ * (E.card : ℝ) →
        ∀ [DecidablePred fun y : V ↦ ((radialProjFinset (ZMod p) y E).card : ℝ) < M],
          ((Finset.univ.filter fun y : V ↦
              ((radialProjFinset (ZMod p) y E).card : ℝ) < M).card : ℝ) ≤
            C * (M ^ 2 * (E.card : ℝ)⁻¹ + 1)

/-- **Prime-field linear-size radial projection conjecture** (Lund–Pham–Thu 2025,
*Proc. Amer. Math. Soc.*): `PrimeFieldLinearRadialProjConjectureAt C₀` holds for all `C₀ > 0`. -/
def PrimeFieldLinearRadialProjConjecture : Prop :=
  ∀ C₀ : ℝ, 0 < C₀ → PrimeFieldLinearRadialProjConjectureAt.{u} C₀

/-- Unfolding lemma for `AffineSubspace.PrimeFieldLinearRadialProjConjectureAt`. -/
theorem primeFieldLinearRadialProjConjectureAt_def (C₀ : ℝ) :
    PrimeFieldLinearRadialProjConjectureAt.{u} C₀ =
      (∃ (c₁ c₂ C : ℝ), 0 < c₁ ∧ c₁ < 1 ∧ 0 < c₂ ∧ c₂ < 1 ∧ 0 < C ∧
        ∀ (p : ℕ) [Fact p.Prime] {V : Type u} [AddCommGroup V] [Module (ZMod p) V] [Fintype V],
          Module.finrank (ZMod p) V = 2 → ∀ (E : Finset V) (M : ℝ), (E.card : ℝ) ≤ C₀ * (p : ℝ) →
            (∀ ℓ : AffineSubspace (ZMod p) V, ℓ.IsLine →
              (ℓ.pointCount E : ℝ) < c₁ * (E.card : ℝ)) → M ≤ c₂ * (E.card : ℝ) →
            ∀ [DecidablePred fun y : V ↦ ((radialProjFinset (ZMod p) y E).card : ℝ) < M],
              ((Finset.univ.filter fun y : V ↦
                  ((radialProjFinset (ZMod p) y E).card : ℝ) < M).card : ℝ) ≤
                C * (M ^ 2 * (E.card : ℝ)⁻¹ + 1)) := by
  unfold PrimeFieldLinearRadialProjConjectureAt; rfl

/-- Unfolding lemma for `AffineSubspace.PrimeFieldLinearRadialProjConjecture`. -/
theorem primeFieldLinearRadialProjConjecture_def : PrimeFieldLinearRadialProjConjecture.{u} =
    (∀ C₀ : ℝ, 0 < C₀ → PrimeFieldLinearRadialProjConjectureAt.{u} C₀) := by
  unfold PrimeFieldLinearRadialProjConjecture; rfl

/-- Characterization of `AffineSubspace.PrimeFieldLinearRadialProjConjectureAt`. -/
@[simp, grind =]
theorem primeFieldLinearRadialProjConjectureAt_iff (C₀ : ℝ) :
    PrimeFieldLinearRadialProjConjectureAt.{u} C₀ ↔
      ∃ (c₁ c₂ C : ℝ), 0 < c₁ ∧ c₁ < 1 ∧ 0 < c₂ ∧ c₂ < 1 ∧ 0 < C ∧
        ∀ (p : ℕ) [Fact p.Prime] {V : Type u} [AddCommGroup V] [Module (ZMod p) V] [Fintype V],
          Module.finrank (ZMod p) V = 2 → ∀ (E : Finset V) (M : ℝ), (E.card : ℝ) ≤ C₀ * (p : ℝ) →
            (∀ ℓ : AffineSubspace (ZMod p) V, ℓ.IsLine →
              (ℓ.pointCount E : ℝ) < c₁ * (E.card : ℝ)) → M ≤ c₂ * (E.card : ℝ) →
            ∀ [DecidablePred fun y : V ↦ ((radialProjFinset (ZMod p) y E).card : ℝ) < M],
              ((Finset.univ.filter fun y : V ↦
                  ((radialProjFinset (ZMod p) y E).card : ℝ) < M).card : ℝ) ≤
                C * (M ^ 2 * (E.card : ℝ)⁻¹ + 1) := by
  unfold PrimeFieldLinearRadialProjConjectureAt; exact Iff.rfl

/-- Characterization of `AffineSubspace.PrimeFieldLinearRadialProjConjecture`. -/
@[simp, grind =]
theorem primeFieldLinearRadialProjConjecture_iff : PrimeFieldLinearRadialProjConjecture.{u} ↔
    ∀ C₀ : ℝ, 0 < C₀ → PrimeFieldLinearRadialProjConjectureAt.{u} C₀ := by
  unfold PrimeFieldLinearRadialProjConjecture; exact Iff.rfl

private theorem two_le_card_of_lineCap_zmod {p : ℕ} [Fact p.Prime] {V : Type u}
    [AddCommGroup V] [Module (ZMod p) V] (hdim : Module.finrank (ZMod p) V = 2) {E : Finset V}
    {c₁ : ℝ} (hc₁ : c₁ < 1) (hCap : ∀ ℓ : AffineSubspace (ZMod p) V,
      ℓ.IsLine → (ℓ.pointCount E : ℝ) < c₁ * (E.card : ℝ)) : 2 ≤ E.card := by
  classical
  have : Nontrivial V := Module.nontrivial_of_finrank_pos (R := ZMod p) (by rw [hdim]; decide)
  by_contra hlt
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (by omega : E.card ≤ 1) with h0 | h1
  · obtain ⟨y, hy0⟩ := exists_ne (0 : V)
    have hcap := hCap line[ZMod p, 0, y] (isLine_affineSpan_pair hy0.symm)
    rw [h0, Nat.cast_zero, mul_zero] at hcap
    exact absurd hcap (not_lt.mpr (Nat.cast_nonneg _))
  · obtain ⟨x, hx⟩ := Finset.card_eq_one.mp h1
    obtain ⟨y, hyx⟩ := exists_ne x
    have hcap := hCap line[ZMod p, x, y] (isLine_affineSpan_pair hyx.symm)
    have hpc : line[ZMod p, x, y].pointCount E = 1 := by
      rw [hx, pointCount_def, Finset.filter_singleton]
      simp [left_mem_affineSpan_pair (ZMod p) x y]
    rw [hpc, h1, Nat.cast_one, mul_one] at hcap; linarith

/-- Unconditional small-threshold (`M ≤ 1`) case: under `< c₁ * |E|` per line (`c₁ < 1`) in a
`2`-dim `(ZMod p)`-space, `2 ≤ |E|`, so the `< M` exceptional locus is empty. -/
theorem card_filter_radialProjFinset_lt_eq_zero_of_le_one {p : ℕ} [Fact p.Prime] {V : Type u}
    [AddCommGroup V] [Module (ZMod p) V] [Fintype V] (hdim : Module.finrank (ZMod p) V = 2)
    {E : Finset V} {c₁ M : ℝ} (hc₁ : c₁ < 1) (hLineCap : ∀ ℓ : AffineSubspace (ZMod p) V,
      ℓ.IsLine → (ℓ.pointCount E : ℝ) < c₁ * (E.card : ℝ)) (hM : M ≤ 1)
    [DecidablePred fun y : V ↦ ((radialProjFinset (ZMod p) y E).card : ℝ) < M] :
    (Finset.univ.filter fun y : V ↦ ((radialProjFinset (ZMod p) y E).card : ℝ) < M).card = 0 := by
  have hE2 := two_le_card_of_lineCap_zmod hdim hc₁ hLineCap
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro y _ hlt
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < E.card)
  have h1 : 1 ≤ (radialProjFinset (ZMod p) y E).card := by
    rcases ne_or_eq a y with hay | rfl
    · exact Finset.card_pos.mpr ⟨line[ZMod p, y, a], (mem_radialProjFinset_iff _ _ _ _).mpr
        ⟨isLine_affineSpan_pair hay.symm, left_mem_affineSpan_pair _ _ _, a, ha, hay,
          right_mem_affineSpan_pair _ _ _⟩⟩
    · exact Finset.card_pos.mpr ⟨line[ZMod p, a, b], (mem_radialProjFinset_iff _ _ _ _).mpr
        ⟨isLine_affineSpan_pair hab, left_mem_affineSpan_pair _ _ _, b, hb, hab.symm,
          right_mem_affineSpan_pair _ _ _⟩⟩
  have h1r : (1 : ℝ) ≤ ((radialProjFinset (ZMod p) y E).card : ℝ) := by exact_mod_cast h1
  linarith

/-- Conditional pure-term bound: `PrimeFieldLinearRadialProjConjectureAt C₀` implies strict
`< C' * M ^ 2 * |E|⁻¹` in the large-threshold regime `|E| ≤ M ^ 2`. -/
theorem primeFieldLinearRadialProjConjectureAt_lt_of_card_le_sq {C₀ : ℝ}
    (hConj : PrimeFieldLinearRadialProjConjectureAt.{u} C₀) :
    ∃ (c₁ c₂ C' : ℝ), 0 < c₁ ∧ c₁ < 1 ∧ 0 < c₂ ∧ c₂ < 1 ∧ 0 < C' ∧
      ∀ (p : ℕ) [Fact p.Prime] {V : Type u} [AddCommGroup V] [Module (ZMod p) V] [Fintype V],
        Module.finrank (ZMod p) V = 2 → ∀ (E : Finset V) (M : ℝ), (E.card : ℝ) ≤ C₀ * (p : ℝ) →
          (∀ ℓ : AffineSubspace (ZMod p) V, ℓ.IsLine →
            (ℓ.pointCount E : ℝ) < c₁ * (E.card : ℝ)) → M ≤ c₂ * (E.card : ℝ) →
          (E.card : ℝ) ≤ M ^ 2 →
          ∀ [DecidablePred fun y : V ↦ ((radialProjFinset (ZMod p) y E).card : ℝ) < M],
            ((Finset.univ.filter fun y : V ↦
                ((radialProjFinset (ZMod p) y E).card : ℝ) < M).card : ℝ) <
              C' * M ^ 2 * (E.card : ℝ)⁻¹ := by
  obtain ⟨c₁, c₂, C, hc₁0, hc₁1, hc₂0, hc₂1, hC0, hAll⟩ := hConj
  refine ⟨c₁, c₂, 2 * C + 1, hc₁0, hc₁1, hc₂0, hc₂1, by positivity,
    fun p _ V _ _ _ hdim E M hSize hLineCap hM hEM _ ↦ ?_⟩
  have hE2 := two_le_card_of_lineCap_zmod hdim hc₁1 hLineCap
  have hE_pos : (0 : ℝ) < (E.card : ℝ) := by exact_mod_cast (by omega : 0 < E.card)
  have hLe := hAll p hdim E M hSize hLineCap hM
  have hOne : 1 ≤ M ^ 2 * (E.card : ℝ)⁻¹ := by
    simpa [mul_inv_cancel₀ hE_pos.ne'] using
      mul_le_mul_of_nonneg_right hEM (inv_nonneg.mpr hE_pos.le)
  linarith [mul_le_mul_of_nonneg_left hOne hC0.le, show (2 * C + 1) * M ^ 2 * (E.card : ℝ)⁻¹ =
    2 * C * (M ^ 2 * (E.card : ℝ)⁻¹) + M ^ 2 * (E.card : ℝ)⁻¹ by ring]
end FiniteFieldConjecture
end AffineSubspace
