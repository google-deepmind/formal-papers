/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Variational.InfimalConvolution

import Mathlib.Analysis.LocallyConvex.Separation
import TauCeti.Analysis.Convex.EffectiveDomain.Basic

/-!
# Evenly Convex Sets, Functions, and Hulls

A subset `C` of a real topological vector space `E` is *evenly convex* (Fenchel, 1952) if it is
the intersection of a family of open half-spaces; equivalently, every point `x₀ ∉ C` can be
strictly separated from `C` by a continuous linear functional `xStar : StrongDual ℝ E`, meaning
`∀ x ∈ C, xStar (x - x₀) < 0`. Every open convex set and (in a locally convex space) every closed
convex set is evenly convex, while arbitrary intersections and finite Cartesian products preserve
even convexity.

Passing to real epigraphs in `E × ℝ`, an extended-real functional `f : E → EReal` is *evenly
convex* (`PaperLib.EvenlyConvex.IsEvenlyConvexFun f`) if its real epigraph
`{p : E × ℝ | f p.1 ≤ (p.2 : EReal)}` is evenly convex in `E × ℝ`. Every convex lower
semicontinuous functional on a locally convex space is evenly convex, arbitrary pointwise suprema
preserve even convexity of functionals, and an indicator functional `TauCeti.erealIndicator C` is
evenly convex if and only if `C` is evenly convex. The associated closure operators are
`PaperLib.EvenlyConvex.evenlyConvexHull` on sets and `PaperLib.EvenlyConvex.evenlyConvexFunHull`
on functions.

## Main definitions

* `PaperLib.EvenlyConvex.IsEvenlyConvex`: even convexity of sets in `E`.
* `PaperLib.EvenlyConvex.evenlyConvexHull`: the evenly convex hull of a set `D ⊆ E`.
* `PaperLib.EvenlyConvex.IsEvenlyConvexFun`: even convexity of `f : E → EReal`.
* `PaperLib.EvenlyConvex.evenlyConvexFunHull`: the evenly convex hull of `f : E → EReal`.
* `PaperLib.EvenlyConvex.openDiskUnionPoint`, `PaperLib.EvenlyConvex.closedDiskSubPoint`, and
  `PaperLib.EvenlyConvex.halfPlaneUnionNegAxis`: concrete planar witnesses separating even
  convexity from openness, closedness, and bare convexity.

## Main results

* Characterizations and closure properties of evenly convex sets:
  `PaperLib.EvenlyConvex.isEvenlyConvex_def`, `PaperLib.EvenlyConvex.isEvenlyConvex_iff`,
  `PaperLib.EvenlyConvex.isEvenlyConvex_iff_lt`,
  `PaperLib.EvenlyConvex.isEvenlyConvex_iff_eq_iInter_openHalfSpaces`,
  `PaperLib.EvenlyConvex.IsEvenlyConvex.convex`, `PaperLib.EvenlyConvex.isEvenlyConvex_empty`,
  `PaperLib.EvenlyConvex.isEvenlyConvex_univ`, `PaperLib.EvenlyConvex.isEvenlyConvex_iInter`,
  `PaperLib.EvenlyConvex.isEvenlyConvex_sInter`, `PaperLib.EvenlyConvex.isEvenlyConvex_inter`,
  `PaperLib.EvenlyConvex.isEvenlyConvex_setOf_lt`,
  `PaperLib.EvenlyConvex.isEvenlyConvex_setOf_le`,
  `PaperLib.EvenlyConvex.isEvenlyConvex_of_isOpen`,
  `PaperLib.EvenlyConvex.isEvenlyConvex_of_isClosed`,
  `PaperLib.EvenlyConvex.isEvenlyConvex_singleton`, and
  `PaperLib.EvenlyConvex.IsEvenlyConvex.prod`.
* Evenly convex set hull axioms and separation:
  `PaperLib.EvenlyConvex.evenlyConvexHull_def`,
  `PaperLib.EvenlyConvex.mem_evenlyConvexHull_iff`,
  `PaperLib.EvenlyConvex.isEvenlyConvex_evenlyConvexHull`,
  `PaperLib.EvenlyConvex.subset_evenlyConvexHull`,
  `PaperLib.EvenlyConvex.evenlyConvexHull_min`,
  `PaperLib.EvenlyConvex.evenlyConvexHull_mono`,
  `PaperLib.EvenlyConvex.IsEvenlyConvex.evenlyConvexHull_eq`,
  `PaperLib.EvenlyConvex.evenlyConvexHull_idem`,
  `PaperLib.EvenlyConvex.evenlyConvexHull_empty`,
  `PaperLib.EvenlyConvex.evenlyConvexHull_univ`,
  `PaperLib.EvenlyConvex.mem_evenlyConvexHull_iff_forall_strongDual`, and
  `PaperLib.EvenlyConvex.evenlyConvexHull_subset_closure`.
* Evenly convex functions and their hulls:
  `PaperLib.EvenlyConvex.isEvenlyConvexFun_def`,
  `PaperLib.EvenlyConvex.isEvenlyConvexFun_iff`,
  `PaperLib.EvenlyConvex.IsEvenlyConvexFun.convex_epigraph`,
  `PaperLib.EvenlyConvex.isEvenlyConvexFun_top`,
  `PaperLib.EvenlyConvex.isEvenlyConvexFun_bot`,
  `PaperLib.EvenlyConvex.isEvenlyConvexFun_const`,
  `PaperLib.EvenlyConvex.isEvenlyConvexFun_iSup`,
  `PaperLib.EvenlyConvex.isEvenlyConvexFun_sSup`,
  `PaperLib.EvenlyConvex.isEvenlyConvexFun_of_lowerSemicontinuous`,
  `PaperLib.EvenlyConvex.isEvenlyConvexFun_erealIndicator_iff`,
  `PaperLib.EvenlyConvex.evenlyConvexFunHull_def`,
  `PaperLib.EvenlyConvex.isEvenlyConvexFun_evenlyConvexFunHull`,
  `PaperLib.EvenlyConvex.evenlyConvexFunHull_le`,
  `PaperLib.EvenlyConvex.le_evenlyConvexFunHull`,
  `PaperLib.EvenlyConvex.IsEvenlyConvexFun.evenlyConvexFunHull_eq`,
  `PaperLib.EvenlyConvex.evenlyConvexFunHull_mono`,
  `PaperLib.EvenlyConvex.evenlyConvexFunHull_idem`,
  `PaperLib.EvenlyConvex.evenlyConvexFunHull_erealIndicator`, and
  `PaperLib.EvenlyConvex.evenlyConvexFunHull_le_of_isProper`.

## References

* W. Fenchel, *A remark on convex sets and polarity*, Medd. Lunds Univ. Mat. Sem. (1952),
  Tome Supplémentaire, 82–89.
* R. T. Rockafellar, *Convex Analysis*, Princeton University Press (1970),
  DOI `10.1515/9781400873173`.
* G. Beer, *Topologies on Closed and Closed Convex Sets*, Springer Netherlands (1993),
  DOI `10.1007/978-94-015-8149-3`.
* A. Daniilidis and J. E. Martínez-Legaz, *Characterizations of evenly convex sets and evenly
  quasiconvex functions*, J. Math. Anal. Appl. 273 (2002), 58–66,
  DOI `10.1016/s0022-247x(02)00206-8`.
* M. A. Goberna and M. M. L. Rodríguez, *Analyzing linear systems containing strict inequalities
  via evenly convex hulls*, European J. Oper. Res. 169 (2005), 1079–1095,
  DOI `10.1016/j.ejor.2003.12.028`.
* M. D. Fajardo, J. Vicente-Pérez, and M. M. L. Rodríguez, *Infimal convolution,
  c-subdifferentiability, and Fenchel duality in evenly convex optimization*, TOP 20 (2012),
  375–396, DOI `10.1007/s11750-011-0208-6`.
* M. Volle, J. E. Martínez-Legaz, and J. Vicente-Pérez, *Duality for closed convex functions and
  evenly convex functions*, J. Optim. Theory Appl. 167 (2015), 985–997,
  DOI `10.1007/s10957-013-0395-4`.
* Maria Dolores Fajardo, José Vidal, *Lagrange duality on DC evenly convex optimization problems
  via a generalized conjugation scheme*, arXiv:2403.11248 (2024) (source licensed under CC0
  1.0).
-/

public section

noncomputable section

open Set Topology
open TauCeti (IsProper isProper_iff isProper_coe erealIndicator erealIndicator_of_mem
  erealIndicator_of_notMem erealIndicator_ne_bot erealIndicator_anti
  convex_epigraph_erealIndicator_iff convex_setOf_ne_top convexOn_toReal)
open scoped Pointwise

namespace PaperLib.EvenlyConvex

/-! ### Evenly convex sets -/

section EvenlyConvexSets

variable {E : Type*} [TopologicalSpace E] [AddCommGroup E] [Module ℝ E]

/-- A subset `C` of a real topological vector space `E` is *evenly convex* if every point
`x₀ ∉ C` can be strictly separated from `C` by a continuous linear functional `xStar`, i.e.,
`∀ x ∈ C, xStar (x - x₀) < 0`. -/
def IsEvenlyConvex (C : Set E) : Prop :=
  ∀ x₀ ∉ C, ∃ xStar : StrongDual ℝ E, ∀ x ∈ C, xStar (x - x₀) < 0

/-- The defining characterization of `PaperLib.EvenlyConvex.IsEvenlyConvex C`. -/
theorem isEvenlyConvex_def (C : Set E) :
    IsEvenlyConvex C ↔ ∀ x₀ ∉ C, ∃ xStar : StrongDual ℝ E, ∀ x ∈ C, xStar (x - x₀) < 0 :=
  Iff.rfl

/-- Characterization of `PaperLib.EvenlyConvex.IsEvenlyConvex C` via strict separation by
`StrongDual`. -/
@[grind =]
theorem isEvenlyConvex_iff {C : Set E} :
    IsEvenlyConvex C ↔ ∀ x₀ ∉ C, ∃ xStar : StrongDual ℝ E, ∀ x ∈ C, xStar (x - x₀) < 0 :=
  Iff.rfl

/-- Equivalent characterization of `PaperLib.EvenlyConvex.IsEvenlyConvex C` in terms of
`xStar x < xStar x₀`. -/
theorem isEvenlyConvex_iff_lt {C : Set E} :
    IsEvenlyConvex C ↔ ∀ x₀ ∉ C, ∃ xStar : StrongDual ℝ E, ∀ x ∈ C, xStar x < xStar x₀ := by
  simp only [isEvenlyConvex_iff, map_sub, sub_lt_zero]

/-- The empty set is evenly convex. -/
theorem isEvenlyConvex_empty : IsEvenlyConvex (∅ : Set E) :=
  fun _ _ ↦ ⟨0, fun _ hx ↦ hx.elim⟩

/-- The whole space `Set.univ` is evenly convex. -/
theorem isEvenlyConvex_univ : IsEvenlyConvex (univ : Set E) :=
  fun _ hx ↦ (hx (mem_univ _)).elim

/-- Every evenly convex set is convex. -/
theorem IsEvenlyConvex.convex {C : Set E} (hC : IsEvenlyConvex C) : Convex ℝ C := by
  intro x hx y hy a b ha hb hab
  by_contra hnot
  obtain ⟨xStar, hxStar⟩ := isEvenlyConvex_iff_lt.1 hC (a • x + b • y) hnot
  have hlt : a * xStar x + b * xStar y < xStar (a • x + b • y) := by
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      subst hb1
      simpa using hxStar y hy
    · have hxa : a * xStar x < a * xStar (a • x + b • y) :=
        mul_lt_mul_of_pos_left (hxStar x hx) ha_pos
      have hyb : b * xStar y ≤ b * xStar (a • x + b • y) :=
        mul_le_mul_of_nonneg_left (hxStar y hy).le hb
      have hsum : a * xStar x + b * xStar y < (a + b) * xStar (a • x + b • y) := by
        rw [add_mul]
        exact add_lt_add_of_lt_of_le hxa hyb
      simpa only [hab, one_mul] using hsum
  have hlin : xStar (a • x + b • y) = a * xStar x + b * xStar y := by
    simp [map_add, map_smul, smul_eq_mul]
  rw [hlin] at hlt
  exact lt_irrefl _ hlt

/-- An arbitrary intersection of evenly convex sets is evenly convex. -/
theorem isEvenlyConvex_iInter {ι : Sort*} {C : ι → Set E}
    (hC : ∀ i, IsEvenlyConvex (C i)) : IsEvenlyConvex (⋂ i, C i) := by
  intro x₀ hx₀
  rw [mem_iInter, not_forall] at hx₀
  obtain ⟨i, hi⟩ := hx₀
  obtain ⟨xStar, hxStar⟩ := hC i x₀ hi
  exact ⟨xStar, fun x hx ↦ hxStar x (mem_iInter.1 hx i)⟩

/-- An arbitrary set-indexed intersection of evenly convex sets is evenly convex. -/
theorem isEvenlyConvex_sInter {S : Set (Set E)} (hS : ∀ C ∈ S, IsEvenlyConvex C) :
    IsEvenlyConvex (⋂₀ S) := by
  intro x₀ hx₀
  rw [mem_sInter, not_forall] at hx₀
  obtain ⟨C, hC⟩ := hx₀
  rw [not_imp] at hC
  obtain ⟨xStar, hxStar⟩ := hS C hC.1 x₀ hC.2
  exact ⟨xStar, fun x hx ↦ hxStar x (hx C hC.1)⟩

/-- The intersection of two evenly convex sets is evenly convex. -/
theorem isEvenlyConvex_inter {C D : Set E} (hC : IsEvenlyConvex C) (hD : IsEvenlyConvex D) :
    IsEvenlyConvex (C ∩ D) := by
  intro x₀ hx₀
  rcases not_and_or.1 hx₀ with hxC | hxD
  · obtain ⟨xStar, hx⟩ := hC x₀ hxC
    exact ⟨xStar, fun x hx' ↦ hx x hx'.1⟩
  · obtain ⟨xStar, hx⟩ := hD x₀ hxD
    exact ⟨xStar, fun x hx' ↦ hx x hx'.2⟩

/-- Dot-notation alias for `PaperLib.EvenlyConvex.isEvenlyConvex_inter`. -/
theorem IsEvenlyConvex.inter {C D : Set E} (hC : IsEvenlyConvex C) (hD : IsEvenlyConvex D) :
    IsEvenlyConvex (C ∩ D) :=
  isEvenlyConvex_inter hC hD

/-- Every open half-space `{x | yStar x < α}` defined by `yStar : StrongDual ℝ E` is evenly
convex. -/
theorem isEvenlyConvex_setOf_lt (yStar : StrongDual ℝ E) (α : ℝ) :
    IsEvenlyConvex {x : E | yStar x < α} := by
  intro x₀ hx₀
  refine ⟨yStar, fun x hx ↦ ?_⟩
  have hle : α ≤ yStar x₀ := not_lt.1 hx₀
  rw [map_sub, sub_lt_zero]
  exact lt_of_lt_of_le hx hle

/-- Every closed half-space `{x | yStar x ≤ α}` defined by `yStar : StrongDual ℝ E` is evenly
convex. -/
theorem isEvenlyConvex_setOf_le (yStar : StrongDual ℝ E) (α : ℝ) :
    IsEvenlyConvex {x : E | yStar x ≤ α} := by
  intro x₀ hx₀
  refine ⟨yStar, fun x hx ↦ ?_⟩
  have hlt : α < yStar x₀ := not_le.1 hx₀
  rw [map_sub, sub_lt_zero]
  exact lt_of_le_of_lt hx hlt

/-- Every upper open half-space `{x | α < yStar x}` is evenly convex. -/
theorem isEvenlyConvex_setOf_gt (yStar : StrongDual ℝ E) (α : ℝ) :
    IsEvenlyConvex {x : E | α < yStar x} := by
  have heq : {x : E | α < yStar x} = {x : E | (-yStar) x < -α} := by
    ext x
    simp [neg_lt_neg_iff]
  rw [heq]
  exact isEvenlyConvex_setOf_lt (-yStar) (-α)

/-- Every upper closed half-space `{x | α ≤ yStar x}` is evenly convex. -/
theorem isEvenlyConvex_setOf_ge (yStar : StrongDual ℝ E) (α : ℝ) :
    IsEvenlyConvex {x : E | α ≤ yStar x} := by
  have heq : {x : E | α ≤ yStar x} = {x : E | (-yStar) x ≤ -α} := by
    ext x
    simp [neg_le_neg_iff]
  rw [heq]
  exact isEvenlyConvex_setOf_le (-yStar) (-α)

/-- Every closed hyperplane `{x | yStar x = α}` is evenly convex. -/
theorem isEvenlyConvex_setOf_eq (yStar : StrongDual ℝ E) (α : ℝ) :
    IsEvenlyConvex {x : E | yStar x = α} := by
  have heq : {x : E | yStar x = α} = {x : E | yStar x ≤ α} ∩ {x : E | α ≤ yStar x} := by
    ext x
    exact le_antisymm_iff
  rw [heq]
  exact isEvenlyConvex_inter (isEvenlyConvex_setOf_le yStar α) (isEvenlyConvex_setOf_ge yStar α)

/-- Fenchel's intersection characterization: a set `C ⊆ E` is evenly convex if and only if it is
the intersection of all open half-spaces containing it. -/
theorem isEvenlyConvex_iff_eq_iInter_openHalfSpaces {C : Set E} :
    IsEvenlyConvex C ↔
      C = ⋂ p : {p : StrongDual ℝ E × ℝ // ∀ x ∈ C, p.1 x < p.2},
        {x : E | p.val.1 x < p.val.2} := by
  constructor
  · intro hC
    refine Subset.antisymm (fun x hx ↦ mem_iInter.2 fun p ↦ p.property x hx) fun x₀ hx₀ ↦ ?_
    by_contra hnot
    obtain ⟨xStar, hxStar⟩ := isEvenlyConvex_iff_lt.1 hC x₀ hnot
    have hmem := mem_iInter.1 hx₀ ⟨(xStar, xStar x₀), hxStar⟩
    rw [mem_ofPred_eq] at hmem
    exact lt_irrefl _ hmem
  · intro hC
    rw [hC]
    exact isEvenlyConvex_iInter fun p ↦ isEvenlyConvex_setOf_lt p.val.1 p.val.2

/-- Preimages of evenly convex sets under continuous linear maps are evenly convex. -/
theorem IsEvenlyConvex.preimage {F : Type*} [TopologicalSpace F] [AddCommGroup F] [Module ℝ F]
    (T : E →L[ℝ] F) {D : Set F} (hD : IsEvenlyConvex D) : IsEvenlyConvex (T ⁻¹' D) := by
  intro x₀ hx₀
  obtain ⟨yStar, hyStar⟩ := hD (T x₀) hx₀
  exact ⟨yStar.comp T, fun x hx ↦ by
    simpa only [ContinuousLinearMap.comp_apply, map_sub] using hyStar (T x) hx⟩

/-- Translates of evenly convex sets are evenly convex. -/
theorem IsEvenlyConvex.vadd {C : Set E} (hC : IsEvenlyConvex C) (v : E) :
    IsEvenlyConvex (v +ᵥ C) := by
  intro x₀ hx₀
  have hx₀' : -v + x₀ ∉ C := fun h ↦ hx₀ (mem_vadd_set_iff_neg_vadd_mem.2 h)
  obtain ⟨xStar, hxStar⟩ := hC (-v + x₀) hx₀'
  refine ⟨xStar, fun x hx ↦ ?_⟩
  obtain ⟨y, hy, rfl⟩ := mem_vadd_set.1 hx
  have hsub : v + y - x₀ = y - (-v + x₀) := by abel
  rw [vadd_eq_add, hsub]
  exact hxStar y hy

/-- Every open convex subset of a real topological vector space is evenly convex. -/
theorem isEvenlyConvex_of_isOpen [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    {C : Set E} (hC : Convex ℝ C) (hCo : IsOpen C) : IsEvenlyConvex C := by
  intro x₀ hx₀
  obtain ⟨f, hf⟩ := geometric_hahn_banach_open_point hC hCo hx₀
  exact ⟨f, fun x hx ↦ by rw [map_sub, sub_lt_zero]; exact hf x hx⟩

/-- Every closed convex subset of a real locally convex topological vector space is evenly
convex. -/
theorem isEvenlyConvex_of_isClosed [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    [LocallyConvexSpace ℝ E] {C : Set E} (hC : Convex ℝ C) (hCc : IsClosed C) :
    IsEvenlyConvex C := by
  intro x₀ hx₀
  obtain ⟨f, u, hfu, hu⟩ := geometric_hahn_banach_closed_point hC hCc hx₀
  exact ⟨f, fun x hx ↦ by rw [map_sub, sub_lt_zero]; exact (hfu x hx).trans hu⟩

/-- Every singleton `{a}` in a `T1` real locally convex space is evenly convex. -/
theorem isEvenlyConvex_singleton [T1Space E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    [LocallyConvexSpace ℝ E] (a : E) : IsEvenlyConvex ({a} : Set E) := by
  intro x₀ hx₀
  obtain ⟨f, hf⟩ := geometric_hahn_banach_point_point (ne_of_mem_of_not_mem (mem_singleton a) hx₀)
  exact ⟨f, fun x hx ↦ by rw [mem_singleton_iff.1 hx, map_sub, sub_lt_zero]; exact hf⟩

/-- The Cartesian product of two evenly convex sets is evenly convex. -/
theorem IsEvenlyConvex.prod {F : Type*} [TopologicalSpace F] [AddCommGroup F] [Module ℝ F]
    {C : Set E} {D : Set F} (hC : IsEvenlyConvex C) (hD : IsEvenlyConvex D) :
    IsEvenlyConvex (C ×ˢ D) := by
  have heq : C ×ˢ D =
      ((ContinuousLinearMap.fst ℝ E F) ⁻¹' C) ∩ ((ContinuousLinearMap.snd ℝ E F) ⁻¹' D) := by
    ext p
    rfl
  rw [heq]
  exact isEvenlyConvex_inter (hC.preimage (ContinuousLinearMap.fst ℝ E F))
    (hD.preimage (ContinuousLinearMap.snd ℝ E F))

end EvenlyConvexSets

/-! ### Evenly convex hull of a set -/

section EvenlyConvexHull

variable {E : Type*} [TopologicalSpace E] [AddCommGroup E] [Module ℝ E]

/-- The *evenly convex hull* of `D : Set E` is the intersection of all evenly convex supersets of
`D`. -/
def evenlyConvexHull (D : Set E) : Set E :=
  ⋂ (C : Set E) (_ : IsEvenlyConvex C ∧ D ⊆ C), C

/-- The defining intersection formula for `PaperLib.EvenlyConvex.evenlyConvexHull`. -/
theorem evenlyConvexHull_def (D : Set E) :
    evenlyConvexHull D = ⋂ (C : Set E) (_ : IsEvenlyConvex C ∧ D ⊆ C), C := by
  exact rfl

/-- Membership characterization of `PaperLib.EvenlyConvex.evenlyConvexHull D`:
`x ∈ evenlyConvexHull D` iff `x` belongs to every evenly convex superset of `D`. -/
theorem mem_evenlyConvexHull_iff {D : Set E} {x : E} :
    x ∈ evenlyConvexHull D ↔ ∀ C : Set E, IsEvenlyConvex C → D ⊆ C → x ∈ C := by
  simp only [evenlyConvexHull_def, mem_iInter, and_imp]

/-- The evenly convex hull of any set is evenly convex. -/
theorem isEvenlyConvex_evenlyConvexHull (D : Set E) : IsEvenlyConvex (evenlyConvexHull D) := by
  rw [evenlyConvexHull_def]
  exact isEvenlyConvex_iInter fun _ ↦ isEvenlyConvex_iInter fun h ↦ h.1

/-- Every set is contained in its evenly convex hull. -/
theorem subset_evenlyConvexHull (D : Set E) : D ⊆ evenlyConvexHull D :=
  fun _ hx ↦ mem_evenlyConvexHull_iff.2 fun _ _ hDC ↦ hDC hx

/-- `evenlyConvexHull D` is the smallest evenly convex set containing `D`. -/
theorem evenlyConvexHull_min {D C : Set E} (hDC : D ⊆ C) (hC : IsEvenlyConvex C) :
    evenlyConvexHull D ⊆ C :=
  fun _ hx ↦ mem_evenlyConvexHull_iff.1 hx C hC hDC

/-- `evenlyConvexHull` is monotone with respect to set inclusion. -/
@[gcongr]
theorem evenlyConvexHull_mono {D₁ D₂ : Set E} (h : D₁ ⊆ D₂) :
    evenlyConvexHull D₁ ⊆ evenlyConvexHull D₂ :=
  evenlyConvexHull_min (h.trans (subset_evenlyConvexHull D₂)) (isEvenlyConvex_evenlyConvexHull D₂)

/-- An evenly convex set equals its own evenly convex hull. -/
theorem IsEvenlyConvex.evenlyConvexHull_eq {C : Set E} (hC : IsEvenlyConvex C) :
    evenlyConvexHull C = C :=
  Subset.antisymm (evenlyConvexHull_min Subset.rfl hC) (subset_evenlyConvexHull C)

/-- `evenlyConvexHull` is idempotent. -/
@[simp]
theorem evenlyConvexHull_idem (D : Set E) :
    evenlyConvexHull (evenlyConvexHull D) = evenlyConvexHull D :=
  (isEvenlyConvex_evenlyConvexHull D).evenlyConvexHull_eq

/-- The evenly convex hull of `∅` is `∅`. -/
@[simp]
theorem evenlyConvexHull_empty : evenlyConvexHull (∅ : Set E) = ∅ :=
  isEvenlyConvex_empty.evenlyConvexHull_eq

/-- The evenly convex hull of `Set.univ` is `Set.univ`. -/
@[simp]
theorem evenlyConvexHull_univ : evenlyConvexHull (univ : Set E) = univ :=
  isEvenlyConvex_univ.evenlyConvexHull_eq

/-- The evenly convex hull of any set is convex. -/
theorem convex_evenlyConvexHull (D : Set E) : Convex ℝ (evenlyConvexHull D) :=
  (isEvenlyConvex_evenlyConvexHull D).convex

/-- The convex hull of `D` is contained in its evenly convex hull. -/
theorem convexHull_subset_evenlyConvexHull (D : Set E) :
    convexHull ℝ D ⊆ evenlyConvexHull D :=
  convexHull_min (subset_evenlyConvexHull D) (convex_evenlyConvexHull D)

/-- Dual separation characterization of `evenlyConvexHull D`: `x₀ ∈ evenlyConvexHull D` iff no
continuous linear functional strictly separates `x₀` from `D`. -/
theorem mem_evenlyConvexHull_iff_forall_strongDual {D : Set E} {x₀ : E} :
    x₀ ∈ evenlyConvexHull D ↔ ∀ xStar : StrongDual ℝ E, ∃ x ∈ D, xStar x₀ ≤ xStar x := by
  constructor
  · intro hx₀ xStar
    by_contra hnot
    push Not at hnot
    have hsub : D ⊆ {x : E | xStar x < xStar x₀} := fun x hx ↦ hnot x hx
    have hmem : x₀ ∈ {x : E | xStar x < xStar x₀} :=
      evenlyConvexHull_min hsub (isEvenlyConvex_setOf_lt xStar (xStar x₀)) hx₀
    rw [mem_ofPred_eq] at hmem
    exact lt_irrefl _ hmem
  · intro hforall
    refine mem_evenlyConvexHull_iff.2 fun C hC hDC ↦ ?_
    by_contra hx₀
    obtain ⟨xStar, hxStar⟩ := isEvenlyConvex_iff_lt.1 hC x₀ hx₀
    obtain ⟨x, hxD, hxle⟩ := hforall xStar
    exact (hxStar x (hDC hxD)).not_ge hxle

/-- On a locally convex space, the evenly convex hull of a convex set `D` lies inside
`closure D`. -/
theorem evenlyConvexHull_subset_closure [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    [LocallyConvexSpace ℝ E] {D : Set E} (hD : Convex ℝ D) :
    evenlyConvexHull D ⊆ closure D :=
  evenlyConvexHull_min subset_closure (isEvenlyConvex_of_isClosed hD.closure isClosed_closure)

/-- On a locally convex space, `evenlyConvexHull D ⊆ closure (convexHull ℝ D)` for any set `D`. -/
theorem evenlyConvexHull_subset_closure_convexHull [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    [LocallyConvexSpace ℝ E] (D : Set E) :
    evenlyConvexHull D ⊆ closure (convexHull ℝ D) :=
  evenlyConvexHull_min (subset_convexHull ℝ D |>.trans subset_closure)
    (isEvenlyConvex_of_isClosed (convex_convexHull ℝ D).closure isClosed_closure)

/-- The evenly convex hull of a singleton `{a}` in a `T1` locally convex space is `{a}`. -/
theorem evenlyConvexHull_singleton [T1Space E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    [LocallyConvexSpace ℝ E] (a : E) : evenlyConvexHull ({a} : Set E) = {a} :=
  (isEvenlyConvex_singleton a).evenlyConvexHull_eq

end EvenlyConvexHull

/-! ### Evenly convex extended-real functions -/

section EvenlyConvexFun

variable {E : Type*} [TopologicalSpace E] [AddCommGroup E] [Module ℝ E]

/-- An extended-real functional `f : E → EReal` is *evenly convex* if its real epigraph
`{p : E × ℝ | f p.1 ≤ (p.2 : EReal)}` is an evenly convex subset of `E × ℝ`. -/
def IsEvenlyConvexFun (f : E → EReal) : Prop :=
  IsEvenlyConvex {p : E × ℝ | f p.1 ≤ (p.2 : EReal)}

/-- The defining characterization of `PaperLib.EvenlyConvex.IsEvenlyConvexFun f`. -/
theorem isEvenlyConvexFun_def (f : E → EReal) :
    IsEvenlyConvexFun f ↔ IsEvenlyConvex {p : E × ℝ | f p.1 ≤ (p.2 : EReal)} :=
  Iff.rfl

/-- Characterization of `PaperLib.EvenlyConvex.IsEvenlyConvexFun f` as even convexity of its
real epigraph. -/
@[grind =]
theorem isEvenlyConvexFun_iff {f : E → EReal} :
    IsEvenlyConvexFun f ↔ IsEvenlyConvex {p : E × ℝ | f p.1 ≤ (p.2 : EReal)} :=
  Iff.rfl

/-- An evenly convex function has a convex real epigraph. -/
theorem IsEvenlyConvexFun.convex_epigraph {f : E → EReal} (hf : IsEvenlyConvexFun f) :
    Convex ℝ {p : E × ℝ | f p.1 ≤ (p.2 : EReal)} :=
  hf.convex

/-- The effective domain `{x | f x ≠ ⊤}` of an evenly convex functional is convex. -/
theorem IsEvenlyConvexFun.convex_effectiveDomain {f : E → EReal} (hf : IsEvenlyConvexFun f) :
    Convex ℝ {x : E | f x ≠ ⊤} :=
  convex_setOf_ne_top hf.convex_epigraph

/-- If `f` is evenly convex and never takes `⊥`, then `x ↦ (f x).toReal` is convex on its
effective domain `{x | f x ≠ ⊤}`. -/
theorem IsEvenlyConvexFun.convexOn_toReal {f : E → EReal} (hf : IsEvenlyConvexFun f)
    (hbot : ∀ x, f x ≠ ⊥) : ConvexOn ℝ {x : E | f x ≠ ⊤} fun x ↦ (f x).toReal :=
  TauCeti.convexOn_toReal hf.convex_epigraph hbot

/-- The constant `⊤` functional is evenly convex. -/
theorem isEvenlyConvexFun_top : IsEvenlyConvexFun (⊤ : E → EReal) := by
  rw [isEvenlyConvexFun_iff]
  have hepi : {p : E × ℝ | (⊤ : E → EReal) p.1 ≤ (p.2 : EReal)} = ∅ := by
    ext p
    simp [EReal.coe_ne_top]
  rw [hepi]
  exact isEvenlyConvex_empty

/-- The constant `⊥` functional is evenly convex. -/
theorem isEvenlyConvexFun_bot : IsEvenlyConvexFun (⊥ : E → EReal) := by
  rw [isEvenlyConvexFun_iff]
  have hepi : {p : E × ℝ | (⊥ : E → EReal) p.1 ≤ (p.2 : EReal)} = univ := by
    ext p
    simp
  rw [hepi]
  exact isEvenlyConvex_univ

/-- Every constant extended-real functional is evenly convex. -/
theorem isEvenlyConvexFun_const (c : EReal) : IsEvenlyConvexFun (fun _ : E ↦ c) := by
  induction c with
  | bot => exact isEvenlyConvexFun_bot
  | top => exact isEvenlyConvexFun_top
  | coe r =>
    rw [isEvenlyConvexFun_iff]
    have hepi : {p : E × ℝ | (r : EReal) ≤ (p.2 : EReal)} =
        {p : E × ℝ | (-ContinuousLinearMap.snd ℝ E ℝ) p ≤ -r} := by
      ext p
      simp [EReal.coe_le_coe_iff, neg_le_neg_iff]
    rw [hepi]
    exact isEvenlyConvex_setOf_le (-ContinuousLinearMap.snd ℝ E ℝ) (-r)

/-- Every continuous affine functional `x ↦ (xStar x + c : EReal)` is evenly convex. -/
theorem isEvenlyConvexFun_continuousAffine (xStar : StrongDual ℝ E) (c : ℝ) :
    IsEvenlyConvexFun (fun x : E ↦ ((xStar x + c : ℝ) : EReal)) := by
  rw [isEvenlyConvexFun_iff]
  let φ : StrongDual ℝ (E × ℝ) :=
    xStar.comp (ContinuousLinearMap.fst ℝ E ℝ) - ContinuousLinearMap.snd ℝ E ℝ
  have hepi : {p : E × ℝ | ((xStar p.1 + c : ℝ) : EReal) ≤ (p.2 : EReal)} =
      {p : E × ℝ | φ p ≤ -c} := by
    ext p
    simp only [mem_ofPred_eq, EReal.coe_le_coe_iff, φ, sub_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd']
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  rw [hepi]
  exact isEvenlyConvex_setOf_le φ (-c)

/-- An arbitrary pointwise supremum of evenly convex functionals is evenly convex. -/
theorem isEvenlyConvexFun_iSup {ι : Sort*} {f : ι → E → EReal}
    (hf : ∀ i, IsEvenlyConvexFun (f i)) : IsEvenlyConvexFun (fun x ↦ ⨆ i, f i x) := by
  rw [isEvenlyConvexFun_iff]
  have hepi : {p : E × ℝ | (⨆ i, f i p.1) ≤ (p.2 : EReal)} =
      ⋂ i, {p : E × ℝ | f i p.1 ≤ (p.2 : EReal)} := by
    ext p
    simp only [mem_ofPred_eq, iSup_le_iff, mem_iInter]
  rw [hepi]
  exact isEvenlyConvex_iInter fun i ↦ isEvenlyConvexFun_iff.1 (hf i)

/-- The pointwise supremum of any set of evenly convex functionals is evenly convex. -/
theorem isEvenlyConvexFun_sSup {S : Set (E → EReal)}
    (hS : ∀ f ∈ S, IsEvenlyConvexFun f) : IsEvenlyConvexFun (sSup S) := by
  rw [isEvenlyConvexFun_iff]
  have hepi : {p : E × ℝ | sSup S p.1 ≤ (p.2 : EReal)} =
      ⋂ f ∈ S, {p : E × ℝ | f p.1 ≤ (p.2 : EReal)} := by
    ext p
    simp only [mem_ofPred_eq, sSup_apply, iSup_le_iff, mem_iInter, Subtype.forall]
  rw [hepi]
  exact isEvenlyConvex_iInter fun f ↦ isEvenlyConvex_iInter fun hf ↦
    isEvenlyConvexFun_iff.1 (hS f hf)

/-- The pointwise maximum of two evenly convex functionals is evenly convex. -/
theorem isEvenlyConvexFun_sup {f g : E → EReal} (hf : IsEvenlyConvexFun f)
    (hg : IsEvenlyConvexFun g) : IsEvenlyConvexFun (fun x ↦ f x ⊔ g x) := by
  rw [isEvenlyConvexFun_iff]
  have hepi : {p : E × ℝ | f p.1 ⊔ g p.1 ≤ (p.2 : EReal)} =
      {p : E × ℝ | f p.1 ≤ (p.2 : EReal)} ∩ {p : E × ℝ | g p.1 ≤ (p.2 : EReal)} := by
    ext p
    simp only [mem_ofPred_eq, sup_le_iff, mem_inter_iff]
  rw [hepi]
  exact isEvenlyConvex_inter (isEvenlyConvexFun_iff.1 hf) (isEvenlyConvexFun_iff.1 hg)

/-- Every real sublevel set `{x | f x ≤ (α : EReal)}` of an evenly convex functional is evenly
convex. -/
theorem IsEvenlyConvexFun.isEvenlyConvex_sublevel {f : E → EReal} (hf : IsEvenlyConvexFun f)
    (α : ℝ) : IsEvenlyConvex {x : E | f x ≤ (α : EReal)} := by
  intro x₀ hx₀
  have hp₀ : (x₀, α) ∉ {p : E × ℝ | f p.1 ≤ (p.2 : EReal)} := hx₀
  obtain ⟨φ, hφ⟩ := isEvenlyConvexFun_iff.1 hf (x₀, α) hp₀
  refine ⟨φ.comp (ContinuousLinearMap.inl ℝ E ℝ), fun x hx ↦ ?_⟩
  have hmem : (x, α) ∈ {p : E × ℝ | f p.1 ≤ (p.2 : EReal)} := hx
  have hdiff : ((x, α) : E × ℝ) - (x₀, α) = (x - x₀, 0) := by
    ext <;> simp
  simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply, ← hdiff] using
    hφ (x, α) hmem

/-- Every extended-real sublevel set `{x | f x ≤ c}` of an evenly convex functional is evenly
convex. -/
theorem IsEvenlyConvexFun.isEvenlyConvex_sublevel_ereal {f : E → EReal}
    (hf : IsEvenlyConvexFun f) (c : EReal) : IsEvenlyConvex {x : E | f x ≤ c} := by
  induction c with
  | top =>
    have heq : {x : E | f x ≤ (⊤ : EReal)} = univ := by ext x; simp
    rw [heq]
    exact isEvenlyConvex_univ
  | coe α => exact hf.isEvenlyConvex_sublevel α
  | bot =>
    have heq : {x : E | f x ≤ (⊥ : EReal)} =
        ⋂ n : ℕ, {x : E | f x ≤ ((-(n : ℝ) : ℝ) : EReal)} := by
      ext x
      simp only [mem_ofPred_eq, mem_iInter, le_bot_iff]
      constructor
      · intro hbot n
        rw [hbot]
        exact bot_le
      · intro hn
        induction hx : f x with
        | bot => rfl
        | top =>
          have h0 := hn 0
          rw [hx] at h0
          exact absurd (top_le_iff.1 h0) (EReal.coe_ne_top _)
        | coe r =>
          obtain ⟨n, hn_gt⟩ := exists_nat_gt (-r)
          have hle := hn n
          rw [hx, EReal.coe_le_coe_iff] at hle
          linarith
    rw [heq]
    exact isEvenlyConvex_iInter fun n ↦ hf.isEvenlyConvex_sublevel (-(n : ℝ))

/-- On a real locally convex space, every lower semicontinuous functional with convex real epigraph
is evenly convex. -/
theorem isEvenlyConvexFun_of_lowerSemicontinuous [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    [LocallyConvexSpace ℝ E] {f : E → EReal}
    (hconv : Convex ℝ {p : E × ℝ | f p.1 ≤ (p.2 : EReal)}) (hlsc : LowerSemicontinuous f) :
    IsEvenlyConvexFun f := by
  have hclosed : IsClosed {p : E × ℝ | f p.1 ≤ (p.2 : EReal)} :=
    hlsc.isClosed_epigraph.preimage
      (continuous_fst.prodMk (continuous_coe_real_ereal.comp continuous_snd))
  exact isEvenlyConvex_of_isClosed hconv hclosed

/-- The indicator functional `TauCeti.erealIndicator C` is evenly convex if and only if `C` is
evenly convex. -/
-- Not `@[simp]`: `isEvenlyConvexFun_iff` already rewrites the left-hand side (`simpNF`).
@[grind =]
theorem isEvenlyConvexFun_erealIndicator_iff {C : Set E} :
    IsEvenlyConvexFun (erealIndicator C) ↔ IsEvenlyConvex C := by
  have hepi : {p : E × ℝ | erealIndicator C p.1 ≤ (p.2 : EReal)} = C ×ˢ Ici (0 : ℝ) := by
    ext p
    by_cases hp : p.1 ∈ C
    · simp [hp, erealIndicator_of_mem]
    · simp [hp, erealIndicator_of_notMem, EReal.coe_ne_top]
  rw [isEvenlyConvexFun_iff, hepi]
  constructor
  · intro hprod x₀ hx₀
    have hp₀ : (x₀, (0 : ℝ)) ∉ C ×ˢ Ici (0 : ℝ) := by simp [hx₀]
    obtain ⟨φ, hφ⟩ := hprod (x₀, (0 : ℝ)) hp₀
    refine ⟨φ.comp (ContinuousLinearMap.inl ℝ E ℝ), fun x hx ↦ ?_⟩
    have hmem : (x, (0 : ℝ)) ∈ C ×ˢ Ici (0 : ℝ) := ⟨hx, mem_Ici.2 le_rfl⟩
    have hdiff : ((x, (0 : ℝ)) : E × ℝ) - (x₀, (0 : ℝ)) = (x - x₀, 0) := by
      ext <;> simp
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply, ← hdiff] using
      hφ (x, (0 : ℝ)) hmem
  · intro hC
    have hIci : IsEvenlyConvex (Ici (0 : ℝ)) := by
      have heq : Ici (0 : ℝ) = {r : ℝ | (-ContinuousLinearMap.id ℝ ℝ) r ≤ 0} := by
        ext r
        simp
      rw [heq]
      exact isEvenlyConvex_setOf_le (-ContinuousLinearMap.id ℝ ℝ) 0
    exact hC.prod hIci

end EvenlyConvexFun

/-! ### Evenly convex hull of a function -/

section EvenlyConvexFunHull

variable {E : Type*} [TopologicalSpace E] [AddCommGroup E] [Module ℝ E]

/-- The *evenly convex hull* of `f : E → EReal` is the pointwise supremum of all evenly convex
minorants of `f`. -/
def evenlyConvexFunHull (f : E → EReal) (x : E) : EReal :=
  ⨆ k : {k : E → EReal // IsEvenlyConvexFun k ∧ k ≤ f}, k.val x

/-- The function-level defining formula for `PaperLib.EvenlyConvex.evenlyConvexFunHull`. -/
theorem evenlyConvexFunHull_def (f : E → EReal) :
    evenlyConvexFunHull f =
      fun x ↦ ⨆ k : {k : E → EReal // IsEvenlyConvexFun k ∧ k ≤ f}, k.val x := by
  exact rfl

/-- The pointwise defining formula for `PaperLib.EvenlyConvex.evenlyConvexFunHull`. -/
theorem evenlyConvexFunHull_apply (f : E → EReal) (x : E) :
    evenlyConvexFunHull f x =
      ⨆ k : {k : E → EReal // IsEvenlyConvexFun k ∧ k ≤ f}, k.val x := by
  exact rfl

/-- The evenly convex hull of any functional is evenly convex. -/
theorem isEvenlyConvexFun_evenlyConvexFunHull (f : E → EReal) :
    IsEvenlyConvexFun (evenlyConvexFunHull f) := by
  rw [evenlyConvexFunHull_def]
  exact isEvenlyConvexFun_iSup fun k ↦ k.property.1

/-- `evenlyConvexFunHull f` lies pointwise below `f`. -/
theorem evenlyConvexFunHull_le (f : E → EReal) : evenlyConvexFunHull f ≤ f :=
  fun x ↦ iSup_le fun k ↦ k.property.2 x

/-- Any evenly convex functional lying below `f` also lies below `evenlyConvexFunHull f`. -/
theorem le_evenlyConvexFunHull {f k : E → EReal} (hk : IsEvenlyConvexFun k) (hkf : k ≤ f) :
    k ≤ evenlyConvexFunHull f :=
  fun x ↦ le_iSup (fun m : {m : E → EReal // IsEvenlyConvexFun m ∧ m ≤ f} ↦ m.val x) ⟨k, hk, hkf⟩

/-- An evenly convex functional equals its own evenly convex hull. -/
theorem IsEvenlyConvexFun.evenlyConvexFunHull_eq {f : E → EReal} (hf : IsEvenlyConvexFun f) :
    evenlyConvexFunHull f = f :=
  le_antisymm (evenlyConvexFunHull_le f) (le_evenlyConvexFunHull hf le_rfl)

/-- `evenlyConvexFunHull` is monotone in its functional argument. -/
@[gcongr]
theorem evenlyConvexFunHull_mono {f g : E → EReal} (hfg : f ≤ g) :
    evenlyConvexFunHull f ≤ evenlyConvexFunHull g :=
  le_evenlyConvexFunHull (isEvenlyConvexFun_evenlyConvexFunHull f)
    ((evenlyConvexFunHull_le f).trans hfg)

/-- `evenlyConvexFunHull` is idempotent. -/
@[simp]
theorem evenlyConvexFunHull_idem (f : E → EReal) :
    evenlyConvexFunHull (evenlyConvexFunHull f) = evenlyConvexFunHull f :=
  (isEvenlyConvexFun_evenlyConvexFunHull f).evenlyConvexFunHull_eq

/-- The evenly convex hull of `⊤` is `⊤`. -/
@[simp]
theorem evenlyConvexFunHull_top : evenlyConvexFunHull (⊤ : E → EReal) = ⊤ :=
  isEvenlyConvexFun_top.evenlyConvexFunHull_eq

/-- The evenly convex hull of `⊥` is `⊥`. -/
@[simp]
theorem evenlyConvexFunHull_bot : evenlyConvexFunHull (⊥ : E → EReal) = ⊥ :=
  isEvenlyConvexFun_bot.evenlyConvexFunHull_eq

/-- The evenly convex hull of any constant functional is itself. -/
@[simp]
theorem evenlyConvexFunHull_const (c : EReal) :
    evenlyConvexFunHull (fun _ : E ↦ c) = fun _ : E ↦ c :=
  (isEvenlyConvexFun_const c).evenlyConvexFunHull_eq

/-- The evenly convex hull of the indicator `erealIndicator C` is the indicator of
`evenlyConvexHull C`. -/
theorem evenlyConvexFunHull_erealIndicator (C : Set E) :
    evenlyConvexFunHull (erealIndicator C) = erealIndicator (evenlyConvexHull C) := by
  refine le_antisymm ?_ (le_evenlyConvexFunHull
    (isEvenlyConvexFun_erealIndicator_iff.2 (isEvenlyConvex_evenlyConvexHull C))
    (erealIndicator_anti (subset_evenlyConvexHull C)))
  intro x
  rw [evenlyConvexFunHull_apply]
  refine iSup_le fun k ↦ ?_
  by_cases hx : x ∈ evenlyConvexHull C
  · rw [erealIndicator_of_mem hx]
    have hsub : C ⊆ {y : E | k.val y ≤ 0} := fun y hy ↦
      (k.property.2 y).trans (by rw [erealIndicator_of_mem hy])
    exact evenlyConvexHull_min hsub (k.property.1.isEvenlyConvex_sublevel 0) hx
  · rw [erealIndicator_of_notMem hx]
    exact le_top

/-- If `f` takes a non-`⊤` value at some point and admits an evenly convex minorant `k ≤ f`
avoiding `⊥`, then `evenlyConvexFunHull f` is proper. -/
theorem isProper_evenlyConvexFunHull_of_exists_ne_top {f k : E → EReal}
    (hf : ∃ x₀, f x₀ ≠ ⊤) (hk : IsEvenlyConvexFun k) (hk_bot : ∀ x, k x ≠ ⊥)
    (hkf : k ≤ f) : IsProper (evenlyConvexFunHull f) := by
  rw [isProper_iff]
  refine ⟨fun x ↦ ne_bot_of_le_ne_bot (hk_bot x) (le_evenlyConvexFunHull hk hkf x), ?_⟩
  obtain ⟨x₀, hx₀⟩ := hf
  exact ⟨x₀, ne_top_of_le_ne_top hx₀ (evenlyConvexFunHull_le f x₀)⟩

/-- If `f` is proper and admits a proper evenly convex minorant `k ≤ f`, then
`evenlyConvexFunHull f` is proper. -/
theorem evenlyConvexFunHull_le_of_isProper {f k : E → EReal}
    (hf : IsProper f) (hk : IsEvenlyConvexFun k) (hk_prop : IsProper k) (hkf : k ≤ f) :
    IsProper (evenlyConvexFunHull f) :=
  isProper_evenlyConvexFunHull_of_exists_ne_top hf.exists_ne_top hk hk_prop.ne_bot hkf

/-- If `f` is proper and bounded below by a continuous affine function `xStar + c`, then
`evenlyConvexFunHull f` is proper. -/
theorem isProper_evenlyConvexFunHull_of_continuousAffine_le {f : E → EReal}
    (hf : IsProper f) (xStar : StrongDual ℝ E) (c : ℝ)
    (haff : ∀ x, ((xStar x + c : ℝ) : EReal) ≤ f x) :
    IsProper (evenlyConvexFunHull f) :=
  evenlyConvexFunHull_le_of_isProper hf (isEvenlyConvexFun_continuousAffine xStar c)
    (isProper_coe (fun x ↦ xStar x + c)) haff

end EvenlyConvexFunHull

/-! ### Concrete planar and real witnesses -/

section ConcreteWitnesses

/-- The open unit disk in `ℝ × ℝ` together with the single boundary point `(1, 0)`: evenly convex
and convex, yet neither open nor closed. -/
def openDiskUnionPoint : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 < 1} ∪ {(1, 0)}

/-- The defining union formula for `PaperLib.EvenlyConvex.openDiskUnionPoint`. -/
theorem openDiskUnionPoint_def :
    openDiskUnionPoint = {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 < 1} ∪ {(1, 0)} := by
  exact rfl

/-- Membership characterization of `PaperLib.EvenlyConvex.openDiskUnionPoint`. -/
@[simp, grind =]
theorem mem_openDiskUnionPoint_iff {p : ℝ × ℝ} :
    p ∈ openDiskUnionPoint ↔ p.1 ^ 2 + p.2 ^ 2 < 1 ∨ p = (1, 0) :=
  Iff.rfl

/-- `openDiskUnionPoint` is evenly convex. -/
theorem isEvenlyConvex_openDiskUnionPoint : IsEvenlyConvex openDiskUnionPoint := by
  intro p₀ hp₀
  rcases p₀ with ⟨a, b⟩
  simp only [mem_openDiskUnionPoint_iff, not_or, not_lt] at hp₀
  obtain ⟨hge, hne⟩ := hp₀
  let xStar : StrongDual ℝ (ℝ × ℝ) :=
    a • ContinuousLinearMap.fst ℝ ℝ ℝ + b • ContinuousLinearMap.snd ℝ ℝ ℝ
  refine ⟨xStar, fun p hp ↦ ?_⟩
  have hval (q : ℝ × ℝ) : xStar q = a * q.1 + b * q.2 := by
    simp [xStar, smul_eq_mul]
  have hval_self : xStar (a, b) = a ^ 2 + b ^ 2 := by
    rw [hval]
    ring
  rw [map_sub, sub_lt_zero, hval p, hval_self]
  rcases mem_openDiskUnionPoint_iff.1 hp with hdisk | rfl
  · have hcs : (a * p.1 + b * p.2) ^ 2 ≤ (a ^ 2 + b ^ 2) * (p.1 ^ 2 + p.2 ^ 2) := by
      nlinarith [sq_nonneg (a * p.2 - b * p.1)]
    have hpos : 0 < a ^ 2 + b ^ 2 := lt_of_lt_of_le zero_lt_one hge
    have hlt1 : (a * p.1 + b * p.2) ^ 2 < (a ^ 2 + b ^ 2) ^ 2 := by
      have h1 : (a ^ 2 + b ^ 2) * (p.1 ^ 2 + p.2 ^ 2) < a ^ 2 + b ^ 2 := by nlinarith [hpos]
      have h2 : a ^ 2 + b ^ 2 ≤ (a ^ 2 + b ^ 2) ^ 2 := by nlinarith [hpos]
      exact hcs.trans_lt (h1.trans_le h2)
    nlinarith
  · simp only [mul_one, mul_zero, add_zero]
    rcases eq_or_lt_of_le hge with heq | hgt
    · rw [← heq]
      by_contra hnot
      push Not at hnot
      have hb0 : b ^ 2 ≤ 0 := by nlinarith
      have hb : b = 0 := sq_eq_zero_iff.1 (le_antisymm hb0 (sq_nonneg b))
      have ha1 : a = 1 := by nlinarith
      exact hne (Prod.ext ha1 hb)
    · nlinarith [sq_nonneg (a - 1), sq_nonneg b]

/-- `openDiskUnionPoint` is convex. -/
theorem convex_openDiskUnionPoint : Convex ℝ openDiskUnionPoint :=
  isEvenlyConvex_openDiskUnionPoint.convex

/-- `openDiskUnionPoint` is not open in `ℝ × ℝ`. -/
theorem not_isOpen_openDiskUnionPoint : ¬ IsOpen openDiskUnionPoint := by
  intro hopen
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hopen (1, 0) (by simp)
  set δ : ℝ := min (ε / 2) 1
  have hδ_pos : 0 < δ := lt_min (half_pos hε) zero_lt_one
  have hδ_lt : δ < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
  have hmem_ball : (1 + δ, (0 : ℝ)) ∈ Metric.ball ((1 : ℝ), (0 : ℝ)) ε := by
    rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, dist_self, max_eq_left (abs_nonneg _),
      show 1 + δ - 1 = δ by ring, abs_of_pos hδ_pos]
    exact hδ_lt
  have hmem := hball hmem_ball
  rw [mem_openDiskUnionPoint_iff] at hmem
  rcases hmem with hlt | heq
  · nlinarith
  · have hfst : 1 + δ = 1 := congrArg Prod.fst heq
    linarith

/-- `openDiskUnionPoint` is not closed in `ℝ × ℝ`. -/
theorem not_isClosed_openDiskUnionPoint : ¬ IsClosed openDiskUnionPoint := by
  intro hclosed
  have hc : IsOpen openDiskUnionPointᶜ := hclosed.isOpen_compl
  have h01_not : ((0 : ℝ), (1 : ℝ)) ∉ openDiskUnionPoint := by
    rw [mem_openDiskUnionPoint_iff]
    norm_num
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hc ((0 : ℝ), (1 : ℝ)) h01_not
  set δ : ℝ := min (ε / 2) (1 / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hε) (by norm_num)
  have hδ_lt : δ < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
  have hδ_le : δ ≤ 1 / 2 := min_le_right _ _
  have hmem_ball : ((0 : ℝ), 1 - δ) ∈ Metric.ball ((0 : ℝ), (1 : ℝ)) ε := by
    rw [Metric.mem_ball, Prod.dist_eq, dist_self, Real.dist_eq, max_eq_right (abs_nonneg _),
      show 1 - δ - 1 = -δ by ring, abs_neg, abs_of_pos hδ_pos]
    exact hδ_lt
  have hnot : ((0 : ℝ), 1 - δ) ∉ openDiskUnionPoint := hball hmem_ball
  apply hnot
  rw [mem_openDiskUnionPoint_iff]
  left
  nlinarith

/-- The closed unit disk in `ℝ × ℝ` minus the origin `(0, 0)`: a witness that fails even
convexity. -/
def closedDiskSubPoint : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ 1} \ {(0, 0)}

/-- The defining difference formula for `PaperLib.EvenlyConvex.closedDiskSubPoint`. -/
theorem closedDiskSubPoint_def :
    closedDiskSubPoint = {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ 1} \ {(0, 0)} := by
  exact rfl

/-- Membership characterization of `PaperLib.EvenlyConvex.closedDiskSubPoint`. -/
@[grind =]
theorem mem_closedDiskSubPoint_iff {p : ℝ × ℝ} :
    p ∈ closedDiskSubPoint ↔ p.1 ^ 2 + p.2 ^ 2 ≤ 1 ∧ p ≠ (0, 0) :=
  Iff.rfl

/-- `closedDiskSubPoint` is not evenly convex. -/
theorem not_isEvenlyConvex_closedDiskSubPoint : ¬ IsEvenlyConvex closedDiskSubPoint := by
  intro h
  have h0 : ((0 : ℝ), (0 : ℝ)) ∉ closedDiskSubPoint := by simp [mem_closedDiskSubPoint_iff]
  obtain ⟨xStar, hxStar⟩ := h (0, 0) h0
  have h1 : ((1 : ℝ), (0 : ℝ)) ∈ closedDiskSubPoint := by
    rw [mem_closedDiskSubPoint_iff]
    norm_num
  have h2 : ((-1 : ℝ), (0 : ℝ)) ∈ closedDiskSubPoint := by
    rw [mem_closedDiskSubPoint_iff]
    norm_num
  have hlt1 := hxStar (1, 0) h1
  have hlt2 := hxStar (-1, 0) h2
  have hneg : ((-1 : ℝ), (0 : ℝ)) - (0, 0) = -(((1 : ℝ), (0 : ℝ)) - (0, 0)) := by
    ext <;> norm_num
  rw [hneg, map_neg] at hlt2
  linarith

/-- Removing a boundary point `(1, 0)` from the closed unit disk leaves an evenly convex set,
since `{p | p.1 ^ 2 + p.2 ^ 2 ≤ 1} \ {(1, 0)} = {p | p.1 ^ 2 + p.2 ^ 2 ≤ 1} ∩ {p | p.1 < 1}`. -/
theorem isEvenlyConvex_closedDiskSubBoundaryPoint :
    IsEvenlyConvex ({p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ 1} \ {(1, 0)}) := by
  have heq : {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ 1} \ {(1, 0)} =
      {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ 1} ∩ {p : ℝ × ℝ | p.1 < 1} := by
    ext p
    simp only [mem_sdiff, mem_ofPred_eq, mem_singleton_iff, mem_inter_iff]
    constructor
    · rintro ⟨hle, hne⟩
      refine ⟨hle, lt_of_le_of_ne (by nlinarith [sq_nonneg p.2]) ?_⟩
      intro hfst
      have hp2 : p.2 ^ 2 ≤ 0 := by nlinarith
      have hp2z : p.2 = 0 := sq_eq_zero_iff.1 (le_antisymm hp2 (sq_nonneg p.2))
      exact hne (Prod.ext hfst hp2z)
    · rintro ⟨hle, hlt⟩
      exact ⟨hle, fun he ↦ by subst he; norm_num at hlt⟩
  rw [heq]
  have hdisk_conv : Convex ℝ {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ 1} := by
    intro p hp q hq a b ha hb hab
    simp only [mem_ofPred_eq, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
      smul_eq_mul] at hp hq ⊢
    have hcs : a * b * (p.1 * q.1 + p.2 * q.2) ≤ a * b * 1 := by
      have hdot : 2 * (p.1 * q.1 + p.2 * q.2) ≤ 2 := by
        nlinarith [sq_nonneg (p.1 - q.1), sq_nonneg (p.2 - q.2)]
      nlinarith [mul_nonneg ha hb, hdot]
    nlinarith [sq_nonneg a, sq_nonneg b]
  have hdisk_closed : IsClosed {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ 1} :=
    isClosed_le (((continuous_fst.pow 2).add (continuous_snd.pow 2))) continuous_const
  exact isEvenlyConvex_inter (isEvenlyConvex_of_isClosed hdisk_conv hdisk_closed)
    (isEvenlyConvex_setOf_lt (ContinuousLinearMap.fst ℝ ℝ ℝ) 1)

/-- Removing the midpoint from `[0, 1] ⊆ ℝ` gives a non-evenly-convex set. -/
theorem not_isEvenlyConvex_Icc_sdiff_half :
    ¬ IsEvenlyConvex ({x : ℝ | 0 ≤ x ∧ x ≤ 1} \ {1 / 2}) := by
  intro h
  have hhalf : (1 / 2 : ℝ) ∉ {x : ℝ | 0 ≤ x ∧ x ≤ 1} \ {1 / 2} := by simp
  obtain ⟨xStar, hxStar⟩ := h (1 / 2) hhalf
  have h0 : (0 : ℝ) ∈ {x : ℝ | 0 ≤ x ∧ x ≤ 1} \ {1 / 2} := by norm_num
  have h1 : (1 : ℝ) ∈ {x : ℝ | 0 ≤ x ∧ x ≤ 1} \ {1 / 2} := by norm_num
  have hlt0 := hxStar 0 h0
  have hlt1 := hxStar 1 h1
  have hneg : (0 : ℝ) - 1 / 2 = -((1 : ℝ) - 1 / 2) := by norm_num
  rw [hneg, map_neg] at hlt0
  linarith

/-- The open upper half-plane in `ℝ × ℝ` together with the open negative `x`-axis: a **convex**
set that is **not** evenly convex. -/
def halfPlaneUnionNegAxis : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | 0 < p.2} ∪ {p : ℝ × ℝ | p.2 = 0 ∧ p.1 < 0}

/-- The defining union formula for `PaperLib.EvenlyConvex.halfPlaneUnionNegAxis`. -/
theorem halfPlaneUnionNegAxis_def :
    halfPlaneUnionNegAxis = {p : ℝ × ℝ | 0 < p.2} ∪ {p : ℝ × ℝ | p.2 = 0 ∧ p.1 < 0} := by
  exact rfl

/-- Membership characterization of `PaperLib.EvenlyConvex.halfPlaneUnionNegAxis`. -/
@[grind =]
theorem mem_halfPlaneUnionNegAxis_iff {p : ℝ × ℝ} :
    p ∈ halfPlaneUnionNegAxis ↔ 0 < p.2 ∨ (p.2 = 0 ∧ p.1 < 0) :=
  Iff.rfl

/-- `halfPlaneUnionNegAxis` is convex in `ℝ × ℝ`. -/
theorem convex_halfPlaneUnionNegAxis : Convex ℝ halfPlaneUnionNegAxis := by
  intro p hp q hq a b ha hb hab
  simp only [mem_halfPlaneUnionNegAxis_iff, Prod.fst_add, Prod.smul_fst, Prod.snd_add,
    Prod.smul_snd, smul_eq_mul] at hp hq ⊢
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · have hb1 : b = 1 := by linarith
    subst hb1
    simpa using hq
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · have ha1 : a = 1 := by linarith
    subst ha1
    simpa using hp
  rcases hp with hp2 | ⟨hp2, hp1⟩ <;> rcases hq with hq2 | ⟨hq2, hq1⟩
  · left; nlinarith
  · left; nlinarith
  · left; nlinarith
  · right; exact ⟨by nlinarith, by nlinarith⟩

/-- `halfPlaneUnionNegAxis` is not evenly convex: `(0, 0)` cannot be strictly separated from it
by any continuous linear functional. -/
theorem not_isEvenlyConvex_halfPlaneUnionNegAxis : ¬ IsEvenlyConvex halfPlaneUnionNegAxis := by
  intro h
  have h00 : ((0 : ℝ), (0 : ℝ)) ∉ halfPlaneUnionNegAxis := by simp [mem_halfPlaneUnionNegAxis_iff]
  obtain ⟨xStar, hxStar⟩ := h (0, 0) h00
  set a : ℝ := xStar (1, 0)
  set b : ℝ := xStar (0, 1)
  have hval (x y : ℝ) : xStar (x, y) = a * x + b * y := by
    have hlin : (x, y) = x • ((1 : ℝ), (0 : ℝ)) + y • ((0 : ℝ), (1 : ℝ)) := by
      ext <;> simp
    conv_lhs => rw [hlin, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    ring
  have hneg1 : xStar ((-1, 0) - (0, 0)) < 0 :=
    hxStar (-1, 0) (by simp [mem_halfPlaneUnionNegAxis_iff])
  have h01 : xStar ((0, 1) - (0, 0)) < 0 :=
    hxStar (0, 1) (by simp [mem_halfPlaneUnionNegAxis_iff])
  simp only [Prod.mk_sub_mk, sub_zero, hval] at hneg1 h01
  have ha_pos : 0 < a := by linarith
  have hb_neg : b < 0 := by linarith
  set y : ℝ := a / (-2 * b)
  have hy_pos : 0 < y := div_pos ha_pos (by linarith)
  have h1y : xStar ((1, y) - (0, 0)) < 0 :=
    hxStar (1, y) (by simp [mem_halfPlaneUnionNegAxis_iff, hy_pos])
  simp only [Prod.mk_sub_mk, sub_zero, hval] at h1y
  have hy_cancel : b * y = -(a / 2) := by
    simp only [y]
    have hb_ne : b ≠ 0 := hb_neg.ne
    field_simp
  linarith

/-- The indicator functional `TauCeti.erealIndicator halfPlaneUnionNegAxis` has a convex real
epigraph yet is not evenly convex. -/
theorem not_isEvenlyConvexFun_erealIndicator_halfPlaneUnionNegAxis :
    ¬ IsEvenlyConvexFun (erealIndicator halfPlaneUnionNegAxis) := by
  rw [isEvenlyConvexFun_erealIndicator_iff]
  exact not_isEvenlyConvex_halfPlaneUnionNegAxis

/-- The real epigraph of `TauCeti.erealIndicator halfPlaneUnionNegAxis` is convex. -/
theorem convex_epigraph_erealIndicator_halfPlaneUnionNegAxis :
    Convex ℝ {p : (ℝ × ℝ) × ℝ | erealIndicator halfPlaneUnionNegAxis p.1 ≤ (p.2 : EReal)} :=
  convex_epigraph_erealIndicator_iff.2 convex_halfPlaneUnionNegAxis

/-- `(0, 0)` belongs to `evenlyConvexHull halfPlaneUnionNegAxis`, showing the hull strictly
enlarges `halfPlaneUnionNegAxis`. -/
theorem mem_evenlyConvexHull_halfPlaneUnionNegAxis_zero :
    ((0 : ℝ), (0 : ℝ)) ∈ evenlyConvexHull halfPlaneUnionNegAxis := by
  rw [mem_evenlyConvexHull_iff_forall_strongDual]
  intro xStar
  set a : ℝ := xStar (1, 0)
  set b : ℝ := xStar (0, 1)
  have hval (x y : ℝ) : xStar (x, y) = a * x + b * y := by
    have hlin : (x, y) = x • ((1 : ℝ), (0 : ℝ)) + y • ((0 : ℝ), (1 : ℝ)) := by
      ext <;> simp
    conv_lhs => rw [hlin, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    ring
  have h00 : xStar (0, 0) = 0 := map_zero xStar
  rw [h00]
  rcases le_or_gt a 0 with ha | ha
  · refine ⟨(-1, 0), by simp [mem_halfPlaneUnionNegAxis_iff], ?_⟩
    rw [hval]
    linarith
  · rcases le_or_gt 0 b with hb | hb
    · refine ⟨(0, 1), by simp [mem_halfPlaneUnionNegAxis_iff], ?_⟩
      rw [hval]
      linarith
    · refine ⟨(1, a / (-b)),
        by simp [mem_halfPlaneUnionNegAxis_iff, div_pos ha (neg_pos.2 hb)], ?_⟩
      rw [hval]
      have hb_ne : b ≠ 0 := hb.ne
      have hzero : a * 1 + b * (a / (-b)) = 0 := by field_simp; ring
      linarith

end ConcreteWitnesses

end PaperLib.EvenlyConvex

end
