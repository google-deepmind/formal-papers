/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Normed.BestApproximation
public import PaperLib.Analysis.Normed.HomogeneousOperator.Basic

/-!
# Homogeneous and Quasi-Linear Projectors in Normed Spaces

A bounded degree-`1` homogeneous endomorphism `P : BoundedHomogeneousMap 𝕜 X X` is a *projector*
(`BoundedHomogeneousMap.IsProjector`) if `P.comp P = P`, and a *quasi-linear projector*
(`BoundedHomogeneousMap.IsQuasiLinearProjector`) if it is additionally quasi-additive on its own
range `Set.range P`. Unlike bounded linear projectors, quasi-linear projectors need not be globally
additive or globally continuous, yet they satisfy the structural decomposition of Liu and Wang:
their range `Set.range P` is a closed linear subspace `hP.rangeSubmodule`, the complementary
idempotent `id 𝕜 X - P` has range equal to the homogeneous null set `P.nullSet`, every `x : X`
decomposes uniquely as `x = u + v` with `u ∈ Set.range P` and `v ∈ P.nullSet`
(`IsHomogeneousDirectSum (Set.range P) P.nullSet`), `id 𝕜 X - P` is constant on cosets of
`Set.range P`, and `id 𝕜 X - P` descends to a bounded homogeneous right inverse
`IsQuasiLinearProjector.quotComplementLift` of the quotient map `X → X ⧸ V` with norm at most
`‖id 𝕜 X - P‖ ≤ 1 + ‖P‖`.

Every Chebyshev subspace `V : Submodule 𝕜 X` yields a canonical bounded quasi-linear projector
`V.chebyshevHomogeneousProj hV` satisfying `‖id 𝕜 X - V.chebyshevHomogeneousProj hV‖ ≤ 1` and
`‖V.chebyshevHomogeneousProj hV‖ ≤ 2`, showing that every Chebyshev subspace is boundedly
quasi-linearly complemented (`Submodule.IsQuasiLinearComplemented`). On `EuclideanSpace ℝ (Fin 3)`,
the cubic rational projector `BoundedHomogeneousMap.cubicProjectorFinThree` provides an explicit
nonlinear bounded quasi-linear projector of norm at most `√2`.

## Main declarations

- `IsHomogeneousDirectSum`: homogeneous direct sum `U ∩ W = {0}` with global sum representation
  `∀ x, ∃ u ∈ U, ∃ w ∈ W, x = u + w`, with `isHomogeneousDirectSum_def`,
  `isHomogeneousDirectSum_iff`, and symmetry `IsHomogeneousDirectSum.symm`.
- `BoundedHomogeneousMap.IsProjector` and `BoundedHomogeneousMap.IsQuasiLinearProjector`:
  bounded homogeneous and quasi-linear projectors, together with
  `Submodule.IsQuasiLinearComplemented`.
- `BoundedHomogeneousMap.IsQuasiLinearProjector.rangeSubmodule`,
  `BoundedHomogeneousMap.IsQuasiLinearProjector.isClosed_range`,
  `BoundedHomogeneousMap.IsQuasiLinearProjector.range_id_sub_eq_nullSet`,
  `BoundedHomogeneousMap.IsQuasiLinearProjector.isProjector_id_sub`,
  `BoundedHomogeneousMap.IsQuasiLinearProjector.nullSet_id_sub_eq_range`,
  `BoundedHomogeneousMap.IsQuasiLinearProjector.range_inter_nullSet`,
  `BoundedHomogeneousMap.IsQuasiLinearProjector.existsUnique_add_mem_range_nullSet`,
  `BoundedHomogeneousMap.IsQuasiLinearProjector.eq_of_add_mem_range_nullSet`,
  `BoundedHomogeneousMap.IsQuasiLinearProjector.isHomogeneousDirectSum`,
  `BoundedHomogeneousMap.IsQuasiLinearProjector.sub_mem_range_iff_id_sub_eq`, and
  `BoundedHomogeneousMap.IsQuasiLinearProjector.quotComplementLift`: Liu–Wang structural
  decomposition and bounded homogeneous quotient right inverse.
- `Submodule.isClosed_of_isChebyshev`, `Submodule.chebyshevHomogeneousProj`,
  `Submodule.isQuasiLinearProjector_chebyshevHomogeneousProj`,
  `Submodule.opNorm_id_sub_chebyshevHomogeneousProj_le_one`,
  `Submodule.opNorm_chebyshevHomogeneousProj_le_two`,
  `Submodule.nullSet_chebyshevHomogeneousProj`,
  `Submodule.isQuasiLinearComplemented_of_isChebyshev`, and
  `Submodule.isHomogeneousDirectSum_chebyshev`: Chebyshev metric projections as bounded
  quasi-linear projectors.
- `BoundedHomogeneousMap.cubicProjectorFinThree`,
  `BoundedHomogeneousMap.isQuasiLinearProjector_cubicProjectorFinThree`,
  `BoundedHomogeneousMap.range_cubicProjectorFinThree`,
  `BoundedHomogeneousMap.opNorm_cubicProjectorFinThree_le_sqrt_two`, and
  `BoundedHomogeneousMap.not_additive_cubicProjectorFinThree`: explicit nonlinear bounded
  quasi-linear projector on `EuclideanSpace ℝ (Fin 3)`.

## References

* Jianbing Cao, Yifeng Xue, *Perturbation analysis of bounded homogeneous generalized inverses
  on Banach spaces*, arXiv:1302.3965 (2013) (source licensed under CC BY 3.0).
-/

@[expose] public section

/-! ### Homogeneous direct sum of subsets -/

section HomogeneousDirectSum

/-- Two subsets `U, W : Set X` form a *homogeneous direct sum* if they intersect solely at `0`
and every `x : X` admits a decomposition `x = u + w` with `u ∈ U` and `w ∈ W`. -/
def IsHomogeneousDirectSum {X : Type*} [AddZeroClass X] (U W : Set X) : Prop :=
  U ∩ W = {0} ∧ ∀ x : X, ∃ u ∈ U, ∃ w ∈ W, x = u + w

theorem isHomogeneousDirectSum_def {X : Type*} [AddZeroClass X] {U W : Set X} :
    IsHomogeneousDirectSum U W ↔ U ∩ W = {0} ∧ ∀ x : X, ∃ u ∈ U, ∃ w ∈ W, x = u + w :=
  Iff.rfl

@[simp, grind =]
theorem isHomogeneousDirectSum_iff {X : Type*} [AddZeroClass X] {U W : Set X} :
    IsHomogeneousDirectSum U W ↔ U ∩ W = {0} ∧ ∀ x : X, ∃ u ∈ U, ∃ w ∈ W, x = u + w :=
  Iff.rfl

/-- Symmetry of `IsHomogeneousDirectSum` in an additive commutative monoid. -/
theorem IsHomogeneousDirectSum.symm {X : Type*} [AddCommMonoid X] {U W : Set X}
    (h : IsHomogeneousDirectSum U W) : IsHomogeneousDirectSum W U := by
  refine ⟨Set.inter_comm W U ▸ h.1, fun x ↦ ?_⟩
  obtain ⟨u, hu, w, hw, rfl⟩ := h.2 x
  exact ⟨w, hw, u, hu, add_comm u w⟩

end HomogeneousDirectSum

/-! ### Homogeneous and quasi-linear projectors -/

namespace BoundedHomogeneousMap

section Projectors

variable {𝕜 X : Type*} [NormedField 𝕜] [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- A bounded homogeneous endomorphism `P : BoundedHomogeneousMap 𝕜 X X` is a *projector* if
`P.comp P = P`. -/
def IsProjector (P : BoundedHomogeneousMap 𝕜 X X) : Prop :=
  P.comp P = P

theorem isProjector_def {P : BoundedHomogeneousMap 𝕜 X X} :
    P.IsProjector ↔ P.comp P = P :=
  Iff.rfl

/-- Pointwise characterization of idempotence `P.IsProjector`. -/
theorem isProjector_iff {P : BoundedHomogeneousMap 𝕜 X X} :
    P.IsProjector ↔ ∀ x : X, P (P x) = P x :=
  ⟨fun h x ↦ DFunLike.congr_fun h x, fun h ↦ ext h⟩

/-- Composition of a homogeneous projector with itself equals itself. -/
theorem IsProjector.comp_self {P : BoundedHomogeneousMap 𝕜 X X} (hP : P.IsProjector) :
    P.comp P = P :=
  hP

/-- Pointwise idempotence `P (P x) = P x` of a homogeneous projector. -/
theorem IsProjector.apply_self {P : BoundedHomogeneousMap 𝕜 X X} (hP : P.IsProjector) (x : X) :
    P (P x) = P x :=
  DFunLike.congr_fun hP x

/-- The range of a homogeneous projector consists precisely of its fixed points. -/
theorem IsProjector.mem_range_iff {P : BoundedHomogeneousMap 𝕜 X X} (hP : P.IsProjector)
    {x : X} : x ∈ Set.range P ↔ P x = x :=
  ⟨by rintro ⟨y, rfl⟩; exact hP.apply_self y, fun h ↦ ⟨x, h⟩⟩

/-- The identity bounded homogeneous operator is a projector. -/
theorem isProjector_id : (id 𝕜 X).IsProjector :=
  rfl

/-- The zero bounded homogeneous operator is a projector. -/
@[simp]
theorem isProjector_zero : (0 : BoundedHomogeneousMap 𝕜 X X).IsProjector := by
  ext x; simp

/-- A bounded homogeneous projector `P` is a *quasi-linear projector* if it is quasi-additive on
its range `Set.range P`. -/
def IsQuasiLinearProjector (P : BoundedHomogeneousMap 𝕜 X X) : Prop :=
  P.IsProjector ∧ IsQuasiAdditiveOn (Set.range P) P

theorem isQuasiLinearProjector_def {P : BoundedHomogeneousMap 𝕜 X X} :
    P.IsQuasiLinearProjector ↔ P.IsProjector ∧ IsQuasiAdditiveOn (Set.range P) P :=
  Iff.rfl

@[simp, grind =]
theorem isQuasiLinearProjector_iff {P : BoundedHomogeneousMap 𝕜 X X} :
    P.IsQuasiLinearProjector ↔ P.IsProjector ∧ IsQuasiAdditiveOn (Set.range P) P :=
  Iff.rfl

/-- Underlying `IsProjector` property of a bounded quasi-linear projector. -/
theorem IsQuasiLinearProjector.isProjector {P : BoundedHomogeneousMap 𝕜 X X}
    (hP : P.IsQuasiLinearProjector) : P.IsProjector :=
  hP.1

/-- Quasi-additivity on `Set.range P` of a bounded quasi-linear projector. -/
theorem IsQuasiLinearProjector.isQuasiAdditiveOn_range {P : BoundedHomogeneousMap 𝕜 X X}
    (hP : P.IsQuasiLinearProjector) : IsQuasiAdditiveOn (Set.range P) P :=
  hP.2

/-- A bounded quasi-linear projector translates additively along elements of its range:
`P (x + z) = P x + z` for `z ∈ Set.range P`. -/
theorem IsQuasiLinearProjector.map_add_of_mem_range {P : BoundedHomogeneousMap 𝕜 X X}
    (hP : P.IsQuasiLinearProjector) (x : X) {z : X} (hz : z ∈ Set.range P) :
    P (x + z) = P x + z := by
  rw [hP.isQuasiAdditiveOn_range x z hz, hP.isProjector.mem_range_iff.mp hz]

/-- A bounded quasi-linear projector translates subtractively along elements of its range:
`P (x - z) = P x - z` for `z ∈ Set.range P`. -/
theorem IsQuasiLinearProjector.map_sub_of_mem_range {P : BoundedHomogeneousMap 𝕜 X X}
    (hP : P.IsQuasiLinearProjector) (x : X) {z : X} (hz : z ∈ Set.range P) :
    P (x - z) = P x - z := by
  rw [hP.isQuasiAdditiveOn_range.map_sub P.isHomogeneousMap P.isHomogeneousSet_range x hz,
    hP.isProjector.mem_range_iff.mp hz]

/-- The identity bounded homogeneous operator is a quasi-linear projector. -/
theorem isQuasiLinearProjector_id : (id 𝕜 X).IsQuasiLinearProjector :=
  ⟨isProjector_id, fun _ _ _ ↦ rfl⟩

/-- The zero bounded homogeneous operator is a quasi-linear projector. -/
theorem isQuasiLinearProjector_zero : (0 : BoundedHomogeneousMap 𝕜 X X).IsQuasiLinearProjector :=
  ⟨isProjector_zero, IsQuasiAdditiveOn.zero _⟩

end Projectors

section ProjectorsLinear

variable {𝕜 X : Type*} [NontriviallyNormedField 𝕜] [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- A continuous linear operator embeds as a homogeneous projector if and only if it is
idempotent. -/
@[simp]
theorem isProjector_ofContinuousLinearMap_iff {L : X →L[𝕜] X} :
    (ofContinuousLinearMap L).IsProjector ↔ L.comp L = L := by
  rw [isProjector_def, ← ofContinuousLinearMap_comp, ofContinuousLinearMap_injective.eq_iff]

/-- Every idempotent continuous linear endomorphism embeds as a bounded quasi-linear projector. -/
theorem isQuasiLinearProjector_ofContinuousLinearMap {L : X →L[𝕜] X} (hL : L.comp L = L) :
    (ofContinuousLinearMap L).IsQuasiLinearProjector :=
  ⟨isProjector_ofContinuousLinearMap_iff.mpr hL, L.isQuasiAdditiveOn _⟩

end ProjectorsLinear

end BoundedHomogeneousMap

namespace Submodule

section Complemented

variable {𝕜 X : Type*} [NormedField 𝕜] [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- A submodule `V : Submodule 𝕜 X` is *boundedly quasi-linearly complemented* in `X` if it is
the range of some bounded quasi-linear projector `P : BoundedHomogeneousMap 𝕜 X X`. -/
def IsQuasiLinearComplemented (V : Submodule 𝕜 X) : Prop :=
  ∃ P : BoundedHomogeneousMap 𝕜 X X, P.IsQuasiLinearProjector ∧ Set.range P = (V : Set X)

theorem isQuasiLinearComplemented_def {V : Submodule 𝕜 X} :
    V.IsQuasiLinearComplemented ↔
      ∃ P : BoundedHomogeneousMap 𝕜 X X, P.IsQuasiLinearProjector ∧ Set.range P = (V : Set X) :=
  Iff.rfl

@[simp, grind =]
theorem isQuasiLinearComplemented_iff {V : Submodule 𝕜 X} :
    V.IsQuasiLinearComplemented ↔
      ∃ P : BoundedHomogeneousMap 𝕜 X X, P.IsQuasiLinearProjector ∧ Set.range P = (V : Set X) :=
  Iff.rfl

/-- Any submodule coinciding with the range of a bounded quasi-linear projector is boundedly
quasi-linearly complemented. -/
theorem isQuasiLinearComplemented_of_range_eq (V : Submodule 𝕜 X)
    {P : BoundedHomogeneousMap 𝕜 X X} (hP : P.IsQuasiLinearProjector)
    (hV : Set.range P = (V : Set X)) : V.IsQuasiLinearComplemented :=
  ⟨P, hP, hV⟩

end Complemented

end Submodule

/-! ### Liu–Wang structural decomposition -/

namespace BoundedHomogeneousMap.IsQuasiLinearProjector

section Seminormed

variable {𝕜 X : Type*} [NormedField 𝕜] [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- The range of a bounded quasi-linear projector `P` as a `𝕜`-linear submodule of `X`. -/
def rangeSubmodule {P : BoundedHomogeneousMap 𝕜 X X} (hP : P.IsQuasiLinearProjector) :
    Submodule 𝕜 X where
  carrier := Set.range P
  zero_mem' := ⟨0, P.map_zero⟩
  add_mem' := by
    rintro u v hu hv
    refine hP.isProjector.mem_range_iff.mpr ?_
    rw [hP.map_add_of_mem_range u hv, hP.isProjector.mem_range_iff.mp hu]
  smul_mem' r _ hx := P.isHomogeneousSet_range.smul_mem r hx

@[simp, grind =]
theorem coe_rangeSubmodule {P : BoundedHomogeneousMap 𝕜 X X} (hP : P.IsQuasiLinearProjector) :
    (hP.rangeSubmodule : Set X) = Set.range P :=
  rfl

@[simp, grind =]
theorem mem_rangeSubmodule_iff {P : BoundedHomogeneousMap 𝕜 X X} (hP : P.IsQuasiLinearProjector)
    {x : X} : x ∈ hP.rangeSubmodule ↔ P x = x :=
  hP.isProjector.mem_range_iff

/-- The range of the complementary operator `id 𝕜 X - P` coincides with `P.nullSet`. -/
theorem range_id_sub_eq_nullSet {P : BoundedHomogeneousMap 𝕜 X X}
    (hP : P.IsQuasiLinearProjector) : Set.range (id 𝕜 X - P) = P.nullSet := by
  ext v
  constructor
  · rintro ⟨x, rfl⟩
    rw [mem_nullSet_iff, sub_apply, id_apply, hP.map_sub_of_mem_range x (Set.mem_range_self x),
      sub_self]
  · intro hv
    refine ⟨v, ?_⟩
    rw [sub_apply, id_apply, mem_nullSet_iff.mp hv, sub_zero]

/-- The complementary operator `id 𝕜 X - P` of a bounded quasi-linear projector is a bounded
homogeneous projector. -/
theorem isProjector_id_sub {P : BoundedHomogeneousMap 𝕜 X X} (hP : P.IsQuasiLinearProjector) :
    (id 𝕜 X - P).IsProjector := by
  rw [isProjector_iff]
  intro x
  have hmem : (id 𝕜 X - P) x ∈ P.nullSet :=
    hP.range_id_sub_eq_nullSet ▸ Set.mem_range_self x
  rw [sub_apply, id_apply, mem_nullSet_iff.mp hmem, sub_zero]

/-- The null set of `id 𝕜 X - P` coincides with `Set.range P`. -/
theorem nullSet_id_sub_eq_range {P : BoundedHomogeneousMap 𝕜 X X}
    (hP : P.IsQuasiLinearProjector) : (id 𝕜 X - P).nullSet = Set.range P := by
  ext x
  rw [mem_nullSet_iff, sub_apply, id_apply, sub_eq_zero, eq_comm, hP.isProjector.mem_range_iff]

/-- The range and null set of a bounded quasi-linear projector meet only at `0`. -/
theorem range_inter_nullSet {P : BoundedHomogeneousMap 𝕜 X X} (hP : P.IsQuasiLinearProjector) :
    Set.range P ∩ P.nullSet = {0} := by
  ext x
  simp only [Set.mem_inter_iff, hP.isProjector.mem_range_iff, mem_nullSet_iff,
    Set.mem_singleton_iff]
  exact ⟨fun ⟨h1, h2⟩ ↦ h1 ▸ h2, by rintro rfl; simp⟩

/-- Uniqueness of the decomposition `x = u + v` with `u ∈ Set.range P` and `v ∈ P.nullSet`:
necessarily `u = P x` and `v = x - P x`. -/
theorem eq_of_add_mem_range_nullSet {P : BoundedHomogeneousMap 𝕜 X X}
    (hP : P.IsQuasiLinearProjector) {x u v : X} (hu : u ∈ Set.range P) (hv : v ∈ P.nullSet)
    (huv : x = u + v) : u = P x ∧ v = x - P x := by
  have hu' : u = P x := by
    rw [huv, add_comm, hP.map_add_of_mem_range v hu, mem_nullSet_iff.mp hv, zero_add]
  exact ⟨hu', eq_sub_of_add_eq' (hu' ▸ huv.symm)⟩

/-- Every `x : X` admits a unique decomposition `(u, v)` with `u ∈ Set.range P`, `v ∈ P.nullSet`,
and `x = u + v`, namely `(P x, (id 𝕜 X - P) x)`. -/
theorem existsUnique_add_mem_range_nullSet {P : BoundedHomogeneousMap 𝕜 X X}
    (hP : P.IsQuasiLinearProjector) (x : X) :
    ∃! p : X × X, p.1 ∈ Set.range P ∧ p.2 ∈ P.nullSet ∧ x = p.1 + p.2 := by
  refine ⟨(P x, (id 𝕜 X - P) x), ?_, ?_⟩
  · refine ⟨Set.mem_range_self x, hP.range_id_sub_eq_nullSet ▸ Set.mem_range_self x, ?_⟩
    simp
  · rintro ⟨u, v⟩ ⟨hu, hv, huv⟩
    obtain ⟨rfl, rfl⟩ := hP.eq_of_add_mem_range_nullSet hu hv huv
    rfl

/-- A bounded quasi-linear projector induces the homogeneous direct-sum decomposition
`IsHomogeneousDirectSum (Set.range P) P.nullSet`. -/
theorem isHomogeneousDirectSum {P : BoundedHomogeneousMap 𝕜 X X}
    (hP : P.IsQuasiLinearProjector) : IsHomogeneousDirectSum (Set.range P) P.nullSet :=
  ⟨hP.range_inter_nullSet, fun x ↦
    ⟨P x, Set.mem_range_self x, (id 𝕜 X - P) x,
      hP.range_id_sub_eq_nullSet ▸ Set.mem_range_self x, by simp⟩⟩

/-- The range submodule `hP.rangeSubmodule` of a bounded quasi-linear projector is boundedly
quasi-linearly complemented in `X`. -/
theorem isQuasiLinearComplemented_rangeSubmodule {P : BoundedHomogeneousMap 𝕜 X X}
    (hP : P.IsQuasiLinearProjector) : hP.rangeSubmodule.IsQuasiLinearComplemented :=
  hP.rangeSubmodule.isQuasiLinearComplemented_of_range_eq hP hP.coe_rangeSubmodule.symm

/-- Coset invariance of `id 𝕜 X - P`: `x - y ∈ Set.range P` if and only if
`(id 𝕜 X - P) x = (id 𝕜 X - P) y`. -/
theorem sub_mem_range_iff_id_sub_eq {P : BoundedHomogeneousMap 𝕜 X X}
    (hP : P.IsQuasiLinearProjector) {x y : X} :
    x - y ∈ Set.range P ↔ (id 𝕜 X - P) x = (id 𝕜 X - P) y := by
  constructor
  · intro hz
    have hPx : P x = P y + (x - y) := by
      have hxy : x = y + (x - y) := (add_sub_cancel y x).symm
      calc P x = P (y + (x - y)) := congrArg P hxy
        _ = P y + (x - y) := hP.map_add_of_mem_range y hz
    simp only [sub_apply, id_apply, hPx]
    abel
  · intro heq
    simp only [sub_apply, id_apply] at heq
    have hdiff : x - y = P x - P y := by
      have h := sub_eq_sub_iff_sub_eq_sub.mp heq
      simpa using h
    rw [hdiff]
    exact hP.rangeSubmodule.sub_mem (Set.mem_range_self x) (Set.mem_range_self y)

private lemma norm_id_sub_le_opNorm_mul_norm_mk {P : BoundedHomogeneousMap 𝕜 X X}
    (hP : P.IsQuasiLinearProjector) {V : Submodule 𝕜 X} (hV : Set.range P = (V : Set X))
    (x : X) : ‖(id 𝕜 X - P) x‖ ≤ ‖id 𝕜 X - P‖ * ‖(Submodule.Quotient.mk x : X ⧸ V)‖ := by
  rcases eq_or_lt_of_le (id 𝕜 X - P).opNorm_nonneg with h0 | hpos
  · have hnorm0 : ‖(id 𝕜 X - P) x‖ = 0 :=
      le_antisymm (by simpa [← h0] using (id 𝕜 X - P).le_opNorm x) (norm_nonneg _)
    rw [hnorm0, ← h0, zero_mul]
  · rw [← div_le_iff₀' hpos]
    refine QuotientAddGroup.le_norm_iff.mpr fun y hy ↦ ?_
    have heq : (id 𝕜 X - P) x = (id 𝕜 X - P) y := by
      refine hP.sub_mem_range_iff_id_sub_eq.mp (hV ▸ ?_)
      have hmk : (Submodule.Quotient.mk x : X ⧸ V) = Submodule.Quotient.mk y := hy.symm
      exact (Submodule.Quotient.eq V).mp hmk
    rw [heq, div_le_iff₀' hpos]
    exact (id 𝕜 X - P).le_opNorm y

/-- Canonical bounded homogeneous quotient right inverse `X ⧸ V → X` induced by a bounded
quasi-linear projector `P` with range `V`, descending `Submodule.Quotient.mk x ↦ (id 𝕜 X - P) x`. -/
noncomputable def quotComplementLift {P : BoundedHomogeneousMap 𝕜 X X}
    (hP : P.IsQuasiLinearProjector) {V : Submodule 𝕜 X} (hV : Set.range P = (V : Set X)) :
    BoundedHomogeneousMap 𝕜 (X ⧸ V) X where
  toFun q := Quotient.liftOn q (fun x ↦ (id 𝕜 X - P) x) fun x y hxy ↦ by
    have hmk : (Submodule.Quotient.mk x : X ⧸ V) = Submodule.Quotient.mk y := Quotient.sound hxy
    exact hP.sub_mem_range_iff_id_sub_eq.mp (hV ▸ (Submodule.Quotient.eq V).mp hmk)
  map_smul' r q := by
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective V q
    change (id 𝕜 X - P) (r • x) = r • (id 𝕜 X - P) x
    exact (id 𝕜 X - P).map_smul r x
  bound' := by
    refine ⟨‖id 𝕜 X - P‖, fun q ↦ ?_⟩
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective V q
    exact hP.norm_id_sub_le_opNorm_mul_norm_mk hV x

/-- Evaluation of `hP.quotComplementLift hV` on a quotient class `Submodule.Quotient.mk x`. -/
@[simp, grind =]
theorem quotComplementLift_mk {P : BoundedHomogeneousMap 𝕜 X X} (hP : P.IsQuasiLinearProjector)
    {V : Submodule 𝕜 X} (hV : Set.range P = (V : Set X)) (x : X) :
    hP.quotComplementLift hV (Submodule.Quotient.mk x) = x - P x :=
  rfl

/-- The quotient lift `hP.quotComplementLift hV` has operator norm at most `‖id 𝕜 X - P‖`. -/
theorem opNorm_quotComplementLift_le {P : BoundedHomogeneousMap 𝕜 X X}
    (hP : P.IsQuasiLinearProjector) {V : Submodule 𝕜 X} (hV : Set.range P = (V : Set X)) :
    ‖hP.quotComplementLift hV‖ ≤ ‖id 𝕜 X - P‖ := by
  refine (hP.quotComplementLift hV).opNorm_le_bound (id 𝕜 X - P).opNorm_nonneg fun q ↦ ?_
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective V q
  simpa using hP.norm_id_sub_le_opNorm_mul_norm_mk hV x

/-- Coarse operator-norm bound `‖hP.quotComplementLift hV‖ ≤ 1 + ‖P‖`. -/
theorem opNorm_quotComplementLift_le_one_add {P : BoundedHomogeneousMap 𝕜 X X}
    (hP : P.IsQuasiLinearProjector) {V : Submodule 𝕜 X} (hV : Set.range P = (V : Set X)) :
    ‖hP.quotComplementLift hV‖ ≤ 1 + ‖P‖ := by
  refine (hP.opNorm_quotComplementLift_le hV).trans ((norm_sub_le (id 𝕜 X) P).trans ?_)
  gcongr
  exact norm_id_le

/-- `hP.quotComplementLift hV` is a right inverse to `Submodule.Quotient.mk : X → X ⧸ V`. -/
theorem mk_quotComplementLift {P : BoundedHomogeneousMap 𝕜 X X} (hP : P.IsQuasiLinearProjector)
    {V : Submodule 𝕜 X} (hV : Set.range P = (V : Set X)) (q : X ⧸ V) :
    (Submodule.Quotient.mk (hP.quotComplementLift hV q) : X ⧸ V) = q := by
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective V q
  rw [quotComplementLift_mk, Submodule.Quotient.eq]
  have hmem : -P x ∈ V := by
    rw [← SetLike.mem_coe, ← hV]
    exact ⟨-P x, by rw [P.map_neg, hP.isProjector.apply_self]⟩
  simpa [sub_sub_cancel_left] using hmem

end Seminormed

section Normed

variable {𝕜 X : Type*} [NormedField 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- The range of a bounded quasi-linear projector on a normed space is closed (without assuming
global continuity of `P`). -/
theorem isClosed_range {P : BoundedHomogeneousMap 𝕜 X X} (hP : P.IsQuasiLinearProjector) :
    IsClosed (Set.range P) := by
  rw [← closure_subset_iff_isClosed]
  intro x hx
  refine hP.isProjector.mem_range_iff.mpr ?_
  rw [← sub_eq_zero, ← norm_eq_zero]
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (norm_nonneg _)
  rw [zero_add]
  have hPpos : 0 < ‖P‖ + 1 := add_pos_of_nonneg_of_pos P.opNorm_nonneg zero_lt_one
  obtain ⟨z, hz_mem, hz_dist⟩ :=
    Metric.mem_closure_iff.mp hx (ε / (‖P‖ + 1)) (div_pos hε hPpos)
  have hzx : ‖x - z‖ < ε / (‖P‖ + 1) := by simpa [dist_eq_norm] using hz_dist
  have hPx : P x - z = P (x - z) := (hP.map_sub_of_mem_range x hz_mem).symm
  calc ‖P x - x‖ = ‖(P x - z) + (z - x)‖ := by abel_nf
    _ ≤ ‖P x - z‖ + ‖z - x‖ := norm_add_le _ _
    _ = ‖P (x - z)‖ + ‖x - z‖ := by rw [hPx, norm_sub_rev]
    _ ≤ ‖P‖ * ‖x - z‖ + 1 * ‖x - z‖ := add_le_add (P.le_opNorm _) (by rw [one_mul])
    _ = (‖P‖ + 1) * ‖x - z‖ := (add_mul _ _ _).symm
    _ ≤ (‖P‖ + 1) * (ε / (‖P‖ + 1)) := mul_le_mul_of_nonneg_left hzx.le hPpos.le
    _ = ε := mul_div_cancel₀ ε hPpos.ne'

end Normed

end BoundedHomogeneousMap.IsQuasiLinearProjector

namespace Submodule

/-- Every boundedly quasi-linearly complemented subspace of a normed space is closed. -/
theorem IsQuasiLinearComplemented.isClosed {𝕜 X : Type*} [NormedField 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] {V : Submodule 𝕜 X}
    (hV : V.IsQuasiLinearComplemented) : IsClosed (V : Set X) := by
  obtain ⟨P, hP, hPV⟩ := hV
  exact hPV ▸ hP.isClosed_range

/-! ### Chebyshev metric projections as bounded quasi-linear projectors -/

section ChebyshevProjector

variable {𝕜 X : Type*} [NormedField 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- Every Chebyshev submodule `V` of a normed space `X` is closed. -/
theorem isClosed_of_isChebyshev (V : Submodule 𝕜 X) (hV : NormedSpace.IsChebyshev (V : Set X)) :
    IsClosed (V : Set X) :=
  hV.isClosed

/-- The Chebyshev metric projection onto a Chebyshev submodule `V : Submodule 𝕜 X` bundled as a
`BoundedHomogeneousMap 𝕜 X X`. -/
noncomputable def chebyshevHomogeneousProj (V : Submodule 𝕜 X)
    (hV : NormedSpace.IsChebyshev (V : Set X)) : BoundedHomogeneousMap 𝕜 X X where
  toFun := NormedSpace.chebyshevProj hV
  map_smul' := V.chebyshevProj_smul hV
  bound' := ⟨2, fun x ↦ by simpa using V.norm_chebyshevProj_sub_le hV x V.zero_mem⟩

/-- Evaluation formula for `Submodule.chebyshevHomogeneousProj`. -/
@[simp, grind =]
theorem chebyshevHomogeneousProj_apply (V : Submodule 𝕜 X)
    (hV : NormedSpace.IsChebyshev (V : Set X)) (x : X) :
    V.chebyshevHomogeneousProj hV x = NormedSpace.chebyshevProj hV x :=
  rfl

/-- Every element of `V` is fixed by `V.chebyshevHomogeneousProj hV`. -/
theorem chebyshevHomogeneousProj_eq_self_of_mem (V : Submodule 𝕜 X)
    (hV : NormedSpace.IsChebyshev (V : Set X)) {x : X} (hx : x ∈ V) :
    V.chebyshevHomogeneousProj hV x = x :=
  V.chebyshevProj_eq_self_of_mem hV hx

/-- The range of `V.chebyshevHomogeneousProj hV` coincides with `(V : Set X)`. -/
theorem range_chebyshevHomogeneousProj (V : Submodule 𝕜 X)
    (hV : NormedSpace.IsChebyshev (V : Set X)) :
    Set.range (V.chebyshevHomogeneousProj hV) = (V : Set X) := by
  ext x
  exact ⟨by rintro ⟨y, rfl⟩; exact NormedSpace.chebyshevProj_mem hV y,
    fun hx ↦ ⟨x, V.chebyshevHomogeneousProj_eq_self_of_mem hV hx⟩⟩

/-- The Chebyshev metric projection onto a Chebyshev submodule is a bounded quasi-linear
projector. -/
theorem isQuasiLinearProjector_chebyshevHomogeneousProj (V : Submodule 𝕜 X)
    (hV : NormedSpace.IsChebyshev (V : Set X)) :
    (V.chebyshevHomogeneousProj hV).IsQuasiLinearProjector := by
  rw [BoundedHomogeneousMap.isQuasiLinearProjector_iff]
  refine ⟨BoundedHomogeneousMap.isProjector_iff.mpr (V.chebyshevProj_idem hV), ?_⟩
  rw [V.range_chebyshevHomogeneousProj hV]
  intro x z hz
  simpa [V.chebyshevProj_eq_self_of_mem hV hz] using V.chebyshevProj_add_mem hV x hz

/-- Universal nonexpansive bound `‖id 𝕜 X - V.chebyshevHomogeneousProj hV‖ ≤ 1`. -/
theorem opNorm_id_sub_chebyshevHomogeneousProj_le_one (V : Submodule 𝕜 X)
    (hV : NormedSpace.IsChebyshev (V : Set X)) :
    ‖BoundedHomogeneousMap.id 𝕜 X - V.chebyshevHomogeneousProj hV‖ ≤ 1 := by
  refine BoundedHomogeneousMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  simpa using NormedSpace.norm_sub_chebyshevProj_le hV x V.zero_mem

/-- Universal operator-norm bound `‖V.chebyshevHomogeneousProj hV‖ ≤ 2`. -/
theorem opNorm_chebyshevHomogeneousProj_le_two (V : Submodule 𝕜 X)
    (hV : NormedSpace.IsChebyshev (V : Set X)) :
    ‖V.chebyshevHomogeneousProj hV‖ ≤ 2 := by
  refine BoundedHomogeneousMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
  simpa using V.norm_chebyshevProj_sub_le hV x V.zero_mem

/-- Characterization of the null set of `V.chebyshevHomogeneousProj hV`:
`x` lies in the null set if and only if `‖x‖ = Metric.infDist x (V : Set X)`. -/
theorem nullSet_chebyshevHomogeneousProj (V : Submodule 𝕜 X)
    (hV : NormedSpace.IsChebyshev (V : Set X)) :
    (V.chebyshevHomogeneousProj hV).nullSet = {x : X | ‖x‖ = Metric.infDist x (V : Set X)} := by
  ext x
  rw [BoundedHomogeneousMap.mem_nullSet_iff, chebyshevHomogeneousProj_apply,
    NormedSpace.chebyshevProj_eq_iff hV, NormedSpace.mem_metricProjSet_iff_norm_sub_eq_infDist]
  simp [V.zero_mem]

/-- Every Chebyshev submodule `V` of a normed space is boundedly quasi-linearly complemented. -/
theorem isQuasiLinearComplemented_of_isChebyshev (V : Submodule 𝕜 X)
    (hV : NormedSpace.IsChebyshev (V : Set X)) : V.IsQuasiLinearComplemented :=
  V.isQuasiLinearComplemented_of_range_eq (V.isQuasiLinearProjector_chebyshevHomogeneousProj hV)
    (V.range_chebyshevHomogeneousProj hV)

/-- A Chebyshev submodule `V` forms a homogeneous direct sum with the null set of its Chebyshev
metric projection. -/
theorem isHomogeneousDirectSum_chebyshev (V : Submodule 𝕜 X)
    (hV : NormedSpace.IsChebyshev (V : Set X)) :
    IsHomogeneousDirectSum (V : Set X) (V.chebyshevHomogeneousProj hV).nullSet := by
  rw [← V.range_chebyshevHomogeneousProj hV]
  exact (V.isQuasiLinearProjector_chebyshevHomogeneousProj hV).isHomogeneousDirectSum

end ChebyshevProjector

end Submodule

/-! ### Concrete nonlinear bounded quasi-linear projector on `EuclideanSpace ℝ (Fin 3)` -/

namespace BoundedHomogeneousMap

section Witness

private lemma sq_cubicRatio_le (a b : ℝ) [Decidable (a = 0 ∧ b = 0)] :
    (if a = 0 ∧ b = 0 then (0 : ℝ) else a ^ 3 / (a ^ 2 + b ^ 2)) ^ 2 ≤ a ^ 2 + b ^ 2 := by
  by_cases hab : a = 0 ∧ b = 0
  · rcases hab with ⟨rfl, rfl⟩
    simp
  · have hpos : 0 < a ^ 2 + b ^ 2 := by
      rcases not_and_or.mp hab with ha | hb
      · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero ha) (sq_nonneg b)
      · exact add_pos_of_nonneg_of_pos (sq_nonneg a) (sq_pos_of_ne_zero hb)
    have hle : a ^ 2 ≤ a ^ 2 + b ^ 2 := le_add_of_nonneg_right (sq_nonneg b)
    have hdiv : a ^ 2 / (a ^ 2 + b ^ 2) ≤ 1 := (div_le_one hpos).mpr hle
    have hdiv_nonneg : 0 ≤ a ^ 2 / (a ^ 2 + b ^ 2) := div_nonneg (sq_nonneg a) hpos.le
    simp only [hab, ↓reduceIte, div_pow]
    have hpow : (a ^ 3) ^ 2 / (a ^ 2 + b ^ 2) ^ 2 = (a ^ 2 / (a ^ 2 + b ^ 2)) ^ 2 * a ^ 2 := by
      rw [div_pow]; ring
    rw [hpow]
    have hsq1 : (a ^ 2 / (a ^ 2 + b ^ 2)) ^ 2 ≤ 1 := by nlinarith
    exact ((mul_le_mul_of_nonneg_right hsq1 (sq_nonneg a)).trans (by rw [one_mul])).trans hle

private lemma sq_sum_fin_three (x : EuclideanSpace ℝ (Fin 3)) :
    x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = ‖x‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, add_assoc]

private lemma norm_single_zero_fin_three :
    ‖EuclideanSpace.single (0 : Fin 3) (1 : ℝ)‖ = 1 :=
  (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 3)).1 0

private lemma norm_cubicProjectorFinThree_apply_le (x : EuclideanSpace ℝ (Fin 3))
    [Decidable (x 1 = 0 ∧ x 2 = 0)] :
    ‖(x 0 + if x 1 = 0 ∧ x 2 = 0 then 0 else x 1 ^ 3 / (x 1 ^ 2 + x 2 ^ 2)) •
        EuclideanSpace.single (0 : Fin 3) (1 : ℝ)‖ ≤ Real.sqrt 2 * ‖x‖ := by
  let φ := if x 1 = 0 ∧ x 2 = 0 then (0 : ℝ) else x 1 ^ 3 / (x 1 ^ 2 + x 2 ^ 2)
  have hsq : (x 0 + φ) ^ 2 ≤ (Real.sqrt 2 * ‖x‖) ^ 2 := by
    calc (x 0 + φ) ^ 2
        ≤ 2 * (x 0 ^ 2 + φ ^ 2) := by nlinarith [sq_nonneg (x 0 - φ)]
      _ ≤ 2 * (x 0 ^ 2 + (x 1 ^ 2 + x 2 ^ 2)) := by
          gcongr; exact sq_cubicRatio_le (x 1) (x 2)
      _ = 2 * ‖x‖ ^ 2 := by rw [← add_assoc, sq_sum_fin_three]
      _ = (Real.sqrt 2 * ‖x‖) ^ 2 := by rw [mul_pow, Real.sq_sqrt (by positivity)]
  have hnorm :
      ‖(x 0 + φ) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)‖ = |x 0 + φ| := by
    rw [norm_smul, Real.norm_eq_abs, norm_single_zero_fin_three, mul_one]
  rw [hnorm, ← sq_le_sq₀ (abs_nonneg _) (by positivity), sq_abs]
  exact hsq

/-- Explicit nonlinear bounded quasi-linear projector on `EuclideanSpace ℝ (Fin 3)` sending `x` to
`(x 0 + φ (x 1, x 2)) • e_0`, where `φ (a, b) = a ^ 3 / (a ^ 2 + b ^ 2)` off `(0, 0)` and
`φ (0, 0) = 0`. -/
noncomputable def cubicProjectorFinThree :
    BoundedHomogeneousMap ℝ (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) where
  toFun x := by
    classical
    exact (x 0 + if x 1 = 0 ∧ x 2 = 0 then 0 else x 1 ^ 3 / (x 1 ^ 2 + x 2 ^ 2)) •
      EuclideanSpace.single 0 1
  map_smul' r x := by
    classical
    simp only [PiLp.smul_apply, smul_eq_mul, smul_smul]
    congr 1
    by_cases hr : r = 0
    · subst hr; simp
    · by_cases hx : x 1 = 0 ∧ x 2 = 0
      · rcases hx with ⟨h1, h2⟩; simp [h1, h2]
      · have hrx : ¬ (r * x 1 = 0 ∧ r * x 2 = 0) := fun ⟨h1, h2⟩ ↦
          hx ⟨(mul_eq_zero.mp h1).resolve_left hr, (mul_eq_zero.mp h2).resolve_left hr⟩
        have hden : x 1 ^ 2 + x 2 ^ 2 ≠ 0 := fun h ↦ by
          have h1 : x 1 ^ 2 = 0 :=
            le_antisymm (h ▸ le_add_of_nonneg_right (sq_nonneg (x 2))) (sq_nonneg (x 1))
          have h2 : x 2 ^ 2 = 0 :=
            le_antisymm (h ▸ le_add_of_nonneg_left (sq_nonneg (x 1))) (sq_nonneg (x 2))
          exact hx ⟨sq_eq_zero_iff.mp h1, sq_eq_zero_iff.mp h2⟩
        simp only [hrx, hx, ↓reduceIte]
        field_simp [hr, hden]
  bound' := by
    classical
    exact ⟨Real.sqrt 2, fun x ↦ by convert norm_cubicProjectorFinThree_apply_le x⟩

/-- Pointwise evaluation formula for `BoundedHomogeneousMap.cubicProjectorFinThree`. -/
theorem cubicProjectorFinThree_apply (x : EuclideanSpace ℝ (Fin 3))
    [Decidable (x 1 = 0 ∧ x 2 = 0)] :
    cubicProjectorFinThree x =
      (x 0 + if x 1 = 0 ∧ x 2 = 0 then 0 else x 1 ^ 3 / (x 1 ^ 2 + x 2 ^ 2)) •
        EuclideanSpace.single 0 1 := by
  by_cases h : x 1 = 0 ∧ x 2 = 0 <;> simp [cubicProjectorFinThree, h]

/-- Simplification of `cubicProjectorFinThree x` when `x 1 = 0` and `x 2 = 0`. -/
@[simp]
theorem cubicProjectorFinThree_apply_yz_zero {x : EuclideanSpace ℝ (Fin 3)}
    (h1 : x 1 = 0) (h2 : x 2 = 0) :
    cubicProjectorFinThree x = x 0 • EuclideanSpace.single 0 1 := by
  classical
  rw [cubicProjectorFinThree_apply, ite_eq_left_iff.mpr (fun h ↦ absurd ⟨h1, h2⟩ h), add_zero]

/-- The range of `cubicProjectorFinThree` is the coordinate line
`ℝ ∙ EuclideanSpace.single (0 : Fin 3) (1 : ℝ)`. -/
theorem range_cubicProjectorFinThree :
    Set.range cubicProjectorFinThree =
      ((ℝ ∙ EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) : Set (EuclideanSpace ℝ (Fin 3))) := by
  ext y
  rw [Set.mem_range, SetLike.mem_coe, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨x, rfl⟩
    classical
    rw [cubicProjectorFinThree_apply]
    exact ⟨_, rfl⟩
  · rintro ⟨t, rfl⟩
    refine ⟨t • EuclideanSpace.single 0 1, ?_⟩
    rw [cubicProjectorFinThree_apply_yz_zero]
    · simp [EuclideanSpace.single]
    · simp [EuclideanSpace.single]
    · simp [EuclideanSpace.single]

/-- `BoundedHomogeneousMap.cubicProjectorFinThree` is a bounded quasi-linear projector. -/
theorem isQuasiLinearProjector_cubicProjectorFinThree :
    cubicProjectorFinThree.IsQuasiLinearProjector := by
  rw [isQuasiLinearProjector_iff, isProjector_iff]
  constructor
  · intro x
    classical
    rw [cubicProjectorFinThree_apply x, cubicProjectorFinThree_apply_yz_zero] <;>
      simp [EuclideanSpace.single]
  · intro x z hz
    rw [range_cubicProjectorFinThree, SetLike.mem_coe, Submodule.mem_span_singleton] at hz
    obtain ⟨t, rfl⟩ := hz
    have hxz0 : (x + t • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) 0 = x 0 + t := by
      simp [EuclideanSpace.single]
    have hxz1 : (x + t • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) 1 = x 1 := by
      simp [EuclideanSpace.single]
    have hxz2 : (x + t • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) 2 = x 2 := by
      simp [EuclideanSpace.single]
    have htz : cubicProjectorFinThree (t • EuclideanSpace.single 0 1) =
        t • EuclideanSpace.single 0 1 := by
      rw [cubicProjectorFinThree_apply_yz_zero] <;> simp [EuclideanSpace.single]
    classical
    rw [cubicProjectorFinThree_apply (x + t • EuclideanSpace.single 0 1),
      cubicProjectorFinThree_apply x, hxz0, hxz1, hxz2, htz, add_right_comm, add_smul]

/-- Operator-norm upper bound `‖BoundedHomogeneousMap.cubicProjectorFinThree‖ ≤ Real.sqrt 2`. -/
theorem opNorm_cubicProjectorFinThree_le_sqrt_two :
    ‖cubicProjectorFinThree‖ ≤ Real.sqrt 2 := by
  refine cubicProjectorFinThree.opNorm_le_bound (Real.sqrt_nonneg 2) fun x ↦ ?_
  classical
  rw [cubicProjectorFinThree_apply]
  exact norm_cubicProjectorFinThree_apply_le x

/-- `BoundedHomogeneousMap.cubicProjectorFinThree` is genuinely nonlinear (not additive). -/
theorem not_additive_cubicProjectorFinThree :
    ¬ ∀ x y : EuclideanSpace ℝ (Fin 3),
      cubicProjectorFinThree (x + y) = cubicProjectorFinThree x + cubicProjectorFinThree y := by
  intro hadd
  let e₁ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 1 1
  let e₂ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 2 1
  have h_eq := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) (hadd e₁ e₂)
  classical
  rw [PiLp.add_apply, cubicProjectorFinThree_apply, cubicProjectorFinThree_apply,
    cubicProjectorFinThree_apply] at h_eq
  simp [e₁, e₂, EuclideanSpace.single] at h_eq

end Witness

end BoundedHomogeneousMap

end
