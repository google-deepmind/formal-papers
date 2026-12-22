module

public import Mathlib.Algebra.DirectSum.Decomposition
public import Mathlib.LinearAlgebra.Quotient.Defs

import Mathlib.LinearAlgebra.Quotient.Basic
import TauCeti.Algebra.DirectSum.Internal
import TauCeti.LinearAlgebra.Submodule.Independent

/-!
# Induced Decompositions on Homogeneous Submodules and Quotients

Given an internal direct-sum decomposition of an `R`-module `M` by `R`-submodules `ℳ i` and an
`S`-submodule `U` of `M` under a compatible scalar tower (`IsScalarTower R S M`), this file
constructs the restricted `R`-submodule pieces `Submodule.homogeneousPiece ℳ U i` on `U` and the
projected `R`-submodule pieces `Submodule.quotientHomogeneousPiece ℳ U i` on `M ⧸ U`, together with
their canonical piece-by-piece and direct-sum `R`-linear equivalences when `U` is homogeneous.

## Main declarations

- `Submodule.homogeneousPiece`: the degree-`i` `R`-submodule `{u ∈ U | (u : M) ∈ ℳ i}` of `U`.
- `Submodule.homogeneousPieceEquiv`: computable `R`-linear equivalence between
  `U.homogeneousPiece ℳ i` and `↥(U.restrictScalars R ⊓ ℳ i)`.
- `DirectSum.isInternal_homogeneousPiece`: internal direct-sum property of
  `Submodule.homogeneousPiece ℳ U` when `U` is homogeneous.
- `DirectSum.Decomposition.submodule`: `DirectSum.Decomposition` instance constructor on
  `Submodule.homogeneousPiece ℳ U`.
- `DirectSum.coe_decompose_homogeneousPiece`: compatibility of the submodule decomposition with the
  ambient decomposition.
- `DirectSum.decomposeSubmoduleLinearEquiv`: `R`-linear equivalence
  `U ≃ₗ[R] ⨁ i, ↥(U.restrictScalars R ⊓ ℳ i)` for homogeneous `U`.
- `Submodule.quotientHomogeneousPiece`: the `i`-th `R`-submodule
  `(ℳ i).map (U.mkQ.restrictScalars R)` of `M ⧸ U`.
- `Submodule.quotientHomogeneousPieceEquiv`: unconditional `R`-linear equivalence
  `(ℳ i ⧸ (U.restrictScalars R).comap (ℳ i).subtype) ≃ₗ[R] U.quotientHomogeneousPiece ℳ i`.
- `DirectSum.isInternal_quotientHomogeneousPiece`: internal direct-sum property of
  `Submodule.quotientHomogeneousPiece ℳ U` over a ring `R` when `U` is homogeneous.
- `DirectSum.Decomposition.quotient`: `DirectSum.Decomposition` instance constructor on
  `Submodule.quotientHomogeneousPiece ℳ U`.
- `DirectSum.coe_decompose_quotientHomogeneousPiece_mk`: compatibility of the quotient decomposition
  with the quotient map `M → M ⧸ U`.
- `DirectSum.quotientDecomposeLinearEquiv`: `R`-linear equivalence
  `(M ⧸ U) ≃ₗ[R] ⨁ i, (ℳ i ⧸ (U.restrictScalars R).comap (ℳ i).subtype)` for homogeneous `U`.

- `DirectSum.nonvacuous_quotientDecomposeLinearEquiv_intProd`: non-vacuity witness on `ℤ × ℤ`
  modulo `2ℤ × 3ℤ` exercising both `decomposeSubmoduleLinearEquiv` and
  `quotientDecomposeLinearEquiv`.

## References

* Ismail Laraiedh, Sergei Silvestrov, *Admissible Hom-Novikov-Poisson and Hom-Gelfand-Dorfman
  color Hom-algebras*, arXiv:2205.03723 (2022) (source licensed under CC BY 4.0).
-/

public section

open scoped DirectSum

namespace Submodule

section HomogeneousPiece

variable {R S M ι : Type*} [Semiring R] [Semiring S] [SMul R S]
  [AddCommMonoid M] [Module R M] [Module S M] [IsScalarTower R S M]

/-- Given a family `ℳ` of `R`-submodules of an additive commutative monoid `M` and an `S`-submodule
`U` of `M` under a scalar tower, `Submodule.homogeneousPiece ℳ U i` is the degree-`i` `R`-submodule
`{u ∈ U | (u : M) ∈ ℳ i}` of `U`, defined as the preimage of `ℳ i` under the scalar-restricted
inclusion `U →ₗ[R] M`. -/
def homogeneousPiece (ℳ : ι → Submodule R M) (U : Submodule S M) (i : ι) : Submodule R U :=
  (ℳ i).comap (U.subtype.restrictScalars R)

/-- Definitional characterization of `Submodule.homogeneousPiece` as the preimage of `ℳ i` along
`U.subtype.restrictScalars R`. -/
theorem homogeneousPiece_def (ℳ : ι → Submodule R M) (U : Submodule S M) (i : ι) :
    U.homogeneousPiece ℳ i = (ℳ i).comap (U.subtype.restrictScalars R) :=
  (rfl)

/-- An element `u : U` belongs to `U.homogeneousPiece ℳ i` if and only if `(u : M) ∈ ℳ i`. -/
@[simp, grind =]
theorem mem_homogeneousPiece_iff {ℳ : ι → Submodule R M} {U : Submodule S M} {i : ι} {u : U} :
    u ∈ U.homogeneousPiece ℳ i ↔ (u : M) ∈ ℳ i :=
  Iff.rfl

/-- Computable `R`-linear equivalence between the degree-`i` piece `U.homogeneousPiece ℳ i` inside
`U` and the intersection `(U.restrictScalars R) ⊓ ℳ i` inside `M`. -/
def homogeneousPieceEquiv (ℳ : ι → Submodule R M) (U : Submodule S M) (i : ι) :
    U.homogeneousPiece ℳ i ≃ₗ[R] ↥(U.restrictScalars R ⊓ ℳ i) where
  toFun u := ⟨(u : M), ⟨u.val.property, mem_homogeneousPiece_iff.mp u.property⟩⟩
  invFun x := ⟨⟨(x : M), x.property.1⟩, mem_homogeneousPiece_iff.mpr x.property.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

/-- Applying `Submodule.homogeneousPieceEquiv` preserves the underlying element of `M`. -/
@[simp, grind =]
theorem homogeneousPieceEquiv_apply (ℳ : ι → Submodule R M) (U : Submodule S M) (i : ι)
    (u : U.homogeneousPiece ℳ i) :
    (U.homogeneousPieceEquiv ℳ i u : M) = ((u : U) : M) :=
  (rfl)

/-- Applying the inverse of `Submodule.homogeneousPieceEquiv` preserves the underlying element of
`M`. -/
@[simp, grind =]
theorem homogeneousPieceEquiv_symm_apply (ℳ : ι → Submodule R M) (U : Submodule S M) (i : ι)
    (x : ↥(U.restrictScalars R ⊓ ℳ i)) :
    (((U.homogeneousPieceEquiv ℳ i).symm x : U) : M) = (x : M) :=
  (rfl)

end HomogeneousPiece

section QuotientHomogeneousPiece

variable {R S M ι : Type*} [Semiring R] [Ring S] [SMul R S]
  [AddCommGroup M] [Module R M] [Module S M] [IsScalarTower R S M]

/-- Given a family `ℳ` of `R`-submodules of `M` and an `S`-submodule `U` of `M` under a scalar
tower, `Submodule.quotientHomogeneousPiece ℳ U i` is the image of `ℳ i` in `M ⧸ U` under the
scalar-restricted quotient projection `M →ₗ[R] M ⧸ U`. -/
def quotientHomogeneousPiece (ℳ : ι → Submodule R M) (U : Submodule S M) (i : ι) :
    Submodule R (M ⧸ U) :=
  (ℳ i).map (U.mkQ.restrictScalars R)

/-- Definitional characterization of `Submodule.quotientHomogeneousPiece` as the image of `ℳ i`
along `U.mkQ.restrictScalars R`. -/
theorem quotientHomogeneousPiece_def (ℳ : ι → Submodule R M) (U : Submodule S M) (i : ι) :
    U.quotientHomogeneousPiece ℳ i = (ℳ i).map (U.mkQ.restrictScalars R) :=
  (rfl)

/-- A coset `q : M ⧸ U` belongs to `U.quotientHomogeneousPiece ℳ i` if and only if it is the image
of some representative `x ∈ ℳ i`. -/
@[simp, grind =]
theorem mem_quotientHomogeneousPiece_iff {ℳ : ι → Submodule R M} {U : Submodule S M} {i : ι}
    {q : M ⧸ U} :
    q ∈ U.quotientHomogeneousPiece ℳ i ↔ ∃ x ∈ ℳ i, Submodule.Quotient.mk x = q :=
  Submodule.mem_map

/-- If `x ∈ ℳ i`, then its coset in `M ⧸ U` belongs to `U.quotientHomogeneousPiece ℳ i`. -/
theorem mk_mem_quotientHomogeneousPiece (ℳ : ι → Submodule R M) (U : Submodule S M) {i : ι}
    {x : M} (hx : x ∈ ℳ i) :
    (Submodule.Quotient.mk x : M ⧸ U) ∈ U.quotientHomogeneousPiece ℳ i :=
  ⟨x, hx, rfl⟩

end QuotientHomogeneousPiece

section QuotientHomogeneousPieceEquiv

variable {R S M ι : Type*} [Ring R] [Ring S] [SMul R S]
  [AddCommGroup M] [Module R M] [Module S M] [IsScalarTower R S M]

private def quotientHomogeneousPieceTo (ℳ : ι → Submodule R M) (U : Submodule S M) (i : ι) :
    (ℳ i ⧸ (U.restrictScalars R).comap (ℳ i).subtype) →ₗ[R] quotientHomogeneousPiece ℳ U i :=
  ((U.restrictScalars R).comap (ℳ i).subtype).liftQ
    (((U.mkQ.restrictScalars R).comp (ℳ i).subtype).codRestrict
      (quotientHomogeneousPiece ℳ U i) fun x ↦ ⟨x, x.property, rfl⟩)
    fun _ hx ↦ LinearMap.mem_ker.mpr <| Subtype.ext <| (Submodule.Quotient.mk_eq_zero U).mpr hx

/-- Canonical `R`-linear equivalence between `ℳ i ⧸ ((U.restrictScalars R).comap (ℳ i).subtype)`
and the quotient piece `U.quotientHomogeneousPiece ℳ i`, sending `x + (U ∩ ℳ i)` to `x + U`
for any (not necessarily homogeneous) `S`-submodule `U` of `M`. -/
noncomputable def quotientHomogeneousPieceEquiv (ℳ : ι → Submodule R M) (U : Submodule S M)
    (i : ι) :
    (ℳ i ⧸ (U.restrictScalars R).comap (ℳ i).subtype) ≃ₗ[R] quotientHomogeneousPiece ℳ U i :=
  LinearEquiv.ofBijective (quotientHomogeneousPieceTo ℳ U i)
    ⟨LinearMap.ker_eq_bot.mp <| Submodule.ker_liftQ_eq_bot _ _ _ fun _ hx ↦
        (Submodule.Quotient.mk_eq_zero U).mp (congrArg Subtype.val (LinearMap.mem_ker.mp hx)),
     by
      rintro ⟨_, x, hx, rfl⟩
      exact ⟨Submodule.Quotient.mk ⟨x, hx⟩, rfl⟩⟩

/-- Evaluating `Submodule.quotientHomogeneousPieceEquiv` on the class of `x : ℳ i` gives the
ambient coset `(x : M) + U`. -/
@[simp, grind =]
theorem coe_quotientHomogeneousPieceEquiv_mk (ℳ : ι → Submodule R M) (U : Submodule S M)
    (i : ι) (x : ℳ i) :
    (quotientHomogeneousPieceEquiv ℳ U i (Submodule.Quotient.mk x) : M ⧸ U) =
      Submodule.Quotient.mk (x : M) :=
  (rfl)

/-- Evaluating the inverse of `Submodule.quotientHomogeneousPieceEquiv` on the coset of an element
`x ∈ ℳ i` recovers the class of `⟨x, hx⟩` modulo `(U.restrictScalars R).comap (ℳ i).subtype`. -/
@[simp, grind =]
theorem quotientHomogeneousPieceEquiv_symm_mk (ℳ : ι → Submodule R M) (U : Submodule S M)
    (i : ι) {x : M} (hx : x ∈ ℳ i) :
    (quotientHomogeneousPieceEquiv ℳ U i).symm
      ⟨Submodule.Quotient.mk x, mk_mem_quotientHomogeneousPiece ℳ U hx⟩ =
      Submodule.Quotient.mk ⟨x, hx⟩ :=
  (LinearEquiv.symm_apply_eq _).mpr <| Subtype.ext <|
    (coe_quotientHomogeneousPieceEquiv_mk ℳ U i ⟨x, hx⟩).symm

end QuotientHomogeneousPieceEquiv

end Submodule

namespace DirectSum

section SubmoduleDecomposition

variable {R S M ι : Type*} [Semiring R] [Semiring S] [SMul R S]
  [AddCommMonoid M] [Module R M] [Module S M] [IsScalarTower R S M]
  [DecidableEq ι] (ℳ : ι → Submodule R M) [Decomposition ℳ]

/-- If `U` is an `S`-submodule of `M` that is homogeneous with respect to an internal `R`-module
decomposition `ℳ`, then the restricted pieces `Submodule.homogeneousPiece ℳ U` form an internal
direct-sum decomposition of `U` over `R`. -/
theorem isInternal_homogeneousPiece (U : Submodule S M) (hU : SetLike.IsHomogeneous ℳ U) :
    IsInternal (Submodule.homogeneousPiece ℳ U) :=
  TauCeti.DirectSum.isInternal_comap ℳ (Submodule.homogeneousPiece ℳ U)
    (U.subtype.restrictScalars R) Subtype.val_injective
    (fun _ _ ↦ Submodule.mem_homogeneousPiece_iff)
    fun i u ↦ ⟨⟨(decompose ℳ (u : M) i : M), hU i u.property⟩, rfl⟩

/-- Induced `DirectSum.Decomposition` of a homogeneous `S`-submodule `U` into its `R`-submodule
pieces `Submodule.homogeneousPiece ℳ U`. -/
@[instance_reducible]
noncomputable def Decomposition.submodule (U : Submodule S M)
    (hU : SetLike.IsHomogeneous ℳ U) :
    Decomposition (Submodule.homogeneousPiece ℳ U) :=
  (isInternal_homogeneousPiece ℳ U hU).chooseDecomposition

/-- For any internal decomposition of `U` into `Submodule.homogeneousPiece ℳ U`, the degree-`i`
component of `u : U` coincides in `M` with the ambient degree-`i` component of `(u : M)`. -/
@[simp, grind =]
theorem coe_decompose_homogeneousPiece (U : Submodule S M)
    [Decomposition (Submodule.homogeneousPiece ℳ U)] (u : U) (i : ι) :
    ((decompose (Submodule.homogeneousPiece ℳ U) u i : U) : M) =
      (decompose ℳ (u : M) i : M) :=
  TauCeti.DirectSum.map_decompose_restrict ℳ (Submodule.homogeneousPiece ℳ U)
    (U.subtype.restrictScalars R) (fun _ _ ↦ Submodule.mem_homogeneousPiece_iff.mp) i u

/-- Canonical `R`-linear equivalence `U ≃ₗ[R] ⨁ i, ↥(U.restrictScalars R ⊓ ℳ i)` induced on a
homogeneous `S`-submodule `U` of `M`. -/
noncomputable def decomposeSubmoduleLinearEquiv (U : Submodule S M)
    (hU : SetLike.IsHomogeneous ℳ U) :
    U ≃ₗ[R] ⨁ i, ↥(U.restrictScalars R ⊓ ℳ i) :=
  let _ : Decomposition (Submodule.homogeneousPiece ℳ U) := Decomposition.submodule ℳ U hU
  (decomposeLinearEquiv (Submodule.homogeneousPiece ℳ U)).trans
    (congrLinearEquiv (Submodule.homogeneousPieceEquiv ℳ U))

/-- The degree-`i` component of `decomposeSubmoduleLinearEquiv ℳ U hU u` equals the ambient
degree-`i` projection `decompose ℳ (u : M) i` in `M`. -/
@[simp, grind =]
theorem decomposeSubmoduleLinearEquiv_apply (U : Submodule S M)
    (hU : SetLike.IsHomogeneous ℳ U) (u : U) (i : ι) :
    ((decomposeSubmoduleLinearEquiv ℳ U hU u i : ↥(U.restrictScalars R ⊓ ℳ i)) : M) =
      (decompose ℳ (u : M) i : M) := by
  let _ : Decomposition (Submodule.homogeneousPiece ℳ U) := Decomposition.submodule ℳ U hU
  simp [decomposeSubmoduleLinearEquiv, coe_congrLinearEquiv, decomposeLinearEquiv_apply]

/-- The inverse of `decomposeSubmoduleLinearEquiv` sends a degree-`i` summand `x` to `(x : M)` in
`U`. -/
@[simp, grind =]
theorem decomposeSubmoduleLinearEquiv_symm_lof (U : Submodule S M)
    (hU : SetLike.IsHomogeneous ℳ U) (i : ι) (x : ↥(U.restrictScalars R ⊓ ℳ i)) :
    ((decomposeSubmoduleLinearEquiv ℳ U hU).symm
      (lof R ι (fun i ↦ ↥(U.restrictScalars R ⊓ ℳ i)) i x) : M) = (x : M) := by
  let _ : Decomposition (Submodule.homogeneousPiece ℳ U) := Decomposition.submodule ℳ U hU
  have hsymm :
      (congrLinearEquiv (Submodule.homogeneousPieceEquiv ℳ U)).symm
        (lof R ι (fun i ↦ ↥(U.restrictScalars R ⊓ ℳ i)) i x) =
      lof R ι (fun i ↦ Submodule.homogeneousPiece ℳ U i) i
        ((Submodule.homogeneousPieceEquiv ℳ U i).symm x) := by
    change lmap (fun j ↦ (Submodule.homogeneousPieceEquiv ℳ U j).symm.toLinearMap)
      (lof R ι (fun i ↦ ↥(U.restrictScalars R ⊓ ℳ i)) i x) = _
    rw [lmap_lof]
    rfl
  simp [decomposeSubmoduleLinearEquiv, hsymm]

end SubmoduleDecomposition

section QuotientDecompositionProjection

variable {R S M ι : Type*} [Semiring R] [Ring S] [SMul R S]
  [AddCommGroup M] [Module R M] [Module S M] [IsScalarTower R S M]
  [DecidableEq ι] (ℳ : ι → Submodule R M) [Decomposition ℳ]

/-- Any internal decomposition of `M ⧸ U` into `Submodule.quotientHomogeneousPiece ℳ U` commutes
with the quotient projection `M → M ⧸ U`. -/
@[simp, grind =]
theorem coe_decompose_quotientHomogeneousPiece_mk (U : Submodule S M)
    [Decomposition (Submodule.quotientHomogeneousPiece ℳ U)] (x : M) (i : ι) :
    (decompose (Submodule.quotientHomogeneousPiece ℳ U)
      (Submodule.Quotient.mk x : M ⧸ U) i : M ⧸ U) =
      Submodule.Quotient.mk (decompose ℳ x i : M) :=
  (map_decompose_shift ℳ (Submodule.quotientHomogeneousPiece ℳ U)
    (U.mkQ.restrictScalars R).toAddMonoidHom id Function.injective_id
    (fun _ _ hx ↦ Submodule.mk_mem_quotientHomogeneousPiece ℳ U hx) i x).symm

end QuotientDecompositionProjection

section QuotientDecomposition

variable {R S M ι : Type*} [Ring R] [Ring S] [SMul R S]
  [AddCommGroup M] [Module R M] [Module S M] [IsScalarTower R S M]
  [DecidableEq ι] (ℳ : ι → Submodule R M) [Decomposition ℳ]

/-- Over a ring `R`, if `U` is a homogeneous `S`-submodule of `M` with respect to an internal
`R`-submodule decomposition `ℳ`, then the quotient pieces `Submodule.quotientHomogeneousPiece ℳ U`
form an internal direct-sum decomposition of `M ⧸ U` over `R`. -/
theorem isInternal_quotientHomogeneousPiece (U : Submodule S M)
    (hU : SetLike.IsHomogeneous ℳ U) :
    IsInternal (Submodule.quotientHomogeneousPiece ℳ U) := by
  refine isInternal_submodule_of_iSupIndep_of_iSup_eq_top ?_ ?_
  · refine _root_.iSupIndep.map_of_ker_inf_iSup_le
      (Decomposition.isInternal ℳ).submodule_iSupIndep (U.mkQ.restrictScalars R) fun m hm ↦ ?_
    classical
    have hmU : m ∈ U := by
      simpa [LinearMap.mem_ker] using hm.1
    rw [← sum_support_decompose ℳ m]
    refine Submodule.sum_mem _ fun i _ ↦ Submodule.mem_iSup_of_mem i ⟨?_,
      (decompose ℳ m i).property⟩
    simpa [LinearMap.mem_ker] using hU i hmU
  · change ⨆ i, (ℳ i).map (U.mkQ.restrictScalars R) = ⊤
    rw [← Submodule.map_iSup, (Decomposition.isInternal ℳ).submodule_iSup_eq_top,
      Submodule.map_top, LinearMap.range_eq_top]
    exact U.mkQ_surjective

/-- Induced `DirectSum.Decomposition` of `M ⧸ U` into `Submodule.quotientHomogeneousPiece ℳ U` when
`U` is homogeneous with respect to `ℳ`. -/
@[instance_reducible]
noncomputable def Decomposition.quotient (U : Submodule S M)
    (hU : SetLike.IsHomogeneous ℳ U) :
    Decomposition (Submodule.quotientHomogeneousPiece ℳ U) :=
  (isInternal_quotientHomogeneousPiece ℳ U hU).chooseDecomposition

/-- Canonical graded quotient `R`-linear equivalence
`(M ⧸ U) ≃ₗ[R] ⨁ i, (ℳ i ⧸ (U.restrictScalars R).comap (ℳ i).subtype)` for a homogeneous
`S`-submodule `U` of `M`. -/
noncomputable def quotientDecomposeLinearEquiv (U : Submodule S M)
    (hU : SetLike.IsHomogeneous ℳ U) :
    (M ⧸ U) ≃ₗ[R] ⨁ i, (ℳ i ⧸ (U.restrictScalars R).comap (ℳ i).subtype) :=
  let _ : Decomposition (Submodule.quotientHomogeneousPiece ℳ U) := Decomposition.quotient ℳ U hU
  (decomposeLinearEquiv (Submodule.quotientHomogeneousPiece ℳ U)).trans
    (congrLinearEquiv fun i ↦ (Submodule.quotientHomogeneousPieceEquiv ℳ U i).symm)

/-- Evaluating `quotientDecomposeLinearEquiv` on a coset `x + U` yields the coset of the ambient
degree-`i` component `decompose ℳ x i` in degree `i`. -/
@[simp, grind =]
theorem quotientDecomposeLinearEquiv_mk (U : Submodule S M)
    (hU : SetLike.IsHomogeneous ℳ U) (x : M) (i : ι) :
    quotientDecomposeLinearEquiv ℳ U hU (Submodule.Quotient.mk x) i =
      Submodule.Quotient.mk (decompose ℳ x i) := by
  let _ : Decomposition (Submodule.quotientHomogeneousPiece ℳ U) := Decomposition.quotient ℳ U hU
  simp only [quotientDecomposeLinearEquiv, LinearEquiv.trans_apply, coe_congrLinearEquiv,
    lmap_apply, LinearEquiv.coe_toLinearMap, decomposeLinearEquiv_apply]
  rw [LinearEquiv.symm_apply_eq]
  apply Subtype.ext
  rw [coe_decompose_quotientHomogeneousPiece_mk, Submodule.coe_quotientHomogeneousPieceEquiv_mk]

/-- The inverse of `quotientDecomposeLinearEquiv` sends a degree-`i` generator `x + (U ∩ ℳ i)` to
the ambient coset `(x : M) + U`. -/
@[simp, grind =]
theorem quotientDecomposeLinearEquiv_symm_lof (U : Submodule S M)
    (hU : SetLike.IsHomogeneous ℳ U) (i : ι) (x : ℳ i) :
    (quotientDecomposeLinearEquiv ℳ U hU).symm
      (lof R ι (fun i ↦ ℳ i ⧸ (U.restrictScalars R).comap (ℳ i).subtype) i
        (Submodule.Quotient.mk x)) =
      Submodule.Quotient.mk (x : M) := by
  let _ : Decomposition (Submodule.quotientHomogeneousPiece ℳ U) := Decomposition.quotient ℳ U hU
  have hsymm :
      (congrLinearEquiv fun j ↦ (Submodule.quotientHomogeneousPieceEquiv ℳ U j).symm).symm
        (lof R ι (fun j ↦ ℳ j ⧸ (U.restrictScalars R).comap (ℳ j).subtype) i
          (Submodule.Quotient.mk x)) =
      lof R ι (fun j ↦ Submodule.quotientHomogeneousPiece ℳ U j) i
        (Submodule.quotientHomogeneousPieceEquiv ℳ U i (Submodule.Quotient.mk x)) := by
    change lmap (fun j ↦ (Submodule.quotientHomogeneousPieceEquiv ℳ U j).toLinearMap)
      (lof R ι (fun j ↦ ℳ j ⧸ (U.restrictScalars R).comap (ℳ j).subtype) i
        (Submodule.Quotient.mk x)) = _
    rw [lmap_lof]
    rfl
  simp [quotientDecomposeLinearEquiv, hsymm]

end QuotientDecomposition

section NonVacuityWitness

open scoped Pointwise

private def intProdPiece : Bool → Submodule ℤ (ℤ × ℤ)
  | false => (⊤ : Submodule ℤ ℤ).prod ⊥
  | true => (⊥ : Submodule ℤ ℤ).prod ⊤

private theorem isInternal_intProdPiece : IsInternal intProdPiece := by
  rw [isInternal_submodule_iff_isCompl intProdPiece Bool.false_ne_true
    (by ext b; cases b <;> simp)]
  refine ⟨disjoint_iff.mpr ?_, codisjoint_iff.mpr ?_⟩
  · ext ⟨x, y⟩
    simp only [intProdPiece, Submodule.mem_inf, Submodule.mem_prod, Submodule.mem_top,
      Submodule.mem_bot, true_and, Prod.mk_eq_zero, and_comm]
  · ext ⟨x, y⟩
    simp only [Submodule.mem_top, iff_true]
    have hsplit : ((x, y) : ℤ × ℤ) = (x, 0) + (0, y) := by ext <;> simp
    rw [hsplit]
    exact Submodule.add_mem_sup ⟨Submodule.mem_top, rfl⟩ ⟨rfl, Submodule.mem_top⟩

private noncomputable instance instDecompositionIntProdPiece : Decomposition intProdPiece :=
  isInternal_intProdPiece.chooseDecomposition

private def intProdLatticeSubmodule : Submodule ℤ (ℤ × ℤ) :=
  ((2 : ℤ) • (⊤ : Submodule ℤ ℤ)).prod ((3 : ℤ) • (⊤ : Submodule ℤ ℤ))

/-- Non-vacuity witness on the coordinate-axis decomposition of `ℤ × ℤ` and the nontrivial proper
homogeneous lattice submodule `2ℤ × 3ℤ`, verifying that both `decomposeSubmoduleLinearEquiv` and
`quotientDecomposeLinearEquiv` act nontrivially. -/
theorem nonvacuous_quotientDecomposeLinearEquiv_intProd :
    ∃ (ℳ : Bool → Submodule ℤ (ℤ × ℤ)) (hℳ : Decomposition ℳ) (U : Submodule ℤ (ℤ × ℤ))
      (hU : SetLike.IsHomogeneous ℳ U) (u : U),
      let _ := hℳ
      ℳ false = (⊤ : Submodule ℤ ℤ).prod ⊥ ∧
      ℳ true = (⊥ : Submodule ℤ ℤ).prod ⊤ ∧
      U = ((2 : ℤ) • (⊤ : Submodule ℤ ℤ)).prod ((3 : ℤ) • (⊤ : Submodule ℤ ℤ)) ∧
      U ≠ ⊥ ∧ U ≠ ⊤ ∧
      ((decomposeSubmoduleLinearEquiv ℳ U hU u false :
        ↥(U.restrictScalars ℤ ⊓ ℳ false)) : ℤ × ℤ) = (2, 0) ∧
      quotientDecomposeLinearEquiv ℳ U hU (Submodule.Quotient.mk (1, 1)) false ≠ 0 ∧
      quotientDecomposeLinearEquiv ℳ U hU (Submodule.Quotient.mk (1, 1)) true ≠ 0 := by
  have hmem2 : ∀ z : ℤ, z ∈ (2 : ℤ) • (⊤ : Submodule ℤ ℤ) ↔ ∃ k : ℤ, 2 * k = z := by
    intro z
    simp [Submodule.mem_smul_pointwise_iff_exists]
  have hmem3 : ∀ z : ℤ, z ∈ (3 : ℤ) • (⊤ : Submodule ℤ ℤ) ↔ ∃ k : ℤ, 3 * k = z := by
    intro z
    simp [Submodule.mem_smul_pointwise_iff_exists]
  have h1_not2 : (1 : ℤ) ∉ (2 : ℤ) • (⊤ : Submodule ℤ ℤ) := by
    rw [hmem2]
    rintro ⟨k, hk⟩
    omega
  have h1_not3 : (1 : ℤ) ∉ (3 : ℤ) • (⊤ : Submodule ℤ ℤ) := by
    rw [hmem3]
    rintro ⟨k, hk⟩
    omega
  have hdecomp_false : ∀ p : ℤ × ℤ, (decompose intProdPiece p false : ℤ × ℤ) = (p.1, 0) := by
    rintro ⟨a, b⟩
    have ha : ((a, 0) : ℤ × ℤ) ∈ intProdPiece false := ⟨Submodule.mem_top, rfl⟩
    have hb : ((0, b) : ℤ × ℤ) ∈ intProdPiece true := ⟨rfl, Submodule.mem_top⟩
    have hab : ((a, b) : ℤ × ℤ) = (a, 0) + (0, b) := by ext <;> simp
    conv_lhs => rw [hab]
    rw [decompose_add, DirectSum.add_apply, Submodule.coe_add,
      decompose_of_mem_same intProdPiece ha,
      decompose_of_mem_ne intProdPiece hb (by decide), add_zero]
  have hdecomp_true : ∀ p : ℤ × ℤ, (decompose intProdPiece p true : ℤ × ℤ) = (0, p.2) := by
    rintro ⟨a, b⟩
    have ha : ((a, 0) : ℤ × ℤ) ∈ intProdPiece false := ⟨Submodule.mem_top, rfl⟩
    have hb : ((0, b) : ℤ × ℤ) ∈ intProdPiece true := ⟨rfl, Submodule.mem_top⟩
    have hab : ((a, b) : ℤ × ℤ) = (a, 0) + (0, b) := by ext <;> simp
    conv_lhs => rw [hab]
    rw [decompose_add, DirectSum.add_apply, Submodule.coe_add,
      decompose_of_mem_ne intProdPiece ha (by decide),
      decompose_of_mem_same intProdPiece hb, zero_add]
  have hU : SetLike.IsHomogeneous intProdPiece intProdLatticeSubmodule := by
    intro b p hp
    cases b with
    | false =>
      rw [hdecomp_false]
      exact ⟨hp.1, Submodule.zero_mem _⟩
    | true =>
      rw [hdecomp_true]
      exact ⟨Submodule.zero_mem _, hp.2⟩
  have h23 : ((2, 3) : ℤ × ℤ) ∈ intProdLatticeSubmodule :=
    ⟨(hmem2 2).mpr ⟨1, by ring⟩, (hmem3 3).mpr ⟨1, by ring⟩⟩
  refine ⟨intProdPiece, instDecompositionIntProdPiece, intProdLatticeSubmodule, hU,
    ⟨(2, 3), h23⟩, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · intro hbot
    rw [hbot, Submodule.mem_bot] at h23
    exact absurd (congrArg Prod.fst h23) (by decide)
  · intro htop
    have hmem : ((1, 1) : ℤ × ℤ) ∈ intProdLatticeSubmodule := by
      rw [htop]
      exact Submodule.mem_top
    exact h1_not2 hmem.1
  · rw [decomposeSubmoduleLinearEquiv_apply, hdecomp_false]
  · rw [quotientDecomposeLinearEquiv_mk, Ne, Submodule.Quotient.mk_eq_zero,
      Submodule.mem_comap, Submodule.coe_subtype, Submodule.restrictScalars_mem, hdecomp_false]
    exact fun h ↦ h1_not2 h.1
  · rw [quotientDecomposeLinearEquiv_mk, Ne, Submodule.Quotient.mk_eq_zero,
      Submodule.mem_comap, Submodule.coe_subtype, Submodule.restrictScalars_mem, hdecomp_true]
    exact fun h ↦ h1_not3 h.2

end NonVacuityWitness

end DirectSum
