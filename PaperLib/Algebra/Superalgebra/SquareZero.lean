module

public import PaperLib.Algebra.Superalgebra.Exterior
public import PaperLib.Algebra.Superalgebra.Hom
public import PaperLib.Algebra.Superalgebra.HomogeneousIdeal
public import Mathlib.Algebra.DualNumber
public import Mathlib.Algebra.MonoidAlgebra.Grading
public import Mathlib.Algebra.TrivSqZeroExt.Ideal
public import TauCeti.RingTheory.TrivSqZeroExt

import TauCeti.LinearAlgebra.CliffordAlgebra.Grading

/-!
# Square-Zero Superalgebras, Dual Grassmann Isomorphism, and Sharpness Witnesses

This module develops the characteristic-free superalgebra theory of trivial square-zero extensions
`TrivSqZeroExt R M = R ⊕ M`, proves the graded `R`-algebra isomorphism between the rank-one
exterior superalgebra `ExteriorAlgebra R R` and `DualNumber R`, and constructs separation and
sharpness witnesses for homogeneous ideals and local superalgebras:

1. **Square-zero superalgebras (`PaperLib.TrivSqZeroExt.superGrading`)**: computable `ZMod 2`
   decomposition `(R × {0}) ⊕ ({0} × M)` and `GradedAlgebra` instance over `[CommSemiring R]`,
   Koszul supercommutativity over `[CommRing R]` without `[Invertible (2 : R)]`, degree-`0`
   equivalence `PaperLib.TrivSqZeroExt.gradeZeroAlgEquiv`, `bodyIdeal = kerIdeal R M`,
   `evenOddIdeal = ⊥`, and graded retraction `PaperLib.TrivSqZeroExt.evenProjGradedAlgHom`.
2. **Dual Grassmann isomorphism (`PaperLib.Superalgebra.exteriorSelfAlgEquiv`)**: equality of
   `bodyIdeal` on `DualNumber R` with `Ideal.span {DualNumber.eps}` and mutually inverse graded
   `R`-algebra homomorphisms `PaperLib.Superalgebra.exteriorSelfGradedAlgHom` and
   `PaperLib.Superalgebra.exteriorSelfSymmGradedAlgHom`.
3. **Characteristic-free local superalgebra structure**: over any `[CommRing R] [IsLocalRing R]`,
   homogeneity of `IsLocalRing.maximalIdeal`, `PaperLib.GradedRing.IsLocal`, and descriptions of
   `PaperLib.GradedRing.maximalHomogeneousIdeal` as `IsLocalRing.maximalIdeal`,
   `comap (fstHom R R M)`, and `Ideal.map (algebraMap R _) (IsLocalRing.maximalIdeal R) ⊔ kerIdeal`.
4. **Sharpness witnesses**: nonzero proper homogeneous, non-maximal homogeneous `⊥`, and
   non-homogeneous `(inl r + eps)` ideals in `DualNumber R`; non-locality of `DualNumber (R × R)`
   over `R × R`; and the group superalgebra `AddMonoidAlgebra K (ZMod 2)` over any field `K`, which
   is graded-local with maximal homogeneous ideal `⊥` and body ideal `⊤`, is neither
   supercommutative nor local when `(2 : K) ≠ 0`, and is supercommutative in characteristic `2`.

## Main definitions

- `PaperLib.TrivSqZeroExt.superGrading`, `PaperLib.TrivSqZeroExt.instDecompositionSuperGrading`,
  `PaperLib.TrivSqZeroExt.instGradedAlgebraSuperGrading`,
  `PaperLib.TrivSqZeroExt.instIsSuperCommutativeSuperGrading`: canonical `ZMod 2`-superalgebra
  structure and characteristic-free supercommutativity on `TrivSqZeroExt R M`.
- `PaperLib.TrivSqZeroExt.gradeZeroAlgEquiv`, `PaperLib.TrivSqZeroExt.evenProjGradedAlgHom`:
  even subalgebra isomorphism and graded even projection on `TrivSqZeroExt R M`.
- `PaperLib.Superalgebra.exteriorSelfAlgEquiv`, `PaperLib.Superalgebra.exteriorSelfGradedAlgHom`,
  `PaperLib.Superalgebra.exteriorSelfSymmGradedAlgHom`: graded `R`-algebra isomorphism between
  `ExteriorAlgebra R R` and `DualNumber R`.

## Main results

- `PaperLib.TrivSqZeroExt.bodyIdeal_superGrading_eq_kerIdeal`,
  `PaperLib.TrivSqZeroExt.evenOddIdeal_superGrading_eq_bot`,
  `PaperLib.TrivSqZeroExt.bodyIdeal_dualNumber_eq_span_eps`: body and soul ideals of square-zero
  superalgebras and dual numbers.
- `PaperLib.TrivSqZeroExt.isHomogeneous_maximalIdeal_trivSqZeroExt`,
  `PaperLib.TrivSqZeroExt.instIsLocalSuperGrading`,
  `PaperLib.TrivSqZeroExt.toIdeal_maximalHomogeneousIdeal_superGrading_eq_maximalIdeal`,
  `PaperLib.TrivSqZeroExt.toIdeal_maximalHomogeneousIdeal_superGrading_eq_comap`,
  `PaperLib.TrivSqZeroExt.toIdeal_maximalHomogeneousIdeal_superGrading_eq_sup`:
  characteristic-free local superalgebra structure on `TrivSqZeroExt R M`.
- `PaperLib.Superalgebra.exists_ne_bot_ne_top_isHomogeneous_dualNumber`,
  `PaperLib.Superalgebra.not_isMaximalHomogeneous_bot_dualNumber`,
  `PaperLib.Superalgebra.not_isHomogeneous_span_inl_add_eps`,
  `PaperLib.Superalgebra.not_isHomogeneous_span_two_add_eps_int`,
  `PaperLib.Superalgebra.not_isLocal_superGrading_dualNumber_prod`:
  dual-number ideal and product non-locality witnesses.
- `PaperLib.Superalgebra.isLocal_addMonoidAlgebra_zmod_two`,
  `PaperLib.Superalgebra.maximalHomogeneousIdeal_addMonoidAlgebra_zmod_two`,
  `PaperLib.Superalgebra.bodyIdeal_addMonoidAlgebra_zmod_two`,
  `PaperLib.Superalgebra.not_bodyIdeal_le_maximalHomogeneousIdeal_addMonoidAlgebra_zmod_two`,
  `PaperLib.Superalgebra.not_isSuperCommutative_addMonoidAlgebra_zmod_two`,
  `PaperLib.Superalgebra.not_isLocalRing_addMonoidAlgebra_zmod_two`,
  `PaperLib.Superalgebra.isSuperCommutative_addMonoidAlgebra_zmod_two_of_char_two`:
  group superalgebra `AddMonoidAlgebra K (ZMod 2)` sharpness witnesses.

## References

- V. S. Varadarajan, *Supersymmetry for Mathematicians: An Introduction*, Courant Lecture Notes
  in Mathematics 11, AMS, Providence, RI, 2004 (DOI: `10.1090/cln/011`).
- C. Bartocci, U. Bruzzo, and D. Hernández Ruipérez, *The Geometry of Supermanifolds*, Kluwer
  Academic Publishers, Dordrecht, 1991 (DOI: `10.1007/978-94-011-3504-7`).
- N. Bourbaki, *Algebra I. Chapters 1–3*, Elements of Mathematics, Springer, Berlin, 1998
  (ISBN `3-540-64243-9`).
- D. A. Leites, *Introduction to the theory of supermanifolds*, Russian Mathematical Surveys
  (1980) (DOI: `10.1070/rm1980v035n01abeh001545`).
-/

public section

namespace PaperLib

/-! ### Square-zero superalgebra extensions `TrivSqZeroExt R M` -/

namespace TrivSqZeroExt

open _root_.TrivSqZeroExt

section SemiringGrading

/-- Canonical `R`-superalgebra grading on the trivial square-zero extension `TrivSqZeroExt R M`,
with even submodule `ker (sndHom R M) = R × {0}` and odd submodule
`ker (fstHom R R M) = {0} × M`. -/
@[expose]
def superGrading (R M : Type*) [CommSemiring R] [AddCommMonoid M] [Module R M] [Module Rᵐᵒᵖ M]
    [IsCentralScalar R M] (i : ZMod 2) : Submodule R (TrivSqZeroExt R M) :=
  if i = 0 then LinearMap.ker (sndHom R M) else LinearMap.ker (fstHom R R M).toLinearMap

/-- Definitional unfolding of `superGrading R M`. -/
theorem superGrading_def (R M : Type*) [CommSemiring R] [AddCommMonoid M] [Module R M]
    [Module Rᵐᵒᵖ M] [IsCentralScalar R M] (i : ZMod 2) :
    superGrading R M i =
      if i = 0 then LinearMap.ker (sndHom R M)
      else LinearMap.ker (fstHom R R M).toLinearMap := rfl

/-- The even piece `superGrading R M 0` equals `LinearMap.ker (sndHom R M)`. -/
@[grind =]
theorem superGrading_zero (R M : Type*) [CommSemiring R] [AddCommMonoid M] [Module R M]
    [Module Rᵐᵒᵖ M] [IsCentralScalar R M] :
    superGrading R M 0 = LinearMap.ker (sndHom R M) := rfl

/-- The odd piece `superGrading R M 1` equals `LinearMap.ker (fstHom R R M).toLinearMap`. -/
@[grind =]
theorem superGrading_one (R M : Type*) [CommSemiring R] [AddCommMonoid M] [Module R M]
    [Module Rᵐᵒᵖ M] [IsCentralScalar R M] :
    superGrading R M 1 = LinearMap.ker (fstHom R R M).toLinearMap := by simp [superGrading_def]

section Membership
variable {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M] [Module Rᵐᵒᵖ M]
  [IsCentralScalar R M]

/-- An element `x : TrivSqZeroExt R M` is even if and only if `x.snd = 0`. -/
@[simp, grind =]
theorem mem_superGrading_zero_iff {x : TrivSqZeroExt R M} :
    x ∈ superGrading R M 0 ↔ x.snd = 0 := by
  rw [superGrading_zero, LinearMap.mem_ker, sndHom_apply]

/-- An element `x : TrivSqZeroExt R M` is odd if and only if `x.fst = 0`. -/
@[simp, grind =]
theorem mem_superGrading_one_iff {x : TrivSqZeroExt R M} :
    x ∈ superGrading R M 1 ↔ x.fst = 0 := by
  rw [superGrading_one, LinearMap.mem_ker, AlgHom.toLinearMap_apply, fstHom_apply]

/-- Every scalar element `inl r` lies in the even piece `superGrading R M 0`. -/
@[grind ←]
theorem inl_mem_superGrading_zero (r : R) :
    (inl r : TrivSqZeroExt R M) ∈ superGrading R M 0 := by simp

/-- Every square-zero module element `inr m` lies in the odd piece `superGrading R M 1`. -/
@[grind ←]
theorem inr_mem_superGrading_one (m : M) :
    (inr m : TrivSqZeroExt R M) ∈ superGrading R M 1 := by simp

end Membership

/-- The dual-number generator `DualNumber.eps` lies in the odd piece `superGrading R R 1`. -/
@[grind ←]
theorem eps_mem_superGrading_one (R : Type*) [CommSemiring R] :
    (DualNumber.eps : DualNumber R) ∈ superGrading R R 1 := by simp

section DecompositionAndAlgebra
variable (R M : Type*) [CommSemiring R] [AddCommMonoid M] [Module R M] [Module Rᵐᵒᵖ M]
  [IsCentralScalar R M]

/-- Computable internal `R`-superspace decomposition
`TrivSqZeroExt R M = (R × {0}) ⊕ ({0} × M)`. -/
instance instDecompositionSuperGrading : DirectSum.Decomposition (superGrading R M) :=
  let p₀ : TrivSqZeroExt R M →ₗ[R] ↥(superGrading R M 0) :=
    ((inlAlgHom R R M).toLinearMap.comp (fstHom R R M).toLinearMap).codRestrict
      (superGrading R M 0) fun x ↦ by simp
  let p₁ : TrivSqZeroExt R M →ₗ[R] ↥(superGrading R M 1) :=
    ((inrHom R M).comp (sndHom R M)).codRestrict
      (superGrading R M 1) fun x ↦ by simp
  DirectSum.Decomposition.ofLinearMap (superGrading R M)
    ((DirectSum.lof R (ZMod 2) (fun i ↦ ↥(superGrading R M i)) 0).comp p₀ +
      (DirectSum.lof R (ZMod 2) (fun i ↦ ↥(superGrading R M i)) 1).comp p₁)
    (LinearMap.ext fun x ↦ by
      simp only [p₀, p₁, LinearMap.comp_apply, LinearMap.add_apply, map_add,
        DirectSum.coeLinearMap_lof, LinearMap.codRestrict_apply, AlgHom.toLinearMap_apply,
        inlAlgHom_apply, fstHom_apply, inrHom_apply, sndHom_apply, LinearMap.id_apply]
      exact inl_fst_add_inr_snd_eq x)
    (DirectSum.linearMap_ext R fun i ↦ LinearMap.ext fun y ↦ by
      simp only [p₀, p₁, LinearMap.comp_apply, DirectSum.coeLinearMap_lof, LinearMap.add_apply,
        LinearMap.id_apply]
      rcases _root_.Superalgebra.eq_zero_or_eq_one i with rfl | rfl
      · have hy : (y : TrivSqZeroExt R M).snd = 0 := mem_superGrading_zero_iff.mp y.property
        have h0 : ((inlAlgHom R R M).toLinearMap.comp (fstHom R R M).toLinearMap).codRestrict
            (superGrading R M 0) (fun x ↦ by simp) (y : TrivSqZeroExt R M) = y :=
          Subtype.ext (ext rfl hy.symm)
        have h1 : ((inrHom R M).comp (sndHom R M)).codRestrict
            (superGrading R M 1) (fun x ↦ by simp) (y : TrivSqZeroExt R M) = 0 :=
          Subtype.ext (ext rfl hy)
        rw [h0, h1, map_zero, add_zero]
      · have hy : (y : TrivSqZeroExt R M).fst = 0 := mem_superGrading_one_iff.mp y.property
        have h0 : ((inlAlgHom R R M).toLinearMap.comp (fstHom R R M).toLinearMap).codRestrict
            (superGrading R M 0) (fun x ↦ by simp) (y : TrivSqZeroExt R M) = 0 :=
          Subtype.ext (ext hy rfl)
        have h1 : ((inrHom R M).comp (sndHom R M)).codRestrict
            (superGrading R M 1) (fun x ↦ by simp) (y : TrivSqZeroExt R M) = y :=
          Subtype.ext (ext hy.symm rfl)
        rw [h0, h1, map_zero, zero_add])

/-- Computable `R`-superalgebra structure on `TrivSqZeroExt R M` with scalar piece in parity `0`
and square-zero module piece in parity `1`. -/
instance instGradedAlgebraSuperGrading : GradedAlgebra (superGrading R M) :=
  { instDecompositionSuperGrading R M with
    one_mem := by simp
    mul_mem := fun {i j a b} ha hb ↦ by
      rcases _root_.Superalgebra.eq_zero_or_eq_one i with rfl | rfl <;>
        rcases _root_.Superalgebra.eq_zero_or_eq_one j with rfl | rfl
      · rw [mem_superGrading_zero_iff] at ha hb
        rw [zero_add, mem_superGrading_zero_iff]
        simp [ha, hb]
      · rw [mem_superGrading_zero_iff] at ha
        rw [mem_superGrading_one_iff] at hb
        rw [zero_add, mem_superGrading_one_iff]
        simp [hb]
      · rw [mem_superGrading_one_iff] at ha
        rw [mem_superGrading_zero_iff] at hb
        rw [add_zero, mem_superGrading_one_iff]
        simp [ha]
      · rw [mem_superGrading_one_iff] at ha hb
        have h11 : (1 : ZMod 2) + 1 = 0 := rfl
        rw [h11, mem_superGrading_zero_iff]
        simp [ha, hb] }

end DecompositionAndAlgebra

/-- Canonical `R`-algebra isomorphism `↥(superGrading R M 0) ≃ₐ[R] R` identifying the even
subalgebra of `TrivSqZeroExt R M` with `R` via `(r, 0) ↦ r`. -/
@[expose]
def gradeZeroAlgEquiv (R M : Type*) [CommSemiring R] [AddCommMonoid M] [Module R M]
    [Module Rᵐᵒᵖ M] [IsCentralScalar R M] :
    ↥(superGrading R M 0) ≃ₐ[R] R :=
  AlgEquiv.ofAlgHom
    ((fstHom R R M).comp (SetLike.GradeZero.subalgebra (superGrading R M)).val)
    ((inlAlgHom R R M).codRestrict (SetLike.GradeZero.subalgebra (superGrading R M))
      inl_mem_superGrading_zero)
    (AlgHom.ext fun _ ↦ rfl)
    (AlgHom.ext fun x ↦ Subtype.ext (ext rfl (mem_superGrading_zero_iff.mp x.property).symm))

/-- Definitional unfolding of `gradeZeroAlgEquiv`. -/
theorem gradeZeroAlgEquiv_def (R M : Type*) [CommSemiring R] [AddCommMonoid M] [Module R M]
    [Module Rᵐᵒᵖ M] [IsCentralScalar R M] :
    gradeZeroAlgEquiv R M =
      AlgEquiv.ofAlgHom
        ((fstHom R R M).comp (SetLike.GradeZero.subalgebra (superGrading R M)).val)
        ((inlAlgHom R R M).codRestrict (SetLike.GradeZero.subalgebra (superGrading R M))
          inl_mem_superGrading_zero)
        (AlgHom.ext fun _ ↦ rfl)
        (AlgHom.ext fun x ↦
          Subtype.ext (ext rfl (mem_superGrading_zero_iff.mp x.property).symm)) := rfl

/-- The even homogeneous projection `(r, m) ↦ (r, 0)` on `TrivSqZeroExt R M` bundled as a graded
`R`-algebra endomorphism. -/
@[expose]
def evenProjGradedAlgHom (R M : Type*) [CommSemiring R] [AddCommMonoid M] [Module R M]
    [Module Rᵐᵒᵖ M] [IsCentralScalar R M] :
    superGrading R M →ₐᵍ[R] superGrading R M :=
  GradedAlgHom.ofIsHomogeneousLinearMap
    ((Algebra.ofId R (TrivSqZeroExt R M)).comp (fstHom R R M))
    (LinearMap.isHomogeneous_def.mpr fun i x hx ↦ by
      rw [add_zero, AlgHom.toLinearMap_apply, AlgHom.comp_apply, Algebra.ofId_apply,
        algebraMap_eq_inl, fstHom_apply]
      rcases _root_.Superalgebra.eq_zero_or_eq_one i with rfl | rfl
      · exact inl_mem_superGrading_zero x.fst
      · rw [mem_superGrading_one_iff.mp hx, inl_zero]
        exact (superGrading R M 1).zero_mem)

/-- Definitional unfolding of `evenProjGradedAlgHom`. -/
theorem evenProjGradedAlgHom_def (R M : Type*) [CommSemiring R] [AddCommMonoid M] [Module R M]
    [Module Rᵐᵒᵖ M] [IsCentralScalar R M] :
    evenProjGradedAlgHom R M =
      GradedAlgHom.ofIsHomogeneousLinearMap
        ((Algebra.ofId R (TrivSqZeroExt R M)).comp (fstHom R R M))
        (LinearMap.isHomogeneous_def.mpr fun i x hx ↦ by
          rw [add_zero, AlgHom.toLinearMap_apply, AlgHom.comp_apply, Algebra.ofId_apply,
            algebraMap_eq_inl, fstHom_apply]
          rcases _root_.Superalgebra.eq_zero_or_eq_one i with rfl | rfl
          · exact inl_mem_superGrading_zero x.fst
          · rw [mem_superGrading_one_iff.mp hx, inl_zero]
            exact (superGrading R M 1).zero_mem) := rfl

/-- Whenever `M` is nontrivial, the graded `R`-algebra retraction `evenProjGradedAlgHom R M` is
distinct from `_root_.GradedAlgHom.id R (superGrading R M)`. -/
theorem evenProjGradedAlgHom_ne_id (R M : Type*) [CommSemiring R] [AddCommMonoid M] [Module R M]
    [Module Rᵐᵒᵖ M] [IsCentralScalar R M] [Nontrivial M] :
    evenProjGradedAlgHom R M ≠ _root_.GradedAlgHom.id R (superGrading R M) := by
  intro h
  obtain ⟨m, hm⟩ := exists_ne (0 : M)
  have eval_m := congr_arg snd (DFunLike.congr_fun h (inr m))
  have hl : (evenProjGradedAlgHom R M (inr m)).snd = 0 := rfl
  rw [_root_.GradedAlgHom.id_apply, snd_inr, hl] at eval_m
  exact hm eval_m.symm

section ProjectionsAndIdeals
variable {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M] [Module Rᵐᵒᵖ M]
  [IsCentralScalar R M]

/-- The even projection of `x : TrivSqZeroExt R M` is `inl x.fst`. -/
@[simp, grind =]
theorem proj_superGrading_zero (x : TrivSqZeroExt R M) :
    _root_.Superalgebra.proj (superGrading R M) 0 x = inl x.fst := by
  conv_lhs => rw [← inl_fst_add_inr_snd_eq x]
  rw [map_add, _root_.Superalgebra.proj_of_mem_same _ (inl_mem_superGrading_zero x.fst),
    _root_.Superalgebra.proj_of_mem_ne _ (inr_mem_superGrading_one x.snd) (by decide), add_zero]

/-- The odd projection of `x : TrivSqZeroExt R M` is `inr x.snd`. -/
@[simp, grind =]
theorem proj_superGrading_one (x : TrivSqZeroExt R M) :
    _root_.Superalgebra.proj (superGrading R M) 1 x = inr x.snd := by
  conv_lhs => rw [← inl_fst_add_inr_snd_eq x]
  rw [map_add, _root_.Superalgebra.proj_of_mem_ne _ (inl_mem_superGrading_zero x.fst) (by decide),
    _root_.Superalgebra.proj_of_mem_same _ (inr_mem_superGrading_one x.snd), zero_add]

/-- Pointwise evaluation of `gradeZeroAlgEquiv R M` extracts the first coordinate. -/
@[simp, grind =]
theorem gradeZeroAlgEquiv_apply (x : ↥(superGrading R M 0)) :
    gradeZeroAlgEquiv R M x = (x : TrivSqZeroExt R M).fst := rfl

/-- The inverse of `gradeZeroAlgEquiv R M` sends `r : R` to `inl r`. -/
@[simp, grind =]
theorem coe_gradeZeroAlgEquiv_symm_apply (r : R) :
    ((gradeZeroAlgEquiv R M).symm r : TrivSqZeroExt R M) = inl r := rfl

/-- On `TrivSqZeroExt R M`, the canonical body ideal `Superalgebra.bodyIdeal` coincides with
`kerIdeal R M = ker (fstHom R R M)`. -/
theorem bodyIdeal_superGrading_eq_kerIdeal :
    _root_.Superalgebra.bodyIdeal (superGrading R M) = kerIdeal R M := by
  apply le_antisymm
  · rw [_root_.Superalgebra.bodyIdeal_le_iff]
    intro x hx
    change x ∈ kerIdeal R M
    rw [kerIdeal, RingHom.mem_ker, RingHom.coe_coe, fstHom_apply]
    exact mem_superGrading_one_iff.mp hx
  · intro x hx
    have hfst : x.fst = 0 := by
      rwa [kerIdeal, RingHom.mem_ker, RingHom.coe_coe, fstHom_apply] at hx
    exact _root_.Superalgebra.mem_bodyIdeal_of_mem_one (mem_superGrading_one_iff.mpr hfst)

/-- The square-zero kernel ideal `kerIdeal R M` is `ZMod 2`-homogeneous under `superGrading R M`. -/
theorem isHomogeneous_kerIdeal : (kerIdeal R M).IsHomogeneous (superGrading R M) := by
  rw [← bodyIdeal_superGrading_eq_kerIdeal]
  exact _root_.Superalgebra.isHomogeneous_bodyIdeal (superGrading R M)

/-- The product of the odd submodule `superGrading R M 1` with itself vanishes. -/
theorem odd_mul_odd_superGrading_eq_bot :
    superGrading R M 1 * superGrading R M 1 = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro z hz
  refine Submodule.mul_induction_on hz ?_ ?_
  · intro x hx y hy
    have hxf : x.fst = 0 := mem_superGrading_one_iff.mp hx
    have hyf : y.fst = 0 := mem_superGrading_one_iff.mp hy
    ext <;> simp [hxf, hyf]
  · intro u v hu hv
    rw [hu, hv, add_zero]

/-- In `TrivSqZeroExt R M`, the soul ideal `Superalgebra.evenOddIdeal` vanishes unconditionally. -/
@[simp, grind =]
theorem evenOddIdeal_superGrading_eq_bot :
    _root_.Superalgebra.evenOddIdeal (superGrading R M) = ⊥ :=
  _root_.Superalgebra.evenOddIdeal_eq_bot_of_odd_mul_odd_eq_bot (superGrading R M)
    odd_mul_odd_superGrading_eq_bot

/-- Pointwise evaluation of `evenProjGradedAlgHom R M` yields `inl x.fst`. -/
@[simp, grind =]
theorem evenProjGradedAlgHom_apply (x : TrivSqZeroExt R M) :
    evenProjGradedAlgHom R M x = inl x.fst := rfl

/-- `evenProjGradedAlgHom R M` is idempotent under composition. -/
@[simp, grind =]
theorem evenProjGradedAlgHom_comp_self :
    (evenProjGradedAlgHom R M).comp (evenProjGradedAlgHom R M) = evenProjGradedAlgHom R M :=
  _root_.GradedAlgHom.ext fun x ↦ by simp

end ProjectionsAndIdeals

/-- In `DualNumber R = TrivSqZeroExt R R`, the canonical body ideal equals the principal ideal
generated by `DualNumber.eps`. -/
theorem bodyIdeal_dualNumber_eq_span_eps (R : Type*) [CommSemiring R] :
    _root_.Superalgebra.bodyIdeal (superGrading R R) = _root_.Ideal.span {DualNumber.eps} := by
  apply le_antisymm
  · rw [_root_.Superalgebra.bodyIdeal_le_iff]
    intro x hx
    have hxf : x.fst = 0 := mem_superGrading_one_iff.mp hx
    have hx_eq : x = inl x.snd * DualNumber.eps := by
      calc
        x = inr x.snd := ext hxf rfl
        _ = x.snd • DualNumber.eps := DualNumber.inr_eq_smul_eps x.snd
        _ = inl x.snd * DualNumber.eps := (inl_mul_eq_smul x.snd DualNumber.eps).symm
    rw [hx_eq]
    exact (_root_.Ideal.span {DualNumber.eps}).mul_mem_left (inl x.snd)
      (_root_.Ideal.subset_span (Set.mem_singleton DualNumber.eps))
  · rw [_root_.Ideal.span_le, Set.singleton_subset_iff]
    exact _root_.Superalgebra.mem_bodyIdeal_of_mem_one (eps_mem_superGrading_one R)

end SemiringGrading

section SuperCommutative

/-- Over any commutative ring `R` and central `R`-bimodule `M` (without assuming `2` is invertible
in `R`), `TrivSqZeroExt R M` is Koszul supercommutative under `superGrading R M`. -/
instance instIsSuperCommutativeSuperGrading (R M : Type*) [CommRing R] [AddCommGroup M]
    [Module R M] [Module Rᵐᵒᵖ M] [IsCentralScalar R M] :
    _root_.Superalgebra.IsSuperCommutative (superGrading R M) where
  mul_comm_koszul i j a b ha hb := by
    rcases _root_.Superalgebra.eq_zero_or_eq_one i with rfl | rfl <;>
      rcases _root_.Superalgebra.eq_zero_or_eq_one j with rfl | rfl
    · simp [mul_comm a b]
    · simp [mul_comm a b]
    · simp [mul_comm a b]
    · have haf : a.fst = 0 := mem_superGrading_one_iff.mp ha
      have hbf : b.fst = 0 := mem_superGrading_one_iff.mp hb
      have hab : a * b = 0 := by ext <;> simp [haf, hbf]
      have hba : b * a = 0 := by ext <;> simp [haf, hbf]
      rw [hab, hba, smul_zero]

end SuperCommutative

end TrivSqZeroExt

/-! ### Dual Grassmann isomorphism `ExteriorAlgebra R R ≃ₐ[R] DualNumber R` -/

namespace Superalgebra

open _root_.Superalgebra

section DualGrassmannIso

/-- In `ExteriorAlgebra R R`, the product of any two linear generators `ι R r` and `ι R s`
vanishes. -/
theorem exteriorSelf_ι_mul_ι (R : Type*) [CommRing R] (r s : R) :
    ExteriorAlgebra.ι R r * ExteriorAlgebra.ι R s = 0 := by
  have hr : ExteriorAlgebra.ι R r = r • ExteriorAlgebra.ι R (1 : R) := by
    rw [← LinearMap.map_smul, smul_eq_mul, mul_one]
  have hs : ExteriorAlgebra.ι R s = s • ExteriorAlgebra.ι R (1 : R) := by
    rw [← LinearMap.map_smul, smul_eq_mul, mul_one]
  rw [hr, hs, smul_mul_assoc, mul_smul_comm, ExteriorAlgebra.ι_sq_zero, smul_zero, smul_zero]

/-- Canonical `R`-algebra isomorphism `ExteriorAlgebra R R ≃ₐ[R] DualNumber R` identifying the
rank-one exterior algebra `Λ_R(R)` with `R[ξ]/(ξ²)` via `ExteriorAlgebra.ι R 1 ↦ DualNumber.eps`. -/
@[expose]
def exteriorSelfAlgEquiv (R : Type*) [CommRing R] :
    ExteriorAlgebra R R ≃ₐ[R] DualNumber R :=
  AlgEquiv.ofAlgHom
    ExteriorAlgebra.toTrivSqZeroExt
    (_root_.TrivSqZeroExt.lift (Algebra.ofId R (ExteriorAlgebra R R)) (ExteriorAlgebra.ι R)
      (exteriorSelf_ι_mul_ι R)
      (fun r s ↦ by rw [Algebra.ofId_apply, ← Algebra.smul_def, LinearMap.map_smul])
      (fun r s ↦ by
        rw [op_smul_eq_smul, LinearMap.map_smul, Algebra.ofId_apply, ← Algebra.commutes,
          ← Algebra.smul_def]))
    (DualNumber.algHom_ext <| by
      rw [AlgHom.comp_apply, AlgHom.id_apply]
      change ExteriorAlgebra.toTrivSqZeroExt
        (_root_.TrivSqZeroExt.lift _ _ _ _ _ (_root_.TrivSqZeroExt.inr (1 : R))) = DualNumber.eps
      rw [_root_.TrivSqZeroExt.lift_apply_inr, ExteriorAlgebra.toTrivSqZeroExt_ι]
      rfl)
    (ExteriorAlgebra.hom_ext <| LinearMap.ext fun r ↦ by
      rw [LinearMap.comp_apply, AlgHom.toLinearMap_apply, AlgHom.comp_apply,
        ExteriorAlgebra.toTrivSqZeroExt_ι, _root_.TrivSqZeroExt.lift_apply_inr,
        LinearMap.comp_apply, AlgHom.toLinearMap_apply, AlgHom.id_apply])

/-- Definitional unfolding of `exteriorSelfAlgEquiv`. -/
theorem exteriorSelfAlgEquiv_def (R : Type*) [CommRing R] :
    exteriorSelfAlgEquiv R =
      AlgEquiv.ofAlgHom
        ExteriorAlgebra.toTrivSqZeroExt
        (_root_.TrivSqZeroExt.lift (Algebra.ofId R (ExteriorAlgebra R R)) (ExteriorAlgebra.ι R)
          (exteriorSelf_ι_mul_ι R)
          (fun r s ↦ by rw [Algebra.ofId_apply, ← Algebra.smul_def, LinearMap.map_smul])
          (fun r s ↦ by
            rw [op_smul_eq_smul, LinearMap.map_smul, Algebra.ofId_apply, ← Algebra.commutes,
              ← Algebra.smul_def]))
        (DualNumber.algHom_ext <| by
          rw [AlgHom.comp_apply, AlgHom.id_apply]
          change ExteriorAlgebra.toTrivSqZeroExt
            (_root_.TrivSqZeroExt.lift _ _ _ _ _ (_root_.TrivSqZeroExt.inr (1 : R))) =
              DualNumber.eps
          rw [_root_.TrivSqZeroExt.lift_apply_inr, ExteriorAlgebra.toTrivSqZeroExt_ι]
          rfl)
        (ExteriorAlgebra.hom_ext <| LinearMap.ext fun r ↦ by
          rw [LinearMap.comp_apply, AlgHom.toLinearMap_apply, AlgHom.comp_apply,
            ExteriorAlgebra.toTrivSqZeroExt_ι, _root_.TrivSqZeroExt.lift_apply_inr,
            LinearMap.comp_apply, AlgHom.toLinearMap_apply, AlgHom.id_apply]) := rfl

section ExteriorSelfSimp
variable {R : Type*} [CommRing R]

/-- `exteriorSelfAlgEquiv R` sends the exterior generator `ExteriorAlgebra.ι R r` to
`TrivSqZeroExt.inr r`. -/
@[simp, grind =]
theorem exteriorSelfAlgEquiv_ι (r : R) :
    exteriorSelfAlgEquiv R (ExteriorAlgebra.ι R r) = _root_.TrivSqZeroExt.inr r :=
  ExteriorAlgebra.toTrivSqZeroExt_ι r

/-- `exteriorSelfAlgEquiv R` sends `dualGrassmannGen R` to `DualNumber.eps`. -/
@[simp, grind =]
theorem exteriorSelfAlgEquiv_dualGrassmannGen :
    exteriorSelfAlgEquiv R (dualGrassmannGen R) = DualNumber.eps := by
  rw [dualGrassmannGen_def, exteriorSelfAlgEquiv_ι]; rfl

/-- Explicit formula for the inverse equivalence `(exteriorSelfAlgEquiv R).symm`. -/
@[simp, grind =]
theorem exteriorSelfAlgEquiv_symm_apply (x : DualNumber R) :
    (exteriorSelfAlgEquiv R).symm x =
      algebraMap R (ExteriorAlgebra R R) x.fst + ExteriorAlgebra.ι R x.snd := rfl

/-- `(exteriorSelfAlgEquiv R).symm` sends `DualNumber.eps` to `dualGrassmannGen R`. -/
@[grind =]
theorem exteriorSelfAlgEquiv_symm_eps :
    (exteriorSelfAlgEquiv R).symm DualNumber.eps = dualGrassmannGen R := by
  rw [exteriorSelfAlgEquiv_symm_apply, DualNumber.fst_eps, DualNumber.snd_eps, map_zero, zero_add,
    dualGrassmannGen_def]

end ExteriorSelfSimp

/-- The underlying `R`-linear map of `exteriorSelfAlgEquiv R` is homogeneous of degree `0`. -/
theorem isHomogeneous_exteriorSelfAlgEquiv (R : Type*) [CommRing R] :
    LinearMap.IsHomogeneous (exteriorSelfAlgEquiv R).toAlgHom.toLinearMap
      (CliffordAlgebra.evenOdd (0 : QuadraticForm R R))
      (TrivSqZeroExt.superGrading R R) 0 := by
  refine LinearMap.isHomogeneous_def.mpr fun i a ha ↦ ?_
  rw [add_zero, AlgHom.toLinearMap_apply, AlgEquiv.coe_toAlgHom]
  induction a, ha using CliffordAlgebra.evenOdd_induction with
  | range_ι_pow v hv =>
    rcases eq_zero_or_eq_one i with rfl | rfl
    · obtain ⟨r, rfl⟩ := CliffordAlgebra.exists_algebraMap_of_mem_range_ι_pow_zero hv
      rw [AlgEquiv.commutes, _root_.TrivSqZeroExt.algebraMap_eq_inl]
      exact TrivSqZeroExt.inl_mem_superGrading_zero r
    · obtain ⟨r, rfl⟩ := CliffordAlgebra.exists_ι_of_mem_range_ι_pow_one hv
      rw [exteriorSelfAlgEquiv_ι]
      exact TrivSqZeroExt.inr_mem_superGrading_one r
  | add x y _ _ ihx ihy =>
    rw [map_add]
    exact (TrivSqZeroExt.superGrading R R i).add_mem ihx ihy
  | ι_mul_ι_mul m₁ m₂ x _ _ =>
    change exteriorSelfAlgEquiv R (ExteriorAlgebra.ι R m₁ * ExteriorAlgebra.ι R m₂ * x) ∈ _
    rw [exteriorSelf_ι_mul_ι R m₁ m₂, zero_mul, map_zero]
    exact (TrivSqZeroExt.superGrading R R i).zero_mem

/-- The underlying `R`-linear map of `(exteriorSelfAlgEquiv R).symm` is homogeneous of degree
`0`. -/
theorem isHomogeneous_exteriorSelfAlgEquiv_symm (R : Type*) [CommRing R] :
    LinearMap.IsHomogeneous (exteriorSelfAlgEquiv R).symm.toAlgHom.toLinearMap
      (TrivSqZeroExt.superGrading R R)
      (CliffordAlgebra.evenOdd (0 : QuadraticForm R R)) 0 := by
  refine LinearMap.isHomogeneous_def.mpr fun i x hx ↦ ?_
  rw [add_zero, AlgHom.toLinearMap_apply, AlgEquiv.coe_toAlgHom, exteriorSelfAlgEquiv_symm_apply]
  rcases eq_zero_or_eq_one i with rfl | rfl
  · rw [TrivSqZeroExt.mem_superGrading_zero_iff.mp hx, map_zero, add_zero]
    exact SetLike.algebraMap_mem_graded _ x.fst
  · rw [TrivSqZeroExt.mem_superGrading_one_iff.mp hx, map_zero, zero_add]
    exact CliffordAlgebra.ι_mem_evenOdd_one _ x.snd

/-- `exteriorSelfAlgEquiv R` preserves and reflects parity degrees between `ExteriorAlgebra R R`
and `DualNumber R`. -/
@[simp, grind =]
theorem exteriorSelfAlgEquiv_mem_superGrading_iff {R : Type*} [CommRing R]
    {i : ZMod 2} {x : ExteriorAlgebra R R} :
    exteriorSelfAlgEquiv R x ∈ TrivSqZeroExt.superGrading R R i ↔
      x ∈ CliffordAlgebra.evenOdd (0 : QuadraticForm R R) i := by
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · have hmem := (isHomogeneous_exteriorSelfAlgEquiv_symm R).map_mem hx
    rw [add_zero, AlgHom.toLinearMap_apply, AlgEquiv.coe_toAlgHom,
      AlgEquiv.symm_apply_apply] at hmem
    exact hmem
  · have hmem := (isHomogeneous_exteriorSelfAlgEquiv R).map_mem hx
    rwa [add_zero, AlgHom.toLinearMap_apply, AlgEquiv.coe_toAlgHom] at hmem

/-- Forward graded `R`-algebra isomorphism `ExteriorAlgebra R R →ₐᵍ[R] DualNumber R` induced by
`exteriorSelfAlgEquiv R`. -/
@[expose]
def exteriorSelfGradedAlgHom (R : Type*) [CommRing R] :
    CliffordAlgebra.evenOdd (0 : QuadraticForm R R) →ₐᵍ[R] TrivSqZeroExt.superGrading R R :=
  GradedAlgHom.ofIsHomogeneousLinearMap (exteriorSelfAlgEquiv R).toAlgHom
    (isHomogeneous_exteriorSelfAlgEquiv R)

/-- Definitional unfolding of `exteriorSelfGradedAlgHom`. -/
theorem exteriorSelfGradedAlgHom_def (R : Type*) [CommRing R] :
    exteriorSelfGradedAlgHom R =
      GradedAlgHom.ofIsHomogeneousLinearMap (exteriorSelfAlgEquiv R).toAlgHom
        (isHomogeneous_exteriorSelfAlgEquiv R) := rfl

/-- Application of `exteriorSelfGradedAlgHom R` agrees with `exteriorSelfAlgEquiv R`. -/
@[simp, grind =]
theorem exteriorSelfGradedAlgHom_apply {R : Type*} [CommRing R] (x : ExteriorAlgebra R R) :
    exteriorSelfGradedAlgHom R x = exteriorSelfAlgEquiv R x := rfl

/-- Inverse graded `R`-algebra isomorphism `DualNumber R →ₐᵍ[R] ExteriorAlgebra R R` induced by
`(exteriorSelfAlgEquiv R).symm`. -/
@[expose]
def exteriorSelfSymmGradedAlgHom (R : Type*) [CommRing R] :
    TrivSqZeroExt.superGrading R R →ₐᵍ[R] CliffordAlgebra.evenOdd (0 : QuadraticForm R R) :=
  GradedAlgHom.ofIsHomogeneousLinearMap (exteriorSelfAlgEquiv R).symm.toAlgHom
    (isHomogeneous_exteriorSelfAlgEquiv_symm R)

/-- Definitional unfolding of `exteriorSelfSymmGradedAlgHom`. -/
theorem exteriorSelfSymmGradedAlgHom_def (R : Type*) [CommRing R] :
    exteriorSelfSymmGradedAlgHom R =
      GradedAlgHom.ofIsHomogeneousLinearMap (exteriorSelfAlgEquiv R).symm.toAlgHom
        (isHomogeneous_exteriorSelfAlgEquiv_symm R) := rfl

/-- Application of `exteriorSelfSymmGradedAlgHom R` agrees with
`(exteriorSelfAlgEquiv R).symm`. -/
@[simp, grind =]
theorem exteriorSelfSymmGradedAlgHom_apply {R : Type*} [CommRing R] (x : DualNumber R) :
    exteriorSelfSymmGradedAlgHom R x = (exteriorSelfAlgEquiv R).symm x := rfl

/-- `exteriorSelfSymmGradedAlgHom R` is a left inverse to `exteriorSelfGradedAlgHom R`. -/
@[simp, grind =]
theorem exteriorSelfSymmGradedAlgHom_comp_exteriorSelfGradedAlgHom (R : Type*) [CommRing R] :
    (exteriorSelfSymmGradedAlgHom R).comp (exteriorSelfGradedAlgHom R) =
      _root_.GradedAlgHom.id R (CliffordAlgebra.evenOdd (0 : QuadraticForm R R)) :=
  _root_.GradedAlgHom.ext fun x ↦ (exteriorSelfAlgEquiv R).symm_apply_apply x

/-- `exteriorSelfGradedAlgHom R` is a left inverse to `exteriorSelfSymmGradedAlgHom R`. -/
@[simp, grind =]
theorem exteriorSelfGradedAlgHom_comp_exteriorSelfSymmGradedAlgHom (R : Type*) [CommRing R] :
    (exteriorSelfGradedAlgHom R).comp (exteriorSelfSymmGradedAlgHom R) =
      _root_.GradedAlgHom.id R (TrivSqZeroExt.superGrading R R) :=
  _root_.GradedAlgHom.ext fun x ↦ (exteriorSelfAlgEquiv R).apply_symm_apply x

end DualGrassmannIso

end Superalgebra

/-! ### Characteristic-free local superalgebra structure on `TrivSqZeroExt R M` -/

namespace TrivSqZeroExt

open _root_.TrivSqZeroExt

section LocalSuperalgebra
variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] [Module Rᵐᵒᵖ M]
  [IsCentralScalar R M] [IsLocalRing R]

/-- Over any commutative local ring `R` (without assuming `2` is invertible in `R`), the classical
maximal ideal of `TrivSqZeroExt R M` is `ZMod 2`-homogeneous under `superGrading R M`. -/
theorem isHomogeneous_maximalIdeal_trivSqZeroExt :
    (IsLocalRing.maximalIdeal (TrivSqZeroExt R M)).IsHomogeneous (superGrading R M) := by
  intro i x hx
  rw [← _root_.Superalgebra.proj_apply]
  rcases _root_.Superalgebra.eq_zero_or_eq_one i with rfl | rfl
  · rw [proj_superGrading_zero, mem_maximalIdeal_iff, fst_inl]
    exact mem_maximalIdeal_iff.mp hx
  · rw [proj_superGrading_one, mem_maximalIdeal_iff, fst_inr]
    exact (IsLocalRing.maximalIdeal R).zero_mem

/-- Over any commutative local ring `R`, `TrivSqZeroExt R M` is a local `R`-superalgebra without
requiring `2` to be invertible in `R`. -/
instance instIsLocalSuperGrading : GradedRing.IsLocal (superGrading R M) :=
  GradedRing.isLocal_of_isLocalRing_of_isHomogeneous (superGrading R M)
    isHomogeneous_maximalIdeal_trivSqZeroExt

/-- Over a commutative local ring `R`, the unique maximal homogeneous ideal of `TrivSqZeroExt R M`
coincides with `IsLocalRing.maximalIdeal (TrivSqZeroExt R M)`. -/
theorem toIdeal_maximalHomogeneousIdeal_superGrading_eq_maximalIdeal :
    (GradedRing.maximalHomogeneousIdeal (superGrading R M)).toIdeal =
      IsLocalRing.maximalIdeal (TrivSqZeroExt R M) :=
  GradedRing.toIdeal_maximalHomogeneousIdeal_eq_maximalIdeal (superGrading R M)
    isHomogeneous_maximalIdeal_trivSqZeroExt

/-- Over a commutative local ring `R`, the unique maximal homogeneous ideal of `TrivSqZeroExt R M`
is the preimage of `IsLocalRing.maximalIdeal R` under the first-coordinate projection `fstHom`. -/
theorem toIdeal_maximalHomogeneousIdeal_superGrading_eq_comap :
    (GradedRing.maximalHomogeneousIdeal (superGrading R M)).toIdeal =
      (IsLocalRing.maximalIdeal R).comap (fstHom R R M).toRingHom := by
  rw [toIdeal_maximalHomogeneousIdeal_superGrading_eq_maximalIdeal]
  exact _root_.Ideal.ext fun _ ↦ mem_maximalIdeal_iff

/-- An element of `TrivSqZeroExt R M` lies in the maximal homogeneous ideal if and only if its
first coordinate lies in `IsLocalRing.maximalIdeal R`. -/
@[simp, grind =]
theorem mem_maximalHomogeneousIdeal_superGrading_iff {x : TrivSqZeroExt R M} :
    x ∈ GradedRing.maximalHomogeneousIdeal (superGrading R M) ↔
      x.fst ∈ IsLocalRing.maximalIdeal R := by
  rw [← _root_.HomogeneousIdeal.mem_iff,
    toIdeal_maximalHomogeneousIdeal_superGrading_eq_maximalIdeal, mem_maximalIdeal_iff]

/-- Over a commutative local ring `R`, the unique maximal homogeneous ideal of `TrivSqZeroExt R M`
splits as `𝔪_R · (R ⊕ M) ⊔ kerIdeal R M`. -/
theorem toIdeal_maximalHomogeneousIdeal_superGrading_eq_sup :
    (GradedRing.maximalHomogeneousIdeal (superGrading R M)).toIdeal =
      _root_.Ideal.map (algebraMap R (TrivSqZeroExt R M)) (IsLocalRing.maximalIdeal R) ⊔
        kerIdeal R M := by
  apply le_antisymm
  · intro x hx
    have hxf : x.fst ∈ IsLocalRing.maximalIdeal R :=
      mem_maximalHomogeneousIdeal_superGrading_iff.mp (_root_.HomogeneousIdeal.mem_iff.mp hx)
    rw [← inl_fst_add_inr_snd_eq x, ← algebraMap_eq_inl]
    refine Submodule.add_mem_sup (_root_.Ideal.mem_map_of_mem _ hxf) ?_
    rw [kerIdeal, RingHom.mem_ker, RingHom.coe_coe, fstHom_apply, fst_inr]
  · refine sup_le (_root_.Ideal.map_le_iff_le_comap.mpr fun r hr ↦ ?_) fun x hx ↦ ?_
    · rw [_root_.Ideal.mem_comap, _root_.HomogeneousIdeal.mem_iff,
        mem_maximalHomogeneousIdeal_superGrading_iff, algebraMap_eq_inl, fst_inl]
      exact hr
    · have hxf : x.fst = 0 := by
        rwa [kerIdeal, RingHom.mem_ker, RingHom.coe_coe, fstHom_apply] at hx
      rw [_root_.HomogeneousIdeal.mem_iff, mem_maximalHomogeneousIdeal_superGrading_iff, hxf]
      exact (IsLocalRing.maximalIdeal R).zero_mem

end LocalSuperalgebra

/-- Over a commutative local ring `R`, the unique maximal homogeneous ideal of `DualNumber R`
equals `𝔪_R · DualNumber R ⊔ Ideal.span {DualNumber.eps}`. -/
theorem toIdeal_maximalHomogeneousIdeal_dualNumber_eq_sup_span_eps
    (R : Type*) [CommRing R] [IsLocalRing R] :
    (GradedRing.maximalHomogeneousIdeal (superGrading R R)).toIdeal =
      _root_.Ideal.map (algebraMap R (DualNumber R)) (IsLocalRing.maximalIdeal R) ⊔
        _root_.Ideal.span {DualNumber.eps} := by
  rw [toIdeal_maximalHomogeneousIdeal_superGrading_eq_sup, ← bodyIdeal_superGrading_eq_kerIdeal,
    bodyIdeal_dualNumber_eq_span_eps]

end TrivSqZeroExt

/-! ### Concrete ideal, product non-locality, and group superalgebra sharpness witnesses -/

namespace Superalgebra

open _root_.Superalgebra

section DualNumberWitnesses

/-- In `DualNumber R`, the principal ideal generated by `DualNumber.eps` is `ZMod 2`-homogeneous. -/
theorem isHomogeneous_span_eps (R : Type*) [CommSemiring R] :
    (_root_.Ideal.span ({DualNumber.eps} : Set (DualNumber R))).IsHomogeneous
      (TrivSqZeroExt.superGrading R R) := by
  rw [← TrivSqZeroExt.bodyIdeal_dualNumber_eq_span_eps]
  exact isHomogeneous_bodyIdeal (TrivSqZeroExt.superGrading R R)

/-- Over any nontrivial commutative semiring `R`, `Ideal.span {DualNumber.eps}` is nonzero. -/
theorem span_eps_ne_bot (R : Type*) [CommSemiring R] [Nontrivial R] :
    _root_.Ideal.span ({DualNumber.eps} : Set (DualNumber R)) ≠ ⊥ := by
  intro h
  have hmem : (DualNumber.eps : DualNumber R) ∈ _root_.Ideal.span {DualNumber.eps} :=
    _root_.Ideal.subset_span (Set.mem_singleton DualNumber.eps)
  rw [h, Submodule.mem_bot] at hmem
  have h1 : (1 : R) = 0 := by simpa using congr_arg _root_.TrivSqZeroExt.snd hmem
  exact one_ne_zero h1

/-- Over any nontrivial commutative semiring `R`, `Ideal.span {DualNumber.eps}` is a proper ideal
of `DualNumber R`. -/
theorem span_eps_ne_top (R : Type*) [CommSemiring R] [Nontrivial R] :
    _root_.Ideal.span ({DualNumber.eps} : Set (DualNumber R)) ≠ ⊤ := by
  rw [← TrivSqZeroExt.bodyIdeal_dualNumber_eq_span_eps,
    TrivSqZeroExt.bodyIdeal_superGrading_eq_kerIdeal]
  intro h
  have h1 : (1 : DualNumber R) ∈ _root_.TrivSqZeroExt.kerIdeal R R := h ▸ Submodule.mem_top
  rw [_root_.TrivSqZeroExt.kerIdeal, RingHom.mem_ker, RingHom.coe_coe,
    _root_.TrivSqZeroExt.fstHom_apply, _root_.TrivSqZeroExt.fst_one] at h1
  exact one_ne_zero h1

/-- Over any nontrivial commutative semiring `R`, `DualNumber R` possesses a nonzero proper
`ZMod 2`-homogeneous ideal, namely `Ideal.span {DualNumber.eps}`. -/
theorem exists_ne_bot_ne_top_isHomogeneous_dualNumber (R : Type*) [CommSemiring R] [Nontrivial R] :
    ∃ I : Ideal (DualNumber R),
      I ≠ ⊥ ∧ I ≠ ⊤ ∧ I.IsHomogeneous (TrivSqZeroExt.superGrading R R) :=
  ⟨_root_.Ideal.span {DualNumber.eps}, span_eps_ne_bot R, span_eps_ne_top R,
    isHomogeneous_span_eps R⟩

/-- Over any field `K`, the unique maximal homogeneous ideal of `DualNumber K` is
`Ideal.span {DualNumber.eps}`. -/
theorem toIdeal_maximalHomogeneousIdeal_dualNumber_field (K : Type*) [Field K] :
    (GradedRing.maximalHomogeneousIdeal (TrivSqZeroExt.superGrading K K)).toIdeal =
      _root_.Ideal.span {DualNumber.eps} := by
  have hmax : IsLocalRing.maximalIdeal K = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro x hx
    by_contra hx0
    exact IsLocalRing.maximalIdeal.isMaximal K |>.ne_top
      ((IsLocalRing.maximalIdeal K).eq_top_of_isUnit_mem hx (IsUnit.mk0 x hx0))
  rw [TrivSqZeroExt.toIdeal_maximalHomogeneousIdeal_dualNumber_eq_sup_span_eps, hmax,
    _root_.Ideal.map_bot, bot_sup_eq]

/-- Over any field `K`, the zero ideal `(⊥ : Ideal (DualNumber K))` is proper and homogeneous, yet
is not maximal homogeneous because it is strictly contained in `Ideal.span {DualNumber.eps}`. -/
theorem not_isMaximalHomogeneous_bot_dualNumber (K : Type*) [Field K] :
    ¬ Ideal.IsMaximalHomogeneous (TrivSqZeroExt.superGrading K K) (⊥ : Ideal (DualNumber K)) := by
  intro hmax
  have hlt : (⊥ : Ideal (DualNumber K)) < _root_.Ideal.span {DualNumber.eps} :=
    bot_lt_iff_ne_bot.mpr (span_eps_ne_bot K)
  exact span_eps_ne_top K (hmax.eq_top_of_lt (isHomogeneous_span_eps K) hlt)

/-- Over any commutative ring `R` without zero divisors, if `r : R` is a nonzero nonunit, then the
principal ideal `Ideal.span {inl r + eps}` in `DualNumber R` is not `ZMod 2`-homogeneous. -/
theorem not_isHomogeneous_span_inl_add_eps {R : Type*} [CommRing R] [NoZeroDivisors R] {r : R}
    (hr : r ≠ 0) (hru : ¬ IsUnit r) :
    ¬ (_root_.Ideal.span ({_root_.TrivSqZeroExt.inl r + DualNumber.eps} :
          Set (DualNumber R))).IsHomogeneous (TrivSqZeroExt.superGrading R R) := by
  intro hhom
  let g : DualNumber R := _root_.TrivSqZeroExt.inl r + DualNumber.eps
  have hg : g ∈ _root_.Ideal.span ({g} : Set (DualNumber R)) :=
    _root_.Ideal.subset_span (Set.mem_singleton g)
  have hproj :
      proj (TrivSqZeroExt.superGrading R R) 0 g ∈ _root_.Ideal.span ({g} : Set (DualNumber R)) :=
    proj_apply (TrivSqZeroExt.superGrading R R) 0 g ▸ hhom 0 hg
  have hg_fst : g.fst = r := by simp [g]
  have hg_snd : g.snd = 1 := by simp [g]
  rw [TrivSqZeroExt.proj_superGrading_zero, hg_fst] at hproj
  obtain ⟨a, ha⟩ := _root_.Ideal.mem_span_singleton'.mp hproj
  have hfst : a.fst * r = r := by
    simpa [hg_fst] using congr_arg _root_.TrivSqZeroExt.fst ha
  have hsub : (a.fst - 1) * r = 0 := by
    rw [sub_mul, one_mul, hfst, sub_self]
  have haf : a.fst = 1 := sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_right hr)
  have hsnd : 1 + a.snd * r = 0 := by
    have hs := congr_arg _root_.TrivSqZeroExt.snd ha
    simpa [DualNumber.snd_mul, haf, hg_fst, hg_snd] using hs
  have hinv : r * (-a.snd) = 1 := by
    rw [mul_neg, neg_eq_iff_eq_neg, mul_comm]
    exact eq_neg_of_add_eq_zero_right hsnd
  exact hru (isUnit_iff_exists_inv.mpr ⟨-a.snd, hinv⟩)

/-- Concrete non-homogeneous principal ideal witness in `DualNumber ℤ`: the ideal generated by
`inl 2 + eps` is not `ZMod 2`-homogeneous. -/
theorem not_isHomogeneous_span_two_add_eps_int :
    ¬ (_root_.Ideal.span ({_root_.TrivSqZeroExt.inl (2 : ℤ) + DualNumber.eps} :
          Set (DualNumber ℤ))).IsHomogeneous (TrivSqZeroExt.superGrading ℤ ℤ) :=
  not_isHomogeneous_span_inl_add_eps (by decide) (by rw [Int.isUnit_iff]; omega)

/-- Over any nontrivial commutative ring `R`, the dual Grassmann algebra `DualNumber (R × R)`
viewed as a superalgebra over `R × R` is not graded-local. -/
theorem not_isLocal_superGrading_dualNumber_prod (R : Type*) [CommRing R] [Nontrivial R] :
    ¬ GradedRing.IsLocal (TrivSqZeroExt.superGrading (R × R) (R × R)) := by
  intro hloc
  let e₁ : DualNumber (R × R) := _root_.TrivSqZeroExt.inl ((1 : R), (0 : R))
  let e₂ : DualNumber (R × R) := _root_.TrivSqZeroExt.inl ((0 : R), (1 : R))
  have he₁_mem : e₁ ∈ TrivSqZeroExt.superGrading (R × R) (R × R) 0 :=
    TrivSqZeroExt.inl_mem_superGrading_zero _
  have he₂_mem : e₂ ∈ TrivSqZeroExt.superGrading (R × R) (R × R) 0 :=
    TrivSqZeroExt.inl_mem_superGrading_zero _
  have he₁_nu : ¬ IsUnit e₁ := by
    rw [_root_.TrivSqZeroExt.isUnit_inl_iff]
    rintro ⟨u, hu⟩
    have h2 := congr_arg Prod.snd u.val_inv
    rw [Prod.snd_mul, Prod.snd_one, hu, zero_mul] at h2
    exact zero_ne_one h2
  have he₂_nu : ¬ IsUnit e₂ := by
    rw [_root_.TrivSqZeroExt.isUnit_inl_iff]
    rintro ⟨u, hu⟩
    have h1 := congr_arg Prod.fst u.val_inv
    rw [Prod.fst_mul, Prod.fst_one, hu, zero_mul] at h1
    exact zero_ne_one h1
  have he₁_max :
      e₁ ∈ GradedRing.maximalHomogeneousIdeal (TrivSqZeroExt.superGrading (R × R) (R × R)) :=
    (GradedRing.mem_maximalHomogeneousIdeal_iff_not_isUnit_of_mem he₁_mem).mpr he₁_nu
  have he₂_max :
      e₂ ∈ GradedRing.maximalHomogeneousIdeal (TrivSqZeroExt.superGrading (R × R) (R × R)) :=
    (GradedRing.mem_maximalHomogeneousIdeal_iff_not_isUnit_of_mem he₂_mem).mpr he₂_nu
  have hsum : e₁ + e₂ = 1 := by
    rw [← _root_.TrivSqZeroExt.inl_add]
    have h1 : ((1 : R), (0 : R)) + ((0 : R), (1 : R)) = 1 := by ext <;> simp
    rw [h1, _root_.TrivSqZeroExt.inl_one]
  let M_prod :=
    (GradedRing.maximalHomogeneousIdeal (TrivSqZeroExt.superGrading (R × R) (R × R))).toIdeal
  have h1_mem : (1 : DualNumber (R × R)) ∈ M_prod := by
    rw [← hsum]
    exact Submodule.add_mem _ (_root_.HomogeneousIdeal.mem_iff.mpr he₁_max)
      (_root_.HomogeneousIdeal.mem_iff.mpr he₂_max)
  exact GradedRing.toIdeal_maximalHomogeneousIdeal_ne_top
    (TrivSqZeroExt.superGrading (R × R) (R × R)) ((M_prod.eq_top_iff_one).mpr h1_mem)

end DualNumberWitnesses

section GroupSuperalgebraWitnesses

private lemma addMonoidAlgebra_zmod_two_eq_single_add_single {R : Type*} [Semiring R]
    (x : AddMonoidAlgebra R (ZMod 2)) :
    AddMonoidAlgebra.single (0 : ZMod 2) (x.coeff 0) +
      AddMonoidAlgebra.single (1 : ZMod 2) (x.coeff 1) = x :=
  by ext i; rcases eq_zero_or_eq_one i with rfl | rfl <;> simp

private lemma proj_addMonoidAlgebra_zmod_two {R : Type*} [CommSemiring R] (i : ZMod 2)
    (x : AddMonoidAlgebra R (ZMod 2)) :
    proj (AddMonoidAlgebra.grade R (M := ZMod 2)) i x =
      AddMonoidAlgebra.single i (x.coeff i) := by
  conv_lhs => rw [← addMonoidAlgebra_zmod_two_eq_single_add_single x]
  have h0 : AddMonoidAlgebra.single (0 : ZMod 2) (x.coeff 0) ∈
      AddMonoidAlgebra.grade R (M := ZMod 2) 0 :=
    AddMonoidAlgebra.single_mem_grade 0 (x.coeff 0)
  have h1 : AddMonoidAlgebra.single (1 : ZMod 2) (x.coeff 1) ∈
      AddMonoidAlgebra.grade R (M := ZMod 2) 1 :=
    AddMonoidAlgebra.single_mem_grade 1 (x.coeff 1)
  rcases eq_zero_or_eq_one i with rfl | rfl
  · rw [map_add, proj_of_mem_same _ h0, proj_of_mem_ne _ h1 (by decide), add_zero]
  · rw [map_add, proj_of_mem_ne _ h0 (by decide), proj_of_mem_same _ h1, zero_add]

private lemma addMonoidAlgebra_zmod_two_proper_le_bot {K : Type*} [Field K]
    {I : HomogeneousIdeal (AddMonoidAlgebra.grade K (M := ZMod 2))} (hI : I ≠ ⊤) :
    I ≤ ⊥ := by
  rw [← toIdeal_le_toIdeal_iff, _root_.HomogeneousIdeal.toIdeal_bot,
    le_bot_iff, Submodule.eq_bot_iff]
  intro x hx
  by_contra hx0
  have hcoeff : x.coeff 0 ≠ 0 ∨ x.coeff 1 ≠ 0 := by
    by_contra hboth
    push Not at hboth
    apply hx0
    rw [← addMonoidAlgebra_zmod_two_eq_single_add_single x, hboth.1, hboth.2,
      AddMonoidAlgebra.single_zero, AddMonoidAlgebra.single_zero, add_zero]
  have hmem_single : ∀ i : ZMod 2, x.coeff i ≠ 0 → False := by
    intro i hci
    have hpi : AddMonoidAlgebra.single i (x.coeff i) ∈ I.toIdeal := by
      rw [← proj_addMonoidAlgebra_zmod_two i x, proj_apply]
      exact I.isHomogeneous i hx
    have hmul : AddMonoidAlgebra.single (-i) (x.coeff i)⁻¹ *
        AddMonoidAlgebra.single i (x.coeff i) = 1 := by
      rw [AddMonoidAlgebra.single_mul_single, neg_add_cancel, inv_mul_cancel₀ hci,
        ← AddMonoidAlgebra.one_def]
    have h1 : (1 : AddMonoidAlgebra K (ZMod 2)) ∈ I.toIdeal := by
      rw [← hmul]
      exact I.toIdeal.mul_mem_left _ hpi
    exact hI (_root_.HomogeneousIdeal.toIdeal_eq_top.mp ((I.toIdeal.eq_top_iff_one).mpr h1))
  rcases hcoeff with hc0 | hc1
  · exact hmem_single 0 hc0
  · exact hmem_single 1 hc1

/-- Over any field `K` (of arbitrary characteristic), the group superalgebra
`AddMonoidAlgebra K (ZMod 2)` is graded-local with respect to `AddMonoidAlgebra.grade K`. -/
@[instance]
theorem isLocal_addMonoidAlgebra_zmod_two (K : Type*) [Field K] :
    GradedRing.IsLocal (AddMonoidAlgebra.grade K (M := ZMod 2)) :=
  GradedRing.IsLocal.of_isGreatest_proper
    (M := (⊥ : HomogeneousIdeal (AddMonoidAlgebra.grade K (M := ZMod 2))))
    (fun h ↦ bot_ne_top (congr_arg _root_.HomogeneousIdeal.toIdeal h))
    fun _ hI ↦ addMonoidAlgebra_zmod_two_proper_le_bot hI

/-- Over any field `K`, the unique maximal `ZMod 2`-homogeneous ideal of
`AddMonoidAlgebra K (ZMod 2)` is `⊥`. -/
@[simp, grind =]
theorem maximalHomogeneousIdeal_addMonoidAlgebra_zmod_two (K : Type*) [Field K] :
    GradedRing.maximalHomogeneousIdeal (AddMonoidAlgebra.grade K (M := ZMod 2)) = ⊥ := by
  symm
  refine GradedRing.eq_maximalHomogeneousIdeal (HomogeneousIdeal.isMaximal_iff.mpr ?_)
  refine ⟨fun h ↦ bot_ne_top (congr_arg _root_.HomogeneousIdeal.toIdeal h), fun J hlt ↦ ?_⟩
  by_contra hJ
  exact (not_le_of_gt hlt) (addMonoidAlgebra_zmod_two_proper_le_bot hJ)

/-- In the group superalgebra `AddMonoidAlgebra R (ZMod 2)` over any commutative semiring `R`, the
canonical body ideal equals `⊤` since the odd generator `single 1 1` satisfies `single 1 1 ^ 2 = 1`.
-/
@[simp, grind =]
theorem bodyIdeal_addMonoidAlgebra_zmod_two (R : Type*) [CommSemiring R] :
    bodyIdeal (AddMonoidAlgebra.grade R (M := ZMod 2)) = ⊤ := by
  rw [_root_.Ideal.eq_top_iff_one]
  let t : AddMonoidAlgebra R (ZMod 2) := AddMonoidAlgebra.single 1 1
  have ht : t ∈ bodyIdeal (AddMonoidAlgebra.grade R (M := ZMod 2)) :=
    mem_bodyIdeal_of_mem_one (AddMonoidAlgebra.single_mem_grade 1 1)
  have ht2 : t * t = 1 := by
    rw [AddMonoidAlgebra.single_mul_single, show (1 : ZMod 2) + 1 = 0 by decide, mul_one,
      ← AddMonoidAlgebra.one_def]
  rw [← ht2]
  exact (bodyIdeal _).mul_mem_left t ht

/-- Over any field `K`, the canonical body ideal of `AddMonoidAlgebra K (ZMod 2)` is not contained
in `GradedRing.maximalHomogeneousIdeal`. -/
theorem not_bodyIdeal_le_maximalHomogeneousIdeal_addMonoidAlgebra_zmod_two
    (K : Type*) [Field K] :
    ¬ bodyIdeal (AddMonoidAlgebra.grade K (M := ZMod 2)) ≤
        (GradedRing.maximalHomogeneousIdeal (AddMonoidAlgebra.grade K (M := ZMod 2))).toIdeal := by
  rw [bodyIdeal_addMonoidAlgebra_zmod_two, maximalHomogeneousIdeal_addMonoidAlgebra_zmod_two,
    _root_.HomogeneousIdeal.toIdeal_bot, top_le_iff]
  exact (bot_ne_top : (⊥ : Ideal (AddMonoidAlgebra K (ZMod 2))) ≠ ⊤)

/-- Whenever `(2 : R) ≠ 0` in a commutative ring `R`, the group superalgebra
`AddMonoidAlgebra R (ZMod 2)` is not Koszul supercommutative. -/
theorem not_isSuperCommutative_addMonoidAlgebra_zmod_two {R : Type*} [CommRing R]
    (h2 : (2 : R) ≠ 0) :
    ¬ IsSuperCommutative (AddMonoidAlgebra.grade R (M := ZMod 2)) := by
  intro hcomm
  let t : AddMonoidAlgebra R (ZMod 2) := AddMonoidAlgebra.single 1 1
  have ht : t ∈ AddMonoidAlgebra.grade R (M := ZMod 2) 1 :=
    AddMonoidAlgebra.single_mem_grade 1 1
  have hsq : t ^ 2 = 1 := by
    rw [sq, AddMonoidAlgebra.single_mul_single, show (1 : ZMod 2) + 1 = 0 by decide, mul_one,
      ← AddMonoidAlgebra.one_def]
  have hzero := two_smul_sq_eq_zero_of_mem_one ht
  rw [hsq, two_nsmul, AddMonoidAlgebra.one_def, ← AddMonoidAlgebra.single_add,
    one_add_one_eq_two, AddMonoidAlgebra.single_eq_zero] at hzero
  exact h2 hzero

/-- Over any field `K` with `(2 : K) ≠ 0`, `AddMonoidAlgebra K (ZMod 2)` is not a local ring in the
ungraded sense (despite being graded-local). -/
theorem not_isLocalRing_addMonoidAlgebra_zmod_two {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) :
    ¬ IsLocalRing (AddMonoidAlgebra K (ZMod 2)) := by
  intro hloc
  let t : AddMonoidAlgebra K (ZMod 2) := AddMonoidAlgebra.single 1 1
  let e₁ : AddMonoidAlgebra K (ZMod 2) := (2 : K)⁻¹ • (1 + t)
  let e₂ : AddMonoidAlgebra K (ZMod 2) := (2 : K)⁻¹ • (1 - t)
  have ht2 : t * t = 1 := by
    rw [AddMonoidAlgebra.single_mul_single, show (1 : ZMod 2) + 1 = 0 by decide, mul_one,
      ← AddMonoidAlgebra.one_def]
  have hsum : e₁ + e₂ = 1 := by
    calc
      e₁ + e₂ = (2 : K)⁻¹ • ((1 + t) + (1 - t)) := (smul_add (2 : K)⁻¹ (1 + t) (1 - t)).symm
      _ = (2 : K)⁻¹ • ((2 : K) • (1 : AddMonoidAlgebra K (ZMod 2))) := by
        rw [add_add_sub_cancel, ← two_smul K (1 : AddMonoidAlgebra K (ZMod 2))]
      _ = ((2 : K)⁻¹ * 2) • (1 : AddMonoidAlgebra K (ZMod 2)) := (mul_smul _ _ _).symm
      _ = 1 := by rw [inv_mul_cancel₀ h2, one_smul]
  have hprod : e₁ * e₂ = 0 := by
    have hdiff : (1 + t) * (1 - t) = 0 := by
      rw [add_mul, one_mul, mul_sub, mul_one, ht2]; abel
    rw [smul_mul_assoc, mul_smul_comm, hdiff, smul_zero, smul_zero]
  have ht_coeff : t.coeff 0 = 0 :=
    Finsupp.single_eq_of_ne' (by decide : (1 : ZMod 2) ≠ 0)
  have he₁_ne : e₁ ≠ 0 := by
    intro h0
    have hc := congr_arg (fun z : AddMonoidAlgebra K (ZMod 2) ↦ z.coeff 0) h0
    change (2 : K)⁻¹ • ((1 : AddMonoidAlgebra K (ZMod 2)).coeff 0 + t.coeff 0) = 0 at hc
    rw [AddMonoidAlgebra.coeff_one_zero, ht_coeff, add_zero, smul_eq_mul, mul_one] at hc
    exact inv_ne_zero h2 hc
  have he₂_ne : e₂ ≠ 0 := by
    intro h0
    have hc := congr_arg (fun z : AddMonoidAlgebra K (ZMod 2) ↦ z.coeff 0) h0
    change (2 : K)⁻¹ • ((1 : AddMonoidAlgebra K (ZMod 2)).coeff 0 - t.coeff 0) = 0 at hc
    rw [AddMonoidAlgebra.coeff_one_zero, ht_coeff, sub_zero, smul_eq_mul, mul_one] at hc
    exact inv_ne_zero h2 hc
  rcases hloc.isUnit_or_isUnit_of_add_one hsum with ⟨u, hu⟩ | ⟨u, hu⟩
  · apply he₂_ne
    calc
      e₂ = (↑u⁻¹ * (u : AddMonoidAlgebra K (ZMod 2))) * e₂ := by rw [u.inv_mul, one_mul]
      _ = ↑u⁻¹ * (e₁ * e₂) := by rw [mul_assoc, hu]
      _ = 0 := by rw [hprod, mul_zero]
  · apply he₁_ne
    calc
      e₁ = e₁ * ((u : AddMonoidAlgebra K (ZMod 2)) * ↑u⁻¹) := by rw [u.mul_inv, mul_one]
      _ = (e₁ * e₂) * ↑u⁻¹ := by rw [← mul_assoc, hu]
      _ = 0 := by rw [hprod, zero_mul]

/-- Over any commutative ring `R` of characteristic `2`, the group superalgebra
`AddMonoidAlgebra R (ZMod 2)` is Koszul supercommutative; over a field of characteristic `2` this
exhibits a supercommutative local superalgebra whose maximal homogeneous ideal `⊥` does not contain
`bodyIdeal = ⊤`. -/
@[instance]
theorem isSuperCommutative_addMonoidAlgebra_zmod_two_of_char_two
    (R : Type*) [CommRing R] [CharP R 2] :
    IsSuperCommutative (AddMonoidAlgebra.grade R (M := ZMod 2)) where
  mul_comm_koszul i j a b _ _ := by
    rw [mul_comm a b]
    rcases Int.units_eq_one_or (koszulSign i j) with h | h
    · rw [h, one_smul]
    · rw [h, Units.neg_smul, one_smul]
      have h2 : (2 : R) = 0 := CharP.cast_eq_zero R 2
      have hdouble : b * a + b * a = 0 := by
        calc
          b * a + b * a = (2 : R) • (b * a) := (two_smul R (b * a)).symm
          _ = 0 := by rw [h2, zero_smul]
      exact (neg_eq_iff_add_eq_zero.mpr hdouble).symm

end GroupSuperalgebraWitnesses

end Superalgebra

end PaperLib
