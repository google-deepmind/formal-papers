module

public import PaperLib.Algebra.Bialgebra.Subbialgebra.Field
public import PaperLib.Algebra.Bialgebra.SweedlerFour
public import TauCeti.Algebra.Bialgebra.Quotient
public import TauCeti.Algebra.Coalgebra.Subcoalgebra.Map
public import TauCeti.Algebra.Coalgebra.Subcoalgebra.Structure

import TauCeti.Algebra.TensorProduct.Ideal

/-!
# Coalgebra and Bialgebra Quotient Universal Properties and Bi-Ideal Generation

This module develops universal quotient factorizations and first isomorphism theorems for
coalgebras and bialgebras, proves one-sided and two-sided bi-ideal generation from coideals in
bialgebras, and establishes the sign-twisted quantum plane quotient bialgebra presentation of
Sweedler's four-dimensional Hopf algebra `HopfAlgebra.SweedlerFour R` under standard Lean axioms:

1. **Coalgebra quotients and first isomorphism theorems (`PaperLib.Coalgebra.Quotient`,
   `PaperLib.CoalgHom`, `PaperLib.Subcoalgebra`)**:
   universal factorization `PaperLib.Coalgebra.Quotient.liftCoalgHom`, kernel coideal theorem and
   first isomorphism `PaperLib.CoalgHom.quotientKerEquivOfSurjective` over a commutative ring, and
   unconditional kernel coideals, subcoalgebra coalgebra instances, corestriction
   `PaperLib.CoalgHom.rangeRestrict`, and image isomorphism
   `PaperLib.CoalgHom.quotientKerEquivRange` over a field.
2. **One-sided and two-sided bi-ideal generation**: left-ideal coideal generation
   `PaperLib.Submodule.IsCoideal.idealSpan`, two-sided bi-ideal generation
   `PaperLib.Submodule.IsCoideal.twoSidedIdealSpan` and
   `PaperLib.Submodule.IsCoideal.twoSidedIdealFromIdeal`, the right-span formula
   `PaperLib.Ideal.twoSidedSpan_restrictScalars_of_leftIdeal` over any commutative semiring, and
   the negative coideal witness `PaperLib.QuantumPlane.not_isCoideal_span_y_cube`.
3. **Bialgebra quotients and first isomorphism theorems (`PaperLib.Bialgebra.Quotient`,
   `PaperLib.BialgHom`)**:
   surjectivity of `TauCeti`'s `Bialgebra.Quotient.liftBialgHom`, coideal-killing quotient lift
   `PaperLib.Bialgebra.Quotient.liftOfCoideal`, surjective first isomorphism
   `PaperLib.BialgHom.quotientKerEquivOfSurjective`, and field image isomorphism
   `PaperLib.BialgHom.quotientKerEquivRange` onto `BialgHom.rangeBialg`.
4. **Sign-twisted quantum plane presentation of `HopfAlgebra.SweedlerFour R`**: coideal
   `PaperLib.HopfAlgebra.SweedlerFour.quantumPlaneCoideal R = span_R {x² - 1, y²}` and two-sided
   bi-ideal `PaperLib.HopfAlgebra.SweedlerFour.quantumPlaneIdeal R` in
   `TauCeti.QuantumPlane (-1 : R)`, unique surjective bialgebra morphism
   `PaperLib.HopfAlgebra.SweedlerFour.fromQuantumPlane`, and canonical bialgebra equivalence
   `PaperLib.HopfAlgebra.SweedlerFour.quantumPlaneQuotientBialgEquiv`.

## Main declarations

- `PaperLib.Coalgebra.Quotient.liftCoalgHom`, `PaperLib.CoalgHom.isCoideal_ker_of_surjective`,
  `PaperLib.CoalgHom.quotientKerEquivOfSurjective`, `PaperLib.CoalgHom.rangeCoalg`,
  `PaperLib.Subcoalgebra.instCoalgebra`, `PaperLib.Subcoalgebra.subtypeCoalgHom`,
  `PaperLib.CoalgHom.isCoideal_ker`, `PaperLib.CoalgHom.codRestrict`,
  `PaperLib.CoalgHom.rangeRestrict`, `PaperLib.CoalgHom.quotientKerEquivRange`: coalgebra
  quotient universal property, kernel coideals, and first isomorphism theorems.
- `PaperLib.Ideal.twoSidedSpan`, `PaperLib.Ideal.twoSidedSpan_restrictScalars_of_leftIdeal`,
  `PaperLib.TwoSidedIdeal.asIdeal_span_eq_twoSidedSpan`,
  `PaperLib.TwoSidedIdeal.asIdeal_fromIdeal_restrictScalars`,
  `PaperLib.Submodule.IsCoideal.idealSpan`, `PaperLib.Submodule.IsCoideal.twoSidedIdealSpan`,
  `PaperLib.Submodule.IsCoideal.twoSidedIdealFromIdeal`,
  `PaperLib.QuantumPlane.not_isCoideal_span_y_cube`: bi-ideal generation and coideal witnesses.
- `PaperLib.Bialgebra.Quotient.liftBialgHom_surjective`,
  `PaperLib.Bialgebra.Quotient.liftOfCoideal`, `PaperLib.BialgHom.isCoideal_ker_of_surjective`,
  `PaperLib.BialgHom.quotientKerEquivOfSurjective`, `PaperLib.BialgHom.isCoideal_ker`,
  `PaperLib.BialgHom.quotientKerEquivRange`: bialgebra quotient factorizations and first
  isomorphism theorems.
- `PaperLib.HopfAlgebra.SweedlerFour.quantumPlaneCoideal`,
  `PaperLib.HopfAlgebra.SweedlerFour.quantumPlaneIdeal`,
  `PaperLib.HopfAlgebra.SweedlerFour.fromQuantumPlane`,
  `PaperLib.HopfAlgebra.SweedlerFour.toQuantumPlaneQuotient`,
  `PaperLib.HopfAlgebra.SweedlerFour.quantumPlaneQuotientBialgEquiv`: sign-twisted quantum plane
  quotient bialgebra presentation of `H₄(R)`.
-/

public section

open Coalgebra Bialgebra
open scoped TensorProduct

namespace PaperLib

/-! ### 1. Coalgebra quotients, kernel coideals, and first isomorphism theorems -/

namespace Coalgebra.Quotient

section CoalgebraStruct

variable {R C D : Type*} [CommRing R]
  [AddCommGroup C] [Module R C] [CoalgebraStruct R C]
  [AddCommGroup D] [Module R D] [CoalgebraStruct R D]
  (I : _root_.Submodule R C) [I.IsCoideal]

/-- Universal quotient factorization for coalgebras: any `R`-coalgebra homomorphism
`f : C →ₗc[R] D` vanishing on a coideal `I` descends to `(C ⧸ I) →ₗc[R] D`. -/
def liftCoalgHom (f : C →ₗc[R] D) (hf : I ≤ LinearMap.ker (f : C →ₗ[R] D)) :
    (C ⧸ I) →ₗc[R] D where
  toLinearMap := I.liftQ (f : C →ₗ[R] D) hf
  counit_comp := by ext c; exact CoalgHomClass.counit_comp_apply f c
  map_comp_comul := by
    ext c
    simp only [LinearMap.comp_apply, _root_.Submodule.mkQ_apply, _root_.Coalgebra.Quotient.comul_mk,
      _root_.Submodule.liftQ_apply, TensorProduct.map_map, _root_.Submodule.liftQ_mkQ]
    exact CoalgHomClass.map_comp_comul_apply f c

/-- Definitional underlying linear map of `PaperLib.Coalgebra.Quotient.liftCoalgHom`. -/
theorem liftCoalgHom_def (f : C →ₗc[R] D) (hf : I ≤ LinearMap.ker (f : C →ₗ[R] D)) :
    (liftCoalgHom I f hf : (C ⧸ I) →ₗ[R] D) = I.liftQ (f : C →ₗ[R] D) hf := (rfl)

/-- Evaluating `PaperLib.Coalgebra.Quotient.liftCoalgHom I f hf` on a quotient class
`Submodule.Quotient.mk c` returns `f c`. -/
@[simp, grind =]
theorem liftCoalgHom_mk (f : C →ₗc[R] D) (hf : I ≤ LinearMap.ker (f : C →ₗ[R] D)) (c : C) :
    liftCoalgHom I f hf (_root_.Submodule.Quotient.mk c) = f c := (rfl)

/-- Composing `PaperLib.Coalgebra.Quotient.liftCoalgHom I f hf` with `mkQCoalgHom I` recovers `f`.
-/
@[simp] theorem liftCoalgHom_comp_mkQCoalgHom (f : C →ₗc[R] D)
    (hf : I ≤ LinearMap.ker (f : C →ₗ[R] D)) :
    (liftCoalgHom I f hf).comp (_root_.Coalgebra.Quotient.mkQCoalgHom I) = f := by ext c; rfl

/-- Uniqueness of `PaperLib.Coalgebra.Quotient.liftCoalgHom`: any coalgebra homomorphism
`g : (C ⧸ I) →ₗc[R] D` satisfying `g ∘ mkQCoalgHom I = f` equals `liftCoalgHom I f hf`. -/
theorem liftCoalgHom_unique (f : C →ₗc[R] D) (hf : I ≤ LinearMap.ker (f : C →ₗ[R] D))
    (g : (C ⧸ I) →ₗc[R] D) (hg : g.comp (_root_.Coalgebra.Quotient.mkQCoalgHom I) = f) :
    g = liftCoalgHom I f hf := by
  ext q; obtain ⟨c, rfl⟩ := _root_.Submodule.Quotient.mk_surjective I q
  exact (_root_.CoalgHom.congr_fun hg c).trans (liftCoalgHom_mk I f hf c).symm

/-- Whenever `f : C →ₗc[R] D` is surjective, `liftCoalgHom I f hf` is surjective. -/
theorem liftCoalgHom_surjective {f : C →ₗc[R] D} (hf : I ≤ LinearMap.ker (f : C →ₗ[R] D))
    (hsurj : Function.Surjective f) : Function.Surjective (liftCoalgHom I f hf) := fun d ↦ by
  obtain ⟨c, rfl⟩ := hsurj d; exact ⟨_root_.Submodule.Quotient.mk c, rfl⟩

/-- When `I = ker f` and `f` is surjective, `liftCoalgHom I f` is bijective. -/
theorem liftCoalgHom_bijective_of_ker_eq {f : C →ₗc[R] D}
    (hker : LinearMap.ker (f : C →ₗ[R] D) = I) (hsurj : Function.Surjective f) :
    Function.Bijective (liftCoalgHom I f hker.ge) := by
  refine ⟨(injective_iff_map_eq_zero _).mpr fun q hq ↦ ?_, liftCoalgHom_surjective I hker.ge hsurj⟩
  obtain ⟨c, rfl⟩ := _root_.Submodule.Quotient.mk_surjective I q
  rw [_root_.Submodule.Quotient.mk_eq_zero, ← hker, LinearMap.mem_ker]; exact hq

end CoalgebraStruct

end Coalgebra.Quotient

section CoalgHomRangeAndFirstIso

universe u v w

namespace CoalgHom

/-- Image of a coalgebra homomorphism `f : C →ₗc[R] D` as a bundled `TauCeti.Subcoalgebra`. -/
def rangeCoalg {R : Type u} [CommSemiring R]
    {C : Type v} [AddCommMonoid C] [Module R C] [CoalgebraStruct R C]
    {D : Type w} [AddCommMonoid D] [Module R D] [CoalgebraStruct R D]
    (f : C →ₗc[R] D) : TauCeti.Subcoalgebra R D :=
  (⊤ : TauCeti.Subcoalgebra R C).map f

/-- Definitional unfolding of `PaperLib.CoalgHom.rangeCoalg`. -/
theorem rangeCoalg_def {R : Type u} [CommSemiring R]
    {C : Type v} [AddCommMonoid C] [Module R C] [CoalgebraStruct R C]
    {D : Type w} [AddCommMonoid D] [Module R D] [CoalgebraStruct R D]
    (f : C →ₗc[R] D) : rangeCoalg f = (⊤ : TauCeti.Subcoalgebra R C).map f := (rfl)

/-- An element belongs to `rangeCoalg f` if and only if it lies in the range of `f`. -/
@[simp, grind =] theorem mem_rangeCoalg {R : Type u} [CommSemiring R]
    {C : Type v} [AddCommMonoid C] [Module R C] [CoalgebraStruct R C]
    {D : Type w} [AddCommMonoid D] [Module R D] [CoalgebraStruct R D]
    {f : C →ₗc[R] D} {d : D} : d ∈ rangeCoalg f ↔ ∃ c : C, f c = d := by
  rw [rangeCoalg_def, TauCeti.Subcoalgebra.mem_map]; simp

/-- Underlying submodule of `rangeCoalg f` equals `LinearMap.range (f : C →ₗ[R] D)`. -/
@[simp, grind =] theorem toSubmodule_rangeCoalg {R : Type u} [CommSemiring R]
    {C : Type v} [AddCommMonoid C] [Module R C] [CoalgebraStruct R C]
    {D : Type w} [AddCommMonoid D] [Module R D] [CoalgebraStruct R D]
    (f : C →ₗc[R] D) : (rangeCoalg f).toSubmodule = LinearMap.range (f : C →ₗ[R] D) :=
  TauCeti.Subcoalgebra.map_top_toSubmodule f

section CommRing

variable {R : Type u} [CommRing R]
  {C : Type v} [AddCommGroup C] [Module R C] [CoalgebraStruct R C]
  {D : Type w} [AddCommGroup D] [Module R D] [CoalgebraStruct R D]

/-- The kernel of any surjective `R`-coalgebra homomorphism `f : C →ₗc[R] D` is a coideal of `C`. -/
theorem isCoideal_ker_of_surjective {f : C →ₗc[R] D} (hf : Function.Surjective f) :
    (LinearMap.ker (f : C →ₗ[R] D)).IsCoideal where
  counit_eq_zero {x} hx := by
    have hx0 : f x = 0 := LinearMap.mem_ker.mp hx
    rw [← CoalgHomClass.counit_comp_apply f x, hx0, map_zero]
  map_mkQ_comul_eq_zero {x} hx := by
    have hx0 : f x = 0 := LinearMap.mem_ker.mp hx
    let J := LinearMap.ker (f : C →ₗ[R] D)
    let e : (C ⧸ J) ≃ₗ[R] D := LinearMap.quotKerEquivOfSurjective (f : C →ₗ[R] D) hf
    have he : e.toLinearMap ∘ₗ J.mkQ = (f : C →ₗ[R] D) := by ext c; rfl
    apply (TensorProduct.congr e e).injective
    change TensorProduct.map e.toLinearMap e.toLinearMap
      (TensorProduct.map J.mkQ J.mkQ (comul x)) = (TensorProduct.congr e e) 0
    rw [map_zero, TensorProduct.map_map, he,
      CoalgHomClass.map_comp_comul_apply f x, hx0, map_zero]

/-- First isomorphism theorem for surjective `R`-coalgebra homomorphisms: `f : C →ₗc[R] D` induces a
canonical `R`-coalgebra equivalence `(C ⧸ ker f) ≃ₗc[R] D` (with the `IsCoideal` instance supplied
via `isCoideal_ker_of_surjective hf`). -/
noncomputable def quotientKerEquivOfSurjective (f : C →ₗc[R] D) (hf : Function.Surjective f)
    [(LinearMap.ker (f : C →ₗ[R] D)).IsCoideal] :
    (C ⧸ LinearMap.ker (f : C →ₗ[R] D)) ≃ₗc[R] D :=
  CoalgEquiv.ofBijective
    (f := PaperLib.Coalgebra.Quotient.liftCoalgHom (LinearMap.ker (f : C →ₗ[R] D)) f le_rfl)
    (PaperLib.Coalgebra.Quotient.liftCoalgHom_bijective_of_ker_eq _ rfl hf)

/-- Definitional underlying coalgebra homomorphism of
`PaperLib.CoalgHom.quotientKerEquivOfSurjective`. -/
theorem quotientKerEquivOfSurjective_def (f : C →ₗc[R] D) (hf : Function.Surjective f)
    [(LinearMap.ker (f : C →ₗ[R] D)).IsCoideal] :
    (quotientKerEquivOfSurjective f hf).toCoalgHom =
      PaperLib.Coalgebra.Quotient.liftCoalgHom (LinearMap.ker (f : C →ₗ[R] D)) f le_rfl := by
  ext q; rfl

/-- Evaluating `quotientKerEquivOfSurjective f hf` on `Submodule.Quotient.mk c` returns `f c`. -/
@[simp, grind =]
theorem quotientKerEquivOfSurjective_mk (f : C →ₗc[R] D) (hf : Function.Surjective f)
    [(LinearMap.ker (f : C →ₗ[R] D)).IsCoideal] (c : C) :
    quotientKerEquivOfSurjective f hf (_root_.Submodule.Quotient.mk c) = f c := by
  rw [quotientKerEquivOfSurjective, CoalgEquiv.ofBijective_apply,
    PaperLib.Coalgebra.Quotient.liftCoalgHom_mk]

/-- Evaluating `(quotientKerEquivOfSurjective f hf).symm` on `f c` yields
`Submodule.Quotient.mk c`. -/
@[simp, grind =]
theorem quotientKerEquivOfSurjective_symm_apply (f : C →ₗc[R] D) (hf : Function.Surjective f)
    [(LinearMap.ker (f : C →ₗ[R] D)).IsCoideal] (c : C) :
    (quotientKerEquivOfSurjective f hf).symm (f c) = _root_.Submodule.Quotient.mk c := by
  apply EquivLike.injective (quotientKerEquivOfSurjective f hf)
  rw [CoalgEquiv.apply_symm_apply, quotientKerEquivOfSurjective_mk]

end CommRing

end CoalgHom

namespace Subcoalgebra

/-- `AddSubgroupClass` instance on `TauCeti.Subcoalgebra R C` over a commutative ring `R`. -/
instance instAddSubgroupClass {R : Type u} [CommRing R]
    {C : Type v} [AddCommGroup C] [Module R C] [CoalgebraStruct R C] :
    AddSubgroupClass (TauCeti.Subcoalgebra R C) C where
  neg_mem {D _} hx := D.carrier.neg_mem hx

variable {K : Type u} [Field K] {C : Type v} [AddCommGroup C] [Module K C] [Coalgebra K C]

/-- Canonical `K`-linear equivalence `E.toSubmodule ≃ₗ[K] E` for `E : TauCeti.Subcoalgebra K C`. -/
def toSubmoduleLinearEquiv (E : TauCeti.Subcoalgebra K C) : E.toSubmodule ≃ₗ[K] E where
  toFun x := ⟨x.val, x.property⟩
  invFun x := ⟨x.val, x.property⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

/-- Definitional evaluation of `PaperLib.Subcoalgebra.toSubmoduleLinearEquiv`. -/
theorem toSubmoduleLinearEquiv_def (E : TauCeti.Subcoalgebra K C) (x : E.toSubmodule) :
    (toSubmoduleLinearEquiv E x : C) = (x : C) := (rfl)

/-- Induced `CoalgebraStruct K E` on `E : TauCeti.Subcoalgebra K C` over a field `K`. -/
noncomputable instance instCoalgebraStruct (E : TauCeti.Subcoalgebra K C) :
    CoalgebraStruct K E where
  comul := TensorProduct.map (toSubmoduleLinearEquiv E).toLinearMap
      (toSubmoduleLinearEquiv E).toLinearMap ∘ₗ E.comulLinearMap ∘ₗ
      (toSubmoduleLinearEquiv E).symm.toLinearMap
  counit := counit (R := K) (A := C) ∘ₗ E.toSubmodule.subtype ∘ₗ
      (toSubmoduleLinearEquiv E).symm.toLinearMap

private lemma map_subtype_comul_eq (E : TauCeti.Subcoalgebra K C) (x : E) :
    TensorProduct.map (E.toSubmodule.subtype ∘ₗ (toSubmoduleLinearEquiv E).symm.toLinearMap)
        (E.toSubmodule.subtype ∘ₗ (toSubmoduleLinearEquiv E).symm.toLinearMap)
        (comul (R := K) x) = comul (R := K) (x : C) := by
  let ι := E.toSubmodule.subtype ∘ₗ (toSubmoduleLinearEquiv E).symm.toLinearMap
  have h1 : ι ∘ₗ (toSubmoduleLinearEquiv E).toLinearMap = E.toSubmodule.subtype := by ext y; rfl
  change TensorProduct.map ι ι
    (TensorProduct.map (toSubmoduleLinearEquiv E).toLinearMap (toSubmoduleLinearEquiv E).toLinearMap
      (E.comulLinearMap ((toSubmoduleLinearEquiv E).symm x))) = comul (x : C)
  rw [TensorProduct.map_map, h1]
  exact E.map_subtype_comulLinearMap ((toSubmoduleLinearEquiv E).symm x)

/-- Induced `Coalgebra K E` structure on any bundled subcoalgebra `E : TauCeti.Subcoalgebra K C`
over a field `K`. -/
noncomputable instance instCoalgebra (E : TauCeti.Subcoalgebra K C) : Coalgebra K E where
  coassoc := by
    let ι : E →ₗ[K] C := E.toSubmodule.subtype ∘ₗ (toSubmoduleLinearEquiv E).symm.toLinearMap
    let ι₂ : E ⊗[K] E →ₗ[K] C ⊗[K] C := TensorProduct.map ι ι
    have hinj : Function.Injective (TensorProduct.map ι ι₂) :=
      TensorProduct.map_injective_of_flat_flat ι ι₂ Subtype.val_injective
        (TensorProduct.map_injective_of_flat_flat ι ι Subtype.val_injective Subtype.val_injective)
    ext x; apply hinj
    have h1 : TensorProduct.map ι ι₂ ∘ₗ (TensorProduct.assoc K E E E).toLinearMap =
        (TensorProduct.assoc K C C C).toLinearMap ∘ₗ TensorProduct.map ι₂ ι := by ext a b c; rfl
    have h2 : TensorProduct.map ι₂ ι ∘ₗ (comul (R := K) (A := E)).rTensor E =
        (comul (R := K) (A := C)).rTensor C ∘ₗ ι₂ :=
      TensorProduct.ext' fun a b ↦ congrArg (· ⊗ₜ[K] (b : C)) (map_subtype_comul_eq E a)
    have h3 : TensorProduct.map ι ι₂ ∘ₗ (comul (R := K) (A := E)).lTensor E =
        (comul (R := K) (A := C)).lTensor C ∘ₗ ι₂ :=
      TensorProduct.ext' fun a b ↦ congrArg ((a : C) ⊗ₜ[K] ·) (map_subtype_comul_eq E b)
    have hL := LinearMap.congr_fun
      (show TensorProduct.map ι ι₂ ∘ₗ (TensorProduct.assoc K E E E).toLinearMap ∘ₗ
          (comul (R := K) (A := E)).rTensor E =
          (TensorProduct.assoc K C C C).toLinearMap ∘ₗ (comul (R := K) (A := C)).rTensor C ∘ₗ ι₂ by
        rw [← LinearMap.comp_assoc, h1, LinearMap.comp_assoc, h2])
      (comul x)
    have hR := LinearMap.congr_fun h3 (comul x)
    exact hL.trans ((congrArg _ (congrArg _ (map_subtype_comul_eq E x))).trans
      ((_root_.Coalgebra.coassoc_apply (R := K) (x : C)).trans
        ((congrArg _ (map_subtype_comul_eq E x)).symm.trans hR.symm)))
  rTensor_counit_comp_comul := by
    let ι : E →ₗ[K] C := E.toSubmodule.subtype ∘ₗ (toSubmoduleLinearEquiv E).symm.toLinearMap
    ext x; apply Module.Flat.lTensor_preserves_injective_linearMap ι Subtype.val_injective
    have hmap : ι.lTensor K ∘ₗ (counit (R := K) (A := E)).rTensor E =
        (counit (R := K) (A := C)).rTensor C ∘ₗ TensorProduct.map ι ι := by ext a b; rfl
    exact (LinearMap.congr_fun hmap (comul x)).trans
      ((congrArg ((counit (R := K) (A := C)).rTensor C) (map_subtype_comul_eq E x)).trans
        (_root_.Coalgebra.rTensor_counit_comul (R := K) (x : C)))
  lTensor_counit_comp_comul := by
    let ι : E →ₗ[K] C := E.toSubmodule.subtype ∘ₗ (toSubmoduleLinearEquiv E).symm.toLinearMap
    ext x; apply Module.Flat.rTensor_preserves_injective_linearMap ι Subtype.val_injective
    have hmap : ι.rTensor K ∘ₗ (counit (R := K) (A := E)).lTensor E =
        (counit (R := K) (A := C)).lTensor C ∘ₗ TensorProduct.map ι ι := by ext a b; rfl
    exact (LinearMap.congr_fun hmap (comul x)).trans
      ((congrArg ((counit (R := K) (A := C)).lTensor C) (map_subtype_comul_eq E x)).trans
        (_root_.Coalgebra.lTensor_counit_comul (R := K) (x : C)))

/-- The induced counit on a subcoalgebra `E` agrees with the ambient counit on `C`. -/
@[simp, grind =] theorem counit_coe (E : TauCeti.Subcoalgebra K C) (x : E) :
    counit (R := K) x = counit (R := K) (x : C) := (rfl)

/-- Canonical injective `K`-coalgebra homomorphism `E →ₗc[K] C` of `E : TauCeti.Subcoalgebra K C`.
-/
noncomputable def subtypeCoalgHom (E : TauCeti.Subcoalgebra K C) : E →ₗc[K] C where
  toLinearMap := E.toSubmodule.subtype ∘ₗ (toSubmoduleLinearEquiv E).symm.toLinearMap
  counit_comp := by ext x; rfl
  map_comp_comul := by
    ext x
    let ι := E.toSubmodule.subtype ∘ₗ (toSubmoduleLinearEquiv E).symm.toLinearMap
    have h1 : ι ∘ₗ (toSubmoduleLinearEquiv E).toLinearMap = E.toSubmodule.subtype := by ext y; rfl
    change TensorProduct.map ι ι
      (TensorProduct.map (toSubmoduleLinearEquiv E).toLinearMap
        (toSubmoduleLinearEquiv E).toLinearMap
        (E.comulLinearMap ((toSubmoduleLinearEquiv E).symm x))) = comul (x : C)
    rw [TensorProduct.map_map, h1]
    exact E.map_subtype_comulLinearMap ((toSubmoduleLinearEquiv E).symm x)

/-- Evaluating `subtypeCoalgHom E` at `x : E` returns `(x : C)`. -/
@[simp, grind =] theorem subtypeCoalgHom_apply (E : TauCeti.Subcoalgebra K C) (x : E) :
    subtypeCoalgHom E x = (x : C) := (rfl)

/-- The canonical coalgebra inclusion `subtypeCoalgHom E : E →ₗc[K] C` of a subcoalgebra is
injective. -/
theorem subtypeCoalgHom_injective (E : TauCeti.Subcoalgebra K C) :
    Function.Injective (subtypeCoalgHom E) := Subtype.val_injective

end Subcoalgebra

namespace CoalgHom

variable {K : Type u} [Field K]
  {C : Type v} [AddCommGroup C] [Module K C] [Coalgebra K C]
  {D : Type w} [AddCommGroup D] [Module K D] [Coalgebra K D]

/-- Over a field `K`, the kernel of any (not necessarily surjective) `K`-coalgebra homomorphism
`f : C →ₗc[K] D` is a coideal of `C`. -/
instance isCoideal_ker (f : C →ₗc[K] D) : (LinearMap.ker (f : C →ₗ[K] D)).IsCoideal where
  counit_eq_zero {x} hx := by
    have hx0 : f x = 0 := LinearMap.mem_ker.mp hx
    rw [← CoalgHomClass.counit_comp_apply f x, hx0, map_zero]
  map_mkQ_comul_eq_zero {x} hx := by
    have hx0 : f x = 0 := LinearMap.mem_ker.mp hx
    let L := LinearMap.ker (f : C →ₗ[K] D)
    let g : (C ⧸ L) →ₗ[K] D := L.liftQ (f : C →ₗ[K] D) le_rfl
    have hg : g ∘ₗ L.mkQ = (f : C →ₗ[K] D) := L.liftQ_mkQ (f : C →ₗ[K] D) le_rfl
    have hginj : Function.Injective g := (injective_iff_map_eq_zero g).mpr fun q hq ↦ by
      obtain ⟨c, rfl⟩ := _root_.Submodule.Quotient.mk_surjective L q
      exact (_root_.Submodule.Quotient.mk_eq_zero L).mpr hq
    apply TensorProduct.map_injective_of_flat_flat g g hginj hginj
    rw [map_zero, TensorProduct.map_map, hg,
      CoalgHomClass.map_comp_comul_apply f x, hx0, map_zero]

/-- Codomain restriction of a `K`-coalgebra homomorphism `f : C →ₗc[K] D` to a subcoalgebra
`E : TauCeti.Subcoalgebra K D` containing its image. -/
noncomputable def codRestrict (f : C →ₗc[K] D) (E : TauCeti.Subcoalgebra K D)
    (h : ∀ c, f c ∈ E) : C →ₗc[K] E where
  toLinearMap :=
    { toFun := fun c ↦ ⟨f c, h c⟩
      map_add' := fun a b ↦ Subtype.ext (map_add f a b)
      map_smul' := fun r a ↦ Subtype.ext (map_smul f r a) }
  counit_comp := by
    ext c
    exact CoalgHomClass.counit_comp_apply f c
  map_comp_comul := by
    ext c
    let ι : E →ₗ[K] D := (Subcoalgebra.subtypeCoalgHom E : E →ₗ[K] D)
    apply TensorProduct.map_injective_of_flat_flat ι ι (Subcoalgebra.subtypeCoalgHom_injective E)
      (Subcoalgebra.subtypeCoalgHom_injective E)
    have hcomp : TensorProduct.map ι ι ∘ₗ
        TensorProduct.map
          { toFun := fun x ↦ (⟨f x, h x⟩ : E)
            map_add' := fun a b ↦ Subtype.ext (map_add f a b)
            map_smul' := fun r a ↦ Subtype.ext (map_smul f r a) }
          { toFun := fun x ↦ (⟨f x, h x⟩ : E)
            map_add' := fun a b ↦ Subtype.ext (map_add f a b)
            map_smul' := fun r a ↦ Subtype.ext (map_smul f r a) } =
        TensorProduct.map (f : C →ₗ[K] D) (f : C →ₗ[K] D) := by ext a b; rfl
    simp only [LinearMap.comp_apply]
    exact (LinearMap.congr_fun hcomp (comul c)).trans
      ((CoalgHomClass.map_comp_comul_apply f c).trans
        (CoalgHomClass.map_comp_comul_apply (Subcoalgebra.subtypeCoalgHom E) ⟨f c, h c⟩).symm)

/-- Coercion of `codRestrict f E h c` to `D` equals `f c`. -/
@[simp, grind =] theorem coe_codRestrict_apply (f : C →ₗc[K] D) (E : TauCeti.Subcoalgebra K D)
    (h : ∀ c, f c ∈ E) (c : C) : (codRestrict f E h c : D) = f c := (rfl)

/-- Composing `Subcoalgebra.subtypeCoalgHom E` with `codRestrict f E h` recovers `f`. -/
@[simp] theorem subtypeCoalgHom_comp_codRestrict (f : C →ₗc[K] D) (E : TauCeti.Subcoalgebra K D)
    (h : ∀ c, f c ∈ E) : (Subcoalgebra.subtypeCoalgHom E).comp (codRestrict f E h) = f := by
  ext c; rfl

/-- Corestriction of a `K`-coalgebra homomorphism `f : C →ₗc[K] D` onto its image subcoalgebra
`rangeCoalg f`. -/
noncomputable def rangeRestrict (f : C →ₗc[K] D) : C →ₗc[K] rangeCoalg f :=
  codRestrict f (rangeCoalg f) fun c ↦ mem_rangeCoalg.mpr ⟨c, rfl⟩

/-- Definitional unfolding of `PaperLib.CoalgHom.rangeRestrict`. -/
theorem rangeRestrict_def (f : C →ₗc[K] D) :
    rangeRestrict f = codRestrict f (rangeCoalg f) (fun c ↦ mem_rangeCoalg.mpr ⟨c, rfl⟩) := (rfl)

/-- Coercion of `rangeRestrict f c` to `D` equals `f c`. -/
@[simp, grind =]
theorem coe_rangeRestrict_apply (f : C →ₗc[K] D) (c : C) : (rangeRestrict f c : D) = f c := (rfl)

/-- `PaperLib.CoalgHom.rangeRestrict` is surjective onto `rangeCoalg f`. -/
theorem rangeRestrict_surjective (f : C →ₗc[K] D) : Function.Surjective (rangeRestrict f) := fun y ↦
  let ⟨c, hc⟩ := mem_rangeCoalg.mp y.property; ⟨c, Subtype.ext hc⟩

/-- Corestricting `f : C →ₗc[K] D` onto `rangeCoalg f` preserves its linear-map kernel. -/
@[simp] theorem ker_rangeRestrict (f : C →ₗc[K] D) :
    LinearMap.ker (rangeRestrict f : C →ₗ[K] rangeCoalg f) = LinearMap.ker (f : C →ₗ[K] D) := by
  ext c; simp [← Subtype.coe_inj]

/-- First isomorphism theorem for an arbitrary `K`-coalgebra homomorphism `f : C →ₗc[K] D` over a
field `K`: `C ⧸ ker f` is canonically isomorphic as a `K`-coalgebra to `rangeCoalg f`. -/
noncomputable def quotientKerEquivRange (f : C →ₗc[K] D) :
    (C ⧸ LinearMap.ker (f : C →ₗ[K] D)) ≃ₗc[K] rangeCoalg f :=
  CoalgEquiv.ofBijective
    (f := PaperLib.Coalgebra.Quotient.liftCoalgHom (LinearMap.ker (f : C →ₗ[K] D))
      (rangeRestrict f) (ker_rangeRestrict f).ge)
    (PaperLib.Coalgebra.Quotient.liftCoalgHom_bijective_of_ker_eq _ (ker_rangeRestrict f)
      (rangeRestrict_surjective f))

/-- Definitional underlying coalgebra homomorphism of `PaperLib.CoalgHom.quotientKerEquivRange`. -/
theorem quotientKerEquivRange_def (f : C →ₗc[K] D) :
    (quotientKerEquivRange f).toCoalgHom =
      PaperLib.Coalgebra.Quotient.liftCoalgHom (LinearMap.ker (f : C →ₗ[K] D))
        (rangeRestrict f) (ker_rangeRestrict f).ge := by ext q; rfl

/-- Evaluation of `quotientKerEquivRange f` on a quotient class `Submodule.Quotient.mk c`. -/
@[simp, grind =] theorem quotientKerEquivRange_mk (f : C →ₗc[K] D) (c : C) :
    quotientKerEquivRange f (_root_.Submodule.Quotient.mk c) = rangeRestrict f c := (rfl)

/-- Evaluating `(quotientKerEquivRange f).symm` on `rangeRestrict f c` recovers
`Submodule.Quotient.mk c`. -/
@[simp, grind =] theorem quotientKerEquivRange_symm_rangeRestrict (f : C →ₗc[K] D) (c : C) :
    (quotientKerEquivRange f).symm (rangeRestrict f c) = _root_.Submodule.Quotient.mk c := by
  apply EquivLike.injective (quotientKerEquivRange f)
  rw [CoalgEquiv.apply_symm_apply, quotientKerEquivRange_mk]

end CoalgHom

end CoalgHomRangeAndFirstIso

/-! ### 2. One-sided and two-sided bi-ideal generation and coideal witnesses -/

section BiIdealGeneration

universe u v

namespace Ideal

/-- Two-sided ideal generated by `s : Set B` in a semiring `B`. -/
def twoSidedSpan {B : Type v} [Semiring B] (s : Set B) : _root_.Ideal B :=
  _root_.Ideal.span {z : B | ∃ a x b : B, x ∈ s ∧ a * x * b = z}

/-- Definitional unfolding of `PaperLib.Ideal.twoSidedSpan`. -/
theorem twoSidedSpan_def {B : Type v} [Semiring B] (s : Set B) :
    twoSidedSpan s = _root_.Ideal.span {z : B | ∃ a x b : B, x ∈ s ∧ a * x * b = z} := (rfl)

/-- Every generator in `s` belongs to `PaperLib.Ideal.twoSidedSpan s`. -/
theorem subset_twoSidedSpan {B : Type v} [Semiring B] {s : Set B} :
    s ⊆ (twoSidedSpan s : Set B) := fun x hx ↦
  _root_.Ideal.subset_span ⟨1, x, 1, hx, by simp⟩

/-- `PaperLib.Ideal.twoSidedSpan s` is a two-sided ideal of `B`. -/
instance instIsTwoSidedTwoSidedSpan {B : Type v} [Semiring B] (s : Set B) :
    (twoSidedSpan s).IsTwoSided where
  mul_mem_of_left {z} d hz := by
    refine _root_.Submodule.span_induction (p := fun z _ ↦ z * d ∈ twoSidedSpan s) ?_ (by simp)
      (fun x y _ _ hx hy ↦ by rw [add_mul]; exact (twoSidedSpan s).add_mem hx hy)
      (fun a x _ hx ↦ by
        rw [smul_eq_mul, mul_assoc]; exact (twoSidedSpan s).mul_mem_left a hx) hz
    rintro _ ⟨a, x, b, hx, rfl⟩
    exact _root_.Ideal.subset_span ⟨a, x, b * d, hx, by simp only [mul_assoc]⟩

/-- Universal minimality of `PaperLib.Ideal.twoSidedSpan`: `twoSidedSpan s ≤ J ↔ s ⊆ J` for
two-sided `J`. -/
@[simp, grind =] theorem twoSidedSpan_le_iff {B : Type v} [Semiring B] {s : Set B}
    {J : _root_.Ideal B} [J.IsTwoSided] : twoSidedSpan s ≤ J ↔ s ⊆ J := by
  refine ⟨fun h ↦ subset_twoSidedSpan.trans h, fun hs ↦ _root_.Ideal.span_le.mpr ?_⟩
  rintro _ ⟨a, x, b, hx, rfl⟩; exact J.mul_mem_right b (J.mul_mem_left a (hs hx))

/-- Over any commutative semiring `R` and `R`-algebra `B`, the underlying `R`-submodule of the
two-sided ideal generated by a left ideal `L : Ideal B` equals `span_R {x * b | x ∈ L, b ∈ B}`. -/
theorem twoSidedSpan_restrictScalars_of_leftIdeal {R : Type u} [CommSemiring R]
    {B : Type v} [Semiring B] [Algebra R B] (L : _root_.Ideal B) :
    (twoSidedSpan (L : Set B)).restrictScalars R =
      _root_.Submodule.span R {y : B | ∃ x ∈ L, ∃ b : B, x * b = y} := by
  let S : _root_.Submodule R B := _root_.Submodule.span R {y : B | ∃ x ∈ L, ∃ b : B, x * b = y}
  have hmul : ∀ (a : B) {z : B}, z ∈ S → a * z ∈ S := fun a {z} hz ↦ by
    refine _root_.Submodule.span_induction (p := fun z _ ↦ a * z ∈ S) ?_ (by simp)
      (fun u v _ _ hu hv ↦ by rw [mul_add]; exact S.add_mem hu hv)
      (fun r u _ hu ↦ by rw [mul_smul_comm]; exact S.smul_mem r hu) hz
    rintro _ ⟨x, hx, b, rfl⟩
    exact _root_.Submodule.subset_span ⟨a * x, L.mul_mem_left a hx, b, mul_assoc a x b⟩
  refine le_antisymm (fun z hz ↦ ?_) (_root_.Submodule.span_le.mpr ?_)
  · refine _root_.Submodule.span_induction ?_ S.zero_mem (fun _ _ _ _ ↦ S.add_mem)
      (fun a _ _ hu ↦ hmul a hu) hz
    rintro _ ⟨a, x, b, hx, rfl⟩
    exact _root_.Submodule.subset_span ⟨a * x, L.mul_mem_left a hx, b, rfl⟩
  · rintro _ ⟨x, hx, b, rfl⟩; exact _root_.Ideal.subset_span ⟨1, x, b, hx, by simp⟩

end Ideal

namespace TwoSidedIdeal

/-- Over a ring `B`, `(TwoSidedIdeal.span s).asIdeal` coincides with
`PaperLib.Ideal.twoSidedSpan s`. -/
theorem asIdeal_span_eq_twoSidedSpan {B : Type v} [Ring B] (s : Set B) :
    (_root_.TwoSidedIdeal.span s).asIdeal = PaperLib.Ideal.twoSidedSpan s := by
  refine le_antisymm (fun x hx ↦ ?_)
    ((PaperLib.Ideal.twoSidedSpan_le_iff (J := (_root_.TwoSidedIdeal.span s).asIdeal)).mpr
      _root_.TwoSidedIdeal.subset_span)
  rw [_root_.TwoSidedIdeal.mem_asIdeal] at hx
  have hle : _root_.TwoSidedIdeal.span s ≤ (PaperLib.Ideal.twoSidedSpan s).toTwoSided :=
    _root_.TwoSidedIdeal.span_le.mpr fun y hy ↦ by
      rw [SetLike.mem_coe, _root_.Ideal.mem_toTwoSided]
      exact PaperLib.Ideal.subset_twoSidedSpan hy
  exact _root_.Ideal.mem_toTwoSided.mp (hle hx)

/-- Over a commutative ring `R` and `R`-algebra `B`, the underlying `R`-submodule of
`(TwoSidedIdeal.fromIdeal L).asIdeal` equals `Submodule.span R {y | ∃ x ∈ L, ∃ b : B, x * b = y}`.
-/
theorem asIdeal_fromIdeal_restrictScalars {R : Type u} [CommRing R]
    {B : Type v} [Ring B] [Algebra R B] (L : _root_.Ideal B) :
    ((_root_.TwoSidedIdeal.fromIdeal L).asIdeal).restrictScalars R =
      _root_.Submodule.span R {y : B | ∃ x ∈ L, ∃ b : B, x * b = y} := by
  change ((_root_.TwoSidedIdeal.span (L : Set B)).asIdeal).restrictScalars R = _
  rw [asIdeal_span_eq_twoSidedSpan, PaperLib.Ideal.twoSidedSpan_restrictScalars_of_leftIdeal]

end TwoSidedIdeal

section BialgebraCoideals

variable {R : Type u} [CommRing R] {B : Type v} [Ring B] [Bialgebra R B]

namespace Submodule.IsCoideal

/-- For any coideal `V : Submodule R B` of an `R`-bialgebra `B`, the left ideal
`Ideal.span (V : Set B)` generated by `V` has a coideal as its underlying `R`-submodule. -/
theorem idealSpan (V : _root_.Submodule R B) [V.IsCoideal] :
    ((_root_.Ideal.span (V : Set B)).restrictScalars R).IsCoideal := by
  let J : _root_.Ideal B := _root_.Ideal.span (V : Set B)
  let M : _root_.Ideal (B ⊗[R] B) := J.rightTensorIdeal R B ⊔ J.leftTensorIdeal R B
  have hle : V ≤ J.restrictScalars R := fun _ hv ↦ _root_.Ideal.subset_span hv
  have hmemM : ∀ z : B ⊗[R] B, z ∈ M ↔
      z ∈ LinearMap.range ((J.restrictScalars R).subtype.lTensor B) ⊔
        LinearMap.range ((J.restrictScalars R).subtype.rTensor B) := fun z ↦ by
    rw [_root_.Submodule.mem_sup, _root_.Submodule.mem_sup]
    exact exists_congr fun u ↦ and_congr (_root_.Ideal.mem_rightTensorIdeal_iff R B) <|
      exists_congr fun w ↦ and_congr_left fun _ ↦ _root_.Ideal.mem_leftTensorIdeal_iff R B
  rw [_root_.Submodule.isCoideal_iff_comul_mem]
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ (hmemM (comul x)).mp ?_⟩
  · refine _root_.Submodule.span_induction
      (fun v hv ↦ _root_.Submodule.IsCoideal.counit_eq_zero (I := V) hv) (map_zero _)
      (fun u w _ _ hu hw ↦ by rw [map_add, hu, hw, add_zero])
      (fun a u _ hu ↦ by rw [smul_eq_mul, Bialgebra.counit_mul, hu, mul_zero]) hx
  · refine _root_.Submodule.span_induction (p := fun x _ ↦ comul x ∈ M) (fun v hv ↦ ?_)
      (by rw [map_zero]; exact M.zero_mem)
      (fun u w _ _ hu hw ↦ by rw [map_add]; exact M.add_mem hu hw)
      (fun a u _ hu ↦ by rw [smul_eq_mul, Bialgebra.comul_mul]; exact M.mul_mem_left (comul a) hu)
      hx
    have hv' := ((_root_.Submodule.isCoideal_iff_comul_mem V).mp inferInstance).2 v hv
    have hsup : LinearMap.range (V.subtype.lTensor B) ⊔ LinearMap.range (V.subtype.rTensor B) ≤
        LinearMap.range ((J.restrictScalars R).subtype.lTensor B) ⊔
          LinearMap.range ((J.restrictScalars R).subtype.rTensor B) := sup_le_sup ?_ ?_
    · exact (hmemM (comul v)).mpr (hsup hv')
    · rintro _ ⟨t, rfl⟩
      refine ⟨TensorProduct.map LinearMap.id (_root_.Submodule.inclusion hle) t, ?_⟩
      have hc : (J.restrictScalars R).subtype.lTensor B ∘ₗ
          TensorProduct.map LinearMap.id (_root_.Submodule.inclusion hle) =
            V.subtype.lTensor B := by
        ext b y; rfl
      exact LinearMap.congr_fun hc t
    · rintro _ ⟨t, rfl⟩
      refine ⟨TensorProduct.map (_root_.Submodule.inclusion hle) LinearMap.id t, ?_⟩
      have hc : (J.restrictScalars R).subtype.rTensor B ∘ₗ
          TensorProduct.map (_root_.Submodule.inclusion hle) LinearMap.id =
            V.subtype.rTensor B := by
        ext y b; rfl
      exact LinearMap.congr_fun hc t

/-- For any coideal `V : Submodule R B` of an `R`-bialgebra `B`, the two-sided ideal
`(TwoSidedIdeal.span (V : Set B)).asIdeal` generated by `V` is a two-sided bi-ideal of `B`. -/
instance twoSidedIdealSpan (V : _root_.Submodule R B) [V.IsCoideal] :
    (((_root_.TwoSidedIdeal.span (V : Set B)).asIdeal).restrictScalars R).IsCoideal where
  counit_eq_zero {x} hx := by
    rw [_root_.Submodule.restrictScalars_mem, _root_.TwoSidedIdeal.mem_asIdeal] at hx
    refine _root_.TwoSidedIdeal.span_induction (p := fun x _ ↦ counit (R := R) x = 0)
      (fun v hv ↦ _root_.Submodule.IsCoideal.counit_eq_zero (I := V) hv) (map_zero _)
      (fun u w _ _ hu hw ↦ by rw [map_add, hu, hw, add_zero])
      (fun u _ hu ↦ by rw [map_neg, hu, neg_zero])
      (fun a u _ hu ↦ by rw [Bialgebra.counit_mul, hu, mul_zero])
      (fun b u _ hu ↦ by rw [Bialgebra.counit_mul, hu, zero_mul]) hx
  map_mkQ_comul_eq_zero {x} hx := by
    let I : _root_.Ideal B := (_root_.TwoSidedIdeal.span (V : Set B)).asIdeal
    let Φ : B →ₐ[R] (B ⧸ I) ⊗[R] (B ⧸ I) :=
      (Algebra.TensorProduct.map (_root_.Ideal.Quotient.mkₐ R I)
        (_root_.Ideal.Quotient.mkₐ R I)).comp (Bialgebra.comulAlgHom R B)
    have hle : V ≤ I.restrictScalars R := fun _ hv ↦ _root_.TwoSidedIdeal.subset_span hv
    have hV : ∀ v ∈ V, Φ v = 0 := fun v hv ↦ by
      have hfac : (I.restrictScalars R).mkQ = _root_.Submodule.factor hle ∘ₗ V.mkQ := by ext b; rfl
      change TensorProduct.map (I.restrictScalars R).mkQ (I.restrictScalars R).mkQ (comul v) = 0
      rw [hfac, TensorProduct.map_comp, LinearMap.comp_apply,
        _root_.Submodule.IsCoideal.map_mkQ_comul_eq_zero hv, map_zero]
    rw [_root_.Submodule.restrictScalars_mem, _root_.TwoSidedIdeal.mem_asIdeal] at hx
    exact _root_.TwoSidedIdeal.span_induction (p := fun x _ ↦ Φ x = 0) hV (map_zero Φ)
      (fun u w _ _ hu hw ↦ by rw [map_add, hu, hw, add_zero])
      (fun u _ hu ↦ by rw [map_neg, hu, neg_zero])
      (fun a u _ hu ↦ by rw [map_mul, hu, mul_zero])
      (fun b u _ hu ↦ by rw [map_mul, hu, zero_mul]) hx

/-- Corollary for `PaperLib.Ideal.twoSidedSpan`: `PaperLib.Ideal.twoSidedSpan (V : Set B)` has a
coideal as its underlying `R`-submodule whenever `V` is a coideal. -/
instance twoSidedSpan (V : _root_.Submodule R B) [V.IsCoideal] :
    ((PaperLib.Ideal.twoSidedSpan (V : Set B)).restrictScalars R).IsCoideal := by
  rw [← PaperLib.TwoSidedIdeal.asIdeal_span_eq_twoSidedSpan]; infer_instance

/-- If `L : Ideal B` has `(L.restrictScalars R).IsCoideal`, then
`(TwoSidedIdeal.fromIdeal L).asIdeal` is a two-sided bi-ideal of `B`. -/
instance twoSidedIdealFromIdeal (L : _root_.Ideal B) [(L.restrictScalars R).IsCoideal] :
    (((_root_.TwoSidedIdeal.fromIdeal L).asIdeal).restrictScalars R).IsCoideal :=
  twoSidedIdealSpan (L.restrictScalars R)

end Submodule.IsCoideal

end BialgebraCoideals

namespace QuantumPlane

/-- Negative `[Nontrivial]` coideal witness: in `TauCeti.QuantumPlane (-1 : ℚ)`, the counit-zero
line `ℚ · y(-1)³` is **not** a coideal because `Δ(y³)` has non-cancelling middle terms modulo `y³`.
-/
theorem not_isCoideal_span_y_cube :
    ¬ (_root_.Submodule.span ℚ {TauCeti.QuantumPlane.y (-1 : ℚ) ^ 3}).IsCoideal := by
  intro hco
  let W : _root_.Submodule ℚ (TauCeti.QuantumPlane (-1 : ℚ)) :=
    _root_.Submodule.span ℚ {TauCeti.QuantumPlane.y (-1 : ℚ) ^ 3}
  let b := TauCeti.QuantumPlane.basis (-1 : ℚ)
  let xq := TauCeti.QuantumPlane.x (-1 : ℚ)
  let yq := TauCeti.QuantumPlane.y (-1 : ℚ)
  have hy3_b : yq ^ 3 = b (3, 0) := by rw [TauCeti.QuantumPlane.basis_apply, pow_zero, mul_one]
  have h12_0 : (b.coord (1, 2)) (yq ^ 3) = 0 := by
    rw [hy3_b]; simp [Module.Basis.coord_apply, Module.Basis.repr_self]
  have h20_0 : (b.coord (2, 0)) (yq ^ 3) = 0 := by
    rw [hy3_b]; simp [Module.Basis.coord_apply, Module.Basis.repr_self]
  let f₁ : (TauCeti.QuantumPlane (-1 : ℚ) ⧸ W) →ₗ[ℚ] ℚ :=
    W.liftQ (b.coord (1, 2)) (_root_.Submodule.span_le.mpr (Set.singleton_subset_iff.mpr h12_0))
  let f₂ : (TauCeti.QuantumPlane (-1 : ℚ) ⧸ W) →ₗ[ℚ] ℚ :=
    W.liftQ (b.coord (2, 0)) (_root_.Submodule.span_le.mpr (Set.singleton_subset_iff.mpr h20_0))
  let Φ : ((TauCeti.QuantumPlane (-1 : ℚ) ⧸ W) ⊗[ℚ]
      (TauCeti.QuantumPlane (-1 : ℚ) ⧸ W)) →ₗ[ℚ] ℚ :=
    (TensorProduct.lid ℚ ℚ).toLinearMap ∘ₗ TensorProduct.map f₁ f₂
  have hzero := congrArg Φ
    (@_root_.Submodule.IsCoideal.map_mkQ_comul_eq_zero ℚ (TauCeti.QuantumPlane (-1 : ℚ)) _ _ _
      TauCeti.QuantumPlane.instBialgebraNegOne.toCoalgebraStruct W hco _
      (_root_.Submodule.subset_span (Set.mem_singleton _)))
  have hcomp : Φ ∘ₗ TensorProduct.map W.mkQ W.mkQ =
      (TensorProduct.lid ℚ ℚ).toLinearMap ∘ₗ
        TensorProduct.map (b.coord (1, 2)) (b.coord (2, 0)) := by ext u v; rfl
  rw [map_zero, ← LinearMap.comp_apply, hcomp] at hzero
  have hcy2 : comul (R := ℚ) (yq ^ 2) = (xq ^ 2) ⊗ₜ[ℚ] (yq ^ 2) + (yq ^ 2) ⊗ₜ[ℚ] 1 := by
    rw [sq, sq, Bialgebra.comul_mul, TauCeti.QuantumPlane.comul_y_neg_one, add_mul, mul_add,
      mul_add]
    simp only [Algebra.TensorProduct.tmul_mul_tmul, TauCeti.QuantumPlane.x_mul_y_neg_one,
      TensorProduct.neg_tmul, mul_one, one_mul, xq, yq]
    abel
  have hcy3 : comul (R := ℚ) (yq ^ 3) =
      (xq ^ 3) ⊗ₜ[ℚ] (yq ^ 3) + (xq ^ 2 * yq) ⊗ₜ[ℚ] (yq ^ 2) +
        (yq ^ 2 * xq) ⊗ₜ[ℚ] yq + (yq ^ 3) ⊗ₜ[ℚ] 1 := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, pow_succ yq 2, Bialgebra.comul_mul, hcy2,
      TauCeti.QuantumPlane.comul_y_neg_one, add_mul, mul_add, mul_add]
    simp only [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, xq, yq, ← pow_succ]
    abel
  have hx2y : xq ^ 2 * yq = b (1, 2) := by
    have hx2 : xq ^ 2 * yq = yq * xq ^ 2 := by
      simpa using TauCeti.QuantumPlane.x_pow_mul_y_pow (-1 : ℚ) 2 1
    rw [hx2, TauCeti.QuantumPlane.basis_apply, pow_one]
  have hy2 : yq ^ 2 = b (2, 0) := by rw [TauCeti.QuantumPlane.basis_apply, pow_zero, mul_one]
  have hx3 : xq ^ 3 = b (0, 3) := by rw [TauCeti.QuantumPlane.basis_apply, pow_zero, one_mul]
  have hy2x : yq ^ 2 * xq = b (2, 1) := by rw [TauCeti.QuantumPlane.basis_apply, pow_one]
  have hy1 : yq = b (1, 0) := TauCeti.QuantumPlane.y_eq_basis (-1 : ℚ)
  have h1 : (1 : TauCeti.QuantumPlane (-1 : ℚ)) = b (0, 0) :=
    (TauCeti.QuantumPlane.basis_zero_zero (-1 : ℚ)).symm
  change (TensorProduct.lid ℚ ℚ).toLinearMap
    (TensorProduct.map (b.coord (1, 2)) (b.coord (2, 0)) (comul (yq ^ 3))) = 0 at hzero
  rw [hcy3, hy2x, hx2y, hx3, hy3_b, hy2, hy1, h1] at hzero
  simp only [map_add, TensorProduct.map_tmul, LinearEquiv.coe_toLinearMap, TensorProduct.lid_tmul,
    Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply, Prod.mk.injEq,
    smul_eq_mul] at hzero
  norm_num at hzero

end QuantumPlane

end BiIdealGeneration

/-! ### 3. Bialgebra quotients and first isomorphism theorems -/

namespace Bialgebra.Quotient

variable {R B B' : Type*} [CommRing R] [Ring B] [_root_.Bialgebra R B]

/-- Whenever `f : B →ₐc[R] B'` is surjective, `TauCeti`'s `Bialgebra.Quotient.liftBialgHom J f hf`
is surjective. -/
theorem liftBialgHom_surjective (J : _root_.Ideal B) [J.IsTwoSided]
    [(J.restrictScalars R).IsCoideal] [Semiring B'] [_root_.Bialgebra R B'] {f : B →ₐc[R] B'}
    (hf : J ≤ RingHom.ker f.toAlgHom.toRingHom) (hsurj : Function.Surjective f) :
    Function.Surjective (_root_.Bialgebra.Quotient.liftBialgHom J f hf) := fun y ↦ by
  obtain ⟨b, rfl⟩ := hsurj y
  exact ⟨_root_.Ideal.Quotient.mk J b, _root_.Bialgebra.Quotient.liftBialgHom_mk J f hf b⟩

/-- When `J = ker f` and `f` is surjective, `liftBialgHom J f` is bijective. -/
theorem liftBialgHom_bijective_of_ker_eq (J : _root_.Ideal B) [J.IsTwoSided]
    [(J.restrictScalars R).IsCoideal] [Ring B'] [_root_.Bialgebra R B'] {f : B →ₐc[R] B'}
    (hker : RingHom.ker f.toAlgHom.toRingHom = J) (hsurj : Function.Surjective f) :
    Function.Bijective (_root_.Bialgebra.Quotient.liftBialgHom J f hker.ge) := by
  refine ⟨(injective_iff_map_eq_zero _).mpr fun q hq ↦ ?_,
    liftBialgHom_surjective J hker.ge hsurj⟩
  obtain ⟨b, rfl⟩ := _root_.Ideal.Quotient.mk_surjective q
  rw [_root_.Bialgebra.Quotient.liftBialgHom_mk] at hq
  rw [_root_.Ideal.Quotient.eq_zero_iff_mem, ← hker]
  exact RingHom.mem_ker.mpr hq

/-- If `f : B →ₐc[R] B'` vanishes on `V : Submodule R B`, then `(TwoSidedIdeal.span V).asIdeal`
lies in `RingHom.ker f.toAlgHom.toRingHom`. -/
theorem twoSidedIdealSpan_le_ker (V : _root_.Submodule R B) [Semiring B'] [_root_.Bialgebra R B']
    (f : B →ₐc[R] B') (hf : ∀ v ∈ V, f v = 0) :
    (_root_.TwoSidedIdeal.span (V : Set B)).asIdeal ≤ RingHom.ker f.toAlgHom.toRingHom := by
  intro x hx; rw [_root_.TwoSidedIdeal.mem_asIdeal] at hx
  exact _root_.TwoSidedIdeal.span_induction
    (p := fun x _ ↦ x ∈ RingHom.ker f.toAlgHom.toRingHom)
    (fun v hv ↦ RingHom.mem_ker.mpr (hf v hv))
    (RingHom.mem_ker.mpr (map_zero f))
    (fun _ _ _ _ hu hw ↦ (RingHom.ker f.toAlgHom.toRingHom).add_mem hu hw)
    (fun _ _ hu ↦ (RingHom.ker f.toAlgHom.toRingHom).neg_mem hu)
    (fun a _ _ hu ↦ (RingHom.ker f.toAlgHom.toRingHom).mul_mem_left a hu)
    (fun b _ _ hu ↦ (RingHom.ker f.toAlgHom.toRingHom).mul_mem_right b hu) hx

/-- Any `R`-bialgebra homomorphism `f : B →ₐc[R] B'` vanishing on a coideal `V : Submodule R B`
factors uniquely through the quotient bialgebra `B ⧸ (TwoSidedIdeal.span (V : Set B)).asIdeal`. -/
noncomputable def liftOfCoideal (V : _root_.Submodule R B) [V.IsCoideal]
    [Semiring B'] [_root_.Bialgebra R B'] (f : B →ₐc[R] B') (hf : ∀ v ∈ V, f v = 0) :
    (B ⧸ (_root_.TwoSidedIdeal.span (V : Set B)).asIdeal) →ₐc[R] B' :=
  _root_.Bialgebra.Quotient.liftBialgHom (_root_.TwoSidedIdeal.span (V : Set B)).asIdeal f
    (twoSidedIdealSpan_le_ker V f hf)

/-- Definitional unfolding of `PaperLib.Bialgebra.Quotient.liftOfCoideal`. -/
theorem liftOfCoideal_def (V : _root_.Submodule R B) [V.IsCoideal]
    [Semiring B'] [_root_.Bialgebra R B'] (f : B →ₐc[R] B') (hf : ∀ v ∈ V, f v = 0) :
    liftOfCoideal V f hf =
      _root_.Bialgebra.Quotient.liftBialgHom (_root_.TwoSidedIdeal.span (V : Set B)).asIdeal f
        (twoSidedIdealSpan_le_ker V f hf) :=
  (rfl)

/-- Evaluating `liftOfCoideal V f hf` on the quotient class of `b : B` gives `f b`. -/
@[simp, grind =] theorem liftOfCoideal_mk (V : _root_.Submodule R B) [V.IsCoideal]
    [Semiring B'] [_root_.Bialgebra R B'] (f : B →ₐc[R] B') (hf : ∀ v ∈ V, f v = 0) (b : B) :
    liftOfCoideal V f hf
      (_root_.Ideal.Quotient.mk (_root_.TwoSidedIdeal.span (V : Set B)).asIdeal b) = f b :=
  _root_.Bialgebra.Quotient.liftBialgHom_mk _ f _ b

/-- Composing `liftOfCoideal V f hf` with `mkBialgHom` recovers `f`. -/
@[simp] theorem liftOfCoideal_comp_mkBialgHom (V : _root_.Submodule R B) [V.IsCoideal]
    [Semiring B'] [_root_.Bialgebra R B'] (f : B →ₐc[R] B') (hf : ∀ v ∈ V, f v = 0) :
    (liftOfCoideal V f hf).comp
      (_root_.Bialgebra.Quotient.mkBialgHom (_root_.TwoSidedIdeal.span (V : Set B)).asIdeal) = f :=
  _root_.Bialgebra.Quotient.liftBialgHom_comp_mkBialgHom _ f _

/-- Uniqueness of `PaperLib.Bialgebra.Quotient.liftOfCoideal`. -/
theorem liftOfCoideal_unique (V : _root_.Submodule R B) [V.IsCoideal]
    [Semiring B'] [_root_.Bialgebra R B'] (f : B →ₐc[R] B') (hf : ∀ v ∈ V, f v = 0)
    (g : (B ⧸ (_root_.TwoSidedIdeal.span (V : Set B)).asIdeal) →ₐc[R] B')
    (hg : g.comp (_root_.Bialgebra.Quotient.mkBialgHom
      (_root_.TwoSidedIdeal.span (V : Set B)).asIdeal) = f) :
    g = liftOfCoideal V f hf :=
  _root_.Bialgebra.Quotient.liftBialgHom_unique _ f _ g hg

/-- Surjectivity of `PaperLib.Bialgebra.Quotient.liftOfCoideal` when `f` is surjective. -/
theorem liftOfCoideal_surjective (V : _root_.Submodule R B) [V.IsCoideal]
    [Semiring B'] [_root_.Bialgebra R B'] {f : B →ₐc[R] B'} (hf : ∀ v ∈ V, f v = 0)
    (hsurj : Function.Surjective f) : Function.Surjective (liftOfCoideal V f hf) :=
  liftBialgHom_surjective _ _ hsurj

end Bialgebra.Quotient

namespace BialgHom

section CommRing

variable {R B B' : Type*} [CommRing R] [Ring B] [_root_.Bialgebra R B]
  [Ring B'] [_root_.Bialgebra R B']

/-- For any surjective `R`-bialgebra homomorphism `f : B →ₐc[R] B'`, the two-sided kernel ideal
`RingHom.ker (f : B →+* B')` is a two-sided bi-ideal of `B`. -/
theorem isCoideal_ker_of_surjective {f : B →ₐc[R] B'} (hf : Function.Surjective f) :
    ((RingHom.ker (f : B →+* B')).restrictScalars R).IsCoideal := by
  have hker : (RingHom.ker (f : B →+* B')).restrictScalars R =
      LinearMap.ker (f.toCoalgHom : B →ₗ[R] B') := by ext b; rfl
  rw [hker]; exact PaperLib.CoalgHom.isCoideal_ker_of_surjective (f := f.toCoalgHom) hf

/-- First isomorphism theorem for surjective `R`-bialgebra homomorphisms: `f : B →ₐc[R] B'` induces
a canonical `R`-bialgebra equivalence `(B ⧸ ker f) ≃ₐc[R] B'` (with the `IsCoideal` instance
supplied via `isCoideal_ker_of_surjective hf`). -/
noncomputable def quotientKerEquivOfSurjective (f : B →ₐc[R] B') (hf : Function.Surjective f)
    [((RingHom.ker (f : B →+* B')).restrictScalars R).IsCoideal] :
    (B ⧸ RingHom.ker (f : B →+* B')) ≃ₐc[R] B' :=
  have hle : RingHom.ker (f : B →+* B') ≤ RingHom.ker f.toAlgHom.toRingHom := fun _ h ↦ h
  have heq : RingHom.ker f.toAlgHom.toRingHom = RingHom.ker (f : B →+* B') := by ext x; rfl
  BialgEquiv.ofBijective
    (_root_.Bialgebra.Quotient.liftBialgHom (RingHom.ker (f : B →+* B')) f hle)
    (PaperLib.Bialgebra.Quotient.liftBialgHom_bijective_of_ker_eq _ heq hf)

/-- Evaluation of `quotientKerEquivOfSurjective f hf` on `Ideal.Quotient.mk _ b` gives `f b`. -/
@[simp, grind =]
theorem quotientKerEquivOfSurjective_mk (f : B →ₐc[R] B') (hf : Function.Surjective f)
    [((RingHom.ker (f : B →+* B')).restrictScalars R).IsCoideal] (b : B) :
    quotientKerEquivOfSurjective f hf (_root_.Ideal.Quotient.mk (RingHom.ker (f : B →+* B')) b) =
      f b :=
  (BialgEquiv.ofBijective_apply _ _ _).trans (_root_.Bialgebra.Quotient.liftBialgHom_mk _ f _ b)

/-- Evaluating `(quotientKerEquivOfSurjective f hf).symm` on `f b` recovers the quotient class
of `b`. -/
@[simp, grind =]
theorem quotientKerEquivOfSurjective_symm_apply (f : B →ₐc[R] B') (hf : Function.Surjective f)
    [((RingHom.ker (f : B →+* B')).restrictScalars R).IsCoideal] (b : B) :
    (quotientKerEquivOfSurjective f hf).symm (f b) =
      _root_.Ideal.Quotient.mk (RingHom.ker (f : B →+* B')) b := by
  apply EquivLike.injective (quotientKerEquivOfSurjective f hf)
  rw [BialgEquiv.apply_symm_apply, quotientKerEquivOfSurjective_mk]

end CommRing

section Field

universe u v w
variable {K : Type u} [Field K] {B : Type v} [Ring B] [_root_.Bialgebra K B]
  {B' : Type w} [Ring B'] [_root_.Bialgebra K B']

/-- Over a field `K`, the kernel `RingHom.ker (f : B →+* B')` of any `K`-bialgebra homomorphism
`f : B →ₐc[K] B'` is a two-sided bi-ideal of `B`. -/
instance isCoideal_ker (f : B →ₐc[K] B') :
    ((RingHom.ker (f : B →+* B')).restrictScalars K).IsCoideal := by
  have hker : (RingHom.ker (f : B →+* B')).restrictScalars K =
      LinearMap.ker (f.toCoalgHom : B →ₗ[K] B') := by ext b; rfl
  rw [hker]; exact PaperLib.CoalgHom.isCoideal_ker f.toCoalgHom

/-- Corestricting `f : B →ₐc[K] B'` onto `f.rangeBialg` preserves its ring-homomorphism kernel. -/
theorem ker_rangeRestrict (f : B →ₐc[K] B') :
    RingHom.ker f.rangeRestrict.toAlgHom.toRingHom = RingHom.ker (f : B →+* B') := by
  ext b
  change f.rangeRestrict b = 0 ↔ f b = 0
  rw [← Subtype.coe_inj, ZeroMemClass.coe_zero, _root_.BialgHom.coe_rangeRestrict_apply]

/-- First isomorphism theorem for an arbitrary `K`-bialgebra homomorphism `f : B →ₐc[K] B'` over a
field `K`: `B ⧸ ker f` is canonically isomorphic as a `K`-bialgebra to `f.rangeBialg`. -/
noncomputable def quotientKerEquivRange (f : B →ₐc[K] B') :
    (B ⧸ RingHom.ker (f : B →+* B')) ≃ₐc[K] f.rangeBialg :=
  BialgEquiv.ofBijective
    (_root_.Bialgebra.Quotient.liftBialgHom (RingHom.ker (f : B →+* B')) f.rangeRestrict
      (ker_rangeRestrict f).ge)
    (PaperLib.Bialgebra.Quotient.liftBialgHom_bijective_of_ker_eq _ (ker_rangeRestrict f)
      f.rangeRestrict_surjective)

/-- Definitional underlying bialgebra homomorphism of `PaperLib.BialgHom.quotientKerEquivRange`. -/
theorem quotientKerEquivRange_def (f : B →ₐc[K] B') :
    (quotientKerEquivRange f).toBialgHom =
      _root_.Bialgebra.Quotient.liftBialgHom (RingHom.ker (f : B →+* B')) f.rangeRestrict
        (ker_rangeRestrict f).ge := by ext q; rfl

/-- Evaluation of `quotientKerEquivRange f` on `Ideal.Quotient.mk _ b` gives
`f.rangeRestrict b`. -/
@[simp, grind =] theorem quotientKerEquivRange_mk (f : B →ₐc[K] B') (b : B) :
    quotientKerEquivRange f (_root_.Ideal.Quotient.mk (RingHom.ker (f : B →+* B')) b) =
      f.rangeRestrict b := by
  rw [quotientKerEquivRange, BialgEquiv.ofBijective_apply,
    _root_.Bialgebra.Quotient.liftBialgHom_mk]

/-- Evaluating `(quotientKerEquivRange f).symm` on `f.rangeRestrict b` recovers
`Ideal.Quotient.mk _ b`. -/
@[simp, grind =] theorem quotientKerEquivRange_symm_rangeRestrict (f : B →ₐc[K] B') (b : B) :
    (quotientKerEquivRange f).symm (f.rangeRestrict b) =
      _root_.Ideal.Quotient.mk (RingHom.ker (f : B →+* B')) b := by
  apply EquivLike.injective (quotientKerEquivRange f)
  rw [BialgEquiv.apply_symm_apply, quotientKerEquivRange_mk]

end Field

end BialgHom

/-! ### 4. Sign-twisted quantum plane quotient bialgebra presentation of `H₄(R)` -/

namespace HopfAlgebra.SweedlerFour

open _root_.HopfAlgebra (SweedlerFour)
open _root_.HopfAlgebra.SweedlerFour

universe u
variable (R : Type u) [CommRing R]

/-- Two-generator `R`-submodule `span_R {x(-1)² - 1, y(-1)²}` of `TauCeti.QuantumPlane (-1 : R)`. -/
noncomputable def quantumPlaneCoideal : _root_.Submodule R (TauCeti.QuantumPlane (-1 : R)) :=
  _root_.Submodule.span R
    {TauCeti.QuantumPlane.x (-1 : R) ^ 2 - 1, TauCeti.QuantumPlane.y (-1 : R) ^ 2}

/-- Definitional unfolding of `PaperLib.HopfAlgebra.SweedlerFour.quantumPlaneCoideal`. -/
theorem quantumPlaneCoideal_def :
    quantumPlaneCoideal R =
      _root_.Submodule.span R
        {TauCeti.QuantumPlane.x (-1 : R) ^ 2 - 1, TauCeti.QuantumPlane.y (-1 : R) ^ 2} := (rfl)

/-- `PaperLib.HopfAlgebra.SweedlerFour.quantumPlaneCoideal R` is a coideal of
`TauCeti.QuantumPlane (-1)`. -/
instance instIsCoidealQuantumPlaneCoideal : (quantumPlaneCoideal R).IsCoideal where
  counit_eq_zero {z} hz := by
    refine _root_.Submodule.span_induction (p := fun z _ ↦ counit (R := R) z = 0) ?_ (map_zero _)
      (fun u v _ _ hu hv ↦ by rw [map_add, hu, hv, add_zero])
      (fun r u _ hu ↦ by rw [map_smul, hu, smul_zero]) hz
    rintro _ (rfl | rfl)
    · rw [map_sub, sq, _root_.Bialgebra.counit_mul, TauCeti.QuantumPlane.counit_x_neg_one,
        _root_.Bialgebra.counit_one, one_mul, sub_self]
    · rw [sq, _root_.Bialgebra.counit_mul, TauCeti.QuantumPlane.counit_y_neg_one, mul_zero]
  map_mkQ_comul_eq_zero {z} hz := by
    let V := quantumPlaneCoideal R
    let xq := TauCeti.QuantumPlane.x (-1 : R)
    let yq := TauCeti.QuantumPlane.y (-1 : R)
    have hux : V.mkQ (xq ^ 2) = V.mkQ 1 := by
      rw [← sub_eq_zero, ← map_sub]
      exact (_root_.Submodule.Quotient.mk_eq_zero V).mpr
        (_root_.Submodule.subset_span (Set.mem_insert _ _))
    have huy : V.mkQ (yq ^ 2) = 0 :=
      (_root_.Submodule.Quotient.mk_eq_zero V).mpr
        (_root_.Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
    refine _root_.Submodule.span_induction
      (p := fun z _ ↦ TensorProduct.map V.mkQ V.mkQ (comul z) = 0) ?_ (by simp)
      (fun u v _ _ hu hv ↦ by rw [map_add, map_add, hu, hv, add_zero])
      (fun r u _ hu ↦ by rw [map_smul, map_smul, hu, smul_zero]) hz
    rintro _ (rfl | rfl)
    · have hcx2 : comul (R := R) (xq ^ 2 - 1) = (xq ^ 2) ⊗ₜ[R] (xq ^ 2) - 1 ⊗ₜ[R] 1 := by
        rw [map_sub, sq, _root_.Bialgebra.comul_mul, TauCeti.QuantumPlane.comul_x_neg_one,
          Algebra.TensorProduct.tmul_mul_tmul, ← sq, _root_.Bialgebra.comul_one,
          Algebra.TensorProduct.one_def]
      rw [hcx2, map_sub, TensorProduct.map_tmul, TensorProduct.map_tmul, hux, sub_self]
    · have hcy2 : comul (R := R) (yq ^ 2) = (xq ^ 2) ⊗ₜ[R] (yq ^ 2) + (yq ^ 2) ⊗ₜ[R] 1 := by
        rw [sq, sq, _root_.Bialgebra.comul_mul, TauCeti.QuantumPlane.comul_y_neg_one, add_mul,
          mul_add, mul_add]
        simp only [Algebra.TensorProduct.tmul_mul_tmul, TauCeti.QuantumPlane.x_mul_y_neg_one,
          TensorProduct.neg_tmul, mul_one, one_mul, xq, yq]
        abel
      rw [hcy2, map_add, TensorProduct.map_tmul, TensorProduct.map_tmul, huy,
        TensorProduct.tmul_zero, TensorProduct.zero_tmul, add_zero]

/-- Two-sided bi-ideal of `TauCeti.QuantumPlane (-1 : R)` generated by `quantumPlaneCoideal R`. -/
@[expose] noncomputable def quantumPlaneIdeal : _root_.Ideal (TauCeti.QuantumPlane (-1 : R)) :=
  (_root_.TwoSidedIdeal.span (quantumPlaneCoideal R : Set (TauCeti.QuantumPlane (-1 : R)))).asIdeal

/-- Definitional unfolding of `PaperLib.HopfAlgebra.SweedlerFour.quantumPlaneIdeal`. -/
theorem quantumPlaneIdeal_def :
    quantumPlaneIdeal R =
      (_root_.TwoSidedIdeal.span
        (quantumPlaneCoideal R : Set (TauCeti.QuantumPlane (-1 : R)))).asIdeal :=
  (rfl)

/-- `quantumPlaneIdeal R` is a two-sided ideal of `TauCeti.QuantumPlane (-1 : R)`. -/
instance instIsTwoSidedQuantumPlaneIdeal : (quantumPlaneIdeal R).IsTwoSided :=
  inferInstanceAs ((_root_.TwoSidedIdeal.span _).asIdeal.IsTwoSided)

/-- `quantumPlaneIdeal R` has a coideal as its underlying `R`-submodule. -/
instance instIsCoidealQuantumPlaneIdeal : ((quantumPlaneIdeal R).restrictScalars R).IsCoideal :=
  PaperLib.Submodule.IsCoideal.twoSidedIdealSpan (quantumPlaneCoideal R)

/-- Induced `Bialgebra R` structure on `TauCeti.QuantumPlane (-1 : R) ⧸ quantumPlaneIdeal R`. -/
noncomputable instance instBialgebraQuantumPlaneQuotient :
    _root_.Bialgebra R (TauCeti.QuantumPlane (-1 : R) ⧸ quantumPlaneIdeal R) :=
  let _ : _root_.Bialgebra R (TauCeti.QuantumPlane (-1 : R)) :=
    TauCeti.QuantumPlane.instBialgebraNegOne
  inferInstance

/-- `quantumPlaneIdeal R` equals the two-sided ideal generated directly by `x(-1)² - 1` and
`y(-1)²`. -/
theorem quantumPlaneIdeal_eq_asIdeal_span_pair :
    quantumPlaneIdeal R =
      (_root_.TwoSidedIdeal.span
        {TauCeti.QuantumPlane.x (-1 : R) ^ 2 - 1,
         TauCeti.QuantumPlane.y (-1 : R) ^ 2}).asIdeal := by
  let S : Set (TauCeti.QuantumPlane (-1 : R)) :=
    {TauCeti.QuantumPlane.x (-1 : R) ^ 2 - 1, TauCeti.QuantumPlane.y (-1 : R) ^ 2}
  let J := (_root_.TwoSidedIdeal.span S).asIdeal
  refine le_antisymm ?_ ?_
  · change (_root_.TwoSidedIdeal.span
        (quantumPlaneCoideal R : Set (TauCeti.QuantumPlane (-1 : R)))).asIdeal ≤ J
    rw [PaperLib.TwoSidedIdeal.asIdeal_span_eq_twoSidedSpan, PaperLib.Ideal.twoSidedSpan_le_iff]
    change quantumPlaneCoideal R ≤ J.restrictScalars R
    exact _root_.Submodule.span_le.mpr _root_.TwoSidedIdeal.subset_span
  · rw [PaperLib.TwoSidedIdeal.asIdeal_span_eq_twoSidedSpan S,
      PaperLib.Ideal.twoSidedSpan_le_iff (J := quantumPlaneIdeal R)]
    exact (_root_.Submodule.subset_span (R := R)).trans _root_.TwoSidedIdeal.subset_span

variable {R}

/-- Canonical surjective `R`-bialgebra homomorphism
`Π : QuantumPlane (-1 : R) →ₐc[R] SweedlerFour R` sending `x (-1) ↦ g` and `y (-1) ↦ x`. -/
noncomputable def fromQuantumPlane :
    TauCeti.QuantumPlane (-1 : R) →ₐc[R] SweedlerFour R :=
  _root_.BialgHom.ofAlgHom
    (TauCeti.QuantumPlane.lift (g : SweedlerFour R) x (by simp))
    (TauCeti.QuantumPlane.algHom_ext (by simp) (by simp))
    (TauCeti.QuantumPlane.algHom_ext (by simp) (by simp [map_add]))

/-- Definitional underlying algebra homomorphism of
`PaperLib.HopfAlgebra.SweedlerFour.fromQuantumPlane`. -/
theorem fromQuantumPlane_def :
    (fromQuantumPlane (R := R) : TauCeti.QuantumPlane (-1 : R) →ₐ[R] SweedlerFour R) =
      TauCeti.QuantumPlane.lift (g : SweedlerFour R) x (by simp) := (rfl)

/-- Evaluation of `fromQuantumPlane` on `QuantumPlane.x (-1 : R)` is `g`. -/
@[simp, grind =] theorem fromQuantumPlane_x :
    fromQuantumPlane (TauCeti.QuantumPlane.x (-1 : R)) = (g : SweedlerFour R) :=
  TauCeti.QuantumPlane.lift_x _

/-- Evaluation of `fromQuantumPlane` on `QuantumPlane.y (-1 : R)` is `x`. -/
@[simp, grind =] theorem fromQuantumPlane_y :
    fromQuantumPlane (TauCeti.QuantumPlane.y (-1 : R)) = (x : SweedlerFour R) :=
  TauCeti.QuantumPlane.lift_y _

/-- `fromQuantumPlane` is the unique `R`-bialgebra homomorphism out of `QuantumPlane (-1 : R)`
sending `x (-1) ↦ g` and `y (-1) ↦ x`. -/
theorem fromQuantumPlane_unique {f : TauCeti.QuantumPlane (-1 : R) →ₐc[R] SweedlerFour R}
    (hx : f (TauCeti.QuantumPlane.x (-1 : R)) = g)
    (hy : f (TauCeti.QuantumPlane.y (-1 : R)) = x) : f = fromQuantumPlane :=
  _root_.BialgHom.coe_toAlgHom_injective (TauCeti.QuantumPlane.lift_unique g x _ hx hy)

/-- `fromQuantumPlane` vanishes on every element of `quantumPlaneCoideal R`. -/
theorem fromQuantumPlane_eq_zero_of_mem_coideal {v : TauCeti.QuantumPlane (-1 : R)}
    (hv : v ∈ quantumPlaneCoideal R) : fromQuantumPlane v = 0 := by
  refine _root_.Submodule.span_induction (p := fun v _ ↦ fromQuantumPlane v = 0) ?_ (map_zero _)
    (fun a b _ _ ha hb ↦ by rw [map_add, ha, hb, add_zero])
    (fun r a _ ha ↦ by rw [map_smul, ha, smul_zero]) hv
  rintro _ (rfl | rfl) <;> simp [sq]

/-- `fromQuantumPlane : QuantumPlane (-1 : R) →ₐc[R] SweedlerFour R` is surjective. -/
theorem fromQuantumPlane_surjective :
    Function.Surjective (fromQuantumPlane (R := R)) := fun w ↦ by
  refine ⟨w.c1 • 1 + w.cg • TauCeti.QuantumPlane.x (-1 : R) +
    w.cx • TauCeti.QuantumPlane.y (-1 : R) +
    w.cgx • (TauCeti.QuantumPlane.x (-1 : R) * TauCeti.QuantumPlane.y (-1 : R)), ?_⟩
  simp only [map_add, map_smul, map_one, map_mul, fromQuantumPlane_x, fromQuantumPlane_y, g_mul_x]
  exact basis_decomp w

/-- Explicit inverse `R`-bialgebra homomorphism from `SweedlerFour R` to the sign-twisted quantum
plane quotient `TauCeti.QuantumPlane (-1 : R) ⧸ quantumPlaneIdeal R`. -/
noncomputable def toQuantumPlaneQuotient :
    SweedlerFour R →ₐc[R] (TauCeti.QuantumPlane (-1 : R) ⧸ quantumPlaneIdeal R) :=
  let π := _root_.Bialgebra.Quotient.mkBialgHom (R := R) (quantumPlaneIdeal R)
  let ux : TauCeti.QuantumPlane (-1 : R) ⧸ quantumPlaneIdeal R :=
    π (TauCeti.QuantumPlane.x (-1 : R))
  let uy : TauCeti.QuantumPlane (-1 : R) ⧸ quantumPlaneIdeal R :=
    π (TauCeti.QuantumPlane.y (-1 : R))
  _root_.BialgHom.ofAlgHom
    (liftAlgHom ux uy
      (by
        change π _ * π _ = -(π _ * π _)
        rw [← map_mul, ← map_mul, ← map_neg, TauCeti.QuantumPlane.y_mul_x_neg_one])
      (by
        rw [← sub_eq_zero]
        change π (TauCeti.QuantumPlane.x (-1 : R)) ^ 2 - π 1 = 0
        rw [← map_pow, ← map_sub, _root_.Bialgebra.Quotient.mkBialgHom_apply,
          _root_.Ideal.Quotient.eq_zero_iff_mem]
        exact _root_.TwoSidedIdeal.subset_span (_root_.Submodule.subset_span (Set.mem_insert _ _)))
      (by
        change π (TauCeti.QuantumPlane.y (-1 : R)) ^ 2 = 0
        rw [← map_pow, _root_.Bialgebra.Quotient.mkBialgHom_apply,
          _root_.Ideal.Quotient.eq_zero_iff_mem]
        exact _root_.TwoSidedIdeal.subset_span
          (_root_.Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))))
    (algHom_ext
      (by
        simp only [AlgHom.comp_apply, _root_.Bialgebra.counitAlgHom_apply, liftAlgHom_g, counit_g]
        exact (CoalgHomClass.counit_comp_apply π (TauCeti.QuantumPlane.x (-1 : R))).trans
          (TauCeti.QuantumPlane.counit_x_neg_one (R := R)))
      (by
        simp only [AlgHom.comp_apply, _root_.Bialgebra.counitAlgHom_apply, liftAlgHom_x, counit_x]
        exact (CoalgHomClass.counit_comp_apply π (TauCeti.QuantumPlane.y (-1 : R))).trans
          (TauCeti.QuantumPlane.counit_y_neg_one (R := R))))
    (algHom_ext
      (by
        simp only [AlgHom.comp_apply, _root_.Bialgebra.comulAlgHom_apply, comul_g,
          Algebra.TensorProduct.map_tmul, liftAlgHom_g]
        have hπx := CoalgHomClass.map_comp_comul_apply π (TauCeti.QuantumPlane.x (-1 : R))
        rw [TauCeti.QuantumPlane.comul_x_neg_one, TensorProduct.map_tmul] at hπx
        exact hπx)
      (by
        simp only [AlgHom.comp_apply, _root_.Bialgebra.comulAlgHom_apply, comul_x, map_add,
          Algebra.TensorProduct.map_tmul, liftAlgHom_g, liftAlgHom_x, map_one]
        have hπy := CoalgHomClass.map_comp_comul_apply π (TauCeti.QuantumPlane.y (-1 : R))
        rw [TauCeti.QuantumPlane.comul_y_neg_one, map_add, TensorProduct.map_tmul,
          TensorProduct.map_tmul] at hπy
        have hπ1 : (π : TauCeti.QuantumPlane (-1 : R) →ₗ[R]
            TauCeti.QuantumPlane (-1 : R) ⧸ quantumPlaneIdeal R) 1 = 1 := map_one π
        rw [hπ1] at hπy
        exact hπy))

/-- Evaluation of `toQuantumPlaneQuotient` on `g : SweedlerFour R` is the class of `x (-1)`. -/
@[simp, grind =] theorem toQuantumPlaneQuotient_g :
    toQuantumPlaneQuotient (g : SweedlerFour R) =
      _root_.Ideal.Quotient.mk (quantumPlaneIdeal R) (TauCeti.QuantumPlane.x (-1 : R)) := by
  dsimp only [toQuantumPlaneQuotient]
  exact (_root_.BialgHom.ofAlgHom_apply _ _ _ _).trans
    ((liftAlgHom_g _ _ _ _ _).trans (_root_.Bialgebra.Quotient.mkBialgHom_apply _ _))

/-- Evaluation of `toQuantumPlaneQuotient` on `x : SweedlerFour R` is the class of `y (-1)`. -/
@[simp, grind =] theorem toQuantumPlaneQuotient_x :
    toQuantumPlaneQuotient (x : SweedlerFour R) =
      _root_.Ideal.Quotient.mk (quantumPlaneIdeal R) (TauCeti.QuantumPlane.y (-1 : R)) := by
  dsimp only [toQuantumPlaneQuotient]
  exact (_root_.BialgHom.ofAlgHom_apply _ _ _ _).trans
    ((liftAlgHom_x _ _ _ _ _).trans (_root_.Bialgebra.Quotient.mkBialgHom_apply _ _))

variable (R) in
/-- Canonical `R`-bialgebra isomorphism between the sign-twisted quantum plane quotient
`TauCeti.QuantumPlane (-1 : R) ⧸ quantumPlaneIdeal R` and Sweedler's four-dimensional Hopf algebra
`HopfAlgebra.SweedlerFour R`. -/
noncomputable def quantumPlaneQuotientBialgEquiv :
    (TauCeti.QuantumPlane (-1 : R) ⧸ quantumPlaneIdeal R) ≃ₐc[R] SweedlerFour R :=
  let fwd : (TauCeti.QuantumPlane (-1 : R) ⧸ quantumPlaneIdeal R) →ₐc[R] SweedlerFour R :=
    _root_.Bialgebra.Quotient.liftBialgHom (quantumPlaneIdeal R) (fromQuantumPlane (R := R))
      ((quantumPlaneIdeal_def R).symm ▸
        PaperLib.Bialgebra.Quotient.twoSidedIdealSpan_le_ker (quantumPlaneCoideal R)
          (fromQuantumPlane (R := R)) fun _ hv ↦ fromQuantumPlane_eq_zero_of_mem_coideal hv)
  BialgEquiv.ofBialgHom fwd toQuantumPlaneQuotient
    (_root_.BialgHom.coe_toAlgHom_injective <| algHom_ext
      (by
        change fwd (toQuantumPlaneQuotient g) = g
        dsimp only [fwd]
        rw [toQuantumPlaneQuotient_g, _root_.Bialgebra.Quotient.liftBialgHom_mk,
          fromQuantumPlane_x])
      (by
        change fwd (toQuantumPlaneQuotient x) = x
        dsimp only [fwd]
        rw [toQuantumPlaneQuotient_x, _root_.Bialgebra.Quotient.liftBialgHom_mk,
          fromQuantumPlane_y]))
    (_root_.BialgHom.coe_toAlgHom_injective <| _root_.Ideal.Quotient.algHom_ext R <|
      TauCeti.QuantumPlane.algHom_ext
        (by
          change toQuantumPlaneQuotient (fwd (_root_.Ideal.Quotient.mk _ _)) =
            _root_.Ideal.Quotient.mk _ (TauCeti.QuantumPlane.x (-1 : R))
          dsimp only [fwd]
          rw [_root_.Bialgebra.Quotient.liftBialgHom_mk, fromQuantumPlane_x,
            toQuantumPlaneQuotient_g])
        (by
          change toQuantumPlaneQuotient (fwd (_root_.Ideal.Quotient.mk _ _)) =
            _root_.Ideal.Quotient.mk _ (TauCeti.QuantumPlane.y (-1 : R))
          dsimp only [fwd]
          rw [_root_.Bialgebra.Quotient.liftBialgHom_mk, fromQuantumPlane_y,
            toQuantumPlaneQuotient_x]))

/-- Definitional underlying forward bialgebra homomorphism of `quantumPlaneQuotientBialgEquiv`. -/
theorem quantumPlaneQuotientBialgEquiv_def :
    (quantumPlaneQuotientBialgEquiv R).toBialgHom =
      _root_.Bialgebra.Quotient.liftBialgHom (quantumPlaneIdeal R) (fromQuantumPlane (R := R))
        ((quantumPlaneIdeal_def R).symm ▸
          PaperLib.Bialgebra.Quotient.twoSidedIdealSpan_le_ker (quantumPlaneCoideal R)
            (fromQuantumPlane (R := R)) fun _ hv ↦ fromQuantumPlane_eq_zero_of_mem_coideal hv) :=
  _root_.BialgHom.ext fun _ ↦ rfl

/-- Evaluation of `quantumPlaneQuotientBialgEquiv R` on the quotient class of `p` gives
`fromQuantumPlane p`. -/
@[simp, grind =] theorem quantumPlaneQuotientBialgEquiv_mk (p : TauCeti.QuantumPlane (-1 : R)) :
    quantumPlaneQuotientBialgEquiv R (_root_.Ideal.Quotient.mk (quantumPlaneIdeal R) p) =
      fromQuantumPlane p :=
  _root_.Bialgebra.Quotient.liftBialgHom_mk (quantumPlaneIdeal R) (fromQuantumPlane (R := R)) _ p

/-- Evaluation of `(quantumPlaneQuotientBialgEquiv R).symm` on `g` gives the class of `x (-1)`. -/
@[simp, grind =] theorem quantumPlaneQuotientBialgEquiv_symm_g :
    (quantumPlaneQuotientBialgEquiv R).symm g =
      _root_.Ideal.Quotient.mk (quantumPlaneIdeal R) (TauCeti.QuantumPlane.x (-1 : R)) := by
  apply EquivLike.injective (quantumPlaneQuotientBialgEquiv R)
  rw [BialgEquiv.apply_symm_apply, quantumPlaneQuotientBialgEquiv_mk, fromQuantumPlane_x]

/-- Evaluation of `(quantumPlaneQuotientBialgEquiv R).symm` on `x` gives the class of `y (-1)`. -/
@[simp, grind =] theorem quantumPlaneQuotientBialgEquiv_symm_x :
    (quantumPlaneQuotientBialgEquiv R).symm x =
      _root_.Ideal.Quotient.mk (quantumPlaneIdeal R) (TauCeti.QuantumPlane.y (-1 : R)) := by
  apply EquivLike.injective (quantumPlaneQuotientBialgEquiv R)
  rw [BialgEquiv.apply_symm_apply, quantumPlaneQuotientBialgEquiv_mk, fromQuantumPlane_y]

/-- Evaluation of `(quantumPlaneQuotientBialgEquiv R).symm` on `gx` gives the class of
`x (-1) * y (-1)`. -/
@[simp, grind =] theorem quantumPlaneQuotientBialgEquiv_symm_gx :
    (quantumPlaneQuotientBialgEquiv R).symm gx =
      _root_.Ideal.Quotient.mk (quantumPlaneIdeal R)
        (TauCeti.QuantumPlane.x (-1 : R) * TauCeti.QuantumPlane.y (-1 : R)) := by
  rw [← g_mul_x, map_mul, quantumPlaneQuotientBialgEquiv_symm_g,
    quantumPlaneQuotientBialgEquiv_symm_x,
    ← map_mul (_root_.Ideal.Quotient.mk (quantumPlaneIdeal R))]

end HopfAlgebra.SweedlerFour

end PaperLib
