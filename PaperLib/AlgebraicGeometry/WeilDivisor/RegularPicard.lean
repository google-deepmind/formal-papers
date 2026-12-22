module

public import PaperLib.AlgebraicGeometry.Divisor.Pullback.Cartier
public import PaperLib.AlgebraicGeometry.Divisor.Pullback.RatCartier
public import PaperLib.AlgebraicGeometry.Divisor.Pullback.RatWeil
public import PaperLib.AlgebraicGeometry.Divisor.WeilCartier.Comparison
public import PaperLib.AlgebraicGeometry.Divisor.WeilCartier.Hartogs
public import PaperLib.AlgebraicGeometry.Divisor.WeilCartier.Localization
public import PaperLib.AlgebraicGeometry.RegularLocus.Basic

import Mathlib.RingTheory.Ideal.UFD
import TauCeti.RingTheory.RegularLocalRing.UniqueFactorization

/-!
# Regular Schemes, Smooth-Locus Picard Comparison, and the Klein–Nagata Criterion

This module develops three foundational comparison theorems in higher-dimensional Weil divisor
theory:
1. **Regular schemes of arbitrary dimension**: Auslander–Buchsbaum stalk factoriality yields
   unconditional group isomorphisms `CartierDivisor X ≃+ SchemeWeilDivisor X` (preserving and
   reflecting effectivity) and `Cl(X) ≃+ CaCl(X) ≃+ Pic(X)` with zero dimension bound.
2. **Codimension-one regularity and smooth-locus Picard identification**: on a normal Noetherian
   integral scheme `X`, every point of codimension at most one belongs to `X.regularLocus`, and any
   nonempty open subscheme `U ⊆ X.regularLocus` containing `X^{(1)}` induces a canonical
   isomorphism `Cl(X) ≃+ Pic(U)` (`Cl(X) ≃+ Pic(X_{reg})` whenever `X.regularLocus` is open).
3. **Klein–Nagata factoriality criterion**: for a Noetherian integral domain `R`, unique
   factorization holds if and only if `R` is integrally closed and `Cl(Spec R)` is trivial, backed
   by non-degenerate arithmetic regularity and divisor witnesses on `Spec ℤ`.

## Main declarations

- `TauCeti.AlgebraicGeometry.IsRegular.uniqueFactorizationMonoid_stalk_of_isRegular`,
  `TauCeti.AlgebraicGeometry.SchemeWeilDivisor.isLocallyPrincipal_of_isRegular`,
  `TauCeti.AlgebraicGeometry.SchemeWeilDivisor.locallyPrincipalSubgroup_eq_top_of_isRegular`,
  `TauCeti.AlgebraicGeometry.Scheme.CartierDivisor.equivWeilDivisorOfRegular`,
  `TauCeti.AlgebraicGeometry.Scheme.CartierDivisor.weilClassGroupEquivOfRegular`,
  `TauCeti.AlgebraicGeometry.Scheme.CartierDivisor.weilClassGroupEquivPicardOfRegular`
- `TauCeti.AlgebraicGeometry.mem_regularLocus_of_coheight_le_one`,
  `TauCeti.AlgebraicGeometry.CodimensionOnePoint.mem_regularLocus_of_isNormalScheme`,
  `TauCeti.AlgebraicGeometry.genericPoint_mem_regularLocus_of_isNormalScheme`,
  `TauCeti.AlgebraicGeometry.SchemeWeilDivisor.classGroupEquivLineBundleClassOfSubsetRegularLocus`,
  `TauCeti.AlgebraicGeometry.SchemeWeilDivisor.regularLocusOpens`,
  `TauCeti.AlgebraicGeometry.SchemeWeilDivisor.classGroupEquivRegularLocusPicard`
- `TauCeti.AlgebraicGeometry.Spec.codimensionOneEquivHeightOne`,
  `TauCeti.AlgebraicGeometry.Spec.toFunctionField`,
  `TauCeti.AlgebraicGeometry.Spec.ord_toFunctionField_eq_zero_iff`,
  `TauCeti.AlgebraicGeometry.Spec.isPrincipal_asIdeal_iff_ofPoint_mem_principalSubgroup`,
  `TauCeti.AlgebraicGeometry.Spec.isPrincipal_map_localization_of_isLocallyPrincipal_ofPoint`,
  `Spec.uniqueFactorizationMonoid_iff_isIntegrallyClosed_and_subsingleton_classGroup`,
  `Spec.uniqueFactorizationMonoid_iff_isNormalScheme_and_subsingleton_classGroup`,
  `TauCeti.AlgebraicGeometry.Spec.exists_spec_int_regular_ufd_witness`
-/

public section

open AlgebraicGeometry CategoryTheory Order TopologicalSpace
open scoped nonZeroDivisors

universe u

namespace TauCeti.AlgebraicGeometry

/-! ### 1. Regular Schemes of Arbitrary Dimension -/

/-- Every stalk `𝒪_{X,x}` of a regular scheme `X` of arbitrary dimension is factorial. -/
theorem IsRegular.uniqueFactorizationMonoid_stalk_of_isRegular (X : Scheme.{u}) [IsRegular X]
    (x : X) : UniqueFactorizationMonoid (X.presheaf.stalk x) :=
  TauCeti.IsRegularLocalRing.uniqueFactorizationMonoid

namespace SchemeWeilDivisor

/-- Every prime Weil divisor on a regular integral scheme is locally principal. -/
theorem isLocallyPrincipal_ofPoint_of_isRegular {X : Scheme.{u}} [IsIntegral X] [IsRegular X]
    (η : CodimensionOnePoint X) :
    IsLocallyPrincipal (WeilDivisor.ofPoint η) :=
  have := IsRegular.uniqueFactorizationMonoid_stalk_of_isRegular X
  isLocallyPrincipal_ofPoint_of_locallyFactorial η

/-- Every Weil divisor on a regular integral scheme of arbitrary dimension is locally principal. -/
theorem isLocallyPrincipal_of_isRegular {X : Scheme.{u}} [IsIntegral X] [IsRegular X]
    (D : SchemeWeilDivisor X) : IsLocallyPrincipal D :=
  have := IsRegular.uniqueFactorizationMonoid_stalk_of_isRegular X
  isLocallyPrincipal_of_locallyFactorial D

/-- On a regular integral scheme of arbitrary dimension, `locallyPrincipalSubgroup X = ⊤`. -/
theorem locallyPrincipalSubgroup_eq_top_of_isRegular {X : Scheme.{u}} [IsIntegral X] [IsRegular X] :
    locallyPrincipalSubgroup X = ⊤ :=
  have := IsRegular.uniqueFactorizationMonoid_stalk_of_isRegular X
  locallyPrincipalSubgroup_eq_top_of_locallyFactorial

end SchemeWeilDivisor

namespace Scheme.CartierDivisor
section RegularEquiv
variable (X : Scheme.{u}) [IsIntegral X] [AlgebraicGeometry.IsNoetherian X] [IsRegular X]

/-- Unconditional Weil–Cartier isomorphism on a regular Noetherian integral scheme. -/
@[expose] noncomputable def equivWeilDivisorOfRegular : CartierDivisor X ≃+ SchemeWeilDivisor X :=
  have := IsRegular.uniqueFactorizationMonoid_stalk_of_isRegular X
  equivWeilDivisorOfLocallyFactorial X

/-- Definitional unfolding of `equivWeilDivisorOfRegular`. -/
theorem equivWeilDivisorOfRegular_def (D : CartierDivisor X) :
    equivWeilDivisorOfRegular X D = D.toWeilDivisor := rfl

/-- Forward evaluation of `equivWeilDivisorOfRegular` sends a Cartier divisor to its Weil
divisor. -/
@[simp, grind =] lemma equivWeilDivisorOfRegular_apply (D : CartierDivisor X) :
    equivWeilDivisorOfRegular X D = D.toWeilDivisor := rfl

/-- Inverse evaluation of `equivWeilDivisorOfRegular` recovers the Cartier divisor attached to a
Weil divisor via regularity. -/
@[simp, grind =] lemma equivWeilDivisorOfRegular_symm_apply (D : SchemeWeilDivisor X) :
    (equivWeilDivisorOfRegular X).symm D =
      (SchemeWeilDivisor.isLocallyPrincipal_of_isRegular D).cartierDivisorOfIsNormalScheme :=
  (equivWeilDivisorOfRegular X).injective <| by
    rw [AddEquiv.apply_symm_apply, equivWeilDivisorOfRegular_apply,
      SchemeWeilDivisor.toWeilDivisor_cartierDivisorOfIsNormalScheme]

/-- `equivWeilDivisorOfRegular` preserves and reflects effectivity. -/
@[grind =] theorem nonneg_equivWeilDivisorOfRegular_iff (D : CartierDivisor X) :
    0 ≤ equivWeilDivisorOfRegular X D ↔ D.IsEffective :=
  by rw [equivWeilDivisorOfRegular_apply, isEffective_iff_toWeilDivisor_of_isNormalScheme]

/-- Unconditional isomorphism `Cl(X) ≃+ CaCl(X)` on a regular Noetherian integral scheme. -/
@[expose] noncomputable def weilClassGroupEquivOfRegular :
    (WeilDivisor.OrderSystem.ofScheme X).ClassGroup ≃+ ClassGroup X :=
  have := IsRegular.uniqueFactorizationMonoid_stalk_of_isRegular X
  weilClassGroupEquivOfLocallyFactorial X

/-- Definitional unfolding of `weilClassGroupEquivOfRegular`. -/
theorem weilClassGroupEquivOfRegular_def :
    (weilClassGroupEquivOfRegular X).symm.toAddMonoidHom =
      classGroupToWeilClassGroupHom (Y := X) := rfl

/-- Inverse evaluation of `weilClassGroupEquivOfRegular` agrees with
`classGroupToWeilClassGroupHom`. -/
@[simp, grind =] lemma weilClassGroupEquivOfRegular_symm_apply (c : ClassGroup X) :
    (weilClassGroupEquivOfRegular X).symm c = classGroupToWeilClassGroupHom c := rfl

/-- Evaluation of `weilClassGroupEquivOfRegular` on the divisor class of a Weil divisor `D`. -/
@[simp, grind =] lemma weilClassGroupEquivOfRegular_divisorClass (D : SchemeWeilDivisor X) :
    weilClassGroupEquivOfRegular X ((WeilDivisor.OrderSystem.ofScheme X).divisorClass D) =
      divisorClass ((equivWeilDivisorOfRegular X).symm D) :=
  have := IsRegular.uniqueFactorizationMonoid_stalk_of_isRegular X
  weilClassGroupEquivOfLocallyFactorial_divisorClass D

/-- `weilClassGroupEquivOfRegular` sends `[D.toWeilDivisor]` to `divisorClass D`. -/
@[grind =] theorem weilClassGroupEquivOfRegular_divisorClass_toWeilDivisor
    (D : CartierDivisor X) :
    weilClassGroupEquivOfRegular X
        ((WeilDivisor.OrderSystem.ofScheme X).divisorClass D.toWeilDivisor) = divisorClass D :=
  (weilClassGroupEquivOfRegular X).symm.injective <| by
    rw [AddEquiv.symm_apply_apply, weilClassGroupEquivOfRegular_symm_apply,
      classGroupToWeilClassGroupHom_divisorClass]

/-- Unconditional Picard–class-group isomorphism `Cl(X) ≃+ Pic(X)` on a regular scheme. -/
@[expose] noncomputable def weilClassGroupEquivPicardOfRegular :
    (WeilDivisor.OrderSystem.ofScheme X).ClassGroup ≃+ Additive (LineBundleClass X) :=
  (weilClassGroupEquivOfRegular X).trans (classGroupAddEquivLineBundleClass X)

/-- Definitional unfolding of `weilClassGroupEquivPicardOfRegular`. -/
theorem weilClassGroupEquivPicardOfRegular_def
    (c : (WeilDivisor.OrderSystem.ofScheme X).ClassGroup) :
    weilClassGroupEquivPicardOfRegular X c =
      classGroupAddEquivLineBundleClass X (weilClassGroupEquivOfRegular X c) := rfl

/-- Inverse evaluation of `weilClassGroupEquivPicardOfRegular` agrees with
`lineBundleClassToWeilClassGroupHom`. -/
@[simp, grind =] lemma weilClassGroupEquivPicardOfRegular_symm_apply
    (L : Additive (LineBundleClass X)) :
    (weilClassGroupEquivPicardOfRegular X).symm L = lineBundleClassToWeilClassGroupHom L := rfl

/-- Evaluation of `weilClassGroupEquivPicardOfRegular` on the Weil divisor class of a Cartier
divisor `D` yields its line bundle class. -/
@[simp, grind =] lemma weilClassGroupEquivPicardOfRegular_divisorClass_toWeilDivisor
    (D : CartierDivisor X) :
    weilClassGroupEquivPicardOfRegular X
        ((WeilDivisor.OrderSystem.ofScheme X).divisorClass D.toWeilDivisor) =
      Additive.ofMul D.toLineBundleClass :=
  (weilClassGroupEquivPicardOfRegular X).symm.injective <| by
    rw [AddEquiv.symm_apply_apply, weilClassGroupEquivPicardOfRegular_symm_apply,
      lineBundleClassToWeilClassGroupHom_toLineBundleClass]

/-- `(weilClassGroupEquivPicardOfRegular X).symm` sends `[𝒪_X(D)]` to `[D.toWeilDivisor]`. -/
@[grind =] theorem weilClassGroupEquivPicardOfRegular_symm_toLineBundleClass
    (D : CartierDivisor X) :
    (weilClassGroupEquivPicardOfRegular X).symm (Additive.ofMul D.toLineBundleClass) =
      (WeilDivisor.OrderSystem.ofScheme X).divisorClass D.toWeilDivisor :=
  lineBundleClassToWeilClassGroupHom_toLineBundleClass D

end RegularEquiv
end Scheme.CartierDivisor

/-! ### 2. Codimension-One Regularity and Smooth-Locus Picard Identification -/

section CodimOneRegularLocus
variable {X : Scheme.{u}} [IsLocallyNoetherian X] [IsNormalScheme X]

/-- Every point `x : X` with `coheight x ≤ 1` on a locally Noetherian normal scheme is regular. -/
theorem mem_regularLocus_of_coheight_le_one {x : X} (hx : coheight x ≤ 1) :
    x ∈ X.regularLocus := by
  rw [Scheme.mem_regularLocus]
  have : Ring.KrullDimLE 1 (X.presheaf.stalk x) := by
    rw [Ring.krullDimLE_iff, ringKrullDim_stalk_eq_coheight]; exact WithBot.coe_le_coe.mpr hx
  have : IsPrincipalIdealRing (X.presheaf.stalk x) := by
    by_cases hfield : IsField (X.presheaf.stalk x)
    · exact hfield.isPrincipalIdealRing
    · exact (IsDiscreteValuationRing.of_krullDimLE_one hfield).toIsPrincipalIdealRing
  infer_instance

/-- Every codimension-one point of a locally Noetherian normal scheme lies in `X.regularLocus`. -/
theorem CodimensionOnePoint.mem_regularLocus_of_isNormalScheme (y : CodimensionOnePoint X) :
    (y : X) ∈ X.regularLocus := mem_regularLocus_of_coheight_le_one y.property.le

/-- Singular points of a locally Noetherian normal scheme have `coheight > 1`. -/
theorem one_lt_coheight_of_notMem_regularLocus {x : X} (hx : x ∉ X.regularLocus) :
    1 < coheight x := lt_of_not_ge fun hle ↦ hx (mem_regularLocus_of_coheight_le_one hle)

/-- On an integral locally Noetherian normal scheme `X`, `genericPoint X ∈ X.regularLocus`. -/
theorem genericPoint_mem_regularLocus_of_isNormalScheme [IsIntegral X] :
    genericPoint X ∈ X.regularLocus :=
  mem_regularLocus_of_coheight_le_one
    ((Order.coheight_eq_zero.mpr Scheme.isMax_genericPoint).trans_le zero_le_one)

end CodimOneRegularLocus

namespace SchemeWeilDivisor
section OpenSubsetRegularLocus

/-- Open restriction of `D.toWeilDivisor` equals `(CartierDivisor.pullback U.ι D).toWeilDivisor`. -/
@[simp, grind =] theorem restrictOpen_toWeilDivisor {X : Scheme.{u}} [IsIntegral X]
    [AlgebraicGeometry.IsNoetherian X] (U : X.Opens) [Nonempty U] (D : Scheme.CartierDivisor X) :
    restrictOpen U D.toWeilDivisor = (Scheme.CartierDivisor.pullback U.ι D).toWeilDivisor := by
  ext z; rw [coeff_restrictOpen]
  obtain ⟨f, hf⟩ := D.exists_isLocalEquationAt (U.ι z.val)
  obtain ⟨V, hzV, hV⟩ := Scheme.CartierDivisor.isLocalEquationAt_iff.mp hf
  obtain ⟨W, hzW, hW⟩ := Scheme.CartierDivisor.isLocalEquationAt_iff.mp (hf.pullback U.ι)
  have : Nonempty V := ⟨⟨U.ι z.val, hzV⟩⟩
  have : Nonempty W := ⟨⟨z.val, hzW⟩⟩
  rw [Scheme.CartierDivisor.coeff_toWeilDivisor_eq_ord D
      (CodimensionOnePoint.mapOfIsOpenImmersion U.ι z)
      (by rwa [CodimensionOnePoint.coe_mapOfIsOpenImmersion]) f hV,
    Scheme.CartierDivisor.coeff_toWeilDivisor_eq_ord _ z hzW _ hW,
    CodimensionOnePoint.coe_mapOfIsOpenImmersion]
  exact (Scheme.ord_functionFieldMap U.ι (f : X.functionField) z.val).symm

/-- Any open subscheme `U ⊆ X` of a locally Noetherian scheme inside `X.regularLocus` is regular. -/
theorem isRegular_toScheme_of_subset_regularLocus {X : Scheme.{u}} [IsLocallyNoetherian X]
    (U : X.Opens) (hreg : (U : Set X) ⊆ X.regularLocus) : IsRegular U.toScheme :=
  (Scheme.isRegular_opens_iff_subset_regularLocus U).mpr hreg

variable {X : Scheme.{u}} [IsIntegral X] [AlgebraicGeometry.IsNoetherian X]

/-- Smooth-locus Picard identification `Cl(X) ≃+ Pic(U)` for any nonempty open `U ⊆ X.regularLocus`
containing all codimension-one points of `X`. -/
@[expose] noncomputable def classGroupEquivLineBundleClassOfSubsetRegularLocus
    (U : X.Opens) [Nonempty U] (hreg : (U : Set X) ⊆ X.regularLocus)
    (hcodim : ∀ y : CodimensionOnePoint X, (y : X) ∈ U) :
    (WeilDivisor.OrderSystem.ofScheme X).ClassGroup ≃+ Additive (LineBundleClass U.toScheme) :=
  have : IsRegular U.toScheme := isRegular_toScheme_of_subset_regularLocus U hreg
  (restrictClassGroupEquivOfForallMem U hcodim).trans
    (Scheme.CartierDivisor.weilClassGroupEquivPicardOfRegular U.toScheme)

/-- Definitional unfolding of `classGroupEquivLineBundleClassOfSubsetRegularLocus`. -/
theorem classGroupEquivLineBundleClassOfSubsetRegularLocus_def
    (U : X.Opens) [Nonempty U] (hreg : (U : Set X) ⊆ X.regularLocus)
    (hcodim : ∀ y : CodimensionOnePoint X, (y : X) ∈ U) :
    classGroupEquivLineBundleClassOfSubsetRegularLocus U hreg hcodim =
      (have : IsRegular U.toScheme := isRegular_toScheme_of_subset_regularLocus U hreg
       (restrictClassGroupEquivOfForallMem U hcodim).trans
         (Scheme.CartierDivisor.weilClassGroupEquivPicardOfRegular U.toScheme)) := rfl

/-- Forward evaluation of `classGroupEquivLineBundleClassOfSubsetRegularLocus` restricts to `U`
and applies `weilClassGroupEquivPicardOfRegular`. -/
@[simp, grind =] lemma classGroupEquivLineBundleClassOfSubsetRegularLocus_apply
    (U : X.Opens) [Nonempty U] (hreg : (U : Set X) ⊆ X.regularLocus)
    (hcodim : ∀ y : CodimensionOnePoint X, (y : X) ∈ U)
    (c : (WeilDivisor.OrderSystem.ofScheme X).ClassGroup) :
    classGroupEquivLineBundleClassOfSubsetRegularLocus U hreg hcodim c =
      (have : IsRegular U.toScheme := isRegular_toScheme_of_subset_regularLocus U hreg
       Scheme.CartierDivisor.weilClassGroupEquivPicardOfRegular U.toScheme
         (restrictClassGroup U c)) := rfl

/-- Inverse evaluation of `classGroupEquivLineBundleClassOfSubsetRegularLocus` maps a line bundle
class on `U` to its Weil divisor class on `X`. -/
@[simp, grind =] lemma classGroupEquivLineBundleClassOfSubsetRegularLocus_symm_apply
    (U : X.Opens) [Nonempty U] (hreg : (U : Set X) ⊆ X.regularLocus)
    (hcodim : ∀ y : CodimensionOnePoint X, (y : X) ∈ U)
    (L : Additive (LineBundleClass U.toScheme)) :
    (classGroupEquivLineBundleClassOfSubsetRegularLocus U hreg hcodim).symm L =
      (restrictClassGroupEquivOfForallMem U hcodim).symm
        (Scheme.CartierDivisor.lineBundleClassToWeilClassGroupHom L) := rfl

/-- Compatibility of `classGroupEquivLineBundleClassOfSubsetRegularLocus` with Cartier divisors. -/
@[grind =]
theorem classGroupEquivLineBundleClassOfSubsetRegularLocus_divisorClass_toWeilDivisor
    (U : X.Opens) [Nonempty U] (hreg : (U : Set X) ⊆ X.regularLocus)
    (hcodim : ∀ y : CodimensionOnePoint X, (y : X) ∈ U) (D : Scheme.CartierDivisor X) :
    classGroupEquivLineBundleClassOfSubsetRegularLocus U hreg hcodim
        ((WeilDivisor.OrderSystem.ofScheme X).divisorClass D.toWeilDivisor) =
      Additive.ofMul (LineBundleClass.pullback U.ι D.toLineBundleClass) := by
  have : IsRegular U.toScheme := isRegular_toScheme_of_subset_regularLocus U hreg
  rw [classGroupEquivLineBundleClassOfSubsetRegularLocus_apply, restrictClassGroup_divisorClass,
    restrictOpen_toWeilDivisor,
    Scheme.CartierDivisor.weilClassGroupEquivPicardOfRegular_divisorClass_toWeilDivisor,
    Scheme.CartierDivisor.toLineBundleClass_pullback]

/-- The open subscheme `X_{reg}` associated with `hopen : IsOpen X.regularLocus`. -/
@[expose] def regularLocusOpens (X : Scheme.{u}) (hopen : IsOpen X.regularLocus) : X.Opens :=
  ⟨X.regularLocus, hopen⟩

/-- Definitional unfolding of `regularLocusOpens`. -/
theorem regularLocusOpens_def (X : Scheme.{u}) (hopen : IsOpen X.regularLocus) :
    regularLocusOpens X hopen = ⟨X.regularLocus, hopen⟩ := rfl

/-- The underlying set of `regularLocusOpens X hopen` is `X.regularLocus`. -/
@[simp, grind =] lemma coe_regularLocusOpens (X : Scheme.{u}) (hopen : IsOpen X.regularLocus) :
    ((regularLocusOpens X hopen : X.Opens) : Set X) = X.regularLocus := rfl

/-- Membership characterization for `regularLocusOpens Y hopen`. -/
@[simp, grind =] lemma mem_regularLocusOpens_iff {Y : Scheme.{u}} (hopen : IsOpen Y.regularLocus)
    {x : Y} : x ∈ regularLocusOpens Y hopen ↔ x ∈ Y.regularLocus := Iff.rfl

/-- `regularLocusOpens Y hopen` is nonempty on any integral locally Noetherian normal scheme. -/
instance instNonemptyRegularLocusOpens {Y : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    [IsNormalScheme Y] (hopen : IsOpen Y.regularLocus) : Nonempty (regularLocusOpens Y hopen) :=
  ⟨⟨genericPoint Y, genericPoint_mem_regularLocus_of_isNormalScheme⟩⟩

/-- `(regularLocusOpens Y hopen).toScheme` is regular on any locally Noetherian scheme. -/
instance instIsRegularRegularLocusOpens {Y : Scheme.{u}} [IsLocallyNoetherian Y]
    (hopen : IsOpen Y.regularLocus) : IsRegular (regularLocusOpens Y hopen).toScheme :=
  Scheme.isRegular_of_isOpen_regularLocus hopen

/-- Canonical smooth-locus Picard isomorphism `Cl(X) ≃+ Pic(X_{reg})`. -/
@[expose] noncomputable def classGroupEquivRegularLocusPicard [IsNormalScheme X]
    (hopen : IsOpen X.regularLocus) :
    (WeilDivisor.OrderSystem.ofScheme X).ClassGroup ≃+
      Additive (LineBundleClass (regularLocusOpens X hopen).toScheme) :=
  classGroupEquivLineBundleClassOfSubsetRegularLocus (regularLocusOpens X hopen)
    Set.Subset.rfl CodimensionOnePoint.mem_regularLocus_of_isNormalScheme

/-- Definitional unfolding of `classGroupEquivRegularLocusPicard`. -/
theorem classGroupEquivRegularLocusPicard_def [IsNormalScheme X] (hopen : IsOpen X.regularLocus) :
    classGroupEquivRegularLocusPicard (X := X) hopen =
      classGroupEquivLineBundleClassOfSubsetRegularLocus (regularLocusOpens X hopen)
        Set.Subset.rfl CodimensionOnePoint.mem_regularLocus_of_isNormalScheme := rfl

/-- Compatibility of `classGroupEquivRegularLocusPicard` with Cartier divisors via pullback to the
regular locus. -/
@[simp, grind =] lemma classGroupEquivRegularLocusPicard_divisorClass_toWeilDivisor
    [IsNormalScheme X] (hopen : IsOpen X.regularLocus) (D : Scheme.CartierDivisor X) :
    classGroupEquivRegularLocusPicard hopen
        ((WeilDivisor.OrderSystem.ofScheme X).divisorClass D.toWeilDivisor) =
      Additive.ofMul
        (LineBundleClass.pullback (regularLocusOpens X hopen).ι D.toLineBundleClass) :=
  classGroupEquivLineBundleClassOfSubsetRegularLocus_divisorClass_toWeilDivisor
    (regularLocusOpens X hopen) Set.Subset.rfl
    CodimensionOnePoint.mem_regularLocus_of_isNormalScheme D

end OpenSubsetRegularLocus
end SchemeWeilDivisor

/-! ### 3. Klein–Nagata Criterion for Unique Factorization Domains -/

namespace Spec
section CodimensionOneEquiv
variable (R : Type u) [CommRing R]

/-- Bijection between codimension-one points of `Spec R` and height-one prime ideals of `R`. -/
@[expose] def codimensionOneEquivHeightOne :
    CodimensionOnePoint (Spec (.of R)) ≃ {p : PrimeSpectrum R // p.asIdeal.height = 1} where
  toFun y := ⟨y.val, (idealHeight_eq_coheight (.of R) y.val).trans y.property⟩
  invFun p := ⟨(p.val : Spec (.of R)),
    (idealHeight_eq_coheight (.of R) (p.val : Spec (.of R))).symm.trans p.property⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl

/-- Definitional unfolding of `Spec.codimensionOneEquivHeightOne`. -/
theorem codimensionOneEquivHeightOne_def :
    codimensionOneEquivHeightOne R =
      { toFun := fun y ↦ ⟨y.val, (idealHeight_eq_coheight (.of R) y.val).trans y.property⟩
        invFun := fun p ↦ ⟨(p.val : Spec (.of R)),
          (idealHeight_eq_coheight (.of R) (p.val : Spec (.of R))).symm.trans p.property⟩
        left_inv := fun _ ↦ Subtype.ext rfl
        right_inv := fun _ ↦ Subtype.ext rfl } := rfl

/-- Forward coercion of `Spec.codimensionOneEquivHeightOne` preserves the underlying prime
spectrum point. -/
@[simp, grind =] lemma coe_codimensionOneEquivHeightOne_apply
    (y : CodimensionOnePoint (Spec (.of R))) :
    ((codimensionOneEquivHeightOne R y).val : PrimeSpectrum R) = y.val := rfl

/-- Inverse coercion of `Spec.codimensionOneEquivHeightOne` preserves the underlying prime
spectrum point. -/
@[simp, grind =] lemma coe_codimensionOneEquivHeightOne_symm_apply
    (p : {p : PrimeSpectrum R // p.asIdeal.height = 1}) :
    (((codimensionOneEquivHeightOne R).symm p : CodimensionOnePoint (Spec (.of R))).val :
      PrimeSpectrum R) = p.val := rfl

/-- Canonical ring homomorphism from an integral domain `R` into `(Spec (.of R)).functionField`. -/
@[expose] noncomputable def toFunctionField [IsDomain R] : R →+* (Spec (.of R)).functionField :=
  ((Scheme.ΓSpecIso (.of R)).inv ≫ (Spec (.of R)).germToFunctionField ⊤).hom

/-- Definitional unfolding of `Spec.toFunctionField`. -/
theorem toFunctionField_def [IsDomain R] :
    toFunctionField R =
      ((Scheme.ΓSpecIso (.of R)).inv ≫ (Spec (.of R)).germToFunctionField ⊤).hom := rfl

end CodimensionOneEquiv

section DomainFunctionField
variable {R : Type u} [CommRing R] [IsDomain R]

/-- `Spec.toFunctionField R` is injective for any integral domain `R`. -/
theorem toFunctionField_injective : Function.Injective (toFunctionField R) :=
  ((Spec (.of R)).germToFunctionField_injective ⊤).comp
    (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of R)).inv).1

/-- Compatibility of `Spec.toFunctionField R` with `StructureSheaf.toStalk`. -/
theorem toFunctionField_eq_algebraMap_stalk (x : Spec (.of R)) (r : R) :
    toFunctionField R r =
      algebraMap ((Spec (.of R)).presheaf.stalk x) (Spec (.of R)).functionField
        (StructureSheaf.toStalk R x r) := by
  dsimp [toFunctionField]
  rw [← (Spec (.of R)).algebraMap_germ_eq_germToFunctionField
    (trivial : x ∈ (⊤ : (Spec (.of R)).Opens))]
  exact congrArg (algebraMap ((Spec (.of R)).presheaf.stalk x) (Spec (.of R)).functionField)
    (StructureSheaf.algebraMap_germ_apply ⊤ x trivial r)

/-- Over a Noetherian integral domain `R`, a nonzero element `r : R` has order zero at a
codimension-one point `z` of `Spec R` if and only if `r ∉ z.asIdeal`. -/
theorem ord_toFunctionField_eq_zero_iff [IsNoetherianRing R]
    (z : CodimensionOnePoint (Spec (.of R))) {r : R} (hr0 : r ≠ 0) :
    (Spec (.of R)).ord (toFunctionField R r) z.val = 0 ↔ r ∉ (z.val : PrimeSpectrum R).asIdeal := by
  have : (z.val : PrimeSpectrum R).asIdeal.IsPrime := (z.val : PrimeSpectrum R).isPrime
  let _ : Algebra R ((Spec (.of R)).presheaf.stalk z.val) := StructureSheaf.stalkAlgebra R z.val
  have : IsLocalization.AtPrime ((Spec (.of R)).presheaf.stalk z.val)
      (z.val : PrimeSpectrum R).asIdeal := StructureSheaf.IsLocalization.to_stalk R z.val
  have hz0 : StructureSheaf.toStalk R z.val r ≠ 0 :=
    (map_ne_zero_iff _ (IsLocalization.injective ((Spec (.of R)).presheaf.stalk z.val)
      (z.val : PrimeSpectrum R).asIdeal.primeCompl_le_nonZeroDivisors)).mpr hr0
  rw [toFunctionField_eq_algebraMap_stalk z.val r,
    Scheme.ord_algebraMap_stalk_eq_zero_iff z.property specializes_rfl hz0,
    TopCat.Presheaf.stalkSpecializes_refl, CommRingCat.hom_id, Ideal.comap_id]
  exact not_congr (IsLocalization.AtPrime.to_map_mem_maximal_iff
    ((Spec (.of R)).presheaf.stalk z.val) (z.val : PrimeSpectrum R).asIdeal r)

private lemma ord_nonneg_quotient_of_mem_of_ord_eq_ofPoint [IsNoetherianRing R]
    {y : CodimensionOnePoint (Spec (.of R))} {U : (Spec (.of R)).Opens}
    {g : (Spec (.of R)).functionField} (hg0 : g ≠ 0)
    (hg : ∀ z : CodimensionOnePoint (Spec (.of R)), (z : Spec (.of R)) ∈ U →
      (Spec (.of R)).ord g z.val = WeilDivisor.coeff (WeilDivisor.ofPoint y) z)
    {r : R} (hr0 : r ≠ 0) (hr : r ∈ (y.val : PrimeSpectrum R).asIdeal)
    (z : CodimensionOnePoint (Spec (.of R))) (hzU : (z : Spec (.of R)) ∈ U) :
    0 ≤ (Spec (.of R)).ord (toFunctionField R r * g⁻¹) z := by
  have hfr : toFunctionField R r ≠ 0 := (map_ne_zero_iff _ toFunctionField_injective).mpr hr0
  rw [(Spec (.of R)).ord_mul hfr (inv_ne_zero hg0), Scheme.ord_inv, hg z hzU]
  have hnn : 0 ≤ (Spec (.of R)).ord (toFunctionField R r) z.val := by
    rw [toFunctionField_eq_algebraMap_stalk z.val r]
    exact Scheme.ord_algebraMap_stalk_nonneg z.property specializes_rfl _
  by_cases hzy : z = y
  · subst hzy; rw [WeilDivisor.coeff_ofPoint_self]
    have hne0 := mt (ord_toFunctionField_eq_zero_iff z hr0).mp (not_not.mpr hr); omega
  · rw [WeilDivisor.coeff_ofPoint_of_ne hzy, neg_zero, add_zero]; exact hnn

end DomainFunctionField

section HeightOnePrincipal
variable {R : Type u} [CommRing R] [IsDomain R] [IsNoetherianRing R] [IsIntegrallyClosed R]

/-- Over a Noetherian integrally closed domain `R`, a height-one prime `(y.1).asIdeal` is principal
iff `[y]` is a principal Weil divisor on `Spec R`. -/
theorem isPrincipal_asIdeal_iff_ofPoint_mem_principalSubgroup
    (y : CodimensionOnePoint (Spec (.of R))) :
    (y.val : PrimeSpectrum R).asIdeal.IsPrincipal ↔
      WeilDivisor.ofPoint y ∈
        (WeilDivisor.OrderSystem.ofScheme (Spec (.of R))).principalSubgroup := by
  have : (y.val : PrimeSpectrum R).asIdeal.IsPrime := (y.val : PrimeSpectrum R).isPrime
  have hht : (y.val : PrimeSpectrum R).asIdeal.height = 1 :=
    (idealHeight_eq_coheight (.of R) y.val).trans y.property
  have hne_bot : (y.val : PrimeSpectrum R).asIdeal ≠ ⊥ := fun hbot ↦
    zero_ne_one ((Ideal.height_bot (R := R)).symm.trans (hbot ▸ hht))
  constructor
  · rintro ⟨a, ha⟩
    have ha0 : a ≠ 0 := fun h0 ↦ hne_bot (by rw [ha, h0, Submodule.span_zero_singleton])
    rw [WeilDivisor.OrderSystem.mem_principalSubgroup]
    refine ⟨Additive.ofMul (Units.mk0 _ ((map_ne_zero_iff _ toFunctionField_injective).mpr ha0)),
      WeilDivisor.ext fun z ↦ ?_⟩
    rw [WeilDivisor.OrderSystem.coeff_principalDivisor, WeilDivisor.OrderSystem.ofScheme_ord,
      SchemeWeilDivisor.orderAt_apply]
    change (Spec (.of R)).ord (toFunctionField R a) z.val =
      WeilDivisor.coeff (WeilDivisor.ofPoint y) z
    by_cases hzy : z = y
    · subst hzy; rw [WeilDivisor.coeff_ofPoint_self, toFunctionField_eq_algebraMap_stalk z.val a]
      let _ : Algebra R ((Spec (.of R)).presheaf.stalk z.val) := StructureSheaf.stalkAlgebra R z.val
      have : IsLocalization.AtPrime ((Spec (.of R)).presheaf.stalk z.val)
          (z.val : PrimeSpectrum R).asIdeal := StructureSheaf.IsLocalization.to_stalk R z.val
      apply Scheme.ord_algebraMap_stalk_eq_one z.property specializes_rfl
      rw [TopCat.Presheaf.stalkSpecializes_refl, CommRingCat.hom_id, Ideal.comap_id,
        ← IsLocalization.AtPrime.map_eq_maximalIdeal (z.val : PrimeSpectrum R).asIdeal
          ((Spec (.of R)).presheaf.stalk z.val), ha, Ideal.map_span, Set.image_singleton]; rfl
    · rw [WeilDivisor.coeff_ofPoint_of_ne hzy, ord_toFunctionField_eq_zero_iff z ha0]
      intro hmem
      have : (z.val : PrimeSpectrum R).asIdeal.IsPrime := (z.val : PrimeSpectrum R).isPrime
      have hle : (y.val : PrimeSpectrum R).asIdeal ≤ (z.val : PrimeSpectrum R).asIdeal := by
        rw [ha, Ideal.span_singleton_le_iff_mem]; exact hmem
      rcases lt_or_eq_of_le hle with hlt | heq
      · have hgt := Ideal.height_add_one_le_of_lt_of_isPrime hlt
        rw [hht, (idealHeight_eq_coheight (.of R) z.val).trans z.property] at hgt; norm_num at hgt
      · exact hzy (Subtype.ext (PrimeSpectrum.ext heq.symm))
  · rw [WeilDivisor.OrderSystem.mem_principalSubgroup]; rintro ⟨g, hg⟩
    have hord_g : ∀ z : CodimensionOnePoint (Spec (.of R)),
        (Spec (.of R)).ord ((Additive.toMul g : (Spec (.of R)).functionFieldˣ) :
          (Spec (.of R)).functionField) z.val = WeilDivisor.coeff (WeilDivisor.ofPoint y) z :=
      fun z ↦ by
        simpa [WeilDivisor.OrderSystem.coeff_principalDivisor] using
          congrArg (fun D : SchemeWeilDivisor (Spec (.of R)) ↦ WeilDivisor.coeff D z) hg
    obtain ⟨s, hs⟩ := Scheme.exists_germToFunctionField_eq_of_ord_nonneg_of_isNormalScheme_hartogs
      (X := Spec (.of R)) (U := ⊤) fun z _ ↦ (hord_g z).symm ▸
        WeilDivisor.coeff_nonneg (WeilDivisor.ofPoint_nonneg y) z
    let a : R := (Scheme.ΓSpecIso (.of R)).hom s
    have hga : toFunctionField R a =
        ((Additive.toMul g : (Spec (.of R)).functionFieldˣ) : (Spec (.of R)).functionField) := by
      change ((Spec (.of R)).germToFunctionField ⊤).hom ((Scheme.ΓSpecIso (.of R)).inv a) = _
      rw [Iso.hom_inv_id_apply (Scheme.ΓSpecIso (.of R)) s, hs]
    have ha0 : a ≠ 0 := fun h0 ↦ (Units.ne_zero (Additive.toMul g)) (by rw [← hga, h0, map_zero])
    refine ⟨⟨a, le_antisymm (fun r hr ↦ ?_) ?_⟩⟩
    · by_cases hr0 : r = 0
      · rw [hr0]; exact zero_mem _
      obtain ⟨t, ht⟩ := Scheme.exists_germToFunctionField_eq_of_ord_nonneg_of_isNormalScheme_hartogs
        (X := Spec (.of R)) (U := ⊤) (ord_nonneg_quotient_of_mem_of_ord_eq_ofPoint (U := ⊤)
          (hga ▸ Units.ne_zero (Additive.toMul g)) (fun z _ ↦ hga ▸ hord_g z) hr0 hr)
      let q : R := (Scheme.ΓSpecIso (.of R)).hom t
      have hq_eq : toFunctionField R q = toFunctionField R r * (toFunctionField R a)⁻¹ := by
        change ((Spec (.of R)).germToFunctionField ⊤).hom ((Scheme.ΓSpecIso (.of R)).inv q) = _
        rw [Iso.hom_inv_id_apply (Scheme.ΓSpecIso (.of R)) t, ht]
      refine Ideal.mem_span_singleton.mpr ⟨q, (toFunctionField_injective ?_).symm⟩
      rw [map_mul, hq_eq, mul_comm, mul_assoc,
        inv_mul_cancel₀ (hga ▸ Units.ne_zero (Additive.toMul g)), mul_one]
    · rw [Ideal.span_singleton_le_iff_mem]; by_contra hnot
      have h0 := (ord_toFunctionField_eq_zero_iff y ha0).mpr hnot
      rw [hga, hord_g y, WeilDivisor.coeff_ofPoint_self] at h0; exact one_ne_zero h0

/-- Divisor-class form of `Spec.isPrincipal_asIdeal_iff_ofPoint_mem_principalSubgroup`. -/
theorem isPrincipal_asIdeal_iff_divisorClass_ofPoint_eq_zero
    (y : CodimensionOnePoint (Spec (.of R))) :
    (y.val : PrimeSpectrum R).asIdeal.IsPrincipal ↔
      (WeilDivisor.OrderSystem.ofScheme (Spec (.of R))).divisorClass
        (WeilDivisor.ofPoint y) = 0 := by
  rw [isPrincipal_asIdeal_iff_ofPoint_mem_principalSubgroup,
    WeilDivisor.OrderSystem.divisorClass_eq_zero_iff]

/-- Local principality of `[y]` on `Spec R` forces `y.asIdeal · R_{x.asIdeal}` to be principal. -/
theorem isPrincipal_map_localization_of_isLocallyPrincipal_ofPoint
    (y : CodimensionOnePoint (Spec (.of R))) (x : PrimeSpectrum R)
    (hloc : SchemeWeilDivisor.IsLocallyPrincipal (WeilDivisor.ofPoint y)) :
    ((y.val : PrimeSpectrum R).asIdeal.map
      (algebraMap R (Localization.AtPrime x.asIdeal))).IsPrincipal := by
  have : x.asIdeal.IsPrime := x.isPrime
  have : (y.val : PrimeSpectrum R).asIdeal.IsPrime := (y.val : PrimeSpectrum R).isPrime
  let xS : Spec (.of R) := x
  by_cases hsub : (y.val : PrimeSpectrum R).asIdeal ≤ x.asIdeal
  · obtain ⟨U, hxU, g, hg⟩ := SchemeWeilDivisor.isLocallyPrincipal_iff.mp hloc xS
    have : Nonempty U := ⟨⟨xS, hxU⟩⟩
    have hord_U : ∀ z : CodimensionOnePoint (Spec (.of R)), (z : Spec (.of R)) ∈ U →
        (Spec (.of R)).ord ((Additive.toMul g : (Spec (.of R)).functionFieldˣ) :
          (Spec (.of R)).functionField) z.val = WeilDivisor.coeff (WeilDivisor.ofPoint y) z :=
      fun z hzU ↦ by simpa using (hg z hzU).symm
    obtain ⟨sU, hsU⟩ := Scheme.exists_germToFunctionField_eq_of_ord_nonneg_of_isNormalScheme_hartogs
      (X := Spec (.of R)) (U := U) fun z hzU ↦ (hord_U z hzU).symm ▸
        WeilDivisor.coeff_nonneg (WeilDivisor.ofPoint_nonneg y) z
    let a : (Spec (.of R)).presheaf.stalk xS := (Spec (.of R)).presheaf.germ U xS hxU sU
    have ha_ff : algebraMap ((Spec (.of R)).presheaf.stalk xS) (Spec (.of R)).functionField a =
        ((Additive.toMul g : (Spec (.of R)).functionFieldˣ) : (Spec (.of R)).functionField) :=
      ((Spec (.of R)).algebraMap_germ_eq_germToFunctionField hxU sU).trans hsU
    have ha0 : a ≠ 0 := fun h0 ↦ (Units.ne_zero (Additive.toMul g)) (by rw [← ha_ff, h0, map_zero])
    let _ : Algebra R ((Spec (.of R)).presheaf.stalk xS) := StructureSheaf.stalkAlgebra R x
    have : IsLocalization.AtPrime ((Spec (.of R)).presheaf.stalk xS) x.asIdeal :=
      StructureSheaf.IsLocalization.to_stalk R x
    let eStalk : (Spec (.of R)).presheaf.stalk xS ≃ₐ[R] Localization.AtPrime x.asIdeal :=
      IsLocalization.algEquiv x.asIdeal.primeCompl _ _
    let jS : R →+* (Spec (.of R)).presheaf.stalk xS := algebraMap R _
    suffices hspan : (y.val : PrimeSpectrum R).asIdeal.map jS = Ideal.span {a} by
      refine ⟨⟨eStalk a, ?_⟩⟩
      rw [show algebraMap R (Localization.AtPrime x.asIdeal) = eStalk.toRingHom.comp jS from
        RingHom.ext fun r ↦ (eStalk.commutes r).symm, ← Ideal.map_map, hspan, Ideal.map_span,
        Set.image_singleton]; rfl
    refine le_antisymm (Ideal.map_le_iff_le_comap.mpr fun r hr ↦ ?_) ?_
    · rw [Ideal.mem_comap]; by_cases hr0 : r = 0
      · rw [hr0, map_zero]; exact zero_mem _
      obtain ⟨_, ⟨V, _, rfl⟩, hxV, hVU⟩ :=
        (Spec (.of R)).isBasis_affineOpens.exists_subset_of_mem_open hxU U.isOpen
      have : Nonempty V := ⟨⟨xS, hxV⟩⟩
      obtain ⟨tV, htV⟩ :=
        Scheme.exists_germToFunctionField_eq_of_ord_nonneg_of_isNormalScheme_hartogs
          (X := Spec (.of R)) (U := V) (ord_nonneg_quotient_of_mem_of_ord_eq_ofPoint (U := V)
            (Units.ne_zero _) (fun z hzV ↦ hord_U z (hVU hzV)) hr0 hr)
      refine Ideal.mem_span_singleton.mpr ⟨(Spec (.of R)).presheaf.germ V xS hxV tV,
        (IsFractionRing.injective ((Spec (.of R)).presheaf.stalk xS)
          (Spec (.of R)).functionField ?_).symm⟩
      rw [map_mul, ha_ff, ((Spec (.of R)).algebraMap_germ_eq_germToFunctionField hxV tV).trans htV]
      have hto : jS r = StructureSheaf.toStalk R xS r := rfl
      rw [hto]
      rw [← toFunctionField_eq_algebraMap_stalk xS r, mul_comm, mul_assoc,
        inv_mul_cancel₀ (Units.ne_zero _), mul_one]
    · rw [Ideal.span_singleton_le_iff_mem]
      have hspec : y.val ⤳ xS :=
          (PrimeSpectrum.le_iff_specializes (y.val : PrimeSpectrum R) x).mp hsub
      have hord1 : (Spec (.of R)).ord (algebraMap _ _ a) y.val = 1 := by
        rw [ha_ff, hord_U y (hspec.mem_open U.isOpen hxU), WeilDivisor.coeff_ofPoint_self]
      have ha_mem : a ∈ (IsLocalRing.maximalIdeal ((Spec (.of R)).presheaf.stalk y.val)).comap
          ((Spec (.of R)).presheaf.stalkSpecializes hspec).hom := by
        by_contra hnot
        exact zero_ne_one
          (((Scheme.ord_algebraMap_stalk_eq_zero_iff y.property hspec ha0).mpr hnot).symm.trans
              hord1)
      obtain ⟨⟨r, s⟩, hrs⟩ := IsLocalization.surj x.asIdeal.primeCompl a
      have hr_mem : r ∈ (y.val : PrimeSpectrum R).asIdeal := by
        let _ : Algebra R ((Spec (.of R)).presheaf.stalk y.val) :=
            StructureSheaf.stalkAlgebra R y.val
        have : IsLocalization.AtPrime ((Spec (.of R)).presheaf.stalk y.val)
            (y.val : PrimeSpectrum R).asIdeal := StructureSheaf.IsLocalization.to_stalk R y.val
        have hcomm : ((Spec (.of R)).presheaf.stalkSpecializes hspec).hom (jS r) =
            StructureSheaf.toStalk R y.val r := by
          change ((Spec (.of R)).presheaf.stalkSpecializes hspec).hom
            (StructureSheaf.toStalk R x r) = _
          rw [← StructureSheaf.algebraMap_germ_apply ⊤ x trivial r,
            ← StructureSheaf.algebraMap_germ_apply ⊤ y.val trivial r]
          exact ConcreteCategory.congr_hom ((Spec (.of R)).presheaf.germ_stalkSpecializes (U := ⊤)
            (trivial : xS ∈ (⊤ : (Spec (.of R)).Opens)) hspec) _
        have hprod : ((Spec (.of R)).presheaf.stalkSpecializes hspec).hom (a * jS s) ∈
            IsLocalRing.maximalIdeal ((Spec (.of R)).presheaf.stalk y.val) :=
          Ideal.mul_mem_right _ _ ha_mem
        have hrs' : a * jS s = jS r := hrs
        rw [hrs', hcomm] at hprod
        exact (IsLocalization.AtPrime.to_map_mem_maximal_iff
          ((Spec (.of R)).presheaf.stalk y.val) (y.val : PrimeSpectrum R).asIdeal r).mp hprod
      obtain ⟨u, hu⟩ := IsLocalization.map_units ((Spec (.of R)).presheaf.stalk xS) s
      have hrs' : a * jS s = jS r := hrs
      rw [show a = jS r * ↑u⁻¹ by rw [← hrs', ← hu, mul_assoc, Units.mul_inv, mul_one]]
      exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ hr_mem)
  · obtain ⟨s, hsy, hsx⟩ := Set.not_subset.mp hsub
    rw [Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem _ hsy)
      (IsLocalization.map_units (Localization.AtPrime x.asIdeal) (⟨s, hsx⟩ : x.asIdeal.primeCompl))]
    exact ⟨⟨1, by simp⟩⟩

end HeightOnePrincipal

section KleinNagataTheorem
variable {R : Type u} [CommRing R] [IsDomain R] [IsNoetherianRing R]

/-- **Klein–Nagata Criterion for UFDs.** A Noetherian domain `R` is factorial iff `R` is integrally
closed and `Cl(Spec R)` is trivial. -/
theorem uniqueFactorizationMonoid_iff_isIntegrallyClosed_and_subsingleton_classGroup :
    UniqueFactorizationMonoid R ↔
      IsIntegrallyClosed R ∧
        Subsingleton ((WeilDivisor.OrderSystem.ofScheme (Spec (.of R))).ClassGroup) :=
  ⟨fun hufd ↦ ⟨@UniqueFactorizationMonoid.instIsIntegrallyClosed R _ _ hufd,
      @SchemeWeilDivisor.subsingleton_classGroup_of_uniqueFactorizationMonoid
        (.of R) _ _ hufd⟩,
    fun ⟨_, _⟩ ↦ UniqueFactorizationMonoid.of_forall_isPrincipal_of_height_eq_one fun p hp hht ↦
      (isPrincipal_asIdeal_iff_divisorClass_ofPoint_eq_zero
        ((codimensionOneEquivHeightOne R).symm ⟨⟨p, hp⟩, hht⟩)).mpr (Subsingleton.elim _ _)⟩

/-- Scheme-phrased Klein–Nagata criterion: `UniqueFactorizationMonoid R` iff `Spec R` is normal and
`Cl(Spec R)` is trivial. -/
theorem uniqueFactorizationMonoid_iff_isNormalScheme_and_subsingleton_classGroup :
    UniqueFactorizationMonoid R ↔
      IsNormalScheme (Spec (.of R)) ∧
        Subsingleton ((WeilDivisor.OrderSystem.ofScheme (Spec (.of R))).ClassGroup) := by
  rw [uniqueFactorizationMonoid_iff_isIntegrallyClosed_and_subsingleton_classGroup,
    isNormalScheme_Spec_iff (.of R)]

end KleinNagataTheorem

section RegularWitness

private def intPrimeCodimOnePoint (p : ℤ) (hp : Prime p) : CodimensionOnePoint (Spec (.of ℤ)) :=
  (codimensionOneEquivHeightOne ℤ).symm
    ⟨⟨Ideal.span {p}, (Ideal.span_singleton_prime hp.ne_zero).mpr hp⟩,
      Ideal.height_span_singleton_eq_one_of_mem_nonZeroDivisors
        (mem_nonZeroDivisors_of_ne_zero hp.ne_zero) hp.not_isUnit⟩

/-- `Spec ℤ` has at least two distinct codimension-one points `(2)` and `(3)`. -/
scoped instance instNontrivialCodimensionOnePointSpecInt :
    Nontrivial (CodimensionOnePoint (Spec (.of ℤ))) :=
  ⟨intPrimeCodimOnePoint 2 Int.prime_two, intPrimeCodimOnePoint 3 Int.prime_three, fun h ↦ by
    have hid : Ideal.span {(2 : ℤ)} = Ideal.span {(3 : ℤ)} :=
      congrArg (fun z : CodimensionOnePoint (Spec (.of ℤ)) ↦ (z.val : PrimeSpectrum ℤ).asIdeal) h
    have hmem : (2 : ℤ) ∈ Ideal.span {(3 : ℤ)} := hid ▸ Ideal.mem_span_singleton_self (2 : ℤ)
    obtain ⟨k, hk⟩ := Ideal.mem_span_singleton.mp hmem
    omega⟩

/-- The group of Weil divisors `Div(Spec ℤ)` is nontrivial. -/
scoped instance instNontrivialSchemeWeilDivisorSpecInt :
    Nontrivial (SchemeWeilDivisor (Spec (.of ℤ))) :=
  ⟨WeilDivisor.ofPoint (intPrimeCodimOnePoint 2 Int.prime_two), 0, fun h ↦ by
    simpa using congrArg (fun D ↦ WeilDivisor.coeff D (intPrimeCodimOnePoint 2 Int.prime_two)) h⟩

/-- The group of Cartier divisors `CaDiv(Spec ℤ)` is nontrivial. -/
scoped instance instNontrivialCartierDivisorSpecInt :
    Nontrivial (Scheme.CartierDivisor (Spec (.of ℤ))) :=
  (Scheme.CartierDivisor.equivWeilDivisorOfRegular (Spec (.of ℤ))).toEquiv.nontrivial

/-- Concrete non-vacuity witness on `Spec ℤ`: `Spec ℤ` is regular with nontrivial Cartier and Weil
divisor groups, every Weil divisor is locally principal, and `Cl(Spec ℤ)` is trivial. -/
theorem exists_spec_int_regular_ufd_witness :
    IsRegular (Spec (.of ℤ)) ∧
      Nontrivial (SchemeWeilDivisor (Spec (.of ℤ))) ∧
      Nontrivial (Scheme.CartierDivisor (Spec (.of ℤ))) ∧
      SchemeWeilDivisor.locallyPrincipalSubgroup (Spec (.of ℤ)) = ⊤ ∧
      Subsingleton ((WeilDivisor.OrderSystem.ofScheme (Spec (.of ℤ))).ClassGroup) :=
  ⟨inferInstance, inferInstance, inferInstance,
    SchemeWeilDivisor.locallyPrincipalSubgroup_eq_top_of_isRegular, inferInstance⟩

end RegularWitness
end Spec

end TauCeti.AlgebraicGeometry
