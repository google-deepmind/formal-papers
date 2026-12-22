module

public import PaperLib.FieldTheory.DifferentialGalois.ElementaryExtension
public import PaperLib.FieldTheory.DifferentialGalois.PicardVessiot
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Basic

import Mathlib.FieldTheory.RatFunc.IntermediateField
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Solvable

/-!
# Liouvillian Differential Extensions and Upper-Triangular Differential Systems

This module defines differential intermediate fields, primitive and exponential elements, and
Liouvillian differential field extensions, proves that simple primitive and exponential rational
function extensions are simultaneously Liouvillian and Picard--Vessiot extensions, establishes that
upper-triangular and diagonal fundamental solution matrices yield solvable and commutative
differential Galois groups `Derivation.diffGal` via `Derivation.diffGalToGL`, constructs explicit
Liouvillian towers for upper-triangular differential systems by diagonal-exponential and
superdiagonal-gap gauge decomposition, and provides concrete `[Nontrivial]` positive and negative
witnesses over `ℚ` and `RatFunc ℚ`.

## Main declarations

- `IntermediateField.IsDifferentialIntermediateField`,
  `IntermediateField.IsDifferentialIntermediateField.restrictDerivation`,
  `IntermediateField.isDifferentialIntermediateField_top`,
  `IntermediateField.isDifferentialIntermediateField_bot`: differential intermediate fields and
  restricted derivations.
- `Derivation.IsPrimitiveElemOver`, `Derivation.IsExponentialElemOver`,
  `Derivation.IsElementaryStepOver`, `Derivation.isDifferential_adjoin_of_isSeparable`,
  `Derivation.isDifferential_adjoin_of_isPrimitive`,
  `Derivation.isDifferential_adjoin_of_isExponential`,
  `Derivation.isDifferential_adjoin_of_isElementaryStep`, `Derivation.IsLiouvillianExtension`,
  `Derivation.IsLiouvillianExtension.refl`, `Derivation.IsLiouvillianExtension.of_single_step`:
  elementary Liouvillian steps, differential closure under elementary adjunctions, and Liouvillian
  extension towers.
- `Derivation.isLiouvillianExtension_primRatFunc`,
  `Derivation.isPicardVessiotExtensionFor_primRatFunc`,
  `Derivation.isPicardVessiotExtension_primRatFunc`,
  `Derivation.isLiouvillianExtension_expRatFunc`,
  `Derivation.isPicardVessiotExtensionFor_expRatFunc`,
  `Derivation.isPicardVessiotExtension_expRatFunc`: simultaneous Liouvillian and Picard--Vessiot
  realizations of simple primitive and exponential rational-function extensions.
- `Derivation.diag_ne_zero_and_deriv_of_upperTriangular`,
  `Derivation.diffGalToGL_mem_upperTriangular`, `Derivation.isSolvable_diffGal_of_upperTriangular`,
  `Derivation.diffGalToGL_mem_diagonalTorus`, `Derivation.mul_comm_diffGal_of_diagonalTorus`,
  `Derivation.isLiouvillianExtension_of_upperTriangular`,
  `Derivation.IsPicardVessiotExtensionFor.isLiouvillianExtension_of_upperTriangular`: diagonal
  exponentials, Borel and torus `diffGalToGL` images, solvability and commutativity of `diffGal`,
  and Liouvillian tower construction for upper-triangular systems.
- `Derivation.isLiouvillianExtension_log_ratFunc`, `Derivation.isLiouvillianExtension_exp_ratFunc`,
  `Derivation.not_isLiouvillianExtension_rat_zero`: concrete `[Nontrivial]` witnesses over `ℚ` and
  `RatFunc ℚ`.
-/

@[expose] public section

open scoped Polynomial Matrix IntermediateField
noncomputable section

/-! ### Differential intermediate fields -/

namespace IntermediateField

section DifferentialIntermediateField
variable {k F E : Type*} [CommSemiring k] [Field F] [Field E] [Algebra k E] [Algebra F E]

/-- An intermediate field `K : IntermediateField F E` is a differential intermediate field with
respect to `D_E : Derivation k E E` if `K` is closed under `D_E`. -/
def IsDifferentialIntermediateField (K : IntermediateField F E) (D_E : Derivation k E E) : Prop :=
  ∀ ⦃x : E⦄, x ∈ K → D_E x ∈ K

/-- Characterization of `IsDifferentialIntermediateField` as closure of `K` under `D_E`. -/
@[simp, grind =] theorem isDifferentialIntermediateField_iff {K : IntermediateField F E}
    {D_E : Derivation k E E} :
    K.IsDifferentialIntermediateField D_E ↔ ∀ ⦃x : E⦄, x ∈ K → D_E x ∈ K := Iff.rfl

/-- The top intermediate field `⊤` is always a differential intermediate field. -/
theorem isDifferentialIntermediateField_top (D_E : Derivation k E E) :
    (⊤ : IntermediateField F E).IsDifferentialIntermediateField D_E :=
  fun _ _ ↦ IntermediateField.mem_top

/-- When `D_E` extends `D_F`, the bottom intermediate field `⊥` is differential. -/
theorem isDifferentialIntermediateField_bot [Algebra k F] {D_F : Derivation k F F}
    {D_E : Derivation k E E}
    (h_ext : ∀ f : F, D_E (algebraMap F E f) = algebraMap F E (D_F f)) :
    (⊥ : IntermediateField F E).IsDifferentialIntermediateField D_E := by
  intro x hx
  obtain ⟨f, rfl⟩ := IntermediateField.mem_bot.mp hx
  rw [h_ext]
  exact IntermediateField.algebraMap_mem ⊥ (D_F f)

end DifferentialIntermediateField

section RestrictDerivation
variable {k F E : Type*} [CommSemiring k] [Field F] [Field E]
  [Algebra k F] [Algebra k E] [Algebra F E] [IsScalarTower k F E]

/-- Restriction of `D_E : Derivation k E E` to a differential intermediate field `K`. -/
def IsDifferentialIntermediateField.restrictDerivation {K : IntermediateField F E}
    {D_E : Derivation k E E} (hK : K.IsDifferentialIntermediateField D_E) :
    Derivation k K K where
  toFun x := ⟨D_E x.val, hK x.property⟩
  map_add' x y := Subtype.ext (D_E.map_add x.val y.val)
  map_smul' c x := Subtype.ext <| by
    change D_E (c • x.val) = c • D_E x.val
    exact D_E.map_smul c x.val
  map_one_eq_zero' := Subtype.ext D_E.map_one_eq_zero
  leibniz' x y := Subtype.ext (D_E.leibniz x.val y.val)

/-- Coercion of `hK.restrictDerivation x` to `E` equals `D_E x`. -/
@[simp, grind =] theorem IsDifferentialIntermediateField.coe_restrictDerivation_apply
    {K : IntermediateField F E} {D_E : Derivation k E E}
    (hK : K.IsDifferentialIntermediateField D_E) (x : K) :
    (hK.restrictDerivation x : E) = D_E x := rfl

end RestrictDerivation

end IntermediateField

/-! ### Elementary Liouvillian steps and extension towers -/

namespace Derivation

section ElementaryPredicates

/-- `t : E` is primitive over `F` with respect to `D_E` if `D_E t ∈ Set.range (algebraMap F E)`. -/
def IsPrimitiveElemOver (F : Type*) [Field F] {k E : Type*} [CommSemiring k] [Field E]
    [Algebra k E] [Algebra F E] (D_E : Derivation k E E) (t : E) : Prop :=
  D_E t ∈ Set.range (algebraMap F E)

/-- Characterization of `IsPrimitiveElemOver` via `∃ a : F, algebraMap F E a = D_E t`. -/
@[simp, grind =] theorem isPrimitiveElemOver_iff {F k E : Type*} [Field F] [CommSemiring k]
    [Field E] [Algebra k E] [Algebra F E] {D_E : Derivation k E E} {t : E} :
    IsPrimitiveElemOver F D_E t ↔ ∃ a : F, algebraMap F E a = D_E t := Iff.rfl

/-- `t : E` is exponential over `F` with respect to `D_E` if `t ≠ 0` and
`t⁻¹ * D_E t ∈ Set.range (algebraMap F E)`. -/
def IsExponentialElemOver (F : Type*) [Field F] {k E : Type*} [CommSemiring k] [Field E]
    [Algebra k E] [Algebra F E] (D_E : Derivation k E E) (t : E) : Prop :=
  t ≠ 0 ∧ t⁻¹ * D_E t ∈ Set.range (algebraMap F E)

/-- Characterization of `IsExponentialElemOver` via `t ≠ 0` and logarithmic derivative in `F`. -/
@[simp, grind =] theorem isExponentialElemOver_iff {F k E : Type*} [Field F] [CommSemiring k]
    [Field E] [Algebra k E] [Algebra F E] {D_E : Derivation k E E} {t : E} :
    IsExponentialElemOver F D_E t ↔ t ≠ 0 ∧ ∃ a : F, algebraMap F E a = t⁻¹ * D_E t := Iff.rfl

/-- `t : E` is an elementary Liouvillian step over `F` if `t` is algebraic, primitive, or
exponential over `F`. -/
def IsElementaryStepOver (F : Type*) [Field F] {k E : Type*} [CommSemiring k] [Field E]
    [Algebra k E] [Algebra F E] (D_E : Derivation k E E) (t : E) : Prop :=
  IsAlgebraic F t ∨ IsPrimitiveElemOver F D_E t ∨ IsExponentialElemOver F D_E t

/-- Unfolding characterization of `IsElementaryStepOver`. -/
@[simp, grind =] theorem isElementaryStepOver_iff {F k E : Type*} [Field F] [CommSemiring k]
    [Field E] [Algebra k E] [Algebra F E] {D_E : Derivation k E E} {t : E} :
    IsElementaryStepOver F D_E t ↔
      IsAlgebraic F t ∨ IsPrimitiveElemOver F D_E t ∨ IsExponentialElemOver F D_E t := Iff.rfl

end ElementaryPredicates

section AdjoinClosure
variable {k F E : Type*} [CommRing k] [Field F] [Field E]
  [Algebra k F] [Algebra k E] [Algebra F E] [IsScalarTower k F E]

private lemma isDifferential_adjoin_of_deriv_mem {K : IntermediateField F E}
    {D_E : Derivation k E E} (hK : K.IsDifferentialIntermediateField D_E) {t : E}
    (hDt : D_E t ∈ K⟮t⟯) :
    (IntermediateField.adjoin F ((K : Set E) ∪ {t})).IsDifferentialIntermediateField D_E := by
  rw [← IntermediateField.restrictScalars_adjoin]
  intro x hx
  change x ∈ K⟮t⟯ at hx
  change D_E x ∈ K⟮t⟯
  obtain ⟨r, s, rfl⟩ := (IntermediateField.mem_adjoin_simple_iff K x).mp hx
  have haeval_mem : ∀ p : K[X], Polynomial.aeval t p ∈ K⟮t⟯ := fun p ↦
    (IntermediateField.mem_adjoin_simple_iff K _).mpr ⟨p, 1, by simp⟩
  have hpoly : ∀ p : K[X], D_E (Polynomial.aeval t p) ∈ K⟮t⟯ := fun p ↦ by
    rw [apply_aeval_eq_polyMapCoeffs hK.restrictDerivation D_E (fun _ ↦ rfl) t p]
    exact K⟮t⟯.add_mem (haeval_mem _) (K⟮t⟯.mul_mem (haeval_mem _) hDt)
  rw [D_E.leibniz_div, sq]
  simp only [smul_eq_mul]
  exact K⟮t⟯.mul_mem (K⟮t⟯.mul_mem (K⟮t⟯.inv_mem (haeval_mem s)) (K⟮t⟯.inv_mem (haeval_mem s)))
    (K⟮t⟯.sub_mem (K⟮t⟯.mul_mem (haeval_mem s) (hpoly r))
      (K⟮t⟯.mul_mem (haeval_mem r) (hpoly s)))

/-- Adjoining a separable algebraic element `t` over a differential intermediate field `K`
preserves `IsDifferentialIntermediateField`. -/
theorem isDifferential_adjoin_of_isSeparable {K : IntermediateField F E}
    {D_E : Derivation k E E} (hK : K.IsDifferentialIntermediateField D_E) {t : E}
    (ht : IsSeparable K t) :
    (IntermediateField.adjoin F ((K : Set E) ∪ {t})).IsDifferentialIntermediateField D_E := by
  refine isDifferential_adjoin_of_deriv_mem hK ?_
  let p : K[X] := minpoly K t
  have hp_zero : Polynomial.aeval t p = 0 := minpoly.aeval K t
  have hder := apply_aeval_eq_polyMapCoeffs hK.restrictDerivation D_E (fun _ ↦ rfl) t p
  rw [hp_zero, map_zero] at hder
  have hsep_ne : Polynomial.aeval t (Polynomial.derivative p) ≠ 0 :=
    ht.aeval_derivative_ne_zero hp_zero
  have hDt : D_E t = -Polynomial.aeval t (hK.restrictDerivation.polyMapCoeffs p) /
      Polynomial.aeval t (Polynomial.derivative p) := by
    rw [eq_div_iff hsep_ne, mul_comm]
    exact eq_neg_of_add_eq_zero_right hder.symm
  have haeval_mem : ∀ q : K[X], Polynomial.aeval t q ∈ K⟮t⟯ := fun q ↦
    (IntermediateField.mem_adjoin_simple_iff K _).mpr ⟨q, 1, by simp⟩
  rw [hDt]
  exact K⟮t⟯.div_mem (K⟮t⟯.neg_mem (haeval_mem _)) (haeval_mem _)

/-- Adjoining a primitive element `t` over a differential intermediate field `K` preserves
`IsDifferentialIntermediateField`. -/
theorem isDifferential_adjoin_of_isPrimitive {K : IntermediateField F E}
    {D_E : Derivation k E E} (hK : K.IsDifferentialIntermediateField D_E) {t : E}
    (ht : IsPrimitiveElemOver K D_E t) :
    (IntermediateField.adjoin F ((K : Set E) ∪ {t})).IsDifferentialIntermediateField D_E := by
  obtain ⟨a, ha⟩ := ht
  exact isDifferential_adjoin_of_deriv_mem hK (ha ▸ IntermediateField.algebraMap_mem K⟮t⟯ a)

/-- Adjoining an exponential element `t` over a differential intermediate field `K` preserves
`IsDifferentialIntermediateField`. -/
theorem isDifferential_adjoin_of_isExponential {K : IntermediateField F E}
    {D_E : Derivation k E E} (hK : K.IsDifferentialIntermediateField D_E) {t : E}
    (ht : IsExponentialElemOver K D_E t) :
    (IntermediateField.adjoin F ((K : Set E) ∪ {t})).IsDifferentialIntermediateField D_E := by
  obtain ⟨ht0, a, ha⟩ := ht
  have hDt : D_E t = algebraMap K E a * t := by
    calc D_E t = t * (t⁻¹ * D_E t) := by rw [← mul_assoc, mul_inv_cancel₀ ht0, one_mul]
      _ = algebraMap K E a * t := by rw [← ha, mul_comm]
  exact isDifferential_adjoin_of_deriv_mem hK
    (hDt ▸ K⟮t⟯.mul_mem (IntermediateField.algebraMap_mem K⟮t⟯ a)
      (IntermediateField.mem_adjoin_simple_self K t))

/-- In characteristic zero, adjoining any elementary Liouvillian element `t` over a differential
intermediate field `K` preserves `IsDifferentialIntermediateField`. -/
theorem isDifferential_adjoin_of_isElementaryStep [CharZero E] {K : IntermediateField F E}
    {D_E : Derivation k E E} (hK : K.IsDifferentialIntermediateField D_E) {t : E}
    (ht : IsElementaryStepOver K D_E t) :
    (IntermediateField.adjoin F ((K : Set E) ∪ {t})).IsDifferentialIntermediateField D_E := by
  rcases ht with halg | hprim | hexp
  · exact isDifferential_adjoin_of_isSeparable hK
      (PerfectField.separable_of_irreducible (minpoly.irreducible halg.isIntegral))
  · exact isDifferential_adjoin_of_isPrimitive hK hprim
  · exact isDifferential_adjoin_of_isExponential hK hexp

end AdjoinClosure

section LiouvillianDef
variable {k F E : Type*} [CommSemiring k] [Field F] [Field E]
  [Algebra k F] [Algebra k E] [Algebra F E]

/-- A differential field extension `(E, D_E)` of `(F, D_F)` is a Liouvillian extension if `D_E`
extends `D_F`, introduces no new constants (`HasNoNewConstants D_F D_E`), and admits a finite chain
of differential intermediate fields from `⊥` to `⊤` generated step-by-step by algebraic, primitive,
or exponential elements. -/
def IsLiouvillianExtension (D_F : Derivation k F F) (D_E : Derivation k E E) : Prop :=
  (∀ f : F, D_E (algebraMap F E f) = algebraMap F E (D_F f)) ∧ HasNoNewConstants D_F D_E ∧
  ∃ (m : ℕ) (K : Fin (m + 1) → IntermediateField F E),
    K 0 = ⊥ ∧ K (Fin.last m) = ⊤ ∧
    (∀ r : Fin (m + 1), (K r).IsDifferentialIntermediateField D_E) ∧
    ∀ i : Fin m, K i.castSucc ≤ K i.succ ∧
      ∃ t ∈ K i.succ, IntermediateField.adjoin F ((K i.castSucc : Set E) ∪ {t}) = K i.succ ∧
        IsElementaryStepOver (K i.castSucc) D_E t

/-- Unfolding characterization of `IsLiouvillianExtension`. -/
@[simp, grind =] theorem isLiouvillianExtension_iff {D_F : Derivation k F F}
    {D_E : Derivation k E E} :
    IsLiouvillianExtension D_F D_E ↔
      (∀ f : F, D_E (algebraMap F E f) = algebraMap F E (D_F f)) ∧ HasNoNewConstants D_F D_E ∧
      ∃ (m : ℕ) (K : Fin (m + 1) → IntermediateField F E),
        K 0 = ⊥ ∧ K (Fin.last m) = ⊤ ∧
        (∀ r : Fin (m + 1), (K r).IsDifferentialIntermediateField D_E) ∧
        ∀ i : Fin m, K i.castSucc ≤ K i.succ ∧
          ∃ t ∈ K i.succ,
            IntermediateField.adjoin F ((K i.castSucc : Set E) ∪ {t}) = K i.succ ∧
            IsElementaryStepOver (K i.castSucc) D_E t := Iff.rfl

/-- Every differential field `(F, D_F)` is a Liouvillian extension of itself (`m = 0`). -/
theorem IsLiouvillianExtension.refl (D_F : Derivation k F F) :
    IsLiouvillianExtension D_F D_F :=
  ⟨fun _ ↦ rfl, fun c hc ↦ ⟨c, mem_constantSubfield_iff.mpr (mem_constantSubring_iff.mp hc), rfl⟩,
    0, fun _ ↦ ⊥, rfl, Subsingleton.elim _ _,
    fun _ ↦ IntermediateField.isDifferentialIntermediateField_bot fun _ ↦ rfl,
    fun i ↦ Fin.elim0 i⟩

/-- Single-step constructor for `IsLiouvillianExtension` when `E = F(t)` for a single elementary
generator `t : E` over `F`. -/
theorem IsLiouvillianExtension.of_single_step {D_F : Derivation k F F} {D_E : Derivation k E E}
    (h_ext : ∀ f : F, D_E (algebraMap F E f) = algebraMap F E (D_F f))
    (h_nnc : HasNoNewConstants D_F D_E) {t : E} (hgen : F⟮t⟯ = ⊤)
    (ht : IsElementaryStepOver F D_E t) :
    IsLiouvillianExtension D_F D_E := by
  have hbot : (⊥ : IntermediateField F E).IsDifferentialIntermediateField D_E :=
    IntermediateField.isDifferentialIntermediateField_bot h_ext
  have htop : (⊤ : IntermediateField F E).IsDifferentialIntermediateField D_E :=
    IntermediateField.isDifferentialIntermediateField_top D_E
  have ht_bot : IsElementaryStepOver (⊥ : IntermediateField F E) D_E t := by
    rcases ht with halg | ⟨a, ha⟩ | ⟨ht0, a, ha⟩
    · exact Or.inl (IsAlgebraic.tower_top (⊥ : IntermediateField F E) halg)
    · exact Or.inr (Or.inl ⟨algebraMap F (⊥ : IntermediateField F E) a, ha⟩)
    · exact Or.inr (Or.inr ⟨ht0, algebraMap F (⊥ : IntermediateField F E) a, ha⟩)
  have hadj : IntermediateField.adjoin F (((⊥ : IntermediateField F E) : Set E) ∪ {t}) = ⊤ := by
    rw [eq_top_iff, ← hgen, IntermediateField.adjoin_simple_le_iff]
    exact IntermediateField.subset_adjoin F _ (Or.inr rfl)
  refine ⟨h_ext, h_nnc, 1, Fin.cases ⊥ (fun _ ↦ ⊤), rfl, rfl,
    fun r ↦ Fin.cases hbot (fun _ ↦ htop) r, fun i ↦ ?_⟩
  rcases Fin.eq_zero i with rfl
  exact ⟨bot_le, t, IntermediateField.mem_top, hadj, ht_bot⟩

end LiouvillianDef

/-! ### Liouvillian and Picard--Vessiot structure of primitive and exponential `RatFunc` -/

section RatFuncBridges
variable {k F : Type*} [CommRing k] [Field F] [Algebra k F]

/-- When `∀ f : F, D_F f ≠ a` in characteristic zero, `(RatFunc F, primRatFuncDerivation D_F a)`
is a Liouvillian extension of `(F, D_F)`. -/
theorem isLiouvillianExtension_primRatFunc [CharZero F] (D_F : Derivation k F F) (a : F)
    (ha : ∀ f : F, D_F f ≠ a) :
    IsLiouvillianExtension D_F (primRatFuncDerivation D_F a) := by
  have hprim : IsPrimitiveElemOver F (primRatFuncDerivation D_F a) RatFunc.X :=
    ⟨a, (primRatFuncDerivation_X D_F a).symm⟩
  exact IsLiouvillianExtension.of_single_step (primRatFuncDerivation_extends D_F a)
    (fun _ hz ↦ primRatFunc_no_new_constants D_F a ha
      (mem_constantSubfield_iff.mpr (mem_constantSubring_iff.mp hz)))
    RatFunc.adjoin_X (Or.inr (Or.inl hprim))

/-- When `∀ f : F, D_F f ≠ a` in characteristic zero, `(RatFunc F, primRatFuncDerivation D_F a)`
is a Picard--Vessiot extension of `(F, D_F)` for `primRatFuncCoeffMat a` with fundamental matrix
`primRatFuncFundMat F`. -/
theorem isPicardVessiotExtensionFor_primRatFunc [CharZero F] (D_F : Derivation k F F) (a : F)
    (ha : ∀ f : F, D_F f ≠ a) :
    IsPicardVessiotExtensionFor D_F (primRatFuncDerivation D_F a)
      (primRatFuncCoeffMat a) (primRatFuncFundMat F) := by
  obtain ⟨hZ, hgen⟩ := isFundamentalMatrix_primRatFuncFundMat D_F a
  refine ⟨primRatFuncDerivation_extends D_F a, hZ, ?_,
    fun _ hz ↦ primRatFunc_no_new_constants D_F a ha
      (mem_constantSubfield_iff.mpr (mem_constantSubring_iff.mp hz))⟩
  convert hgen using 2
  ext x; simp

/-- Existential Picard--Vessiot extension statement for simple primitive polynomial extensions over
`RatFunc F`. -/
theorem isPicardVessiotExtension_primRatFunc [CharZero F] (D_F : Derivation k F F) (a : F)
    (ha : ∀ f : F, D_F f ≠ a) :
    IsPicardVessiotExtension D_F (primRatFuncDerivation D_F a) (primRatFuncCoeffMat a) :=
  ⟨primRatFuncFundMat F, isPicardVessiotExtensionFor_primRatFunc D_F a ha⟩

/-- When condition (b) of `expLaurent_tfae` holds, `(RatFunc F, expRatFuncDerivation D_F a)` is a
Liouvillian extension of `(F, D_F)`. -/
theorem isLiouvillianExtension_expRatFunc (D_F : Derivation k F F) (a : F)
    (ha : ∀ m : ℕ, 1 ≤ m → ∀ f : F, f ≠ 0 → D_F f + (m : F) * a * f ≠ 0) :
    IsLiouvillianExtension D_F (expRatFuncDerivation D_F a) := by
  have hexp : IsExponentialElemOver F (expRatFuncDerivation D_F a) RatFunc.X := by
    refine ⟨RatFunc.X_ne_zero, a, ?_⟩
    rw [expRatFuncDerivation_X, mul_comm (algebraMap F (RatFunc F) a), ← mul_assoc,
      inv_mul_cancel₀ RatFunc.X_ne_zero, one_mul]
  exact IsLiouvillianExtension.of_single_step (expRatFuncDerivation_extends D_F a)
    (fun _ hz ↦ expRatFunc_no_new_constants D_F a ha
      (mem_constantSubfield_iff.mpr (mem_constantSubring_iff.mp hz)))
    RatFunc.adjoin_X (Or.inr (Or.inr hexp))

/-- When condition (b) of `expLaurent_tfae` holds, `(RatFunc F, expRatFuncDerivation D_F a)` is a
Picard--Vessiot extension of `(F, D_F)` for `expRatFuncCoeffMat a` with fundamental matrix
`expRatFuncFundMat F`. -/
theorem isPicardVessiotExtensionFor_expRatFunc (D_F : Derivation k F F) (a : F)
    (ha : ∀ m : ℕ, 1 ≤ m → ∀ f : F, f ≠ 0 → D_F f + (m : F) * a * f ≠ 0) :
    IsPicardVessiotExtensionFor D_F (expRatFuncDerivation D_F a)
      (expRatFuncCoeffMat a) (expRatFuncFundMat F) := by
  obtain ⟨hZ, hgen⟩ := isFundamentalMatrix_expRatFuncFundMat D_F a
  refine ⟨expRatFuncDerivation_extends D_F a, hZ, ?_,
    fun _ hz ↦ expRatFunc_no_new_constants D_F a ha
      (mem_constantSubfield_iff.mpr (mem_constantSubring_iff.mp hz))⟩
  convert hgen using 2
  ext x; simp

/-- Existential Picard--Vessiot extension statement for simple exponential extensions over
`RatFunc F`. -/
theorem isPicardVessiotExtension_expRatFunc (D_F : Derivation k F F) (a : F)
    (ha : ∀ m : ℕ, 1 ≤ m → ∀ f : F, f ≠ 0 → D_F f + (m : F) * a * f ≠ 0) :
    IsPicardVessiotExtension D_F (expRatFuncDerivation D_F a) (expRatFuncCoeffMat a) :=
  ⟨expRatFuncFundMat F, isPicardVessiotExtensionFor_expRatFunc D_F a ha⟩

end RatFuncBridges

/-! ### Diagonal and upper-triangular systems and solvable Galois groups -/

section UpperTriangularDiagEntries
variable {C F E : Type*} [CommSemiring C] [Field F] [Field E] [Algebra C E] [Algebra F E] {n : ℕ}

/-- Every diagonal entry `Z i i` of an upper-triangular fundamental matrix `Z` for an
upper-triangular coefficient matrix `A` is nonzero, satisfies `D_E (Z i i) = A i i * Z i i`, and is
exponential over `F`. -/
theorem diag_ne_zero_and_deriv_of_upperTriangular {D_E : Derivation C E E}
    {A : Matrix (Fin n) (Fin n) F} (hA : A.IsUpperTriangular)
    {Z : Matrix.GeneralLinearGroup (Fin n) E}
    (hZ : D_E.IsFundamentalMatrix (A.map (algebraMap F E)) Z)
    (hZ_ut : Z ∈ TauCeti.upperTriangularGroup (Fin n) E) (i : Fin n) :
    Z i i ≠ 0 ∧ D_E (Z i i) = algebraMap F E (A i i) * Z i i ∧
      IsExponentialElemOver F D_E (Z i i) := by
  let Z_ut : TauCeti.upperTriangularGroup (Fin n) E := ⟨Z, hZ_ut⟩
  have hunit : (TauCeti.UpperTriangularGroup.diag Z_ut i : E) = Z i i :=
    TauCeti.UpperTriangularGroup.diag_apply_val Z_ut i
  have hne : Z i i ≠ 0 := hunit ▸ (TauCeti.UpperTriangularGroup.diag Z_ut i).ne_zero
  have hsol := congrFun (congrFun (isMatrixSolution_iff.mp (isFundamentalMatrix_iff.mp hZ)) i) i
  rw [Matrix.map_apply,
    Matrix.mul_apply_diag_of_isUpperTriangular (hA.map (algebraMap F E))
      (TauCeti.UpperTriangularGroup.isUpperTriangular Z_ut) i,
    Matrix.map_apply] at hsol
  refine ⟨hne, hsol, hne, A i i, ?_⟩
  rw [hsol, mul_comm, mul_assoc, mul_inv_cancel₀ hne, mul_one]

end UpperTriangularDiagEntries

section UpperTriangularGalois
variable {k F E : Type*} [CommSemiring k] [Field F] [Field E]
  [Algebra k F] [Algebra k E] [Algebra F E] {n : ℕ}

private lemma diffGalToGL_apply_eq_zero_of_inv_mul_map_eq_zero
    {D_F : Derivation k F F} {D_E : Derivation k E E}
    (h_ext : ∀ f : F, D_E (algebraMap F E f) = algebraMap F E (D_F f))
    (h_nnc : HasNoNewConstants D_F D_E)
    {A : Matrix (Fin n) (Fin n) F} {Z : Matrix.GeneralLinearGroup (Fin n) E}
    (hZ : D_E.IsFundamentalMatrix (A.map (algebraMap F E)) Z)
    (σ : diffGal F D_E) {i j : Fin n}
    (h0 : ((↑Z⁻¹ : Matrix (Fin n) (Fin n) E) * (Z : Matrix (Fin n) (Fin n) E).map σ.val) i j = 0) :
    (diffGalToGL h_ext h_nnc hZ σ : Matrix (Fin n) (Fin n) D_F.constantSubfield) i j = 0 := by
  apply FaithfulSMul.algebraMap_injective D_F.constantSubfield E
  rw [map_zero]
  have hmul : ((diffGalToGL h_ext h_nnc hZ σ :
      Matrix (Fin n) (Fin n) D_F.constantSubfield).map (algebraMap _ E)) =
      (↑Z⁻¹ : Matrix (Fin n) (Fin n) E) * (Z : Matrix (Fin n) (Fin n) E).map σ.val := by
    rw [map_fundamentalMatrix_eq_mul_diffGalToGL h_ext h_nnc hZ σ, ← Matrix.mul_assoc,
      Units.inv_mul, Matrix.one_mul]
  exact (congrFun (congrFun hmul i) j).trans h0

/-- When `Z ∈ TauCeti.upperTriangularGroup (Fin n) E`, the representation `diffGalToGL` maps every
`σ : diffGal F D_E` into the upper-triangular Borel subgroup
`TauCeti.upperTriangularGroup (Fin n) D_F.constantSubfield`. -/
theorem diffGalToGL_mem_upperTriangular {D_F : Derivation k F F} {D_E : Derivation k E E}
    (h_ext : ∀ f : F, D_E (algebraMap F E f) = algebraMap F E (D_F f))
    (h_nnc : HasNoNewConstants D_F D_E)
    {A : Matrix (Fin n) (Fin n) F} {Z : Matrix.GeneralLinearGroup (Fin n) E}
    (hZ : D_E.IsFundamentalMatrix (A.map (algebraMap F E)) Z)
    (hZ_ut : Z ∈ TauCeti.upperTriangularGroup (Fin n) E) (σ : diffGal F D_E) :
    diffGalToGL h_ext h_nnc hZ σ ∈
      TauCeti.upperTriangularGroup (Fin n) D_F.constantSubfield := by
  rw [TauCeti.UpperTriangularGroup.mem_iff]
  intro i j hij
  have hinv_ut : (↑Z⁻¹ : Matrix (Fin n) (Fin n) E).IsUpperTriangular :=
    TauCeti.UpperTriangularGroup.mem_iff.mp ((TauCeti.upperTriangularGroup (Fin n) E).inv_mem hZ_ut)
  have hmap_ut : ((Z : Matrix (Fin n) (Fin n) E).map σ.val).IsUpperTriangular :=
    (TauCeti.UpperTriangularGroup.mem_iff.mp hZ_ut).map σ.val.toAlgHom.toRingHom
  exact diffGalToGL_apply_eq_zero_of_inv_mul_map_eq_zero h_ext h_nnc hZ σ
    ((hinv_ut.mul hmap_ut) hij)

/-- If `(E, D_E)` has no new constants over `(F, D_F)` and is generated as an intermediate field
over `F` by the entries of an upper-triangular fundamental matrix `Z`, then its differential Galois
group `diffGal F D_E` is solvable. -/
theorem isSolvable_diffGal_of_upperTriangular {D_F : Derivation k F F} {D_E : Derivation k E E}
    (h_ext : ∀ f : F, D_E (algebraMap F E f) = algebraMap F E (D_F f))
    (h_nnc : HasNoNewConstants D_F D_E)
    {A : Matrix (Fin n) (Fin n) F} {Z : Matrix.GeneralLinearGroup (Fin n) E}
    (hZ : D_E.IsFundamentalMatrix (A.map (algebraMap F E)) Z)
    (hZ_ut : Z ∈ TauCeti.upperTriangularGroup (Fin n) E)
    (hgen : IntermediateField.adjoin F
      (Set.range fun ij : Fin n × Fin n ↦ (Z : Matrix (Fin n) (Fin n) E) ij.1 ij.2) = ⊤) :
    Group.IsSolvable (diffGal F D_E) := by
  let ρ_ut : diffGal F D_E →* TauCeti.upperTriangularGroup (Fin n) D_F.constantSubfield :=
    (diffGalToGL h_ext h_nnc hZ).codRestrict
      (TauCeti.upperTriangularGroup (Fin n) D_F.constantSubfield)
      (diffGalToGL_mem_upperTriangular h_ext h_nnc hZ hZ_ut)
  have hinj : Function.Injective ρ_ut := fun _ _ hστ ↦
    diffGalToGL_injective_of_field h_ext h_nnc hZ hgen (congrArg Subtype.val hστ)
  exact Group.isSolvable_of_isSolvable_injective hinj

/-- When `Z ∈ TauCeti.diagonalTorus E n`, the representation `diffGalToGL` maps every
`σ : diffGal F D_E` into `TauCeti.diagonalTorus D_F.constantSubfield n`. -/
theorem diffGalToGL_mem_diagonalTorus {D_F : Derivation k F F} {D_E : Derivation k E E}
    (h_ext : ∀ f : F, D_E (algebraMap F E f) = algebraMap F E (D_F f))
    (h_nnc : HasNoNewConstants D_F D_E)
    {A : Matrix (Fin n) (Fin n) F} {Z : Matrix.GeneralLinearGroup (Fin n) E}
    (hZ : D_E.IsFundamentalMatrix (A.map (algebraMap F E)) Z)
    (hZ_diag : Z ∈ TauCeti.diagonalTorus E n) (σ : diffGal F D_E) :
    diffGalToGL h_ext h_nnc hZ σ ∈ TauCeti.diagonalTorus D_F.constantSubfield n := by
  rw [TauCeti.mem_diagonalTorus_iff]
  intro i j hij
  have hinv_diag : (↑Z⁻¹ : Matrix (Fin n) (Fin n) E).IsDiag :=
    TauCeti.mem_diagonalTorus_iff.mp ((TauCeti.diagonalTorus E n).inv_mem hZ_diag)
  have hmap_diag : ((Z : Matrix (Fin n) (Fin n) E).map σ.val).IsDiag := fun a b hab ↦ by
    change σ.val (Z a b) = 0
    rw [(TauCeti.mem_diagonalTorus_iff.mp hZ_diag) hab, map_zero]
  have hprod_diag : ((↑Z⁻¹ : Matrix (Fin n) (Fin n) E) *
      (Z : Matrix (Fin n) (Fin n) E).map σ.val).IsDiag := by
    rw [← hinv_diag.diagonal_diag, ← hmap_diag.diagonal_diag, Matrix.diagonal_mul_diagonal]
    exact Matrix.isDiag_diagonal _
  exact diffGalToGL_apply_eq_zero_of_inv_mul_map_eq_zero h_ext h_nnc hZ σ (hprod_diag hij)

/-- If `(E, D_E)` has no new constants over `(F, D_F)` and is generated as an intermediate field
over `F` by the entries of a diagonal fundamental matrix `Z ∈ TauCeti.diagonalTorus E n`, then any
two differential automorphisms `σ, τ : diffGal F D_E` commute. -/
theorem mul_comm_diffGal_of_diagonalTorus {D_F : Derivation k F F} {D_E : Derivation k E E}
    (h_ext : ∀ f : F, D_E (algebraMap F E f) = algebraMap F E (D_F f))
    (h_nnc : HasNoNewConstants D_F D_E)
    {A : Matrix (Fin n) (Fin n) F} {Z : Matrix.GeneralLinearGroup (Fin n) E}
    (hZ : D_E.IsFundamentalMatrix (A.map (algebraMap F E)) Z)
    (hZ_diag : Z ∈ TauCeti.diagonalTorus E n)
    (hgen : IntermediateField.adjoin F
      (Set.range fun ij : Fin n × Fin n ↦ (Z : Matrix (Fin n) (Fin n) E) ij.1 ij.2) = ⊤)
    (σ τ : diffGal F D_E) :
    σ * τ = τ * σ := by
  let ρ_diag : diffGal F D_E →* TauCeti.diagonalTorus D_F.constantSubfield n :=
    (diffGalToGL h_ext h_nnc hZ).codRestrict
      (TauCeti.diagonalTorus D_F.constantSubfield n)
      (diffGalToGL_mem_diagonalTorus h_ext h_nnc hZ hZ_diag)
  have hinj : Function.Injective ρ_diag := fun _ _ hg ↦
    diffGalToGL_injective_of_field h_ext h_nnc hZ hgen (congrArg Subtype.val hg)
  exact hinj (by rw [map_mul, map_mul, mul_comm'])

end UpperTriangularGalois

/-! ### Liouvillian tower construction for upper-triangular systems -/

section UpperTriangularTowerHelpers
variable {F E : Type*} [Field F] [Field E] [Algebra F E]

private lemma adjoin_adjoin_union_eq (K : IntermediateField F E) (S T : Set E) :
    IntermediateField.adjoin F ((IntermediateField.adjoin F ((K : Set E) ∪ S) : Set E) ∪ T) =
      IntermediateField.adjoin F ((K : Set E) ∪ (S ∪ T)) := by
  simp only [IntermediateField.adjoin_union, IntermediateField.adjoin_self, sup_assoc]

end UpperTriangularTowerHelpers

section ElementaryChainBase
variable {k F E : Type*} [CommRing k] [Field F] [Field E] [Algebra k E] [Algebra F E]

private def HasElementaryChain (D_E : Derivation k E E)
    (K₁ K₂ : IntermediateField F E) : Prop :=
  ∃ (m : ℕ) (K : Fin (m + 1) → IntermediateField F E),
    K 0 = K₁ ∧ K (Fin.last m) = K₂ ∧
    (∀ r : Fin (m + 1), (K r).IsDifferentialIntermediateField D_E) ∧
    ∀ i : Fin m, K i.castSucc ≤ K i.succ ∧
      ∃ t ∈ K i.succ, IntermediateField.adjoin F ((K i.castSucc : Set E) ∪ {t}) = K i.succ ∧
        IsElementaryStepOver (K i.castSucc) D_E t

private lemma hasElementaryChain_refl {D_E : Derivation k E E} {K : IntermediateField F E}
    (hK : K.IsDifferentialIntermediateField D_E) : HasElementaryChain D_E K K :=
  ⟨0, fun _ ↦ K, rfl, rfl, fun _ ↦ hK, fun i ↦ Fin.elim0 i⟩

private lemma hasElementaryChain_trans {D_E : Derivation k E E}
    {K₁ K₂ K₃ : IntermediateField F E}
    (h₁₂ : HasElementaryChain D_E K₁ K₂) (h₂₃ : HasElementaryChain D_E K₂ K₃) :
    HasElementaryChain D_E K₁ K₃ := by
  obtain ⟨m₁, L₁, hL₁0, hL₁last, hL₁diff, hL₁step⟩ := h₁₂
  obtain ⟨m₂, L₂, hL₂0, hL₂last, hL₂diff, hL₂step⟩ := h₂₃
  let L : Fin (m₁ + m₂ + 1) → IntermediateField F E := fun r ↦
    if hr : r.val ≤ m₁ then L₁ ⟨r.val, Nat.lt_succ_of_le hr⟩
    else L₂ ⟨r.val - m₁, by omega⟩
  refine ⟨m₁ + m₂, L, by simp [L, hL₁0], ?_, ?_, ?_⟩
  · by_cases hm₂ : m₂ = 0
    · subst hm₂
      simp only [L, Fin.val_last, Nat.add_zero, le_refl, ↓reduceDIte]
      exact hL₁last.trans (hL₂0.symm.trans hL₂last)
    · have hnot : ¬ m₁ + m₂ ≤ m₁ := by omega
      simp only [L, Fin.val_last, hnot, ↓reduceDIte]
      have hidx : (⟨m₁ + m₂ - m₁, by omega⟩ : Fin (m₂ + 1)) = Fin.last m₂ := by ext; simp
      rw [hidx, hL₂last]
  · intro r; dsimp only [L]; split_ifs <;> [exact hL₁diff _; exact hL₂diff _]
  · intro i
    by_cases hi : i.val < m₁
    · let j : Fin m₁ := ⟨i.val, hi⟩
      have hcs : i.castSucc.val ≤ m₁ := by simp [Fin.val_castSucc]; omega
      have hs : i.succ.val ≤ m₁ := by simp [Fin.val_succ]; omega
      have h1 : L i.castSucc = L₁ j.castSucc := by simp only [L, hcs, ↓reduceDIte]; rfl
      have h2 : L i.succ = L₁ j.succ := by simp only [L, hs, ↓reduceDIte]; rfl
      rw [h1, h2]; exact hL₁step j
    · let j : Fin m₂ := ⟨i.val - m₁, by omega⟩
      have h1 : L i.castSucc = L₂ j.castSucc := by
        by_cases h_eq : i.val = m₁
        · have hcs : i.castSucc.val ≤ m₁ := by simp [Fin.val_castSucc, h_eq]
          simp only [L, hcs, ↓reduceDIte]
          have hL₁_eq : (⟨i.castSucc.val, Nat.lt_succ_of_le hcs⟩ : Fin (m₁ + 1)) = Fin.last m₁ := by
            ext; simp [h_eq]
          have hj0 : j.castSucc = 0 := by ext; simp [j, h_eq]
          rw [hL₁_eq, hj0, hL₁last, hL₂0]
        · have hnot : ¬ i.castSucc.val ≤ m₁ := by simp [Fin.val_castSucc]; omega
          simp only [L, hnot, ↓reduceDIte]; congr 1
      have h2 : L i.succ = L₂ j.succ := by
        have hnot : ¬ i.succ.val ≤ m₁ := by simp [Fin.val_succ]; omega
        simp only [L, hnot, ↓reduceDIte]; congr 1; ext; simp [j]; omega
      rw [h1, h2]; exact hL₂step j

end ElementaryChainBase

section UpperTriangularChain
variable {k F E : Type*} [CommRing k] [Field F] [Field E]
  [Algebra k F] [Algebra k E] [Algebra F E] [IsScalarTower k F E] {n : ℕ}

private lemma hasElementaryChain_adjoin_finset {D_E : Derivation k E E}
    {K : IntermediateField F E} (hK : K.IsDifferentialIntermediateField D_E)
    (S : Finset E)
    (hS : ∀ t ∈ S, IsPrimitiveElemOver K D_E t ∨ IsExponentialElemOver K D_E t) :
    HasElementaryChain D_E K (IntermediateField.adjoin F ((K : Set E) ∪ (S : Set E))) ∧
      (IntermediateField.adjoin F ((K : Set E) ∪ (S : Set E))).IsDifferentialIntermediateField
        D_E := by
  classical
  induction S using Finset.induction_on generalizing K with
  | empty =>
    have heq : IntermediateField.adjoin F ((K : Set E) ∪ ((∅ : Finset E) : Set E)) = K := by simp
    rw [heq]; exact ⟨hasElementaryChain_refl hK, hK⟩
  | insert t₀ S' _ ih =>
    let K₁ := IntermediateField.adjoin F ((K : Set E) ∪ {t₀})
    have hK_le : K ≤ K₁ := fun _ hx ↦ IntermediateField.subset_adjoin F _ (Or.inl hx)
    have ht₀ := hS t₀ (Finset.mem_insert_self t₀ S')
    have hK₁_diff : K₁.IsDifferentialIntermediateField D_E :=
      ht₀.elim (isDifferential_adjoin_of_isPrimitive hK)
        (isDifferential_adjoin_of_isExponential hK)
    have hstep₁ : HasElementaryChain D_E K K₁ :=
      ⟨1, Fin.cases K (fun _ ↦ K₁), rfl, rfl, fun r ↦ Fin.cases hK (fun _ ↦ hK₁_diff) r,
        fun i ↦ Fin.eq_zero i ▸ ⟨hK_le,
          t₀, IntermediateField.subset_adjoin F _ (Or.inr rfl), rfl, Or.inr ht₀⟩⟩
    have hS'_K₁ : ∀ t ∈ S', IsPrimitiveElemOver K₁ D_E t ∨ IsExponentialElemOver K₁ D_E t :=
      fun t ht ↦ (hS t (Finset.mem_insert_of_mem ht)).imp
        (fun ⟨a, ha⟩ ↦ ⟨⟨a.val, hK_le a.property⟩, ha⟩)
        (fun ⟨hne, a, ha⟩ ↦ ⟨hne, ⟨a.val, hK_le a.property⟩, ha⟩)
    obtain ⟨hchain₂, hdiff₂⟩ := ih hK₁_diff hS'_K₁
    have hunion : IntermediateField.adjoin F ((K₁ : Set E) ∪ (S' : Set E)) =
        IntermediateField.adjoin F ((K : Set E) ∪ ((insert t₀ S' : Finset E) : Set E)) := by
      rw [adjoin_adjoin_union_eq, Finset.coe_insert, Set.insert_eq]
    rw [← hunion]; exact ⟨hasElementaryChain_trans hstep₁ hchain₂, hdiff₂⟩

private lemma hasElementaryChain_unitriangular {D_E : Derivation k E E}
    {K_diag : IntermediateField F E} (hKd : K_diag.IsDifferentialIntermediateField D_E)
    {N U : Matrix (Fin n) (Fin n) E}
    (hU_ut : U.IsUpperTriangular) (hU_diag : ∀ i : Fin n, U i i = 1)
    (hN_strict : ∀ i j : Fin n, j ≤ i → N i j = 0)
    (hN_mem : ∀ i j : Fin n, N i j ∈ K_diag)
    (hNU : D_E.IsMatrixSolution N U) :
    ∀ s : ℕ, ∃ K_s : IntermediateField F E,
      HasElementaryChain D_E K_diag K_s ∧ K_s.IsDifferentialIntermediateField D_E ∧
      K_diag ≤ K_s ∧ ∀ i j : Fin n, j.val - i.val ≤ s → U i j ∈ K_s := by
  classical
  intro s; induction s with
  | zero =>
    refine ⟨K_diag, hasElementaryChain_refl hKd, hKd, le_rfl, fun i j hij ↦ ?_⟩
    rcases lt_or_eq_of_le (show j ≤ i by omega) with hlt | rfl
    · rw [hU_ut hlt]; exact K_diag.zero_mem
    · rw [hU_diag j]; exact K_diag.one_mem
  | succ s ih =>
    obtain ⟨K_s, hchain_s, hdiff_s, hle_s, hmem_s⟩ := ih
    let pairs : Finset (Fin n × Fin n) :=
      Finset.univ.filter fun p ↦ p.1 < p.2 ∧ p.2.val - p.1.val = s + 1
    let S : Finset E := pairs.image fun p ↦ U p.1 p.2
    have hS_prim : ∀ t ∈ S, D_E t ∈ K_s := by
      intro t ht
      obtain ⟨⟨i, j⟩, hpairs, rfl⟩ := Finset.mem_image.mp ht
      obtain ⟨hij, hgap⟩ := (Finset.mem_filter.mp hpairs).2
      dsimp only at hij hgap
      have hsol := congrFun (congrFun (isMatrixSolution_iff.mp hNU) i) j
      rw [Matrix.map_apply, Matrix.mul_apply] at hsol
      rw [hsol]; refine K_s.sum_mem fun r _ ↦ ?_
      by_cases hir : r ≤ i
      · rw [hN_strict i r hir, zero_mul]; exact K_s.zero_mem
      · have h_lt : i.val < r.val := not_le.mp hir
        by_cases hrj : j < r
        · rw [hU_ut hrj, mul_zero]; exact K_s.zero_mem
        · have h_le : r.val ≤ j.val := not_lt.mp hrj
          exact K_s.mul_mem (hle_s (hN_mem i r)) (hmem_s r j (by omega))
    obtain ⟨hstep_S, hdiff_next⟩ := hasElementaryChain_adjoin_finset hdiff_s S
      fun t ht ↦ Or.inl ⟨⟨D_E t, hS_prim t ht⟩, rfl⟩
    let K_next := IntermediateField.adjoin F ((K_s : Set E) ∪ (S : Set E))
    have hK_le : K_s ≤ K_next := fun _ hx ↦ IntermediateField.subset_adjoin F _ (Or.inl hx)
    refine ⟨K_next, hasElementaryChain_trans hchain_s hstep_S, hdiff_next, hle_s.trans hK_le,
      fun i j hij ↦ ?_⟩
    by_cases hle_old : j.val - i.val ≤ s
    · exact hK_le (hmem_s i j hle_old)
    · have heq : j.val - i.val = s + 1 := by omega
      have hlt : i < j := Fin.lt_def.mpr (by omega)
      exact IntermediateField.subset_adjoin F _ (Or.inr (Finset.mem_image.mpr
        ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, heq⟩, rfl⟩))

/-- Every differential field extension `E/F` with no new constants generated over `F` by the
entries of an upper-triangular fundamental matrix `Z` for an upper-triangular matrix `A` is a
Liouvillian extension. -/
theorem isLiouvillianExtension_of_upperTriangular {D_F : Derivation k F F} {D_E : Derivation k E E}
    (h_ext : ∀ f : F, D_E (algebraMap F E f) = algebraMap F E (D_F f))
    (h_nnc : HasNoNewConstants D_F D_E)
    {A : Matrix (Fin n) (Fin n) F} (hA : A.IsUpperTriangular)
    {Z : Matrix.GeneralLinearGroup (Fin n) E}
    (hZ : D_E.IsFundamentalMatrix (A.map (algebraMap F E)) Z)
    (hZ_ut : Z ∈ TauCeti.upperTriangularGroup (Fin n) E)
    (hgen : IntermediateField.adjoin F
      (Set.range fun ij : Fin n × Fin n ↦ (Z : Matrix (Fin n) (Fin n) E) ij.1 ij.2) = ⊤) :
    IsLiouvillianExtension D_F D_E := by
  classical
  have hbot_diff := IntermediateField.isDifferentialIntermediateField_bot h_ext
  have hdiag_props := fun i ↦ diag_ne_zero_and_deriv_of_upperTriangular hA hZ hZ_ut i
  let S_diag : Finset E := Finset.univ.image fun i : Fin n ↦ Z i i
  obtain ⟨hchain_diag, hKd_diff⟩ := hasElementaryChain_adjoin_finset hbot_diff S_diag <| by
    intro t ht; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨hne, _, _, a, ha⟩ := hdiag_props i
    exact Or.inr ⟨hne, algebraMap F (⊥ : IntermediateField F E) a, ha⟩
  let K_diag :=
    IntermediateField.adjoin F (((⊥ : IntermediateField F E) : Set E) ∪ (S_diag : Set E))
  have hZii_mem : ∀ i : Fin n, Z i i ∈ K_diag := fun i ↦
    IntermediateField.subset_adjoin F _
      (Or.inr (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩))
  let Z_ut : TauCeti.upperTriangularGroup (Fin n) E := ⟨Z, hZ_ut⟩
  let d : Fin n → Eˣ := TauCeti.UpperTriangularGroup.diag Z_ut
  let P : Matrix.GeneralLinearGroup (Fin n) E := Matrix.GeneralLinearGroup.diagonal d
  let U : Matrix (Fin n) (Fin n) E :=
    ((P⁻¹ * Z : Matrix.GeneralLinearGroup (Fin n) E) : Matrix (Fin n) (Fin n) E)
  let N : Matrix (Fin n) (Fin n) E := D_E.gaugeTransform P (A.map (algebraMap F E))
  have hP_coe : (P : Matrix (Fin n) (Fin n) E) = Matrix.diagonal (fun i ↦ Z i i) := by
    rw [Matrix.GeneralLinearGroup.coe_diagonal_apply]; congr 1; funext i
    exact TauCeti.UpperTriangularGroup.diag_apply_val Z_ut i
  have hP_inv_coe : (↑P⁻¹ : Matrix (Fin n) (Fin n) E) = Matrix.diagonal (fun i ↦ (Z i i)⁻¹) :=
    TauCeti.coe_inv_of_coe_eq_diagonal hP_coe
  have hU_unitri : U.IsUpperUnitriangular := by
    have h1 := (TauCeti.UpperTriangularGroup.diag_eq_one_iff
      (g := (TauCeti.UpperTriangularGroup.diagonalHom d)⁻¹ * Z_ut)).mp (by simp [d])
    exact TauCeti.UpperUnitriangularGroup.mem_iff.mp (by simpa [P] using h1)
  have hN_entry : ∀ i j : Fin n, N i j =
      (Z i i)⁻¹ * algebraMap F E (A i j) * Z j j -
        if i = j then (Z i i)⁻¹ * D_E (Z i i) else 0 := fun i j ↦ by
    change (D_E.gaugeTransform P (A.map (algebraMap F E))) i j = _
    rw [gaugeTransform_def, Matrix.sub_apply, hP_inv_coe, hP_coe,
      Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.diagonal_mul,
      Matrix.map_apply, Matrix.map_apply, Matrix.diagonal_apply]
    split_ifs with hij; · subst hij; ring
    · simp [mul_assoc]
  have hN_strict : ∀ i j : Fin n, j ≤ i → N i j = 0 := fun i j hji ↦ by
    rw [hN_entry]; rcases lt_or_eq_of_le hji with hlt | rfl
    · simp [ne_of_gt hlt, hA hlt]
    · simp [(hdiag_props j).2.1, mul_assoc]
  have hN_mem : ∀ i j : Fin n, N i j ∈ K_diag := fun i j ↦ by
    by_cases hji : j ≤ i
    · rw [hN_strict i j hji]; exact K_diag.zero_mem
    · rw [hN_entry, ite_eq_right_iff.mpr fun h ↦ absurd h.symm (ne_of_gt (not_le.mp hji)), sub_zero]
      exact K_diag.mul_mem
        (K_diag.mul_mem (K_diag.inv_mem (hZii_mem i))
          (IntermediateField.algebraMap_mem K_diag (A i j)))
        (hZii_mem j)
  have hNU : D_E.IsMatrixSolution N U :=
    isFundamentalMatrix_iff.mp ((D_E.isFundamentalMatrix_gaugeTransform_iff P Z _).mpr hZ)
  obtain ⟨K_top, hchain_U, _, hKd_le, hU_mem⟩ :=
    hasElementaryChain_unitriangular hKd_diff hU_unitri.isUpperTriangular hU_unitri.apply_diag
      hN_strict hN_mem hNU n
  have hK_top_eq : K_top = ⊤ := by
    rw [eq_top_iff, ← hgen, IntermediateField.adjoin_le_iff]
    rintro x ⟨⟨i, j⟩, rfl⟩
    change (Z : Matrix (Fin n) (Fin n) E) i j ∈ K_top
    have hZ_eq : (Z : Matrix (Fin n) (Fin n) E) i j = Z i i * U i j := by
      have hmul : (Z : Matrix (Fin n) (Fin n) E) = (P : Matrix (Fin n) (Fin n) E) * U := by
        simp [U]
      simpa [hP_coe, Matrix.diagonal_mul] using congrFun (congrFun hmul i) j
    rw [hZ_eq]
    exact K_top.mul_mem (hKd_le (hZii_mem i)) (hU_mem i j (by omega))
  rw [hK_top_eq] at hchain_U
  exact ⟨h_ext, h_nnc, hasElementaryChain_trans hchain_diag hchain_U⟩

/-- Every Picard--Vessiot extension `IsPicardVessiotExtensionFor D_F D_E A Z` with `A` and `Z`
upper triangular is a Liouvillian extension and has solvable differential Galois group
`diffGal F D_E`. -/
theorem IsPicardVessiotExtensionFor.isLiouvillianExtension_of_upperTriangular
    {D_F : Derivation k F F} {D_E : Derivation k E E}
    {A : Matrix (Fin n) (Fin n) F} {Z : Matrix.GeneralLinearGroup (Fin n) E}
    (hPV : IsPicardVessiotExtensionFor D_F D_E A Z)
    (hA : A.IsUpperTriangular) (hZ_ut : Z ∈ TauCeti.upperTriangularGroup (Fin n) E) :
    IsLiouvillianExtension D_F D_E ∧ Group.IsSolvable (diffGal F D_E) := by
  obtain ⟨h_ext, hZ, hgen, h_nnc⟩ := hPV
  exact ⟨Derivation.isLiouvillianExtension_of_upperTriangular h_ext h_nnc hA hZ hZ_ut hgen,
    isSolvable_diffGal_of_upperTriangular h_ext h_nnc hZ hZ_ut hgen⟩

end UpperTriangularChain

/-! ### Concrete `[Nontrivial]` witnesses over `ℚ` and `RatFunc ℚ` -/

section Witnesses

/-- Positive `[Nontrivial]` witness for logarithmic extensions: over `(ℚ(X), d/dX)`, the fraction
field `RatFunc (RatFunc ℚ)` of `(ℚ(X)[Y], D(Y) = X⁻¹)` is both a Liouvillian extension and a
Picard--Vessiot extension for `primRatFuncCoeffMat X⁻¹`. -/
theorem isLiouvillianExtension_log_ratFunc :
    let D₀ :=
      ((Polynomial.derivative' : Derivation ℚ ℚ[X] ℚ[X]).localization
        (nonZeroDivisors ℚ[X]) (RatFunc ℚ)).toConstantSubring
    IsLiouvillianExtension D₀ (primRatFuncDerivation D₀ (RatFunc.X : RatFunc ℚ)⁻¹) ∧
    IsPicardVessiotExtension D₀ (primRatFuncDerivation D₀ (RatFunc.X : RatFunc ℚ)⁻¹)
      (primRatFuncCoeffMat (RatFunc.X : RatFunc ℚ)⁻¹) :=
  ⟨isLiouvillianExtension_primRatFunc _ _ ratFunc_inv_X_not_mem_range_deriv,
    isPicardVessiotExtension_primRatFunc _ _ ratFunc_inv_X_not_mem_range_deriv⟩

/-- Positive `[Nontrivial]` witness for exponential extensions: over `(ℚ(X), d/dX)`, the fraction
field `RatFunc (RatFunc ℚ)` of `(ℚ(X)[Y], D(Y) = Y)` is both a Liouvillian extension and a
Picard--Vessiot extension for `expRatFuncCoeffMat 1`. -/
theorem isLiouvillianExtension_exp_ratFunc :
    let D₀ :=
      ((Polynomial.derivative' : Derivation ℚ ℚ[X] ℚ[X]).localization
        (nonZeroDivisors ℚ[X]) (RatFunc ℚ)).toConstantSubring
    IsLiouvillianExtension D₀ (expRatFuncDerivation D₀ (1 : RatFunc ℚ)) ∧
    IsPicardVessiotExtension D₀ (expRatFuncDerivation D₀ (1 : RatFunc ℚ))
      (expRatFuncCoeffMat (1 : RatFunc ℚ)) :=
  ⟨isLiouvillianExtension_expRatFunc _ _ ratFunc_exp_one_no_log_deriv,
    isPicardVessiotExtension_expRatFunc _ _ ratFunc_exp_one_no_log_deriv⟩

/-- Negative `[Nontrivial]` witness for `IsLiouvillianExtension`: `(ℚ(X), 0)` is not a Liouvillian
extension of `(ℚ, 0)` because `X ∈ ℚ(X)` is a transcendental new constant outside `ℚ`. -/
theorem not_isLiouvillianExtension_rat_zero :
    ¬ IsLiouvillianExtension (0 : Derivation ℚ ℚ ℚ)
      (0 : Derivation ℚ (RatFunc ℚ) (RatFunc ℚ)) := by
  rintro ⟨_, h_nnc, _⟩
  obtain ⟨c₀, _, hc₀⟩ := h_nnc (RatFunc.X : RatFunc ℚ) (by simp)
  have heq : algebraMap ℚ[X] (RatFunc ℚ) (Polynomial.C c₀) =
      algebraMap ℚ[X] (RatFunc ℚ) Polynomial.X := by
    rw [RatFunc.algebraMap_X, ← Polynomial.algebraMap_eq,
      ← IsScalarTower.algebraMap_apply ℚ ℚ[X] (RatFunc ℚ), hc₀]
  have hc := congrArg (fun p : ℚ[X] ↦ p.coeff 1) (IsFractionRing.injective ℚ[X] (RatFunc ℚ) heq)
  simp at hc

end Witnesses

end Derivation
