module

public import Mathlib.Data.Nat.Prime.Int
public import TauCeti.AlgebraicGeometry.CartierDivisor.Effective.Basic
public import TauCeti.AlgebraicGeometry.Scheme.Regular.Scheme
public import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.Principal

import PaperLib.AlgebraicGeometry.Divisor.WeilCartier.Comparison
import TauCeti.AlgebraicGeometry.StructureSheaf.Stalk.Basic

/-!
# Open Restriction of Weil Divisors and Nagata Localization

For an open subscheme $U \subseteq X$, codimension-one points of $U$ embed into those of $X$,
inducing split-surjective open restriction $\mathrm{Div}(X) \twoheadrightarrow \mathrm{Div}(U)$ and,
on Noetherian integral schemes with nonempty $U$, Nagata's localization exact sequence
$\mathrm{Cl}(X) \twoheadrightarrow \mathrm{Cl}(U)$ together with codimension-two excision and a
concrete non-vacuity witness on $\mathrm{Spec}\,\mathbb{Z}$ and $D(2)$.

## Main declarations

- `TauCeti.AlgebraicGeometry.Scheme.Opens.instIsNoetherian`.
- `TauCeti.AlgebraicGeometry.SchemeWeilDivisor.restrictOpen`,
  `TauCeti.AlgebraicGeometry.SchemeWeilDivisor.extendByZeroOpen`,
  `TauCeti.AlgebraicGeometry.SchemeWeilDivisor.restrictOpen_surjective`,
  `TauCeti.AlgebraicGeometry.SchemeWeilDivisor.mem_ker_restrictOpen_iff`,
  `TauCeti.AlgebraicGeometry.SchemeWeilDivisor.ker_restrictOpen_eq_closure`,
  `TauCeti.AlgebraicGeometry.SchemeWeilDivisor.restrictOpenEquivOfForallMem`.
- `TauCeti.AlgebraicGeometry.SchemeWeilDivisor.restrictOpen_principalDivisor`,
  `TauCeti.AlgebraicGeometry.SchemeWeilDivisor.map_restrictOpen_principalSubgroup`,
  `TauCeti.AlgebraicGeometry.SchemeWeilDivisor.restrictClassGroup`,
  `TauCeti.AlgebraicGeometry.SchemeWeilDivisor.restrictClassGroup_surjective`,
  `TauCeti.AlgebraicGeometry.SchemeWeilDivisor.mem_ker_restrictClassGroup_iff`,
  `TauCeti.AlgebraicGeometry.SchemeWeilDivisor.ker_restrictClassGroup_eq_map`,
  `TauCeti.AlgebraicGeometry.SchemeWeilDivisor.ker_restrictClassGroup_eq_closure`,
  `TauCeti.AlgebraicGeometry.SchemeWeilDivisor.restrictClassGroupEquivOfForallMem`.
- `TauCeti.AlgebraicGeometry.SchemeWeilDivisor.primeTwoSpecInt`,
  `TauCeti.AlgebraicGeometry.SchemeWeilDivisor.codimOneTwoSpecInt`,
  `TauCeti.AlgebraicGeometry.SchemeWeilDivisor.basicOpenTwoSpecInt`,
  `TauCeti.AlgebraicGeometry.SchemeWeilDivisor.primeDivisorTwoSpecInt`,
  `TauCeti.AlgebraicGeometry.SchemeWeilDivisor.exists_nonvacuous_weilCartier_witness`.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory Opposite Order TopologicalSpace
open scoped nonZeroDivisors

namespace TauCeti.AlgebraicGeometry

universe u

noncomputable section

section OpenSubschemeNoetherian

namespace Scheme.Opens

/-- Every open subscheme $U$ of a Noetherian scheme $X$ is Noetherian. -/
instance instIsNoetherian {X : Scheme.{u}} [AlgebraicGeometry.IsNoetherian X]
    (U : X.Opens) : AlgebraicGeometry.IsNoetherian U :=
  isNoetherian_of_isOpenImmersion U.ι

end Scheme.Opens

end OpenSubschemeNoetherian

namespace SchemeWeilDivisor

section OpenRestrictionFormal

variable {X : Scheme.{u}}

/-- **Open restriction of Weil divisors** along $U \hookrightarrow X$. -/
def restrictOpen (U : X.Opens) : SchemeWeilDivisor X →+ SchemeWeilDivisor U :=
  WeilDivisor.pullback (CodimensionOnePoint.mapOfIsOpenImmersion_injective U.ι)

/-- Definitional unfolding of `restrictOpen`. -/
theorem restrictOpen_def (U : X.Opens) :
    restrictOpen U =
      WeilDivisor.pullback (CodimensionOnePoint.mapOfIsOpenImmersion_injective U.ι) := rfl

/-- **Extension by zero of Weil divisors** from an open subscheme $U \subseteq X$ to $X$. -/
def extendByZeroOpen (U : X.Opens) : SchemeWeilDivisor U →+ SchemeWeilDivisor X :=
  WeilDivisor.pushforward (CodimensionOnePoint.mapOfIsOpenImmersion U.ι)

/-- Definitional unfolding of `extendByZeroOpen`. -/
theorem extendByZeroOpen_def (U : X.Opens) :
    extendByZeroOpen U =
      WeilDivisor.pushforward (CodimensionOnePoint.mapOfIsOpenImmersion U.ι) := rfl

/-- Coefficient of `restrictOpen U D` at a codimension-one point `z` of $U$. -/
@[simp, grind =]
lemma coeff_restrictOpen (U : X.Opens) (D : SchemeWeilDivisor X) (z : CodimensionOnePoint U) :
    WeilDivisor.coeff (restrictOpen U D) z =
      WeilDivisor.coeff D (CodimensionOnePoint.mapOfIsOpenImmersion U.ι z) :=
  WeilDivisor.coeff_pullback (CodimensionOnePoint.mapOfIsOpenImmersion_injective U.ι) D z

/-- Restricting the extension by zero of a Weil divisor on $U$ back to $U$ is the identity. -/
@[simp, grind =]
lemma restrictOpen_extendByZeroOpen (U : X.Opens) (D : SchemeWeilDivisor U) :
    restrictOpen U (extendByZeroOpen U D) = D :=
  WeilDivisor.pullback_pushforward (CodimensionOnePoint.mapOfIsOpenImmersion_injective U.ι) D

/-- Extension by zero sends a prime Weil divisor `[z]` on $U$ to the image prime divisor on $X$. -/
@[simp, grind =]
lemma extendByZeroOpen_ofPoint (U : X.Opens) (z : CodimensionOnePoint U) :
    extendByZeroOpen U (WeilDivisor.ofPoint z) =
      WeilDivisor.ofPoint (CodimensionOnePoint.mapOfIsOpenImmersion U.ι z) :=
  WeilDivisor.pushforward_ofPoint (CodimensionOnePoint.mapOfIsOpenImmersion U.ι) z

/-- Restricting the prime Weil divisor of `CodimensionOnePoint.mapOfIsOpenImmersion U.ι z` to $U$
yields `[z]`. -/
@[simp, grind =]
lemma restrictOpen_ofPoint_mapOfIsOpenImmersion (U : X.Opens) (z : CodimensionOnePoint U) :
    restrictOpen U (WeilDivisor.ofPoint (CodimensionOnePoint.mapOfIsOpenImmersion U.ι z)) =
      WeilDivisor.ofPoint z :=
  WeilDivisor.pullback_ofPoint (CodimensionOnePoint.mapOfIsOpenImmersion_injective U.ι) z

/-- Prime divisors supported outside $U$ restrict to zero on $U$. -/
theorem restrictOpen_ofPoint_of_notMem (U : X.Opens) {z : CodimensionOnePoint X}
    (hz : (z : X) ∉ U) :
    restrictOpen U (WeilDivisor.ofPoint z) = 0 := by
  refine WeilDivisor.pullback_ofPoint_of_notMem_range
    (CodimensionOnePoint.mapOfIsOpenImmersion_injective U.ι) ?_
  rwa [CodimensionOnePoint.range_mapOfIsOpenImmersion, Set.mem_preimage, Scheme.Opens.range_ι]

/-- Open restriction of Weil divisors is surjective, split by `extendByZeroOpen U`. -/
theorem restrictOpen_surjective (U : X.Opens) : Function.Surjective (restrictOpen U) :=
  Function.RightInverse.surjective (restrictOpen_extendByZeroOpen U)

/-- A Weil divisor $D$ lies in $\ker(\mathrm{restrictOpen}\;U)$ iff its support lies outside $U$. -/
theorem mem_ker_restrictOpen_iff (U : X.Opens) {D : SchemeWeilDivisor X} :
    D ∈ (restrictOpen U).ker ↔ ∀ z ∈ D.support, (z : X) ∉ U := by
  rw [AddMonoidHom.mem_ker]
  refine ⟨fun hD z hz hzU ↦ ?_, fun h ↦ ?_⟩
  · have hmem : z ∈ Set.range (CodimensionOnePoint.mapOfIsOpenImmersion U.ι) := by
      rw [CodimensionOnePoint.range_mapOfIsOpenImmersion, Set.mem_preimage, Scheme.Opens.range_ι]
      exact hzU
    obtain ⟨w, rfl⟩ := hmem
    exact WeilDivisor.mem_support_iff.mp hz
      ((coeff_restrictOpen U D w).symm.trans (by rw [hD, WeilDivisor.coeff_zero]))
  · ext w
    rw [coeff_restrictOpen, WeilDivisor.coeff_zero]
    by_contra h0
    exact h _ (WeilDivisor.mem_support_iff.mpr h0)
      ((CodimensionOnePoint.coe_mapOfIsOpenImmersion U.ι w).symm ▸ w.val.property)

/-- The kernel of `restrictOpen U` is generated by prime divisors `[z]` for $z \notin U$. -/
theorem ker_restrictOpen_eq_closure (U : X.Opens) :
    (restrictOpen U).ker =
      AddSubgroup.closure (WeilDivisor.ofPoint '' {z : CodimensionOnePoint X | (z : X) ∉ U}) := by
  refine le_antisymm
    (fun D hD ↦ WeilDivisor.mem_closure_ofPoint_image_of_support_subset
      fun z hz ↦ (mem_ker_restrictOpen_iff U).mp hD z hz) ?_
  rw [AddSubgroup.closure_le]
  rintro _ ⟨z, hz, rfl⟩
  exact AddMonoidHom.mem_ker.mpr (restrictOpen_ofPoint_of_notMem U hz)

/-- When $U$ contains every codimension-one point of $X$, `restrictOpen U` is injective. -/
theorem restrictOpen_injective_of_forall_mem (U : X.Opens)
    (hU : ∀ z : CodimensionOnePoint X, (z : X) ∈ U) :
    Function.Injective (restrictOpen U) := by
  rw [injective_iff_map_eq_zero]
  intro D hD
  have hker := (mem_ker_restrictOpen_iff U).mp (AddMonoidHom.mem_ker.mpr hD)
  ext z; rw [WeilDivisor.coeff_zero]; by_contra h0
  exact hker z (WeilDivisor.mem_support_iff.mpr h0) (hU z)

/-- When $U$ contains every codimension-one point of $X$, `restrictOpen U` is an isomorphism. -/
def restrictOpenEquivOfForallMem (U : X.Opens)
    (hU : ∀ z : CodimensionOnePoint X, (z : X) ∈ U) :
    SchemeWeilDivisor X ≃+ SchemeWeilDivisor U :=
  AddEquiv.ofBijective (restrictOpen U)
    ⟨restrictOpen_injective_of_forall_mem U hU, restrictOpen_surjective U⟩

/-- Definitional unfolding of `restrictOpenEquivOfForallMem`. -/
theorem restrictOpenEquivOfForallMem_def (U : X.Opens)
    (hU : ∀ z : CodimensionOnePoint X, (z : X) ∈ U) (D : SchemeWeilDivisor X) :
    restrictOpenEquivOfForallMem U hU D = restrictOpen U D := rfl

/-- Forward evaluation of `restrictOpenEquivOfForallMem` is `restrictOpen`. -/
@[simp, grind =]
lemma restrictOpenEquivOfForallMem_apply (U : X.Opens)
    (hU : ∀ z : CodimensionOnePoint X, (z : X) ∈ U) (D : SchemeWeilDivisor X) :
    restrictOpenEquivOfForallMem U hU D = restrictOpen U D := rfl

/-- The inverse of `restrictOpenEquivOfForallMem` is `extendByZeroOpen`. -/
@[simp, grind =]
lemma restrictOpenEquivOfForallMem_symm_apply (U : X.Opens)
    (hU : ∀ z : CodimensionOnePoint X, (z : X) ∈ U) (D : SchemeWeilDivisor U) :
    (restrictOpenEquivOfForallMem U hU).symm D = extendByZeroOpen U D :=
  (restrictOpenEquivOfForallMem U hU).injective <| by
    rw [AddEquiv.apply_symm_apply, restrictOpenEquivOfForallMem_apply,
      restrictOpen_extendByZeroOpen]

end OpenRestrictionFormal

section OpenFunctionField

variable {X : Scheme.{u}} [IsIntegral X] (U : X.Opens) [Nonempty U]

private lemma functionFieldMap_opens_bijective :
    Function.Bijective U.ι.functionFieldMap := by
  refine ⟨U.ι.functionFieldMap.hom.injective, fun z ↦ ?_⟩
  have : IsIso (U.ι.stalkMap (genericPoint U.toScheme)) :=
    (IsOpenImmersion.iff_isIso_stalkMap.mp inferInstance).2 (genericPoint U.toScheme)
  obtain ⟨y, rfl⟩ :=
    (ConcreteCategory.bijective_of_isIso (U.ι.stalkMap (genericPoint U.toScheme))).surjective z
  refine ⟨algebraMap (X.presheaf.stalk (U.ι (genericPoint U.toScheme))) X.functionField y, ?_⟩
  rw [show U.ι.functionFieldMap (algebraMap _ _ y) = U.ι.functionFieldMap.hom (algebraMap _ _ y)
      from rfl, U.ι.functionFieldMap_algebraMap_stalk]
  change (U.toScheme.presheaf.stalkSpecializes _).hom _ = _
  simp

end OpenFunctionField

section NagataLocalization

variable {X : Scheme.{u}} [IsIntegral X] [AlgebraicGeometry.IsNoetherian X]
variable (U : X.Opens) [Nonempty U]

/-- Restricting a principal Weil divisor $\mathrm{div}_X(g)$ to a nonempty open $U \subseteq X$
gives $\mathrm{div}_U(\iota_U^* g)$. -/
theorem restrictOpen_principalDivisor (g : Additive X.functionFieldˣ) :
    restrictOpen U ((WeilDivisor.OrderSystem.ofScheme X).principalDivisor g) =
      (WeilDivisor.OrderSystem.ofScheme U).principalDivisor
        (Additive.ofMul (Units.map U.ι.functionFieldMap.hom.toMonoidHom (Additive.toMul g))) :=
  pullback_principalDivisor_of_isOpenImmersion U.ι g

/-- The image of the principal subgroup of $X$ under `restrictOpen U` equals the principal subgroup
of $U$. -/
theorem map_restrictOpen_principalSubgroup :
    (WeilDivisor.OrderSystem.ofScheme X).principalSubgroup.map (restrictOpen U) =
      (WeilDivisor.OrderSystem.ofScheme U).principalSubgroup := by
  let eRing : X.functionField ≃+* U.toScheme.functionField :=
    RingEquiv.ofBijective U.ι.functionFieldMap.hom (functionFieldMap_opens_bijective U)
  ext D
  rw [AddSubgroup.mem_map]
  refine ⟨fun ⟨E, hE, hED⟩ ↦ ?_, fun hD ↦ ?_⟩
  · obtain ⟨g, rfl⟩ := (WeilDivisor.OrderSystem.ofScheme X).mem_principalSubgroup.mp hE
    rw [← hED, restrictOpen_principalDivisor]
    exact (WeilDivisor.OrderSystem.ofScheme U).principalDivisor_mem_principalSubgroup _
  · obtain ⟨h, rfl⟩ := (WeilDivisor.OrderSystem.ofScheme U).mem_principalSubgroup.mp hD
    let g : Additive X.functionFieldˣ :=
      Additive.ofMul ((Units.mapEquiv eRing.toMulEquiv).symm (Additive.toMul h))
    refine ⟨(WeilDivisor.OrderSystem.ofScheme X).principalDivisor g,
      (WeilDivisor.OrderSystem.ofScheme X).principalDivisor_mem_principalSubgroup g, ?_⟩
    rw [restrictOpen_principalDivisor]
    exact congrArg _ (Additive.toMul.injective
      ((toMul_ofMul _).trans ((Units.mapEquiv eRing.toMulEquiv).apply_symm_apply _)))

/-- **Open restriction on Weil divisor class groups** $\mathrm{Cl}(X) \to \mathrm{Cl}(U)$. -/
def restrictClassGroup :
    (WeilDivisor.OrderSystem.ofScheme X).ClassGroup →+
      (WeilDivisor.OrderSystem.ofScheme U).ClassGroup :=
  WeilDivisor.OrderSystem.ClassGroup.lift (WeilDivisor.OrderSystem.ofScheme X)
    ((WeilDivisor.OrderSystem.ofScheme U).divisorClass.comp (restrictOpen U))
    fun g ↦ by
      simp only [AddMonoidHom.comp_apply, restrictOpen_principalDivisor,
        WeilDivisor.OrderSystem.divisorClass_principalDivisor]

/-- Evaluation of `restrictClassGroup U` on the class of a Weil divisor `D`. -/
@[simp, grind =]
lemma restrictClassGroup_divisorClass (D : SchemeWeilDivisor X) :
    restrictClassGroup U ((WeilDivisor.OrderSystem.ofScheme X).divisorClass D) =
      (WeilDivisor.OrderSystem.ofScheme U).divisorClass (restrictOpen U D) :=
  WeilDivisor.OrderSystem.ClassGroup.lift_divisorClass _ _ _ D

/-- **Nagata localization surjectivity:** $\mathrm{Cl}(X) \twoheadrightarrow \mathrm{Cl}(U)$ is
surjective for every nonempty open subscheme $U \subseteq X$. -/
theorem restrictClassGroup_surjective : Function.Surjective (restrictClassGroup U) := fun c ↦ by
  obtain ⟨D, rfl⟩ := (WeilDivisor.OrderSystem.ofScheme U).divisorClass_surjective c
  exact ⟨(WeilDivisor.OrderSystem.ofScheme X).divisorClass (extendByZeroOpen U D),
    by rw [restrictClassGroup_divisorClass, restrictOpen_extendByZeroOpen]⟩

/-- **Exactness at $\mathrm{Cl}(X)$ in Nagata's localization sequence.** -/
theorem mem_ker_restrictClassGroup_iff {c : (WeilDivisor.OrderSystem.ofScheme X).ClassGroup} :
    c ∈ (restrictClassGroup U).ker ↔
      ∃ E ∈ (restrictOpen U).ker, (WeilDivisor.OrderSystem.ofScheme X).divisorClass E = c := by
  obtain ⟨D, rfl⟩ := (WeilDivisor.OrderSystem.ofScheme X).divisorClass_surjective c
  rw [AddMonoidHom.mem_ker, restrictClassGroup_divisorClass,
    WeilDivisor.OrderSystem.divisorClass_eq_zero_iff, ← map_restrictOpen_principalSubgroup U,
    AddSubgroup.mem_map]
  refine ⟨fun ⟨P, hP, hPD⟩ ↦ ⟨D - P, ?_, ?_⟩, fun ⟨E, hE, hED⟩ ↦ ?_⟩
  · rw [AddMonoidHom.mem_ker, map_sub, hPD, sub_self]
  · symm
    rw [WeilDivisor.OrderSystem.divisorClass_eq_iff, WeilDivisor.OrderSystem.linearlyEquivalent_iff]
    simpa only [sub_sub_cancel] using hP
  · refine ⟨D - E, (WeilDivisor.OrderSystem.ofScheme X).linearlyEquivalent_iff.mp
      (((WeilDivisor.OrderSystem.ofScheme X).divisorClass_eq_iff.mp hED).symm), ?_⟩
    rw [map_sub, AddMonoidHom.mem_ker.mp hE, sub_zero]

/-- The kernel of `restrictClassGroup U` is the image of `(restrictOpen U).ker` in
$\mathrm{Cl}(X)$. -/
theorem ker_restrictClassGroup_eq_map :
    (restrictClassGroup U).ker =
      ((restrictOpen U).ker).map (WeilDivisor.OrderSystem.ofScheme X).divisorClass := by
  ext c; rw [mem_ker_restrictClassGroup_iff, AddSubgroup.mem_map]

/-- The kernel of $\mathrm{Cl}(X) \twoheadrightarrow \mathrm{Cl}(U)$ is generated by the classes of
prime divisors `[z]` with $z \notin U$. -/
theorem ker_restrictClassGroup_eq_closure :
    (restrictClassGroup U).ker =
      AddSubgroup.closure
        (((WeilDivisor.OrderSystem.ofScheme X).divisorClass ∘ WeilDivisor.ofPoint) ''
          {z : CodimensionOnePoint X | (z : X) ∉ U}) := by
  rw [ker_restrictClassGroup_eq_map, ker_restrictOpen_eq_closure, AddMonoidHom.map_closure,
    Set.image_image]
  rfl

/-- **Codimension-two excision for the Weil divisor class group.** When $U$ contains all
codimension-one points of $X$, `restrictClassGroup U` is an isomorphism $\mathrm{Cl}(X) \simeq
\mathrm{Cl}(U)$. -/
def restrictClassGroupEquivOfForallMem
    (hU : ∀ z : CodimensionOnePoint X, (z : X) ∈ U) :
    (WeilDivisor.OrderSystem.ofScheme X).ClassGroup ≃+
      (WeilDivisor.OrderSystem.ofScheme U).ClassGroup :=
  AddEquiv.ofBijective (restrictClassGroup U) <| by
    refine ⟨(AddMonoidHom.ker_eq_bot_iff _).mp ?_, restrictClassGroup_surjective U⟩
    rw [ker_restrictClassGroup_eq_closure, AddSubgroup.closure_eq_bot_iff]
    rintro _ ⟨z, hz, rfl⟩
    exact False.elim (hz (hU z))

/-- Definitional unfolding of `restrictClassGroupEquivOfForallMem`. -/
theorem restrictClassGroupEquivOfForallMem_def
    (hU : ∀ z : CodimensionOnePoint X, (z : X) ∈ U)
    (c : (WeilDivisor.OrderSystem.ofScheme X).ClassGroup) :
    restrictClassGroupEquivOfForallMem U hU c = restrictClassGroup U c := rfl

/-- Forward evaluation of `restrictClassGroupEquivOfForallMem` is `restrictClassGroup`. -/
@[simp, grind =]
lemma restrictClassGroupEquivOfForallMem_apply
    (hU : ∀ z : CodimensionOnePoint X, (z : X) ∈ U)
    (c : (WeilDivisor.OrderSystem.ofScheme X).ClassGroup) :
    restrictClassGroupEquivOfForallMem U hU c = restrictClassGroup U c := rfl

end NagataLocalization

section SpecIntWitness

/-- Every point of $\mathrm{Spec}\,\mathbb{Z}$ has codimension at most $2$. -/
theorem coheight_spec_int_le_two (x : Spec (.of ℤ)) : coheight x ≤ 2 := by
  rw [← idealHeight_eq_coheight]
  have h1 : x.asIdeal.height ≤ 1 := by
    have hp : x.asIdeal.IsPrime := x.isPrime
    rcases eq_or_ne x.asIdeal ⊥ with hbot | hne
    · rw [hbot, _root_.Ideal.height_bot]; exact zero_le_one
    · obtain ⟨a, ha⟩ := IsPrincipalIdealRing.principal x.asIdeal
      have ha0 : a ≠ 0 := fun h0 ↦ hne (by rw [ha, h0, Submodule.span_zero_singleton])
      rw [ha] at hp
      have hpa : Prime a := (_root_.Ideal.span_singleton_prime ha0).mp hp
      rw [ha, _root_.Ideal.height_span_singleton_eq_one_of_mem_nonZeroDivisors
        (mem_nonZeroDivisors_of_ne_zero ha0) hpa.not_isUnit]
  exact h1.trans (by decide)

/-- The closed point $(2) \in \mathrm{Spec}\,\mathbb{Z}$. -/
def primeTwoSpecInt : Spec (.of ℤ) :=
  ⟨_root_.Ideal.span {(2 : ℤ)},
    (_root_.Ideal.span_singleton_prime (by decide)).mpr (Nat.prime_iff_prime_int.mp Nat.prime_two)⟩

/-- The underlying prime ideal of `primeTwoSpecInt` is $(2) \subset \mathbb{Z}$. -/
theorem primeTwoSpecInt_asIdeal : primeTwoSpecInt.asIdeal = _root_.Ideal.span {(2 : ℤ)} := rfl

/-- The prime $(2) \in \mathrm{Spec}\,\mathbb{Z}$ has codimension one. -/
theorem coheight_primeTwoSpecInt : coheight primeTwoSpecInt = 1 := by
  rw [← idealHeight_eq_coheight, primeTwoSpecInt_asIdeal]
  exact _root_.Ideal.height_span_singleton_eq_one_of_mem_nonZeroDivisors
    (mem_nonZeroDivisors_of_ne_zero (by decide))
      (Nat.prime_iff_prime_int.mp Nat.prime_two).not_isUnit

/-- The codimension-one point $(2)$ of $\mathrm{Spec}\,\mathbb{Z}$. -/
def codimOneTwoSpecInt : CodimensionOnePoint (Spec (.of ℤ)) :=
  ⟨primeTwoSpecInt, coheight_primeTwoSpecInt⟩

/-- Underlying point in $\mathrm{Spec}\,\mathbb{Z}$ of `codimOneTwoSpecInt`. -/
@[simp, grind =]
lemma coe_codimOneTwoSpecInt : (codimOneTwoSpecInt : Spec (.of ℤ)) = primeTwoSpecInt := rfl

/-- The principal open subset $D(2) \subset \mathrm{Spec}\,\mathbb{Z}$. -/
def basicOpenTwoSpecInt : (Spec (.of ℤ)).Opens := PrimeSpectrum.basicOpen (2 : ℤ)

/-- The open subset $D(2) \subset \mathrm{Spec}\,\mathbb{Z}$ is nonempty. -/
scoped instance instNonemptyBasicOpenTwoSpecInt : Nonempty basicOpenTwoSpecInt := by
  let p0 : PrimeSpectrum ℤ := ⊥
  have hp0 : p0 ∈ PrimeSpectrum.basicOpen (2 : ℤ) := by
    rw [PrimeSpectrum.mem_basicOpen]
    change (2 : ℤ) ∉ (⊥ : _root_.Ideal ℤ)
    rw [_root_.Ideal.mem_bot]; decide
  exact ⟨⟨p0, hp0⟩⟩

/-- The closed point $(2)$ does not belong to $D(2) \subset \mathrm{Spec}\,\mathbb{Z}$. -/
theorem codimOneTwoSpecInt_notMem_basicOpenTwo :
    (codimOneTwoSpecInt : Spec (.of ℤ)) ∉ basicOpenTwoSpecInt := fun hmem ↦
  (hmem : (2 : ℤ) ∉ primeTwoSpecInt.asIdeal) (_root_.Ideal.mem_span_singleton_self 2)

/-- The prime Weil divisor $[(2)]$ on $\mathrm{Spec}\,\mathbb{Z}$. -/
def primeDivisorTwoSpecInt : SchemeWeilDivisor (Spec (.of ℤ)) :=
  WeilDivisor.ofPoint codimOneTwoSpecInt

/-- Definitional unfolding of `primeDivisorTwoSpecInt`. -/
theorem primeDivisorTwoSpecInt_def :
    primeDivisorTwoSpecInt = WeilDivisor.ofPoint codimOneTwoSpecInt := rfl

/-- The prime Weil divisor $[(2)]$ on $\mathrm{Spec}\,\mathbb{Z}$ is nonzero. -/
theorem primeDivisorTwoSpecInt_ne_zero : primeDivisorTwoSpecInt ≠ 0 := fun h0 ↦
  one_ne_zero (by
    have h1 : WeilDivisor.coeff primeDivisorTwoSpecInt codimOneTwoSpecInt = 0 := by
      rw [h0, WeilDivisor.coeff_zero]
    rwa [primeDivisorTwoSpecInt_def, WeilDivisor.coeff_ofPoint_self] at h1)

/-- The prime Weil divisor $[(2)]$ lies in the kernel of open restriction to $D(2)$. -/
theorem primeDivisorTwoSpecInt_mem_ker_restrictOpen :
    primeDivisorTwoSpecInt ∈ (restrictOpen basicOpenTwoSpecInt).ker := by
  rw [AddMonoidHom.mem_ker, primeDivisorTwoSpecInt_def]
  exact restrictOpen_ofPoint_of_notMem basicOpenTwoSpecInt codimOneTwoSpecInt_notMem_basicOpenTwo

/-- **Concrete non-vacuity witness on $\mathrm{Spec}\,\mathbb{Z}$ and $D(2)$.** -/
theorem exists_nonvacuous_weilCartier_witness :
    Nontrivial (Scheme.CartierDivisor (Spec (.of ℤ))) ∧
      (∃ D : Scheme.CartierDivisor (Spec (.of ℤ)), D ≠ 0 ∧ D.IsEffective) ∧
      (∃ E : Scheme.CartierDivisor (Spec (.of ℤ)), ¬ E.IsEffective) ∧
      (∃ W : SchemeWeilDivisor (Spec (.of ℤ)),
        W ≠ 0 ∧ W ∈ (restrictOpen basicOpenTwoSpecInt).ker) := by
  let e := Scheme.CartierDivisor.equivWeilDivisorOfLocallyFactorial (Spec (.of ℤ))
  let D : Scheme.CartierDivisor (Spec (.of ℤ)) := e.symm primeDivisorTwoSpecInt
  have hD : e.symm primeDivisorTwoSpecInt = D := rfl
  have hDne : D ≠ 0 := fun h0 ↦ primeDivisorTwoSpecInt_ne_zero <| by
    rw [← e.apply_symm_apply primeDivisorTwoSpecInt, hD, h0, map_zero]
  have hDeff : D.IsEffective := by
    rw [← Scheme.CartierDivisor.isEffective_iff_equivWeilOfLocallyFactorial,
      e.apply_symm_apply, primeDivisorTwoSpecInt_def]
    exact WeilDivisor.ofPoint_nonneg _
  have hneg : ¬ (-D).IsEffective := by
    rw [← Scheme.CartierDivisor.isEffective_iff_equivWeilOfLocallyFactorial,
      map_neg, e.apply_symm_apply, WeilDivisor.nonneg_iff]
    intro h
    have h1 := h codimOneTwoSpecInt
    rw [WeilDivisor.coeff_neg, primeDivisorTwoSpecInt_def, WeilDivisor.coeff_ofPoint_self] at h1
    omega
  exact ⟨⟨D, 0, hDne⟩, ⟨D, hDne, hDeff⟩, ⟨-D, hneg⟩,
    ⟨primeDivisorTwoSpecInt, primeDivisorTwoSpecInt_ne_zero,
      primeDivisorTwoSpecInt_mem_ker_restrictOpen⟩⟩

end SpecIntWitness

end SchemeWeilDivisor

end

end TauCeti.AlgebraicGeometry
