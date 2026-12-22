module

public import TauCeti.AlgebraicGeometry.CartierDivisor.Basic
public import TauCeti.AlgebraicGeometry.Scheme.Normal
public import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.LocallyPrincipal

import TauCeti.AlgebraicGeometry.Scheme.Regular
import TauCeti.RingTheory.Ideal.Quotient.Colon
import TauCeti.RingTheory.SerreCondition.Normal

/-!
# Algebraic Hartogs' Principle and Normal Cartier Gluing

Krull's height-one intersection theorem for Noetherian integrally closed domains implies algebraic
Hartogs' principle for regular functions and units on locally Noetherian normal integral schemes,
yielding the canonical isomorphism $\mathcal{O}_X \cong \mathcal{O}_X(0)$ and unique gluing of
locally principal Weil divisors into Cartier divisors.

## Main declarations

- `IsIntegrallyClosed.mem_range_algebraMap_iff_forall_height_eq_one`,
  `IsIntegrallyClosed.biInf_localization_subalgebra_height_eq_one_eq_bot`.
- `TauCeti.AlgebraicGeometry.CodimensionOnePoint.isDiscreteValuationRing_stalk_of_isNormalScheme`,
  `Scheme.exists_germToFunctionField_eq_of_ord_nonneg_of_isNormalScheme_hartogs`,
  `TauCeti.AlgebraicGeometry.Scheme.mem_range_germToFunctionField_iff_forall_ord_nonneg`,
  `TauCeti.AlgebraicGeometry.Scheme.exists_unit_germToFunctionField_of_isNormalScheme`,
  `TauCeti.AlgebraicGeometry.Scheme.mem_range_regularUnitToFunctionField_iff_forall_ord_eq_zero`.
- `TauCeti.AlgebraicGeometry.SchemeWeilDivisor.mem_sections_zero_iff_of_isNormalScheme`,
  `TauCeti.AlgebraicGeometry.SchemeWeilDivisor.unitIsoSheafZeroOfIsNormalScheme`,
  `TauCeti.AlgebraicGeometry.SchemeWeilDivisor.IsLocallyPrincipal.existsUnique_cartier_of_normal`,
  `TauCeti.AlgebraicGeometry.SchemeWeilDivisor.IsLocallyPrincipal.cartierDivisorOfIsNormalScheme`,
  `TauCeti.AlgebraicGeometry.SchemeWeilDivisor.locallyPrincipalToCartierDivisorHom`.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory Opposite Order TopologicalSpace
open scoped nonZeroDivisors

namespace IsIntegrallyClosed

variable {R K : Type*} [CommRing R] [IsDomain R] [IsNoetherianRing R] [IsIntegrallyClosed R]
  [Field K] [Algebra R K] [IsFractionRing R K]

/-- **Krull's height-one intersection theorem.** For a Noetherian integrally closed domain $R$ with
fraction field $K$, $z \in K$ lies in $R$ iff $z \in R_{\mathfrak{p}}$ for every height-one prime
$\mathfrak{p}$ of $R$. -/
theorem mem_range_algebraMap_iff_forall_height_eq_one (z : K) :
    z ∈ (algebraMap R K).range ↔
      ∀ (p : _root_.Ideal R) [p.IsPrime], p.height = 1 →
        z ∈ (Localization.mapToFractionRing K p.primeCompl (Localization.AtPrime p)
          p.primeCompl_le_nonZeroDivisors).range := by
  refine ⟨fun ⟨r, hr⟩ p _ _ ↦
    ⟨algebraMap R (Localization.AtPrime p) r, (AlgHom.commutes _ r).trans hr⟩, fun hz ↦ ?_⟩
  have hS : Module.SatisfiesSerreS 2 R R :=
    TauCeti.satisfiesSerreS_two_of_forall_isIntegrallyClosed fun p _ ↦
      ⟨IsLocalization.isDomain_localization p.primeCompl_le_nonZeroDivisors,
        isIntegrallyClosed_of_isLocalization _ p.primeCompl p.primeCompl_le_nonZeroDivisors⟩
  obtain ⟨⟨a, ⟨b, hb⟩⟩, rfl⟩ := IsLocalization.mk'_surjective R⁰ z
  by_cases hab : a ∈ _root_.Ideal.span {b}
  · obtain ⟨r, hr⟩ := _root_.Ideal.mem_span_singleton'.mp hab
    exact ⟨r, by rw [IsLocalization.eq_mk'_iff_mul_eq, ← map_mul, hr]⟩
  exfalso
  obtain ⟨P, hPass, hle⟩ := exists_le_isAssociatedPrime_of_isNoetherianRing R
    (_root_.Ideal.Quotient.mk (_root_.Ideal.span {b}) a)
    (by rwa [Ne, _root_.Ideal.Quotient.eq_zero_iff_mem])
  have := hPass.isPrime
  have hP := hS.height_eq_one_of_isAssociatedPrime_quotient_span_singleton hb hPass
  obtain ⟨c, s, hs, hcs⟩ := (Localization.mem_range_mapToFractionRing_iff K P.primeCompl
    (Localization.AtPrime P) P.primeCompl_le_nonZeroDivisors _).mp (hz P hP)
  have hmul : algebraMap R K (s * a) = algebraMap R K (c * b) := by
    simpa only [map_mul, mul_comm] using (IsLocalization.mk'_eq_iff_eq (M := R⁰) (S := K)).mp hcs
  have hsa := _root_.Ideal.mem_span_singleton'.mpr ⟨c, (IsFractionRing.injective R K hmul).symm⟩
  exact hs (hle (TauCeti.Ideal.Quotient.mem_colon_singleton_mk.mpr hsa))

/-- As $R$-subalgebras of $K$, $\bigcap_{\mathrm{ht}(\mathfrak{p})=1} R_{\mathfrak{p}} = R$. -/
theorem biInf_localization_subalgebra_height_eq_one_eq_bot :
    (⨅ (p : _root_.Ideal R) (_ : p.IsPrime) (_ : p.height = 1),
      Localization.subalgebra.ofField K p.primeCompl p.primeCompl_le_nonZeroDivisors) = ⊥ := by
  ext z
  rw [Algebra.mem_bot]
  simp only [Algebra.mem_iInf, Localization.subalgebra.ofField_eq]
  change (∀ (p : _root_.Ideal R) [p.IsPrime], p.height = 1 →
    ∃ (a s : R) (hs : s ∈ p.primeCompl),
      z = IsLocalization.mk' K a ⟨s, p.primeCompl_le_nonZeroDivisors hs⟩) ↔
    z ∈ (algebraMap R K).range
  rw [mem_range_algebraMap_iff_forall_height_eq_one]
  exact forall_congr' fun _ ↦ forall_congr' fun _ ↦ forall_congr' fun _ ↦
    (Localization.mem_range_mapToFractionRing_iff _ _ _ _ _).symm

end IsIntegrallyClosed

namespace TauCeti.AlgebraicGeometry

universe u

section NormalStalkDVR

variable {X : Scheme.{u}} [IsLocallyNoetherian X] [IsNormalScheme X]

namespace CodimensionOnePoint

/-- On a locally Noetherian normal scheme $X$, every codimension-one stalk is a DVR. -/
instance isDiscreteValuationRing_stalk_of_isNormalScheme
    (y : CodimensionOnePoint X) : IsDiscreteValuationRing (X.presheaf.stalk (y : X)) :=
  IsNormalScheme.isDiscreteValuationRing_stalk y.val y.property

end CodimensionOnePoint

end NormalStalkDVR

noncomputable section

namespace Scheme

section NormalHartogs

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] [IsNormalScheme X]

private lemma mem_range_stalk_of_isAffineOpen
    {V : X.Opens} (hV : IsAffineOpen V) {x : X} (hxV : x ∈ V) {f : X.functionField}
    (hf : ∀ y : CodimensionOnePoint X, (y : X) ∈ V → 0 ≤ X.ord f y) :
    f ∈ (algebraMap (X.presheaf.stalk x) X.functionField).range := by
  have : Nonempty V := ⟨⟨x, hxV⟩⟩
  have : IsNoetherianRing Γ(X, V) := IsLocallyNoetherian.component_noetherian ⟨V, hV⟩
  have : IsIntegrallyClosed Γ(X, V) := IsNormalScheme.isIntegrallyClosed_of_isAffineOpen hV
  have : IsFractionRing Γ(X, V) X.functionField :=
    functionField_isFractionRing_of_isAffineOpen X V hV
  obtain ⟨r, hr⟩ : f ∈ (algebraMap Γ(X, V) X.functionField).range := by
    rw [IsIntegrallyClosed.mem_range_algebraMap_iff_forall_height_eq_one]
    intro p hp hp1
    let q : Spec Γ(X, V) := ⟨p, hp⟩
    have hyV : hV.fromSpec q ∈ V := by
      change hV.fromSpec q ∈ (V : Set X); rw [← hV.range_fromSpec]; exact Set.mem_range_self q
    have hy1 : coheight (hV.fromSpec q) = 1 :=
      (coheight_eq_of_isOpenImmersion hV.fromSpec).trans
        ((idealHeight_eq_coheight _ q).symm.trans hp1)
    let y : CodimensionOnePoint X := ⟨hV.fromSpec q, hy1⟩
    have : IsDiscreteValuationRing (X.presheaf.stalk (hV.fromSpec q)) :=
      CodimensionOnePoint.isDiscreteValuationRing_stalk_of_isNormalScheme y
    obtain ⟨g, hg_eq⟩ := exists_algebraMap_stalk_eq_of_ord_nonneg (hf y hyV)
    let := X.presheaf.algebra_section_stalk ⟨y.val, hyV⟩
    have : IsLocalization.AtPrime (X.presheaf.stalk y.val) (hV.primeIdealOf ⟨y.val, hyV⟩).asIdeal :=
      hV.isLocalization_stalk ⟨y.val, hyV⟩
    have hprime : (hV.primeIdealOf ⟨y.val, hyV⟩).asIdeal = p :=
      congrArg PrimeSpectrum.asIdeal
        (hV.fromSpec.isOpenEmbedding.injective (hV.fromSpec_primeIdealOf ⟨y.val, hyV⟩))
    obtain ⟨⟨a, s, hs⟩, hg⟩ :=
      IsLocalization.surj (hV.primeIdealOf ⟨y.val, hyV⟩).asIdeal.primeCompl g
    rw [Localization.mem_range_mapToFractionRing_iff]
    have : IsScalarTower Γ(X, V) (X.presheaf.stalk y.val) X.functionField :=
      functionField_isScalarTower X V ⟨y.val, hyV⟩
    refine ⟨a, s, fun hsp ↦ hs (hprime ▸ hsp), IsLocalization.eq_mk'_iff_mul_eq.mpr ?_⟩
    rw [← hg_eq]
    change algebraMap (X.presheaf.stalk y.val) X.functionField g *
        algebraMap Γ(X, V) X.functionField s = algebraMap Γ(X, V) X.functionField a
    rw [IsScalarTower.algebraMap_apply Γ(X, V) (X.presheaf.stalk y.val) X.functionField s,
      ← map_mul, hg,
      IsScalarTower.algebraMap_apply Γ(X, V) (X.presheaf.stalk y.val) X.functionField a]
  exact ⟨X.presheaf.germ V x hxV r, (X.algebraMap_germ_eq_germToFunctionField hxV r).trans hr⟩

/-- **Algebraic Hartogs' principle on normal schemes.** A rational function with nonnegative order
at every codimension-one point of a nonempty open $U \subseteq X$ is regular on $U$. -/
theorem exists_germToFunctionField_eq_of_ord_nonneg_of_isNormalScheme_hartogs
    {U : X.Opens} [Nonempty U] {f : X.functionField}
    (hf : ∀ y : CodimensionOnePoint X, (y : X) ∈ U → 0 ≤ X.ord f y) :
    ∃ a : Γ(X, U), X.germToFunctionField U a = f := by
  refine exists_germToFunctionField_eq_of_forall_mem_range fun x hxU ↦ ?_
  obtain ⟨_, ⟨V, hV, rfl⟩, hxV, hVU⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open hxU U.isOpen
  exact mem_range_stalk_of_isAffineOpen hV hxV fun y hyV ↦ hf y (hVU hyV)

/-- Regularity criterion on a nonempty open $U \subseteq X$ via codimension-one orders. -/
theorem mem_range_germToFunctionField_iff_forall_ord_nonneg
    {U : X.Opens} [Nonempty U] (f : X.functionField) :
    (∃ a : Γ(X, U), X.germToFunctionField U a = f) ↔
      ∀ y : CodimensionOnePoint X, (y : X) ∈ U → 0 ≤ X.ord f y :=
  ⟨fun ⟨a, ha⟩ _ hy ↦ ha ▸ ord_germToFunctionField_nonneg a hy,
    exists_germToFunctionField_eq_of_ord_nonneg_of_isNormalScheme_hartogs⟩

/-- **Hartogs' principle for units on normal schemes.** A rational unit with zero order at every
codimension-one point of a nonempty open $U \subseteq X$ comes from $\Gamma(X, U)^\times$. -/
theorem exists_unit_germToFunctionField_of_isNormalScheme
    {U : X.Opens} [Nonempty U] {f : X.functionFieldˣ}
    (hf : ∀ y : CodimensionOnePoint X, (y : X) ∈ U → X.ord (f : X.functionField) y = 0) :
    ∃ u : Γ(X, U)ˣ, X.germToFunctionField U (u : Γ(X, U)) = (f : X.functionField) := by
  obtain ⟨a, ha⟩ := exists_germToFunctionField_eq_of_ord_nonneg_of_isNormalScheme_hartogs
    (U := U) (f := (f : X.functionField)) fun y hy ↦ (hf y hy).ge
  obtain ⟨b, hb⟩ := exists_germToFunctionField_eq_of_ord_nonneg_of_isNormalScheme_hartogs
    (U := U) (f := ((f⁻¹ : X.functionFieldˣ) : X.functionField)) fun y hy ↦ by
      rw [Units.val_inv_eq_inv_val, X.ord_inv, hf y hy, neg_zero]
  have hab : a * b = 1 :=
    X.germToFunctionField_injective U (by rw [map_mul, ha, hb, map_one, Units.mul_inv])
  exact ⟨⟨a, b, hab, (mul_comm b a).trans hab⟩, ha⟩

/-- Unit regularity criterion on a nonempty open $U \subseteq X$ via codimension-one orders. -/
theorem mem_range_regularUnitToFunctionField_iff_forall_ord_eq_zero
    {U : X.Opens} [Nonempty U] (f : X.functionFieldˣ) :
    (∃ u : Γ(X, U)ˣ, X.germToFunctionField U (u : Γ(X, U)) = (f : X.functionField)) ↔
      ∀ y : CodimensionOnePoint X, (y : X) ∈ U → X.ord (f : X.functionField) y = 0 :=
  ⟨fun ⟨u, hu⟩ _ hy ↦ hu ▸ X.ord_of_isUnit u.isUnit hy,
    exists_unit_germToFunctionField_of_isNormalScheme⟩

end NormalHartogs

end Scheme

namespace SchemeWeilDivisor

section NormalGluing

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] [IsNormalScheme X]

/-- Sections of $\mathcal{O}_X(0)$ over any open $U \subseteq X$ on a normal scheme are regular. -/
theorem mem_sections_zero_iff_of_isNormalScheme {U : X.Opens}
    (s : Γ(Scheme.rationalFunctions X, U)) :
    s ∈ sections (0 : SchemeWeilDivisor X) U ↔
      ∃ a : Γ(X, U), Scheme.Modules.Hom.app (Scheme.toRationalFunctions X) U a = s := by
  rcases isEmpty_or_nonempty U with hUempty | _
  · have hbot : U = ⊥ := by ext x; simpa using fun hx ↦ hUempty.elim ⟨x, hx⟩
    have := Scheme.subsingleton_rationalFunctions U hbot
    exact ⟨fun _ ↦ ⟨0, Subsingleton.elim _ _⟩,
      fun _ ↦ by rw [sections_eq_top_of_eq_bot _ hbot]; trivial⟩
  · refine ⟨fun hs ↦ ?_, fun ⟨a, ha⟩ ↦ ha ▸ toRationalFunctions_app_mem_sections le_rfl U a⟩
    have hord : ∀ y : CodimensionOnePoint X, (y : X) ∈ U →
        0 ≤ X.ord (Scheme.rationalFunctionsEquiv U s) y := by
      rcases mem_sections_iff.mp hs with h0 | h
      · exact fun _ _ ↦ by simp [h0]
      · exact fun y hy ↦ by simpa using h y hy
    obtain ⟨a, ha⟩ :=
      Scheme.exists_germToFunctionField_eq_of_ord_nonneg_of_isNormalScheme_hartogs hord
    exact ⟨a, (Scheme.rationalFunctionsEquiv U).injective
      ((Scheme.rationalFunctionsEquiv_toRationalFunctions_app U a).trans ha)⟩

/-- On a locally Noetherian normal integral scheme $X$, $\mathcal{O}_X \to \mathcal{O}_X(0)$ is an
isomorphism. -/
theorem isIso_unitToSheaf_zero_of_isNormalScheme :
    IsIso (unitToSheaf (D := (0 : SchemeWeilDivisor X)) le_rfl) :=
  isIso_unitToSheaf le_rfl fun _ t ht ↦ (mem_sections_zero_iff_of_isNormalScheme t).mp ht

/-- Canonical isomorphism $\mathcal{O}_X \cong \mathcal{O}_X(0)$ on a normal scheme. -/
def unitIsoSheafZeroOfIsNormalScheme :
    @Iso X.Modules _ (SheafOfModules.unit X.ringCatSheaf) (sheaf (0 : SchemeWeilDivisor X)) :=
  @asIso _ _ _ _ (unitToSheaf (D := (0 : SchemeWeilDivisor X)) le_rfl)
    isIso_unitToSheaf_zero_of_isNormalScheme

/-- Definitional unfolding of `unitIsoSheafZeroOfIsNormalScheme`. -/
theorem unitIsoSheafZeroOfIsNormalScheme_def :
    unitIsoSheafZeroOfIsNormalScheme (X := X) =
      @asIso _ _ _ _ (unitToSheaf (D := (0 : SchemeWeilDivisor X)) le_rfl)
        isIso_unitToSheaf_zero_of_isNormalScheme := rfl

/-- The forward morphism of `unitIsoSheafZeroOfIsNormalScheme` is `unitToSheaf` for `D = 0`. -/
@[simp, grind =]
lemma unitIsoSheafZeroOfIsNormalScheme_hom :
    (unitIsoSheafZeroOfIsNormalScheme (X := X)).hom =
      unitToSheaf (D := (0 : SchemeWeilDivisor X)) le_rfl := rfl

/-- Composing the inverse of `unitIsoSheafZeroOfIsNormalScheme` with `toRationalFunctions` gives
the inclusion `sheafι 0`. -/
@[simp, reassoc]
lemma unitIsoSheafZeroOfIsNormalScheme_inv_toRationalFunctions :
    (unitIsoSheafZeroOfIsNormalScheme (X := X)).inv ≫ Scheme.toRationalFunctions X =
      sheafι (0 : SchemeWeilDivisor X) :=
  (Iso.inv_comp_eq unitIsoSheafZeroOfIsNormalScheme).mpr <| by
    rw [unitIsoSheafZeroOfIsNormalScheme_hom, unitToSheaf_ι]

/-- Rational units with equal codimension-one orders on $U \subseteq X$ agree as Cartier classes. -/
theorem rationalUnitClass_eq_of_forall_orderAt_eq_of_isNormalScheme {U : X.Opens} [Nonempty U]
    {g h : Additive X.functionFieldˣ}
    (hord : ∀ y : CodimensionOnePoint X, (y : X) ∈ U → orderAt y g = orderAt y h) :
    Scheme.rationalUnitClass X U g = Scheme.rationalUnitClass X U h := by
  have hquotient : ∀ y : CodimensionOnePoint X, (y : X) ∈ U →
      X.ord ((Additive.toMul (g - h) : X.functionFieldˣ) : X.functionField) (y : X) = 0 :=
    fun y hy ↦ by rw [← orderAt_apply y (g - h), map_sub, hord y hy, sub_self]
  obtain ⟨u, hu⟩ := Scheme.exists_unit_germToFunctionField_of_isNormalScheme hquotient
  have hzero := Scheme.rationalUnitClass_germToFunctionField_eq_zero X U u
  rw [show Units.map (X.germToFunctionField U).hom u = Additive.toMul (g - h) from Units.ext hu]
    at hzero
  exact sub_eq_zero.mp ((map_sub _ g h).symm.trans
    (by simpa only [Scheme.rationalUnitClass_apply, ofMul_toMul] using hzero))

private lemma restrict_eq_rationalUnitClass_of_isNormalScheme {D : SchemeWeilDivisor X}
    {E : Scheme.CartierDivisor X} {U : X.Opens} [Nonempty U]
    (hE : ∀ x : X, ∃ (W : X.Opens) (_ : Nonempty W) (k : Additive X.functionFieldˣ), x ∈ W ∧
      (∀ y : CodimensionOnePoint X, (y : X) ∈ W → WeilDivisor.coeff D y = orderAt y k) ∧
      E |_ W = Scheme.rationalUnitClass X W k)
    {g : Additive X.functionFieldˣ}
    (hg : ∀ y : CodimensionOnePoint X, (y : X) ∈ U → WeilDivisor.coeff D y = orderAt y g) :
    E |_ U = Scheme.rationalUnitClass X U g := by
  choose W hWne k hxW hk hEW using hE
  have hne : ∀ x : X, Nonempty (W x ⊓ U : X.Opens) := fun x ↦ by
    simpa using nonempty_preirreducible_inter (W x).isOpen U.isOpen
      (by simpa using hWne x) (by simpa using (inferInstance : Nonempty U))
  refine (Scheme.cartierDivisorSheaf X).eq_of_locally_eq'
    (fun x : X ↦ (W x ⊓ U : X.Opens)) U (fun x ↦ homOfLE inf_le_right)
    (fun x hx ↦ Opens.mem_iSup.mpr ⟨x, ⟨hxW x, hx⟩⟩) _ _ fun x ↦ ?_
  have := hWne x
  have hleft : E |_ (W x ⊓ U : X.Opens) =
      Scheme.rationalUnitClass X (W x ⊓ U : X.Opens) (k x) := by
    rw [← TopCat.Presheaf.restrict_restrict (inf_le_left : W x ⊓ U ≤ W x) (le_top : W x ≤ ⊤) E,
      hEW x]
    simpa only [Scheme.rationalUnitClass_apply] using
      Scheme.rationalUnitClass_restrict (X := X) (U := W x) (V := W x ⊓ U) inf_le_left (k x)
  have hright : (Scheme.rationalUnitClass X U g) |_ (W x ⊓ U : X.Opens) =
      Scheme.rationalUnitClass X (W x ⊓ U : X.Opens) g := by
    simpa only [Scheme.rationalUnitClass_apply] using
      Scheme.rationalUnitClass_restrict (X := X) (U := U) (V := W x ⊓ U) inf_le_right g
  refine (TopCat.Presheaf.restrict_restrict (inf_le_right : W x ⊓ U ≤ U)
    (le_top : U ≤ ⊤) E).trans (hleft.trans ?_)
  exact (rationalUnitClass_eq_of_forall_orderAt_eq_of_isNormalScheme fun y hy ↦
    (hk x y (Opens.mem_inf.mp hy).1).symm.trans (hg y (Opens.mem_inf.mp hy).2)).trans hright.symm

namespace IsLocallyPrincipal

variable {D E : SchemeWeilDivisor X}

/-- **Unique gluing of locally principal Weil divisors on normal schemes.** -/
theorem existsUnique_cartier_of_normal (hD : IsLocallyPrincipal D) :
    ∃! E : Scheme.CartierDivisor X, ∀ (U : X.Opens) (_ : Nonempty U)
      (g : Additive X.functionFieldˣ),
      (∀ y : CodimensionOnePoint X, (y : X) ∈ U → WeilDivisor.coeff D y = orderAt y g) →
        E |_ U = Scheme.rationalUnitClass X U g := by
  choose U hxU g hg using isLocallyPrincipal_iff.mp hD
  have hne : ∀ x : X, Nonempty (U x) := fun x ↦ ⟨⟨x, hxU x⟩⟩
  have hne₂ : ∀ x z : X, Nonempty (U x ⊓ U z : X.Opens) := fun x z ↦ by
    simpa using nonempty_preirreducible_inter (U x).isOpen (U z).isOpen
      (by simpa using hne x) (by simpa using hne z)
  have hcompat : TopCat.Presheaf.IsCompatible (Scheme.cartierDivisorSheaf X).obj U
      fun x ↦ Scheme.rationalUnitClass X (U x) (g x) := fun x z ↦ by
    have hx : (Scheme.rationalUnitClass X (U x) (g x)) |_ (U x ⊓ U z : X.Opens) =
        Scheme.rationalUnitClass X (U x ⊓ U z : X.Opens) (g x) := by
      simpa only [Scheme.rationalUnitClass_apply] using
        Scheme.rationalUnitClass_restrict (X := X) (U := U x) (V := U x ⊓ U z) inf_le_left (g x)
    have hz : (Scheme.rationalUnitClass X (U z) (g z)) |_ (U x ⊓ U z : X.Opens) =
        Scheme.rationalUnitClass X (U x ⊓ U z : X.Opens) (g z) := by
      simpa only [Scheme.rationalUnitClass_apply] using
        Scheme.rationalUnitClass_restrict (X := X) (U := U z) (V := U x ⊓ U z) inf_le_right (g z)
    exact hx.trans ((rationalUnitClass_eq_of_forall_orderAt_eq_of_isNormalScheme fun y hy ↦
      (hg x y (Opens.mem_inf.mp hy).1).symm.trans (hg z y (Opens.mem_inf.mp hy).2)).trans hz.symm)
  obtain ⟨E, hE, -⟩ := (Scheme.cartierDivisorSheaf X).existsUnique_gluing' U ⊤
    (fun _ ↦ homOfLE le_top) (fun x _ ↦ Opens.mem_iSup.mpr ⟨x, hxU x⟩) _ hcompat
  refine ⟨E, fun V hV k hk ↦ ?_, fun E' hE' ↦ ?_⟩
  · have := hV
    exact restrict_eq_rationalUnitClass_of_isNormalScheme
      (fun x ↦ ⟨U x, hne x, g x, hxU x, hg x, hE x⟩) hk
  · exact (Scheme.cartierDivisorSheaf X).eq_of_locally_eq' U ⊤ (fun _ ↦ homOfLE le_top)
      (fun x _ ↦ Opens.mem_iSup.mpr ⟨x, hxU x⟩) _ _ fun x ↦
        (hE' (U x) (hne x) (g x) (hg x)).trans (hE x).symm

/-- The Cartier divisor glued from a locally principal Weil divisor $D$ on a normal scheme. -/
def cartierDivisorOfIsNormalScheme (hD : IsLocallyPrincipal D) : Scheme.CartierDivisor X :=
  (existsUnique_cartier_of_normal hD).choose

/-- Definitional unfolding of `cartierDivisorOfIsNormalScheme`. -/
theorem cartierDivisorOfIsNormalScheme_def (hD : IsLocallyPrincipal D) :
    hD.cartierDivisorOfIsNormalScheme = (existsUnique_cartier_of_normal hD).choose := rfl

/-- Over a nonempty open $U$ carrying a local equation $g$ of $D$, the glued Cartier divisor
restricts to the class of $g$. -/
theorem cartierDivisorOfIsNormalScheme_restrict (hD : IsLocallyPrincipal D)
    (U : X.Opens) [Nonempty U] (g : Additive X.functionFieldˣ)
    (hg : ∀ y : CodimensionOnePoint X, (y : X) ∈ U → WeilDivisor.coeff D y = orderAt y g) :
    hD.cartierDivisorOfIsNormalScheme |_ U = Scheme.rationalUnitClass X U g :=
  (existsUnique_cartier_of_normal hD).choose_spec.1 U ‹_› g hg

/-- Uniqueness criterion for `cartierDivisorOfIsNormalScheme` from local equations on a cover. -/
theorem eq_cartierDivisorOfIsNormalScheme (hD : IsLocallyPrincipal D)
    {F : Scheme.CartierDivisor X}
    (hF : ∀ x : X, ∃ (W : X.Opens) (_ : Nonempty W) (k : Additive X.functionFieldˣ), x ∈ W ∧
      (∀ y : CodimensionOnePoint X, (y : X) ∈ W → WeilDivisor.coeff D y = orderAt y k) ∧
      F |_ W = Scheme.rationalUnitClass X W k) :
    F = hD.cartierDivisorOfIsNormalScheme :=
  (existsUnique_cartier_of_normal hD).choose_spec.2 F fun _ hV _ hk ↦ by
    have := hV
    exact restrict_eq_rationalUnitClass_of_isNormalScheme hF hk

/-- Gluing the zero locally principal Weil divisor yields the zero Cartier divisor. -/
@[simp, grind =]
lemma cartierDivisorOfIsNormalScheme_zero :
    (isLocallyPrincipal_zero (X := X)).cartierDivisorOfIsNormalScheme = 0 := by
  refine (eq_cartierDivisorOfIsNormalScheme _ fun x ↦ ?_).symm
  refine ⟨⊤, ⟨⟨x, trivial⟩⟩, 0, trivial, fun y _ ↦ by rw [WeilDivisor.coeff_zero, map_zero], ?_⟩
  rw [map_zero]
  exact map_zero ((Scheme.cartierDivisorSheaf X).obj.map (homOfLE (le_refl (⊤ : X.Opens))).op).hom

/-- Gluing locally principal Weil divisors into Cartier divisors preserves addition. -/
@[simp, grind =]
lemma cartierDivisorOfIsNormalScheme_add (hD : IsLocallyPrincipal D) (hE : IsLocallyPrincipal E) :
    (hD.add hE).cartierDivisorOfIsNormalScheme =
      hD.cartierDivisorOfIsNormalScheme + hE.cartierDivisorOfIsNormalScheme := by
  refine (eq_cartierDivisorOfIsNormalScheme (hD.add hE) fun x ↦ ?_).symm
  obtain ⟨V, hxV, g, hg⟩ := isLocallyPrincipal_iff.mp hD x
  obtain ⟨W, hxW, h, hh⟩ := isLocallyPrincipal_iff.mp hE x
  have hne : Nonempty (V ⊓ W : X.Opens) := ⟨⟨x, hxV, hxW⟩⟩
  refine ⟨V ⊓ W, hne, g + h, ⟨hxV, hxW⟩, fun y hy ↦ ?_, ?_⟩
  · rw [WeilDivisor.coeff_add, hg y (Opens.mem_inf.mp hy).1, hh y (Opens.mem_inf.mp hy).2, map_add]
  · have hV := cartierDivisorOfIsNormalScheme_restrict hD (V ⊓ W) g fun y hy ↦ hg y hy.1
    have hW := cartierDivisorOfIsNormalScheme_restrict hE (V ⊓ W) h fun y hy ↦ hh y hy.2
    rw [map_add, ← hV, ← hW]
    exact map_add ((Scheme.cartierDivisorSheaf X).obj.map
      (homOfLE (le_top : (V ⊓ W : X.Opens) ≤ ⊤)).op).hom _ _

/-- Proof-irrelevance congruence for `cartierDivisorOfIsNormalScheme`. -/
theorem cartierDivisorOfIsNormalScheme_congr (hD : IsLocallyPrincipal D)
    (hE : IsLocallyPrincipal E) (h : D = E) :
    hD.cartierDivisorOfIsNormalScheme = hE.cartierDivisorOfIsNormalScheme := by subst h; rfl

/-- Gluing locally principal Weil divisors into Cartier divisors preserves negation. -/
@[simp, grind =]
lemma cartierDivisorOfIsNormalScheme_neg (hD : IsLocallyPrincipal D) :
    hD.neg.cartierDivisorOfIsNormalScheme = -hD.cartierDivisorOfIsNormalScheme :=
  eq_neg_of_add_eq_zero_left <| by
    rw [← cartierDivisorOfIsNormalScheme_add hD.neg hD,
      cartierDivisorOfIsNormalScheme_congr (hD.neg.add hD) (isLocallyPrincipal_zero (X := X))
        (neg_add_cancel D),
      cartierDivisorOfIsNormalScheme_zero]

end IsLocallyPrincipal

/-- Additive homomorphism gluing locally principal Weil divisors into Cartier divisors. -/
def locallyPrincipalToCartierDivisorHom :
    locallyPrincipalSubgroup X →+ Scheme.CartierDivisor X where
  toFun D := (mem_locallyPrincipalSubgroup.mp D.property).cartierDivisorOfIsNormalScheme
  map_zero' := IsLocallyPrincipal.cartierDivisorOfIsNormalScheme_zero
  map_add' D E := IsLocallyPrincipal.cartierDivisorOfIsNormalScheme_add
    (mem_locallyPrincipalSubgroup.mp D.property) (mem_locallyPrincipalSubgroup.mp E.property)

/-- Evaluation of `locallyPrincipalToCartierDivisorHom` as `cartierDivisorOfIsNormalScheme`. -/
@[simp, grind =]
lemma locallyPrincipalToCartierDivisorHom_apply (D : locallyPrincipalSubgroup X) :
    locallyPrincipalToCartierDivisorHom D =
      (mem_locallyPrincipalSubgroup.mp D.property).cartierDivisorOfIsNormalScheme := rfl

end NormalGluing

end SchemeWeilDivisor

end

end TauCeti.AlgebraicGeometry
