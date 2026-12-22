module

public import Mathlib.RingTheory.LocalProperties.Basic

import Mathlib.Data.Nat.Prime.Int
import Mathlib.RingTheory.Localization.Away.Lemmas
import Mathlib.RingTheory.Localization.LocalizationLocalization

/-!
# Affine-Local Properties of Commutative Rings and Principal Localization Closure

This module develops the theory of affine-local object properties on `CommRingCat.{u}`, their
maximal-ideal descent criterion, the principal localization closure operator `principalLocally`,
and sharp `[Nontrivial]` counterexamples separating localization preservation from finite-span
descent:

- Localization preservation (`CategoryTheory.ObjectProperty.LocalizationPreserves`,
  `CategoryTheory.ObjectProperty.LocalizationAwayPreserves`) and Zariski descent along finite or
  arbitrary unit-ideal spans and maximal ideals
  (`CategoryTheory.ObjectProperty.OfLocalizationFiniteSpan`,
  `CategoryTheory.ObjectProperty.OfLocalizationSpan`,
  `CategoryTheory.ObjectProperty.OfLocalizationMaximal`), together with bridges to Mathlib's
  unbundled `_root_.LocalizationPreserves` and `_root_.OfLocalizationMaximal`.
- The mixin class `CategoryTheory.ObjectProperty.IsAffineLocal` packaging isomorphism invariance,
  preservation under principal localizations, and descent along finite unit-ideal spans, its
  stability under `⊤` and `⊓`, vacuous satisfaction on subsingleton rings, and the maximal-ideal
  criterion `CategoryTheory.ObjectProperty.IsAffineLocal.of_localization_maximal`.
- The principal localization closure `CategoryTheory.ObjectProperty.principalLocally`, which forms
  an inflationary, monotone, idempotent closure operator on isomorphism-closed commutative-ring
  properties (`CategoryTheory.ObjectProperty.le_principalLocally`,
  `CategoryTheory.ObjectProperty.principalLocally_mono`,
  `CategoryTheory.ObjectProperty.principalLocally_idem`) that always satisfies unit-ideal span
  descent (`CategoryTheory.ObjectProperty.principalLocally_ofLocalizationSpan`) and produces the
  least affine-local property dominating `Q` whenever `Q` is preserved by principal localizations
  (`CategoryTheory.ObjectProperty.principalLocally_isAffineLocal`,
  `CategoryTheory.ObjectProperty.principalLocally_le_iff`).
- Concrete `[Nontrivial]` independence counterexamples in `CommRingCat.{0}`:
  `CategoryTheory.ObjectProperty.noZeroDivisorsProp` is isomorphism-closed and preserved by all
  localizations (`ℤ` satisfies it), yet fails finite-span descent on `ℚ × ℚ` so
  `noZeroDivisorsProp.{0} < noZeroDivisorsProp.{0}.principalLocally`; dually,
  `CategoryTheory.ObjectProperty.notIsFieldProp` is isomorphism-closed and satisfies unit-ideal
  span descent, yet fails principal-localization preservation on the discrete valuation ring
  `Localization.AtPrime (Ideal.span {(2 : ℤ)})` localized away from `2`.

## Main declarations

- `CategoryTheory.ObjectProperty.LocalizationPreserves`,
  `CategoryTheory.ObjectProperty.LocalizationAwayPreserves`: preservation of `Q : ObjectProperty
  CommRingCat.{u}` under arbitrary and principal localizations.
- `CategoryTheory.ObjectProperty.OfLocalizationFiniteSpan`,
  `CategoryTheory.ObjectProperty.OfLocalizationSpan`,
  `CategoryTheory.ObjectProperty.OfLocalizationMaximal`: descent of `Q` from finite principal
  covers, arbitrary principal covers, and localizations at maximal ideals.
- `CategoryTheory.ObjectProperty.IsAffineLocal`: mixin class for affine-local commutative-ring
  properties, with `IsAffineLocal.iff_of_span_eq_top`, `IsAffineLocal.instTop`,
  `IsAffineLocal.instInf`, and `IsAffineLocal.of_localization_maximal`.
- `CategoryTheory.ObjectProperty.principalLocally`: principal localization closure of a ring
  property, with `principalLocally_ofLocalizationSpan`,
  `principalLocally_localizationAwayPreserves`, `principalLocally_isAffineLocal`,
  `principalLocally_idem`, `principalLocally_eq_self`, `principalLocally_le_iff`,
  `isAffineLocal_iff_principalLocally_eq_self`, and
  `isAffineLocal_iff_and_principalLocally_eq_self`.
- `CategoryTheory.ObjectProperty.noZeroDivisorsProp`,
  `CategoryTheory.ObjectProperty.notIsFieldProp`: sharp `[Nontrivial]` independence witnesses
  separating principal-localization preservation and finite-span descent.
-/

@[expose] public section

universe u

namespace CategoryTheory.ObjectProperty

section Predicates

/-- An object property `Q` on `CommRingCat.{u}` is preserved by arbitrary localizations if whenever
`Q R` holds and `S` is a localization of `R` at a submonoid `M ≤ R`, `Q (.of S)` holds. -/
def LocalizationPreserves (Q : ObjectProperty CommRingCat.{u}) : Prop :=
  ∀ ⦃R : CommRingCat.{u}⦄ (M : Submonoid R) (S : Type u) [CommRing S] [Algebra R S]
    [IsLocalization M S], Q R → Q (.of S)

/-- Definitional unfolding of `CategoryTheory.ObjectProperty.LocalizationPreserves`. -/
lemma localizationPreserves_def (Q : ObjectProperty CommRingCat.{u}) :
    Q.LocalizationPreserves =
      ∀ ⦃R : CommRingCat.{u}⦄ (M : Submonoid R) (S : Type u) [CommRing S] [Algebra R S]
        [IsLocalization M S], Q R → Q (.of S) :=
  rfl

/-- `CategoryTheory.ObjectProperty.LocalizationPreserves` agrees with Mathlib's unbundled
`_root_.LocalizationPreserves` applied to `fun R [CommRing R] ↦ Q (.of R)`. -/
theorem localizationPreserves_iff_root (Q : ObjectProperty CommRingCat.{u}) :
    Q.LocalizationPreserves ↔
      _root_.LocalizationPreserves (fun (R : Type u) [CommRing R] ↦ Q (.of R)) :=
  ⟨fun h _ _ M S _ _ _ hR ↦ h M S hR, fun h _ M S _ _ _ hR ↦ h M S hR⟩

/-- An object property `Q` on `CommRingCat.{u}` is preserved by principal localizations if whenever
`Q R` holds and `S` is a localization of `R` away from `f : R`, `Q (.of S)` holds. -/
def LocalizationAwayPreserves (Q : ObjectProperty CommRingCat.{u}) : Prop :=
  ∀ ⦃R : CommRingCat.{u}⦄ (f : R) (S : Type u) [CommRing S] [Algebra R S]
    [IsLocalization.Away f S], Q R → Q (.of S)

/-- Definitional unfolding of `CategoryTheory.ObjectProperty.LocalizationAwayPreserves`. -/
lemma localizationAwayPreserves_def (Q : ObjectProperty CommRingCat.{u}) :
    Q.LocalizationAwayPreserves =
      ∀ ⦃R : CommRingCat.{u}⦄ (f : R) (S : Type u) [CommRing S] [Algebra R S]
        [IsLocalization.Away f S], Q R → Q (.of S) :=
  rfl

/-- Preservation under arbitrary localizations implies preservation under principal
localizations. -/
theorem LocalizationPreserves.localizationAwayPreserves {Q : ObjectProperty CommRingCat.{u}}
    (hQ : Q.LocalizationPreserves) : Q.LocalizationAwayPreserves :=
  fun _ f S _ _ _ hR ↦ hQ (Submonoid.powers f) S hR

/-- For an isomorphism-closed property `Q`, preservation under arbitrary `IsLocalization.Away f`
algebras is equivalent to preservation under the canonical `Localization.Away f`. -/
theorem localizationAwayPreserves_iff_away (Q : ObjectProperty CommRingCat.{u})
    [Q.IsClosedUnderIsomorphisms] :
    Q.LocalizationAwayPreserves ↔
      ∀ ⦃R : CommRingCat.{u}⦄ (f : R), Q R → Q (.of (Localization.Away f)) := by
  refine ⟨fun h R f hR ↦ h f (Localization.Away f) hR, fun h R f S _ _ _ hR ↦ ?_⟩
  let e : Localization.Away f ≃+* S :=
    (IsLocalization.algEquiv (Submonoid.powers f) (Localization.Away f) S).toRingEquiv
  exact Q.prop_of_iso e.toCommRingCatIso (h f hR)

/-- An object property `Q` on `CommRingCat.{u}` descends along finite principal open covers if
whenever a finite set `s : Finset R` spans the unit ideal and `Q (.of (Localization.Away f.1))`
holds for every `f : s`, `Q R` holds. -/
def OfLocalizationFiniteSpan (Q : ObjectProperty CommRingCat.{u}) : Prop :=
  ∀ ⦃R : CommRingCat.{u}⦄ (s : Finset R), Ideal.span (s : Set R) = ⊤ →
    (∀ f : s, Q (.of (Localization.Away f.val))) → Q R

/-- Definitional unfolding of `CategoryTheory.ObjectProperty.OfLocalizationFiniteSpan`. -/
lemma ofLocalizationFiniteSpan_def (Q : ObjectProperty CommRingCat.{u}) :
    Q.OfLocalizationFiniteSpan =
      ∀ ⦃R : CommRingCat.{u}⦄ (s : Finset R), Ideal.span (s : Set R) = ⊤ →
        (∀ f : s, Q (.of (Localization.Away f.val))) → Q R :=
  rfl

/-- If an isomorphism-closed property `Q` satisfies `OfLocalizationFiniteSpan`, it descends from
any family of `IsLocalization.Away` algebras indexed by a finite set spanning the unit ideal. -/
theorem OfLocalizationFiniteSpan.of_isLocalization {Q : ObjectProperty CommRingCat.{u}}
    [Q.IsClosedUnderIsomorphisms] (hQ : Q.OfLocalizationFiniteSpan) {R : CommRingCat.{u}}
    (s : Finset R) (hs : Ideal.span (s : Set R) = ⊤) (S : s → Type u) [∀ f, CommRing (S f)]
    [∀ f, Algebra R (S f)] [∀ f, IsLocalization.Away f.val (S f)] (hS : ∀ f : s, Q (.of (S f))) :
    Q R := by
  refine hQ s hs fun f ↦ ?_
  let e : S f ≃+* Localization.Away f.val :=
    (IsLocalization.algEquiv (Submonoid.powers f.val) (S f) (Localization.Away f.val)).toRingEquiv
  exact Q.prop_of_iso e.toCommRingCatIso (hS f)

/-- Every ring property satisfying `OfLocalizationFiniteSpan` holds on any subsingleton
commutative ring, witnessed by the empty spanning set of the unit ideal. -/
theorem OfLocalizationFiniteSpan.of_subsingleton {Q : ObjectProperty CommRingCat.{u}}
    (hQ : Q.OfLocalizationFiniteSpan) (R : CommRingCat.{u}) [Subsingleton R] : Q R :=
  hQ (∅ : Finset R) (Subsingleton.elim _ _)
    (fun f ↦ False.elim (Finset.notMem_empty f.val f.property))

/-- An object property `Q` on `CommRingCat.{u}` descends along arbitrary principal open covers if
whenever `s : Set R` spans the unit ideal and `Q (.of (Localization.Away f.1))` holds for every
`f : s`, `Q R` holds. -/
def OfLocalizationSpan (Q : ObjectProperty CommRingCat.{u}) : Prop :=
  ∀ ⦃R : CommRingCat.{u}⦄ (s : Set R), Ideal.span s = ⊤ →
    (∀ f : s, Q (.of (Localization.Away f.val))) → Q R

/-- Definitional unfolding of `CategoryTheory.ObjectProperty.OfLocalizationSpan`. -/
lemma ofLocalizationSpan_def (Q : ObjectProperty CommRingCat.{u}) :
    Q.OfLocalizationSpan =
      ∀ ⦃R : CommRingCat.{u}⦄ (s : Set R), Ideal.span s = ⊤ →
        (∀ f : s, Q (.of (Localization.Away f.val))) → Q R :=
  rfl

/-- Because unit ideals are finitely generated, descent along arbitrary spanning sets is equivalent
to descent along finite spanning sets. -/
@[simp, grind =]
theorem ofLocalizationSpan_iff_finite (Q : ObjectProperty CommRingCat.{u}) :
    Q.OfLocalizationSpan ↔ Q.OfLocalizationFiniteSpan := by
  refine ⟨fun h R s hs hf ↦ h (s : Set R) hs hf, fun h R s hs hf ↦ ?_⟩
  obtain ⟨s', hsub, hs'⟩ := (Ideal.span_eq_top_iff_finite s).mp hs
  exact h s' hs' fun f ↦ hf ⟨f.val, hsub f.property⟩

/-- If an isomorphism-closed property `Q` satisfies `OfLocalizationSpan`, it descends from any
family of `IsLocalization.Away` algebras indexed by a set spanning the unit ideal. -/
theorem OfLocalizationSpan.of_isLocalization {Q : ObjectProperty CommRingCat.{u}}
    [Q.IsClosedUnderIsomorphisms] (hQ : Q.OfLocalizationSpan) {R : CommRingCat.{u}}
    (s : Set R) (hs : Ideal.span s = ⊤) (S : s → Type u) [∀ f, CommRing (S f)]
    [∀ f, Algebra R (S f)] [∀ f, IsLocalization.Away f.val (S f)] (hS : ∀ f : s, Q (.of (S f))) :
    Q R := by
  refine hQ s hs fun f ↦ ?_
  let e : S f ≃+* Localization.Away f.val :=
    (IsLocalization.algEquiv (Submonoid.powers f.val) (S f) (Localization.Away f.val)).toRingEquiv
  exact Q.prop_of_iso e.toCommRingCatIso (hS f)

/-- If an isomorphism-closed property `Q` satisfies `OfLocalizationFiniteSpan`, it descends from
any family of `IsLocalization.Away` algebras indexed by an arbitrary set spanning the unit
ideal. -/
theorem OfLocalizationFiniteSpan.of_set_isLocalization {Q : ObjectProperty CommRingCat.{u}}
    [Q.IsClosedUnderIsomorphisms] (hQ : Q.OfLocalizationFiniteSpan) {R : CommRingCat.{u}}
    (s : Set R) (hs : Ideal.span s = ⊤) (S : s → Type u) [∀ f, CommRing (S f)]
    [∀ f, Algebra R (S f)] [∀ f, IsLocalization.Away f.val (S f)] (hS : ∀ f : s, Q (.of (S f))) :
    Q R :=
  (Q.ofLocalizationSpan_iff_finite.mpr hQ).of_isLocalization s hs S hS

/-- An object property `Q` on `CommRingCat.{u}` descends from maximal ideals if `Q R` holds whenever
`Q (.of (Localization.AtPrime J))` holds for every maximal ideal `J` of `R`. -/
def OfLocalizationMaximal (Q : ObjectProperty CommRingCat.{u}) : Prop :=
  ∀ (R : CommRingCat.{u}), (∀ (J : Ideal R) [J.IsMaximal], Q (.of (Localization.AtPrime J))) → Q R

/-- Definitional unfolding of `CategoryTheory.ObjectProperty.OfLocalizationMaximal`. -/
lemma ofLocalizationMaximal_def (Q : ObjectProperty CommRingCat.{u}) :
    Q.OfLocalizationMaximal =
      ∀ (R : CommRingCat.{u}),
        (∀ (J : Ideal R) [J.IsMaximal], Q (.of (Localization.AtPrime J))) → Q R :=
  rfl

/-- `CategoryTheory.ObjectProperty.OfLocalizationMaximal` agrees with Mathlib's unbundled
`_root_.OfLocalizationMaximal` applied to `fun R [CommRing R] ↦ Q (.of R)`. -/
theorem ofLocalizationMaximal_iff_root (Q : ObjectProperty CommRingCat.{u}) :
    Q.OfLocalizationMaximal ↔
      _root_.OfLocalizationMaximal (fun (R : Type u) [CommRing R] ↦ Q (.of R)) :=
  ⟨fun h R _ hJ ↦ h (.of R) fun J hmax ↦ hJ J hmax,
   fun h R hJ ↦ h R fun J hmax ↦ @hJ J hmax⟩

end Predicates

section IsAffineLocal

/-- An object property `Q` on `CommRingCat.{u}` is affine-local if it is closed under ring
isomorphisms, preserved by principal localizations, and local on finite unit-ideal spans. -/
class IsAffineLocal (Q : ObjectProperty CommRingCat.{u}) : Prop extends
    Q.IsClosedUnderIsomorphisms where
  /-- Principal localizations preserve `Q`. -/
  away_preserves : Q.LocalizationAwayPreserves
  /-- `Q` descends along finite subsets generating the unit ideal. -/
  of_localization_finite_span : Q.OfLocalizationFiniteSpan

/-- Logical characterization of `CategoryTheory.ObjectProperty.IsAffineLocal` as the conjunction of
isomorphism invariance, principal-localization preservation, and finite-span descent. -/
theorem isAffineLocal_iff (Q : ObjectProperty CommRingCat.{u}) :
    Q.IsAffineLocal ↔
      Q.IsClosedUnderIsomorphisms ∧ Q.LocalizationAwayPreserves ∧ Q.OfLocalizationFiniteSpan :=
  ⟨fun h ↦ ⟨h.toIsClosedUnderIsomorphisms, h.away_preserves, h.of_localization_finite_span⟩,
   fun ⟨h₁, h₂, h₃⟩ ↦ @IsAffineLocal.mk _ h₁ h₂ h₃⟩

/-- Construct `IsAffineLocal` from isomorphism closure, preservation along canonical
`Localization.Away f`, and finite-span descent. -/
theorem IsAffineLocal.mk' {Q : ObjectProperty CommRingCat.{u}} [Q.IsClosedUnderIsomorphisms]
    (h_away : ∀ ⦃R : CommRingCat.{u}⦄ (f : R), Q R → Q (.of (Localization.Away f)))
    (h_span : Q.OfLocalizationFiniteSpan) : Q.IsAffineLocal where
  away_preserves := (Q.localizationAwayPreserves_iff_away).mpr h_away
  of_localization_finite_span := h_span

/-- An affine-local ring property passes from `R` to `Localization.Away f`. -/
theorem IsAffineLocal.away {Q : ObjectProperty CommRingCat.{u}} [Q.IsAffineLocal]
    {R : CommRingCat.{u}} (f : R) (hR : Q R) : Q (.of (Localization.Away f)) :=
  IsAffineLocal.away_preserves f (Localization.Away f) hR

/-- An affine-local ring property passes from `R` to any `IsLocalization.Away f` algebra `S`. -/
theorem IsAffineLocal.localizationAway {Q : ObjectProperty CommRingCat.{u}} [Q.IsAffineLocal]
    {R : CommRingCat.{u}} (f : R) (S : Type u) [CommRing S] [Algebra R S]
    [IsLocalization.Away f S] (hR : Q R) : Q (.of S) :=
  IsAffineLocal.away_preserves f S hR

/-- An affine-local ring property descends along any set `s : Set R` spanning the unit ideal. -/
theorem IsAffineLocal.of_span_eq_top {Q : ObjectProperty CommRingCat.{u}} [Q.IsAffineLocal]
    {R : CommRingCat.{u}} {s : Set R} (hs : Ideal.span s = ⊤)
    (hf : ∀ f : s, Q (.of (Localization.Away f.val))) : Q R :=
  (Q.ofLocalizationSpan_iff_finite.mpr IsAffineLocal.of_localization_finite_span) s hs hf

/-- For an affine-local ring property `Q` and a set `s : Set R` spanning the unit ideal, `Q R` holds
if and only if `Q (.of (Localization.Away f.1))` holds for every `f : s`. -/
theorem IsAffineLocal.iff_of_span_eq_top {Q : ObjectProperty CommRingCat.{u}} [Q.IsAffineLocal]
    {R : CommRingCat.{u}} {s : Set R} (hs : Ideal.span s = ⊤) :
    Q R ↔ ∀ f : s, Q (.of (Localization.Away f.val)) :=
  ⟨fun hR f ↦ IsAffineLocal.away f.val hR, IsAffineLocal.of_span_eq_top hs⟩

/-- For an affine-local ring property `Q` and a finite set `s : Finset R` spanning the unit ideal,
`Q R` holds if and only if `Q (.of (Localization.Away f.1))` holds for every `f : s`. -/
theorem IsAffineLocal.iff_of_finset_span_eq_top {Q : ObjectProperty CommRingCat.{u}}
    [Q.IsAffineLocal] {R : CommRingCat.{u}} {s : Finset R} (hs : Ideal.span (s : Set R) = ⊤) :
    Q R ↔ ∀ f : s, Q (.of (Localization.Away f.val)) :=
  IsAffineLocal.iff_of_span_eq_top hs

/-- Every affine-local ring property holds on any subsingleton commutative ring, witnessed by the
empty spanning set of the unit ideal. -/
theorem IsAffineLocal.of_subsingleton {Q : ObjectProperty CommRingCat.{u}} [Q.IsAffineLocal]
    (R : CommRingCat.{u}) [Subsingleton R] : Q R :=
  (IsAffineLocal.of_localization_finite_span (Q := Q)).of_subsingleton R

/-- The trivial ring property `⊤` is affine-local. -/
instance IsAffineLocal.instTop : IsAffineLocal (⊤ : ObjectProperty CommRingCat.{u}) where
  away_preserves _ _ _ _ _ _ _ := trivial
  of_localization_finite_span _ _ _ _ := trivial

/-- Binary infima of affine-local ring properties are affine-local. -/
instance IsAffineLocal.instInf (Q₁ Q₂ : ObjectProperty CommRingCat.{u})
    [Q₁.IsAffineLocal] [Q₂.IsAffineLocal] : (Q₁ ⊓ Q₂).IsAffineLocal where
  away_preserves _ f S _ _ _ hR :=
    ⟨IsAffineLocal.localizationAway f S hR.1, IsAffineLocal.localizationAway f S hR.2⟩
  of_localization_finite_span _ s hs hf :=
    ⟨IsAffineLocal.of_localization_finite_span s hs fun f ↦ (hf f).1,
     IsAffineLocal.of_localization_finite_span s hs fun f ↦ (hf f).2⟩

/-- Any isomorphism-closed ring property preserved by arbitrary localizations and descending from
maximal-ideal localizations is affine-local. -/
theorem IsAffineLocal.of_localization_maximal {Q : ObjectProperty CommRingCat.{u}}
    [Q.IsClosedUnderIsomorphisms] (h_pres : Q.LocalizationPreserves)
    (h_max : Q.OfLocalizationMaximal) : Q.IsAffineLocal where
  away_preserves := h_pres.localizationAwayPreserves
  of_localization_finite_span R s hs hf := by
    refine h_max R fun J hJ ↦ ?_
    have hnot : ¬ (s : Set R) ≤ J := by
      intro hle
      exact hJ.ne_top (top_unique (hs ▸ Ideal.span_le.mpr hle))
    obtain ⟨f, hfs, hfJ⟩ := Set.not_subset.mp hnot
    have hsub : Submonoid.powers f ≤ J.primeCompl :=
      Submonoid.powers_le.mpr hfJ
    let : Algebra (Localization.Away f) (Localization.AtPrime J) :=
      IsLocalization.localizationAlgebraOfSubmonoidLe
        (Localization.Away f) (Localization.AtPrime J) (Submonoid.powers f) J.primeCompl hsub
    have : IsScalarTower R (Localization.Away f) (Localization.AtPrime J) :=
      IsLocalization.localization_isScalarTower_of_submonoid_le
        (Localization.Away f) (Localization.AtPrime J) (Submonoid.powers f) J.primeCompl hsub
    let M' : Submonoid (Localization.Away f) :=
      J.primeCompl.map (algebraMap R (Localization.Away f)).toMonoidHom
    have : IsLocalization M' (Localization.AtPrime J) :=
      IsLocalization.isLocalization_of_submonoid_le
        (Localization.Away f) (Localization.AtPrime J) (Submonoid.powers f) J.primeCompl hsub
    exact @h_pres (.of (Localization.Away f)) M' (Localization.AtPrime J) _ _ _ (hf ⟨f, hfs⟩)

end IsAffineLocal

section PrincipalLocally

/-- The principal localization closure of a ring property `Q`: `Q.principalLocally R` holds if `R`
admits a subset `s` generating the unit ideal such that `Q (.of (Localization.Away f))` holds for
every `f ∈ s`. -/
def principalLocally (Q : ObjectProperty CommRingCat.{u}) : ObjectProperty CommRingCat.{u} :=
  fun R ↦ ∃ (s : Set R) (_ : Ideal.span s = ⊤), ∀ f ∈ s, Q (.of (Localization.Away f))

/-- Definitional unfolding of `CategoryTheory.ObjectProperty.principalLocally`. -/
lemma principalLocally_def (Q : ObjectProperty CommRingCat.{u}) :
    Q.principalLocally =
      fun (R : CommRingCat.{u}) ↦
        ∃ (s : Set R) (_ : Ideal.span s = ⊤), ∀ f ∈ s, Q (.of (Localization.Away f)) :=
  rfl

/-- Pointwise logical characterization of `Q.principalLocally R`. -/
theorem prop_principalLocally_iff (Q : ObjectProperty CommRingCat.{u}) (R : CommRingCat.{u}) :
    Q.principalLocally R ↔
      ∃ (s : Set R) (_ : Ideal.span s = ⊤), ∀ f ∈ s, Q (.of (Localization.Away f)) :=
  Iff.rfl

/-- Characterization of `Q.principalLocally R` by finite subsets spanning the unit ideal. -/
theorem principalLocally_iff_finite (Q : ObjectProperty CommRingCat.{u}) (R : CommRingCat.{u}) :
    Q.principalLocally R ↔
      ∃ (s : Finset R) (_ : Ideal.span (s : Set R) = ⊤),
        ∀ f ∈ s, Q (.of (Localization.Away f)) := by
  constructor
  · rintro ⟨s, hs, hf⟩
    obtain ⟨s', hsub, hs'⟩ := (Ideal.span_eq_top_iff_finite s).mp hs
    exact ⟨s', hs', fun f hfs' ↦ hf f (hsub hfs')⟩
  · rintro ⟨s, hs, hf⟩
    exact ⟨s, hs, hf⟩

/-- `Q.principalLocally R` holds if and only if the set of elements `f : R` with
`Q (.of (Localization.Away f))` spans the unit ideal. -/
theorem principalLocally_iff_span_eq_top (Q : ObjectProperty CommRingCat.{u})
    (R : CommRingCat.{u}) :
    Q.principalLocally R ↔ Ideal.span {f : R | Q (.of (Localization.Away f))} = ⊤ := by
  refine ⟨fun ⟨s, hs, hf⟩ ↦ ?_, fun h ↦ ⟨_, h, fun _ hg ↦ hg⟩⟩
  rw [eq_top_iff, ← hs, Ideal.span_le]
  exact fun f hfs ↦ Ideal.subset_span (hf f hfs)

/-- For an isomorphism-closed property `Q`, `Q.principalLocally R` holds if and only if there exists
a `Type u`-indexed family `s : ι → R` whose range spans `⊤` and corresponding
`IsLocalization.Away (s i)` algebras all satisfying `Q`. -/
theorem principalLocally_iff_exists_isLocalization (Q : ObjectProperty CommRingCat.{u})
    [Q.IsClosedUnderIsomorphisms] (R : CommRingCat.{u}) :
    Q.principalLocally R ↔
      ∃ (ι : Type u) (s : ι → R) (_ : Ideal.span (Set.range s) = ⊤) (S : ι → Type u)
        (_ : ∀ i, CommRing (S i)) (_ : ∀ i, Algebra R (S i))
        (_ : ∀ i, IsLocalization.Away (s i) (S i)), ∀ i, Q (.of (S i)) := by
  constructor
  · rintro ⟨s, hs, hf⟩
    exact ⟨s, Subtype.val, by simpa using hs, fun f ↦ Localization.Away f.val,
      inferInstance, inferInstance, inferInstance, fun f ↦ hf f.val f.property⟩
  · rintro ⟨ι, s, hs, S, _, _, _, hQ⟩
    refine ⟨Set.range s, hs, ?_⟩
    rintro _ ⟨i, rfl⟩
    let e : S i ≃+* Localization.Away (s i) :=
      (IsLocalization.algEquiv (Submonoid.powers (s i)) (S i) (Localization.Away (s i))).toRingEquiv
    exact Q.prop_of_iso e.toCommRingCatIso (hQ i)

/-- Every isomorphism-closed ring property `Q` is bounded above by `Q.principalLocally`, witnessed
by the singleton `{1}` and `R ≃+* Localization.Away (1 : R)`. -/
theorem le_principalLocally (Q : ObjectProperty CommRingCat.{u}) [Q.IsClosedUnderIsomorphisms] :
    Q ≤ Q.principalLocally := by
  intro R hR
  refine ⟨{(1 : R)}, Ideal.span_singleton_one, ?_⟩
  rintro _ rfl
  let e : R ≃+* Localization.Away (1 : R) :=
    (IsLocalization.atUnits R (Submonoid.powers (1 : R)) (by simp)).toRingEquiv
  exact Q.prop_of_iso (CommRingCat.of_carrier R ▸ e.toCommRingCatIso) hR

/-- The operator `principalLocally` is monotone with respect to pointwise implication. -/
theorem principalLocally_mono {Q₁ Q₂ : ObjectProperty CommRingCat.{u}} (h : Q₁ ≤ Q₂) :
    Q₁.principalLocally ≤ Q₂.principalLocally :=
  fun _ ⟨s, hs, hf⟩ ↦ ⟨s, hs, fun f hfs ↦ h _ (hf f hfs)⟩

/-- If `Q` is closed under ring isomorphisms, then so is `Q.principalLocally`. -/
instance instIsClosedUnderIsomorphismsPrincipalLocally (Q : ObjectProperty CommRingCat.{u})
    [Q.IsClosedUnderIsomorphisms] : Q.principalLocally.IsClosedUnderIsomorphisms where
  of_iso {R S} e := by
    rintro ⟨s, hs, hf⟩
    let er : R ≃+* S := e.commRingCatIsoToRingEquiv
    refine ⟨er '' s, ?_, ?_⟩
    · rw [← RingEquiv.coe_toRingHom, ← Ideal.map_span, hs, Ideal.map_top]
    · rintro _ ⟨f, hfs, rfl⟩
      let e' : Localization.Away f ≃+* Localization.Away (er f) :=
        IsLocalization.ringEquivOfRingEquiv (Localization.Away f) (Localization.Away (er f))
          er (Submonoid.map_powers er f)
      exact Q.prop_of_iso e'.toCommRingCatIso (hf f hfs)

/-- For any isomorphism-closed ring property `Q`, `Q.principalLocally` descends along arbitrary
subsets spanning the unit ideal. -/
theorem principalLocally_ofLocalizationSpan (Q : ObjectProperty CommRingCat.{u})
    [Q.IsClosedUnderIsomorphisms] : Q.principalLocally.OfLocalizationSpan := by
  intro R s hs hf
  choose t htone ht using hf
  rw [Q.principalLocally_iff_exists_isLocalization R]
  refine ⟨(a : s) × t a, IsLocalization.Away.mulNumerator s t,
    IsLocalization.Away.span_range_mulNumerator_eq_top hs htone,
    fun x ↦ Localization.Away x.2.val, inferInstance, inferInstance, fun ⟨a, b⟩ ↦ ?_,
    fun ⟨a, b⟩ ↦ ht a b.val b.property⟩
  have : IsLocalization.Away
      ((algebraMap R (Localization.Away a.val)) (IsLocalization.Away.sec a.val b.val).1)
      (Localization.Away b.val) := by
    apply IsLocalization.Away.of_associated (r := b.val)
    rw [← IsLocalization.Away.sec_spec]
    apply associated_mul_unit_right
    rw [map_pow]
    exact IsUnit.pow _ (IsLocalization.Away.algebraMap_isUnit a.val)
  exact IsLocalization.Away.mul' (Localization.Away a.val) (Localization.Away b.val) a.val
    (IsLocalization.Away.sec a.val b.val).1

/-- For any isomorphism-closed ring property `Q`, `Q.principalLocally` descends along finite subsets
spanning the unit ideal. -/
theorem principalLocally_ofLocalizationFiniteSpan (Q : ObjectProperty CommRingCat.{u})
    [Q.IsClosedUnderIsomorphisms] : Q.principalLocally.OfLocalizationFiniteSpan :=
  (ofLocalizationSpan_iff_finite _).mp Q.principalLocally_ofLocalizationSpan

/-- If `Q` is isomorphism-closed and preserved by principal localizations, then so is
`Q.principalLocally`. -/
theorem principalLocally_localizationAwayPreserves (Q : ObjectProperty CommRingCat.{u})
    [Q.IsClosedUnderIsomorphisms] (hQ : Q.LocalizationAwayPreserves) :
    Q.principalLocally.LocalizationAwayPreserves := by
  intro R f S _ _ _ ⟨s, hs, hf⟩
  let φ : R →+* S := algebraMap R S
  refine ⟨φ '' s, ?_, ?_⟩
  · rw [← Ideal.map_span, hs, Ideal.map_top]
  · rintro _ ⟨g, hgs, rfl⟩
    let T := Localization.Away (φ g)
    have hmul : IsLocalization.Away (f * g) T :=
      IsLocalization.Away.mul' S T f g
    have hcomm : IsLocalization.Away (g * f) T := by
      rwa [mul_comm] at hmul
    let T' := Localization.Away (algebraMap R (Localization.Away g) f)
    have hmul' : IsLocalization.Away (g * f) T' :=
      IsLocalization.Away.mul' (Localization.Away g) T' g f
    let e : T' ≃+* T :=
      (IsLocalization.algEquiv (Submonoid.powers (g * f)) T' T).toRingEquiv
    have hT' : Q (.of T') :=
      @hQ (.of (Localization.Away g)) (algebraMap R (Localization.Away g) f) T' _ _ _ (hf g hgs)
    exact Q.prop_of_iso e.toCommRingCatIso hT'

/-- If `Q` is isomorphism-closed and preserved by principal localizations, then `Q.principalLocally`
is affine-local. -/
theorem principalLocally_isAffineLocal (Q : ObjectProperty CommRingCat.{u})
    [Q.IsClosedUnderIsomorphisms] (hQ : Q.LocalizationAwayPreserves) :
    Q.principalLocally.IsAffineLocal where
  away_preserves := Q.principalLocally_localizationAwayPreserves hQ
  of_localization_finite_span := Q.principalLocally_ofLocalizationFiniteSpan

/-- Principal localization closure is idempotent on isomorphism-closed ring properties. -/
@[simp]
theorem principalLocally_idem (Q : ObjectProperty CommRingCat.{u})
    [Q.IsClosedUnderIsomorphisms] :
    Q.principalLocally.principalLocally = Q.principalLocally := by
  refine le_antisymm ?_ (le_principalLocally Q.principalLocally)
  intro R ⟨s, hs, hf⟩
  exact Q.principalLocally_ofLocalizationSpan s hs fun f ↦ hf f.val f.property

/-- An affine-local ring property is fixed by `principalLocally`. -/
@[simp]
theorem principalLocally_eq_self (Q : ObjectProperty CommRingCat.{u}) [Q.IsAffineLocal] :
    Q.principalLocally = Q := by
  refine le_antisymm ?_ (le_principalLocally Q)
  intro R ⟨s, hs, hf⟩
  exact IsAffineLocal.of_span_eq_top hs fun f ↦ hf f.val f.property

/-- Universal property of `principalLocally` as a left-adjoint closure operator into affine-local
ring properties: for isomorphism-closed `Q` and affine-local `Q'`, `Q.principalLocally ≤ Q'` if and
only if `Q ≤ Q'`. -/
theorem principalLocally_le_iff {Q Q' : ObjectProperty CommRingCat.{u}}
    [Q.IsClosedUnderIsomorphisms] [Q'.IsAffineLocal] :
    Q.principalLocally ≤ Q' ↔ Q ≤ Q' :=
  ⟨fun h ↦ (le_principalLocally Q).trans h,
   fun h ↦ (principalLocally_eq_self Q') ▸ principalLocally_mono h⟩

/-- An isomorphism-closed ring property preserved by principal localizations is affine-local if and
only if it coincides with its principal localization closure. -/
theorem isAffineLocal_iff_principalLocally_eq_self {Q : ObjectProperty CommRingCat.{u}}
    [Q.IsClosedUnderIsomorphisms] (hQ : Q.LocalizationAwayPreserves) :
    Q.IsAffineLocal ↔ Q.principalLocally = Q :=
  ⟨fun _ ↦ principalLocally_eq_self Q,
   fun h ↦ h ▸ Q.principalLocally_isAffineLocal hQ⟩

/-- An arbitrary ring property `Q` is affine-local if and only if it is closed under ring
isomorphisms, preserved by principal localizations, and equal to its principal localization
closure `Q.principalLocally`. -/
theorem isAffineLocal_iff_and_principalLocally_eq_self {Q : ObjectProperty CommRingCat.{u}} :
    Q.IsAffineLocal ↔
      Q.IsClosedUnderIsomorphisms ∧ Q.LocalizationAwayPreserves ∧ Q.principalLocally = Q :=
  ⟨fun h ↦ ⟨h.toIsClosedUnderIsomorphisms, h.away_preserves, @principalLocally_eq_self Q h⟩,
   fun ⟨h₁, h₂, h₃⟩ ↦ (@isAffineLocal_iff_principalLocally_eq_self Q h₁ h₂).mpr h₃⟩

end PrincipalLocally

section Counterexamples

/-- The object property on `CommRingCat.{u}` asserting that a commutative ring has no nonzero zero
divisors (`NoZeroDivisors R`). -/
def noZeroDivisorsProp : ObjectProperty CommRingCat.{u} :=
  fun R ↦ NoZeroDivisors R

/-- Definitional unfolding of `CategoryTheory.ObjectProperty.noZeroDivisorsProp`. -/
lemma noZeroDivisorsProp_def :
    noZeroDivisorsProp.{u} = fun (R : CommRingCat.{u}) ↦ NoZeroDivisors R :=
  rfl

/-- Evaluation of `noZeroDivisorsProp` at a commutative ring `R`. -/
@[simp, grind =]
theorem noZeroDivisorsProp_apply (R : CommRingCat.{u}) :
    noZeroDivisorsProp R ↔ NoZeroDivisors R :=
  Iff.rfl

/-- Having no zero divisors is invariant under ring isomorphisms. -/
instance instIsClosedUnderIsomorphismsNoZeroDivisorsProp :
    noZeroDivisorsProp.{u}.IsClosedUnderIsomorphisms where
  of_iso {_ _} e hR :=
    have : NoZeroDivisors _ := hR
    e.commRingCatIsoToRingEquiv.symm.noZeroDivisors

/-- `noZeroDivisorsProp` is preserved by arbitrary localizations. -/
theorem noZeroDivisorsProp_localizationPreserves :
    noZeroDivisorsProp.{u}.LocalizationPreserves :=
  fun R M _ _ _ _ hR ↦
    have : NoZeroDivisors R := hR
    IsLocalization.noZeroDivisors M

/-- `noZeroDivisorsProp` is preserved by principal localizations. -/
theorem noZeroDivisorsProp_localizationAwayPreserves :
    noZeroDivisorsProp.{u}.LocalizationAwayPreserves :=
  noZeroDivisorsProp_localizationPreserves.localizationAwayPreserves

/-- Positive `[Nontrivial]` witness: `ℤ` satisfies `noZeroDivisorsProp`. -/
theorem noZeroDivisorsProp_int : noZeroDivisorsProp (.of ℤ) :=
  inferInstanceAs (NoZeroDivisors ℤ)

/-- Negative `[Nontrivial]` witness: `ℚ × ℚ` fails `noZeroDivisorsProp` since
`(1, 0) * (0, 1) = 0`. -/
theorem not_noZeroDivisorsProp_rat_prod_rat : ¬ noZeroDivisorsProp (.of (ℚ × ℚ)) := by
  rw [noZeroDivisorsProp_apply]
  intro h
  have hmul : ((1 : ℚ), (0 : ℚ)) * ((0 : ℚ), (1 : ℚ)) = 0 := by ext <;> simp
  have : NoZeroDivisors (ℚ × ℚ) := h
  rcases eq_zero_or_eq_zero_of_mul_eq_zero hmul with h1 | h2
  · exact one_ne_zero (congr_arg _root_.Prod.fst h1)
  · exact one_ne_zero (congr_arg _root_.Prod.snd h2)

/-- `ℚ × ℚ` satisfies `noZeroDivisorsProp.principalLocally` via the orthogonal idempotent cover
`{(1, 0), (0, 1)}`, whose principal localizations are both isomorphic to `ℚ`. -/
theorem principalLocally_noZeroDivisorsProp_rat_prod_rat :
    noZeroDivisorsProp.principalLocally (.of (ℚ × ℚ)) := by
  rw [noZeroDivisorsProp.principalLocally_iff_exists_isLocalization (.of (ℚ × ℚ))]
  let s : Bool → ℚ × ℚ := fun b ↦ cond b (1, 0) (0, 1)
  let S : Bool → Type := fun _ ↦ ℚ
  let instAlg : ∀ b : Bool, Algebra (ℚ × ℚ) (S b) :=
    fun b ↦ Bool.rec (RingHom.snd ℚ ℚ).toAlgebra (RingHom.fst ℚ ℚ).toAlgebra b
  have instLoc : ∀ b : Bool, @IsLocalization.Away (ℚ × ℚ) _ (s b) (S b) _ (instAlg b) := by
    intro b
    cases b
    · exact @IsLocalization.away_snd ℚ ℚ _ _
    · exact @IsLocalization.away_fst ℚ ℚ _ _
  have hspan : Ideal.span (Set.range s) = ⊤ := by
    rw [Ideal.eq_top_iff_one]
    have h1 : ((1 : ℚ), (1 : ℚ)) = s true + s false := by ext <;> simp [s]
    change ((1 : ℚ), (1 : ℚ)) ∈ Ideal.span (Set.range s)
    rw [h1]
    exact Ideal.add_mem _ (Ideal.subset_span ⟨true, rfl⟩) (Ideal.subset_span ⟨false, rfl⟩)
  exact ⟨Bool, s, hspan, S, inferInstance, instAlg, instLoc,
    fun _ ↦ inferInstanceAs (NoZeroDivisors ℚ)⟩

/-- `noZeroDivisorsProp` on `CommRingCat.{0}` fails descent along finite subsets spanning the unit
ideal. -/
theorem not_ofLocalizationFiniteSpan_noZeroDivisorsProp :
    ¬ noZeroDivisorsProp.{0}.OfLocalizationFiniteSpan := by
  intro hspan
  obtain ⟨s, hs, hf⟩ :=
    (principalLocally_iff_finite noZeroDivisorsProp (.of (ℚ × ℚ))).mp
      principalLocally_noZeroDivisorsProp_rat_prod_rat
  exact not_noZeroDivisorsProp_rat_prod_rat (hspan s hs fun f ↦ hf f.val f.property)

/-- `noZeroDivisorsProp` on `CommRingCat.{0}` is not affine-local. -/
theorem not_isAffineLocal_noZeroDivisorsProp :
    ¬ noZeroDivisorsProp.{0}.IsAffineLocal :=
  fun h ↦ not_ofLocalizationFiniteSpan_noZeroDivisorsProp h.of_localization_finite_span

/-- Strict inclusion `noZeroDivisorsProp.{0} < noZeroDivisorsProp.{0}.principalLocally`, witnessed
on `ℚ × ℚ`. -/
theorem noZeroDivisorsProp_lt_principalLocally :
    noZeroDivisorsProp.{0} < noZeroDivisorsProp.{0}.principalLocally :=
  lt_of_le_of_ne (le_principalLocally noZeroDivisorsProp.{0}) fun heq ↦
    not_noZeroDivisorsProp_rat_prod_rat
      (heq ▸ principalLocally_noZeroDivisorsProp_rat_prod_rat)

/-- The object property on `CommRingCat.{u}` asserting that a commutative ring is not a field
(`¬ IsField R`). -/
def notIsFieldProp : ObjectProperty CommRingCat.{u} :=
  fun R ↦ ¬ IsField R

/-- Definitional unfolding of `CategoryTheory.ObjectProperty.notIsFieldProp`. -/
lemma notIsFieldProp_def :
    notIsFieldProp.{u} = fun (R : CommRingCat.{u}) ↦ ¬ IsField R :=
  rfl

/-- Evaluation of `notIsFieldProp` at a commutative ring `R`. -/
@[simp, grind =]
theorem notIsFieldProp_apply (R : CommRingCat.{u}) :
    notIsFieldProp R ↔ ¬ IsField R :=
  Iff.rfl

/-- Not being a field is invariant under ring isomorphisms. -/
instance instIsClosedUnderIsomorphismsNotIsFieldProp :
    notIsFieldProp.{u}.IsClosedUnderIsomorphisms where
  of_iso {_ _} e hR hS := hR (e.commRingCatIsoToRingEquiv.toMulEquiv.isField hS)

/-- `notIsFieldProp` descends along finite subsets spanning the unit ideal: in a field, any spanning
set of `⊤` contains a nonzero unit `f`, for which `R ≃+* Localization.Away f` is still a field. -/
theorem notIsFieldProp_ofLocalizationFiniteSpan :
    notIsFieldProp.{u}.OfLocalizationFiniteSpan := by
  intro R s hs hf hField
  let : Field R := hField.toField
  have hnot0 : ¬ (s : Set R) ⊆ {(0 : R)} := by
    intro hsub
    have hbot : Ideal.span (s : Set R) ≤ ⊥ :=
      Ideal.span_le.mpr (hsub.trans (by simp))
    exact top_ne_bot (eq_bot_iff.mpr (hs ▸ hbot))
  obtain ⟨f, hfs, hf0⟩ := Set.not_subset.mp hnot0
  have hfu : IsUnit f := isUnit_iff_ne_zero.mpr (Set.mem_singleton_iff.not.mp hf0)
  let e : R ≃+* Localization.Away f :=
    (IsLocalization.atUnits R (Submonoid.powers f)
      (Submonoid.powers_le.mpr hfu)).toRingEquiv
  exact hf ⟨f, hfs⟩ (e.symm.toMulEquiv.isField hField)

/-- `notIsFieldProp` descends along arbitrary subsets spanning the unit ideal. -/
theorem notIsFieldProp_ofLocalizationSpan :
    notIsFieldProp.{u}.OfLocalizationSpan :=
  (ofLocalizationSpan_iff_finite _).mpr notIsFieldProp_ofLocalizationFiniteSpan

/-- The principal ideal `(2)` in `ℤ` is prime. -/
scoped instance instIsPrimeSpanTwoInt : (Ideal.span {(2 : ℤ)}).IsPrime :=
  Ideal.isPrime_span_singleton_of_prime Int.prime_two

/-- The localization `ℤ_{(2)} = Localization.AtPrime (Ideal.span {(2 : ℤ)})` is nontrivial. -/
theorem nontrivial_atPrime_span_two_int :
    Nontrivial (Localization.AtPrime (Ideal.span {(2 : ℤ)})) :=
  inferInstance

/-- Positive `[Nontrivial]` witness: `ℤ_{(2)}` satisfies `notIsFieldProp` since `2` lies in its
maximal ideal and is nonzero. -/
theorem notIsFieldProp_atPrime_span_two_int :
    notIsFieldProp (.of (Localization.AtPrime (Ideal.span {(2 : ℤ)}))) := by
  rw [notIsFieldProp_apply]
  intro hF
  let R := Localization.AtPrime (Ideal.span {(2 : ℤ)})
  let : Field R := hF.toField
  have hmem : algebraMap ℤ R 2 ∈ IsLocalRing.maximalIdeal R :=
    (IsLocalization.AtPrime.to_map_mem_maximal_iff R (Ideal.span {(2 : ℤ)}) 2).mpr
      (Ideal.subset_span rfl)
  have hne : algebraMap ℤ R 2 ≠ 0 := by
    intro h0
    have hinj := IsLocalization.injective R (Ideal.span {(2 : ℤ)}).primeCompl_le_nonZeroDivisors
    exact absurd (hinj (h0.trans (map_zero _).symm)) (by decide)
  exact (IsLocalRing.maximalIdeal.isMaximal R).ne_top
    (Ideal.eq_top_of_isUnit_mem _ hmem (isUnit_iff_ne_zero.mpr hne))

/-- Negative `[Nontrivial]` witness: `ℚ` fails `notIsFieldProp`. -/
theorem not_notIsFieldProp_rat : ¬ notIsFieldProp (.of ℚ) :=
  not_not.mpr (Field.toIsField ℚ)

private lemma nat_exists_two_pow_mul_odd :
    ∀ n : ℕ, n ≠ 0 → ∃ k m : ℕ, ¬ 2 ∣ m ∧ n = 2 ^ k * m := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    by_cases h2 : 2 ∣ n
    · obtain ⟨q, rfl⟩ := h2
      have hq0 : q ≠ 0 := fun hq ↦ by simp [hq] at hn
      obtain ⟨k, m, hm, rfl⟩ := ih q (by omega) hq0
      exact ⟨k + 1, m, hm, by ring⟩
    · exact ⟨0, n, h2, by simp⟩

private lemma int_exists_two_pow_mul_odd {n : ℤ} (hn : n ≠ 0) :
    ∃ (k : ℕ) (m : ℤ), ¬ (2 : ℤ) ∣ m ∧ n = 2 ^ k * m := by
  obtain ⟨k, m, hm, heq⟩ := nat_exists_two_pow_mul_odd n.natAbs (Int.natAbs_ne_zero.mpr hn)
  rcases Int.natAbs_eq n with h | h
  · exact ⟨k, m, by exact_mod_cast hm, by rw [h, heq]; push_cast; rfl⟩
  · exact ⟨k, -m, by rw [dvd_neg]; exact_mod_cast hm, by rw [h, heq]; push_cast; ring⟩

/-- Localizing `ℤ_{(2)}` away from the uniformizer `2` inverts every nonzero integer `2^k * m`
(`2 ∤ m`) and therefore produces a fraction ring of `ℤ`, hence a field. -/
theorem isField_away_two_atPrime_span_two_int :
    IsField (Localization.Away (algebraMap ℤ (Localization.AtPrime (Ideal.span {(2 : ℤ)})) 2)) := by
  let P : Ideal ℤ := Ideal.span {(2 : ℤ)}
  let R := Localization.AtPrime P
  let T := Localization.Away (algebraMap ℤ R 2)
  have hsub : IsLocalization.localizationLocalizationSubmodule P.primeCompl
      (Submonoid.powers (algebraMap ℤ R 2)) = nonZeroDivisors ℤ := by
    ext x
    rw [IsLocalization.mem_localizationLocalizationSubmodule, mem_nonZeroDivisors_iff_ne_zero]
    constructor
    · rintro ⟨⟨y, k, hy⟩, ⟨z, hz⟩, heq⟩ hx0
      have hy' : y = (algebraMap ℤ R 2) ^ k := hy.symm
      have heq' : algebraMap ℤ R x = algebraMap ℤ R (2 ^ k * z) := by
        calc algebraMap ℤ R x = y * algebraMap ℤ R z := heq
        _ = (algebraMap ℤ R 2) ^ k * algebraMap ℤ R z := by rw [hy']
        _ = algebraMap ℤ R (2 ^ k * z) := by simp [map_mul, map_pow]
      rw [hx0, map_zero] at heq'
      have hinj : Function.Injective (algebraMap ℤ R) :=
        IsLocalization.injective R P.primeCompl_le_nonZeroDivisors
      have h0 : (2 : ℤ) ^ k * z = 0 := hinj (heq'.symm.trans (map_zero _).symm)
      rcases mul_eq_zero.mp h0 with h20 | hz0
      · exact absurd h20 (by positivity)
      · exact hz (hz0 ▸ P.zero_mem)
    · intro hx0
      obtain ⟨k, m, hm, rfl⟩ := int_exists_two_pow_mul_odd hx0
      have hmP : m ∈ P.primeCompl := by
        change m ∉ Ideal.span {(2 : ℤ)}
        rwa [Ideal.mem_span_singleton]
      refine ⟨⟨(algebraMap ℤ R 2) ^ k, k, rfl⟩, ⟨m, hmP⟩, ?_⟩
      simp [map_mul, map_pow]
  have hloc : IsLocalization (nonZeroDivisors ℤ) T := by
    rw [← hsub]
    exact IsLocalization.localization_localization_isLocalization P.primeCompl
      (Submonoid.powers (algebraMap ℤ R 2)) T
  let : Field T := IsFractionRing.toField ℤ
  exact Field.toIsField T

/-- `notIsFieldProp` on `CommRingCat.{0}` is not preserved by principal localizations. -/
theorem not_localizationAwayPreserves_notIsFieldProp :
    ¬ notIsFieldProp.{0}.LocalizationAwayPreserves := by
  intro hpres
  let R := Localization.AtPrime (Ideal.span {(2 : ℤ)})
  let f : R := algebraMap ℤ R 2
  have hT : notIsFieldProp (.of (Localization.Away f)) :=
    @hpres (.of R) f (Localization.Away f) _ _ _ notIsFieldProp_atPrime_span_two_int
  exact hT isField_away_two_atPrime_span_two_int

/-- `notIsFieldProp` on `CommRingCat.{0}` is not affine-local. -/
theorem not_isAffineLocal_notIsFieldProp :
    ¬ notIsFieldProp.{0}.IsAffineLocal :=
  fun h ↦ not_localizationAwayPreserves_notIsFieldProp h.away_preserves

end Counterexamples

end CategoryTheory.ObjectProperty
