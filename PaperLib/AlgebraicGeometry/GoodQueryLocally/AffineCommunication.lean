module

public import PaperLib.AlgebraicGeometry.GoodQueryLocally.RingLocality
public import PaperLib.AlgebraicGeometry.GoodQueryLocally.ZariskiLocal

/-!
# The Affine Communication Equivalence for Scheme Object Properties

This module establishes Grothendieck's affine communication equivalence between affine-local
object properties of commutative rings (`CategoryTheory.ObjectProperty.IsAffineLocal`) and
Zariski-local object properties of schemes (`AlgebraicGeometry.IsZariskiLocal`):

- **Affine-open lifting (`AlgebraicGeometry.affineOpensLocally`)**: sends a ring property
  `Q : ObjectProperty CommRingCat.{u}` to the scheme property asserting `Q Γ(X, U)` on every
  affine open subscheme `U : X.affineOpens`. When `Q` is closed under ring isomorphisms,
  `affineOpensLocally Q` respects open immersions and scheme isomorphisms; when `Q` is
  affine-local, `affineOpensLocally Q` is Zariski-local and can be checked on any family of affine
  opens covering `X`, on any affine open cover `𝒰`, stalk-locally via affine open neighborhoods,
  on global sections `Γ(X, ⊤)` when `X` is affine, or directly as `Q R` on `Spec R`.
- **Spectrum restriction (`AlgebraicGeometry.specRingProperty`)**: sends a scheme property
  `P : ObjectProperty Scheme.{u}` to `fun R ↦ P (Spec R)`. When `P` is Zariski-local,
  `specRingProperty P` is affine-local, and `affineOpensLocally` and `specRingProperty` are
  mutually inverse (`AlgebraicGeometry.affineOpensLocally_specRingProperty`,
  `AlgebraicGeometry.specRingProperty_affineOpensLocally`).
- **Order isomorphism (`AlgebraicGeometry.affineLocalOrderIsoZariskiLocal`)**: packages
  `affineOpensLocally` and `specRingProperty` into an explicit `OrderIso` between the poset of
  affine-local commutative-ring properties and the poset of Zariski-local scheme properties, both
  of which are `[Nontrivial]` at every universe level `u`.
- **Object-level affine property class (`AlgebraicGeometry.HasAffineObjectProperty`)**: the
  object-property counterpart of Mathlib's `AlgebraicGeometry.HasAffineProperty`, associating a
  Zariski-local scheme property `P` with its canonical `outParam` affine-local ring property `Q`
  and providing the full suite of `Spec`, affine-scheme, affine-open-cover, and Boolean (`⊤`, `⊓`)
  transfer lemmas.

## Main declarations

- `AlgebraicGeometry.affineOpensLocally`: lifts `Q : ObjectProperty CommRingCat.{u}` to the scheme
  property `∀ U : X.affineOpens, Q Γ(X, U)`.
- `AlgebraicGeometry.affineOpensLocally_of_iSup_eq_top`,
  `AlgebraicGeometry.affineOpensLocally_iff_of_iSup_eq_top`,
  `AlgebraicGeometry.affineOpensLocally_iff_of_affine_openCover`,
  `AlgebraicGeometry.affineOpensLocally_iff_forall_exists_affineOpens`,
  `AlgebraicGeometry.affineOpensLocally_iff_of_isAffine`,
  `AlgebraicGeometry.affineOpensLocally_spec_iff`: affine communication characterizations for
  affine-local ring properties.
- `AlgebraicGeometry.instIsZariskiLocalAffineOpensLocally`: `affineOpensLocally Q` is Zariski-local
  whenever `Q` is affine-local.
- `AlgebraicGeometry.specRingProperty`: restricts `P : ObjectProperty Scheme.{u}` to `CommRingCat`
  via `fun R ↦ P (Spec R)`, with `AlgebraicGeometry.instIsAffineLocalSpecRingProperty`,
  `AlgebraicGeometry.affineOpensLocally_specRingProperty`, and
  `AlgebraicGeometry.specRingProperty_affineOpensLocally`.
- `AlgebraicGeometry.affineLocalOrderIsoZariskiLocal`: the order isomorphism
  `{Q : ObjectProperty CommRingCat.{u} // Q.IsAffineLocal} ≃o
   {P : ObjectProperty Scheme.{u} // IsZariskiLocal P}`.
- `AlgebraicGeometry.HasAffineObjectProperty`: typeclass recording that `Q` is affine-local and
  `P = affineOpensLocally Q`, together with `HasAffineObjectProperty.iff`,
  `HasAffineObjectProperty.iff_of_isAffineLocal`, `HasAffineObjectProperty.spec_iff`,
  `HasAffineObjectProperty.iff_of_isAffine`, `HasAffineObjectProperty.iff_of_iSup_eq_top`,
  `HasAffineObjectProperty.iff_of_affine_openCover`, and
  `HasAffineObjectProperty.iff_forall_exists_affineOpens`.
-/

@[expose] public section

universe u v

open CategoryTheory TopologicalSpace

namespace AlgebraicGeometry

/-! ### Affine-open lifting `affineOpensLocally` -/

/-- The scheme property associated to a commutative-ring property `Q`: a scheme `X` satisfies
`affineOpensLocally Q` if `Q Γ(X, U)` holds for every affine open subscheme `U` of `X`. -/
def affineOpensLocally (Q : ObjectProperty CommRingCat.{u}) : ObjectProperty Scheme.{u} :=
  fun X ↦ ∀ U : X.affineOpens, Q Γ(X, U)

/-- Definitional equality for `affineOpensLocally`. -/
lemma affineOpensLocally_def (Q : ObjectProperty CommRingCat.{u}) :
    affineOpensLocally Q = fun X : Scheme.{u} ↦ ∀ U : X.affineOpens, Q Γ(X, U) :=
  rfl

/-- Pointwise logical characterization of `affineOpensLocally Q X`. -/
@[grind =]
theorem affineOpensLocally_apply (Q : ObjectProperty CommRingCat.{u}) (X : Scheme.{u}) :
    affineOpensLocally Q X ↔ ∀ U : X.affineOpens, Q Γ(X, U) :=
  Iff.rfl

/-- `affineOpensLocally` is monotone with respect to implication of ring properties. -/
theorem affineOpensLocally_mono {Q₁ Q₂ : ObjectProperty CommRingCat.{u}} (h : Q₁ ≤ Q₂) :
    affineOpensLocally Q₁ ≤ affineOpensLocally Q₂ :=
  fun _ hX U ↦ h _ (hX U)

/-- `affineOpensLocally` preserves the top property `⊤`. -/
@[simp]
theorem affineOpensLocally_top :
    affineOpensLocally (⊤ : ObjectProperty CommRingCat.{u}) = ⊤ :=
  eq_top_iff.mpr fun _ _ _ ↦ trivial

/-- `affineOpensLocally` commutes with binary infima `⊓`. -/
@[simp]
theorem affineOpensLocally_inf (Q₁ Q₂ : ObjectProperty CommRingCat.{u}) :
    affineOpensLocally (Q₁ ⊓ Q₂) = affineOpensLocally Q₁ ⊓ affineOpensLocally Q₂ := by
  ext X
  simp only [affineOpensLocally_apply, ObjectProperty.prop_inf_iff, forall_and]

/-- If `Q` is closed under ring isomorphisms, then `affineOpensLocally Q` descends along open
immersions of schemes. -/
theorem affineOpensLocally_respectsOpenImmersion (Q : ObjectProperty CommRingCat.{u})
    [Q.IsClosedUnderIsomorphisms] : RespectsOpenImmersion (affineOpensLocally Q) :=
  fun _ _ f _ hY U ↦ Q.prop_of_iso (f.appIso U.val)
    (hY ⟨f ''ᵁ U.val, U.property.image_of_isOpenImmersion f⟩)

/-- If `Q` is closed under ring isomorphisms, then `affineOpensLocally Q` is closed under scheme
isomorphisms. -/
instance instIsClosedUnderIsomorphismsAffineOpensLocally (Q : ObjectProperty CommRingCat.{u})
    [Q.IsClosedUnderIsomorphisms] : (affineOpensLocally Q).IsClosedUnderIsomorphisms :=
  (affineOpensLocally_respectsOpenImmersion Q).isClosedUnderIsomorphisms

/-- **Affine Communication Theorem (affine-open cover form)**: if `Q` is an affine-local property
of commutative rings and `S : ι → X.affineOpens` covers `X` with `Q Γ(X, S i)` for all `i`, then
`affineOpensLocally Q X` holds on every affine open subscheme of `X`. -/
theorem affineOpensLocally_of_iSup_eq_top {Q : ObjectProperty CommRingCat.{u}}
    [Q.IsAffineLocal] {X : Scheme.{u}} {ι : Sort*} {S : ι → X.affineOpens}
    (hS : (⨆ i, (S i : X.Opens)) = ⊤) (hQ : ∀ i, Q Γ(X, S i)) :
    affineOpensLocally Q X := by
  intro U
  induction U using of_affine_open_cover S hS with
  | basicOpen U f hU =>
    have : IsLocalization.Away f Γ(X, X.basicOpen f) := U.prop.isLocalization_basicOpen f
    exact ObjectProperty.IsAffineLocal.localizationAway f Γ(X, X.basicOpen f) hU
  | openCover U s hs ih =>
    refine ObjectProperty.IsAffineLocal.of_localization_finite_span s hs fun f ↦ ?_
    have : IsLocalization.Away f.val Γ(X, X.basicOpen f.val) :=
        U.prop.isLocalization_basicOpen f.val
    let e : Γ(X, X.basicOpen f.val) ≃+* Localization.Away f.val :=
      (IsLocalization.algEquiv (Submonoid.powers f.val)
        Γ(X, X.basicOpen f.val) (Localization.Away f.val)).toRingEquiv
    exact Q.prop_of_iso e.toCommRingCatIso (ih f)
  | hU i => exact hQ i

/-- For an affine-local ring property `Q` and a family `S : ι → X.affineOpens` covering `X`,
`affineOpensLocally Q X` holds if and only if `Q Γ(X, S i)` holds for every `i`. -/
theorem affineOpensLocally_iff_of_iSup_eq_top {Q : ObjectProperty CommRingCat.{u}}
    [Q.IsAffineLocal] {X : Scheme.{u}} {ι : Sort*} {S : ι → X.affineOpens}
    (hS : (⨆ i, (S i : X.Opens)) = ⊤) :
    affineOpensLocally Q X ↔ ∀ i, Q Γ(X, S i) :=
  ⟨fun h i ↦ h (S i), affineOpensLocally_of_iSup_eq_top hS⟩

/-- For an affine-local ring property `Q` and any open cover `𝒰` of `X` by affine schemes,
`affineOpensLocally Q X` holds if and only if `Q Γ(𝒰.X i, ⊤)` holds for every `i`. -/
theorem affineOpensLocally_iff_of_affine_openCover {Q : ObjectProperty CommRingCat.{u}}
    [Q.IsAffineLocal] {X : Scheme.{u}} (𝒰 : Scheme.OpenCover.{v} X)
    [∀ i, IsAffine (𝒰.X i)] :
    affineOpensLocally Q X ↔ ∀ i, Q Γ(𝒰.X i, ⊤) := by
  let fS : 𝒰.I₀ → X.affineOpens :=
    fun i ↦ ⟨(𝒰.f i).opensRange, isAffineOpen_opensRange (𝒰.f i)⟩
  rw [affineOpensLocally_iff_of_iSup_eq_top (S := fS) 𝒰.iSup_opensRange]
  exact forall_congr' fun i ↦ Q.prop_iff_of_iso (IsOpenImmersion.ΓIsoTop (𝒰.f i)).symm

/-- Pointwise affine-neighborhood characterization: for an affine-local ring property `Q`,
`affineOpensLocally Q X` holds if and only if every point `x : X` admits an affine open
neighborhood `U : X.affineOpens` satisfying `Q Γ(X, U)`. -/
theorem affineOpensLocally_iff_forall_exists_affineOpens {Q : ObjectProperty CommRingCat.{u}}
    [Q.IsAffineLocal] {X : Scheme.{u}} :
    affineOpensLocally Q X ↔ ∀ x : X, ∃ U : X.affineOpens, x ∈ U.val ∧ Q Γ(X, U) := by
  refine ⟨fun hX x ↦ ?_, fun H ↦ ?_⟩
  · obtain ⟨i, hi⟩ := Opens.mem_iSup.mp ((iSup_affineOpens_eq_top X).ge (Set.mem_univ x))
    exact ⟨i, hi, hX i⟩
  · choose U hx hU using H
    have hcov : (⨆ x : X, (U x : X.Opens)) = ⊤ :=
      eq_top_iff.mpr fun x _ ↦ Opens.mem_iSup.mpr ⟨x, hx x⟩
    exact affineOpensLocally_of_iSup_eq_top hcov hU

/-- On an affine scheme `X`, an affine-local ring property `Q` holds on all affine opens of `X` if
and only if it holds on global sections `Γ(X, ⊤)`. -/
theorem affineOpensLocally_iff_of_isAffine {Q : ObjectProperty CommRingCat.{u}}
    [Q.IsAffineLocal] (X : Scheme.{u}) [IsAffine X] :
    affineOpensLocally Q X ↔ Q Γ(X, ⊤) := by
  let S : PUnit.{1} → X.affineOpens := fun _ ↦ ⟨⊤, isAffineOpen_top X⟩
  have hS : (⨆ i, (S i : X.Opens)) = ⊤ := iSup_const
  rw [affineOpensLocally_iff_of_iSup_eq_top hS]
  exact ⟨fun h ↦ h PUnit.unit, fun h _ ↦ h⟩

/-- On `Spec R`, `affineOpensLocally Q (Spec R)` is equivalent to `Q R` whenever `Q` is
affine-local. -/
@[simp]
theorem affineOpensLocally_spec_iff {Q : ObjectProperty CommRingCat.{u}}
    [Q.IsAffineLocal] (R : CommRingCat.{u}) :
    affineOpensLocally Q (Spec R) ↔ Q R :=
  (affineOpensLocally_iff_of_isAffine (Spec R)).trans (Q.prop_iff_of_iso (Scheme.ΓSpecIso R))

/-- If `Q` is an affine-local property of commutative rings, then `affineOpensLocally Q` is a
Zariski-local property of schemes. -/
instance instIsZariskiLocalAffineOpensLocally (Q : ObjectProperty CommRingCat.{u})
    [Q.IsAffineLocal] : IsZariskiLocal (affineOpensLocally Q) :=
  IsZariskiLocal.mk_of_openCover (affineOpensLocally_respectsOpenImmersion Q) fun 𝒰 H ↦ by
    refine affineOpensLocally_iff_forall_exists_affineOpens.mpr fun x ↦ ?_
    obtain ⟨i, y, rfl⟩ := 𝒰.exists_eq x
    obtain ⟨U, hyU, hQU⟩ := affineOpensLocally_iff_forall_exists_affineOpens.mp (H i) y
    exact ⟨⟨(𝒰.f i) ''ᵁ U.val, U.property.image_of_isOpenImmersion (𝒰.f i)⟩, ⟨y, hyU, rfl⟩,
      Q.prop_of_iso ((𝒰.f i).appIso U.val).symm hQU⟩

/-! ### Spectrum restriction `specRingProperty` and mutual inverses -/

/-- The commutative-ring property associated to a scheme property `P` by evaluating on prime
spectra: `specRingProperty P R` holds if and only if `P (Spec R)` holds. -/
def specRingProperty (P : ObjectProperty Scheme.{u}) : ObjectProperty CommRingCat.{u} :=
  fun R ↦ P (Spec R)

/-- Definitional equality for `specRingProperty`. -/
lemma specRingProperty_def (P : ObjectProperty Scheme.{u}) :
    specRingProperty P = fun R : CommRingCat.{u} ↦ P (Spec R) :=
  rfl

/-- Pointwise logical characterization of `specRingProperty P R`. -/
@[grind =]
theorem specRingProperty_apply (P : ObjectProperty Scheme.{u}) (R : CommRingCat.{u}) :
    specRingProperty P R ↔ P (Spec R) :=
  Iff.rfl

/-- `specRingProperty` is monotone with respect to implication of scheme properties. -/
theorem specRingProperty_mono {P₁ P₂ : ObjectProperty Scheme.{u}} (h : P₁ ≤ P₂) :
    specRingProperty P₁ ≤ specRingProperty P₂ :=
  fun R hR ↦ h (Spec R) hR

/-- `specRingProperty` preserves the top property `⊤`. -/
@[simp]
theorem specRingProperty_top :
    specRingProperty (⊤ : ObjectProperty Scheme.{u}) = ⊤ :=
  eq_top_iff.mpr fun _ _ ↦ trivial

/-- `specRingProperty` commutes with binary infima `⊓`. -/
@[simp]
theorem specRingProperty_inf (P₁ P₂ : ObjectProperty Scheme.{u}) :
    specRingProperty (P₁ ⊓ P₂) = specRingProperty P₁ ⊓ specRingProperty P₂ :=
  rfl

/-- If `P` is closed under scheme isomorphisms, then `specRingProperty P` is closed under ring
isomorphisms. -/
instance instIsClosedUnderIsomorphismsSpecRingProperty (P : ObjectProperty Scheme.{u})
    [P.IsClosedUnderIsomorphisms] : (specRingProperty P).IsClosedUnderIsomorphisms where
  of_iso e hR := P.prop_of_iso (Scheme.Spec.mapIso e.op).symm hR

/-- If `P` is a Zariski-local property of schemes, then `specRingProperty P` is an affine-local
property of commutative rings. -/
instance instIsAffineLocalSpecRingProperty (P : ObjectProperty Scheme.{u}) [IsZariskiLocal P] :
    (specRingProperty P).IsAffineLocal := by
  refine ObjectProperty.IsAffineLocal.mk' (fun {R} f hR ↦ ?_) (fun R s hs hf ↦ ?_)
  · exact IsZariskiLocal.of_isOpenImmersion
      (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away f)))) hR
  · have hcov : (⨆ f : s, PrimeSpectrum.basicOpen f.val) = (⊤ : (Spec R).Opens) :=
      PrimeSpectrum.iSup_basicOpen_eq_top_iff.mpr (by simpa using hs)
    exact IsZariskiLocal.of_iSup_eq_top hcov fun f ↦
      P.prop_of_iso (basicOpenIsoSpecAway f.val).symm (hf f)

/-- Every Zariski-local scheme property `P` is recovered as `affineOpensLocally` of its spectrum
ring property `specRingProperty P`. -/
@[simp]
theorem affineOpensLocally_specRingProperty (P : ObjectProperty Scheme.{u}) [IsZariskiLocal P] :
    affineOpensLocally (specRingProperty P) = P := by
  ext X
  rw [affineOpensLocally_iff_of_iSup_eq_top (iSup_affineOpens_eq_top X),
    IsZariskiLocal.iff_of_iSup_eq_top (P := P) (iSup_affineOpens_eq_top X)]
  exact forall_congr' fun U ↦ (P.prop_iff_of_iso U.property.isoSpec).symm

/-- Every affine-local ring property `Q` is recovered as `specRingProperty` of its affine-open
lifting `affineOpensLocally Q`. -/
@[simp]
theorem specRingProperty_affineOpensLocally (Q : ObjectProperty CommRingCat.{u})
    [Q.IsAffineLocal] : specRingProperty (affineOpensLocally Q) = Q := by
  ext R
  exact affineOpensLocally_spec_iff R

/-! ### Order isomorphism between affine-local and Zariski-local properties -/

/-- The order isomorphism between the poset of affine-local properties of commutative rings and the
poset of Zariski-local properties of schemes, given forward by `affineOpensLocally` and backward by
`specRingProperty`. -/
def affineLocalOrderIsoZariskiLocal :
    {Q : ObjectProperty CommRingCat.{u} // Q.IsAffineLocal} ≃o
      {P : ObjectProperty Scheme.{u} // IsZariskiLocal P} where
  toFun Q := ⟨affineOpensLocally Q.val,
    have := Q.property
    inferInstance⟩
  invFun P := ⟨specRingProperty P.val,
    have := P.property
    inferInstance⟩
  left_inv Q := by
    ext1
    have := Q.property
    exact specRingProperty_affineOpensLocally Q.val
  right_inv P := by
    ext1
    have := P.property
    exact affineOpensLocally_specRingProperty P.val
  map_rel_iff' {Q₁ Q₂} := by
    have := Q₁.property
    have := Q₂.property
    refine ⟨fun h R hR ↦ ?_, fun h ↦ affineOpensLocally_mono h⟩
    exact (affineOpensLocally_spec_iff R).mp (h (Spec R) ((affineOpensLocally_spec_iff R).mpr hR))

/-- Coercion of `affineLocalOrderIsoZariskiLocal` evaluates to `affineOpensLocally`. -/
@[simp]
theorem coe_affineLocalOrderIsoZariskiLocal_apply
    (Q : {Q : ObjectProperty CommRingCat.{u} // Q.IsAffineLocal}) :
    (affineLocalOrderIsoZariskiLocal Q).val = affineOpensLocally Q.val :=
  rfl

/-- Coercion of `affineLocalOrderIsoZariskiLocal.symm` evaluates to `specRingProperty`. -/
@[simp]
theorem coe_affineLocalOrderIsoZariskiLocal_symm_apply
    (P : {P : ObjectProperty Scheme.{u} // IsZariskiLocal P}) :
    (affineLocalOrderIsoZariskiLocal.symm P).val = specRingProperty P.val :=
  rfl

/-! ### `HasAffineObjectProperty` typeclass and API -/

/-- `HasAffineObjectProperty P Q` records that the scheme property `P` is Zariski-local and
associated to the affine-local commutative-ring property `Q` via `P = affineOpensLocally Q`. This
is the object-property counterpart of `AlgebraicGeometry.HasAffineProperty`. -/
class HasAffineObjectProperty (P : ObjectProperty Scheme.{u})
    (Q : outParam (ObjectProperty CommRingCat.{u})) : Prop where
  /-- The associated commutative-ring property `Q` is affine-local. -/
  isAffineLocal_ringProperty : Q.IsAffineLocal
  /-- `P` coincides with `affineOpensLocally Q`. -/
  eq_affineOpensLocally' : P = affineOpensLocally Q

namespace HasAffineObjectProperty

/-- For any affine-local ring property `Q`, `affineOpensLocally Q` canonically has affine object
property `Q`. -/
instance instAffineOpensLocally (Q : ObjectProperty CommRingCat.{u}) [Q.IsAffineLocal] :
    HasAffineObjectProperty (affineOpensLocally Q) Q :=
  ⟨inferInstance, rfl⟩

/-- If `P` has affine object property `Q`, then `P = affineOpensLocally Q`. -/
theorem eq_affineOpensLocally (P : ObjectProperty Scheme.{u}) {Q}
    [HasAffineObjectProperty P Q] : P = affineOpensLocally Q :=
  eq_affineOpensLocally'

/-- Transport `HasAffineObjectProperty` along equalities of scheme and ring properties. -/
theorem copy {P P' : ObjectProperty Scheme.{u}} {Q Q' : ObjectProperty CommRingCat.{u}}
    [HasAffineObjectProperty P Q] (e : P = P') (e' : Q = Q') :
    HasAffineObjectProperty P' Q' where
  isAffineLocal_ringProperty := e' ▸ isAffineLocal_ringProperty (P := P)
  eq_affineOpensLocally' := e' ▸ e.symm ▸ eq_affineOpensLocally P

/-- Every scheme property `P` admitting an affine object property is Zariski-local. -/
instance (priority := 900) isZariskiLocal (P : ObjectProperty Scheme.{u}) {Q}
    [HasAffineObjectProperty P Q] : IsZariskiLocal P := by
  have := isAffineLocal_ringProperty (P := P)
  rw [eq_affineOpensLocally P]
  infer_instance

/-- Every Zariski-local scheme property `P` has `specRingProperty P` as an affine object property.
Not registered as a global instance because concrete properties often carry simpler algebraic
descriptions of `Q`. -/
theorem of_isZariskiLocal (P : ObjectProperty Scheme.{u}) [IsZariskiLocal P] :
    HasAffineObjectProperty P (specRingProperty P) where
  isAffineLocal_ringProperty := inferInstance
  eq_affineOpensLocally' := (affineOpensLocally_specRingProperty P).symm

/-- `HasAffineObjectProperty P Q` holds if and only if `P` is Zariski-local and
`Q = specRingProperty P`. -/
protected theorem iff {P : ObjectProperty Scheme.{u}} {Q : ObjectProperty CommRingCat.{u}} :
    HasAffineObjectProperty P Q ↔ IsZariskiLocal P ∧ Q = specRingProperty P := by
  refine ⟨fun h ↦ ?_, fun ⟨_, hQ⟩ ↦ hQ ▸ of_isZariskiLocal P⟩
  have := h.isAffineLocal_ringProperty
  refine ⟨isZariskiLocal P, ?_⟩
  rw [eq_affineOpensLocally P, specRingProperty_affineOpensLocally]

/-- If `P` has affine object property `Q`, then `P (Spec R)` is equivalent to `Q R`. -/
theorem spec_iff (P : ObjectProperty Scheme.{u}) {Q} [HasAffineObjectProperty P Q]
    (R : CommRingCat.{u}) : P (Spec R) ↔ Q R := by
  have := isAffineLocal_ringProperty (P := P)
  rw [eq_affineOpensLocally P, affineOpensLocally_spec_iff]

/-- When `Q` is already known to be affine-local, `HasAffineObjectProperty P Q` holds if and only
if `P` is Zariski-local and agrees with `Q` on prime spectra `Spec R`. -/
theorem iff_of_isAffineLocal {P : ObjectProperty Scheme.{u}}
    {Q : ObjectProperty CommRingCat.{u}} [Q.IsAffineLocal] :
    HasAffineObjectProperty P Q ↔ IsZariskiLocal P ∧ ∀ R : CommRingCat.{u}, P (Spec R) ↔ Q R := by
  refine ⟨fun h ↦ ⟨isZariskiLocal P, fun R ↦ spec_iff P R⟩, fun ⟨_, h⟩ ↦ ⟨‹_›, ?_⟩⟩
  ext X
  rw [affineOpensLocally_iff_of_iSup_eq_top (iSup_affineOpens_eq_top X),
    IsZariskiLocal.iff_of_iSup_eq_top (P := P) (iSup_affineOpens_eq_top X)]
  exact forall_congr' fun U ↦ (P.prop_iff_of_iso U.property.isoSpec).trans (h Γ(X, U))

/-- If `P` has affine object property `Q`, then on any affine scheme `X`, `P X` is equivalent to
`Q Γ(X, ⊤)`. -/
theorem iff_of_isAffine (P : ObjectProperty Scheme.{u}) {Q} [HasAffineObjectProperty P Q]
    (X : Scheme.{u}) [IsAffine X] : P X ↔ Q Γ(X, ⊤) := by
  have := isAffineLocal_ringProperty (P := P)
  rw [eq_affineOpensLocally P, affineOpensLocally_iff_of_isAffine]

/-- If `P` has affine object property `Q`, then `P X` holds if and only if `Q Γ(X, U)` holds for
every affine open subscheme `U` of `X`. -/
theorem iff_forall_affineOpens (P : ObjectProperty Scheme.{u}) {Q}
    [HasAffineObjectProperty P Q] (X : Scheme.{u}) :
    P X ↔ ∀ U : X.affineOpens, Q Γ(X, U) := by
  rw [eq_affineOpensLocally P, affineOpensLocally_apply]

/-- If `P` has affine object property `Q` and `S : ι → X.affineOpens` covers `X`, then `P X` holds
if and only if `Q Γ(X, S i)` holds for all `i`. -/
theorem iff_of_iSup_eq_top (P : ObjectProperty Scheme.{u}) {Q} [HasAffineObjectProperty P Q]
    {X : Scheme.{u}} {ι : Sort*} {S : ι → X.affineOpens}
    (hS : (⨆ i, (S i : X.Opens)) = ⊤) :
    P X ↔ ∀ i, Q Γ(X, S i) := by
  have := isAffineLocal_ringProperty (P := P)
  rw [eq_affineOpensLocally P, affineOpensLocally_iff_of_iSup_eq_top hS]

/-- If `P` has affine object property `Q` and `𝒰` is an open cover of `X` by affine schemes, then
`P X` holds if and only if `Q Γ(𝒰.X i, ⊤)` holds for all `i`. -/
theorem iff_of_affine_openCover (P : ObjectProperty Scheme.{u}) {Q}
    [HasAffineObjectProperty P Q] {X : Scheme.{u}} (𝒰 : Scheme.OpenCover.{v} X)
    [∀ i, IsAffine (𝒰.X i)] :
    P X ↔ ∀ i, Q Γ(𝒰.X i, ⊤) := by
  have := isAffineLocal_ringProperty (P := P)
  rw [eq_affineOpensLocally P, affineOpensLocally_iff_of_affine_openCover 𝒰]

/-- If `P` has affine object property `Q`, then `P X` holds if and only if every point `x : X` has
an affine open neighborhood `U : X.affineOpens` satisfying `Q Γ(X, U)`. -/
theorem iff_forall_exists_affineOpens (P : ObjectProperty Scheme.{u}) {Q}
    [HasAffineObjectProperty P Q] {X : Scheme.{u}} :
    P X ↔ ∀ x : X, ∃ U : X.affineOpens, x ∈ U.val ∧ Q Γ(X, U) := by
  have := isAffineLocal_ringProperty (P := P)
  rw [eq_affineOpensLocally P, affineOpensLocally_iff_forall_exists_affineOpens]

/-- The trivial scheme property `⊤` has affine object property `⊤`. -/
instance instTop : HasAffineObjectProperty (⊤ : ObjectProperty Scheme.{u}) ⊤ where
  isAffineLocal_ringProperty := inferInstance
  eq_affineOpensLocally' := affineOpensLocally_top.symm

/-- Binary infima of scheme properties with affine object properties have the binary infimum of
their ring properties as affine object property. -/
instance instInf (P₁ P₂ : ObjectProperty Scheme.{u}) {Q₁ Q₂}
    [HasAffineObjectProperty P₁ Q₁] [HasAffineObjectProperty P₂ Q₂] :
    HasAffineObjectProperty (P₁ ⊓ P₂) (Q₁ ⊓ Q₂) where
  isAffineLocal_ringProperty :=
    have := isAffineLocal_ringProperty (P := P₁)
    have := isAffineLocal_ringProperty (P := P₂)
    inferInstance
  eq_affineOpensLocally' := by
    rw [eq_affineOpensLocally P₁, eq_affineOpensLocally P₂, affineOpensLocally_inf]

end HasAffineObjectProperty

/-! ### Nontriviality and non-vacuity witnesses -/

private lemma isZariskiLocal_isEmpty : IsZariskiLocal (fun X : Scheme.{u} ↦ IsEmpty X) :=
  IsZariskiLocal.mk_of_openCover
    (fun _ _ f _ _ ↦ Function.isEmpty f)
    (fun 𝒰 h ↦ ⟨fun x ↦ by
      obtain ⟨i, y, _⟩ := 𝒰.exists_eq x
      exact (h i).false y⟩)

/-- The poset `{P : ObjectProperty Scheme.{u} // IsZariskiLocal P}` is nontrivial at every universe
level `u`, witnessed by `⊤` and emptiness separated on `Spec (.of (ULift.{u} ℤ))`. -/
instance instNontrivialIsZariskiLocalSubtype :
    Nontrivial {P : ObjectProperty Scheme.{u} // IsZariskiLocal P} := by
  refine ⟨⟨⊤, inferInstance⟩, ⟨fun X ↦ IsEmpty X, isZariskiLocal_isEmpty⟩, fun h ↦ ?_⟩
  have hZ : IsEmpty (Spec (.of (ULift.{u} ℤ))) :=
    Eq.mp (congr_arg (fun S ↦ S.val (Spec (.of (ULift.{u} ℤ)))) h) trivial
  exact not_isEmpty_of_nonempty (Spec (.of (ULift.{u} ℤ))) hZ

/-- The poset `{Q : ObjectProperty CommRingCat.{u} // Q.IsAffineLocal}` is nontrivial at every
universe level `u`, transported across `affineLocalOrderIsoZariskiLocal`. -/
instance instNontrivialIsAffineLocalSubtype :
    Nontrivial {Q : ObjectProperty CommRingCat.{u} // Q.IsAffineLocal} :=
  affineLocalOrderIsoZariskiLocal.toEquiv.nontrivial

/-- Negative witness for `HasAffineObjectProperty`: the Zariski-local emptiness property on
`Scheme.{0}` does not have `⊤` as its affine object property, witnessed on the multi-point scheme
`Spec (.of ℤ)`. -/
theorem not_hasAffineObjectProperty_isEmpty_top :
    ¬ HasAffineObjectProperty (fun X : Scheme.{0} ↦ IsEmpty X) ⊤ := by
  intro h
  have hZ : IsEmpty (Spec (.of ℤ)) :=
    (HasAffineObjectProperty.spec_iff (fun X : Scheme.{0} ↦ IsEmpty X) (.of ℤ)).mpr trivial
  have : Nontrivial ↥(Spec (.of ℤ)) := nontrivial_spec_int
  exact not_isEmpty_of_nonempty ↥(Spec (.of ℤ)) hZ

/-- Positive and negative `[Nontrivial]` witness on `Spec (.of ℤ)`: `Spec (.of ℤ)` has nontrivial
underlying space, satisfies `⊤` via `HasAffineObjectProperty.instTop`, and fails the Zariski-local
emptiness property associated to `specRingProperty (fun X : Scheme.{0} ↦ IsEmpty X)`. -/
theorem hasAffineObjectProperty_spec_int_and_empty :
    Nontrivial ↥(Spec (.of ℤ)) ∧
      HasAffineObjectProperty (fun X : Scheme.{0} ↦ IsEmpty X)
        (specRingProperty (fun X : Scheme.{0} ↦ IsEmpty X)) ∧
      (⊤ : ObjectProperty Scheme.{0}) (Spec (.of ℤ)) ∧
      ¬ specRingProperty (fun X : Scheme.{0} ↦ IsEmpty X) (.of ℤ) := by
  have : IsZariskiLocal (fun X : Scheme.{0} ↦ IsEmpty X) := isZariskiLocal_isEmpty
  refine ⟨nontrivial_spec_int, HasAffineObjectProperty.of_isZariskiLocal _, trivial, ?_⟩
  rw [specRingProperty_apply]
  have : Nontrivial ↥(Spec (.of ℤ)) := nontrivial_spec_int
  exact not_isEmpty_of_nonempty ↥(Spec (.of ℤ))

end AlgebraicGeometry
