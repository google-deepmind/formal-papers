module

public import PaperLib.AlgebraicGeometry.GoodQueryLocally.RingLocality
public import PaperLib.AlgebraicGeometry.GoodQueryLocally.ZariskiLocal

/-!
# Stalkwise Locality Criterion for Commutative Rings and Schemes

This module develops prime-localization object properties of commutative rings
(`CategoryTheory.ObjectProperty.stalkwise`), stalkwise object properties of schemes
(`AlgebraicGeometry.stalkwiseObjectProperty`), and the stalkwise locality criterion connecting local
rings of structure sheaves to prime localizations of affine section rings:

- The prime-localization ring property `CategoryTheory.ObjectProperty.stalkwise`, assigning to a
  property `L : ObjectProperty CommRingCat.{u}` the property `L.stalkwise R` asserting that
  `L (.of (Localization.AtPrime p.asIdeal))` holds for every prime ideal `p : PrimeSpectrum R`,
  together with monotonicity, lattice compatibility with `⊤` and `⊓`, isomorphism invariance,
  preservation under arbitrary and principal localizations, maximal-ideal descent, and affine
  locality (`CategoryTheory.ObjectProperty.instIsAffineLocalStalkwise`).
- The stalkwise scheme property `AlgebraicGeometry.stalkwiseObjectProperty`, assigning to `L` the
  property `stalkwiseObjectProperty L X` asserting that `L (X.presheaf.stalk x)` holds for every
  point `x : X`, together with monotonicity, lattice compatibility with `⊤` and `⊓`, open-immersion
  descent (`AlgebraicGeometry.stalkwiseObjectProperty_respectsOpenImmersion`), isomorphism
  invariance, and Zariski locality (`AlgebraicGeometry.instIsZariskiLocalStalkwiseObjectProperty`).
- Agreement between `stalkwiseObjectProperty L` and `L.stalkwise` on prime spectra
  (`AlgebraicGeometry.stalkwiseObjectProperty_spec_iff`), on individual affine open subschemes
  (`AlgebraicGeometry.stalkwiseObjectProperty_iff_isAffineOpen`), and across all affine open
  subschemes `X.affineOpens` (`AlgebraicGeometry.stalkwiseObjectProperty_iff_forall_affineOpens`).
- Domain-authentic `[Nontrivial]` witnesses in `Scheme.{0}`: `Spec (.of (ZMod 4 × ZMod 4))` has a
  nontrivial underlying topological space (`AlgebraicGeometry.nontrivial_spec_zmod4_prod`), and
  for the stalkwise integral-domain property `stalkwiseObjectProperty (fun R ↦ IsDomain R)`
  (and `stalkwiseObjectProperty noZeroDivisorsProp`), the nontrivial scheme `Spec (.of ℤ)`
  satisfies it whereas `Spec (.of (ZMod 4 × ZMod 4))` fails it.

## Main declarations

- `CategoryTheory.ObjectProperty.stalkwise`: the prime-localization ring property sending `L` to
  `fun R ↦ ∀ p : PrimeSpectrum R, L (.of (Localization.AtPrime p.asIdeal))`, with
  `stalkwise_iff_ideal`, `stalkwise_localizationPreserves`, `stalkwise_localizationAwayPreserves`,
  `stalkwise_ofLocalizationMaximal`, and `instIsAffineLocalStalkwise`.
- `AlgebraicGeometry.stalkwiseObjectProperty`: the stalkwise scheme property sending `L` to
  `fun X ↦ ∀ x : X, L (X.presheaf.stalk x)`, with `stalkwiseObjectProperty_respectsOpenImmersion`
  and `instIsZariskiLocalStalkwiseObjectProperty`.
- `AlgebraicGeometry.stalkwiseObjectProperty_spec_iff`,
  `AlgebraicGeometry.stalkwiseObjectProperty_iff_isAffineOpen`,
  `AlgebraicGeometry.stalkwiseObjectProperty_iff_forall_affineOpens`: characterizations of
  stalkwise scheme properties via `L.stalkwise` on `Spec R` and on affine open subschemes.
- `AlgebraicGeometry.nontrivial_spec_zmod4_prod`,
  `AlgebraicGeometry.stalkwiseObjectProperty_isDomain_spec_int`,
  `AlgebraicGeometry.not_stalkwiseObjectProperty_isDomain_spec_zmod4_prod`: positive and negative
  `[Nontrivial]` scheme witnesses for stalkwise properties.
-/

@[expose] public section

universe u

namespace CategoryTheory.ObjectProperty

/-! ### Prime-localization ring properties -/

/-- The prime-localization ring property associated to an object property `L` on `CommRingCat.{u}`:
`L.stalkwise R` holds if `L (.of (Localization.AtPrime p.asIdeal))` holds for every prime ideal
`p : PrimeSpectrum R`. -/
def stalkwise (L : ObjectProperty CommRingCat.{u}) : ObjectProperty CommRingCat.{u} :=
  fun R ↦ ∀ p : PrimeSpectrum R, L (.of (Localization.AtPrime p.asIdeal))

/-- Definitional unfolding of `CategoryTheory.ObjectProperty.stalkwise`. -/
lemma stalkwise_def (L : ObjectProperty CommRingCat.{u}) :
    L.stalkwise = fun (R : CommRingCat.{u}) ↦
      ∀ p : PrimeSpectrum R, L (.of (Localization.AtPrime p.asIdeal)) :=
  rfl

/-- Evaluation of `L.stalkwise` at a commutative ring `R`. -/
@[grind =]
theorem stalkwise_apply (L : ObjectProperty CommRingCat.{u}) (R : CommRingCat.{u}) :
    L.stalkwise R ↔ ∀ p : PrimeSpectrum R, L (.of (Localization.AtPrime p.asIdeal)) :=
  Iff.rfl

/-- Characterization of `L.stalkwise R` quantifying directly over prime ideals `p : Ideal R`. -/
theorem stalkwise_iff_ideal (L : ObjectProperty CommRingCat.{u}) (R : CommRingCat.{u}) :
    L.stalkwise R ↔ ∀ (p : Ideal R) [p.IsPrime], L (.of (Localization.AtPrime p)) :=
  ⟨fun h p hp ↦ h ⟨p, hp⟩, fun h p ↦ @h p.asIdeal p.isPrime⟩

/-- The operator `stalkwise` is monotone with respect to pointwise implication. -/
theorem stalkwise_mono {L₁ L₂ : ObjectProperty CommRingCat.{u}} (h : L₁ ≤ L₂) :
    L₁.stalkwise ≤ L₂.stalkwise :=
  fun _ hR p ↦ h _ (hR p)

/-- The prime-localization property associated to `⊤` is `⊤`. -/
@[simp]
theorem stalkwise_top : (⊤ : ObjectProperty CommRingCat.{u}).stalkwise = ⊤ :=
  top_unique fun _ _ _ ↦ trivial

/-- `stalkwise` commutes with binary infima of ring properties. -/
@[simp]
theorem stalkwise_inf (L₁ L₂ : ObjectProperty CommRingCat.{u}) :
    (L₁ ⊓ L₂).stalkwise = L₁.stalkwise ⊓ L₂.stalkwise := by
  ext R
  exact forall_and

/-- If `L` is closed under ring isomorphisms, then so is `L.stalkwise`. -/
instance instIsClosedUnderIsomorphismsStalkwise (L : ObjectProperty CommRingCat.{u})
    [L.IsClosedUnderIsomorphisms] : L.stalkwise.IsClosedUnderIsomorphisms where
  of_iso {_ _} e hR q := by
    let er := e.commRingCatIsoToRingEquiv
    let p : PrimeSpectrum _ := ⟨q.asIdeal.comap er.toRingHom, q.isPrime.comap er.toRingHom⟩
    have hmap : p.asIdeal.primeCompl.map er.toMonoidHom = q.asIdeal.primeCompl := by
      ext x
      refine ⟨?_, fun hx ↦ ⟨er.symm x, ?_, er.apply_symm_apply x⟩⟩
      · rintro ⟨r, hr, rfl⟩ hq
        exact hr hq
      · intro hp
        have hq : er (er.symm x) ∈ q.asIdeal := hp
        rw [er.apply_symm_apply] at hq
        exact hx hq
    let eloc : Localization.AtPrime p.asIdeal ≃+* Localization.AtPrime q.asIdeal :=
      IsLocalization.ringEquivOfRingEquiv
        (Localization.AtPrime p.asIdeal) (Localization.AtPrime q.asIdeal) er hmap
    exact L.prop_of_iso eloc.toCommRingCatIso (hR p)

/-- If `L` is closed under ring isomorphisms, then `L.stalkwise` is preserved by arbitrary
localizations: for any localization `S` of `R` at a submonoid `M` and any prime `q` of `S`,
`Localization.AtPrime q.asIdeal` is canonically isomorphic to the localization of `R` at the
contracted prime `q.asIdeal.comap (algebraMap R S)`. -/
theorem stalkwise_localizationPreserves (L : ObjectProperty CommRingCat.{u})
    [L.IsClosedUnderIsomorphisms] : L.stalkwise.LocalizationPreserves := by
  rw [localizationPreserves_iff_root]
  intro R _ M S _ _ _ hR q
  let p : PrimeSpectrum R := ⟨q.asIdeal.comap (algebraMap R S), q.isPrime.comap (algebraMap R S)⟩
  have hp : p.asIdeal.IsPrime := p.isPrime
  have : IsLocalization.AtPrime (Localization.AtPrime q.asIdeal) p.asIdeal :=
    IsLocalization.isLocalization_isLocalization_atPrime_isLocalization M
      (Localization.AtPrime q.asIdeal) q.asIdeal
  let eloc : Localization.AtPrime p.asIdeal ≃+* Localization.AtPrime q.asIdeal :=
    (IsLocalization.algEquiv p.asIdeal.primeCompl
      (Localization.AtPrime p.asIdeal) (Localization.AtPrime q.asIdeal)).toRingEquiv
  exact L.prop_of_iso eloc.toCommRingCatIso (hR p)

/-- If `L` is closed under ring isomorphisms, then `L.stalkwise` is preserved by principal
localizations. -/
theorem stalkwise_localizationAwayPreserves (L : ObjectProperty CommRingCat.{u})
    [L.IsClosedUnderIsomorphisms] : L.stalkwise.LocalizationAwayPreserves :=
  (stalkwise_localizationPreserves L).localizationAwayPreserves

/-- If `L` is closed under ring isomorphisms, then `L.stalkwise` descends from localizations at
maximal ideals: every prime ideal `p` of `R` is contained in a maximal ideal `m`, and `R_p` is
isomorphic to `(R_m)_{p R_m}`. -/
theorem stalkwise_ofLocalizationMaximal (L : ObjectProperty CommRingCat.{u})
    [L.IsClosedUnderIsomorphisms] : L.stalkwise.OfLocalizationMaximal := by
  rw [ofLocalizationMaximal_iff_root]
  intro R _ hmax p
  obtain ⟨m, hm_max, hpm⟩ := p.asIdeal.exists_le_maximal p.isPrime.ne_top
  let Sm := Localization.AtPrime m
  have hdisj : Disjoint (m.primeCompl : Set R) p.asIdeal :=
    Set.disjoint_left.mpr fun _ hrm hrp ↦ hrm (hpm hrp)
  let q : Ideal Sm := Ideal.map (algebraMap R Sm) p.asIdeal
  have hq_prime : q.IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint m.primeCompl Sm p.asIdeal p.isPrime hdisj
  have hq_under : q.comap (algebraMap R Sm) = p.asIdeal :=
    IsLocalization.under_map_of_isPrime_disjoint m.primeCompl Sm p.isPrime hdisj
  have hloc : IsLocalization.AtPrime (Localization.AtPrime q) (q.comap (algebraMap R Sm)) :=
    IsLocalization.isLocalization_isLocalization_atPrime_isLocalization m.primeCompl
      (Localization.AtPrime q) q
  have hcompl : (q.comap (algebraMap R Sm)).primeCompl = p.asIdeal.primeCompl := by
    ext x
    change x ∉ q.comap (algebraMap R Sm) ↔ x ∉ p.asIdeal
    rw [hq_under]
  have : IsLocalization p.asIdeal.primeCompl (Localization.AtPrime q) := by
    rwa [← hcompl]
  let eloc : Localization.AtPrime q ≃+* Localization.AtPrime p.asIdeal :=
    (IsLocalization.algEquiv p.asIdeal.primeCompl
      (Localization.AtPrime q) (Localization.AtPrime p.asIdeal)).toRingEquiv
  exact L.prop_of_iso eloc.toCommRingCatIso (hmax m hm_max ⟨q, hq_prime⟩)

/-- For any isomorphism-closed ring property `L`, the prime-localization property `L.stalkwise` is
affine-local. -/
instance instIsAffineLocalStalkwise (L : ObjectProperty CommRingCat.{u})
    [L.IsClosedUnderIsomorphisms] : L.stalkwise.IsAffineLocal :=
  IsAffineLocal.of_localization_maximal (stalkwise_localizationPreserves L)
    (stalkwise_ofLocalizationMaximal L)

end CategoryTheory.ObjectProperty

namespace AlgebraicGeometry

open CategoryTheory

/-! ### Stalkwise object properties of schemes -/

/-- The stalkwise object property on `Scheme.{u}` associated to an object property `L` on
`CommRingCat.{u}`: `stalkwiseObjectProperty L X` holds if every stalk `X.presheaf.stalk x`
satisfies `L`. -/
def stalkwiseObjectProperty (L : ObjectProperty CommRingCat.{u}) : ObjectProperty Scheme.{u} :=
  fun X ↦ ∀ x : X, L (X.presheaf.stalk x)

/-- Definitional unfolding of `AlgebraicGeometry.stalkwiseObjectProperty`. -/
lemma stalkwiseObjectProperty_def (L : ObjectProperty CommRingCat.{u}) :
    stalkwiseObjectProperty L = fun (X : Scheme.{u}) ↦ ∀ x : X, L (X.presheaf.stalk x) :=
  rfl

/-- Evaluation of `stalkwiseObjectProperty L` at a scheme `X`. -/
@[grind =]
theorem stalkwiseObjectProperty_apply (L : ObjectProperty CommRingCat.{u}) (X : Scheme.{u}) :
    stalkwiseObjectProperty L X ↔ ∀ x : X, L (X.presheaf.stalk x) :=
  Iff.rfl

/-- `stalkwiseObjectProperty` is monotone with respect to pointwise implication of ring
properties. -/
theorem stalkwiseObjectProperty_mono {L₁ L₂ : ObjectProperty CommRingCat.{u}} (h : L₁ ≤ L₂) :
    stalkwiseObjectProperty L₁ ≤ stalkwiseObjectProperty L₂ :=
  fun _ hX x ↦ h _ (hX x)

/-- The stalkwise scheme property associated to `⊤` is `⊤`. -/
@[simp]
theorem stalkwiseObjectProperty_top :
    stalkwiseObjectProperty (⊤ : ObjectProperty CommRingCat.{u}) = ⊤ :=
  top_unique fun _ _ _ ↦ trivial

/-- `stalkwiseObjectProperty` commutes with binary infima of ring properties. -/
@[simp]
theorem stalkwiseObjectProperty_inf (L₁ L₂ : ObjectProperty CommRingCat.{u}) :
    stalkwiseObjectProperty (L₁ ⊓ L₂) =
      stalkwiseObjectProperty L₁ ⊓ stalkwiseObjectProperty L₂ := by
  ext X
  exact forall_and

/-- If `L` is closed under ring isomorphisms, then `stalkwiseObjectProperty L` respects open
immersions of schemes since open immersions induce stalk isomorphisms. -/
theorem stalkwiseObjectProperty_respectsOpenImmersion (L : ObjectProperty CommRingCat.{u})
    [L.IsClosedUnderIsomorphisms] : RespectsOpenImmersion (stalkwiseObjectProperty L) :=
  respectsOpenImmersion_iff.mpr fun _ _ f _ hY x ↦
    L.prop_of_iso (asIso (f.stalkMap x)) (hY (f x))

/-- If `L` is closed under ring isomorphisms, then `stalkwiseObjectProperty L` is closed under
isomorphisms of schemes. -/
instance instIsClosedUnderIsomorphismsStalkwiseObjectProperty
    (L : ObjectProperty CommRingCat.{u}) [L.IsClosedUnderIsomorphisms] :
    (stalkwiseObjectProperty L).IsClosedUnderIsomorphisms :=
  (stalkwiseObjectProperty_respectsOpenImmersion L).isClosedUnderIsomorphisms

/-- For any isomorphism-closed ring property `L`, `stalkwiseObjectProperty L` is a Zariski-local
object property of schemes. -/
instance instIsZariskiLocalStalkwiseObjectProperty (L : ObjectProperty CommRingCat.{u})
    [L.IsClosedUnderIsomorphisms] : IsZariskiLocal (stalkwiseObjectProperty L) :=
  IsZariskiLocal.mk_of_openCover (stalkwiseObjectProperty_respectsOpenImmersion L) fun 𝒰 H x ↦ by
    obtain ⟨y, hy⟩ := 𝒰.covers x
    rw [← hy]
    exact L.prop_of_iso (asIso ((𝒰.f (𝒰.idx x)).stalkMap y)).symm (H (𝒰.idx x) y)

/-- On an affine spectrum `Spec R`, `stalkwiseObjectProperty L (Spec R)` holds if and only if
`L.stalkwise R` holds, via the canonical stalk isomorphisms `Spec.stalkIso R x`. -/
theorem stalkwiseObjectProperty_spec_iff (L : ObjectProperty CommRingCat.{u})
    [L.IsClosedUnderIsomorphisms] (R : CommRingCat.{u}) :
    stalkwiseObjectProperty L (Spec R) ↔ L.stalkwise R :=
  forall_congr' fun x ↦
    ⟨fun hx ↦ L.prop_of_iso (Spec.stalkIso R x) hx,
     fun hx ↦ L.prop_of_iso (Spec.stalkIso R x).symm hx⟩

/-- On an affine open subscheme `U` of `X`, every stalk at a point of `U` satisfies `L` if and only
if the section ring `Γ(X, U)` satisfies `L.stalkwise`. -/
theorem stalkwiseObjectProperty_iff_isAffineOpen (L : ObjectProperty CommRingCat.{u})
    [L.IsClosedUnderIsomorphisms] {X : Scheme.{u}} {U : X.Opens} (hU : IsAffineOpen U) :
    (∀ x ∈ U, L (X.presheaf.stalk x)) ↔ L.stalkwise Γ(X, U) := by
  have hU_sub : (∀ x ∈ U, L (X.presheaf.stalk x)) ↔ stalkwiseObjectProperty L U :=
    ⟨fun h x ↦ L.prop_of_iso (U.stalkIso x).symm (h x.val x.property),
     fun h x hx ↦ L.prop_of_iso (U.stalkIso ⟨x, hx⟩) (h ⟨x, hx⟩)⟩
  rw [hU_sub, (stalkwiseObjectProperty L).prop_iff_of_iso hU.isoSpec,
    stalkwiseObjectProperty_spec_iff]

/-- A scheme `X` satisfies `stalkwiseObjectProperty L` if and only if the section ring `Γ(X, U)`
satisfies `L.stalkwise` for every affine open subscheme `U : X.affineOpens`. -/
theorem stalkwiseObjectProperty_iff_forall_affineOpens (L : ObjectProperty CommRingCat.{u})
    [L.IsClosedUnderIsomorphisms] (X : Scheme.{u}) :
    stalkwiseObjectProperty L X ↔ ∀ U : X.affineOpens, L.stalkwise Γ(X, U) := by
  refine ⟨fun hX U ↦ (stalkwiseObjectProperty_iff_isAffineOpen L U.property).mp fun x _ ↦ hX x,
    fun hU x ↦ ?_⟩
  obtain ⟨U, hU_aff, hxU, -⟩ :=
    exists_isAffineOpen_mem_and_subset (TopologicalSpace.Opens.mem_top x)
  exact ((stalkwiseObjectProperty_iff_isAffineOpen L hU_aff).mpr (hU ⟨U, hU_aff⟩)) x hxU

/-! ### Domain-authentic `[Nontrivial]` witnesses -/

/-- The underlying topological space of `Spec (.of (ZMod 4 × ZMod 4))` is nontrivial: pulling back
a maximal ideal of `ZMod 4` along the first and second projections produces two distinct prime
ideals of `ZMod 4 × ZMod 4`. -/
theorem nontrivial_spec_zmod4_prod : Nontrivial ↥(Spec (.of (ZMod 4 × ZMod 4))) := by
  have : Fact (1 < 4) := ⟨by decide⟩
  obtain ⟨m, hm⟩ := Ideal.exists_maximal (ZMod 4)
  let p : PrimeSpectrum (ZMod 4) := ⟨m, hm.isPrime⟩
  let q₁ : PrimeSpectrum (ZMod 4 × ZMod 4) := p.comap (RingHom.fst (ZMod 4) (ZMod 4))
  let q₂ : PrimeSpectrum (ZMod 4 × ZMod 4) := p.comap (RingHom.snd (ZMod 4) (ZMod 4))
  refine ⟨q₁, q₂, fun h ↦ ?_⟩
  have hmem : ((0 : ZMod 4), (1 : ZMod 4)) ∈ q₁.asIdeal := by
    change (0 : ZMod 4) ∈ m
    exact m.zero_mem
  rw [h] at hmem
  exact hm.ne_top ((Ideal.eq_top_iff_one m).mpr hmem)

/-- Being an integral domain (`fun R : CommRingCat.{u} ↦ IsDomain R`) is invariant under
isomorphisms in `CommRingCat.{u}`. -/
scoped instance instIsClosedUnderIsomorphismsIsDomain :
    ObjectProperty.IsClosedUnderIsomorphisms (fun R : CommRingCat.{u} ↦ IsDomain R) where
  of_iso {_ _} e hR :=
    have : IsDomain _ := hR
    e.commRingCatIsoToRingEquiv.symm.toMulEquiv.isDomain _

/-- Positive `[Nontrivial]` witness: every stalk of `Spec (.of ℤ)` is an integral domain. -/
theorem stalkwiseObjectProperty_isDomain_spec_int :
    stalkwiseObjectProperty (fun R : CommRingCat.{0} ↦ IsDomain R) (Spec (.of ℤ)) := by
  rw [stalkwiseObjectProperty_spec_iff]
  intro p
  exact IsLocalization.isDomain_of_local_atPrime p.isPrime

private lemma zmod4_eq_zero_or_two_of_mul_two :
    ∀ a : ZMod 4, a * 2 = 0 → a = 0 ∨ a = 2 := by
  decide

/-- Negative `[Nontrivial]` witness: `Spec (.of (ZMod 4 × ZMod 4))` does not have integral-domain
stalks, since `(2, 0)` is a nonzero nilpotent element in the localization at the prime pulled back
from the first factor. -/
theorem not_stalkwiseObjectProperty_isDomain_spec_zmod4_prod :
    ¬ stalkwiseObjectProperty (fun R : CommRingCat.{0} ↦ IsDomain R)
      (Spec (.of (ZMod 4 × ZMod 4))) := by
  rw [stalkwiseObjectProperty_spec_iff]
  intro h
  have : Fact (1 < 4) := ⟨by decide⟩
  obtain ⟨m, hm⟩ := Ideal.exists_maximal (ZMod 4)
  let p : PrimeSpectrum (ZMod 4) := ⟨m, hm.isPrime⟩
  let q : PrimeSpectrum (ZMod 4 × ZMod 4) := p.comap (RingHom.fst (ZMod 4) (ZMod 4))
  have : IsDomain (Localization.AtPrime q.asIdeal) := h q
  let φ := algebraMap (ZMod 4 × ZMod 4) (Localization.AtPrime q.asIdeal)
  have hsq : φ (2, 0) * φ (2, 0) = 0 := by
    rw [← map_mul]
    have h0 : ((2 : ZMod 4), (0 : ZMod 4)) * ((2 : ZMod 4), (0 : ZMod 4)) = 0 := by
      ext <;> decide
    rw [h0, map_zero]
  have hφ0 : φ (2, 0) = 0 := by
    rcases mul_eq_zero.mp hsq with h1 | h2
    · exact h1
    · exact h2
  obtain ⟨⟨s, hs⟩, hs0⟩ := (IsLocalization.map_eq_zero_iff q.asIdeal.primeCompl _ _).mp hφ0
  have h2pow : (2 : ZMod 4) ^ 2 = 0 := by decide
  have h2m : (2 : ZMod 4) ∈ m := hm.isPrime.mem_of_pow_mem 2 (h2pow.symm ▸ m.zero_mem)
  have hs2 : s.1 * 2 = 0 := congr_arg _root_.Prod.fst hs0
  rcases zmod4_eq_zero_or_two_of_mul_two s.1 hs2 with h0 | h2
  · exact hs (by change s.1 ∈ m; rw [h0]; exact m.zero_mem)
  · exact hs (by change s.1 ∈ m; rw [h2]; exact h2m)

/-- Positive `[Nontrivial]` witness for `ObjectProperty.noZeroDivisorsProp`: every stalk of
`Spec (.of ℤ)` has no nonzero zero divisors. -/
theorem stalkwiseObjectProperty_noZeroDivisorsProp_spec_int :
    stalkwiseObjectProperty ObjectProperty.noZeroDivisorsProp.{0} (Spec (.of ℤ)) :=
  stalkwiseObjectProperty_mono
    (fun R (hR : IsDomain R) ↦
      have : IsDomain R := hR
      (ObjectProperty.noZeroDivisorsProp_apply R).mpr inferInstance)
    _ stalkwiseObjectProperty_isDomain_spec_int

/-- Negative `[Nontrivial]` witness for `ObjectProperty.noZeroDivisorsProp`: not every stalk of
`Spec (.of (ZMod 4 × ZMod 4))` has no nonzero zero divisors. -/
theorem not_stalkwiseObjectProperty_noZeroDivisorsProp_spec_zmod4_prod :
    ¬ stalkwiseObjectProperty ObjectProperty.noZeroDivisorsProp.{0}
      (Spec (.of (ZMod 4 × ZMod 4))) := by
  rw [stalkwiseObjectProperty_spec_iff]
  intro h
  refine not_stalkwiseObjectProperty_isDomain_spec_zmod4_prod ?_
  rw [stalkwiseObjectProperty_spec_iff]
  intro p
  have : NoZeroDivisors (Localization.AtPrime p.asIdeal) :=
    (ObjectProperty.noZeroDivisorsProp_apply _).mp (h p)
  have : Nontrivial (Localization.AtPrime p.asIdeal) :=
    IsLocalization.AtPrime.nontrivial _ p.asIdeal
  exact NoZeroDivisors.to_isDomain _

end AlgebraicGeometry
