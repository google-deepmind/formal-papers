module

public import Mathlib.RingTheory.Flat.EquationalCriterion
public import TauCeti.Algebra.Module.Injective.Envelope.Basic

import TauCeti.Algebra.Module.Injective.DivisionRing
import TauCeti.RingTheory.Flat.FractionRing

/-!
# Pure Monomorphisms, Pure-Injective Envelopes, Left-Module Flatness, and Cotorsion Modules

Following Enochs and Jenda's relative homological algebra over an arbitrary associative unital ring
`R` (specialized to commutative rings only where comparing with Mathlib's `Module.Flat`), this
module develops:

1. **Relative injectivity, left minimality, preenvelopes, and envelopes**: `E`-injectivity
   (`LinearMap.IsRelInjective`), class relative injectivity (`LinearMap.HasClassRelInjectivity`),
   left-minimal homomorphisms (`LinearMap.IsLeftMinimal`), class preenvelopes and envelopes
   (`LinearMap.IsPreenvelope`, `LinearMap.IsEnvelope`), uniqueness of envelopes up to `R`-linear
   isomorphism (`LinearMap.IsEnvelope.exists_linearEquiv`), and equivalence with injective
   envelopes (`TauCeti.isInjectiveEnvelope_iff_isEnvelope`).
2. **Pure monomorphisms and pure-injective envelopes**: finite-presentation lifting
   (`LinearMap.HasPureLiftingProperty`), pure monomorphisms (`LinearMap.IsPureMono`) and their
   closure properties, pure-injective modules (`Module.IsPureInjective`), splitting of pure
   monomorphisms out of pure-injective modules, and pure-injective envelopes
   (`LinearMap.IsPureInjectiveEnvelope`).
3. **Govorov–Lazard left-module flatness and cotorsion theory**: finite-free factorization flatness
   for left `R`-modules (`Module.IsFlat`), flatness of projective and free modules, equivalence
   with `Module.Flat` over commutative rings (`Module.isFlat_iff_flat`), purity of monomorphisms
   with flat cokernel (`LinearMap.isPureMono_of_isFlat_quotient`), cotorsion modules
   (`Module.IsCotorsion`), strongly pure monomorphisms (`LinearMap.IsStronglyPureMono`), cotorsion
   envelopes (`LinearMap.IsCotorsionEnvelope`), and concrete non-vacuity and non-tautology
   witnesses over `ℤ` and `ℚ` (`Module.ratPresentationKer`).

## Main declarations

- `LinearMap.IsRelInjective`, `LinearMap.HasClassRelInjectivity`, `LinearMap.IsLeftMinimal`,
  `LinearMap.IsPreenvelope`, `LinearMap.IsEnvelope`, `LinearMap.IsEnvelope.exists_linearEquiv`,
  `TauCeti.isInjectiveEnvelope_iff_isEnvelope`: relative injectivity, left minimality, module
  envelopes, uniqueness up to isomorphism, and bridge to `TauCeti.IsInjectiveEnvelope`.
- `LinearMap.HasPureLiftingProperty`, `LinearMap.IsPureMono`, `Module.IsPureInjective`,
  `LinearMap.IsPureInjectiveEnvelope`: pure lifting property, pure monomorphisms, pure-injective
  modules, and pure-injective envelopes.
- `Module.IsFlat`, `Module.isFlat_self`, `Module.Projective.isFlat`, `Module.Free.isFlat`,
  `Module.isFlat_iff_flat`, `LinearMap.isPureMono_of_isFlat_quotient`: Govorov–Lazard flatness of
  left `R`-modules, projective/free instances, commutative `Module.Flat` bridge, and purity of
  extensions with flat quotient.
- `Module.IsCotorsion`, `Module.isCotorsion_iff_flat`, `Module.IsPureInjective.isCotorsion`,
  `Module.Injective.isCotorsion`, `LinearMap.IsStronglyPureMono`,
  `LinearMap.IsCotorsionEnvelope`: cotorsion modules, strongly pure monomorphisms, and cotorsion
  envelopes.
- `LinearMap.not_isRelInjective_mulLeft_two_int`,
  `LinearMap.not_hasClassRelInjectivity_mulLeft_two_int`,
  `LinearMap.not_isPreenvelope_mulLeft_two_int`,
  `LinearMap.not_hasPureLiftingProperty_mulLeft_two_int`,
  `LinearMap.not_isPureMono_mulLeft_two_int`, `Module.isFlat_rat`,
  `Module.nontrivial_int_quotient_span_two`, `Module.not_isFlat_int_quotient_span_two`,
  `Module.ratPresentationKer`, `Module.nontrivial_ratPresentationKer`,
  `Module.not_isCotorsion_ratPresentationKer`, `Module.not_isPureInjective_ratPresentationKer`:
  nontrivial positive and negative witnesses over `ℤ` and `ℚ`.
-/

@[expose] public section

/-! ### 1. Relative injectivity, left minimality, and module envelopes -/

section RelativeInjectivityDefs

universe u

variable {R K M : Type u} [Ring R]
  [AddCommGroup K] [Module R K]
  [AddCommGroup M] [Module R M]

/-- An `R`-linear map `u : K →ₗ[R] M` is relatively injective with respect to a left `R`-module `E`
(`E`-injective) if every `R`-linear map `g : K →ₗ[R] E` extends along `u` to `h : M →ₗ[R] E`
satisfying `h.comp u = g`. -/
def LinearMap.IsRelInjective (u : K →ₗ[R] M) (E : Type u) [AddCommGroup E] [Module R E] : Prop :=
  ∀ g : K →ₗ[R] E, ∃ h : M →ₗ[R] E, h.comp u = g

/-- Definitional expansion of `LinearMap.IsRelInjective`. -/
theorem LinearMap.isRelInjective_def (u : K →ₗ[R] M) (E : Type u) [AddCommGroup E] [Module R E] :
    u.IsRelInjective E = (∀ g : K →ₗ[R] E, ∃ h : M →ₗ[R] E, h.comp u = g) :=
  rfl

/-- Logical equivalence characterization of `LinearMap.IsRelInjective`. -/
@[grind =]
theorem LinearMap.isRelInjective_iff (u : K →ₗ[R] M) (E : Type u) [AddCommGroup E] [Module R E] :
    u.IsRelInjective E ↔ ∀ g : K →ₗ[R] E, ∃ h : M →ₗ[R] E, h.comp u = g :=
  Iff.rfl

end RelativeInjectivityDefs

section RelativeInjectivityAndEnvelopes

universe u

variable {R K M E E' : Type u} [Ring R]
  [AddCommGroup K] [Module R K]
  [AddCommGroup M] [Module R M]
  [AddCommGroup E] [Module R E]
  [AddCommGroup E'] [Module R E']

/-- The identity homomorphism `LinearMap.id : M →ₗ[R] M` is relatively injective with respect to
every left `R`-module `E`. -/
theorem LinearMap.isRelInjective_id : (LinearMap.id : M →ₗ[R] M).IsRelInjective E :=
  fun g ↦ ⟨g, LinearMap.comp_id g⟩

/-- Every injective `R`-linear map `u : K →ₗ[R] M` is `E`-injective for every injective left
`R`-module `E`. -/
theorem Module.Injective.isRelInjective [Module.Injective R E] {u : K →ₗ[R] M}
    (hu : Function.Injective u) : u.IsRelInjective E := fun g ↦ by
  obtain ⟨h, hh⟩ := Module.Injective.out u hu g
  exact ⟨h, LinearMap.ext hh⟩

/-- An `R`-linear map `u : K →ₗ[R] M` has class relative injectivity with respect to a class `P` of
left `R`-modules if `u` is `C`-injective for every module `C` satisfying `P C`. -/
def LinearMap.HasClassRelInjectivity (u : K →ₗ[R] M)
    (P : ∀ (C : Type u) [AddCommGroup C] [Module R C], Prop) : Prop :=
  ∀ ⦃C : Type u⦄ [AddCommGroup C] [Module R C], P C → u.IsRelInjective C

/-- Definitional expansion of `LinearMap.HasClassRelInjectivity`. -/
theorem LinearMap.hasClassRelInjectivity_def (u : K →ₗ[R] M)
    (P : ∀ (C : Type u) [AddCommGroup C] [Module R C], Prop) :
    u.HasClassRelInjectivity P =
      (∀ ⦃C : Type u⦄ [AddCommGroup C] [Module R C], P C → u.IsRelInjective C) :=
  rfl

/-- Logical equivalence characterization of `LinearMap.HasClassRelInjectivity`. -/
@[grind =]
theorem LinearMap.hasClassRelInjectivity_iff (u : K →ₗ[R] M)
    (P : ∀ (C : Type u) [AddCommGroup C] [Module R C], Prop) :
    u.HasClassRelInjectivity P ↔
      ∀ ⦃C : Type u⦄ [AddCommGroup C] [Module R C], P C → u.IsRelInjective C :=
  Iff.rfl

/-- The identity homomorphism `LinearMap.id : M →ₗ[R] M` has class relative injectivity with respect
to every class `P` of left `R`-modules. -/
theorem LinearMap.hasClassRelInjectivity_id
    {P : ∀ (C : Type u) [AddCommGroup C] [Module R C], Prop} :
    (LinearMap.id : M →ₗ[R] M).HasClassRelInjectivity P :=
  fun _ _ _ _ ↦ LinearMap.isRelInjective_id

/-- An `R`-linear map `u : M →ₗ[R] E` is left minimal if every `R`-linear endomorphism
`φ : E →ₗ[R] E` satisfying `φ.comp u = u` is bijective. -/
def LinearMap.IsLeftMinimal (u : M →ₗ[R] E) : Prop :=
  ∀ φ : E →ₗ[R] E, φ.comp u = u → Function.Bijective φ

/-- Definitional expansion of `LinearMap.IsLeftMinimal`. -/
theorem LinearMap.isLeftMinimal_def (u : M →ₗ[R] E) :
    u.IsLeftMinimal = (∀ φ : E →ₗ[R] E, φ.comp u = u → Function.Bijective φ) :=
  rfl

/-- Logical equivalence characterization of `LinearMap.IsLeftMinimal`. -/
@[grind =]
theorem LinearMap.isLeftMinimal_iff (u : M →ₗ[R] E) :
    u.IsLeftMinimal ↔ ∀ φ : E →ₗ[R] E, φ.comp u = u → Function.Bijective φ :=
  Iff.rfl

/-- For every left `R`-module `E`, the identity homomorphism `LinearMap.id : E →ₗ[R] E` is left
minimal. -/
theorem LinearMap.isLeftMinimal_id : (LinearMap.id : E →ₗ[R] E).IsLeftMinimal := fun φ hφ ↦ by
  rw [LinearMap.comp_id] at hφ
  rw [hφ]
  exact Function.bijective_id

/-- Whenever `M` is a nontrivial left `R`-module, the first-factor inclusion
`LinearMap.inl R M M : M →ₗ[R] M × M` is not left minimal. -/
theorem LinearMap.not_isLeftMinimal_inl_of_nontrivial [Nontrivial M] :
    ¬ (LinearMap.inl R M M).IsLeftMinimal := by
  intro hmin
  let π : (M × M) →ₗ[R] (M × M) := (LinearMap.inl R M M).comp (LinearMap.fst R M M)
  have hπ : π.comp (LinearMap.inl R M M) = LinearMap.inl R M M := by
    ext m <;> simp [π]
  have hbij := hmin π hπ
  obtain ⟨m, hm⟩ := exists_ne (0 : M)
  have heq : ((0 : M), m) = ((0 : M), (0 : M)) := hbij.1 (by simp [π])
  exact hm (Prod.mk.inj heq).2

/-- An `R`-linear map `u : M →ₗ[R] E` is a `P`-preenvelope if `P E` holds and `u` has class
relative injectivity with respect to `P`. -/
def LinearMap.IsPreenvelope (u : M →ₗ[R] E)
    (P : ∀ (C : Type u) [AddCommGroup C] [Module R C], Prop) : Prop :=
  P E ∧ u.HasClassRelInjectivity P

/-- Definitional expansion of `LinearMap.IsPreenvelope`. -/
theorem LinearMap.isPreenvelope_def (u : M →ₗ[R] E)
    (P : ∀ (C : Type u) [AddCommGroup C] [Module R C], Prop) :
    u.IsPreenvelope P = (P E ∧ u.HasClassRelInjectivity P) :=
  rfl

/-- Logical equivalence characterization of `LinearMap.IsPreenvelope`. -/
@[grind =]
theorem LinearMap.isPreenvelope_iff (u : M →ₗ[R] E)
    (P : ∀ (C : Type u) [AddCommGroup C] [Module R C], Prop) :
    u.IsPreenvelope P ↔ P E ∧ u.HasClassRelInjectivity P :=
  Iff.rfl

/-- For every left `R`-module `E` satisfying `P E`, `LinearMap.id : E →ₗ[R] E` is a
`P`-preenvelope. -/
theorem LinearMap.isPreenvelope_id {P : ∀ (C : Type u) [AddCommGroup C] [Module R C], Prop}
    (hE : P E) : (LinearMap.id : E →ₗ[R] E).IsPreenvelope P :=
  ⟨hE, fun _ _ _ _ g ↦ ⟨g, LinearMap.comp_id g⟩⟩

/-- An `R`-linear map `u : M →ₗ[R] E` is a `P`-envelope if it is both a `P`-preenvelope and left
minimal. -/
def LinearMap.IsEnvelope (u : M →ₗ[R] E)
    (P : ∀ (C : Type u) [AddCommGroup C] [Module R C], Prop) : Prop :=
  u.IsPreenvelope P ∧ u.IsLeftMinimal

/-- Definitional expansion of `LinearMap.IsEnvelope`. -/
theorem LinearMap.isEnvelope_def (u : M →ₗ[R] E)
    (P : ∀ (C : Type u) [AddCommGroup C] [Module R C], Prop) :
    u.IsEnvelope P = (u.IsPreenvelope P ∧ u.IsLeftMinimal) :=
  rfl

/-- Logical equivalence characterization of `LinearMap.IsEnvelope`. -/
@[grind =]
theorem LinearMap.isEnvelope_iff (u : M →ₗ[R] E)
    (P : ∀ (C : Type u) [AddCommGroup C] [Module R C], Prop) :
    u.IsEnvelope P ↔ u.IsPreenvelope P ∧ u.IsLeftMinimal :=
  Iff.rfl

/-- Every `P`-envelope is a `P`-preenvelope. -/
theorem LinearMap.IsEnvelope.isPreenvelope {u : M →ₗ[R] E}
    {P : ∀ (C : Type u) [AddCommGroup C] [Module R C], Prop} (hu : u.IsEnvelope P) :
    u.IsPreenvelope P :=
  hu.1

/-- The codomain of a `P`-envelope satisfies `P`. -/
theorem LinearMap.IsEnvelope.prop {u : M →ₗ[R] E}
    {P : ∀ (C : Type u) [AddCommGroup C] [Module R C], Prop} (hu : u.IsEnvelope P) :
    P E :=
  hu.1.1

/-- Every `P`-envelope has class relative injectivity with respect to `P`. -/
theorem LinearMap.IsEnvelope.hasClassRelInjectivity {u : M →ₗ[R] E}
    {P : ∀ (C : Type u) [AddCommGroup C] [Module R C], Prop} (hu : u.IsEnvelope P) :
    u.HasClassRelInjectivity P :=
  hu.1.2

/-- Every `P`-envelope is left minimal. -/
theorem LinearMap.IsEnvelope.isLeftMinimal {u : M →ₗ[R] E}
    {P : ∀ (C : Type u) [AddCommGroup C] [Module R C], Prop} (hu : u.IsEnvelope P) :
    u.IsLeftMinimal :=
  hu.2

/-- For every left `R`-module `E` satisfying `P E`, `LinearMap.id : E →ₗ[R] E` is a `P`-envelope. -/
theorem LinearMap.isEnvelope_id {P : ∀ (C : Type u) [AddCommGroup C] [Module R C], Prop}
    (hE : P E) : (LinearMap.id : E →ₗ[R] E).IsEnvelope P :=
  ⟨LinearMap.isPreenvelope_id hE, LinearMap.isLeftMinimal_id⟩

/-- Whenever `M` is a nontrivial left `R`-module, `LinearMap.inl R M M` is not a `P`-envelope. -/
theorem LinearMap.not_isEnvelope_inl_of_nontrivial [Nontrivial M]
    {P : ∀ (C : Type u) [AddCommGroup C] [Module R C], Prop} :
    ¬ (LinearMap.inl R M M).IsEnvelope P :=
  fun hu ↦ LinearMap.not_isLeftMinimal_inl_of_nontrivial hu.isLeftMinimal

/-- Uniqueness of `P`-envelopes up to isomorphism: any two `P`-envelopes `u : M →ₗ[R] E` and
`u' : M →ₗ[R] E'` of the same module `M` are intertwined by an `R`-linear isomorphism
`e : E ≃ₗ[R] E'` satisfying `e.toLinearMap.comp u = u'`. -/
theorem LinearMap.IsEnvelope.exists_linearEquiv
    {P : ∀ (C : Type u) [AddCommGroup C] [Module R C], Prop}
    {u : M →ₗ[R] E} {u' : M →ₗ[R] E'} (hu : u.IsEnvelope P) (hu' : u'.IsEnvelope P) :
    ∃ e : E ≃ₗ[R] E', e.toLinearMap.comp u = u' := by
  obtain ⟨f, hf⟩ := hu.hasClassRelInjectivity hu'.prop u'
  obtain ⟨g, hg⟩ := hu'.hasClassRelInjectivity hu.prop u
  have hgf : Function.Bijective (g.comp f) :=
    hu.isLeftMinimal (g.comp f) (by rw [LinearMap.comp_assoc, hf, hg])
  have hfg : Function.Bijective (f.comp g) :=
    hu'.isLeftMinimal (f.comp g) (by rw [LinearMap.comp_assoc, hg, hf])
  have hf_bij : Function.Bijective f :=
    ⟨Function.Injective.of_comp hgf.1, Function.Surjective.of_comp hfg.2⟩
  refine ⟨LinearEquiv.ofBijective f hf_bij, ?_⟩
  ext m
  exact LinearMap.congr_fun hf m

/-- Bridge between `TauCeti.IsInjectiveEnvelope` and `LinearMap.IsEnvelope`: for an injective left
`R`-module `Q` and an injective `R`-linear map `u : M →ₗ[R] Q` in the same universe as `R`, `u` is
an injective envelope if and only if `u` is an envelope with respect to the class of injective left
`R`-modules. -/
theorem TauCeti.isInjectiveEnvelope_iff_isEnvelope {Q : Type u} [AddCommGroup Q] [Module R Q]
    [Module.Injective R Q] {u : M →ₗ[R] Q} (hu : Function.Injective u) :
    TauCeti.IsInjectiveEnvelope u ↔
      u.IsEnvelope (fun (C : Type u) [AddCommGroup C] [Module R C] ↦ Module.Injective R C) := by
  constructor
  · intro henv
    refine ⟨⟨‹_›, fun _ _ _ _ ↦ Module.Injective.isRelInjective hu⟩, fun φ hφ ↦ ?_⟩
    exact henv.bijective_of_comp_eq hu henv.isEssential_range hφ
  · intro henv
    refine ⟨‹_›, hu, TauCeti.isEssential_iff.mpr fun N hN ↦ ?_⟩
    let p₁ : Q →ₗ.[R] Q := ⟨LinearMap.range u, (LinearMap.range u).subtype⟩
    let p₂ : Q →ₗ.[R] Q := ⟨N, 0⟩
    have hdisj : Disjoint p₁.domain p₂.domain := disjoint_iff.mpr hN
    let p := p₁.sup p₂ (LinearPMap.sup_h_of_disjoint p₁ p₂ hdisj)
    obtain ⟨φ, hφ⟩ := Module.Injective.out p.domain.subtype p.domain.injective_subtype p.toFun
    have hφu : φ.comp u = u := by
      ext m
      have hm := hφ ⟨u m, le_sup_left (a := LinearMap.range u) (b := N) ⟨m, rfl⟩⟩
      have hle := p₁.left_le_sup p₂ (LinearPMap.sup_h_of_disjoint p₁ p₂ hdisj)
      exact hm.trans (hle.2 (x := ⟨u m, ⟨m, rfl⟩⟩) (y := ⟨u m, _⟩) rfl).symm
    have hbij := henv.isLeftMinimal φ hφu
    refine (Submodule.eq_bot_iff _).mpr fun x hx ↦ hbij.1 ?_
    have hx' := hφ ⟨x, le_sup_right (a := LinearMap.range u) (b := N) hx⟩
    have hle := p₁.right_le_sup p₂ (LinearPMap.sup_h_of_disjoint p₁ p₂ hdisj)
    rw [map_zero]
    exact hx'.trans (hle.2 (x := ⟨x, hx⟩) (y := ⟨x, _⟩) rfl).symm

end RelativeInjectivityAndEnvelopes

/-! ### 2. Pure monomorphisms and pure-injective modules -/

section Purity

universe u

variable {R K M N : Type u} [Ring R]
  [AddCommGroup K] [Module R K]
  [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N]

/-- An `R`-linear map `u : K →ₗ[R] M` has the pure lifting property if for every pair of finitely
presented left `R`-modules `P, Q` and `R`-linear maps `f : P →ₗ[R] Q` and `g : P →ₗ[R] K`, whenever
`∃ h : Q →ₗ[R] M, h.comp f = u.comp g`, there exists `h₀ : Q →ₗ[R] K` with `h₀.comp f = g`. -/
def LinearMap.HasPureLiftingProperty (u : K →ₗ[R] M) : Prop :=
  ∀ ⦃P Q : Type u⦄ [AddCommGroup P] [Module R P] [AddCommGroup Q] [Module R Q]
    [Module.FinitePresentation R P] [Module.FinitePresentation R Q]
    (f : P →ₗ[R] Q) (g : P →ₗ[R] K),
    (∃ h : Q →ₗ[R] M, h.comp f = u.comp g) → ∃ h₀ : Q →ₗ[R] K, h₀.comp f = g

/-- Definitional expansion of `LinearMap.HasPureLiftingProperty`. -/
theorem LinearMap.hasPureLiftingProperty_def (u : K →ₗ[R] M) :
    u.HasPureLiftingProperty =
      (∀ ⦃P Q : Type u⦄ [AddCommGroup P] [Module R P] [AddCommGroup Q] [Module R Q]
        [Module.FinitePresentation R P] [Module.FinitePresentation R Q]
        (f : P →ₗ[R] Q) (g : P →ₗ[R] K),
        (∃ h : Q →ₗ[R] M, h.comp f = u.comp g) → ∃ h₀ : Q →ₗ[R] K, h₀.comp f = g) :=
  rfl

/-- Logical equivalence characterization of `LinearMap.HasPureLiftingProperty`. -/
@[grind =]
theorem LinearMap.hasPureLiftingProperty_iff (u : K →ₗ[R] M) :
    u.HasPureLiftingProperty ↔
      ∀ ⦃P Q : Type u⦄ [AddCommGroup P] [Module R P] [AddCommGroup Q] [Module R Q]
        [Module.FinitePresentation R P] [Module.FinitePresentation R Q]
        (f : P →ₗ[R] Q) (g : P →ₗ[R] K),
        (∃ h : Q →ₗ[R] M, h.comp f = u.comp g) → ∃ h₀ : Q →ₗ[R] K, h₀.comp f = g :=
  Iff.rfl

/-- An `R`-linear map `u : K →ₗ[R] M` is a pure monomorphism if it is injective and satisfies
`LinearMap.HasPureLiftingProperty`. -/
def LinearMap.IsPureMono (u : K →ₗ[R] M) : Prop :=
  Function.Injective u ∧ u.HasPureLiftingProperty

/-- Definitional expansion of `LinearMap.IsPureMono`. -/
theorem LinearMap.isPureMono_def (u : K →ₗ[R] M) :
    u.IsPureMono = (Function.Injective u ∧ u.HasPureLiftingProperty) :=
  rfl

/-- Logical equivalence characterization of `LinearMap.IsPureMono`. -/
@[grind =]
theorem LinearMap.isPureMono_iff (u : K →ₗ[R] M) :
    u.IsPureMono ↔ Function.Injective u ∧ u.HasPureLiftingProperty :=
  Iff.rfl

/-- The identity homomorphism `LinearMap.id : M →ₗ[R] M` is a pure monomorphism. -/
theorem LinearMap.isPureMono_id : (LinearMap.id : M →ₗ[R] M).IsPureMono :=
  ⟨Function.injective_id, fun _ _ _ _ _ _ _ _ _ _ ⟨h, hfg⟩ ↦ ⟨h, by simpa using hfg⟩⟩

/-- The composition `v.comp u` of pure monomorphisms `u` and `v` is a pure monomorphism. -/
theorem LinearMap.IsPureMono.comp {u : K →ₗ[R] M} {v : M →ₗ[R] N}
    (hu : u.IsPureMono) (hv : v.IsPureMono) : (v.comp u).IsPureMono := by
  refine ⟨hv.1.comp hu.1, fun _ _ _ _ _ _ _ _ f g ⟨h, hfg⟩ ↦ ?_⟩
  rw [LinearMap.comp_assoc] at hfg
  obtain ⟨h₁, hh₁⟩ := hv.2 f (u.comp g) ⟨h, hfg⟩
  exact hu.2 f g ⟨h₁, hh₁⟩

/-- If the composite `v.comp u` is a pure monomorphism, then `u` is a pure monomorphism. -/
theorem LinearMap.IsPureMono.of_comp {u : K →ₗ[R] M} {v : M →ₗ[R] N}
    (hvu : (v.comp u).IsPureMono) : u.IsPureMono :=
  ⟨Function.Injective.of_comp hvu.1, fun _ _ _ _ _ _ _ _ f g ⟨h, hfg⟩ ↦
    hvu.2 f g ⟨v.comp h, by rw [LinearMap.comp_assoc, hfg, LinearMap.comp_assoc]⟩⟩

/-- Every split monomorphism `u : K →ₗ[R] M` (with retraction `r.comp u = LinearMap.id`) is a pure
monomorphism. -/
theorem LinearMap.isPureMono_of_retraction {u : K →ₗ[R] M} {r : M →ₗ[R] K}
    (hru : r.comp u = LinearMap.id) : u.IsPureMono :=
  ⟨Function.LeftInverse.injective (fun k ↦ LinearMap.congr_fun hru k),
    fun _ _ _ _ _ _ _ _ _ _ ⟨h, hfg⟩ ↦
      ⟨r.comp h, by rw [LinearMap.comp_assoc, hfg, ← LinearMap.comp_assoc, hru, LinearMap.id_comp]⟩⟩

/-- Whenever `M` is nontrivial, `0 : M →ₗ[R] N` is not a pure monomorphism. -/
theorem LinearMap.not_isPureMono_zero_of_nontrivial [Nontrivial M] :
    ¬ (0 : M →ₗ[R] N).IsPureMono :=
  fun ⟨hinj, _⟩ ↦
    let ⟨x, hx⟩ := exists_ne (0 : M)
    hx (hinj (by simp))

end Purity

/-! ### 3. Pure-injectivity, Govorov–Lazard left-module flatness, and cotorsion predicates -/

section ModulePredicates

universe u

variable (R : Type u) [Ring R]

/-- A left `R`-module `E` is pure-injective if every pure monomorphism `u : K →ₗ[R] M` of left
`R`-modules is `E`-injective. -/
def Module.IsPureInjective (E : Type u) [AddCommGroup E] [Module R E] : Prop :=
  ∀ ⦃K M : Type u⦄ [AddCommGroup K] [Module R K] [AddCommGroup M] [Module R M]
    (u : K →ₗ[R] M), u.IsPureMono → u.IsRelInjective E

/-- Definitional expansion of `Module.IsPureInjective`. -/
theorem Module.isPureInjective_def (E : Type u) [AddCommGroup E] [Module R E] :
    Module.IsPureInjective R E =
      (∀ ⦃K M : Type u⦄ [AddCommGroup K] [Module R K] [AddCommGroup M] [Module R M]
        (u : K →ₗ[R] M), u.IsPureMono → u.IsRelInjective E) :=
  rfl

/-- Logical equivalence characterization of `Module.IsPureInjective`. -/
@[grind =]
theorem Module.isPureInjective_iff (E : Type u) [AddCommGroup E] [Module R E] :
    Module.IsPureInjective R E ↔
      ∀ ⦃K M : Type u⦄ [AddCommGroup K] [Module R K] [AddCommGroup M] [Module R M]
        (u : K →ₗ[R] M), u.IsPureMono → u.IsRelInjective E :=
  Iff.rfl

/-- A left `R`-module `F` is flat (in the Govorov–Lazard finite-free factorization sense) if every
`R`-linear map `f : P →ₗ[R] F` from a finitely presented left `R`-module `P` factors through a
finite free left `R`-module `Fin k →₀ R`. -/
def Module.IsFlat (F : Type u) [AddCommGroup F] [Module R F] : Prop :=
  ∀ ⦃P : Type u⦄ [AddCommGroup P] [Module R P] [Module.FinitePresentation R P] (f : P →ₗ[R] F),
    ∃ (k : ℕ) (g : P →ₗ[R] (Fin k →₀ R)) (h : (Fin k →₀ R) →ₗ[R] F), f = h.comp g

/-- Definitional expansion of `Module.IsFlat`. -/
theorem Module.isFlat_def (F : Type u) [AddCommGroup F] [Module R F] :
    Module.IsFlat R F =
      (∀ ⦃P : Type u⦄ [AddCommGroup P] [Module R P] [Module.FinitePresentation R P] (f : P →ₗ[R] F),
        ∃ (k : ℕ) (g : P →ₗ[R] (Fin k →₀ R)) (h : (Fin k →₀ R) →ₗ[R] F), f = h.comp g) :=
  rfl

/-- Logical equivalence characterization of `Module.IsFlat`. -/
@[grind =]
theorem Module.isFlat_iff (F : Type u) [AddCommGroup F] [Module R F] :
    Module.IsFlat R F ↔
      ∀ ⦃P : Type u⦄ [AddCommGroup P] [Module R P] [Module.FinitePresentation R P] (f : P →ₗ[R] F),
        ∃ (k : ℕ) (g : P →ₗ[R] (Fin k →₀ R)) (h : (Fin k →₀ R) →ₗ[R] F), f = h.comp g :=
  Iff.rfl

/-- Every ring `R` is flat as a left module over itself. -/
theorem Module.isFlat_self : Module.IsFlat R R :=
  fun _ _ _ _ f ↦
    ⟨1, (Finsupp.lsingle 0).comp f, FunLike.evalLinearMap R (Fin 1 →₀ R) 0, by ext; simp⟩

/-- A left `R`-module `C` is cotorsion if every injective `R`-linear map `i : A →ₗ[R] B` whose
cokernel `B ⧸ LinearMap.range i` satisfies `Module.IsFlat R` is `C`-injective. -/
def Module.IsCotorsion (C : Type u) [AddCommGroup C] [Module R C] : Prop :=
  ∀ ⦃A B : Type u⦄ [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B] (i : A →ₗ[R] B),
    Function.Injective i → Module.IsFlat R (B ⧸ LinearMap.range i) → i.IsRelInjective C

/-- Definitional expansion of `Module.IsCotorsion`. -/
theorem Module.isCotorsion_def (C : Type u) [AddCommGroup C] [Module R C] :
    Module.IsCotorsion R C =
      (∀ ⦃A B : Type u⦄ [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B] (i : A →ₗ[R] B),
        Function.Injective i → Module.IsFlat R (B ⧸ LinearMap.range i) → i.IsRelInjective C) :=
  rfl

/-- Logical equivalence characterization of `Module.IsCotorsion`. -/
@[grind =]
theorem Module.isCotorsion_iff (C : Type u) [AddCommGroup C] [Module R C] :
    Module.IsCotorsion R C ↔
      ∀ ⦃A B : Type u⦄ [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B] (i : A →ₗ[R] B),
        Function.Injective i → Module.IsFlat R (B ⧸ LinearMap.range i) → i.IsRelInjective C :=
  Iff.rfl

end ModulePredicates

/-! ### 4. Projective/free flatness, pure-injective & cotorsion envelopes, and purity theorems -/

section EnvelopesAndCotorsion

universe u

variable {R K M N E F : Type u} [Ring R]
  [AddCommGroup K] [Module R K]
  [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N]
  [AddCommGroup E] [Module R E]
  [AddCommGroup F] [Module R F]

/-- Every projective left `R`-module `F` satisfies `Module.IsFlat R F`. -/
theorem Module.Projective.isFlat [Module.Projective R F] : Module.IsFlat R F := by
  intro P _ _ _ f
  classical
  obtain ⟨ι, hι⟩ := Module.Projective.out (R := R) (P := F)
  obtain ⟨Sₚ, hSₚ⟩ := Module.Finite.fg_top (R := R) (M := P)
  let S : Finset F := Sₚ.biUnion fun p ↦ (ι (f p)).support
  have hsupp : ∀ p : P, ι (f p) ∈ Finsupp.supported R R (S : Set F) := by
    intro p
    have hp : p ∈ Submodule.span R (Sₚ : Set P) := by
      rw [hSₚ]
      exact Submodule.mem_top
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hp
    · intro x hx
      rw [Finsupp.mem_supported]
      intro a ha
      exact Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨x, hx, ha⟩)
    · simp
    · intro x y _ _ hx hy
      rw [map_add, map_add]
      exact add_mem hx hy
    · intro r x _ hx
      rw [map_smul, map_smul]
      exact Submodule.smul_mem _ r hx
  let eMod : ↥(Finsupp.supported R R (S : Set F)) ≃ₗ[R] (Fin S.card →₀ R) :=
    (Finsupp.supportedEquivFinsupp (S : Set F)).trans (Finsupp.domLCongr S.equivFin)
  let g : P →ₗ[R] (Fin S.card →₀ R) :=
    eMod.toLinearMap.comp ((ι.comp f).codRestrict (Finsupp.supported R R (S : Set F)) hsupp)
  let h : (Fin S.card →₀ R) →ₗ[R] F :=
    (Finsupp.linearCombination R (id : F → F)).comp
      ((Finsupp.supported R R (S : Set F)).subtype.comp eMod.symm.toLinearMap)
  refine ⟨S.card, g, h, ?_⟩
  ext p
  simp [g, h, hι (f p)]

/-- Every free left `R`-module `F` satisfies `Module.IsFlat R F`. -/
theorem Module.Free.isFlat [Module.Free R F] : Module.IsFlat R F :=
  Module.Projective.isFlat

/-- Every injective left `R`-module `E` is pure-injective. -/
theorem Module.Injective.isPureInjective [Module.Injective R E] : Module.IsPureInjective R E :=
  fun _ _ _ _ _ _ _ hu ↦ Module.Injective.isRelInjective hu.1

/-- Every pure monomorphism `u : E →ₗ[R] M` out of a pure-injective module `E` splits via an
`R`-linear retraction `r : M →ₗ[R] E` satisfying `r.comp u = LinearMap.id`. -/
theorem Module.IsPureInjective.exists_retraction_of_isPureMono (hE : Module.IsPureInjective R E)
    {u : E →ₗ[R] M} (hu : u.IsPureMono) : ∃ r : M →ₗ[R] E, r.comp u = LinearMap.id :=
  hE u hu LinearMap.id

/-- An `R`-linear map `u : M →ₗ[R] E` is a pure-injective envelope if `u` is a pure monomorphism
and an envelope with respect to `Module.IsPureInjective R`. -/
def LinearMap.IsPureInjectiveEnvelope (u : M →ₗ[R] E) : Prop :=
  u.IsPureMono ∧ u.IsEnvelope (Module.IsPureInjective R)

/-- Definitional expansion of `LinearMap.IsPureInjectiveEnvelope`. -/
theorem LinearMap.isPureInjectiveEnvelope_def (u : M →ₗ[R] E) :
    u.IsPureInjectiveEnvelope = (u.IsPureMono ∧ u.IsEnvelope (Module.IsPureInjective R)) :=
  rfl

/-- Logical equivalence characterization of `LinearMap.IsPureInjectiveEnvelope`. -/
@[grind =]
theorem LinearMap.isPureInjectiveEnvelope_iff (u : M →ₗ[R] E) :
    u.IsPureInjectiveEnvelope ↔ u.IsPureMono ∧ u.IsEnvelope (Module.IsPureInjective R) :=
  Iff.rfl

/-- Every pure-injective envelope is a pure monomorphism. -/
theorem LinearMap.IsPureInjectiveEnvelope.isPureMono {u : M →ₗ[R] E}
    (hu : u.IsPureInjectiveEnvelope) : u.IsPureMono :=
  hu.1

/-- Every pure-injective envelope is an envelope with respect to `Module.IsPureInjective R`. -/
theorem LinearMap.IsPureInjectiveEnvelope.isEnvelope {u : M →ₗ[R] E}
    (hu : u.IsPureInjectiveEnvelope) : u.IsEnvelope (Module.IsPureInjective R) :=
  hu.2

/-- Every pure-injective envelope is left minimal. -/
theorem LinearMap.IsPureInjectiveEnvelope.isLeftMinimal {u : M →ₗ[R] E}
    (hu : u.IsPureInjectiveEnvelope) : u.IsLeftMinimal :=
  hu.2.isLeftMinimal

/-- For any pure-injective left `R`-module `E`, `LinearMap.id : E →ₗ[R] E` is a pure-injective
envelope. -/
theorem LinearMap.isPureInjectiveEnvelope_id_of_isPureInjective (hE : Module.IsPureInjective R E) :
    (LinearMap.id : E →ₗ[R] E).IsPureInjectiveEnvelope :=
  ⟨LinearMap.isPureMono_id, LinearMap.isEnvelope_id hE⟩

/-- When `M` is nontrivial, `LinearMap.inl R M M` is not a pure-injective envelope. -/
theorem LinearMap.not_isPureInjectiveEnvelope_inl_of_nontrivial [Nontrivial M] :
    ¬ (LinearMap.inl R M M).IsPureInjectiveEnvelope :=
  fun h ↦ LinearMap.not_isEnvelope_inl_of_nontrivial h.isEnvelope

/-- When `M` is nontrivial, `0 : M →ₗ[R] N` is not a pure-injective envelope. -/
theorem LinearMap.not_isPureInjectiveEnvelope_zero_of_nontrivial [Nontrivial M] :
    ¬ (0 : M →ₗ[R] N).IsPureInjectiveEnvelope :=
  fun h ↦ LinearMap.not_isPureMono_zero_of_nontrivial h.isPureMono

/-- Every injective `R`-linear map `i : K →ₗ[R] M` with flat quotient `M ⧸ LinearMap.range i` is a
pure monomorphism. -/
theorem LinearMap.isPureMono_of_isFlat_quotient {i : K →ₗ[R] M} (hi : Function.Injective i)
    (hflat : Module.IsFlat R (M ⧸ LinearMap.range i)) : i.IsPureMono := by
  refine ⟨hi, fun {P Q} _ _ _ _ _ _ f g ⟨h, hfg⟩ ↦ ?_⟩
  let L : Submodule R Q := LinearMap.range f
  have hL_fg : (LinearMap.range f).FG := Submodule.map_top f ▸ Module.Finite.fg_top.map f
  have : Module.FinitePresentation R (Q ⧸ L) :=
    Module.finitePresentation_of_surjective L.mkQ L.mkQ_surjective
      (by simp [L, L.ker_mkQ, hL_fg])
  have hL_le : L ≤ LinearMap.ker ((LinearMap.range i).mkQ.comp h) := by
    rintro _ ⟨p, rfl⟩
    have hhf : h (f p) = i (g p) := LinearMap.congr_fun hfg p
    rw [LinearMap.mem_ker, LinearMap.comp_apply, hhf, Submodule.mkQ_apply,
      (Submodule.Quotient.mk_eq_zero (LinearMap.range i)).mpr ⟨g p, rfl⟩]
  obtain ⟨k, g_bar, y, hy⟩ := hflat (L.liftQ ((LinearMap.range i).mkQ.comp h) hL_le)
  obtain ⟨l, hl⟩ := Module.projective_lifting_property (LinearMap.range i).mkQ y
    (LinearMap.range i).mkQ_surjective
  let h₁ : Q →ₗ[R] M := h - l.comp (g_bar.comp L.mkQ)
  have hh₁ : ∀ q : Q, h₁ q ∈ LinearMap.range i := fun q ↦ by
    rw [← Submodule.ker_mkQ (LinearMap.range i), LinearMap.mem_ker]
    have hq := LinearMap.congr_fun (L.liftQ_mkQ ((LinearMap.range i).mkQ.comp h) hL_le) q
    rw [hy] at hq
    have hlq := LinearMap.congr_fun hl (g_bar (L.mkQ q))
    simp only [LinearMap.comp_apply] at hq hlq
    simp only [h₁, LinearMap.sub_apply, LinearMap.comp_apply, map_sub, hlq, ← hq, sub_self]
  let e : K ≃ₗ[R] LinearMap.range i := LinearEquiv.ofInjective i hi
  let h₀ : Q →ₗ[R] K := e.symm.toLinearMap.comp (h₁.codRestrict (LinearMap.range i) hh₁)
  refine ⟨h₀, LinearMap.ext fun p ↦ hi ?_⟩
  have hfp : L.mkQ (f p) = 0 := by
    rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero L).mpr ⟨p, rfl⟩]
  have hp : h₁ (f p) = i (g p) := by
    simp only [h₁, LinearMap.sub_apply, LinearMap.comp_apply, hfp, map_zero, sub_zero]
    exact LinearMap.congr_fun hfg p
  have hi_h₀ : i (h₀ (f p)) = h₁ (f p) :=
    congrArg Subtype.val (e.apply_symm_apply (h₁.codRestrict (LinearMap.range i) hh₁ (f p)))
  simp only [LinearMap.comp_apply, hi_h₀, hp]

/-- Every pure-injective left `R`-module `E` is cotorsion. -/
theorem Module.IsPureInjective.isCotorsion (hE : Module.IsPureInjective R E) :
    Module.IsCotorsion R E :=
  fun _ _ _ _ _ _ i hi hflat ↦ hE i (LinearMap.isPureMono_of_isFlat_quotient hi hflat)

/-- Every injective left `R`-module `E` is cotorsion. -/
theorem Module.Injective.isCotorsion [Module.Injective R E] : Module.IsCotorsion R E :=
  (Module.Injective.isPureInjective (R := R) (E := E)).isCotorsion

/-- An `R`-linear map `u : K →ₗ[R] M` is a strongly pure monomorphism if `u` is injective and has
class relative injectivity with respect to `Module.IsCotorsion R`. -/
def LinearMap.IsStronglyPureMono (u : K →ₗ[R] M) : Prop :=
  Function.Injective u ∧ u.HasClassRelInjectivity (Module.IsCotorsion R)

/-- Definitional expansion of `LinearMap.IsStronglyPureMono`. -/
theorem LinearMap.isStronglyPureMono_def (u : K →ₗ[R] M) :
    u.IsStronglyPureMono =
      (Function.Injective u ∧ u.HasClassRelInjectivity (Module.IsCotorsion R)) :=
  rfl

/-- Logical equivalence characterization of `LinearMap.IsStronglyPureMono`. -/
@[grind =]
theorem LinearMap.isStronglyPureMono_iff (u : K →ₗ[R] M) :
    u.IsStronglyPureMono ↔
      Function.Injective u ∧ u.HasClassRelInjectivity (Module.IsCotorsion R) :=
  Iff.rfl

/-- The identity homomorphism `LinearMap.id : M →ₗ[R] M` is a strongly pure monomorphism. -/
theorem LinearMap.isStronglyPureMono_id : (LinearMap.id : M →ₗ[R] M).IsStronglyPureMono :=
  ⟨Function.injective_id, fun _ _ _ _ f ↦ ⟨f, LinearMap.comp_id f⟩⟩

/-- When `M` is nontrivial, `0 : M →ₗ[R] N` is not a strongly pure monomorphism. -/
theorem LinearMap.not_isStronglyPureMono_zero_of_nontrivial [Nontrivial M] :
    ¬ (0 : M →ₗ[R] N).IsStronglyPureMono :=
  fun ⟨hinj, _⟩ ↦
    let ⟨x, hx⟩ := exists_ne (0 : M)
    hx (hinj (by simp))

/-- Every strongly pure monomorphism `u : K →ₗ[R] M` whose domain `K` embeds via a pure
monomorphism `e : K →ₗ[R] E` into a pure-injective module `E` is a pure monomorphism. -/
theorem LinearMap.IsStronglyPureMono.isPureMono_of_isPureMono_of_isPureInjective {u : K →ₗ[R] M}
    (hu : u.IsStronglyPureMono) {e : K →ₗ[R] E} (he_pure : e.IsPureMono)
    (hE : Module.IsPureInjective R E) : u.IsPureMono := by
  obtain ⟨h, hh⟩ := hu.2 hE.isCotorsion e
  exact LinearMap.IsPureMono.of_comp (hh.symm ▸ he_pure)

/-- An `R`-linear map `u : M →ₗ[R] E` is a cotorsion envelope if `u` is a strongly pure
monomorphism and an envelope with respect to `Module.IsCotorsion R`. -/
def LinearMap.IsCotorsionEnvelope (u : M →ₗ[R] E) : Prop :=
  u.IsStronglyPureMono ∧ u.IsEnvelope (Module.IsCotorsion R)

/-- Definitional expansion of `LinearMap.IsCotorsionEnvelope`. -/
theorem LinearMap.isCotorsionEnvelope_def (u : M →ₗ[R] E) :
    u.IsCotorsionEnvelope = (u.IsStronglyPureMono ∧ u.IsEnvelope (Module.IsCotorsion R)) :=
  rfl

/-- Logical equivalence characterization of `LinearMap.IsCotorsionEnvelope`. -/
@[grind =]
theorem LinearMap.isCotorsionEnvelope_iff (u : M →ₗ[R] E) :
    u.IsCotorsionEnvelope ↔ u.IsStronglyPureMono ∧ u.IsEnvelope (Module.IsCotorsion R) :=
  Iff.rfl

/-- Every cotorsion envelope is a strongly pure monomorphism. -/
theorem LinearMap.IsCotorsionEnvelope.isStronglyPureMono {u : M →ₗ[R] E}
    (hu : u.IsCotorsionEnvelope) : u.IsStronglyPureMono :=
  hu.1

/-- Every cotorsion envelope is an envelope with respect to `Module.IsCotorsion R`. -/
theorem LinearMap.IsCotorsionEnvelope.isEnvelope {u : M →ₗ[R] E}
    (hu : u.IsCotorsionEnvelope) : u.IsEnvelope (Module.IsCotorsion R) :=
  hu.2

/-- Every cotorsion envelope is left minimal. -/
theorem LinearMap.IsCotorsionEnvelope.isLeftMinimal {u : M →ₗ[R] E}
    (hu : u.IsCotorsionEnvelope) : u.IsLeftMinimal :=
  hu.2.isLeftMinimal

/-- For any cotorsion left `R`-module `E`, `LinearMap.id : E →ₗ[R] E` is a cotorsion envelope. -/
theorem LinearMap.isCotorsionEnvelope_id_of_isCotorsion (hE : Module.IsCotorsion R E) :
    (LinearMap.id : E →ₗ[R] E).IsCotorsionEnvelope :=
  ⟨LinearMap.isStronglyPureMono_id, LinearMap.isEnvelope_id hE⟩

/-- When `M` is nontrivial, `LinearMap.inl R M M` is not a cotorsion envelope. -/
theorem LinearMap.not_isCotorsionEnvelope_inl_of_nontrivial [Nontrivial M] :
    ¬ (LinearMap.inl R M M).IsCotorsionEnvelope :=
  fun h ↦ LinearMap.not_isEnvelope_inl_of_nontrivial h.isEnvelope

/-- When `M` is nontrivial, `0 : M →ₗ[R] N` is not a cotorsion envelope. -/
theorem LinearMap.not_isCotorsionEnvelope_zero_of_nontrivial [Nontrivial M] :
    ¬ (0 : M →ₗ[R] N).IsCotorsionEnvelope :=
  fun h ↦ LinearMap.not_isStronglyPureMono_zero_of_nontrivial h.isStronglyPureMono

end EnvelopesAndCotorsion

/-! ### 5. Division rings, commutative flatness bridge, and witnesses over `ℤ` and `ℚ` -/

section DivisionRingPureInjective

universe u

variable (K V : Type u) [DivisionRing K] [AddCommGroup V] [Module K V]

/-- Every module `V` over a division ring `K` is pure-injective. -/
theorem Module.isPureInjective_of_divisionRing : Module.IsPureInjective K V :=
  Module.Injective.isPureInjective

end DivisionRingPureInjective

section FlatnessBridge

universe u

variable {R M C : Type u} [CommRing R] [AddCommGroup M] [AddCommGroup C] [Module R M] [Module R C]

/-- Over a commutative ring `R`, a module `M` satisfies `Module.IsFlat R M` if and only if it
satisfies `Module.Flat R M`. -/
theorem Module.isFlat_iff_flat : Module.IsFlat R M ↔ Module.Flat R M := by
  refine ⟨fun h ↦ Module.Flat.of_forall_exists_factorization fun {l f x} hxf ↦ ?_,
    fun h P _ _ _ f ↦ @Module.Flat.exists_factorization_of_finitePresentation R M _ _ _ h P _ _ _ f⟩
  let K : Submodule R (Fin l →₀ R) := Submodule.span R {f}
  have hK : K ≤ LinearMap.ker x := (Submodule.span_singleton_le_iff_mem f _).mpr hxf
  have : Module.FinitePresentation R ((Fin l →₀ R) ⧸ K) := Module.finitePresentation_of_surjective
    K.mkQ K.mkQ_surjective (by simpa [K.ker_mkQ] using Submodule.fg_span_singleton f)
  obtain ⟨k, g, y, hgy⟩ := h (K.liftQ x hK)
  refine ⟨k, g.comp K.mkQ, y, by rw [← LinearMap.comp_assoc, ← hgy, Submodule.liftQ_mkQ], ?_⟩
  simp [K, (Submodule.Quotient.mk_eq_zero K).mpr (Submodule.mem_span_singleton_self f)]

/-- Over a commutative ring `R`, a module `C` is cotorsion if and only if every injective
`R`-linear map `i : A →ₗ[R] B` with `Module.Flat R (B ⧸ LinearMap.range i)` is `C`-injective. -/
theorem Module.isCotorsion_iff_flat :
    Module.IsCotorsion R C ↔
      ∀ ⦃A B : Type u⦄ [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
        (i : A →ₗ[R] B), Function.Injective i → Module.Flat R (B ⧸ LinearMap.range i) →
          i.IsRelInjective C := by
  simp only [Module.isCotorsion_iff, Module.isFlat_iff_flat]

end FlatnessBridge

section IntRatWitnesses

/-- Multiplication by `2` on `ℤ` is not relatively injective with respect to `ℤ`. -/
theorem LinearMap.not_isRelInjective_mulLeft_two_int :
    ¬ (LinearMap.mulLeft ℤ (2 : ℤ)).IsRelInjective ℤ := by
  intro hrel
  obtain ⟨h, hh⟩ := hrel LinearMap.id
  have h1 : h 2 = 1 := LinearMap.congr_fun hh 1
  have h2 : h 2 = 2 * h 1 := by simpa [zsmul_eq_mul] using h.map_smul (2 : ℤ) (1 : ℤ)
  omega

/-- Multiplication by `2` on `ℤ` does not have class relative injectivity with respect to any class
`P` of `ℤ`-modules containing `ℤ`. -/
theorem LinearMap.not_hasClassRelInjectivity_mulLeft_two_int
    {P : ∀ (C : Type) [AddCommGroup C] [Module ℤ C], Prop} (hZ : P ℤ) :
    ¬ (LinearMap.mulLeft ℤ (2 : ℤ)).HasClassRelInjectivity P :=
  fun h ↦ LinearMap.not_isRelInjective_mulLeft_two_int (h hZ)

/-- Multiplication by `2` on `ℤ` is not a `P`-preenvelope for any class `P` of `ℤ`-modules. -/
theorem LinearMap.not_isPreenvelope_mulLeft_two_int
    {P : ∀ (C : Type) [AddCommGroup C] [Module ℤ C], Prop} :
    ¬ (LinearMap.mulLeft ℤ (2 : ℤ)).IsPreenvelope P :=
  fun h ↦ LinearMap.not_hasClassRelInjectivity_mulLeft_two_int h.1 h.2

/-- Multiplication by `2` on `ℤ` does not satisfy `LinearMap.HasPureLiftingProperty`. -/
theorem LinearMap.not_hasPureLiftingProperty_mulLeft_two_int :
    ¬ (LinearMap.mulLeft ℤ (2 : ℤ)).HasPureLiftingProperty := by
  intro hpure
  obtain ⟨h₀, hh₀⟩ :=
    hpure (LinearMap.mulLeft ℤ (2 : ℤ)) LinearMap.id ⟨LinearMap.id, by ext; simp⟩
  have h1 : h₀ 2 = 1 := LinearMap.congr_fun hh₀ 1
  have h2 : h₀ 2 = 2 * h₀ 1 := by simpa [zsmul_eq_mul] using h₀.map_smul (2 : ℤ) (1 : ℤ)
  omega

/-- Multiplication by `2` on `ℤ` is not a pure monomorphism. -/
theorem LinearMap.not_isPureMono_mulLeft_two_int :
    ¬ (LinearMap.mulLeft ℤ (2 : ℤ)).IsPureMono :=
  fun h ↦ LinearMap.not_hasPureLiftingProperty_mulLeft_two_int h.2

/-- The rational numbers `ℚ` satisfy Govorov–Lazard flatness `Module.IsFlat ℤ ℚ` over `ℤ`. -/
theorem Module.isFlat_rat : Module.IsFlat ℤ ℚ :=
  Module.isFlat_iff_flat.mpr inferInstance

namespace Module

/-- The quotient `ℤ`-module `ℤ ⧸ Ideal.span {(2 : ℤ)}` is nontrivial. -/
scoped instance nontrivial_int_quotient_span_two : Nontrivial (ℤ ⧸ Ideal.span {(2 : ℤ)}) := by
  refine ⟨0, Submodule.Quotient.mk 1, fun h ↦ ?_⟩
  rcases Ideal.mem_span_singleton.mp ((Submodule.Quotient.mk_eq_zero _).mp h.symm) with ⟨k, hk⟩
  omega

end Module

/-- The nontrivial torsion `ℤ`-module `ℤ ⧸ Ideal.span {(2 : ℤ)}` does not satisfy
`Module.IsFlat ℤ`. -/
theorem Module.not_isFlat_int_quotient_span_two :
    ¬ Module.IsFlat ℤ (ℤ ⧸ Ideal.span {(2 : ℤ)}) := by
  intro hflat
  let I : Ideal ℤ := Ideal.span {(2 : ℤ)}
  have : Module.FinitePresentation ℤ (ℤ ⧸ I) := Module.finitePresentation_of_surjective
    I.mkQ I.mkQ_surjective (by simpa [I.ker_mkQ] using Submodule.fg_span_singleton (2 : ℤ))
  obtain ⟨k, g, h, hgh⟩ := hflat (LinearMap.id : (ℤ ⧸ I) →ₗ[ℤ] (ℤ ⧸ I))
  let q1 : ℤ ⧸ I := Submodule.Quotient.mk 1
  have h20 : q1 + q1 = 0 := by
    rw [← Submodule.Quotient.mk_add, Submodule.Quotient.mk_eq_zero]
    exact Ideal.mem_span_singleton_self 2
  have hg0 : g q1 = 0 := by
    ext i
    simp only [FunLike.coe_zero, Pi.zero_apply]
    have hadd := g.map_add q1 q1
    have hi : (g q1) i + (g q1) i = 0 := by
      have hc := congrArg (fun v : Fin k →₀ ℤ ↦ v i) (hadd.symm.trans (by rw [h20, map_zero]))
      simpa only [FunLike.coe_add, Pi.add_apply, FunLike.coe_zero, Pi.zero_apply] using hc
    omega
  have h10 : q1 = 0 := by
    have h1 := LinearMap.congr_fun hgh q1
    rwa [LinearMap.id_apply, LinearMap.comp_apply, hg0, map_zero] at h1
  rcases Ideal.mem_span_singleton.mp ((Submodule.Quotient.mk_eq_zero I).mp h10) with ⟨c, hc⟩
  omega

/-- Kernel of the canonical free `ℤ`-linear presentation `(ℚ →₀ ℤ) →ₗ[ℤ] ℚ`. -/
noncomputable def Module.ratPresentationKer : Submodule ℤ (ℚ →₀ ℤ) :=
  LinearMap.ker (Finsupp.linearCombination ℤ (id : ℚ → ℚ))

/-- Definitional expansion of `Module.ratPresentationKer`. -/
theorem Module.ratPresentationKer_def :
    Module.ratPresentationKer = LinearMap.ker (Finsupp.linearCombination ℤ (id : ℚ → ℚ)) :=
  rfl

/-- Membership characterization for `Module.ratPresentationKer`. -/
@[simp, grind =]
theorem Module.mem_ratPresentationKer_iff (x : ℚ →₀ ℤ) :
    x ∈ Module.ratPresentationKer ↔ Finsupp.linearCombination ℤ (id : ℚ → ℚ) x = 0 :=
  Iff.rfl

namespace Module

/-- The relation submodule `Module.ratPresentationKer` is nontrivial. -/
scoped instance nontrivial_ratPresentationKer : Nontrivial Module.ratPresentationKer := by
  refine ⟨0, ⟨Finsupp.single (0 : ℚ) 1, by simp⟩, fun h ↦ ?_⟩
  have h0 := congrArg (fun x : Module.ratPresentationKer ↦ (x : ℚ →₀ ℤ) 0) h
  simp at h0

end Module

/-- The nontrivial `ℤ`-module `Module.ratPresentationKer` is not cotorsion. -/
theorem Module.not_isCotorsion_ratPresentationKer :
    ¬ Module.IsCotorsion ℤ Module.ratPresentationKer := by
  intro hcot
  let π : (ℚ →₀ ℤ) →ₗ[ℤ] ℚ := Finsupp.linearCombination ℤ id
  have hπ : Function.Surjective π := fun q ↦ ⟨Finsupp.single q 1, by simp [π]⟩
  have hflat : Module.Flat ℤ ((ℚ →₀ ℤ) ⧸ LinearMap.range Module.ratPresentationKer.subtype) := by
    rw [Submodule.range_subtype, Module.ratPresentationKer_def]
    exact Module.Flat.of_linearEquiv (π.quotKerEquivOfSurjective hπ)
  obtain ⟨r, hr⟩ := (Module.isCotorsion_iff_flat.mp hcot) Module.ratPresentationKer.subtype
    (Submodule.injective_subtype _) hflat LinearMap.id
  let p : (ℚ →₀ ℤ) →ₗ[ℤ] (ℚ →₀ ℤ) := LinearMap.id - Module.ratPresentationKer.subtype.comp r
  have hp_ker : LinearMap.ker π ≤ LinearMap.ker p := fun x hx ↦ by
    have hrx : (r x : ℚ →₀ ℤ) = x := congrArg Subtype.val (LinearMap.congr_fun hr ⟨x, hx⟩)
    simp only [p, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply,
      Submodule.coe_subtype, hrx, sub_self]
  let s : ℚ →ₗ[ℤ] (ℚ →₀ ℤ) :=
    ((LinearMap.ker π).liftQ p hp_ker).comp (π.quotKerEquivOfSurjective hπ).symm.toLinearMap
  have hs0 : s = 0 := by
    ext q t
    by_contra hm
    let n : ℕ := ((s q) t).natAbs + 1
    have hn : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
    have hq : (n : ℤ) • (q / (n : ℚ)) = q := by simp [zsmul_eq_mul, mul_div_cancel₀ _ hn]
    have hs := congrArg (fun v : ℚ →₀ ℤ ↦ v t) (s.map_smul (n : ℤ) (q / (n : ℚ)))
    rw [hq] at hs
    have hmul : (s q) t = (n : ℤ) * (s (q / (n : ℚ)) t) := by simpa [zsmul_eq_mul] using hs
    have habs : ((s q) t).natAbs = n * (s (q / (n : ℚ)) t).natAbs := by
      simpa [Int.natAbs_mul] using congrArg Int.natAbs hmul
    rcases Nat.eq_zero_or_pos (s (q / (n : ℚ)) t).natAbs with hz | hpos
    · rw [hz, mul_zero] at habs
      exact hm (Int.natAbs_eq_zero.mp habs)
    · have hle : n ≤ ((s q) t).natAbs := habs ▸ Nat.le_mul_of_pos_right n hpos
      omega
  have h1 : π (s 1) = 1 := by
    have hq : (π.quotKerEquivOfSurjective hπ).symm 1 =
        Submodule.Quotient.mk (Finsupp.single (1 : ℚ) 1) :=
      (π.quotKerEquivOfSurjective hπ).injective (by simp [π])
    have hs1 : s 1 = p (Finsupp.single (1 : ℚ) 1) := by simp [s, hq]
    have hrk : π (Module.ratPresentationKer.subtype (r (Finsupp.single (1 : ℚ) 1))) = 0 :=
      (r (Finsupp.single (1 : ℚ) 1)).property
    rw [hs1, LinearMap.sub_apply, map_sub, LinearMap.id_apply, LinearMap.comp_apply, hrk, sub_zero]
    simp [π]
  rw [hs0] at h1
  simp at h1

/-- The nontrivial `ℤ`-module `Module.ratPresentationKer` is not pure-injective. -/
theorem Module.not_isPureInjective_ratPresentationKer :
    ¬ Module.IsPureInjective ℤ Module.ratPresentationKer :=
  fun h ↦ Module.not_isCotorsion_ratPresentationKer h.isCotorsion

end IntRatWitnesses
