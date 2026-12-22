module

public import PaperLib.AlgebraicGeometry.RegularLocus.Basic

import TauCeti.RingTheory.RegularLocalRing.Smooth

/-!
# Openness of the regular locus and the J-conditions

Unlike smoothness of a finitely presented morphism, regularity of stalks is not automatically an
open condition in the Zariski topology. Following Grothendieck (EGA $\mathrm{IV}_2$, §6.12; Stacks
Project, Section 15.48), this module formalizes the openness hierarchy J-0, J-1, and J-2 for
arbitrary (not necessarily Noetherian) commutative rings, globalizes the J-2 condition to schemes,
and constructs an explicit non-open regular locus counterexample on the subring of eventually
rational-constant sequences in the dual numbers $\mathbb{Q}[\varepsilon]/(\varepsilon^2)$.

## Main declarations

* `TauCeti.Excellence.IsJ0`, `TauCeti.Excellence.IsJ1`,
  `PaperLib.AlgebraicGeometry.RegularLocus.IsJ2`: the conditions
  J-0 (existence of a nonempty open subset inside `regularLocus R`), J-1 (openness of
  `regularLocus R`), and J-2 (openness of `regularLocus S` for every finite-type `R`-algebra `S`),
  together with `@[simp, grind =]` characterizations `TauCeti.Excellence.isJ0_iff`,
  `TauCeti.Excellence.isJ1_iff`, `PaperLib.AlgebraicGeometry.RegularLocus.isJ2_iff`,
  `TauCeti.Excellence.isJ2_def`, and
  universe-polymorphic permanence `PaperLib.AlgebraicGeometry.RegularLocus.IsJ2.isJ1_of_finiteType`
  and
  `TauCeti.Excellence.isJ2_iff_forall_finiteType`.
* `TauCeti.Excellence.IsJ0.of_ringEquiv`, `TauCeti.Excellence.IsJ1.of_ringEquiv`,
  `PaperLib.AlgebraicGeometry.RegularLocus.IsJ2.of_ringEquiv`, `RingEquiv.isJ0_iff`,
  `RingEquiv.isJ1_iff`,
  `RingEquiv.isJ2_iff`: invariance of J-0, J-1, and J-2 under ring isomorphisms.
* `TauCeti.Excellence.IsJ1.of_isRegularRing`, `TauCeti.Excellence.IsJ1.of_isArtinianRing`,
  `TauCeti.Excellence.IsJ0.of_isJ1_of_isReduced`, `TauCeti.Excellence.not_isJ0_trivSqZeroExt`,
  `TauCeti.Excellence.isJ1_trivSqZeroExt`, `TauCeti.Excellence.isJ2_trivSqZeroExt_of_perfectField`,
  `TauCeti.Excellence.IsJ1.of_isLocalRing_of_krullDimLE_one`: elementary instances, dual-number
  separation of J-1/J-2 from J-0, and openness of the regular locus for reduced local rings of Krull
  dimension at most one.
* `PaperLib.AlgebraicGeometry.RegularLocus.IsJ2.toIsJ1`,
  `PaperLib.AlgebraicGeometry.RegularLocus.IsJ2.of_finiteType`,
  `PaperLib.AlgebraicGeometry.RegularLocus.IsJ2.quotient`,
  `PaperLib.AlgebraicGeometry.RegularLocus.IsJ2.mvPolynomial`,
  `PaperLib.AlgebraicGeometry.RegularLocus.IsJ2.polynomial`,
  `PaperLib.AlgebraicGeometry.RegularLocus.IsJ2.of_isLocalization`,
  `PaperLib.AlgebraicGeometry.RegularLocus.IsJ2.localization`,
  `PaperLib.AlgebraicGeometry.RegularLocus.IsJ2.of_perfectField`,
  `PaperLib.AlgebraicGeometry.RegularLocus.IsJ2.of_essFiniteType_of_perfectField`: stability of J-2
  under finite-type
  algebras, quotients, polynomial rings, arbitrary localizations, and algebras essentially of finite
  type over perfect fields.
* `TauCeti.Excellence.isJ1_iff_of_span_eq_top` and `TauCeti.Excellence.isJ2_iff_of_span_eq_top`:
  Zariski locality of J-1 and J-2 on principal open covers of `Spec R`.
* `AlgebraicGeometry.IsJ2Scheme`, `AlgebraicGeometry.isJ2Scheme_iff`,
  `AlgebraicGeometry.IsJ2Scheme.isOpen_regularLocus`, `AlgebraicGeometry.isJ2Scheme_Spec_iff`,
  `AlgebraicGeometry.IsJ2Scheme.of_isOpenImmersion`, `AlgebraicGeometry.IsJ2Scheme.opens`,
  `AlgebraicGeometry.isJ2Scheme_iff_openCover`,
  `AlgebraicGeometry.IsJ2Scheme.of_locallyOfFiniteType`, and
  `AlgebraicGeometry.Scheme.Hom.isOpen_regularLocus_of_isJ2Scheme`: J-2 schemes, openness of their
  regular locus, affine/open-cover locality, and permanence under morphisms locally of finite type.
* `TauCeti.Excellence.eventuallyConstDualSubring`,
  `TauCeti.Excellence.not_isOpen_regularLocus_eventuallyConstDualSubring`,
  `TauCeti.Excellence.exists_nontrivial_not_isOpen_regularLocus`,
  `TauCeti.Excellence.exists_nontrivial_not_isJ1`,
  `TauCeti.Excellence.exists_nontrivial_not_isJ2`,
  `AlgebraicGeometry.Scheme.exists_nonempty_not_isOpen_regularLocus`, and
  `AlgebraicGeometry.exists_nonempty_not_isJ2Scheme`: explicit counterexample and non-vacuity /
  non-tautology witnesses.
-/

public section

universe u v

namespace TauCeti.Excellence

section JConditions

/-- A commutative ring `R` satisfies Grothendieck's condition *J-0* if `regularLocus R` contains a
nonempty Zariski-open subset of `PrimeSpectrum R`. -/
class IsJ0 (R : Type u) [CommRing R] : Prop where
  /-- Existence of a nonempty open subset of `Spec R` contained in `regularLocus R`. -/
  exists_isOpen_nonempty_subset_regularLocus :
    ∃ U : Set (PrimeSpectrum R), IsOpen U ∧ U.Nonempty ∧ U ⊆ regularLocus R

@[simp, grind =]
theorem isJ0_iff (R : Type u) [CommRing R] :
    IsJ0 R ↔ ∃ U : Set (PrimeSpectrum R), IsOpen U ∧ U.Nonempty ∧ U ⊆ regularLocus R :=
  ⟨fun ⟨h⟩ ↦ h, fun h ↦ ⟨h⟩⟩

/-- A commutative ring `R` satisfies Grothendieck's condition *J-1* if its regular locus
`regularLocus R` is open in `PrimeSpectrum R`. -/
class IsJ1 (R : Type u) [CommRing R] : Prop where
  /-- Openness of `regularLocus R` in the Zariski topology on `PrimeSpectrum R`. -/
  isOpen_regularLocus : IsOpen (regularLocus R)

@[simp, grind =]
theorem isJ1_iff (R : Type u) [CommRing R] : IsJ1 R ↔ IsOpen (regularLocus R) :=
  ⟨fun ⟨h⟩ ↦ h, fun h ↦ ⟨h⟩⟩

/-- A commutative ring `R` satisfies Grothendieck's condition *J-2* if every finite-type
`R`-algebra `S` has open regular locus in `PrimeSpectrum S`. The class field quantifies over
`S : Type u`; `IsJ2.isJ1_of_finiteType` extends this to finite-type `R`-algebras in any universe. -/
class _root_.PaperLib.AlgebraicGeometry.RegularLocus.IsJ2 (R : Type u) [CommRing R] : Prop where
  /-- Every finite-type `R`-algebra in the universe of `R` has open regular locus. -/
  isOpen_regularLocus_of_finiteType_univ (S : Type u) [CommRing S] [Algebra R S]
    [Algebra.FiniteType R S] : IsOpen (regularLocus S)

/-- Unfolded characterization of `IsJ2` in terms of openness of `regularLocus S` for finite-type
`R`-algebras in `Type u`. -/
theorem isJ2_def (R : Type u) [CommRing R] :
    PaperLib.AlgebraicGeometry.RegularLocus.IsJ2 R ↔
      ∀ (S : Type u) [CommRing S] [Algebra R S] [Algebra.FiniteType R S],
        IsOpen (regularLocus S) :=
  ⟨fun ⟨h⟩ ↦ h, fun h ↦ ⟨h⟩⟩

/-- Universe-polymorphic permanence of `IsJ2`: if `R` is J-2, then every finite-type `R`-algebra
`S` in an arbitrary universe `Type v` is J-1. -/
theorem _root_.PaperLib.AlgebraicGeometry.RegularLocus.IsJ2.isJ1_of_finiteType {R : Type u}
  [CommRing R] [PaperLib.AlgebraicGeometry.RegularLocus.IsJ2 R] (S : Type v) [CommRing S]
    [Algebra R S] [Algebra.FiniteType R S] : IsJ1 S := by
  obtain ⟨n, φ, hφ⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp ‹_›
  let Q := MvPolynomial (Fin n) R ⧸ RingHom.ker φ.toRingHom
  have
    hQ :
    IsOpen
    (regularLocus
    Q) := PaperLib.AlgebraicGeometry.RegularLocus.IsJ2.isOpen_regularLocus_of_finiteType_univ (R :=
    R) Q
  let e : Q ≃+* S := RingHom.quotientKerEquivOfSurjective hφ
  rw [isJ1_iff, ← regularLocus_ringEquiv e]
  exact hQ.preimage (PrimeSpectrum.continuous_comap _)

@[simp, grind =]
theorem _root_.PaperLib.AlgebraicGeometry.RegularLocus.isJ2_iff (R : Type u) [CommRing R] :
    PaperLib.AlgebraicGeometry.RegularLocus.IsJ2 R ↔ ∀ (S : Type u) [CommRing S] [Algebra R S]
      [Algebra.FiniteType R S], IsJ1 S := by
  simp_rw [isJ2_def, isJ1_iff]

end JConditions

section BasicProperties

/-- Being J-0 is invariant under ring isomorphisms. -/
theorem IsJ0.of_ringEquiv {R : Type u} {S : Type v} [CommRing R] [CommRing S] [IsJ0 R]
    (e : R ≃+* S) : IsJ0 S := by
  obtain ⟨U, hUo, hUne, hUsub⟩ := (isJ0_iff R).mp ‹_›
  refine (isJ0_iff S).mpr ⟨PrimeSpectrum.comap (e : R →+* S) ⁻¹' U,
    hUo.preimage (PrimeSpectrum.continuous_comap _), ?_, ?_⟩
  · obtain ⟨x, hx⟩ := hUne
    refine ⟨PrimeSpectrum.comap (e.symm : S →+* R) x, ?_⟩
    rw [Set.mem_preimage, ← PrimeSpectrum.comap_comp_apply]
    simpa using hx
  · rw [← regularLocus_ringEquiv e]
    exact Set.preimage_mono hUsub

theorem _root_.RingEquiv.isJ0_iff {R : Type u} {S : Type v} [CommRing R] [CommRing S]
    (e : R ≃+* S) : IsJ0 R ↔ IsJ0 S :=
  ⟨fun _ ↦ IsJ0.of_ringEquiv e, fun _ ↦ IsJ0.of_ringEquiv e.symm⟩

/-- Being J-1 is invariant under ring isomorphisms. -/
theorem IsJ1.of_ringEquiv {R : Type u} {S : Type v} [CommRing R] [CommRing S] [IsJ1 R]
    (e : R ≃+* S) : IsJ1 S := by
  rw [isJ1_iff, ← regularLocus_ringEquiv e]
  exact ((isJ1_iff R).mp ‹_›).preimage (PrimeSpectrum.continuous_comap _)

theorem _root_.RingEquiv.isJ1_iff {R : Type u} {S : Type v} [CommRing R] [CommRing S]
    (e : R ≃+* S) : IsJ1 R ↔ IsJ1 S :=
  ⟨fun _ ↦ IsJ1.of_ringEquiv e, fun _ ↦ IsJ1.of_ringEquiv e.symm⟩

/-- Being J-2 is invariant under ring isomorphisms. -/
theorem _root_.PaperLib.AlgebraicGeometry.RegularLocus.IsJ2.of_ringEquiv {R : Type u} {S : Type v}
  [CommRing R] [CommRing S] [PaperLib.AlgebraicGeometry.RegularLocus.IsJ2 R]
    (e : R ≃+* S) : PaperLib.AlgebraicGeometry.RegularLocus.IsJ2 S := by
  refine (PaperLib.AlgebraicGeometry.RegularLocus.isJ2_iff S).mpr fun T _ _ _ ↦ ?_
  let : Algebra R S := RingHom.toAlgebra e.toRingHom
  let : Algebra R T := RingHom.toAlgebra ((algebraMap S T).comp e.toRingHom)
  have : IsScalarTower R S T := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have hRS : Algebra.FiniteType R S :=
    Algebra.FiniteType.of_surjective (Algebra.ofId R S) e.surjective
  have : Algebra.FiniteType R T := Algebra.FiniteType.trans hRS inferInstance
  exact PaperLib.AlgebraicGeometry.RegularLocus.IsJ2.isJ1_of_finiteType (R := R) T

theorem _root_.RingEquiv.isJ2_iff {R : Type u} {S : Type v} [CommRing R] [CommRing S]
    (e : R ≃+* S) : PaperLib.AlgebraicGeometry.RegularLocus.IsJ2 R
      ↔ PaperLib.AlgebraicGeometry.RegularLocus.IsJ2 S :=
  ⟨fun _ ↦ PaperLib.AlgebraicGeometry.RegularLocus.IsJ2.of_ringEquiv e, fun _ ↦
    PaperLib.AlgebraicGeometry.RegularLocus.IsJ2.of_ringEquiv e.symm⟩

/-- Universe-lifted characterization of `IsJ2`: `R` is J-2 if and only if every finite-type
`R`-algebra in `Type (max u v)` is J-1. -/
theorem isJ2_iff_forall_finiteType (R : Type u) [CommRing R] :
    PaperLib.AlgebraicGeometry.RegularLocus.IsJ2 R ↔
      ∀ (S : Type (max u v)) [CommRing S] [Algebra R S] [Algebra.FiniteType R S], IsJ1 S := by
  refine ⟨fun _ S _ _ _ ↦ PaperLib.AlgebraicGeometry.RegularLocus.IsJ2.isJ1_of_finiteType (R :=
    R) S,
    fun h ↦ (PaperLib.AlgebraicGeometry.RegularLocus.isJ2_iff R).mpr fun S _ _ hft ↦ ?_⟩
  let e : S ≃ₐ[R] ULift.{v, u} S := ULift.algEquiv.symm
  have : Algebra.FiniteType R (ULift.{v, u} S) := Algebra.FiniteType.equiv hft e
  have : IsJ1 (ULift.{v, u} S) := h (ULift.{v, u} S)
  exact IsJ1.of_ringEquiv e.symm.toRingEquiv

/-- Every regular ring is J-1, since its regular locus is all of `Spec R`. -/
instance IsJ1.of_isRegularRing {R : Type u} [CommRing R] [IsRegularRing R] : IsJ1 R := by
  rw [isJ1_iff, regularLocus_eq_univ]
  exact isOpen_univ

/-- Every Artinian commutative ring is J-1, since `PrimeSpectrum R` carries the discrete
topology. -/
instance IsJ1.of_isArtinianRing {R : Type u} [CommRing R] [IsArtinianRing R] : IsJ1 R := by
  rw [isJ1_iff]
  exact isOpen_discrete _

private lemma mem_regularLocus_of_mem_minimalPrimes {R : Type u} [CommRing R] [IsReduced R]
    {q : Ideal R} (hq : q ∈ minimalPrimes R) :
    (⟨q, hq.isPrime⟩ : PrimeSpectrum R) ∈ regularLocus R := by
  have : q.IsPrime := hq.isPrime
  rw [mem_regularLocus]
  let S := Localization.AtPrime q
  have : Subsingleton (PrimeSpectrum S) :=
    IsLocalization.subsingleton_primeSpectrum_of_mem_minimalPrimes q hq S
  have hm : IsLocalRing.maximalIdeal S = ⊥ := by
    rw [← nilradical_eq_bot_iff.mpr (inferInstance : IsReduced S), nilradical,
      Ideal.radical_eq_sInf]
    refine le_antisymm ?_ (sInf_le ⟨bot_le, inferInstance⟩)
    refine le_sInf fun P ⟨_, hP⟩ ↦ ?_
    have heq : (⟨P, hP⟩ : PrimeSpectrum S) = ⟨IsLocalRing.maximalIdeal S, inferInstance⟩ :=
      Subsingleton.elim _ _
    exact (congrArg PrimeSpectrum.asIdeal heq).ge
  let : Field S := (IsLocalRing.isField_iff_maximalIdeal_eq.mpr hm).toField
  infer_instance

/-- Every nontrivial reduced J-1 commutative ring is J-0: `Spec R` contains a minimal prime, which
lies in the open set `regularLocus R`. -/
theorem IsJ0.of_isJ1_of_isReduced {R : Type u} [CommRing R] [Nontrivial R] [IsReduced R]
    [IsJ1 R] : IsJ0 R := by
  obtain ⟨q, hq⟩ := Ideal.nonempty_minimalPrimes (bot_ne_top : (⊥ : Ideal R) ≠ ⊤)
  exact (isJ0_iff R).mpr ⟨regularLocus R, IsJ1.isOpen_regularLocus,
    ⟨⟨q, hq.isPrime⟩, mem_regularLocus_of_mem_minimalPrimes hq⟩, Set.Subset.rfl⟩

/-- The ring of dual numbers `k[ε]/(ε²)` over any commutative ring `k` is not J-0, as its regular
locus is empty. -/
theorem not_isJ0_trivSqZeroExt (k : Type u) [CommRing k] : ¬ IsJ0 (TrivSqZeroExt k k) := by
  rw [isJ0_iff, regularLocus_trivSqZeroExt_eq_empty]
  rintro ⟨U, -, hne, hsub⟩
  exact hne.ne_empty (Set.subset_empty_iff.mp hsub)

/-- The ring of dual numbers `k[ε]/(ε²)` over any commutative ring `k` is J-1, since its regular
locus is the empty set. -/
instance isJ1_trivSqZeroExt (k : Type u) [CommRing k] : IsJ1 (TrivSqZeroExt k k) := by
  rw [isJ1_iff, regularLocus_trivSqZeroExt_eq_empty]
  exact isOpen_empty

/-- Every reduced local ring of Krull dimension at most one is J-1: its regular locus is either the
entire spectrum or the complement of the closed point. -/
theorem IsJ1.of_isLocalRing_of_krullDimLE_one {R : Type u} [CommRing R] [IsLocalRing R]
    [IsReduced R] [Ring.KrullDimLE 1 R] : IsJ1 R := by
  rw [isJ1_iff]
  by_cases hm : IsLocalRing.closedPoint R ∈ regularLocus R
  · have huniv : regularLocus R = Set.univ := by
      rw [regularLocus_eq_univ_iff_forall_isMaximal]
      intro m hmax
      obtain rfl : m = IsLocalRing.maximalIdeal R := IsLocalRing.eq_maximalIdeal hmax
      exact mem_regularLocus.mp hm
    rw [huniv]
    exact isOpen_univ
  · suffices regularLocus R = {IsLocalRing.closedPoint R}ᶜ by
      rw [this]
      exact (IsLocalRing.isClosed_singleton_closedPoint (R := R)).isOpen_compl
    ext p
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
    refine ⟨fun hp hpeq ↦ hm (hpeq ▸ hp), fun hpne ↦ ?_⟩
    rcases Ring.krullDimLE_one_iff.mp ‹_› p.asIdeal p.isPrime with hpmin | hpmax
    · exact mem_regularLocus_of_mem_minimalPrimes hpmin
    · exact absurd (PrimeSpectrum.ext (IsLocalRing.eq_maximalIdeal hpmax)) hpne

end BasicProperties

section Stability

/-- Every J-2 commutative ring is J-1 (taking `S = R`). -/
instance _root_.PaperLib.AlgebraicGeometry.RegularLocus.IsJ2.toIsJ1 {R : Type u} [CommRing R]
  [PaperLib.AlgebraicGeometry.RegularLocus.IsJ2 R] : IsJ1 R :=
  PaperLib.AlgebraicGeometry.RegularLocus.IsJ2.isJ1_of_finiteType (R := R) R

/-- Every finite-type algebra over a J-2 commutative ring is J-2. -/
theorem _root_.PaperLib.AlgebraicGeometry.RegularLocus.IsJ2.of_finiteType {R : Type u} {A : Type v}
  [CommRing R] [CommRing A] [Algebra R A]
    [Algebra.FiniteType R A] [PaperLib.AlgebraicGeometry.RegularLocus.IsJ2 R] :
      PaperLib.AlgebraicGeometry.RegularLocus.IsJ2 A := by
  refine (PaperLib.AlgebraicGeometry.RegularLocus.isJ2_iff A).mpr fun B _ _ _ ↦ ?_
  let : Algebra R B := RingHom.toAlgebra ((algebraMap A B).comp (algebraMap R A))
  have : IsScalarTower R A B := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : Algebra.FiniteType R B :=
    Algebra.FiniteType.trans (R := R) (S := A) inferInstance inferInstance
  exact PaperLib.AlgebraicGeometry.RegularLocus.IsJ2.isJ1_of_finiteType (R := R) B

/-- Every quotient ring `R ⧸ I` of a J-2 commutative ring `R` is J-2. -/
instance _root_.PaperLib.AlgebraicGeometry.RegularLocus.IsJ2.quotient {R : Type u} [CommRing R]
  [PaperLib.AlgebraicGeometry.RegularLocus.IsJ2 R] (I : Ideal R) :
    PaperLib.AlgebraicGeometry.RegularLocus.IsJ2 (R ⧸ I) :=
  PaperLib.AlgebraicGeometry.RegularLocus.IsJ2.of_finiteType (R := R)

/-- Every multivariate polynomial ring in finitely many variables over a J-2 commutative ring is
J-2. -/
instance _root_.PaperLib.AlgebraicGeometry.RegularLocus.IsJ2.mvPolynomial {R : Type u} {σ : Type v}
  [CommRing R] [Finite σ] [PaperLib.AlgebraicGeometry.RegularLocus.IsJ2 R] :
    PaperLib.AlgebraicGeometry.RegularLocus.IsJ2 (MvPolynomial σ R) :=
  PaperLib.AlgebraicGeometry.RegularLocus.IsJ2.of_finiteType (R := R)

/-- The univariate polynomial ring `Polynomial R` over a J-2 commutative ring `R` is J-2. -/
instance _root_.PaperLib.AlgebraicGeometry.RegularLocus.IsJ2.polynomial {R : Type u} [CommRing R]
  [PaperLib.AlgebraicGeometry.RegularLocus.IsJ2 R] : PaperLib.AlgebraicGeometry.RegularLocus.IsJ2
    (Polynomial R) :=
  PaperLib.AlgebraicGeometry.RegularLocus.IsJ2.of_finiteType (R := R)

/-- Every localization `S = M⁻¹R` of a J-2 commutative ring `R` at a multiplicative submonoid `M`
is J-2 (without any Noetherian hypothesis on `R`). -/
theorem _root_.PaperLib.AlgebraicGeometry.RegularLocus.IsJ2.of_isLocalization {R : Type u}
  [CommRing R] [PaperLib.AlgebraicGeometry.RegularLocus.IsJ2 R] (M : Submonoid R) (S : Type v)
    [CommRing S] [Algebra R S] [IsLocalization M S] : PaperLib.AlgebraicGeometry.RegularLocus.IsJ2 S
      := by
  refine (PaperLib.AlgebraicGeometry.RegularLocus.isJ2_iff S).mpr fun B _ _ _ ↦ ?_
  classical
  obtain ⟨n, π, hπ⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp
    (inferInstance : Algebra.FiniteType S B)
  let ι : MvPolynomial (Fin n) R →+* MvPolynomial (Fin n) S := MvPolynomial.map (algebraMap R S)
  let ψ : MvPolynomial (Fin n) R →+* B := π.toRingHom.comp ι
  let A := MvPolynomial (Fin n) R ⧸ RingHom.ker ψ
  let φbar : A →+* B := Ideal.Quotient.lift (RingHom.ker ψ) ψ fun _ hx ↦ hx
  have hφinj : Function.Injective φbar := RingHom.kerLift_injective ψ
  let : Algebra A B := φbar.toAlgebra
  have hC : ∀ r : R, φbar (Ideal.Quotient.mk (RingHom.ker ψ) (MvPolynomial.C r)) =
      π (MvPolynomial.C (algebraMap R S r)) := fun r ↦ by
    change ψ (MvPolynomial.C r) = π (MvPolynomial.C (algebraMap R S r))
    simp [ψ, ι]
  have hloc : IsLocalization (Algebra.algebraMapSubmonoid A M) B := by
    rw [isLocalization_iff]
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨_, m, hm, rfl⟩
      have hmS : IsUnit (algebraMap R S m) := IsLocalization.map_units S ⟨m, hm⟩
      have hcomm : algebraMap A B (algebraMap R A m) = algebraMap S B (algebraMap R S m) := by
        change φbar (Ideal.Quotient.mk _ (MvPolynomial.C m)) = algebraMap S B (algebraMap R S m)
        rw [hC m, ← MvPolynomial.algebraMap_eq, π.commutes]
      rw [hcomm]
      exact hmS.map (algebraMap S B)
    · intro b
      obtain ⟨Q, rfl⟩ := hπ b
      obtain ⟨m, hm⟩ := IsLocalization.exist_integer_multiples M Q.support fun d ↦ Q.coeff d
      choose! c hc using hm
      let P : MvPolynomial (Fin n) R := ∑ d ∈ Q.support, MvPolynomial.monomial d (c d)
      have hιP : ι P = MvPolynomial.C (algebraMap R S m.val) * Q := by
        ext d
        rw [MvPolynomial.coeff_map, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_sum]
        simp_rw [MvPolynomial.coeff_monomial]
        rw [Finset.sum_ite_eq]
        split_ifs with hd
        · rw [hc d hd, Algebra.smul_def]
        · rw [MvPolynomial.notMem_support_iff.mp hd, map_zero, mul_zero]
      refine ⟨(Ideal.Quotient.mk (RingHom.ker ψ) P,
        ⟨algebraMap R A m.val, m.val, m.property, rfl⟩), ?_⟩
      change π Q * φbar (Ideal.Quotient.mk _ (MvPolynomial.C m.val)) =
        φbar (Ideal.Quotient.mk _ P)
      have hP : φbar (Ideal.Quotient.mk _ P) = π (ι P) := rfl
      rw [hC m.val, hP, hιP, map_mul, mul_comm]
    · intro x y hxy
      exact ⟨1, by simp [hφinj hxy]⟩
  have : IsJ1 A := PaperLib.AlgebraicGeometry.RegularLocus.IsJ2.isJ1_of_finiteType (R := R) A
  rw [isJ1_iff, ← Submonoid.preimage_comap_regularLocus (Algebra.algebraMapSubmonoid A M)]
  exact IsJ1.isOpen_regularLocus.preimage (PrimeSpectrum.continuous_comap _)

/-- The localization `Localization M` of a J-2 commutative ring `R` is J-2. -/
instance _root_.PaperLib.AlgebraicGeometry.RegularLocus.IsJ2.localization {R : Type u} [CommRing R]
  [PaperLib.AlgebraicGeometry.RegularLocus.IsJ2 R] (M : Submonoid R) :
    PaperLib.AlgebraicGeometry.RegularLocus.IsJ2 (Localization M) :=
  PaperLib.AlgebraicGeometry.RegularLocus.IsJ2.of_isLocalization M (Localization M)

/-- Every perfect field is J-2: for any finite-type `k`-algebra `S`, its regular locus coincides
with `Algebra.smoothLocus k S`, which is open. -/
instance _root_.PaperLib.AlgebraicGeometry.RegularLocus.IsJ2.of_perfectField (k : Type u) [Field k]
  [PerfectField k] : PaperLib.AlgebraicGeometry.RegularLocus.IsJ2 k := by
  refine (isJ2_def k).mpr fun S _ _ _ ↦ ?_
  have : Algebra.FinitePresentation k S := Algebra.FinitePresentation.of_finiteType.mp inferInstance
  rw [regularLocus_eq_smoothLocus k]
  exact Algebra.isOpen_smoothLocus

/-- Over a perfect field `k`, the ring of dual numbers `k[ε]/(ε²)` is J-2 (even though it is not
J-0). -/
instance isJ2_trivSqZeroExt_of_perfectField (k : Type u) [Field k] [PerfectField k] :
    PaperLib.AlgebraicGeometry.RegularLocus.IsJ2 (TrivSqZeroExt k k) := by
  have : Module.Finite k (TrivSqZeroExt k k) := inferInstanceAs (Module.Finite k (k × k))
  exact PaperLib.AlgebraicGeometry.RegularLocus.IsJ2.of_finiteType (R := k)

/-- Every algebra essentially of finite type over a perfect field is J-2. -/
theorem _root_.PaperLib.AlgebraicGeometry.RegularLocus.IsJ2.of_essFiniteType_of_perfectField
  (k : Type u) [Field k] [PerfectField k]
    (A : Type v) [CommRing A] [Algebra k A] [Algebra.EssFiniteType k A] :
      PaperLib.AlgebraicGeometry.RegularLocus.IsJ2 A := by
  obtain ⟨S₀, M, hft, hloc⟩ :=
    (Algebra.essFiniteType_iff_exists_subalgebra (R := k) (S := A)).mp ‹_›
  have
    : PaperLib.AlgebraicGeometry.RegularLocus.IsJ2
    S₀ := PaperLib.AlgebraicGeometry.RegularLocus.IsJ2.of_finiteType (R := k)
  exact PaperLib.AlgebraicGeometry.RegularLocus.IsJ2.of_isLocalization M A

/-- **Zariski locality of J-1**: if a set `t ⊆ R` generates the unit ideal, then `R` is J-1 if and
only if `Localization.Away f` is J-1 for every `f ∈ t`. -/
theorem isJ1_iff_of_span_eq_top {R : Type u} [CommRing R] {t : Set R} (ht : Ideal.span t = ⊤) :
    IsJ1 R ↔ ∀ f ∈ t, IsJ1 (Localization.Away f) := by
  refine ⟨fun _ f _ ↦ by
    rw [isJ1_iff, ← Submonoid.preimage_comap_regularLocus (.powers f)]
    exact IsJ1.isOpen_regularLocus.preimage (PrimeSpectrum.continuous_comap _), fun h ↦ ?_⟩
  rw [isJ1_iff]
  have hcov : (⋃ i : t, (PrimeSpectrum.basicOpen (i : R) : Set (PrimeSpectrum R))) = Set.univ := by
    have htop : (⨆ i : t, PrimeSpectrum.basicOpen (i : R)) = ⊤ := by
      rw [PrimeSpectrum.iSup_basicOpen_eq_top_iff, Subtype.range_coe_subtype, Set.ofPred_mem_eq]
      exact ht
    simpa [TopologicalSpace.Opens.coe_iSup] using congrArg SetLike.coe htop
  have heq : regularLocus R =
      ⋃ i : t, PrimeSpectrum.comap (algebraMap R (Localization.Away (i : R))) ''
        regularLocus (Localization.Away (i : R)) := by
    ext p
    simp only [Set.mem_iUnion]
    refine ⟨fun hp ↦ ?_, ?_⟩
    · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcov ▸ Set.mem_univ p)
      rw [← PrimeSpectrum.localization_away_comap_range (Localization.Away (i : R)) (i : R)] at hi
      obtain ⟨q, rfl⟩ := hi
      refine ⟨i, q, ?_, rfl⟩
      rw [← Submonoid.preimage_comap_regularLocus (.powers (i : R))]
      exact hp
    · rintro ⟨i, q, hq, rfl⟩
      rw [← Submonoid.preimage_comap_regularLocus (.powers (i : R))] at hq
      exact hq
  rw [heq]
  refine isOpen_iUnion fun i ↦ ?_
  exact (PrimeSpectrum.localization_away_isOpenEmbedding (Localization.Away (i : R))
    (i : R)).isOpenMap _ ((isJ1_iff _).mp (h i.val i.property))

/-- **Zariski locality of J-2**: if a set `t ⊆ R` generates the unit ideal, then `R` is J-2 if and
only if `Localization.Away f` is J-2 for every `f ∈ t`. -/
theorem isJ2_iff_of_span_eq_top {R : Type u} [CommRing R] {t : Set R} (ht : Ideal.span t = ⊤) :
    PaperLib.AlgebraicGeometry.RegularLocus.IsJ2
      R ↔ ∀ f ∈ t, PaperLib.AlgebraicGeometry.RegularLocus.IsJ2 (Localization.Away f) := by
  refine ⟨fun _ _ _ ↦ inferInstance, fun h ↦ (PaperLib.AlgebraicGeometry.RegularLocus.isJ2_iff
    R).mpr fun S _ _ hft ↦ ?_⟩
  have htS : Ideal.span (algebraMap R S '' t) = ⊤ := by
    rw [← Ideal.map_span, ht, Ideal.map_top]
  refine (isJ1_iff_of_span_eq_top htS).mpr ?_
  rintro _ ⟨f, hf, rfl⟩
  have : PaperLib.AlgebraicGeometry.RegularLocus.IsJ2 (Localization.Away f) := h f hf
  let : Algebra (Localization.Away f) (Localization.Away (algebraMap R S f)) :=
    (IsLocalization.Away.map (Localization.Away f) (Localization.Away (algebraMap R S f))
      (algebraMap R S) f).toAlgebra
  have hft' :
      (algebraMap (Localization.Away f) (Localization.Away (algebraMap R S f))).FiniteType :=
    RingHom.localization_away_map_finiteType R S (Localization.Away f)
      (Localization.Away (algebraMap R S f)) (algebraMap R S) f
      (RingHom.finiteType_algebraMap.mpr hft)
  have : Algebra.FiniteType (Localization.Away f) (Localization.Away (algebraMap R S f)) :=
    RingHom.finiteType_algebraMap.mp hft'
  exact PaperLib.AlgebraicGeometry.RegularLocus.IsJ2.isJ1_of_finiteType (R :=
    Localization.Away f) (Localization.Away (algebraMap R S f))

end Stability

end TauCeti.Excellence

namespace AlgebraicGeometry

open CategoryTheory TopologicalSpace

/-- A scheme `X` is a *J-2 scheme* if the section ring `Γ(X, U)` is a J-2 commutative ring for
every affine open subscheme `U ⊆ X`. -/
class IsJ2Scheme (X : Scheme.{u}) : Prop where
  /-- Every affine open section ring of a J-2 scheme is J-2. -/
  isJ2_section (U : X.affineOpens) : PaperLib.AlgebraicGeometry.RegularLocus.IsJ2 Γ(X, U)

attribute [instance] IsJ2Scheme.isJ2_section

@[simp, grind =]
theorem isJ2Scheme_iff (X : Scheme.{u}) :
    IsJ2Scheme X ↔ ∀ U : X.affineOpens, PaperLib.AlgebraicGeometry.RegularLocus.IsJ2 Γ(X, U) :=
  ⟨fun ⟨h⟩ ↦ h, fun h ↦ ⟨h⟩⟩

private lemma isOpen_regularLocus_of_forall_affineOpens (X : Scheme.{u})
    (h : ∀ U : X.affineOpens, IsOpen (TauCeti.Excellence.regularLocus Γ(X, U))) :
    IsOpen X.regularLocus := by
  have heq : X.regularLocus =
      ⋃ U : X.affineOpens, U.property.fromSpec '' TauCeti.Excellence.regularLocus Γ(X, U) := by
    ext x
    simp only [Set.mem_iUnion]
    refine ⟨fun hx ↦ ?_, ?_⟩
    · obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
        X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
      obtain ⟨p, rfl⟩ := hU.range_fromSpec.ge hxU
      refine ⟨⟨U, hU⟩, p, ?_, rfl⟩
      rwa [← Scheme.preimage_fromSpec_regularLocus hU]
    · rintro ⟨U, p, hp, rfl⟩
      rwa [← Scheme.preimage_fromSpec_regularLocus U.property] at hp
  rw [heq]
  refine isOpen_iUnion fun U ↦ ?_
  have : IsOpenImmersion U.property.fromSpec := U.property.isOpenImmersion_fromSpec
  exact U.property.fromSpec.isOpenEmbedding.isOpenMap _ (h U)

/-- Every J-2 scheme `X` has open regular locus `X.regularLocus`. -/
theorem IsJ2Scheme.isOpen_regularLocus (X : Scheme.{u}) [IsJ2Scheme X] :
    IsOpen X.regularLocus :=
  isOpen_regularLocus_of_forall_affineOpens X fun _ ↦ TauCeti.Excellence.IsJ1.isOpen_regularLocus

private lemma isJ2Scheme_of_affine_cover {X : Scheme.{u}} {ι : Type*} {S : ι → X.affineOpens}
    (hS : (⨆ i, S i : X.Opens) = ⊤)
    (hS' : ∀ i, PaperLib.AlgebraicGeometry.RegularLocus.IsJ2 Γ(X, S i)) : IsJ2Scheme X := by
  refine ⟨fun U ↦ ?_⟩
  induction U using of_affine_open_cover S hS with
  | basicOpen U f hJ2 =>
    have := U.prop.isLocalization_basicOpen f
    exact PaperLib.AlgebraicGeometry.RegularLocus.IsJ2.of_isLocalization (.powers f) Γ(X,
      X.basicOpen f)
  | openCover U s hs hJ2 =>
    have htop : Ideal.span (s : Set Γ(X, U)) = ⊤ := hs
    refine (TauCeti.Excellence.isJ2_iff_of_span_eq_top htop).mpr fun f hf ↦ ?_
    have : PaperLib.AlgebraicGeometry.RegularLocus.IsJ2 Γ(X, X.basicOpen f) := hJ2 ⟨f, hf⟩
    have := U.prop.isLocalization_basicOpen f
    let e := IsLocalization.algEquiv (.powers f) (Localization.Away f) Γ(X, X.basicOpen f)
    exact PaperLib.AlgebraicGeometry.RegularLocus.IsJ2.of_ringEquiv e.symm.toRingEquiv
  | hU i => exact hS' i

/-- For any commutative ring `R`, the affine scheme `Spec R` is a J-2 scheme if and only if `R` is
a J-2 ring. -/
@[simp 1100]
theorem isJ2Scheme_Spec_iff (R : CommRingCat.{u}) :
    IsJ2Scheme (Spec R) ↔ PaperLib.AlgebraicGeometry.RegularLocus.IsJ2 R := by
  refine ⟨fun h ↦ ?_, fun _ ↦ ?_⟩
  · have : PaperLib.AlgebraicGeometry.RegularLocus.IsJ2
        Γ(Spec R, (⟨⊤, isAffineOpen_top (Spec R)⟩ : (Spec R).affineOpens)) :=
      h.isJ2_section ⟨⊤, isAffineOpen_top (Spec R)⟩
    exact PaperLib.AlgebraicGeometry.RegularLocus.IsJ2.of_ringEquiv
      (Scheme.ΓSpecIso R).commRingCatIsoToRingEquiv
  · exact isJ2Scheme_of_affine_cover (S := fun _ : Unit ↦ ⟨⊤, isAffineOpen_top (Spec R)⟩) (by simp)
      fun _ ↦ PaperLib.AlgebraicGeometry.RegularLocus.IsJ2.of_ringEquiv
        (Scheme.ΓSpecIso R).symm.commRingCatIsoToRingEquiv

/-- The spectrum of a J-2 commutative ring is a J-2 scheme. -/
instance isJ2Scheme_Spec (R : CommRingCat.{u}) [PaperLib.AlgebraicGeometry.RegularLocus.IsJ2 R] :
    IsJ2Scheme (Spec R) :=
  (isJ2Scheme_Spec_iff R).mpr ‹_›

/-- The source of an open immersion into a J-2 scheme is a J-2 scheme. -/
theorem IsJ2Scheme.of_isOpenImmersion {X Y : Scheme.{u}} (f : X ⟶ Y) [IsOpenImmersion f]
    [IsJ2Scheme Y] : IsJ2Scheme X where
  isJ2_section U :=
    have : PaperLib.AlgebraicGeometry.RegularLocus.IsJ2 Γ(Y, f ''ᵁ U) :=
      IsJ2Scheme.isJ2_section ⟨f ''ᵁ U, U.property.image_of_isOpenImmersion f⟩
    PaperLib.AlgebraicGeometry.RegularLocus.IsJ2.of_ringEquiv (f.appIso U).commRingCatIsoToRingEquiv

/-- Every open subscheme of a J-2 scheme is a J-2 scheme. -/
instance IsJ2Scheme.opens {X : Scheme.{u}} [IsJ2Scheme X] (U : X.Opens) : IsJ2Scheme U :=
  IsJ2Scheme.of_isOpenImmersion U.ι

/-- Being a J-2 scheme is local on open covers: `X` is a J-2 scheme if and only if every member
`𝒰.X i` of an open cover `𝒰` is a J-2 scheme. -/
theorem isJ2Scheme_iff_openCover {X : Scheme.{u}} (𝒰 : X.OpenCover) :
    IsJ2Scheme X ↔ ∀ i, IsJ2Scheme (𝒰.X i) := by
  refine ⟨fun _ i ↦ IsJ2Scheme.of_isOpenImmersion (𝒰.f i), fun h ↦ ?_⟩
  let fS : (Σ i : 𝒰.I₀, (𝒰.X i).affineOpens) → X.affineOpens := fun ⟨i, V⟩ ↦
    ⟨(𝒰.f i) ''ᵁ V.val, V.property.image_of_isOpenImmersion (𝒰.f i)⟩
  refine isJ2Scheme_of_affine_cover (S := fS) ?_ ?_
  · rw [eq_top_iff]
    intro x _
    obtain ⟨y, hy⟩ := 𝒰.covers x
    obtain ⟨_, ⟨V, hV, rfl⟩, hyV, -⟩ :=
      (𝒰.X (𝒰.idx x)).isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ y) isOpen_univ
    exact Opens.mem_iSup.mpr ⟨⟨𝒰.idx x, ⟨V, hV⟩⟩, ⟨y, hyV, hy⟩⟩
  · rintro ⟨i, V⟩
    have : IsJ2Scheme (𝒰.X i) := h i
    have : PaperLib.AlgebraicGeometry.RegularLocus.IsJ2 Γ(𝒰.X i, V) := inferInstance
    exact PaperLib.AlgebraicGeometry.RegularLocus.IsJ2.of_ringEquiv
      ((𝒰.f i).appIso V.val).symm.commRingCatIsoToRingEquiv

/-- Permanence of J-2 schemes under morphisms locally of finite type: if `f : Y ⟶ X` is locally of
finite type and `X` is a J-2 scheme, then `Y` is a J-2 scheme. -/
theorem IsJ2Scheme.of_locallyOfFiniteType {X Y : Scheme.{u}} (f : Y ⟶ X)
    [LocallyOfFiniteType f] [IsJ2Scheme X] : IsJ2Scheme Y := by
  let S_idx := {p : X.affineOpens × Y.affineOpens // p.2.val ≤ f ⁻¹ᵁ p.1.val}
  refine isJ2Scheme_of_affine_cover (S := fun p : S_idx ↦ p.val.2) ?_ ?_
  · rw [eq_top_iff]
    intro y _
    obtain ⟨_, ⟨U, hU, rfl⟩, hfyU, -⟩ :=
      X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (f y)) isOpen_univ
    obtain ⟨_, ⟨V, hV, rfl⟩, hyV, hVU⟩ :=
      Y.isBasis_affineOpens.exists_subset_of_mem_open hfyU (f ⁻¹ᵁ U).is_open'
    exact Opens.mem_iSup.mpr ⟨⟨(⟨U, hU⟩, ⟨V, hV⟩), hVU⟩, hyV⟩
  · rintro ⟨⟨U, V⟩, hVU⟩
    let : Algebra Γ(X, U) Γ(Y, V) := (f.appLE U.val V.val hVU).hom.toAlgebra
    have : Algebra.FiniteType Γ(X, U) Γ(Y, V) :=
      RingHom.finiteType_algebraMap.mp (f.finiteType_appLE U.property V.property hVU)
    exact PaperLib.AlgebraicGeometry.RegularLocus.IsJ2.of_finiteType (R := Γ(X, U))

/-- If `f : Y ⟶ X` is locally of finite type and `X` is a J-2 scheme, then `Y.regularLocus` is
open in `Y`. -/
theorem Scheme.Hom.isOpen_regularLocus_of_isJ2Scheme {X Y : Scheme.{u}} (f : Y ⟶ X)
    [LocallyOfFiniteType f] [IsJ2Scheme X] : IsOpen Y.regularLocus :=
  have : IsJ2Scheme Y := IsJ2Scheme.of_locallyOfFiniteType f
  IsJ2Scheme.isOpen_regularLocus Y

end AlgebraicGeometry

namespace TauCeti.Excellence

section Counterexample

/-- The commutative subring of `(ℕ → TrivSqZeroExt ℚ ℚ)` consisting of sequences that are
eventually constant in the rational subring `ℚ ↪ ℚ[ε]/(ε²)`. Its prime spectrum consists of
infinitesimal fat points converging in the Zariski topology to a reduced generic-like closed point
with stalk `ℚ`, yielding a commutative ring whose regular locus is not open. -/
@[expose]
def eventuallyConstDualSubring : Subring (ℕ → TrivSqZeroExt ℚ ℚ) where
  carrier := {f | ∃ (c : ℚ) (N : ℕ), ∀ n ≥ N, f n = TrivSqZeroExt.inl c}
  mul_mem' := by
    rintro f g ⟨c₁, N₁, h₁⟩ ⟨c₂, N₂, h₂⟩
    refine ⟨c₁ * c₂, max N₁ N₂, fun n hn ↦ ?_⟩
    rw [Pi.mul_apply, h₁ n (le_of_max_le_left hn), h₂ n (le_of_max_le_right hn),
      ← TrivSqZeroExt.inl_mul]
  one_mem' := ⟨1, 0, fun _ _ ↦ (TrivSqZeroExt.inl_one ℚ).symm⟩
  add_mem' := by
    rintro f g ⟨c₁, N₁, h₁⟩ ⟨c₂, N₂, h₂⟩
    refine ⟨c₁ + c₂, max N₁ N₂, fun n hn ↦ ?_⟩
    rw [Pi.add_apply, h₁ n (le_of_max_le_left hn), h₂ n (le_of_max_le_right hn),
      ← TrivSqZeroExt.inl_add]
  zero_mem' := ⟨0, 0, fun _ _ ↦ (TrivSqZeroExt.inl_zero ℚ).symm⟩
  neg_mem' := by
    rintro f ⟨c, N, h⟩
    refine ⟨-c, N, fun n hn ↦ ?_⟩
    rw [Pi.neg_apply, h n hn, ← TrivSqZeroExt.inl_neg]

/-- Explicit carrier characterization of `eventuallyConstDualSubring`. -/
theorem eventuallyConstDualSubring_def :
    (eventuallyConstDualSubring : Set (ℕ → TrivSqZeroExt ℚ ℚ)) =
      {f | ∃ (c : ℚ) (N : ℕ), ∀ n ≥ N, f n = TrivSqZeroExt.inl c} :=
  rfl

@[simp, grind =]
theorem mem_eventuallyConstDualSubring {f : ℕ → TrivSqZeroExt ℚ ℚ} :
    f ∈ eventuallyConstDualSubring ↔
      ∃ (c : ℚ) (N : ℕ), ∀ n ≥ N, f n = TrivSqZeroExt.inl c :=
  Iff.rfl

private def constDual (c : ℚ) : eventuallyConstDualSubring :=
  ⟨fun _ ↦ TrivSqZeroExt.inl c, c, 0, fun _ _ ↦ rfl⟩

private lemma existsUnique_eventual_val (f : eventuallyConstDualSubring) :
    ∃! c : ℚ, ∃ N : ℕ, ∀ n ≥ N, f.val n = TrivSqZeroExt.inl c := by
  obtain ⟨c, N, hN⟩ := f.property
  refine ⟨c, ⟨N, hN⟩, fun c' ⟨N', hN'⟩ ↦ ?_⟩
  have heq := (hN (max N N') (le_max_left N N')).symm.trans (hN' (max N N') (le_max_right N N'))
  exact TrivSqZeroExt.inl_injective heq.symm

private noncomputable def eventualValHom : eventuallyConstDualSubring →+* ℚ where
  toFun f := (existsUnique_eventual_val f).choose
  map_one' := (existsUnique_eventual_val 1).choose_eq_iff.mpr ⟨0, fun _ _ ↦ rfl⟩
  map_mul' f g := by
    obtain ⟨N₁, h₁⟩ := (existsUnique_eventual_val f).choose_spec.1
    obtain ⟨N₂, h₂⟩ := (existsUnique_eventual_val g).choose_spec.1
    refine (existsUnique_eventual_val (f * g)).choose_eq_iff.mpr ⟨max N₁ N₂, fun n hn ↦ ?_⟩
    change f.val n * g.val n = _
    rw [h₁ n (le_of_max_le_left hn), h₂ n (le_of_max_le_right hn), ← TrivSqZeroExt.inl_mul]
  map_zero' := (existsUnique_eventual_val 0).choose_eq_iff.mpr ⟨0, fun _ _ ↦ rfl⟩
  map_add' f g := by
    obtain ⟨N₁, h₁⟩ := (existsUnique_eventual_val f).choose_spec.1
    obtain ⟨N₂, h₂⟩ := (existsUnique_eventual_val g).choose_spec.1
    refine (existsUnique_eventual_val (f + g)).choose_eq_iff.mpr ⟨max N₁ N₂, fun n hn ↦ ?_⟩
    change f.val n + g.val n = _
    rw [h₁ n (le_of_max_le_left hn), h₂ n (le_of_max_le_right hn), ← TrivSqZeroExt.inl_add]

private lemma eventualValHom_spec (f : eventuallyConstDualSubring) :
    ∃ N : ℕ, ∀ n ≥ N, f.val n = TrivSqZeroExt.inl (eventualValHom f) :=
  (existsUnique_eventual_val f).choose_spec.1

private lemma eventualValHom_constDual (c : ℚ) : eventualValHom (constDual c) = c :=
  (existsUnique_eventual_val (constDual c)).choose_eq_iff.mpr ⟨0, fun _ _ ↦ rfl⟩

private lemma eventualValHom_surjective : Function.Surjective eventualValHom :=
  fun c ↦ ⟨constDual c, eventualValHom_constDual c⟩

private noncomputable def primeInfty : PrimeSpectrum eventuallyConstDualSubring :=
  ⟨RingHom.ker eventualValHom,
    (RingHom.ker_isMaximal_of_surjective eventualValHom eventualValHom_surjective).isPrime⟩

private lemma primeInfty_mem_regularLocus :
    primeInfty ∈ regularLocus eventuallyConstDualSubring := by
  let : Algebra eventuallyConstDualSubring ℚ := eventualValHom.toAlgebra
  have hloc : IsLocalization primeInfty.asIdeal.primeCompl ℚ := by
    rw [isLocalization_iff]
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨s, hs⟩
      have hne : eventualValHom s ≠ 0 := hs
      exact Ne.isUnit hne
    · intro q
      refine ⟨(constDual q, 1), ?_⟩
      change q * eventualValHom 1 = eventualValHom (constDual q)
      rw [map_one, mul_one, eventualValHom_constDual]
    · intro x y hxy
      have hxy_val : eventualValHom x = eventualValHom y := hxy
      have hdiff : eventualValHom (x - y) = 0 := by rw [map_sub, sub_eq_zero, hxy_val]
      obtain ⟨N, hN⟩ := eventualValHom_spec (x - y)
      let u : eventuallyConstDualSubring :=
        ⟨fun n ↦ if n < N then 0 else TrivSqZeroExt.inl 1,
          1, N, fun n hn ↦ ite_eq_right_iff.mpr fun hlt ↦ absurd hlt (not_lt.mpr hn)⟩
      have hu_val : eventualValHom u = 1 :=
        (existsUnique_eventual_val u).choose_eq_iff.mpr
          ⟨N, fun n hn ↦ ite_eq_right_iff.mpr fun hlt ↦ absurd hlt (not_lt.mpr hn)⟩
      have hu_mem : u ∈ primeInfty.asIdeal.primeCompl := by
        change eventualValHom u ≠ 0
        rw [hu_val]
        exact one_ne_zero
      refine ⟨⟨u, hu_mem⟩, ?_⟩
      apply Subtype.ext
      funext n
      change u.val n * x.val n = u.val n * y.val n
      rw [← sub_eq_zero, ← mul_sub]
      by_cases hn : n < N
      · simp [u, hn]
      · have hxy0 : (x - y).val n = 0 := by
          rw [hN n (not_lt.mp hn), hdiff, TrivSqZeroExt.inl_zero]
        change u.val n * (x - y).val n = 0
        rw [hxy0, mul_zero]
  rw [mem_regularLocus_iff_of_isLocalization ℚ]
  infer_instance

private def augEvalHom (n : ℕ) : eventuallyConstDualSubring →+* ℚ :=
  (TrivSqZeroExt.fstHom ℚ ℚ ℚ).toRingHom.comp
    ((Pi.evalRingHom (fun _ : ℕ ↦ TrivSqZeroExt ℚ ℚ) n).comp eventuallyConstDualSubring.subtype)

private lemma augEvalHom_apply (n : ℕ) (f : eventuallyConstDualSubring) :
    augEvalHom n f = (f.val n).fst :=
  rfl

private lemma augEvalHom_surjective (n : ℕ) : Function.Surjective (augEvalHom n) :=
  fun c ↦ ⟨constDual c, rfl⟩

private def primeAt (n : ℕ) : PrimeSpectrum eventuallyConstDualSubring :=
  ⟨RingHom.ker (augEvalHom n),
    (RingHom.ker_isMaximal_of_surjective (augEvalHom n) (augEvalHom_surjective n)).isPrime⟩

private lemma primeAt_notMem_regularLocus (n : ℕ) :
    primeAt n ∉ regularLocus eventuallyConstDualSubring := by
  intro hreg
  let δ : eventuallyConstDualSubring :=
    ⟨fun m ↦ if m = n then TrivSqZeroExt.inr 1 else 0,
      0, n + 1, fun m hm ↦ by
        dsimp only
        rw [ite_eq_right_iff.mpr fun hmn ↦ by omega, TrivSqZeroExt.inl_zero]⟩
  have hδnil : IsNilpotent δ := by
    refine ⟨2, ?_⟩
    rw [pow_two]
    apply Subtype.ext
    funext m
    change δ.val m * δ.val m = 0
    by_cases hmn : m = n <;> simp [δ, hmn]
  have hzero := algebraMap_eq_zero_of_mem_regularLocus_of_isNilpotent hreg
    (Localization.AtPrime (primeAt n).asIdeal) hδnil
  obtain ⟨⟨s, hs⟩, hsδ⟩ :=
    (IsLocalization.map_eq_zero_iff (primeAt n).asIdeal.primeCompl _ δ).mp hzero
  have hs_ne : (s.val n).fst ≠ 0 := hs
  have hprod : (s.val n * δ.val n).snd = 0 := by
    have hval : (s * δ).val n = 0 := congrFun (congrArg Subtype.val hsδ) n
    exact congrArg TrivSqZeroExt.snd hval
  have hδn : δ.val n = TrivSqZeroExt.inr 1 := by simp [δ]
  rw [hδn] at hprod
  simpa using hs_ne (by simpa using hprod)

/-- The regular locus of `eventuallyConstDualSubring` is not open in `Spec`. -/
theorem not_isOpen_regularLocus_eventuallyConstDualSubring :
    ¬ IsOpen (regularLocus eventuallyConstDualSubring) := by
  intro hopen
  obtain ⟨_, ⟨g, rfl⟩, hpinf, hgsub⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.mem_nhds_iff.mp
      (hopen.mem_nhds primeInfty_mem_regularLocus)
  have hg_ne : eventualValHom g ≠ 0 := hpinf
  obtain ⟨N, hN⟩ := eventualValHom_spec g
  have hpN_basic : primeAt N ∈ PrimeSpectrum.basicOpen g := by
    rw [PrimeSpectrum.mem_basicOpen]
    change augEvalHom N g ≠ 0
    rw [augEvalHom_apply, hN N le_rfl, TrivSqZeroExt.fst_inl]
    exact hg_ne
  exact primeAt_notMem_regularLocus N (hgsub hpN_basic)

/-- Non-tautology witness: there exists a nontrivial commutative ring whose regular locus is not
open in `Spec`. -/
theorem exists_nontrivial_not_isOpen_regularLocus :
    ∃ (R : Type) (_ : CommRing R), Nontrivial R ∧ ¬ IsOpen (regularLocus R) := by
  have hnt : Nontrivial eventuallyConstDualSubring :=
    (augEvalHom_surjective 0).nontrivial
  exact ⟨eventuallyConstDualSubring, inferInstance, hnt,
    not_isOpen_regularLocus_eventuallyConstDualSubring⟩

/-- Non-tautology witness: there exists a nontrivial commutative ring that is not J-1. -/
theorem exists_nontrivial_not_isJ1 :
    ∃ (R : Type) (_ : CommRing R), Nontrivial R ∧ ¬ IsJ1 R := by
  obtain ⟨R, hR, hnt, hno⟩ := exists_nontrivial_not_isOpen_regularLocus
  exact ⟨R, hR, hnt, by rwa [isJ1_iff]⟩

/-- Non-tautology witness: there exists a nontrivial commutative ring that is not J-2. -/
theorem exists_nontrivial_not_isJ2 :
    ∃ (R : Type) (_ : CommRing R), Nontrivial R ∧ ¬ PaperLib.AlgebraicGeometry.RegularLocus.IsJ2 R
      := by
  obtain ⟨R, hR, hnt, hno⟩ := exists_nontrivial_not_isJ1
  exact ⟨R, hR, hnt, fun _ ↦ hno inferInstance⟩

/-- Positive non-vacuity witness: the field `ℚ` is J-2. -/
theorem isJ2_rat : PaperLib.AlgebraicGeometry.RegularLocus.IsJ2 ℚ :=
  inferInstance

/-- Positive non-vacuity witness: the field `ℚ` is J-0. -/
theorem isJ0_rat : IsJ0 ℚ :=
  IsJ0.of_isJ1_of_isReduced

end Counterexample

end TauCeti.Excellence

namespace AlgebraicGeometry

/-- Positive non-vacuity witness: `Spec ℚ` is a J-2 scheme. -/
theorem isJ2Scheme_spec_rat : IsJ2Scheme (Spec (.of ℚ)) :=
  inferInstance

/-- Non-tautology witness: there exists a nonempty scheme whose regular locus is not open. -/
theorem Scheme.exists_nonempty_not_isOpen_regularLocus :
    ∃ X : Scheme.{0}, Nonempty X ∧ ¬ IsOpen X.regularLocus := by
  obtain ⟨R, hR, hnt, hno⟩ := TauCeti.Excellence.exists_nontrivial_not_isOpen_regularLocus
  let : CommRing R := hR
  refine ⟨Spec (.of R), inferInstanceAs (Nonempty (PrimeSpectrum R)), ?_⟩
  rw [Scheme.regularLocus_Spec]
  exact hno

/-- Non-tautology witness: there exists a nonempty scheme that is not a J-2 scheme. -/
theorem exists_nonempty_not_isJ2Scheme :
    ∃ X : Scheme.{0}, Nonempty X ∧ ¬ IsJ2Scheme X := by
  obtain ⟨X, hne, hno⟩ := Scheme.exists_nonempty_not_isOpen_regularLocus
  exact ⟨X, hne, fun _ ↦ hno (IsJ2Scheme.isOpen_regularLocus X)⟩

end AlgebraicGeometry
