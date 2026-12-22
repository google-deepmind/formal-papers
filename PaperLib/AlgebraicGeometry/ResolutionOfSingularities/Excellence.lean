module

public import PaperLib.AlgebraicGeometry.RegularLocus.Openness
public import TauCeti.RingTheory.RegularLocalRing.GRing
public import TauCeti.RingTheory.UniversallyCatenary

import TauCeti.RingTheory.RegularLocalRing.Catenary

/-!
# Excellent Rings, Excellent Schemes, and the Artin–Schreier Differential Obstruction

Following Grothendieck (EGA $\mathrm{IV}_2$, §7.8; Stacks Project, Section 15.52), a commutative
ring $R$ is *excellent* if it is Noetherian, universally catenary, a $G$-ring (all formal fibres
of localizations at primes are geometrically regular), and J-2 (every finite-type $R$-algebra has
open regular locus). A scheme $X$ is *excellent* if every affine open section ring $\Gamma(X, U)$
is an excellent ring.

This module packages `PaperLib.AlgebraicGeometry.ResolutionOfSingularities.IsExcellentRing` and
`AlgebraicGeometry.IsExcellentScheme`
directly on top of the canonical Layer 1–3 building blocks `IsNoetherianRing`,
`TauCeti.Excellence.IsUniversallyCatenary`, `TauCeti.Excellence.IsGRing`, and
`PaperLib.AlgebraicGeometry.RegularLocus.IsJ2`, proves invariance under ring isomorphisms, stability
under arbitrary
localizations, Zariski locality, stability under finite products, excellence of all perfect fields
(including every characteristic-zero field and every finite field), affine and open-cover locality
for excellent schemes, explicit positive and negative witnesses, and the (under standard Lean
axioms)
positive-
characteristic Artin–Schreier differential obstruction showing why characteristic-zero Jacobian /
maximal-contact derivations vanish identically in characteristic $p$.

## Main declarations

* `PaperLib.AlgebraicGeometry.ResolutionOfSingularities.IsExcellentRing`,
  `PaperLib.AlgebraicGeometry.ResolutionOfSingularities.isExcellentRing_iff`: Grothendieck's
  excellence predicate for commutative rings extending `IsNoetherianRing`,
  `IsUniversallyCatenary`, `IsGRing`, and `IsJ2`.
* `PaperLib.AlgebraicGeometry.ResolutionOfSingularities.IsExcellentRing.of_ringEquiv`,
  `RingEquiv.isExcellentRing_iff`,
  `PaperLib.AlgebraicGeometry.ResolutionOfSingularities.IsExcellentRing.of_isLocalization`,
  `PaperLib.AlgebraicGeometry.ResolutionOfSingularities.IsExcellentRing.localization`,
  `TauCeti.Excellence.isExcellentRing_iff_of_span_eq_top`,
  `PaperLib.AlgebraicGeometry.ResolutionOfSingularities.IsExcellentRing.of_perfectField`,
  `PaperLib.AlgebraicGeometry.ResolutionOfSingularities.IsExcellentRing.of_charZero_field`,
  `PaperLib.AlgebraicGeometry.ResolutionOfSingularities.IsExcellentRing.prod`: functoriality,
  localization stability, Zariski
  locality, finite-product closure, and excellence of perfect and characteristic-zero fields.
* `TauCeti.Excellence.isExcellentRing_rat`, `TauCeti.Excellence.isExcellentRing_prod_rat`,
  `TauCeti.Excellence.not_isExcellentRing_nat_fun_rat`,
  `TauCeti.Excellence.not_isExcellentRing_eventuallyConstDualSubring`,
  `TauCeti.Excellence.exists_nontrivial_not_isExcellentRing`: positive and negative non-vacuity
  witnesses for excellent rings.
* `AlgebraicGeometry.IsExcellentScheme`, `AlgebraicGeometry.isExcellentScheme_iff`,
  `AlgebraicGeometry.IsExcellentScheme.toIsLocallyNoetherian`,
  `AlgebraicGeometry.IsExcellentScheme.toIsJ2Scheme`,
  `AlgebraicGeometry.IsExcellentScheme.isOpen_regularLocus`,
  `AlgebraicGeometry.IsExcellentScheme.of_isOpenImmersion`,
  `AlgebraicGeometry.IsExcellentScheme.opens`,
  `AlgebraicGeometry.isExcellentScheme_spec_iff`,
  `AlgebraicGeometry.isExcellentScheme_spec`,
  `AlgebraicGeometry.isExcellentScheme_iff_openCover`: excellent schemes, locally Noetherian and
  J-2 bridges, openness of the regular locus, open-immersion permanence, and affine/open-cover
  locality.
* `AlgebraicGeometry.isExcellentScheme_spec_rat`,
  `AlgebraicGeometry.isExcellentScheme_spec_prod_rat`,
  `AlgebraicGeometry.not_isExcellentScheme_spec_nat_fun_rat`,
  `AlgebraicGeometry.exists_nonempty_not_isExcellentScheme`,
  `AlgebraicGeometry.exists_nontrivial_isExcellentScheme`,
  `AlgebraicGeometry.exists_nontrivial_not_isExcellentScheme`: positive and negative non-vacuity
  witnesses for excellent schemes.
* `AlgebraicGeometry.pderiv_artinSchreier_eq_zero`: proved under standard Lean axioms,
  positive-characteristic vanishing of
  the partial derivatives of the Artin–Schreier polynomial $X_0^p - X_0 - X_1^p$ and the purely
  inseparable equation $X_0^p - X_1^p$.
-/

public section

universe u v

namespace TauCeti.Excellence

section ExcellentRing

/-- A commutative ring `R` is *excellent* (Grothendieck, EGA IV₂ §7.8; Stacks, Definition
15.52.2) if it is Noetherian, universally catenary, a G-ring, and J-2. -/
class _root_.PaperLib.AlgebraicGeometry.ResolutionOfSingularities.IsExcellentRing (R : Type u)
  [CommRing R] : Prop extends
    IsNoetherianRing
      R, IsUniversallyCatenary R, IsGRing R, PaperLib.AlgebraicGeometry.RegularLocus.IsJ2 R

/-- A commutative ring `R` is excellent if and only if it is Noetherian, universally catenary,
a G-ring, and J-2. -/
@[grind =]
theorem _root_.PaperLib.AlgebraicGeometry.ResolutionOfSingularities.isExcellentRing_iff (R : Type u)
  [CommRing R] :
    PaperLib.AlgebraicGeometry.ResolutionOfSingularities.IsExcellentRing R ↔
      IsNoetherianRing
        R ∧ IsUniversallyCatenary R ∧ IsGRing R ∧ PaperLib.AlgebraicGeometry.RegularLocus.IsJ2 R :=
  ⟨fun _ ↦ ⟨inferInstance, inferInstance, inferInstance, inferInstance⟩,
    fun ⟨hN, hUC, hG, hJ2⟩ ↦
      { toIsNoetherian := hN
        toIsUniversallyCatenary := hUC
        regularAlgebraMap_adicCompletion := fun p _ ↦ hG.regularAlgebraMap_adicCompletion p
        toIsJ2 := hJ2 }⟩

/-- Being an excellent ring is invariant under ring isomorphisms. -/
theorem _root_.PaperLib.AlgebraicGeometry.ResolutionOfSingularities.IsExcellentRing.of_ringEquiv
  {R : Type u} {S : Type v} [CommRing R] [CommRing S]
    [PaperLib.AlgebraicGeometry.ResolutionOfSingularities.IsExcellentRing R]
      (e : R ≃+* S) : PaperLib.AlgebraicGeometry.ResolutionOfSingularities.IsExcellentRing S :=
  (PaperLib.AlgebraicGeometry.ResolutionOfSingularities.isExcellentRing_iff S).mpr
    ⟨isNoetherianRing_of_ringEquiv R e, e.isUniversallyCatenary, IsGRing.of_ringEquiv e,
      PaperLib.AlgebraicGeometry.RegularLocus.IsJ2.of_ringEquiv e⟩

/-- Ring isomorphisms preserve and reflect being an excellent ring. -/
theorem _root_.RingEquiv.isExcellentRing_iff {R : Type u} {S : Type v} [CommRing R] [CommRing S]
    (e : R ≃+* S) : PaperLib.AlgebraicGeometry.ResolutionOfSingularities.IsExcellentRing R
      ↔ PaperLib.AlgebraicGeometry.ResolutionOfSingularities.IsExcellentRing S :=
  ⟨fun _ ↦ PaperLib.AlgebraicGeometry.ResolutionOfSingularities.IsExcellentRing.of_ringEquiv e,
    fun _ ↦ PaperLib.AlgebraicGeometry.ResolutionOfSingularities.IsExcellentRing.of_ringEquiv
    e.symm⟩

/-- Every localization `S = M⁻¹R` of an excellent ring `R` at a multiplicative submonoid `M` is
excellent. -/
theorem
  _root_.PaperLib.AlgebraicGeometry.ResolutionOfSingularities.IsExcellentRing.of_isLocalization
  {R : Type u} [CommRing R] [PaperLib.AlgebraicGeometry.ResolutionOfSingularities.IsExcellentRing R]
    (M : Submonoid R) (S : Type v) [CommRing S] [Algebra R S] [IsLocalization M S] :
    PaperLib.AlgebraicGeometry.ResolutionOfSingularities.IsExcellentRing S :=
  (PaperLib.AlgebraicGeometry.ResolutionOfSingularities.isExcellentRing_iff S).mpr
    ⟨IsLocalization.isNoetherianRing M S inferInstance, M.isUniversallyCatenary_of_isLocalization,
      IsGRing.of_isLocalization M, PaperLib.AlgebraicGeometry.RegularLocus.IsJ2.of_isLocalization M
        S⟩

namespace IsExcellentRing

/-- The localization `Localization M` of an excellent ring `R` is excellent. -/
instance _root_.PaperLib.AlgebraicGeometry.ResolutionOfSingularities.IsExcellentRing.localization
  {R : Type u} [CommRing R] [PaperLib.AlgebraicGeometry.ResolutionOfSingularities.IsExcellentRing R]
    (M : Submonoid R) : PaperLib.AlgebraicGeometry.ResolutionOfSingularities.IsExcellentRing
      (Localization M) :=
  PaperLib.AlgebraicGeometry.ResolutionOfSingularities.IsExcellentRing.of_isLocalization M
    (Localization M)

/-- Every perfect field (including every characteristic-zero field and every finite field) is an
excellent ring. -/
instance _root_.PaperLib.AlgebraicGeometry.ResolutionOfSingularities.IsExcellentRing.of_perfectField
  (k : Type u) [Field k] [PerfectField k] :
    PaperLib.AlgebraicGeometry.ResolutionOfSingularities.IsExcellentRing k :=
  (PaperLib.AlgebraicGeometry.ResolutionOfSingularities.isExcellentRing_iff k).mpr ⟨inferInstance,
    inferInstance, inferInstance, inferInstance⟩

end IsExcellentRing

/-- Every field of characteristic zero is an excellent ring. -/
theorem
  _root_.PaperLib.AlgebraicGeometry.ResolutionOfSingularities.IsExcellentRing.of_charZero_field
  (k : Type u) [Field k] [CharZero k] :
    PaperLib.AlgebraicGeometry.ResolutionOfSingularities.IsExcellentRing k :=
  inferInstance

private lemma exists_localizationAway_atPrime_ringEquiv {R : Type u} [CommRing R] {f : R}
    (p : Ideal R) [p.IsPrime] (hf : f ∉ p) :
    ∃ (q : Ideal (Localization.Away f)) (_ : q.IsPrime),
      Nonempty (Localization.AtPrime q ≃+* Localization.AtPrime p) := by
  have hdisj : Disjoint (Submonoid.powers f : Set R) (p : Set R) := by
    rw [Set.disjoint_left]
    rintro _ ⟨n, rfl⟩ hfn
    exact hf (Ideal.IsPrime.mem_of_pow_mem ‹_› n hfn)
  let q : Ideal (Localization.Away f) := p.map (algebraMap R (Localization.Away f))
  have hq : q.IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint (.powers f) (Localization.Away f) p ‹_› hdisj
  have hcomap : q.comap (algebraMap R (Localization.Away f)) = p :=
    IsLocalization.under_map_of_isPrime_disjoint (.powers f) (Localization.Away f) ‹_› hdisj
  let e₁ : Localization.AtPrime q ≃+*
      Localization.AtPrime (q.comap (algebraMap R (Localization.Away f))) :=
    (IsLocalization.localizationLocalizationAtPrimeIsoLocalization (.powers f) q).symm.toRingEquiv
  let e₂ : Localization.AtPrime (q.comap (algebraMap R (Localization.Away f))) ≃+*
      Localization.AtPrime p :=
    IsLocalization.ringEquivOfRingEquiv
      (M := (q.comap (algebraMap R (Localization.Away f))).primeCompl)
      (T := p.primeCompl)
      (Localization.AtPrime (q.comap (algebraMap R (Localization.Away f))))
      (Localization.AtPrime p) (RingEquiv.refl R)
      (by ext x; simp [Ideal.mem_primeCompl_iff, hcomap])
  exact ⟨q, hq, ⟨e₁.trans e₂⟩⟩

private lemma exists_mem_notMem_of_span_eq_top {R : Type u} [CommRing R] {s : Finset R}
    (hs : Ideal.span (s : Set R) = ⊤) (p : Ideal R) [p.IsPrime] :
    ∃ f ∈ s, f ∉ p := by
  by_contra h
  push Not at h
  have hle : Ideal.span (s : Set R) ≤ p := Ideal.span_le.mpr fun f hf ↦ h f hf
  rw [hs] at hle
  exact Ideal.IsPrime.ne_top ‹_› (top_unique hle)

/-- **Zariski locality of excellence**: if a set `t ⊆ R` generates the unit ideal, then `R` is
excellent if and only if `Localization.Away f` is excellent for every `f ∈ t`. -/
theorem isExcellentRing_iff_of_span_eq_top {R : Type u} [CommRing R] {t : Set R}
    (ht : Ideal.span t = ⊤) :
    PaperLib.AlgebraicGeometry.ResolutionOfSingularities.IsExcellentRing R ↔ ∀ f ∈ t,
      PaperLib.AlgebraicGeometry.ResolutionOfSingularities.IsExcellentRing (Localization.Away f) :=
      by
  refine ⟨fun _ f _ ↦ inferInstance, fun h ↦ ?_⟩
  obtain ⟨s, hst, hs1⟩ := Submodule.mem_span_finite_of_mem_span ((Ideal.eq_top_iff_one _).mp ht)
  have hs : Ideal.span (s : Set R) = ⊤ := (Ideal.eq_top_iff_one _).mpr hs1
  have hNoeth : IsNoetherianRing R :=
    AlgebraicGeometry.isNoetherianRing_of_away s hs fun ⟨f, hf⟩ ↦
      (h f (hst hf)).toIsNoetherian
  have hJ2 : PaperLib.AlgebraicGeometry.RegularLocus.IsJ2 R := (isJ2_iff_of_span_eq_top ht).mpr
    fun f hf ↦ (h f hf).toIsJ2
  have hUC : IsUniversallyCatenary R := by
    refine isUniversallyCatenary_iff_forall_isPrime.mpr fun p _ ↦ ?_
    obtain ⟨f, hf, hfp⟩ := exists_mem_notMem_of_span_eq_top hs p
    have : PaperLib.AlgebraicGeometry.ResolutionOfSingularities.IsExcellentRing
      (Localization.Away f) := h f (hst hf)
    obtain ⟨q, hq, ⟨e⟩⟩ := exists_localizationAway_atPrime_ringEquiv p hfp
    exact e.isUniversallyCatenary
  have hG : IsGRing R := by
    refine ⟨hNoeth, fun p _ ↦ ?_⟩
    obtain ⟨f, hf, hfp⟩ := exists_mem_notMem_of_span_eq_top hs p
    have : PaperLib.AlgebraicGeometry.ResolutionOfSingularities.IsExcellentRing
      (Localization.Away f) := h f (hst hf)
    obtain ⟨q, hq, ⟨e⟩⟩ := exists_localizationAway_atPrime_ringEquiv p hfp
    exact e.regularAlgebraMap_adicCompletion (IsLocalRing.map_ringEquiv_maximalIdeal e)
  exact (PaperLib.AlgebraicGeometry.ResolutionOfSingularities.isExcellentRing_iff R).mpr ⟨hNoeth,
    hUC, hG, hJ2⟩

private lemma isLocalization_away_fst (R : Type u) (S : Type v) [CommRing R] [CommRing S] :
    let : Algebra (R × S) R := (RingHom.fst R S).toAlgebra
    IsLocalization.Away ((1, 0) : R × S) R := by
  let : Algebra (R × S) R := (RingHom.fst R S).toAlgebra
  change IsLocalization (.powers ((1, 0) : R × S)) R
  rw [isLocalization_iff]
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨_, n, rfl⟩
    change IsUnit (RingHom.fst R S ((1, 0) ^ n))
    simp
  · intro r
    refine ⟨((r, 0), 1), ?_⟩
    change r * RingHom.fst R S 1 = RingHom.fst R S (r, 0)
    simp
  · intro x y hxy
    have h1 : x.1 = y.1 := hxy
    refine ⟨⟨(1, 0), 1, pow_one _⟩, ?_⟩
    ext <;> simp [h1]

private lemma isLocalization_away_snd (R : Type u) (S : Type v) [CommRing R] [CommRing S] :
    let : Algebra (R × S) S := (RingHom.snd R S).toAlgebra
    IsLocalization.Away ((0, 1) : R × S) S := by
  let : Algebra (R × S) S := (RingHom.snd R S).toAlgebra
  change IsLocalization (.powers ((0, 1) : R × S)) S
  rw [isLocalization_iff]
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨_, n, rfl⟩
    change IsUnit (RingHom.snd R S ((0, 1) ^ n))
    simp
  · intro s
    refine ⟨((0, s), 1), ?_⟩
    change s * RingHom.snd R S 1 = RingHom.snd R S (0, s)
    simp
  · intro x y hxy
    have h2 : x.2 = y.2 := hxy
    refine ⟨⟨(0, 1), 1, pow_one _⟩, ?_⟩
    ext <;> simp [h2]

namespace IsExcellentRing

/-- The direct product `R × S` of two excellent rings is excellent. -/
instance _root_.PaperLib.AlgebraicGeometry.ResolutionOfSingularities.IsExcellentRing.prod
  {R : Type u} {S : Type v} [CommRing R] [CommRing S]
    [PaperLib.AlgebraicGeometry.ResolutionOfSingularities.IsExcellentRing R]
      [PaperLib.AlgebraicGeometry.ResolutionOfSingularities.IsExcellentRing S] :
      PaperLib.AlgebraicGeometry.ResolutionOfSingularities.IsExcellentRing (R × S) := by
  have hspan : Ideal.span ({((1 : R), (0 : S)), ((0 : R), (1 : S))} : Set (R × S)) = ⊤ := by
    rw [Ideal.eq_top_iff_one]
    have h1 : ((1 : R), (0 : S)) ∈ Ideal.span ({((1 : R), (0 : S)), ((0 : R), (1 : S))} :
        Set (R × S)) := Ideal.subset_span (by simp)
    have h2 : ((0 : R), (1 : S)) ∈ Ideal.span ({((1 : R), (0 : S)), ((0 : R), (1 : S))} :
        Set (R × S)) := Ideal.subset_span (by simp)
    have hsum : ((1 : R), (0 : S)) + ((0 : R), (1 : S)) = 1 := by ext <;> simp
    exact hsum ▸ Ideal.add_mem _ h1 h2
  refine (isExcellentRing_iff_of_span_eq_top hspan).mpr ?_
  rintro f (rfl | rfl)
  · let : Algebra (R × S) R := (RingHom.fst R S).toAlgebra
    have : IsLocalization.Away ((1, 0) : R × S) R := isLocalization_away_fst R S
    let e := IsLocalization.algEquiv (.powers ((1, 0) : R × S))
      (Localization.Away ((1, 0) : R × S)) R
    exact PaperLib.AlgebraicGeometry.ResolutionOfSingularities.IsExcellentRing.of_ringEquiv
      e.symm.toRingEquiv
  · let : Algebra (R × S) S := (RingHom.snd R S).toAlgebra
    have : IsLocalization.Away ((0, 1) : R × S) S := isLocalization_away_snd R S
    let e := IsLocalization.algEquiv (.powers ((0, 1) : R × S))
      (Localization.Away ((0, 1) : R × S)) S
    exact PaperLib.AlgebraicGeometry.ResolutionOfSingularities.IsExcellentRing.of_ringEquiv
      e.symm.toRingEquiv

end IsExcellentRing

end ExcellentRing

section Witnesses

/-- Positive non-vacuity witness: the rational numbers `ℚ` form an excellent ring. -/
theorem isExcellentRing_rat : PaperLib.AlgebraicGeometry.ResolutionOfSingularities.IsExcellentRing ℚ
  :=
  inferInstance

/-- Positive non-vacuity witness: the product ring `ℚ × ℚ` is excellent. -/
theorem
  isExcellentRing_prod_rat : PaperLib.AlgebraicGeometry.ResolutionOfSingularities.IsExcellentRing
  (ℚ × ℚ) :=
  inferInstance

/-- Negative non-tautology witness: the countably infinite product `ℕ → ℚ` is not Noetherian,
hence not an excellent ring. -/
theorem
  not_isExcellentRing_nat_fun_rat
  : ¬ PaperLib.AlgebraicGeometry.ResolutionOfSingularities.IsExcellentRing (ℕ → ℚ) := by
  intro hExc
  let I : ℕ →o Ideal (ℕ → ℚ) :=
    { toFun n :=
        { carrier := {f | ∀ k ≥ n, f k = 0}
          add_mem' := fun hf hg k hk ↦ by simp [hf k hk, hg k hk]
          zero_mem' := fun _ _ ↦ rfl
          smul_mem' := fun c f hf k hk ↦ by simp [hf k hk] }
      monotone' := fun n m hnm f hf k hk ↦ hf k (le_trans hnm hk) }
  obtain ⟨N, hN⟩ := monotone_stabilizes_iff_noetherian.mpr hExc.toIsNoetherian I
  let δ : ℕ → ℚ := fun k ↦ if k = N then 1 else 0
  have hmem : δ ∈ I (N + 1) := fun k hk ↦ by
    change (if k = N then (1 : ℚ) else 0) = 0
    simp [show k ≠ N by omega]
  have hmemN : δ ∈ I N := hN (N + 1) (Nat.le_succ N) ▸ hmem
  have h0 : (1 : ℚ) = 0 := by simpa [δ] using hmemN N le_rfl
  exact one_ne_zero h0

/-- Negative non-tautology witness: `eventuallyConstDualSubring` fails to be J-1, hence is not an
excellent ring. -/
theorem not_isExcellentRing_eventuallyConstDualSubring :
    ¬ PaperLib.AlgebraicGeometry.ResolutionOfSingularities.IsExcellentRing
      eventuallyConstDualSubring :=
  fun _ ↦ not_isOpen_regularLocus_eventuallyConstDualSubring IsJ1.isOpen_regularLocus

/-- Non-tautology witness: there exists a nontrivial commutative ring that is not excellent. -/
theorem exists_nontrivial_not_isExcellentRing :
    ∃ (R
      : Type)
      (_ :
      CommRing
      R), Nontrivial R ∧ ¬ PaperLib.AlgebraicGeometry.ResolutionOfSingularities.IsExcellentRing R :=
  ⟨ℕ → ℚ, inferInstance, inferInstance, not_isExcellentRing_nat_fun_rat⟩

end Witnesses

end TauCeti.Excellence

namespace AlgebraicGeometry

open CategoryTheory TopologicalSpace

section ExcellentScheme

/-- A scheme `X` is *excellent* if the section ring `Γ(X, U)` is an excellent ring for every affine
open subscheme `U ⊆ X`. -/
class IsExcellentScheme (X : Scheme.{u}) : Prop where
  /-- Every affine open section ring of an excellent scheme is an excellent ring. -/
  isExcellentRing_affineOpens
    : ∀ U : X.affineOpens, PaperLib.AlgebraicGeometry.ResolutionOfSingularities.IsExcellentRing Γ(X,
    U)

attribute [instance] IsExcellentScheme.isExcellentRing_affineOpens

/-- A scheme `X` is excellent if and only if the section ring `Γ(X, U)` is an excellent ring for
every affine open subscheme `U ⊆ X`. -/
@[grind =]
theorem isExcellentScheme_iff (X : Scheme.{u}) :
    IsExcellentScheme
      X ↔ ∀ U : X.affineOpens, PaperLib.AlgebraicGeometry.ResolutionOfSingularities.IsExcellentRing
      Γ(X, U) :=
  ⟨fun ⟨h⟩ ↦ h, fun h ↦ ⟨h⟩⟩

namespace IsExcellentScheme

/-- Every excellent scheme is locally Noetherian. -/
instance toIsLocallyNoetherian {X : Scheme.{u}} [IsExcellentScheme X] :
    IsLocallyNoetherian X where
  component_noetherian U := (IsExcellentScheme.isExcellentRing_affineOpens U).toIsNoetherian

/-- Every excellent scheme is a J-2 scheme. -/
instance toIsJ2Scheme {X : Scheme.{u}} [IsExcellentScheme X] :
    IsJ2Scheme X where
  isJ2_section U := (IsExcellentScheme.isExcellentRing_affineOpens U).toIsJ2

end IsExcellentScheme

/-- Every excellent scheme `X` has Zariski-open regular locus `X.regularLocus`. -/
theorem IsExcellentScheme.isOpen_regularLocus (X : Scheme.{u}) [IsExcellentScheme X] :
    IsOpen X.regularLocus :=
  IsJ2Scheme.isOpen_regularLocus X

/-- The source of an open immersion into an excellent scheme is an excellent scheme. -/
theorem IsExcellentScheme.of_isOpenImmersion {X Y : Scheme.{u}} (f : X ⟶ Y) [IsOpenImmersion f]
    [IsExcellentScheme Y] : IsExcellentScheme X where
  isExcellentRing_affineOpens U :=
    have : PaperLib.AlgebraicGeometry.ResolutionOfSingularities.IsExcellentRing Γ(Y, f ''ᵁ U) :=
      IsExcellentScheme.isExcellentRing_affineOpens ⟨f ''ᵁ U, U.property.image_of_isOpenImmersion f⟩
    PaperLib.AlgebraicGeometry.ResolutionOfSingularities.IsExcellentRing.of_ringEquiv
      (f.appIso U).commRingCatIsoToRingEquiv

namespace IsExcellentScheme

/-- Every open subscheme of an excellent scheme is an excellent scheme. -/
instance opens {X : Scheme.{u}} [IsExcellentScheme X] (U : X.Opens) :
    IsExcellentScheme U :=
  IsExcellentScheme.of_isOpenImmersion U.ι

end IsExcellentScheme

private lemma isExcellentScheme_of_affine_cover {X : Scheme.{u}} {ι : Type*}
    {S : ι → X.affineOpens} (hS : (⨆ i, S i : X.Opens) = ⊤)
    (hS' : ∀ i, PaperLib.AlgebraicGeometry.ResolutionOfSingularities.IsExcellentRing Γ(X,
      S i)) : IsExcellentScheme X := by
  refine ⟨fun U ↦ ?_⟩
  induction U using of_affine_open_cover S hS with
  | basicOpen U f hExc =>
    have := U.prop.isLocalization_basicOpen f
    exact PaperLib.AlgebraicGeometry.ResolutionOfSingularities.IsExcellentRing.of_isLocalization
      (.powers f) Γ(X, X.basicOpen f)
  | openCover U s hs hExc =>
    have htop : Ideal.span (s : Set Γ(X, U)) = ⊤ := hs
    refine (TauCeti.Excellence.isExcellentRing_iff_of_span_eq_top htop).mpr fun f hf ↦ ?_
    have : PaperLib.AlgebraicGeometry.ResolutionOfSingularities.IsExcellentRing Γ(X,
      X.basicOpen f) := hExc ⟨f, hf⟩
    have := U.prop.isLocalization_basicOpen f
    let e := IsLocalization.algEquiv (.powers f) (Localization.Away f) Γ(X, X.basicOpen f)
    exact PaperLib.AlgebraicGeometry.ResolutionOfSingularities.IsExcellentRing.of_ringEquiv
      e.symm.toRingEquiv
  | hU i => exact hS' i

/-- For any commutative ring `R`, the affine scheme `Spec R` is excellent if and only if `R` is an
excellent ring. -/
@[simp 1100]
theorem isExcellentScheme_spec_iff (R : CommRingCat.{u}) :
    IsExcellentScheme
      (Spec R) ↔ PaperLib.AlgebraicGeometry.ResolutionOfSingularities.IsExcellentRing R := by
  refine ⟨fun h ↦ ?_, fun _ ↦ ?_⟩
  · have : PaperLib.AlgebraicGeometry.ResolutionOfSingularities.IsExcellentRing
        Γ(Spec R, (⟨⊤, isAffineOpen_top (Spec R)⟩ : (Spec R).affineOpens)) :=
      h.isExcellentRing_affineOpens ⟨⊤, isAffineOpen_top (Spec R)⟩
    exact PaperLib.AlgebraicGeometry.ResolutionOfSingularities.IsExcellentRing.of_ringEquiv
      (Scheme.ΓSpecIso R).commRingCatIsoToRingEquiv
  · exact isExcellentScheme_of_affine_cover
      (S := fun _ : Unit ↦ ⟨⊤, isAffineOpen_top (Spec R)⟩) (by simp)
      fun _ ↦ PaperLib.AlgebraicGeometry.ResolutionOfSingularities.IsExcellentRing.of_ringEquiv
        (Scheme.ΓSpecIso R).symm.commRingCatIsoToRingEquiv

/-- The spectrum of an excellent commutative ring is an excellent scheme. -/
instance
  isExcellentScheme_spec
  (R : CommRingCat.{u}) [PaperLib.AlgebraicGeometry.ResolutionOfSingularities.IsExcellentRing R] :
    IsExcellentScheme (Spec R) :=
  (isExcellentScheme_spec_iff R).mpr ‹_›

/-- Being an excellent scheme is local on open covers: `X` is excellent if and only if every member
`𝒰.X i` of an open cover `𝒰` is excellent. -/
theorem isExcellentScheme_iff_openCover {X : Scheme.{u}} (𝒰 : X.OpenCover) :
    IsExcellentScheme X ↔ ∀ i, IsExcellentScheme (𝒰.X i) := by
  refine ⟨fun _ i ↦ IsExcellentScheme.of_isOpenImmersion (𝒰.f i), fun h ↦ ?_⟩
  let fS : (Σ i : 𝒰.I₀, (𝒰.X i).affineOpens) → X.affineOpens := fun ⟨i, V⟩ ↦
    ⟨(𝒰.f i) ''ᵁ V.val, V.property.image_of_isOpenImmersion (𝒰.f i)⟩
  refine isExcellentScheme_of_affine_cover (S := fS) ?_ ?_
  · rw [eq_top_iff]
    intro x _
    obtain ⟨y, hy⟩ := 𝒰.covers x
    obtain ⟨_, ⟨V, hV, rfl⟩, hyV, -⟩ :=
      (𝒰.X (𝒰.idx x)).isBasis_affineOpens.exists_subset_of_mem_open
        (Set.mem_univ y) isOpen_univ
    exact Opens.mem_iSup.mpr ⟨⟨𝒰.idx x, ⟨V, hV⟩⟩, ⟨y, hyV, hy⟩⟩
  · rintro ⟨i, V⟩
    have : IsExcellentScheme (𝒰.X i) := h i
    have : PaperLib.AlgebraicGeometry.ResolutionOfSingularities.IsExcellentRing Γ(𝒰.X i, V) :=
      inferInstance
    exact PaperLib.AlgebraicGeometry.ResolutionOfSingularities.IsExcellentRing.of_ringEquiv
      ((𝒰.f i).appIso V.val).symm.commRingCatIsoToRingEquiv

end ExcellentScheme

section SchemeWitnesses

/-- Positive non-vacuity witness: `Spec ℚ` is an excellent scheme. -/
theorem isExcellentScheme_spec_rat : IsExcellentScheme (Spec (.of ℚ)) :=
  inferInstance

/-- Positive non-vacuity witness: `Spec (ℚ × ℚ)` is an excellent scheme. -/
theorem isExcellentScheme_spec_prod_rat : IsExcellentScheme (Spec (.of (ℚ × ℚ))) :=
  inferInstance

/-- Negative non-tautology witness: `Spec (ℕ → ℚ)` is not an excellent scheme. -/
theorem not_isExcellentScheme_spec_nat_fun_rat :
    ¬ IsExcellentScheme (Spec (.of (ℕ → ℚ))) := by
  rw [isExcellentScheme_spec_iff]
  exact TauCeti.Excellence.not_isExcellentRing_nat_fun_rat

/-- Non-tautology witness: there exists a nonempty scheme that is not excellent. -/
theorem exists_nonempty_not_isExcellentScheme :
    ∃ X : Scheme.{0}, Nonempty X ∧ ¬ IsExcellentScheme X :=
  ⟨Spec (.of (ℕ → ℚ)), inferInstanceAs (Nonempty (PrimeSpectrum (ℕ → ℚ))),
    not_isExcellentScheme_spec_nat_fun_rat⟩

/-- Non-vacuity witness: there exists a `Nontrivial` excellent scheme (`Spec (ℚ × ℚ)`). -/
theorem exists_nontrivial_isExcellentScheme :
    ∃ X : Scheme.{0}, Nontrivial X ∧ IsExcellentScheme X := by
  let p₁ : PrimeSpectrum (ℚ × ℚ) := ⟨Ideal.comap (RingHom.fst ℚ ℚ) ⊥, inferInstance⟩
  let p₂ : PrimeSpectrum (ℚ × ℚ) := ⟨Ideal.comap (RingHom.snd ℚ ℚ) ⊥, inferInstance⟩
  have hne : p₁ ≠ p₂ := fun h ↦ by
    have hmem : ((1 : ℚ), (0 : ℚ)) ∈ p₁.asIdeal := h ▸ (rfl : (0 : ℚ) = 0)
    exact one_ne_zero hmem
  exact ⟨Spec (.of (ℚ × ℚ)), ⟨⟨p₁, p₂, hne⟩⟩, isExcellentScheme_spec_prod_rat⟩

/-- Non-tautology witness: there exists a `Nontrivial` scheme (`Spec (ℕ → ℚ)`) that is not
excellent. -/
theorem exists_nontrivial_not_isExcellentScheme :
    ∃ X : Scheme.{0}, Nontrivial X ∧ ¬ IsExcellentScheme X := by
  let p₀ : PrimeSpectrum (ℕ → ℚ) :=
    ⟨Ideal.comap (Pi.evalRingHom (fun _ : ℕ ↦ ℚ) 0) ⊥, inferInstance⟩
  let p₁ : PrimeSpectrum (ℕ → ℚ) :=
    ⟨Ideal.comap (Pi.evalRingHom (fun _ : ℕ ↦ ℚ) 1) ⊥, inferInstance⟩
  have hne : p₀ ≠ p₁ := fun h ↦ by
    let δ : ℕ → ℚ := fun n ↦ if n = 0 then 1 else 0
    have hmem : δ ∈ p₀.asIdeal := h ▸ (by simp [p₁, δ] : δ ∈ p₁.asIdeal)
    simp [p₀, δ] at hmem
  exact ⟨Spec (.of (ℕ → ℚ)), ⟨⟨p₀, p₁, hne⟩⟩, not_isExcellentScheme_spec_nat_fun_rat⟩

end SchemeWitnesses

section ArtinSchreierObstruction

/-- **Positive-characteristic Artin–Schreier differential obstruction**: over any commutative ring
`k` of characteristic `p` (in particular any field of characteristic `p > 0`), the partial
derivative $\partial/\partial X_1$ vanishes identically on the Artin–Schreier polynomial
$f = X_0^p - X_0 - X_1^p \in k[X_0, X_1]$, and both partial derivatives $\partial/\partial X_0$ and
$\partial/\partial X_1$ vanish identically on the purely inseparable polynomial
$g = X_0^p - X_1^p \in k[X_0, X_1]$. -/
theorem pderiv_artinSchreier_eq_zero (k : Type u) (p : ℕ) [CommRing k] [CharP k p] :
    MvPolynomial.pderiv (1 : Fin 2)
        ((MvPolynomial.X 0 : MvPolynomial (Fin 2) k) ^ p - MvPolynomial.X 0 -
          MvPolynomial.X 1 ^ p) = 0 ∧
      MvPolynomial.pderiv (0 : Fin 2)
        ((MvPolynomial.X 0 : MvPolynomial (Fin 2) k) ^ p - MvPolynomial.X 1 ^ p) = 0 ∧
      MvPolynomial.pderiv (1 : Fin 2)
        ((MvPolynomial.X 0 : MvPolynomial (Fin 2) k) ^ p - MvPolynomial.X 1 ^ p) = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · simp [MvPolynomial.pderiv_X_of_ne (show (0 : Fin 2) ≠ 1 by decide)]
  · simp [MvPolynomial.pderiv_X_of_ne (show (1 : Fin 2) ≠ 0 by decide)]
  · simp [MvPolynomial.pderiv_X_of_ne (show (0 : Fin 2) ≠ 1 by decide)]

end ArtinSchreierObstruction

end AlgebraicGeometry
