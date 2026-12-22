module

public import PaperLib.AlgebraicGeometry.OpenImmersion.PrincipalOpen

/-!
# Nested Distinguished Opens and Scheme-Theoretic Chart Overlaps

This module develops the algebraic tower structure of nested localizations away from elements
$f, h \in R$ satisfying $D(h) \subseteq D(f)$, the induced affine transition open immersions
$\mathrm{Spec}(P) \hookrightarrow \mathrm{Spec}(S)$, and the cartesian pullback squares identifying
scheme-theoretic intersections of principal open charts with spectra of localizations:

- Over any commutative semiring $R$, whenever $D(h) \le D(f)$ in $\mathrm{Spec}(R)$,
  `PrimeSpectrum.localizationAwayLiftOfBasicOpenLe` constructs the unique $R$-algebra homomorphism
  $\lambda_{f, h} : S \toₐ[R] P$ between any localizations $S$ away from $f$ and $P$ away from $h$,
  satisfying functorial identity and composition laws, equipping $P$ as a localization of $S$ away
  from $\varphi_f(h)$, and mapping $\mathrm{Spec}(P)$ onto $D(\varphi_f(h)) \subseteq
  \mathrm{Spec}(S)$ via prime contraction.
- Over any commutative ring $R$ with localizations in the same universe,
  `AlgebraicGeometry.specLocalizationAwayLiftHom` defines the principal open transition morphism
  $u_{f, h} : \mathrm{Spec}(P) \longrightarrow \mathrm{Spec}(S)$, establishes its `IsOpenImmersion`
  instance, open range $D(\varphi_f(h))$, uniqueness over $\mathrm{Spec}(R)$, equality with
  `IsOpenImmersion.lift`, functoriality, and compatibility with
  `AlgebraicGeometry.basicOpenIsoSpecLocalizationAway` and `Scheme.homOfLE`.
- Whenever $D(h) = D(f) \cap D(g)$ in $\mathrm{Spec}(R)$,
  `AlgebraicGeometry.isPullback_specLocalizationAway_of_basicOpen_eq_inf` and
  `AlgebraicGeometry.specLocalizationAwayIsoPullback` establish the cartesian pullback square and
  canonical scheme isomorphism
  $\mathrm{Spec}(P) \cong \mathrm{Spec}(S) \times_{\mathrm{Spec}(R)} \mathrm{Spec}(S')$.
- Specializing to $h = f g$ connects `IsLocalization.Away.awayToAwayRight` and
  `IsLocalization.Away.awayToAwayLeft` to `specAwayToAwayRightHom` and `specAwayToAwayLeftHom`,
  with open ranges $D(\varphi_f(g))$ and $D(\varphi_g(f))$ and canonical fiber product isomorphism
  `specLocalizationAwayMulIsoPullback`.
- Concrete `[Nontrivial]` witnesses over $\mathbb{Z}$ with $f = 2$, $g = 3$, and $f g = 6$ exhibit
  distinct primes $(0)$ and $(5)$ in $\mathrm{Spec}(\mathbb{Z}[1/6])$ and verify that neither
  overlap projection onto $\mathrm{Spec}(\mathbb{Z}[1/2])$ or $\mathrm{Spec}(\mathbb{Z}[1/3])$ is
  surjective.

## Main declarations

- `PrimeSpectrum.localizationAwayLiftOfBasicOpenLe`,
  `PrimeSpectrum.localizationAwayLiftOfBasicOpenLe_def`,
  `PrimeSpectrum.localizationAwayLiftOfBasicOpenLe_algebraMap`,
  `PrimeSpectrum.toRingHom_localizationAwayLiftOfBasicOpenLe`,
  `PrimeSpectrum.subsingleton_algHom_of_isLocalizationAway`,
  `PrimeSpectrum.eq_localizationAwayLiftOfBasicOpenLe`,
  `PrimeSpectrum.uniqueLocalizationAwayAlgHom`,
  `PrimeSpectrum.localizationAwayLiftOfBasicOpenLe_self`,
  `PrimeSpectrum.localizationAwayLiftOfBasicOpenLe_comp`,
  `PrimeSpectrum.isLocalization_away_of_basicOpen_le`,
  `PrimeSpectrum.range_comap_localizationAwayLiftOfBasicOpenLe`,
  `PrimeSpectrum.range_comap_awayToAwayRight`,
  `PrimeSpectrum.range_comap_awayToAwayLeft`: canonical $R$-algebra transition map for
  $D(h) \le D(f)$, uniqueness, functoriality, tower `IsLocalization.Away` structure, and spectral
  contraction ranges.
- `AlgebraicGeometry.specLocalizationAwayLiftHom`,
  `AlgebraicGeometry.specLocalizationAwayLiftHom_def`,
  `AlgebraicGeometry.specLocalizationAwayLiftHom_apply`,
  `AlgebraicGeometry.specLocalizationAwayLiftHom_comp_algebraMap`,
  `AlgebraicGeometry.instIsOpenImmersionSpecLocalizationAwayLiftHom`,
  `AlgebraicGeometry.opensRange_specLocalizationAwayLiftHom`,
  `AlgebraicGeometry.specLocalizationAwayLiftHom_eq_lift`,
  `AlgebraicGeometry.eq_specLocalizationAwayLiftHom_of_comp`,
  `AlgebraicGeometry.specLocalizationAwayLiftHom_self`,
  `AlgebraicGeometry.specLocalizationAwayLiftHom_comp`,
  `AlgebraicGeometry.basicOpenIsoSpecLocalizationAway_inv_homOfLE`,
  `AlgebraicGeometry.homOfLE_basicOpenIsoSpecLocalizationAway_hom`: scheme-theoretic transition
  open immersion, open range, uniqueness, functoriality, and compatibility with
  `basicOpenIsoSpecLocalizationAway`.
- `AlgebraicGeometry.isPullback_specLocalizationAway_of_basicOpen_eq_inf`,
  `AlgebraicGeometry.specLocalizationAwayIsoPullback`,
  `AlgebraicGeometry.specLocalizationAwayIsoPullback_def`,
  `AlgebraicGeometry.specLocalizationAwayIsoPullback_hom_fst`,
  `AlgebraicGeometry.specLocalizationAwayIsoPullback_hom_snd`,
  `AlgebraicGeometry.specLocalizationAwayIsoPullback_inv_left`,
  `AlgebraicGeometry.specLocalizationAwayIsoPullback_inv_right`: general overlap pullback square
  and scheme isomorphism for $D(h) = D(f) \sqcap D(g)$.
- `AlgebraicGeometry.specAwayToAwayRightHom`, `AlgebraicGeometry.specAwayToAwayRightHom_def`,
  `AlgebraicGeometry.specAwayToAwayRightHom_apply`,
  `AlgebraicGeometry.specAwayToAwayRightHom_eq_liftHom`,
  `AlgebraicGeometry.instIsOpenImmersionSpecAwayToAwayRightHom`,
  `AlgebraicGeometry.specAwayToAwayRightHom_comp_algebraMap`,
  `AlgebraicGeometry.opensRange_specAwayToAwayRightHom`,
  `AlgebraicGeometry.specAwayToAwayLeftHom`, `AlgebraicGeometry.specAwayToAwayLeftHom_def`,
  `AlgebraicGeometry.specAwayToAwayLeftHom_apply`,
  `AlgebraicGeometry.specAwayToAwayLeftHom_eq_liftHom`,
  `AlgebraicGeometry.instIsOpenImmersionSpecAwayToAwayLeftHom`,
  `AlgebraicGeometry.specAwayToAwayLeftHom_comp_algebraMap`,
  `AlgebraicGeometry.opensRange_specAwayToAwayLeftHom`,
  `AlgebraicGeometry.isPullback_specLocalizationAway_mul`,
  `AlgebraicGeometry.specLocalizationAwayMulIsoPullback`,
  `AlgebraicGeometry.specLocalizationAwayMulIsoPullback_def`,
  `AlgebraicGeometry.specLocalizationAwayMulIsoPullback_hom_fst`,
  `AlgebraicGeometry.specLocalizationAwayMulIsoPullback_hom_snd`,
  `AlgebraicGeometry.specLocalizationAwayMulIsoPullback_inv_right`,
  `AlgebraicGeometry.specLocalizationAwayMulIsoPullback_inv_left`: multiplicative overlap
  projections, open ranges, pullback square, and fiber product isomorphism.
- `AlgebraicGeometry.nontrivial_spec_localizationAway_six_int`,
  `AlgebraicGeometry.nontrivial_pullback_spec_localizationAway_two_three_int`,
  `AlgebraicGeometry.not_surjective_overlap_fst_two_three_int`,
  `AlgebraicGeometry.not_surjective_overlap_snd_two_three_int`: concrete `[Nontrivial]` and
  properness witnesses for $\mathrm{Spec}(\mathbb{Z}[1/6]) \cong \mathrm{Spec}(\mathbb{Z}[1/2])
  \times_{\mathrm{Spec}(\mathbb{Z})} \mathrm{Spec}(\mathbb{Z}[1/3])$.
-/

@[expose] public section

universe u v w z

namespace PrimeSpectrum

section CommSemiring

variable {R : Type u} [CommSemiring R]

section TransitionLift

variable (S : Type v) (P : Type w) [CommSemiring S] [CommSemiring P] [Algebra R S] [Algebra R P]

/-- Out of any localization $S$ of $R$ away from $f$, there is at most one $R$-algebra
homomorphism into any commutative $R$-algebra $P$. -/
theorem subsingleton_algHom_of_isLocalizationAway (f : R) [IsLocalization.Away f S] :
    Subsingleton (S →ₐ[R] P) :=
  ⟨fun ψ₁ ψ₂ ↦ AlgHom.toRingHom_injective <| IsLocalization.ringHom_ext (.powers f) <|
    RingHom.ext fun r ↦ (ψ₁.commutes r).trans (ψ₂.commutes r).symm⟩

variable {f h : R} [IsLocalization.Away f S] [IsLocalization.Away h P]

/-- Given localizations $S$ away from $f \in R$ and $P$ away from $h \in R$ with
$D(h) \le D(f)$ in $\mathrm{Spec}(R)$, `localizationAwayLiftOfBasicOpenLe S P hle` is the unique
$R$-algebra homomorphism $S \toₐ[R] P$ induced by the invertibility of `algebraMap R P f`. -/
noncomputable def localizationAwayLiftOfBasicOpenLe
    (hle : PrimeSpectrum.basicOpen h ≤ PrimeSpectrum.basicOpen f) : S →ₐ[R] P :=
  IsLocalization.Away.liftAlgHom (A := R) (S := S) (P := P) (f := Algebra.ofId R P) f
    ((basicOpen_le_basicOpen_iff_algebraMap_isUnit (S := P)).mp hle)

/-- Definitional unfolding of `PrimeSpectrum.localizationAwayLiftOfBasicOpenLe`. -/
theorem localizationAwayLiftOfBasicOpenLe_def
    (hle : PrimeSpectrum.basicOpen h ≤ PrimeSpectrum.basicOpen f) :
    localizationAwayLiftOfBasicOpenLe S P hle =
      IsLocalization.Away.liftAlgHom (A := R) (S := S) (P := P) (f := Algebra.ofId R P) f
        ((basicOpen_le_basicOpen_iff_algebraMap_isUnit (S := P)).mp hle) :=
  rfl

/-- `localizationAwayLiftOfBasicOpenLe S P hle` commutes with the $R$-algebra structure maps. -/
@[grind =]
theorem localizationAwayLiftOfBasicOpenLe_algebraMap
    (hle : PrimeSpectrum.basicOpen h ≤ PrimeSpectrum.basicOpen f) (r : R) :
    localizationAwayLiftOfBasicOpenLe S P hle (algebraMap R S r) = algebraMap R P r :=
  (localizationAwayLiftOfBasicOpenLe S P hle).commutes r

/-- Underlying ring homomorphism of `localizationAwayLiftOfBasicOpenLe S P hle` as
`IsLocalization.Away.lift`. -/
@[grind =]
theorem toRingHom_localizationAwayLiftOfBasicOpenLe
    (hle : PrimeSpectrum.basicOpen h ≤ PrimeSpectrum.basicOpen f) :
    (localizationAwayLiftOfBasicOpenLe S P hle : S →+* P) =
      IsLocalization.Away.lift f
        ((basicOpen_le_basicOpen_iff_algebraMap_isUnit (S := P)).mp hle) :=
  rfl

/-- When $D(h) \le D(f)$, `localizationAwayLiftOfBasicOpenLe S P hle` is the unique $R$-algebra
homomorphism $S \toₐ[R] P$. -/
@[instance_reducible]
noncomputable def uniqueLocalizationAwayAlgHom
    (hle : PrimeSpectrum.basicOpen h ≤ PrimeSpectrum.basicOpen f) : Unique (S →ₐ[R] P) where
  default := localizationAwayLiftOfBasicOpenLe S P hle
  uniq _ := @Subsingleton.elim _ (subsingleton_algHom_of_isLocalizationAway S P f) _ _

/-- Viewed as an $S$-algebra via `(localizationAwayLiftOfBasicOpenLe S P hle).toRingHom.toAlgebra`,
$P$ is a localization of $S$ away from `algebraMap R S h`. -/
theorem isLocalization_away_of_basicOpen_le
    (hle : PrimeSpectrum.basicOpen h ≤ PrimeSpectrum.basicOpen f) :
    @IsLocalization.Away S _ (algebraMap R S h) P _
      (localizationAwayLiftOfBasicOpenLe S P hle).toRingHom.toAlgebra := by
  let φ := localizationAwayLiftOfBasicOpenLe S P hle
  let _ : Algebra S P := φ.toRingHom.toAlgebra
  have hφ : ∀ s : S, algebraMap S P s = φ s := fun _ ↦ rfl
  refine IsLocalization.Away.mk (algebraMap R S h) ?_ (fun z ↦ ?_) (fun s₁ s₂ hs ↦ ?_)
  · rw [hφ, localizationAwayLiftOfBasicOpenLe_algebraMap]
    exact IsLocalization.Away.algebraMap_isUnit h
  · obtain ⟨n, r, hnr⟩ := IsLocalization.Away.surj h z
    exact ⟨n, algebraMap R S r, by
      rw [hφ, hφ, localizationAwayLiftOfBasicOpenLe_algebraMap,
        localizationAwayLiftOfBasicOpenLe_algebraMap]
      exact hnr⟩
  · rw [hφ, hφ] at hs
    obtain ⟨k₁, r₁, hr₁⟩ := IsLocalization.Away.surj f s₁
    obtain ⟨k₂, r₂, hr₂⟩ := IsLocalization.Away.surj f s₂
    have heqP : algebraMap R P (f ^ k₂ * r₁) = algebraMap R P (f ^ k₁ * r₂) := by
      have hs' :
          φ (algebraMap R S f ^ k₂ * (s₁ * algebraMap R S f ^ k₁)) =
            φ (algebraMap R S f ^ k₁ * (s₂ * algebraMap R S f ^ k₂)) := by
        simp only [map_mul, map_pow, hs]; ring
      rwa [hr₁, hr₂, ← map_pow, ← map_mul, ← map_pow, ← map_mul,
        localizationAwayLiftOfBasicOpenLe_algebraMap,
        localizationAwayLiftOfBasicOpenLe_algebraMap] at hs'
    obtain ⟨q, hq⟩ := IsLocalization.Away.exists_of_eq h heqP
    refine ⟨q, (IsLocalization.Away.algebraMap_pow_isUnit (S := S) f (k₁ + k₂)).mul_right_injective
      ?_⟩
    have h1 :
        algebraMap R S f ^ (k₁ + k₂) * (algebraMap R S h ^ q * s₁) =
          algebraMap R S (h ^ q * (f ^ k₂ * r₁)) := by
      calc algebraMap R S f ^ (k₁ + k₂) * (algebraMap R S h ^ q * s₁)
          = algebraMap R S h ^ q * (algebraMap R S f ^ k₂ * (s₁ * algebraMap R S f ^ k₁)) := by
            rw [pow_add (algebraMap R S f)]; ring
        _ = algebraMap R S (h ^ q * (f ^ k₂ * r₁)) := by rw [hr₁]; simp only [map_mul, map_pow]
    have h2 :
        algebraMap R S f ^ (k₁ + k₂) * (algebraMap R S h ^ q * s₂) =
          algebraMap R S (h ^ q * (f ^ k₁ * r₂)) := by
      calc algebraMap R S f ^ (k₁ + k₂) * (algebraMap R S h ^ q * s₂)
          = algebraMap R S h ^ q * (algebraMap R S f ^ k₁ * (s₂ * algebraMap R S f ^ k₂)) := by
            rw [pow_add (algebraMap R S f)]; ring
        _ = algebraMap R S (h ^ q * (f ^ k₁ * r₂)) := by rw [hr₂]; simp only [map_mul, map_pow]
    exact h1.trans ((congrArg (algebraMap R S) hq).trans h2.symm)

/-- Prime contraction along `localizationAwayLiftOfBasicOpenLe S P hle` maps $\mathrm{Spec}(P)$
onto the distinguished basic open subset $D(\mathrm{algebraMap}\, R\, S\, h) \subseteq
\mathrm{Spec}(S)$. -/
theorem range_comap_localizationAwayLiftOfBasicOpenLe
    (hle : PrimeSpectrum.basicOpen h ≤ PrimeSpectrum.basicOpen f) :
    Set.range (PrimeSpectrum.comap (localizationAwayLiftOfBasicOpenLe S P hle : S →+* P)) =
      (PrimeSpectrum.basicOpen (algebraMap R S h) : Set (PrimeSpectrum S)) := by
  let _ : Algebra S P := (localizationAwayLiftOfBasicOpenLe S P hle).toRingHom.toAlgebra
  have : IsLocalization.Away (algebraMap R S h) P := isLocalization_away_of_basicOpen_le S P hle
  exact localization_away_comap_range P (algebraMap R S h)

end TransitionLift

/-- Any $R$-algebra homomorphism $\psi : S \toₐ[R] P$ between localizations away from $f$ and $h$
with $D(h) \le D(f)$ equals `localizationAwayLiftOfBasicOpenLe S P hle`. -/
theorem eq_localizationAwayLiftOfBasicOpenLe {S : Type v} {P : Type w} [CommSemiring S]
    [CommSemiring P] [Algebra R S] [Algebra R P] {f h : R} [IsLocalization.Away f S]
    [IsLocalization.Away h P] (hle : PrimeSpectrum.basicOpen h ≤ PrimeSpectrum.basicOpen f)
    (ψ : S →ₐ[R] P) :
    ψ = localizationAwayLiftOfBasicOpenLe S P hle :=
  (uniqueLocalizationAwayAlgHom S P hle).uniq ψ

/-- On a single localization $S$ away from $f$, `localizationAwayLiftOfBasicOpenLe` is the
identity $R$-algebra homomorphism. -/
@[simp]
theorem localizationAwayLiftOfBasicOpenLe_self (S : Type v) [CommSemiring S] [Algebra R S]
    {f : R} [IsLocalization.Away f S]
    (hle : PrimeSpectrum.basicOpen f ≤ PrimeSpectrum.basicOpen f := le_rfl) :
    localizationAwayLiftOfBasicOpenLe S S hle = AlgHom.id R S :=
  (eq_localizationAwayLiftOfBasicOpenLe hle (AlgHom.id R S)).symm

/-- For nested distinguished basic opens $D(k) \le D(h) \le D(f)$ and corresponding localizations
$S, P, Q$, the transition $R$-algebra homomorphisms compose functorially. -/
@[simp]
theorem localizationAwayLiftOfBasicOpenLe_comp (S : Type v) (P : Type w) (Q : Type z)
    [CommSemiring S] [CommSemiring P] [CommSemiring Q] [Algebra R S] [Algebra R P] [Algebra R Q]
    {f h k : R} [IsLocalization.Away f S] [IsLocalization.Away h P] [IsLocalization.Away k Q]
    (hhf : PrimeSpectrum.basicOpen h ≤ PrimeSpectrum.basicOpen f)
    (hkh : PrimeSpectrum.basicOpen k ≤ PrimeSpectrum.basicOpen h) :
    (localizationAwayLiftOfBasicOpenLe P Q hkh).comp (localizationAwayLiftOfBasicOpenLe S P hhf) =
      localizationAwayLiftOfBasicOpenLe S Q (hkh.trans hhf) :=
  eq_localizationAwayLiftOfBasicOpenLe (hkh.trans hhf) _

private lemma basicOpen_mul_of_isUnit_left {A : Type*} [CommSemiring A] {u x : A}
    (hu : IsUnit u) : PrimeSpectrum.basicOpen (u * x) = PrimeSpectrum.basicOpen x := by
  ext q
  simp only [SetLike.mem_coe, mem_basicOpen, q.isPrime.mul_mem_iff_mem_or_mem]
  exact not_iff_not.mpr ⟨fun hux ↦ hux.resolve_left
    (fun h ↦ q.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h hu)), Or.inr⟩

/-- Prime contraction along `IsLocalization.Away.awayToAwayRight f g` from $\mathrm{Spec}(P)$ to
$\mathrm{Spec}(S)$ has set-theoretic range equal to $D(\mathrm{algebraMap}\, R\, S\, g)$. -/
theorem range_comap_awayToAwayRight (S : Type v) (P : Type w) [CommSemiring S] [CommSemiring P]
    [Algebra R S] [Algebra R P] (f g : R) [IsLocalization.Away f S]
    [IsLocalization.Away (f * g) P] :
    Set.range (PrimeSpectrum.comap (IsLocalization.Away.awayToAwayRight f g : S →+* P)) =
      (PrimeSpectrum.basicOpen (algebraMap R S g) : Set (PrimeSpectrum S)) := by
  have heq :
      (IsLocalization.Away.awayToAwayRight f g : S →+* P) =
        (localizationAwayLiftOfBasicOpenLe S P (basicOpen_mul_le_left f g) : S →+* P) :=
    (IsLocalization.lift_unique _ fun r ↦
      localizationAwayLiftOfBasicOpenLe_algebraMap S P (basicOpen_mul_le_left f g) r).symm
  rw [heq, range_comap_localizationAwayLiftOfBasicOpenLe, map_mul,
    basicOpen_mul_of_isUnit_left (IsLocalization.Away.algebraMap_isUnit f)]

/-- Prime contraction along `IsLocalization.Away.awayToAwayLeft g f` from $\mathrm{Spec}(P)$ to
$\mathrm{Spec}(S')$ has set-theoretic range equal to $D(\mathrm{algebraMap}\, R\, S'\, f)$. -/
theorem range_comap_awayToAwayLeft (S' : Type v) (P : Type w) [CommSemiring S'] [CommSemiring P]
    [Algebra R S'] [Algebra R P] (f g : R) [IsLocalization.Away g S']
    [IsLocalization.Away (f * g) P] :
    Set.range (PrimeSpectrum.comap (IsLocalization.Away.awayToAwayLeft g f : S' →+* P)) =
      (PrimeSpectrum.basicOpen (algebraMap R S' f) : Set (PrimeSpectrum S')) := by
  have heq :
      (IsLocalization.Away.awayToAwayLeft g f : S' →+* P) =
        (localizationAwayLiftOfBasicOpenLe S' P (basicOpen_mul_le_right f g) : S' →+* P) :=
    (IsLocalization.lift_unique _ fun r ↦
      localizationAwayLiftOfBasicOpenLe_algebraMap S' P (basicOpen_mul_le_right f g) r).symm
  rw [heq, range_comap_localizationAwayLiftOfBasicOpenLe, map_mul, mul_comm,
    basicOpen_mul_of_isUnit_left (IsLocalization.Away.algebraMap_isUnit g)]

end CommSemiring

end PrimeSpectrum

namespace AlgebraicGeometry

open CategoryTheory Limits TopologicalSpace

section NestedOpens

variable {R : Type u} [CommRing R]

section TransitionHom

variable (S P : Type u) [CommRing S] [CommRing P] [Algebra R S] [Algebra R P]
  {f h : R} [IsLocalization.Away f S] [IsLocalization.Away h P]

/-- For localizations $S$ and $P$ of $R$ away from $f$ and $h$ in the same universe with
$D(h) \le D(f)$ in $\mathrm{Spec}(R)$, `specLocalizationAwayLiftHom S P hle` is the principal open
transition morphism $\mathrm{Spec}(P) \longrightarrow \mathrm{Spec}(S)$ induced by
`PrimeSpectrum.localizationAwayLiftOfBasicOpenLe`. -/
noncomputable def specLocalizationAwayLiftHom
    (hle : PrimeSpectrum.basicOpen h ≤ PrimeSpectrum.basicOpen f) :
    Spec (.of P) ⟶ Spec (.of S) :=
  Spec.map (CommRingCat.ofHom (PrimeSpectrum.localizationAwayLiftOfBasicOpenLe S P hle).toRingHom)

/-- Definitional unfolding of `AlgebraicGeometry.specLocalizationAwayLiftHom`. -/
theorem specLocalizationAwayLiftHom_def
    (hle : PrimeSpectrum.basicOpen h ≤ PrimeSpectrum.basicOpen f) :
    specLocalizationAwayLiftHom S P hle =
      Spec.map (CommRingCat.ofHom
        (PrimeSpectrum.localizationAwayLiftOfBasicOpenLe S P hle).toRingHom) :=
  rfl

/-- Underlying point action of `specLocalizationAwayLiftHom S P hle` via `PrimeSpectrum.comap`. -/
@[simp, grind =]
theorem specLocalizationAwayLiftHom_apply
    (hle : PrimeSpectrum.basicOpen h ≤ PrimeSpectrum.basicOpen f) (p : Spec (.of P)) :
    specLocalizationAwayLiftHom S P hle p =
      PrimeSpectrum.comap (PrimeSpectrum.localizationAwayLiftOfBasicOpenLe S P hle : S →+* P) p :=
  rfl

/-- Composing `specLocalizationAwayLiftHom S P hle` with `Spec.algebraMap R S` recovers
`Spec.algebraMap R P`. -/
@[reassoc (attr := simp)]
theorem specLocalizationAwayLiftHom_comp_algebraMap
    (hle : PrimeSpectrum.basicOpen h ≤ PrimeSpectrum.basicOpen f) :
    specLocalizationAwayLiftHom S P hle ≫ Spec.algebraMap R S = Spec.algebraMap R P := by
  rw [specLocalizationAwayLiftHom_def, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
    AlgHom.toRingHom_eq_coe, PrimeSpectrum.toRingHom_localizationAwayLiftOfBasicOpenLe,
    IsLocalization.Away.lift_comp]

/-- Whenever $D(h) \le D(f)$, the principal open transition morphism
$\mathrm{Spec}(P) \longrightarrow \mathrm{Spec}(S)$ is an open immersion of schemes. -/
instance instIsOpenImmersionSpecLocalizationAwayLiftHom
    (hle : PrimeSpectrum.basicOpen h ≤ PrimeSpectrum.basicOpen f) :
    IsOpenImmersion (specLocalizationAwayLiftHom S P hle) := by
  let _ : Algebra S P :=
    (PrimeSpectrum.localizationAwayLiftOfBasicOpenLe S P hle).toRingHom.toAlgebra
  have : IsLocalization.Away (algebraMap R S h) P :=
    PrimeSpectrum.isLocalization_away_of_basicOpen_le S P hle
  exact IsOpenImmersion.of_isLocalization (R := S) (S := P) (algebraMap R S h)

/-- The open range of `specLocalizationAwayLiftHom S P hle` in $\mathrm{Spec}(S)$ equals the
distinguished basic open subset $D(\mathrm{algebraMap}\, R\, S\, h)$. -/
@[simp, grind =]
theorem opensRange_specLocalizationAwayLiftHom
    (hle : PrimeSpectrum.basicOpen h ≤ PrimeSpectrum.basicOpen f) :
    (specLocalizationAwayLiftHom S P hle).opensRange =
      PrimeSpectrum.basicOpen (algebraMap R S h) :=
  Opens.ext (PrimeSpectrum.range_comap_localizationAwayLiftOfBasicOpenLe S P hle)

/-- `specLocalizationAwayLiftHom S P hle` coincides with the universal open-immersion lift
`IsOpenImmersion.lift` of `Spec.algebraMap R P` along `Spec.algebraMap R S`. -/
theorem specLocalizationAwayLiftHom_eq_lift
    (hle : PrimeSpectrum.basicOpen h ≤ PrimeSpectrum.basicOpen f)
    [IsOpenImmersion (Spec.algebraMap R S)] :
    specLocalizationAwayLiftHom S P hle =
      IsOpenImmersion.lift (Spec.algebraMap R S) (Spec.algebraMap R P)
        (by
          rw [range_specAlgebraMap_of_isLocalizationAway S f,
            range_specAlgebraMap_of_isLocalizationAway P h]
          exact hle) :=
  IsOpenImmersion.lift_uniq (Spec.algebraMap R S) (Spec.algebraMap R P) _
    (specLocalizationAwayLiftHom S P hle) (specLocalizationAwayLiftHom_comp_algebraMap S P hle)

/-- Uniqueness of the scheme morphism $\mathrm{Spec}(P) \longrightarrow \mathrm{Spec}(S)$ over
$\mathrm{Spec}(R)$ when $D(h) \le D(f)$. -/
theorem eq_specLocalizationAwayLiftHom_of_comp
    (hle : PrimeSpectrum.basicOpen h ≤ PrimeSpectrum.basicOpen f)
    {ψ : Spec (.of P) ⟶ Spec (.of S)}
    (hψ : ψ ≫ Spec.algebraMap R S = Spec.algebraMap R P) :
    ψ = specLocalizationAwayLiftHom S P hle := by
  have : IsOpenImmersion (Spec.algebraMap R S) := IsOpenImmersion.of_isLocalization f
  rw [← cancel_mono (Spec.algebraMap R S), hψ, specLocalizationAwayLiftHom_comp_algebraMap]

/-- Whenever $D(h) \le D(f)$, the inverse scheme isomorphisms `basicOpenIsoSpecLocalizationAway`
commute with the open subscheme inclusion `(Spec (.of R)).homOfLE hle`. -/
@[reassoc]
theorem basicOpenIsoSpecLocalizationAway_inv_homOfLE
    (hle : PrimeSpectrum.basicOpen h ≤ PrimeSpectrum.basicOpen f) :
    (basicOpenIsoSpecLocalizationAway P h).inv ≫
        (Spec (.of R)).homOfLE (U := PrimeSpectrum.basicOpen h)
          (V := PrimeSpectrum.basicOpen f) hle =
      specLocalizationAwayLiftHom S P hle ≫ (basicOpenIsoSpecLocalizationAway S f).inv := by
  let Uf : (Spec (.of R)).Opens := PrimeSpectrum.basicOpen f
  let Uh : (Spec (.of R)).Opens := PrimeSpectrum.basicOpen h
  have hle' : Uh ≤ Uf := hle
  rw [← cancel_mono Uf.ι, Category.assoc, Category.assoc, (Spec (.of R)).homOfLE_ι hle',
    basicOpenIsoSpecLocalizationAway_inv_ι, basicOpenIsoSpecLocalizationAway_inv_ι,
    specLocalizationAwayLiftHom_comp_algebraMap]

/-- Whenever $D(h) \le D(f)$, the forward scheme isomorphisms `basicOpenIsoSpecLocalizationAway`
commute with `(Spec (.of R)).homOfLE hle` and `specLocalizationAwayLiftHom S P hle`. -/
@[reassoc]
theorem homOfLE_basicOpenIsoSpecLocalizationAway_hom
    (hle : PrimeSpectrum.basicOpen h ≤ PrimeSpectrum.basicOpen f) :
    (Spec (.of R)).homOfLE (U := PrimeSpectrum.basicOpen h)
        (V := PrimeSpectrum.basicOpen f) hle ≫ (basicOpenIsoSpecLocalizationAway S f).hom =
      (basicOpenIsoSpecLocalizationAway P h).hom ≫ specLocalizationAwayLiftHom S P hle := by
  let Uf : (Spec (.of R)).Opens := PrimeSpectrum.basicOpen f
  let Uh : (Spec (.of R)).Opens := PrimeSpectrum.basicOpen h
  have hle' : Uh ≤ Uf := hle
  have : IsOpenImmersion (Spec.algebraMap R S) := IsOpenImmersion.of_isLocalization f
  rw [← cancel_mono (Spec.algebraMap R S), Category.assoc, Category.assoc,
    basicOpenIsoSpecLocalizationAway_hom_algebraMap, specLocalizationAwayLiftHom_comp_algebraMap,
    (Spec (.of R)).homOfLE_ι hle', basicOpenIsoSpecLocalizationAway_hom_algebraMap]

end TransitionHom

/-- On a single localization $S$ away from $f$, `specLocalizationAwayLiftHom` is the identity
morphism on $\mathrm{Spec}(S)$. -/
@[simp]
theorem specLocalizationAwayLiftHom_self (S : Type u) [CommRing S] [Algebra R S] {f : R}
    [IsLocalization.Away f S]
    (hle : PrimeSpectrum.basicOpen f ≤ PrimeSpectrum.basicOpen f := le_rfl) :
    specLocalizationAwayLiftHom S S hle = 𝟙 (Spec (.of S)) := by
  rw [specLocalizationAwayLiftHom_def, PrimeSpectrum.localizationAwayLiftOfBasicOpenLe_self S hle]
  exact Spec.map_id (.of S)

/-- For nested distinguished basic opens $D(k) \le D(h) \le D(f)$ and localizations $S, P, Q$ away
from $f, h, k$, the principal open transition morphisms compose functorially. -/
@[reassoc (attr := simp)]
theorem specLocalizationAwayLiftHom_comp (S P Q : Type u) [CommRing S] [CommRing P] [CommRing Q]
    [Algebra R S] [Algebra R P] [Algebra R Q] {f h k : R} [IsLocalization.Away f S]
    [IsLocalization.Away h P] [IsLocalization.Away k Q]
    (hhf : PrimeSpectrum.basicOpen h ≤ PrimeSpectrum.basicOpen f)
    (hkh : PrimeSpectrum.basicOpen k ≤ PrimeSpectrum.basicOpen h) :
    specLocalizationAwayLiftHom P Q hkh ≫ specLocalizationAwayLiftHom S P hhf =
      specLocalizationAwayLiftHom S Q (hkh.trans hhf) := by
  apply eq_specLocalizationAwayLiftHom_of_comp
  rw [Category.assoc, specLocalizationAwayLiftHom_comp_algebraMap,
    specLocalizationAwayLiftHom_comp_algebraMap]

end NestedOpens

section GeneralOverlap

variable {R : Type u} [CommRing R] (S S' P : Type u) [CommRing S] [CommRing S'] [CommRing P]
  [Algebra R S] [Algebra R S'] [Algebra R P] {f g h : R} [IsLocalization.Away f S]
  [IsLocalization.Away g S'] [IsLocalization.Away h P]

/-- For any $f, g, h \in R$ satisfying $D(h) = D(f) \sqcap D(g)$ in $\mathrm{Spec}(R)$ and any
localizations $S$ away from $f$, $S'$ away from $g$, and $P$ away from $h$, the square of principal
open transition morphisms into $\mathrm{Spec}(S)$ and $\mathrm{Spec}(S')$ over $\mathrm{Spec}(R)$
is a cartesian pullback square in `Scheme`. -/
theorem isPullback_specLocalizationAway_of_basicOpen_eq_inf
    (hinf : PrimeSpectrum.basicOpen h = PrimeSpectrum.basicOpen f ⊓ PrimeSpectrum.basicOpen g) :
    IsPullback
      (specLocalizationAwayLiftHom S P (hinf.trans_le inf_le_left))
      (specLocalizationAwayLiftHom S' P (hinf.trans_le inf_le_right))
      (Spec.algebraMap R S) (Spec.algebraMap R S') := by
  have : IsOpenImmersion (Spec.algebraMap R S') := IsOpenImmersion.of_isLocalization g
  refine (IsOpenImmersion.isPullback
    (specLocalizationAwayLiftHom S' P (hinf.trans_le inf_le_right))
    (specLocalizationAwayLiftHom S P (hinf.trans_le inf_le_left))
    (Spec.algebraMap R S') (Spec.algebraMap R S) ?_ ?_).flip
  · rw [specLocalizationAwayLiftHom_comp_algebraMap, specLocalizationAwayLiftHom_comp_algebraMap]
  · rw [opensRange_specAlgebraMap_of_isLocalizationAway S' g,
      opensRange_specLocalizationAwayLiftHom, SpecMap_preimage_basicOpen]
    ext q
    change g ∉ (PrimeSpectrum.comap (algebraMap R S) q).asIdeal ↔
      h ∉ (PrimeSpectrum.comap (algebraMap R S) q).asIdeal
    have hq_f : PrimeSpectrum.comap (algebraMap R S) q ∈ PrimeSpectrum.basicOpen f := by
      have hmem : PrimeSpectrum.comap (algebraMap R S) q ∈
          (PrimeSpectrum.basicOpen f : Set (PrimeSpectrum R)) := by
        rw [← PrimeSpectrum.localization_away_comap_range S f]
        exact ⟨q, rfl⟩
      exact hmem
    have hq_iff :
        PrimeSpectrum.comap (algebraMap R S) q ∈ PrimeSpectrum.basicOpen h ↔
          PrimeSpectrum.comap (algebraMap R S) q ∈
            PrimeSpectrum.basicOpen f ⊓ PrimeSpectrum.basicOpen g := by rw [hinf]
    simp only [Opens.mem_inf, PrimeSpectrum.mem_basicOpen] at hq_iff hq_f
    exact ⟨fun hg ↦ hq_iff.mpr ⟨hq_f, hg⟩, fun hh ↦ (hq_iff.mp hh).2⟩

/-- Canonical scheme isomorphism
$\mathrm{Spec}(P) \cong \mathrm{Spec}(S) \times_{\mathrm{Spec}(R)} \mathrm{Spec}(S')$ whenever
$D(h) = D(f) \sqcap D(g)$ in $\mathrm{Spec}(R)$ and $S, S', P$ are localizations away from
$f, g, h$. -/
noncomputable def specLocalizationAwayIsoPullback
    (hinf : PrimeSpectrum.basicOpen h = PrimeSpectrum.basicOpen f ⊓ PrimeSpectrum.basicOpen g) :
    Spec (.of P) ≅
      have : IsOpenImmersion (Spec.algebraMap R S) := IsOpenImmersion.of_isLocalization f
      pullback (Spec.algebraMap R S) (Spec.algebraMap R S') :=
  have : IsOpenImmersion (Spec.algebraMap R S) := IsOpenImmersion.of_isLocalization f
  (isPullback_specLocalizationAway_of_basicOpen_eq_inf S S' P hinf).isoPullback

/-- Definitional unfolding of `AlgebraicGeometry.specLocalizationAwayIsoPullback`. -/
theorem specLocalizationAwayIsoPullback_def
    (hinf : PrimeSpectrum.basicOpen h = PrimeSpectrum.basicOpen f ⊓ PrimeSpectrum.basicOpen g) :
    specLocalizationAwayIsoPullback S S' P hinf =
      have : IsOpenImmersion (Spec.algebraMap R S) := IsOpenImmersion.of_isLocalization f
      (isPullback_specLocalizationAway_of_basicOpen_eq_inf S S' P hinf).isoPullback :=
  rfl

/-- Composing `(specLocalizationAwayIsoPullback S S' P hinf).hom` with `pullback.fst` recovers
`specLocalizationAwayLiftHom S P (hinf.trans_le inf_le_left)`. -/
@[reassoc (attr := simp)]
theorem specLocalizationAwayIsoPullback_hom_fst
    (hinf : PrimeSpectrum.basicOpen h = PrimeSpectrum.basicOpen f ⊓ PrimeSpectrum.basicOpen g)
    [HasPullback (Spec.algebraMap R S) (Spec.algebraMap R S')] :
    (specLocalizationAwayIsoPullback S S' P hinf).hom ≫
        pullback.fst (Spec.algebraMap R S) (Spec.algebraMap R S') =
      specLocalizationAwayLiftHom S P (hinf.trans_le inf_le_left) := by
  have : IsOpenImmersion (Spec.algebraMap R S) := IsOpenImmersion.of_isLocalization f
  exact (isPullback_specLocalizationAway_of_basicOpen_eq_inf S S' P hinf).isoPullback_hom_fst

/-- Composing `(specLocalizationAwayIsoPullback S S' P hinf).hom` with `pullback.snd` recovers
`specLocalizationAwayLiftHom S' P (hinf.trans_le inf_le_right)`. -/
@[reassoc (attr := simp)]
theorem specLocalizationAwayIsoPullback_hom_snd
    (hinf : PrimeSpectrum.basicOpen h = PrimeSpectrum.basicOpen f ⊓ PrimeSpectrum.basicOpen g)
    [HasPullback (Spec.algebraMap R S) (Spec.algebraMap R S')] :
    (specLocalizationAwayIsoPullback S S' P hinf).hom ≫
        pullback.snd (Spec.algebraMap R S) (Spec.algebraMap R S') =
      specLocalizationAwayLiftHom S' P (hinf.trans_le inf_le_right) := by
  have : IsOpenImmersion (Spec.algebraMap R S) := IsOpenImmersion.of_isLocalization f
  exact (isPullback_specLocalizationAway_of_basicOpen_eq_inf S S' P hinf).isoPullback_hom_snd

/-- Composing `(specLocalizationAwayIsoPullback S S' P hinf).inv` with the left transition
morphism recovers `pullback.fst`. -/
@[reassoc (attr := simp)]
theorem specLocalizationAwayIsoPullback_inv_left
    (hinf : PrimeSpectrum.basicOpen h = PrimeSpectrum.basicOpen f ⊓ PrimeSpectrum.basicOpen g)
    [HasPullback (Spec.algebraMap R S) (Spec.algebraMap R S')] :
    (specLocalizationAwayIsoPullback S S' P hinf).inv ≫
        specLocalizationAwayLiftHom S P (hinf.trans_le inf_le_left) =
      pullback.fst (Spec.algebraMap R S) (Spec.algebraMap R S') := by
  have : IsOpenImmersion (Spec.algebraMap R S) := IsOpenImmersion.of_isLocalization f
  exact (isPullback_specLocalizationAway_of_basicOpen_eq_inf S S' P hinf).isoPullback_inv_fst

/-- Composing `(specLocalizationAwayIsoPullback S S' P hinf).inv` with the right transition
morphism recovers `pullback.snd`. -/
@[reassoc (attr := simp)]
theorem specLocalizationAwayIsoPullback_inv_right
    (hinf : PrimeSpectrum.basicOpen h = PrimeSpectrum.basicOpen f ⊓ PrimeSpectrum.basicOpen g)
    [HasPullback (Spec.algebraMap R S) (Spec.algebraMap R S')] :
    (specLocalizationAwayIsoPullback S S' P hinf).inv ≫
        specLocalizationAwayLiftHom S' P (hinf.trans_le inf_le_right) =
      pullback.snd (Spec.algebraMap R S) (Spec.algebraMap R S') := by
  have : IsOpenImmersion (Spec.algebraMap R S) := IsOpenImmersion.of_isLocalization f
  exact (isPullback_specLocalizationAway_of_basicOpen_eq_inf S S' P hinf).isoPullback_inv_snd

end GeneralOverlap

section MultiplicativeOverlap

variable {R : Type u} [CommRing R]

section RightProj

variable (S P : Type u) [CommRing S] [CommRing P] [Algebra R S] [Algebra R P]
  (f g : R) [IsLocalization.Away f S] [IsLocalization.Away (f * g) P]

/-- Canonical left overlap projection morphism $\mathrm{Spec}(P) \longrightarrow \mathrm{Spec}(S)$
for localizations $S$ away from $f$ and $P$ away from $f g$, induced by
`IsLocalization.Away.awayToAwayRight f g`. -/
noncomputable def specAwayToAwayRightHom : Spec (.of P) ⟶ Spec (.of S) :=
  Spec.map (CommRingCat.ofHom (IsLocalization.Away.awayToAwayRight f g))

/-- Definitional unfolding of `AlgebraicGeometry.specAwayToAwayRightHom`. -/
theorem specAwayToAwayRightHom_def :
    specAwayToAwayRightHom S P f g =
      Spec.map (CommRingCat.ofHom (IsLocalization.Away.awayToAwayRight f g)) :=
  rfl

/-- Underlying point action of `specAwayToAwayRightHom S P f g` via `PrimeSpectrum.comap`. -/
@[simp, grind =]
theorem specAwayToAwayRightHom_apply (p : Spec (.of P)) :
    specAwayToAwayRightHom S P f g p =
      PrimeSpectrum.comap (IsLocalization.Away.awayToAwayRight f g) p :=
  rfl

/-- `specAwayToAwayRightHom S P f g` agrees with `specLocalizationAwayLiftHom` for
`PrimeSpectrum.basicOpen_mul_le_left f g`. -/
theorem specAwayToAwayRightHom_eq_liftHom :
    specAwayToAwayRightHom S P f g =
      specLocalizationAwayLiftHom S P (PrimeSpectrum.basicOpen_mul_le_left f g) := by
  apply eq_specLocalizationAwayLiftHom_of_comp
  rw [specAwayToAwayRightHom_def, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
    IsLocalization.Away.awayToAwayRight, IsLocalization.Away.lift_comp]

/-- `specAwayToAwayRightHom S P f g` is an open immersion of schemes. -/
instance instIsOpenImmersionSpecAwayToAwayRightHom :
    IsOpenImmersion (specAwayToAwayRightHom S P f g) := by
  rw [specAwayToAwayRightHom_eq_liftHom]; infer_instance

/-- Composing `specAwayToAwayRightHom S P f g` with `Spec.algebraMap R S` recovers
`Spec.algebraMap R P`. -/
@[reassoc (attr := simp)]
theorem specAwayToAwayRightHom_comp_algebraMap :
    specAwayToAwayRightHom S P f g ≫ Spec.algebraMap R S = Spec.algebraMap R P := by
  rw [specAwayToAwayRightHom_eq_liftHom, specLocalizationAwayLiftHom_comp_algebraMap]

/-- The open range of `specAwayToAwayRightHom S P f g` in $\mathrm{Spec}(S)$ equals the
distinguished basic open subset $D(\mathrm{algebraMap}\, R\, S\, g)$. -/
@[simp, grind =]
theorem opensRange_specAwayToAwayRightHom :
    (specAwayToAwayRightHom S P f g).opensRange = PrimeSpectrum.basicOpen (algebraMap R S g) :=
  Opens.ext (PrimeSpectrum.range_comap_awayToAwayRight S P f g)

end RightProj

section LeftProj

variable (S' P : Type u) [CommRing S'] [CommRing P] [Algebra R S'] [Algebra R P]
  (f g : R) [IsLocalization.Away g S'] [IsLocalization.Away (f * g) P]

/-- Canonical right overlap projection morphism
$\mathrm{Spec}(P) \longrightarrow \mathrm{Spec}(S')$ for localizations $S'$ away from $g$ and $P$
away from $f g$, induced by `IsLocalization.Away.awayToAwayLeft g f`. -/
noncomputable def specAwayToAwayLeftHom : Spec (.of P) ⟶ Spec (.of S') :=
  Spec.map (CommRingCat.ofHom (IsLocalization.Away.awayToAwayLeft g f))

/-- Definitional unfolding of `AlgebraicGeometry.specAwayToAwayLeftHom`. -/
theorem specAwayToAwayLeftHom_def :
    specAwayToAwayLeftHom S' P f g =
      Spec.map (CommRingCat.ofHom (IsLocalization.Away.awayToAwayLeft g f)) :=
  rfl

/-- Underlying point action of `specAwayToAwayLeftHom S' P f g` via `PrimeSpectrum.comap`. -/
@[simp, grind =]
theorem specAwayToAwayLeftHom_apply (p : Spec (.of P)) :
    specAwayToAwayLeftHom S' P f g p =
      PrimeSpectrum.comap (IsLocalization.Away.awayToAwayLeft g f) p :=
  rfl

/-- `specAwayToAwayLeftHom S' P f g` agrees with `specLocalizationAwayLiftHom` for
`PrimeSpectrum.basicOpen_mul_le_right f g`. -/
theorem specAwayToAwayLeftHom_eq_liftHom :
    specAwayToAwayLeftHom S' P f g =
      specLocalizationAwayLiftHom S' P (PrimeSpectrum.basicOpen_mul_le_right f g) := by
  apply eq_specLocalizationAwayLiftHom_of_comp
  rw [specAwayToAwayLeftHom_def, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
    IsLocalization.Away.awayToAwayLeft, IsLocalization.Away.lift_comp]

/-- `specAwayToAwayLeftHom S' P f g` is an open immersion of schemes. -/
instance instIsOpenImmersionSpecAwayToAwayLeftHom :
    IsOpenImmersion (specAwayToAwayLeftHom S' P f g) := by
  rw [specAwayToAwayLeftHom_eq_liftHom]; infer_instance

/-- Composing `specAwayToAwayLeftHom S' P f g` with `Spec.algebraMap R S'` recovers
`Spec.algebraMap R P`. -/
@[reassoc (attr := simp)]
theorem specAwayToAwayLeftHom_comp_algebraMap :
    specAwayToAwayLeftHom S' P f g ≫ Spec.algebraMap R S' = Spec.algebraMap R P := by
  rw [specAwayToAwayLeftHom_eq_liftHom, specLocalizationAwayLiftHom_comp_algebraMap]

/-- The open range of `specAwayToAwayLeftHom S' P f g` in $\mathrm{Spec}(S')$ equals the
distinguished basic open subset $D(\mathrm{algebraMap}\, R\, S'\, f)$. -/
@[simp, grind =]
theorem opensRange_specAwayToAwayLeftHom :
    (specAwayToAwayLeftHom S' P f g).opensRange = PrimeSpectrum.basicOpen (algebraMap R S' f) :=
  Opens.ext (PrimeSpectrum.range_comap_awayToAwayLeft S' P f g)

end LeftProj

section MulPullback

variable (S S' P : Type u) [CommRing S] [CommRing S'] [CommRing P] [Algebra R S] [Algebra R S']
  [Algebra R P] (f g : R) [IsLocalization.Away f S] [IsLocalization.Away g S']
  [IsLocalization.Away (f * g) P]

/-- For localizations $S$ away from $f$, $S'$ away from $g$, and $P$ away from $f g$, the square of
principal open immersions into $\mathrm{Spec}(R)$ is a cartesian pullback square in `Scheme`. -/
theorem isPullback_specLocalizationAway_mul :
    IsPullback (specAwayToAwayRightHom S P f g) (specAwayToAwayLeftHom S' P f g)
      (Spec.algebraMap R S) (Spec.algebraMap R S') := by
  rw [specAwayToAwayRightHom_eq_liftHom, specAwayToAwayLeftHom_eq_liftHom]
  exact isPullback_specLocalizationAway_of_basicOpen_eq_inf S S' P (PrimeSpectrum.basicOpen_mul f g)

/-- Canonical scheme isomorphism
$\mathrm{Spec}(P) \cong \mathrm{Spec}(S) \times_{\mathrm{Spec}(R)} \mathrm{Spec}(S')$ between the
spectrum of a localization $P$ away from $f g$ and the fiber product of principal open subschemes
for $f$ and $g$. -/
noncomputable def specLocalizationAwayMulIsoPullback :
    Spec (.of P) ≅
      have : IsOpenImmersion (Spec.algebraMap R S) := IsOpenImmersion.of_isLocalization f
      pullback (Spec.algebraMap R S) (Spec.algebraMap R S') :=
  have : IsOpenImmersion (Spec.algebraMap R S) := IsOpenImmersion.of_isLocalization f
  (isPullback_specLocalizationAway_mul S S' P f g).isoPullback

/-- Definitional unfolding of `AlgebraicGeometry.specLocalizationAwayMulIsoPullback`. -/
theorem specLocalizationAwayMulIsoPullback_def :
    specLocalizationAwayMulIsoPullback S S' P f g =
      have : IsOpenImmersion (Spec.algebraMap R S) := IsOpenImmersion.of_isLocalization f
      (isPullback_specLocalizationAway_mul S S' P f g).isoPullback :=
  rfl

/-- Composing `(specLocalizationAwayMulIsoPullback S S' P f g).hom` with `pullback.fst` recovers
`specAwayToAwayRightHom S P f g`. -/
@[reassoc (attr := simp)]
theorem specLocalizationAwayMulIsoPullback_hom_fst
    [HasPullback (Spec.algebraMap R S) (Spec.algebraMap R S')] :
    (specLocalizationAwayMulIsoPullback S S' P f g).hom ≫
        pullback.fst (Spec.algebraMap R S) (Spec.algebraMap R S') =
      specAwayToAwayRightHom S P f g := by
  have : IsOpenImmersion (Spec.algebraMap R S) := IsOpenImmersion.of_isLocalization f
  exact (isPullback_specLocalizationAway_mul S S' P f g).isoPullback_hom_fst

/-- Composing `(specLocalizationAwayMulIsoPullback S S' P f g).hom` with `pullback.snd` recovers
`specAwayToAwayLeftHom S' P f g`. -/
@[reassoc (attr := simp)]
theorem specLocalizationAwayMulIsoPullback_hom_snd
    [HasPullback (Spec.algebraMap R S) (Spec.algebraMap R S')] :
    (specLocalizationAwayMulIsoPullback S S' P f g).hom ≫
        pullback.snd (Spec.algebraMap R S) (Spec.algebraMap R S') =
      specAwayToAwayLeftHom S' P f g := by
  have : IsOpenImmersion (Spec.algebraMap R S) := IsOpenImmersion.of_isLocalization f
  exact (isPullback_specLocalizationAway_mul S S' P f g).isoPullback_hom_snd

/-- Composing `(specLocalizationAwayMulIsoPullback S S' P f g).inv` with
`specAwayToAwayRightHom S P f g` recovers `pullback.fst`. -/
@[reassoc (attr := simp)]
theorem specLocalizationAwayMulIsoPullback_inv_right
    [HasPullback (Spec.algebraMap R S) (Spec.algebraMap R S')] :
    (specLocalizationAwayMulIsoPullback S S' P f g).inv ≫ specAwayToAwayRightHom S P f g =
      pullback.fst (Spec.algebraMap R S) (Spec.algebraMap R S') := by
  have : IsOpenImmersion (Spec.algebraMap R S) := IsOpenImmersion.of_isLocalization f
  exact (isPullback_specLocalizationAway_mul S S' P f g).isoPullback_inv_fst

/-- Composing `(specLocalizationAwayMulIsoPullback S S' P f g).inv` with
`specAwayToAwayLeftHom S' P f g` recovers `pullback.snd`. -/
@[reassoc (attr := simp)]
theorem specLocalizationAwayMulIsoPullback_inv_left
    [HasPullback (Spec.algebraMap R S) (Spec.algebraMap R S')] :
    (specLocalizationAwayMulIsoPullback S S' P f g).inv ≫ specAwayToAwayLeftHom S' P f g =
      pullback.snd (Spec.algebraMap R S) (Spec.algebraMap R S') := by
  have : IsOpenImmersion (Spec.algebraMap R S) := IsOpenImmersion.of_isLocalization f
  exact (isPullback_specLocalizationAway_mul S S' P f g).isoPullback_inv_snd

end MulPullback

end MultiplicativeOverlap

section Witnesses

private lemma isPrime_span_singleton_int {p : ℤ} (hp : p = 2 ∨ p = 3 ∨ p = 5) :
    (Ideal.span ({p} : Set ℤ)).IsPrime := by
  refine ⟨fun htop ↦ ?_, fun {a b} hab ↦ ?_⟩
  · obtain ⟨k, hk⟩ := Ideal.mem_span_singleton.mp (htop.symm ▸ Submodule.mem_top : (1 : ℤ) ∈ _)
    rcases hp with rfl | rfl | rfl <;> omega
  · simp only [Ideal.mem_span_singleton] at hab ⊢
    obtain ⟨k, hk⟩ := hab
    by_cases ha : a % p = 0
    · exact Or.inl ⟨a / p, by rcases hp with rfl | rfl | rfl <;> omega⟩
    · refine Or.inr ⟨b / p, ?_⟩
      have hprod : (a % p) * (b % p) = p * (k - p * (a / p) * (b / p) -
          (a / p) * (b % p) - (a % p) * (b / p)) := by
        have hpab : (p * (a / p) + a % p) * (p * (b / p) + b % p) = p * k := by
          have h1 : p * (a / p) + a % p = a := by rcases hp with rfl | rfl | rfl <;> omega
          have h2 : p * (b / p) + b % p = b := by rcases hp with rfl | rfl | rfl <;> omega
          rw [h1, h2, hk]
        linarith
      rcases hp with rfl | rfl | rfl
      · have ha1 : a % 2 = 1 := by omega
        have hb1 : b % 2 = 0 ∨ b % 2 = 1 := by omega
        rcases hb1 with hb0 | hb0 <;> rw [ha1, hb0] at hprod <;> omega
      · have ha1 : a % 3 = 1 ∨ a % 3 = 2 := by omega
        have hb1 : b % 3 = 0 ∨ b % 3 = 1 ∨ b % 3 = 2 := by omega
        rcases ha1 with ha0 | ha0 <;> rcases hb1 with hb0 | hb0 | hb0 <;>
          rw [ha0, hb0] at hprod <;> omega
      · have ha1 : a % 5 = 1 ∨ a % 5 = 2 ∨ a % 5 = 3 ∨ a % 5 = 4 := by omega
        have hb1 : b % 5 = 0 ∨ b % 5 = 1 ∨ b % 5 = 2 ∨ b % 5 = 3 ∨ b % 5 = 4 := by omega
        rcases ha1 with ha0 | ha0 | ha0 | ha0 <;>
          rcases hb1 with hb0 | hb0 | hb0 | hb0 | hb0 <;>
          rw [ha0, hb0] at hprod <;> omega

/-- The affine chart overlap $\mathrm{Spec}(\mathbb{Z}[1/6])$ is nontrivial, witnessed by the
distinct extended prime ideals $(0)$ and $(5)$. -/
theorem nontrivial_spec_localizationAway_six_int :
    Nontrivial (Spec (.of (Localization.Away (6 : ℤ)))) := by
  change Nontrivial (PrimeSpectrum (Localization.Away (6 : ℤ)))
  have hbot : (⊥ : Ideal ℤ).IsPrime :=
    ⟨bot_ne_top, fun {a b} hab ↦ by simpa only [Ideal.mem_bot, mul_eq_zero] using hab⟩
  let q₀ : PrimeSpectrum.basicOpen (6 : ℤ) := ⟨⟨⊥, hbot⟩, by simp⟩
  let q₅ : PrimeSpectrum.basicOpen (6 : ℤ) :=
    ⟨⟨Ideal.span {(5 : ℤ)}, isPrime_span_singleton_int (Or.inr (Or.inr rfl))⟩, by
      rw [PrimeSpectrum.mem_basicOpen, Ideal.mem_span_singleton]; omega⟩
  let e := PrimeSpectrum.localizationAwayHomeomorphBasicOpen (Localization.Away (6 : ℤ)) (6 : ℤ)
  refine ⟨e.symm q₀, e.symm q₅, fun h ↦ ?_⟩
  have hIdeal : (⊥ : Ideal ℤ) = Ideal.span {(5 : ℤ)} :=
    congrArg (fun x : PrimeSpectrum.basicOpen (6 : ℤ) ↦ x.val.asIdeal) (e.symm.injective h)
  exact absurd (Ideal.mem_bot.mp (hIdeal.symm ▸ Ideal.mem_span_singleton_self (5 : ℤ))) (by decide)

private lemma isLocalizationAway_two_mul_three_six_int :
    IsLocalization.Away ((2 : ℤ) * 3) (Localization.Away (6 : ℤ)) := by
  norm_num
  infer_instance

private noncomputable def isoOverlapTwoThreeInt :
    Spec (.of (Localization.Away (6 : ℤ))) ≅
      pullback
        (Spec.algebraMap ℤ (Localization.Away (2 : ℤ)))
        (Spec.algebraMap ℤ (Localization.Away (3 : ℤ))) :=
  have := isLocalizationAway_two_mul_three_six_int
  specLocalizationAwayMulIsoPullback
    (Localization.Away (2 : ℤ)) (Localization.Away (3 : ℤ)) (Localization.Away (6 : ℤ))
    (2 : ℤ) (3 : ℤ)

/-- The scheme-theoretic fiber product
$\mathrm{Spec}(\mathbb{Z}[1/2]) \times_{\mathrm{Spec}(\mathbb{Z})} \mathrm{Spec}(\mathbb{Z}[1/3])$
is nontrivial, isomorphic to $\mathrm{Spec}(\mathbb{Z}[1/6])$. -/
theorem nontrivial_pullback_spec_localizationAway_two_three_int :
    Nontrivial
      (pullback
        (Spec.algebraMap ℤ (Localization.Away (2 : ℤ)))
        (Spec.algebraMap ℤ (Localization.Away (3 : ℤ))) : Scheme) := by
  obtain ⟨x, y, hxy⟩ := nontrivial_spec_localizationAway_six_int
  refine ⟨isoOverlapTwoThreeInt.hom x, isoOverlapTwoThreeInt.hom y, fun h ↦ hxy ?_⟩
  have hinv := congrArg isoOverlapTwoThreeInt.inv h
  simpa only [Scheme.hom_inv_apply] using hinv

/-- On the overlap $\mathrm{Spec}(\mathbb{Z}[1/6]) \cong \mathrm{Spec}(\mathbb{Z}[1/2])
\times_{\mathrm{Spec}(\mathbb{Z})} \mathrm{Spec}(\mathbb{Z}[1/3])$, the first projection onto
$\mathrm{Spec}(\mathbb{Z}[1/2])$ is not surjective because $(3) \in D(2) \setminus D(6)$. -/
theorem not_surjective_overlap_fst_two_three_int :
    ¬ Function.Surjective
      (pullback.fst
        (Spec.algebraMap ℤ (Localization.Away (2 : ℤ)))
        (Spec.algebraMap ℤ (Localization.Away (3 : ℤ)))) := by
  have := isLocalizationAway_two_mul_three_six_int
  intro hsurj
  let p₃ : PrimeSpectrum.basicOpen (2 : ℤ) :=
    ⟨⟨Ideal.span {(3 : ℤ)}, isPrime_span_singleton_int (Or.inr (Or.inl rfl))⟩, by
      rw [PrimeSpectrum.mem_basicOpen, Ideal.mem_span_singleton]; omega⟩
  let q₃ : Spec (.of (Localization.Away (2 : ℤ))) :=
    (PrimeSpectrum.localizationAwayHomeomorphBasicOpen (Localization.Away (2 : ℤ)) (2 : ℤ)).symm p₃
  obtain ⟨z, hz⟩ := hsurj q₃
  have hmem :
      q₃ ∈ (specAwayToAwayRightHom (Localization.Away (2 : ℤ)) (Localization.Away (6 : ℤ))
        (2 : ℤ) (3 : ℤ)).opensRange :=
    ⟨isoOverlapTwoThreeInt.inv z, by
      rw [← Scheme.Hom.comp_apply, isoOverlapTwoThreeInt,
        specLocalizationAwayMulIsoPullback_inv_right, hz]⟩
  rw [opensRange_specAwayToAwayRightHom] at hmem
  refine (show algebraMap ℤ (Localization.Away (2 : ℤ)) 3 ∉ q₃.asIdeal from hmem) ?_
  change algebraMap ℤ (Localization.Away (2 : ℤ)) 3 ∈
    ((PrimeSpectrum.localizationAwayHomeomorphBasicOpen
      (Localization.Away (2 : ℤ)) (2 : ℤ)).symm p₃).asIdeal
  rw [PrimeSpectrum.localizationAwayHomeomorphBasicOpen_symm_apply_asIdeal]
  exact Ideal.mem_map_of_mem _ (Ideal.mem_span_singleton_self (3 : ℤ))

/-- On the overlap $\mathrm{Spec}(\mathbb{Z}[1/6]) \cong \mathrm{Spec}(\mathbb{Z}[1/2])
\times_{\mathrm{Spec}(\mathbb{Z})} \mathrm{Spec}(\mathbb{Z}[1/3])$, the second projection onto
$\mathrm{Spec}(\mathbb{Z}[1/3])$ is not surjective because $(2) \in D(3) \setminus D(6)$. -/
theorem not_surjective_overlap_snd_two_three_int :
    ¬ Function.Surjective
      (pullback.snd
        (Spec.algebraMap ℤ (Localization.Away (2 : ℤ)))
        (Spec.algebraMap ℤ (Localization.Away (3 : ℤ)))) := by
  have := isLocalizationAway_two_mul_three_six_int
  intro hsurj
  let p₂ : PrimeSpectrum.basicOpen (3 : ℤ) :=
    ⟨⟨Ideal.span {(2 : ℤ)}, isPrime_span_singleton_int (Or.inl rfl)⟩, by
      rw [PrimeSpectrum.mem_basicOpen, Ideal.mem_span_singleton]; omega⟩
  let q₂ : Spec (.of (Localization.Away (3 : ℤ))) :=
    (PrimeSpectrum.localizationAwayHomeomorphBasicOpen (Localization.Away (3 : ℤ)) (3 : ℤ)).symm p₂
  obtain ⟨z, hz⟩ := hsurj q₂
  have hmem :
      q₂ ∈ (specAwayToAwayLeftHom (Localization.Away (3 : ℤ)) (Localization.Away (6 : ℤ))
        (2 : ℤ) (3 : ℤ)).opensRange :=
    ⟨isoOverlapTwoThreeInt.inv z, by
      rw [← Scheme.Hom.comp_apply, isoOverlapTwoThreeInt,
        specLocalizationAwayMulIsoPullback_inv_left, hz]⟩
  rw [opensRange_specAwayToAwayLeftHom] at hmem
  refine (show algebraMap ℤ (Localization.Away (3 : ℤ)) 2 ∉ q₂.asIdeal from hmem) ?_
  change algebraMap ℤ (Localization.Away (3 : ℤ)) 2 ∈
    ((PrimeSpectrum.localizationAwayHomeomorphBasicOpen
      (Localization.Away (3 : ℤ)) (3 : ℤ)).symm p₂).asIdeal
  rw [PrimeSpectrum.localizationAwayHomeomorphBasicOpen_symm_apply_asIdeal]
  exact Ideal.mem_map_of_mem _ (Ideal.mem_span_singleton_self (2 : ℤ))

end Witnesses

end AlgebraicGeometry
