module

public import Mathlib.AlgebraicGeometry.Restrict

import TauCeti.Topology.Homeomorph.SetCongr

/-!
# Principal Open Immersions and Distinguished Affine Open Subschemes

This module develops the Zariski subspace homeomorphism, open subscheme isomorphism, structure
sheaf section ring isomorphism, and principal affine open covers associated with localizations away
from an element $f \in R$:

- Over any commutative semiring $R$, `PrimeSpectrum.localizationAwayHomeomorphBasicOpen` constructs
  the Zariski homeomorphism $\mathrm{Spec}(S) \simeq_{\mathrm{top}} D(f)$ for any commutative
  $R$-algebra $S$ satisfying `IsLocalization.Away f S`, acting by contraction along `algebraMap R S`
  in the forward direction and ideal extension `Ideal.map (algebraMap R S)` in the inverse
  direction.
- Over any commutative ring $R$ and localization $S$ in the same universe,
  `AlgebraicGeometry.basicOpenIsoSpecLocalizationAway` identifies the distinguished open subscheme
  $D(f) \subseteq \mathrm{Spec}(R)$ with $\mathrm{Spec}(S)$ compatibly with `Spec.algebraMap R S`,
  `Scheme.Opens.ι`, `AlgebraicGeometry.basicOpenIsoSpecAway`, and the Zariski homeomorphism.
- `AlgebraicGeometry.basicOpenSectionsRingEquiv` establishes the canonical ring isomorphism
  $\Gamma(\mathrm{Spec}(R), D(f)) \simeq+* S$ and exhibits the explicit inverse of $f$ over $D(f)$
  via `IsLocalization.Away.invSelf f`.
- `AlgebraicGeometry.Scheme.localizationAwayOpenCover` generalizes
  `AlgebraicGeometry.Scheme.affineOpenCoverOfSpanRangeEqTop` to arbitrary localization algebras
  $S_i$ away from elements $s_i$ spanning the unit ideal of $R$.
- Concrete `[Nontrivial]` witnesses over $\mathbb{Z}$ exhibit distinct primes $(0)$ and $(3)$ in
  $\mathrm{Spec}(\mathbb{Z}[1/2])$ while $(2) \notin D(2) \subseteq \mathrm{Spec}(\mathbb{Z})$.

## Main declarations

- `PrimeSpectrum.localizationAwayHomeomorphBasicOpen`,
  `PrimeSpectrum.localizationAwayHomeomorphBasicOpen_def`,
  `PrimeSpectrum.localizationAwayHomeomorphBasicOpen_apply_coe`,
  `PrimeSpectrum.localizationAwayHomeomorphBasicOpen_symm_apply_asIdeal`: Zariski homeomorphism
  $\mathrm{Spec}(S) \simeq_{\mathrm{top}} D(f)$ and explicit forward and inverse point actions.
- `AlgebraicGeometry.range_specAlgebraMap_of_isLocalizationAway`,
  `AlgebraicGeometry.opensRange_specAlgebraMap_of_isLocalizationAway`: identification of the range
  and open range of `Spec.algebraMap R S` with `PrimeSpectrum.basicOpen f`.
- `AlgebraicGeometry.basicOpenIsoSpecLocalizationAway`,
  `AlgebraicGeometry.basicOpenIsoSpecLocalizationAway_def`,
  `AlgebraicGeometry.basicOpenIsoSpecLocalizationAway_hom_algebraMap`,
  `AlgebraicGeometry.basicOpenIsoSpecLocalizationAway_inv_ι`,
  `AlgebraicGeometry.basicOpenIsoSpecLocalizationAway_inv_apply`,
  `AlgebraicGeometry.basicOpenIsoSpecLocalizationAway_hom_apply`,
  `AlgebraicGeometry.basicOpenIsoSpecLocalizationAway_away_eq`: canonical open subscheme
  isomorphism $D(f) \cong \mathrm{Spec}(S)$, factorization triangles, underlying point evaluations,
  and specialization to `Localization.Away f`.
- `AlgebraicGeometry.basicOpenSectionsRingEquiv`,
  `AlgebraicGeometry.basicOpenSectionsRingEquiv_def`,
  `AlgebraicGeometry.basicOpenSectionsRingEquiv_algebraMap`,
  `AlgebraicGeometry.basicOpenSectionsRingEquiv_symm_algebraMap`,
  `AlgebraicGeometry.mul_basicOpenSectionsRingEquiv_symm_invSelf`: structure sheaf section ring
  isomorphism $\Gamma(\mathrm{Spec}(R), D(f)) \simeq+* S$ and explicit unit inverse on $D(f)$.
- `AlgebraicGeometry.Scheme.localizationAwayOpenCover`,
  `AlgebraicGeometry.Scheme.localizationAwayOpenCover_I₀`,
  `AlgebraicGeometry.Scheme.localizationAwayOpenCover_X`,
  `AlgebraicGeometry.Scheme.localizationAwayOpenCover_f`: principal affine open cover of
  $\mathrm{Spec}(R)$ by arbitrary localization algebras away from a unit-ideal-generating family.
- `PrimeSpectrum.nontrivial_primeSpectrum_localizationAway_two`,
  `PrimeSpectrum.exists_notMem_basicOpen_two_int`: concrete `[Nontrivial]` and properness witnesses
  for $D(2) \subseteq \mathrm{Spec}(\mathbb{Z})$.
-/

@[expose] public section

universe u v

namespace PrimeSpectrum

section CommSemiring

variable {R : Type u} [CommSemiring R] (S : Type v) [CommSemiring S] [Algebra R S]
  (f : R) [IsLocalization.Away f S]

/-- For a commutative semiring $R$, an element $f \in R$, and any commutative $R$-algebra $S$
satisfying `IsLocalization.Away f S`, contraction along `algebraMap R S` induces a homeomorphism
from $\mathrm{Spec}(S)$ onto the distinguished basic open subset
$D(f) \subseteq \mathrm{Spec}(R)$. -/
noncomputable def localizationAwayHomeomorphBasicOpen :
    PrimeSpectrum S ≃ₜ PrimeSpectrum.basicOpen f :=
  (localization_away_isOpenEmbedding S f).toIsEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr (localization_away_comap_range S f))

/-- Definitional unfolding of `PrimeSpectrum.localizationAwayHomeomorphBasicOpen`. -/
theorem localizationAwayHomeomorphBasicOpen_def :
    localizationAwayHomeomorphBasicOpen S f =
      (localization_away_isOpenEmbedding S f).toIsEmbedding.toHomeomorph.trans
        (Homeomorph.setCongr (localization_away_comap_range S f)) :=
  rfl

/-- After coercion to `PrimeSpectrum R`, `localizationAwayHomeomorphBasicOpen S f` acts as
contraction along `algebraMap R S`. -/
@[simp, grind =]
theorem localizationAwayHomeomorphBasicOpen_apply_coe (q : PrimeSpectrum S) :
    (localizationAwayHomeomorphBasicOpen S f q : PrimeSpectrum R) = comap (algebraMap R S) q := by
  simp only [localizationAwayHomeomorphBasicOpen_def, Homeomorph.trans_apply,
    Homeomorph.setCongr_apply]
  exact Topology.IsEmbedding.toHomeomorph_apply_coe
    (localization_away_isOpenEmbedding S f).toIsEmbedding q

/-- The inverse of `localizationAwayHomeomorphBasicOpen S f` sends a point $p \in D(f)$ to the
extended prime ideal $\mathrm{Ideal.map}(\mathrm{algebraMap}\, R\, S)\, p$. -/
@[simp, grind =]
theorem localizationAwayHomeomorphBasicOpen_symm_apply_asIdeal (p : PrimeSpectrum.basicOpen f) :
    ((localizationAwayHomeomorphBasicOpen S f).symm p).asIdeal =
      Ideal.map (algebraMap R S) p.val.asIdeal := by
  have hdisj : Disjoint (Submonoid.powers f : Set R) p.val.asIdeal := by
    rw [Set.disjoint_left]
    rintro _ ⟨n, rfl⟩ hn
    exact p.property (p.val.isPrime.mem_of_pow_mem n hn)
  let q : PrimeSpectrum S :=
    ⟨Ideal.map (algebraMap R S) p.val.asIdeal,
      IsLocalization.isPrime_of_isPrime_disjoint (.powers f) S p.val.asIdeal p.val.isPrime hdisj⟩
  suffices (localizationAwayHomeomorphBasicOpen S f).symm p = q from congrArg asIdeal this
  apply (localizationAwayHomeomorphBasicOpen S f).injective
  rw [(localizationAwayHomeomorphBasicOpen S f).apply_symm_apply]
  apply Subtype.ext
  rw [localizationAwayHomeomorphBasicOpen_apply_coe]
  exact PrimeSpectrum.ext
    (IsLocalization.under_map_of_isPrime_disjoint (.powers f) S p.val.isPrime hdisj).symm

end CommSemiring

section Witnesses

private lemma isPrime_span_singleton_two_or_three {p : ℤ} (hp : p = 2 ∨ p = 3) :
    (Ideal.span ({p} : Set ℤ)).IsPrime := by
  refine ⟨fun htop ↦ ?_, fun {a b} hab ↦ ?_⟩
  · obtain ⟨k, hk⟩ := Ideal.mem_span_singleton.mp (htop.symm ▸ Submodule.mem_top : (1 : ℤ) ∈ _)
    rcases hp with rfl | rfl <;> omega
  · simp only [Ideal.mem_span_singleton] at hab ⊢
    obtain ⟨k, hk⟩ := hab
    by_cases ha : a % p = 0
    · exact Or.inl ⟨a / p, by rcases hp with rfl | rfl <;> omega⟩
    · refine Or.inr ⟨b / p, ?_⟩
      have hprod : (a % p) * (b % p) = p * (k - p * (a / p) * (b / p) -
          (a / p) * (b % p) - (a % p) * (b / p)) := by
        have hpab : (p * (a / p) + a % p) * (p * (b / p) + b % p) = p * k := by
          have h1 : p * (a / p) + a % p = a := by rcases hp with rfl | rfl <;> omega
          have h2 : p * (b / p) + b % p = b := by rcases hp with rfl | rfl <;> omega
          rw [h1, h2, hk]
        linarith
      rcases hp with rfl | rfl
      · have ha1 : a % 2 = 1 := by omega
        have hb1 : b % 2 = 0 ∨ b % 2 = 1 := by omega
        rcases hb1 with hb0 | hb0 <;> rw [ha1, hb0] at hprod <;> omega
      · have ha1 : a % 3 = 1 ∨ a % 3 = 2 := by omega
        have hb1 : b % 3 = 0 ∨ b % 3 = 1 ∨ b % 3 = 2 := by omega
        rcases ha1 with ha0 | ha0 <;> rcases hb1 with hb0 | hb0 | hb0 <;>
          rw [ha0, hb0] at hprod <;> omega

/-- The prime spectrum of $\mathbb{Z}[1/2]$ is nontrivial, witnessed by the distinct extended prime
ideals $(0)$ and $(3)$. -/
theorem nontrivial_primeSpectrum_localizationAway_two :
    Nontrivial (PrimeSpectrum (Localization.Away (2 : ℤ))) := by
  have hbot : (⊥ : Ideal ℤ).IsPrime :=
    ⟨bot_ne_top, fun {a b} hab ↦ by simpa only [Ideal.mem_bot, mul_eq_zero] using hab⟩
  let q₀ : PrimeSpectrum.basicOpen (2 : ℤ) := ⟨⟨⊥, hbot⟩, by simp⟩
  let q₃ : PrimeSpectrum.basicOpen (2 : ℤ) :=
    ⟨⟨Ideal.span {(3 : ℤ)}, isPrime_span_singleton_two_or_three (Or.inr rfl)⟩, by
      rw [mem_basicOpen]
      change (2 : ℤ) ∉ Ideal.span {(3 : ℤ)}
      rw [Ideal.mem_span_singleton]
      omega⟩
  refine ⟨(localizationAwayHomeomorphBasicOpen (Localization.Away (2 : ℤ)) (2 : ℤ)).symm q₀,
    (localizationAwayHomeomorphBasicOpen (Localization.Away (2 : ℤ)) (2 : ℤ)).symm q₃, ?_⟩
  intro h
  have hq : q₀ = q₃ :=
    (localizationAwayHomeomorphBasicOpen (Localization.Away (2 : ℤ)) (2 : ℤ)).symm.injective h
  have hIdeal : (⊥ : Ideal ℤ) = Ideal.span {(3 : ℤ)} :=
    congrArg (fun x : PrimeSpectrum.basicOpen (2 : ℤ) ↦ x.val.asIdeal) hq
  have hmem : (3 : ℤ) ∈ (⊥ : Ideal ℤ) := hIdeal.symm ▸ Ideal.mem_span_singleton_self (3 : ℤ)
  exact absurd (Ideal.mem_bot.mp hmem) (by decide)

/-- The prime ideal $(2) \in \mathrm{Spec}(\mathbb{Z})$ lies outside the distinguished basic open
subset $D(2) \subseteq \mathrm{Spec}(\mathbb{Z})$, witnessing $D(2) \neq \top$. -/
theorem exists_notMem_basicOpen_two_int :
    ∃ p : PrimeSpectrum ℤ, p ∉ PrimeSpectrum.basicOpen (2 : ℤ) :=
  ⟨⟨Ideal.span {(2 : ℤ)}, isPrime_span_singleton_two_or_three (Or.inl rfl)⟩,
    fun h ↦ h (Ideal.mem_span_singleton_self (2 : ℤ))⟩

end Witnesses

end PrimeSpectrum

namespace AlgebraicGeometry

open CategoryTheory Opposite TopologicalSpace

private lemma sectionsRingEquiv_algebraMap_aux {R : Type u} [CommRing R] {S : Type u} [CommRing S]
    [Algebra R S] (U : (Spec (.of R)).Opens) (e : U.toScheme ≅ Spec (.of S))
    (he : e.inv ≫ U.ι = Spec.algebraMap R S) (r : R) :
    ((U.topIso.symm ≪≫ Scheme.Γ.mapIso e.op.symm ≪≫
        Scheme.ΓSpecIso (.of S)).commRingCatIsoToRingEquiv)
      ((Spec (.of R)).presheaf.map (homOfLE (le_top : U ≤ ⊤)).op
        ((Scheme.ΓSpecIso (.of R)).inv r)) =
      algebraMap R S r := by
  have htop :
      (Spec (.of R)).presheaf.map (homOfLE (le_top : U ≤ ⊤)).op ≫ U.topIso.inv = U.ι.appTop :=
    ((Spec (.of R)).presheaf.map_comp
        (homOfLE (le_top : U ≤ ⊤)).op (eqToHom U.ι_image_top).op).symm.trans
      (congrArg (Spec (.of R)).presheaf.map (Subsingleton.elim _ _))
  have happ : U.ι.appTop ≫ e.inv.appTop = (Spec.algebraMap R S).appTop := by
    rw [← Scheme.Hom.comp_appTop, he]
  have hcomm :
      (Scheme.ΓSpecIso (.of R)).inv ≫ (Spec (.of R)).presheaf.map (homOfLE (le_top : U ≤ ⊤)).op ≫
          (U.topIso.symm ≪≫ Scheme.Γ.mapIso e.op.symm ≪≫ Scheme.ΓSpecIso (.of S)).hom =
        CommRingCat.ofHom (algebraMap R S) := by
    have htrans :
        (U.topIso.symm ≪≫ Scheme.Γ.mapIso e.op.symm ≪≫ Scheme.ΓSpecIso (.of S)).hom =
          U.topIso.inv ≫ e.inv.appTop ≫ (Scheme.ΓSpecIso (.of S)).hom := rfl
    rw [htrans, ← Category.assoc ((Spec (.of R)).presheaf.map _), htop,
      ← Category.assoc U.ι.appTop, happ, Scheme.ΓSpecIso_naturality, Iso.inv_hom_id_assoc]
  exact congrArg (fun φ : CommRingCat.of R ⟶ CommRingCat.of S ↦ φ r) hcomm

section LocalizationAway

variable {R : Type u} [CommRing R] (S : Type u) [CommRing S] [Algebra R S]
  (f : R) [IsLocalization.Away f S]

/-- For any commutative $R$-algebra $S$ satisfying `IsLocalization.Away f S`, the set-theoretic
range of `Spec.algebraMap R S` equals the distinguished basic open subset
$D(f) \subseteq \mathrm{Spec}(R)$. -/
theorem range_specAlgebraMap_of_isLocalizationAway :
    Set.range (Spec.algebraMap R S) = (PrimeSpectrum.basicOpen f : Set (PrimeSpectrum R)) :=
  PrimeSpectrum.localization_away_comap_range S f

/-- For any commutative $R$-algebra $S$ satisfying `IsLocalization.Away f S`, the open range of the
principal open immersion `Spec.algebraMap R S` equals `PrimeSpectrum.basicOpen f`. -/
theorem opensRange_specAlgebraMap_of_isLocalizationAway [IsOpenImmersion (Spec.algebraMap R S)] :
    (Spec.algebraMap R S).opensRange = PrimeSpectrum.basicOpen f :=
  Opens.ext (range_specAlgebraMap_of_isLocalizationAway S f)

/-- Canonical scheme isomorphism $D(f) \cong \mathrm{Spec}(S)$ between the distinguished open
subscheme $D(f) \subseteq \mathrm{Spec}(R)$ and $\mathrm{Spec}(S)$ for any commutative $R$-algebra
$S$ satisfying `IsLocalization.Away f S`. -/
noncomputable def basicOpenIsoSpecLocalizationAway :
    Scheme.Opens.toScheme (X := Spec (.of R)) (PrimeSpectrum.basicOpen f) ≅ Spec (.of S) :=
  let U : (Spec (.of R)).Opens := PrimeSpectrum.basicOpen f
  have : IsOpenImmersion (Spec.algebraMap R S) := IsOpenImmersion.of_isLocalization f
  IsOpenImmersion.isoOfRangeEq U.ι (Spec.algebraMap R S)
    (Subtype.range_val.trans (range_specAlgebraMap_of_isLocalizationAway S f).symm)

/-- Definitional unfolding of `AlgebraicGeometry.basicOpenIsoSpecLocalizationAway`. -/
theorem basicOpenIsoSpecLocalizationAway_def :
    basicOpenIsoSpecLocalizationAway S f =
      let U : (Spec (.of R)).Opens := PrimeSpectrum.basicOpen f
      have : IsOpenImmersion (Spec.algebraMap R S) := IsOpenImmersion.of_isLocalization f
      IsOpenImmersion.isoOfRangeEq U.ι (Spec.algebraMap R S)
        (Subtype.range_val.trans (range_specAlgebraMap_of_isLocalizationAway S f).symm) :=
  rfl

/-- Composing the forward isomorphism $D(f) \longrightarrow \mathrm{Spec}(S)$ with
`Spec.algebraMap R S` recovers the canonical open subscheme inclusion
`Scheme.Opens.ι : D(f) ⟶ Spec R`. -/
@[reassoc (attr := simp)]
theorem basicOpenIsoSpecLocalizationAway_hom_algebraMap :
    (basicOpenIsoSpecLocalizationAway S f).hom ≫ Spec.algebraMap R S =
      Scheme.Opens.ι (X := Spec (.of R)) (PrimeSpectrum.basicOpen f) :=
  let U : (Spec (.of R)).Opens := PrimeSpectrum.basicOpen f
  have : IsOpenImmersion (Spec.algebraMap R S) := IsOpenImmersion.of_isLocalization f
  IsOpenImmersion.isoOfRangeEq_hom_fac U.ι (Spec.algebraMap R S)
    (Subtype.range_val.trans (range_specAlgebraMap_of_isLocalizationAway S f).symm)

/-- Composing the inverse isomorphism $\mathrm{Spec}(S) \longrightarrow D(f)$ with the open
subscheme inclusion `Scheme.Opens.ι : D(f) ⟶ Spec R` recovers `Spec.algebraMap R S`. -/
@[reassoc (attr := simp)]
theorem basicOpenIsoSpecLocalizationAway_inv_ι :
    (basicOpenIsoSpecLocalizationAway S f).inv ≫
        Scheme.Opens.ι (X := Spec (.of R)) (PrimeSpectrum.basicOpen f) =
      Spec.algebraMap R S :=
  let U : (Spec (.of R)).Opens := PrimeSpectrum.basicOpen f
  have : IsOpenImmersion (Spec.algebraMap R S) := IsOpenImmersion.of_isLocalization f
  IsOpenImmersion.isoOfRangeEq_inv_fac U.ι (Spec.algebraMap R S)
    (Subtype.range_val.trans (range_specAlgebraMap_of_isLocalizationAway S f).symm)

/-- On underlying points, `(basicOpenIsoSpecLocalizationAway S f).inv` agrees with the Zariski
subspace homeomorphism `PrimeSpectrum.localizationAwayHomeomorphBasicOpen S f`. -/
@[simp, grind =]
theorem basicOpenIsoSpecLocalizationAway_inv_apply (p : Spec (.of S)) :
    (basicOpenIsoSpecLocalizationAway S f).inv p =
      PrimeSpectrum.localizationAwayHomeomorphBasicOpen S f p :=
  Subtype.ext <|
    (congrArg (fun φ : Spec (.of S) ⟶ Spec (.of R) ↦ φ p)
      (basicOpenIsoSpecLocalizationAway_inv_ι S f)).trans
      (PrimeSpectrum.localizationAwayHomeomorphBasicOpen_apply_coe S f p).symm

/-- On underlying points, `(basicOpenIsoSpecLocalizationAway S f).hom` agrees with the inverse of
`PrimeSpectrum.localizationAwayHomeomorphBasicOpen S f`. -/
@[simp, grind =]
theorem basicOpenIsoSpecLocalizationAway_hom_apply
    (q : Scheme.Opens.toScheme (X := Spec (.of R)) (PrimeSpectrum.basicOpen f)) :
    (basicOpenIsoSpecLocalizationAway S f).hom q =
      (PrimeSpectrum.localizationAwayHomeomorphBasicOpen S f).symm q :=
  let U : (Spec (.of R)).Opens := PrimeSpectrum.basicOpen f
  (PrimeSpectrum.localizationAwayHomeomorphBasicOpen S f).injective <|
    (basicOpenIsoSpecLocalizationAway_inv_apply S f _).symm.trans <|
      (congrArg (fun φ : U.toScheme ⟶ U.toScheme ↦ φ q)
        (basicOpenIsoSpecLocalizationAway S f).hom_inv_id).trans
        ((PrimeSpectrum.localizationAwayHomeomorphBasicOpen S f).apply_symm_apply q).symm

/-- Canonical ring isomorphism $\Gamma(\mathrm{Spec}(R), D(f)) \simeq+* S$ between sections of the
structure sheaf of $\mathrm{Spec}(R)$ over $D(f)$ and any commutative $R$-algebra $S$ satisfying
`IsLocalization.Away f S`. -/
noncomputable def basicOpenSectionsRingEquiv :
    Γ(Spec (.of R), (PrimeSpectrum.basicOpen f : (Spec (.of R)).Opens)) ≃+* S :=
  ((Scheme.Opens.topIso (X := Spec (.of R)) (PrimeSpectrum.basicOpen f)).symm ≪≫
    Scheme.Γ.mapIso (basicOpenIsoSpecLocalizationAway S f).op.symm ≪≫
    Scheme.ΓSpecIso (.of S)).commRingCatIsoToRingEquiv

/-- Definitional unfolding of `AlgebraicGeometry.basicOpenSectionsRingEquiv`. -/
theorem basicOpenSectionsRingEquiv_def :
    basicOpenSectionsRingEquiv S f =
      ((Scheme.Opens.topIso (X := Spec (.of R)) (PrimeSpectrum.basicOpen f)).symm ≪≫
        Scheme.Γ.mapIso (basicOpenIsoSpecLocalizationAway S f).op.symm ≪≫
        Scheme.ΓSpecIso (.of S)).commRingCatIsoToRingEquiv :=
  rfl

/-- Restricting the global section corresponding to $r \in R$ from $\mathrm{Spec}(R)$ to $D(f)$ and
applying `basicOpenSectionsRingEquiv S f` yields `algebraMap R S r`. -/
@[simp, grind =]
theorem basicOpenSectionsRingEquiv_algebraMap (r : R) :
    basicOpenSectionsRingEquiv S f
        ((Spec (.of R)).presheaf.map
          (homOfLE (le_top (α := (Spec (.of R)).Opens) (a := PrimeSpectrum.basicOpen f))).op
          ((Scheme.ΓSpecIso (.of R)).inv r)) =
      algebraMap R S r :=
  sectionsRingEquiv_algebraMap_aux (PrimeSpectrum.basicOpen f)
    (basicOpenIsoSpecLocalizationAway S f) (basicOpenIsoSpecLocalizationAway_inv_ι S f) r

/-- The inverse of `basicOpenSectionsRingEquiv S f` sends `algebraMap R S r` to the restriction of
the global section corresponding to $r \in R$ from $\mathrm{Spec}(R)$ to $D(f)$. -/
@[grind =]
theorem basicOpenSectionsRingEquiv_symm_algebraMap (r : R) :
    (basicOpenSectionsRingEquiv S f).symm (algebraMap R S r) =
      (Spec (.of R)).presheaf.map
        (homOfLE (le_top (α := (Spec (.of R)).Opens) (a := PrimeSpectrum.basicOpen f))).op
        ((Scheme.ΓSpecIso (.of R)).inv r) :=
  (basicOpenSectionsRingEquiv S f).symm_apply_eq.mpr
    (basicOpenSectionsRingEquiv_algebraMap S f r).symm

/-- Over the distinguished basic open $D(f) \subseteq \mathrm{Spec}(R)$, the restricted global
section corresponding to $f$ is invertible, with explicit inverse given by transporting
`IsLocalization.Away.invSelf f` along `(basicOpenSectionsRingEquiv S f).symm`. -/
theorem mul_basicOpenSectionsRingEquiv_symm_invSelf :
    ((Spec (.of R)).presheaf.map
        (homOfLE (le_top (α := (Spec (.of R)).Opens) (a := PrimeSpectrum.basicOpen f))).op
        ((Scheme.ΓSpecIso (.of R)).inv f)) *
      (basicOpenSectionsRingEquiv S f).symm (IsLocalization.Away.invSelf f) = 1 :=
  (basicOpenSectionsRingEquiv S f).injective <| by
    rw [map_mul, map_one, basicOpenSectionsRingEquiv_algebraMap, RingEquiv.apply_symm_apply]
    exact IsLocalization.Away.mul_invSelf f

end LocalizationAway

/-- Specializing `basicOpenIsoSpecLocalizationAway` to `Localization.Away f` recovers
`AlgebraicGeometry.basicOpenIsoSpecAway`. -/
theorem basicOpenIsoSpecLocalizationAway_away_eq {R : Type u} [CommRing R] (f : R) :
    basicOpenIsoSpecLocalizationAway (Localization.Away f) f =
      basicOpenIsoSpecAway (R := .of R) f := by
  ext1
  rw [← cancel_mono (Spec.algebraMap R (Localization.Away f)),
    basicOpenIsoSpecLocalizationAway_hom_algebraMap]
  exact (basicOpenIsoSpecAway_hom_SpecMap (R := .of R) f).symm

namespace Scheme

section LocalizationAwayOpenCover

variable {R : Type u} [CommRing R] {ι : Type v} (S : ι → Type u) [∀ i, CommRing (S i)]
  [∀ i, Algebra R (S i)] (s : ι → R) [∀ i, IsLocalization.Away (s i) (S i)]

/-- Any family of elements $s : \iota \to R$ spanning the unit ideal of $R$, together with chosen
localizations $S_i$ away from $s_i$, determines an affine open cover of $\mathrm{Spec}(R)$ by the
principal open immersions $\mathrm{Spec}(S_i) \hookrightarrow \mathrm{Spec}(R)$. -/
noncomputable def localizationAwayOpenCover (hs : Ideal.span (Set.range s) = ⊤) :
    (Spec (.of R)).AffineOpenCover where
  I₀ := ι
  X i := .of (S i)
  f i := Spec.algebraMap R (S i)
  idx x :=
    (show ∃ i, s i ∉ x.asIdeal by
      by_contra! h
      exact x.isPrime.ne_top
        (top_le_iff.mp (hs ▸ Ideal.span_le.mpr (Set.range_subset_iff.mpr h)))).choose
  covers x := by
    generalize_proofs H
    let i := H.choose
    have hrange := range_specAlgebraMap_of_isLocalizationAway (S i) (s i)
    exact (eq_iff_iff.mp congr(x ∈ $hrange)).mpr H.choose_spec
  map_prop i := IsOpenImmersion.of_isLocalization (s i)

/-- The index type of `localizationAwayOpenCover S s hs` is `ι`. -/
@[simp]
theorem localizationAwayOpenCover_I₀ (hs : Ideal.span (Set.range s) = ⊤) :
    (localizationAwayOpenCover S s hs).I₀ = ι :=
  rfl

/-- The $i$-th coordinate ring of `localizationAwayOpenCover S s hs` is `CommRingCat.of (S i)`. -/
@[simp, grind =]
theorem localizationAwayOpenCover_X (hs : Ideal.span (Set.range s) = ⊤) (i : ι) :
    (localizationAwayOpenCover S s hs).X i = .of (S i) :=
  rfl

/-- The $i$-th chart morphism of `localizationAwayOpenCover S s hs` is `Spec.algebraMap R (S i)`. -/
@[simp, grind =]
theorem localizationAwayOpenCover_f (hs : Ideal.span (Set.range s) = ⊤) (i : ι) :
    (localizationAwayOpenCover S s hs).f i = Spec.algebraMap R (S i) :=
  rfl

end LocalizationAwayOpenCover

end Scheme

end AlgebraicGeometry
