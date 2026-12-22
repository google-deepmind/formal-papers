module

public import PaperLib.AlgebraicGeometry.MotivicIntegrationLogarithmic.LogStructure.BoundaryChart
public import PaperLib.AlgebraicGeometry.MotivicIntegrationLogarithmic.LogStructure.KatoLog
public import Mathlib.AlgebraicGeometry.AffineScheme

/-!
# Kato Monoid Spectra, Fan Characteristic Maps, and Hollow Logarithmic Structures

This module develops monoid ideals and log-generated ring ideals, prime monoid ideals and Kato's
affine monoid spectrum `KatoSpectrum M` with its face-localization topology and sharp characteristic
stalks, hollow logarithmic monoids `HollowLogMonoid R r`, and continuous Kato fan characteristic
maps `AlgebraicGeometry.Scheme.katoFanMap` on schemes with global pre-logarithmic charts, proving
surjectivity on `Spec (.of (AddMonoidAlgebra R P))` over nontrivial commutative rings and constant
maximal-ideal behavior for hollow logarithmic schemes.

## Main declarations

- `RingHom.canonicalLogSubmonoid`, `RingHom.canonicalLogHom`,
  `RingHom.isLogStructure_canonicalLogHom`: compactifying (canonical) logarithmic structures.
- `Monoid.IsMonoidIdeal`, `Monoid.monoidIdealSpan`, `MonoidHom.IsLogGeneratedIdeal`,
  `MonoidHom.quotientPreLog`, `MonoidHom.logIdeal`, `MonoidHom.dyadicPreLog`: monoid ideals, spans,
  log-generated ring ideals, quotient pre-log structures, logarithmic ideals, and `ℤ` witnesses.
- `Monoid.IsPrimeMonoidIdeal`, `KatoSpectrum`, `KatoSpectrum.empty`, `KatoSpectrum.maximalIdeal`,
  `KatoSpectrum.faceSubmonoid`, `KatoSpectrum.stalk`, `KatoSpectrum.stalkMk`,
  `KatoSpectrum.basicOpen`, `KatoSpectrum.comap`, `KatoSpectrum.indicatorHom`: prime monoid ideals,
  Kato spectra, sharp stalks, face-localization topology, continuous pullbacks, and indicators.
- `HollowLogMonoid`, `HollowLogMonoid.ofUnit`, `HollowLogMonoid.stdGen`,
  `HollowLogMonoid.not_isUnit_stdGen`, `HollowLogMonoid.nontrivial_of_pos`,
  `HollowLogMonoid.hollowLogHom`, `HollowLogMonoid.map`,
  `HollowLogMonoid.isLogStructure_hollowLogHom`: hollow logarithmic monoids, unit criteria,
  nontriviality witnesses, ring-homomorphism functoriality, and Kato logarithmic structure over
  nontrivial semirings.
- `AlgebraicGeometry.Scheme.katoFanMap`, `AlgebraicGeometry.specPreLog`,
  `AlgebraicGeometry.addMonoidAlgebraChart`, `AlgebraicGeometry.addMonoidAlgebraKatoSection`,
  `AlgebraicGeometry.surjective_katoFanMap_addMonoidAlgebraChart`,
  `AlgebraicGeometry.Scheme.isLogStructure_hollowLogHom`,
  `AlgebraicGeometry.Scheme.katoFanMap_hollowLogHom`: continuous Kato fan maps on schemes, affine
  formulas, torus triviality, monoid-scheme surjectivity, and hollow scheme Kato fan maps.
-/

@[expose] public section

namespace Monoid

section MonoidIdeal

variable {M : Type*} [Monoid M]

/-- A subset `K ⊆ M` of a multiplicative monoid `M` is a (left) *monoid ideal* if `m * x ∈ K` for
every `m : M` and `x ∈ K`. -/
def IsMonoidIdeal (K : Set M) : Prop := ∀ (m : M) ⦃x : M⦄, x ∈ K → m * x ∈ K

/-- Definitional unfolding of `Monoid.IsMonoidIdeal`. -/
theorem isMonoidIdeal_def (K : Set M) : IsMonoidIdeal K = ∀ (m : M) ⦃x : M⦄, x ∈ K → m * x ∈ K :=
  rfl

/-- Characterization of `Monoid.IsMonoidIdeal K` by left absorption under multiplication. -/
@[grind =] theorem isMonoidIdeal_iff {K : Set M} :
    IsMonoidIdeal K ↔ ∀ (m : M) ⦃x : M⦄, x ∈ K → m * x ∈ K := Iff.rfl

/-- A monoid ideal `K ⊆ M` is closed under left multiplication by elements of `M`. -/
theorem IsMonoidIdeal.mul_mem_left {K : Set M} (hK : IsMonoidIdeal K) (m : M) {x : M}
    (hx : x ∈ K) : m * x ∈ K := hK m hx

/-- A monoid ideal `K ⊆ N` in a commutative monoid `N` is closed under right multiplication. -/
theorem IsMonoidIdeal.mul_mem_right {N : Type*} [CommMonoid N] {K : Set N} (hK : IsMonoidIdeal K)
    {x : N} (hx : x ∈ K) (n : N) : x * n ∈ K := mul_comm n x ▸ hK n hx

/-- The empty subset `∅ ⊆ M` is a monoid ideal. -/
theorem isMonoidIdeal_empty : IsMonoidIdeal (∅ : Set M) := fun _ _ hx ↦ False.elim hx

/-- The whole monoid `Set.univ ⊆ M` is a monoid ideal. -/
theorem isMonoidIdeal_univ : IsMonoidIdeal (Set.univ : Set M) := fun _ _ _ ↦ Set.mem_univ _

/-- Binary unions of monoid ideals are monoid ideals. -/
theorem IsMonoidIdeal.union {K₁ K₂ : Set M} (h₁ : IsMonoidIdeal K₁) (h₂ : IsMonoidIdeal K₂) :
    IsMonoidIdeal (K₁ ∪ K₂) :=
  fun m _ hx ↦ hx.elim (fun h ↦ .inl (h₁ m h)) (fun h ↦ .inr (h₂ m h))

/-- Binary intersections of monoid ideals are monoid ideals. -/
theorem IsMonoidIdeal.inter {K₁ K₂ : Set M} (h₁ : IsMonoidIdeal K₁) (h₂ : IsMonoidIdeal K₂) :
    IsMonoidIdeal (K₁ ∩ K₂) := fun m _ ⟨hx₁, hx₂⟩ ↦ ⟨h₁ m hx₁, h₂ m hx₂⟩

/-- Arbitrary indexed intersections of monoid ideals are monoid ideals. -/
theorem IsMonoidIdeal.iInter {ι : Sort*} {K : ι → Set M} (h : ∀ i, IsMonoidIdeal (K i)) :
    IsMonoidIdeal (⋂ i, K i) :=
  fun m _ hx ↦ Set.mem_iInter.mpr fun i ↦ h i m (Set.mem_iInter.mp hx i)

/-- **Non-ideal witness**: in `Multiplicative ℕ`, `{1}` is not a monoid ideal. -/
theorem not_isMonoidIdeal_singleton_one : ¬ IsMonoidIdeal ({1} : Set (Multiplicative ℕ)) := by
  intro h
  have hmem := h (Multiplicative.ofAdd 1) (Set.mem_singleton (1 : Multiplicative ℕ))
  rw [mul_one, Set.mem_singleton_iff] at hmem
  exact Nat.one_ne_zero (congrArg Multiplicative.toAdd hmem)

/-- The *monoid ideal generated by `G ⊆ M`*, consisting of all products `m * g` with `g ∈ G`. -/
def monoidIdealSpan (G : Set M) : Set M := {x : M | ∃ (m g : M), g ∈ G ∧ x = m * g}

/-- Definitional unfolding of `Monoid.monoidIdealSpan`. -/
theorem monoidIdealSpan_def (G : Set M) :
    monoidIdealSpan G = {x : M | ∃ (m g : M), g ∈ G ∧ x = m * g} := rfl

/-- Membership characterization for `Monoid.monoidIdealSpan G`. -/
@[grind =] theorem mem_monoidIdealSpan_iff {G : Set M} {x : M} :
    x ∈ monoidIdealSpan G ↔ ∃ (m g : M), g ∈ G ∧ x = m * g := Iff.rfl

/-- Every subset `G ⊆ M` is contained in `Monoid.monoidIdealSpan G`. -/
theorem subset_monoidIdealSpan (G : Set M) : G ⊆ monoidIdealSpan G :=
  fun g hg ↦ ⟨1, g, hg, (one_mul g).symm⟩

/-- For every `G ⊆ M`, `Monoid.monoidIdealSpan G` is a monoid ideal of `M`. -/
theorem isMonoidIdeal_monoidIdealSpan (G : Set M) : IsMonoidIdeal (monoidIdealSpan G) := by
  rintro m _ ⟨m₀, g, hg, rfl⟩; exact ⟨m * m₀, g, hg, (mul_assoc m m₀ g).symm⟩

/-- `Monoid.monoidIdealSpan` is monotone with respect to inclusion. -/
theorem monoidIdealSpan_mono {G₁ G₂ : Set M} (h : G₁ ⊆ G₂) :
    monoidIdealSpan G₁ ⊆ monoidIdealSpan G₂ := by
  rintro _ ⟨m, g, hg, rfl⟩; exact ⟨m, g, h hg, rfl⟩

/-- Galois insertion property: for any monoid ideal `K ⊆ M`, `monoidIdealSpan G ⊆ K ↔ G ⊆ K`. -/
theorem monoidIdealSpan_le_iff {G K : Set M} (hK : IsMonoidIdeal K) :
    monoidIdealSpan G ⊆ K ↔ G ⊆ K :=
  ⟨fun h ↦ (subset_monoidIdealSpan G).trans h, fun h _ ⟨m, _, hg, hx⟩ ↦ hx ▸ hK m (h hg)⟩

/-- Idempotence of `Monoid.monoidIdealSpan`. -/
@[simp, grind =] theorem monoidIdealSpan_monoidIdealSpan (G : Set M) :
    monoidIdealSpan (monoidIdealSpan G) = monoidIdealSpan G :=
  Set.Subset.antisymm
    ((monoidIdealSpan_le_iff (isMonoidIdeal_monoidIdealSpan G)).mpr Set.Subset.rfl)
    (subset_monoidIdealSpan _)

/-- Fixed-point characterization: `monoidIdealSpan K = K` if and only if `K` is a monoid ideal. -/
theorem monoidIdealSpan_eq_self_iff {K : Set M} : monoidIdealSpan K = K ↔ IsMonoidIdeal K :=
  ⟨fun h ↦ h ▸ isMonoidIdeal_monoidIdealSpan K,
   fun hK ↦ Set.Subset.antisymm ((monoidIdealSpan_le_iff hK).mpr Set.Subset.rfl)
     (subset_monoidIdealSpan K)⟩

/-- `Monoid.monoidIdealSpan` of the empty set is empty. -/
@[simp, grind =] theorem monoidIdealSpan_empty : monoidIdealSpan (∅ : Set M) = ∅ := by
  ext; simp [mem_monoidIdealSpan_iff]

/-- `Monoid.monoidIdealSpan` of `Set.univ` is `Set.univ`. -/
@[simp, grind =] theorem monoidIdealSpan_univ : monoidIdealSpan (Set.univ : Set M) = Set.univ :=
  Set.eq_univ_of_univ_subset (subset_monoidIdealSpan Set.univ)

/-- `Monoid.monoidIdealSpan` commutes with binary unions. -/
theorem monoidIdealSpan_union (G₁ G₂ : Set M) :
    monoidIdealSpan (G₁ ∪ G₂) = monoidIdealSpan G₁ ∪ monoidIdealSpan G₂ := by
  ext x; simp only [mem_monoidIdealSpan_iff, Set.mem_union]
  exact ⟨fun ⟨m, g, hg, hx⟩ ↦ hg.elim (fun h ↦ .inl ⟨m, g, h, hx⟩) (fun h ↦ .inr ⟨m, g, h, hx⟩),
    fun h ↦ h.elim (fun ⟨m, g, hg, hx⟩ ↦ ⟨m, g, .inl hg, hx⟩)
      (fun ⟨m, g, hg, hx⟩ ↦ ⟨m, g, .inr hg, hx⟩)⟩

end MonoidIdeal

section PrimeMonoidIdeal

variable {M P Q : Type*} [CommMonoid M] [CommMonoid P] [CommMonoid Q]

/-- A subset `𝔭 ⊆ M` of a commutative monoid `M` is a *prime monoid ideal* if `1 ∉ 𝔭`, `𝔭` is a
monoid ideal of `M`, and `a * b ∈ 𝔭` implies `a ∈ 𝔭 ∨ b ∈ 𝔭`. -/
def IsPrimeMonoidIdeal (𝔭 : Set M) : Prop :=
  1 ∉ 𝔭 ∧ Monoid.IsMonoidIdeal 𝔭 ∧ ∀ ⦃a b : M⦄, a * b ∈ 𝔭 → a ∈ 𝔭 ∨ b ∈ 𝔭

/-- Definitional unfolding of `Monoid.IsPrimeMonoidIdeal`. -/
theorem isPrimeMonoidIdeal_def (𝔭 : Set M) :
    IsPrimeMonoidIdeal 𝔭 =
      (1 ∉ 𝔭 ∧ Monoid.IsMonoidIdeal 𝔭 ∧ ∀ ⦃a b : M⦄, a * b ∈ 𝔭 → a ∈ 𝔭 ∨ b ∈ 𝔭) := rfl

/-- Characterization of `Monoid.IsPrimeMonoidIdeal 𝔭` by `1 ∉ 𝔭`, absorption, and primality. -/
@[grind =] theorem isPrimeMonoidIdeal_iff {𝔭 : Set M} :
    IsPrimeMonoidIdeal 𝔭 ↔
      1 ∉ 𝔭 ∧ Monoid.IsMonoidIdeal 𝔭 ∧ ∀ ⦃a b : M⦄, a * b ∈ 𝔭 → a ∈ 𝔭 ∨ b ∈ 𝔭 := Iff.rfl

namespace IsPrimeMonoidIdeal

/-- The identity `1 : M` never belongs to a prime monoid ideal. -/
theorem one_notMem {𝔭 : Set M} (h𝔭 : IsPrimeMonoidIdeal 𝔭) : (1 : M) ∉ 𝔭 := h𝔭.1

/-- Every prime monoid ideal of `M` is a monoid ideal of `M`. -/
theorem isMonoidIdeal {𝔭 : Set M} (h𝔭 : IsPrimeMonoidIdeal 𝔭) : Monoid.IsMonoidIdeal 𝔭 := h𝔭.2.1

/-- A prime monoid ideal of `M` is closed under left multiplication. -/
theorem mul_mem_left {𝔭 : Set M} (h𝔭 : IsPrimeMonoidIdeal 𝔭) (m : M) {x : M} (hx : x ∈ 𝔭) :
    m * x ∈ 𝔭 := h𝔭.isMonoidIdeal m hx

/-- A prime monoid ideal of `M` is closed under right multiplication. -/
theorem mul_mem_right {𝔭 : Set M} (h𝔭 : IsPrimeMonoidIdeal 𝔭) {x : M} (hx : x ∈ 𝔭) (m : M) :
    x * m ∈ 𝔭 := h𝔭.isMonoidIdeal.mul_mem_right hx m

/-- Primality property: if `a * b ∈ 𝔭`, then `a ∈ 𝔭` or `b ∈ 𝔭`. -/
theorem mem_or_mem {𝔭 : Set M} (h𝔭 : IsPrimeMonoidIdeal 𝔭) {a b : M} (hab : a * b ∈ 𝔭) :
    a ∈ 𝔭 ∨ b ∈ 𝔭 := h𝔭.2.2 hab

/-- Units of `M` never belong to any prime monoid ideal of `M`. -/
theorem notMem_of_isUnit {𝔭 : Set M} (h𝔭 : IsPrimeMonoidIdeal 𝔭) {u : M} (hu : IsUnit u) :
    u ∉ 𝔭 := by
  rcases hu with ⟨v, rfl⟩; exact fun hv ↦ h𝔭.one_notMem (v.inv_mul ▸ h𝔭.mul_mem_left (↑v⁻¹ : M) hv)

/-- Every prime monoid ideal of `M` is contained in `{m : M | ¬ IsUnit m}`. -/
theorem le_nonUnits {𝔭 : Set M} (h𝔭 : IsPrimeMonoidIdeal 𝔭) : 𝔭 ⊆ {m : M | ¬ IsUnit m} :=
  fun _ hm hu ↦ h𝔭.notMem_of_isUnit hu hm

/-- The *complementary face submonoid* `M \ 𝔭` of a prime monoid ideal `𝔭 ⊆ M`. -/
def faceSubmonoid {𝔭 : Set M} (h𝔭 : IsPrimeMonoidIdeal 𝔭) : Submonoid M where
  carrier := 𝔭ᶜ
  one_mem' := h𝔭.one_notMem
  mul_mem' ha hb hab := (h𝔭.mem_or_mem hab).elim ha hb

/-- Definitional unfolding of the carrier of `Monoid.IsPrimeMonoidIdeal.faceSubmonoid`. -/
theorem faceSubmonoid_def {𝔭 : Set M} (h𝔭 : IsPrimeMonoidIdeal 𝔭) :
    (h𝔭.faceSubmonoid : Set M) = 𝔭ᶜ := rfl

/-- An element `m : M` lies in `h𝔭.faceSubmonoid` if and only if `m ∉ 𝔭`. -/
@[simp, grind =] theorem mem_faceSubmonoid_iff {𝔭 : Set M} (h𝔭 : IsPrimeMonoidIdeal 𝔭) {m : M} :
    m ∈ h𝔭.faceSubmonoid ↔ m ∉ 𝔭 := Iff.rfl

/-- Contravariant preimage of a prime monoid ideal along `f : P →* Q`. -/
theorem comap {𝔮 : Set Q} (h𝔮 : IsPrimeMonoidIdeal 𝔮) (f : P →* Q) :
    IsPrimeMonoidIdeal (f ⁻¹' 𝔮) :=
  ⟨fun h1 ↦ h𝔮.one_notMem (map_one f ▸ h1),
   fun p _ hx ↦ by simpa only [Set.mem_preimage, map_mul] using h𝔮.mul_mem_left (f p) hx,
   fun _ _ hab ↦ h𝔮.mem_or_mem (by simpa only [Set.mem_preimage, map_mul] using hab)⟩

end IsPrimeMonoidIdeal

/-- The empty subset `∅ ⊆ M` is the generic prime monoid ideal of `M`. -/
theorem isPrimeMonoidIdeal_empty : IsPrimeMonoidIdeal (∅ : Set M) :=
  ⟨Set.notMem_empty 1, isMonoidIdeal_empty, fun _ _ hab ↦ False.elim hab⟩

/-- The set `{m : M | ¬ IsUnit m}` of non-units is the unique maximal prime monoid ideal of `M`. -/
theorem isPrimeMonoidIdeal_nonUnits : IsPrimeMonoidIdeal {m : M | ¬ IsUnit m} := by
  refine ⟨fun h ↦ h isUnit_one, fun m x hx hmx ↦ hx (isUnit_of_mul_isUnit_right hmx),
    fun a b hab ↦ ?_⟩
  by_cases ha : IsUnit a
  · exact Or.inr fun hb ↦ hab (ha.mul hb)
  · exact Or.inl ha

/-- **Negative witness**: `Set.univ : Set M` is never a prime monoid ideal. -/
theorem not_isPrimeMonoidIdeal_univ : ¬ IsPrimeMonoidIdeal (Set.univ : Set M) :=
  fun h ↦ h.one_notMem (Set.mem_univ 1)

/-- **Negative witness**: in `Multiplicative ℕ`, `{m | 2 ≤ m.toAdd}` is not prime. -/
theorem not_isPrimeMonoidIdeal_ge_two_multiplicative_nat :
    ¬ IsPrimeMonoidIdeal {m : Multiplicative ℕ | 2 ≤ m.toAdd} := by
  intro h
  have hmem : Multiplicative.ofAdd 1 * Multiplicative.ofAdd 1 ∈
      {m : Multiplicative ℕ | 2 ≤ m.toAdd} := by simp
  rcases h.mem_or_mem hmem with h1 | h1 <;> simp at h1

end PrimeMonoidIdeal

end Monoid

namespace RingHom

section CanonicalLogStructure

variable {R K : Type*} [CommSemiring R] [CommSemiring K]

/-- The *canonical (compactifying) logarithmic submonoid* `{r : R | IsUnit (ι r)}` of `(R, *)`
induced by a homomorphism `ι : R →+* K` of commutative semirings. -/
def canonicalLogSubmonoid (ι : R →+* K) : Submonoid R where
  carrier := {r : R | IsUnit (ι r)}
  one_mem' := by simp
  mul_mem' ha hb := by simpa only [Set.mem_ofPred_eq, map_mul] using ha.mul hb

/-- Definitional unfolding of `RingHom.canonicalLogSubmonoid`. -/
theorem canonicalLogSubmonoid_def (ι : R →+* K) :
    (ι.canonicalLogSubmonoid : Set R) = {r : R | IsUnit (ι r)} := rfl

/-- An element `r : R` belongs to `ι.canonicalLogSubmonoid` iff `ι r` is a unit in `K`. -/
@[simp, grind =] theorem mem_canonicalLogSubmonoid_iff {ι : R →+* K} {r : R} :
    r ∈ ι.canonicalLogSubmonoid ↔ IsUnit (ι r) := Iff.rfl

/-- The *canonical (compactifying) logarithmic structure* `ι.canonicalLogSubmonoid →* R` given by
subtype inclusion into `R`. -/
def canonicalLogHom (ι : R →+* K) : ι.canonicalLogSubmonoid →* R :=
  ι.canonicalLogSubmonoid.subtype

/-- Definitional unfolding of `RingHom.canonicalLogHom`. -/
theorem canonicalLogHom_def (ι : R →+* K) :
    ι.canonicalLogHom = ι.canonicalLogSubmonoid.subtype := rfl

/-- Evaluation of `RingHom.canonicalLogHom` as the subtype coercion into `R`. -/
@[simp, grind =] theorem canonicalLogHom_apply (ι : R →+* K) (m : ι.canonicalLogSubmonoid) :
    ι.canonicalLogHom m = m.val := rfl

/-- **Compactifying logarithmic structure**: for every homomorphism `ι : R →+* K` of commutative
semirings, `ι.canonicalLogHom : ι.canonicalLogSubmonoid →* R` is a Kato logarithmic structure. -/
theorem isLogStructure_canonicalLogHom (ι : R →+* K) :
    ι.canonicalLogHom.IsLogStructure :=
  MonoidHom.isLogStructure_iff.mpr
    ⟨fun u ↦ ⟨⟨u, u.isUnit.map ι⟩, rfl⟩, fun _ _ _ _ h ↦ Subtype.ext h⟩

/-- Specialization of `RingHom.isLogStructure_canonicalLogHom` to principal localization
`A → Localization.Away f` away from an element `f : A`. -/
theorem isLogStructure_canonicalLogHom_away {A : Type*} [CommRing A] (f : A) :
    (algebraMap A (Localization.Away f)).canonicalLogHom.IsLogStructure :=
  (algebraMap A (Localization.Away f)).isLogStructure_canonicalLogHom

end CanonicalLogStructure

end RingHom

namespace MonoidHom

section LogGeneratedIdeal

variable {M A B : Type*} [CommMonoid M] [CommSemiring A] [CommSemiring B]

/-- An ideal `I : Ideal A` is *log-generated* with respect to `α : M →* A` if `I` is spanned by
`α '' K` for some monoid ideal `K ⊆ M`. -/
def IsLogGeneratedIdeal (α : M →* A) (I : Ideal A) : Prop :=
  ∃ K : Set M, Monoid.IsMonoidIdeal K ∧ I = Ideal.span (α '' K)

/-- Definitional unfolding of `MonoidHom.IsLogGeneratedIdeal`. -/
theorem isLogGeneratedIdeal_def (α : M →* A) (I : Ideal A) :
    α.IsLogGeneratedIdeal I = (∃ K : Set M, Monoid.IsMonoidIdeal K ∧ I = Ideal.span (α '' K)) := rfl

/-- Characterization of `MonoidHom.IsLogGeneratedIdeal α I` via a monoid ideal `K ⊆ M`. -/
@[grind =] theorem isLogGeneratedIdeal_iff {α : M →* A} {I : Ideal A} :
    α.IsLogGeneratedIdeal I ↔ ∃ K : Set M, Monoid.IsMonoidIdeal K ∧ I = Ideal.span (α '' K) :=
  Iff.rfl

/-- Spanning in `A` absorbs `Monoid.monoidIdealSpan` in `M`. -/
theorem span_image_monoidIdealSpan (α : M →* A) (G : Set M) :
    Ideal.span (α '' Monoid.monoidIdealSpan G) = Ideal.span (α '' G) := by
  refine le_antisymm (Ideal.span_le.mpr ?_)
    (Ideal.span_mono (Set.image_mono (Monoid.subset_monoidIdealSpan G)))
  rintro _ ⟨x, ⟨m, g, hg, rfl⟩, rfl⟩
  rw [map_mul]; exact Ideal.mul_mem_left _ (α m) (Ideal.subset_span ⟨g, hg, rfl⟩)

/-- **Subset-span characterization**: `α.IsLogGeneratedIdeal I` holds iff `I = Ideal.span (α '' G)`
for some subset `G ⊆ M`. -/
theorem isLogGeneratedIdeal_iff_exists_set {α : M →* A} {I : Ideal A} :
    α.IsLogGeneratedIdeal I ↔ ∃ G : Set M, I = Ideal.span (α '' G) :=
  ⟨fun ⟨K, _, hI⟩ ↦ ⟨K, hI⟩,
   fun ⟨G, hI⟩ ↦ ⟨Monoid.monoidIdealSpan G, Monoid.isMonoidIdeal_monoidIdealSpan G,
     hI.trans (α.span_image_monoidIdealSpan G).symm⟩⟩

/-- Every ideal `Ideal.span (α '' G)` (`G ⊆ M`) is log-generated by `α`. -/
theorem isLogGeneratedIdeal_span_image (α : M →* A) (G : Set M) :
    α.IsLogGeneratedIdeal (Ideal.span (α '' G)) :=
  isLogGeneratedIdeal_iff_exists_set.mpr ⟨G, rfl⟩

/-- The zero ideal `⊥ : Ideal A` is log-generated by any `α : M →* A`. -/
theorem isLogGeneratedIdeal_bot (α : M →* A) : α.IsLogGeneratedIdeal ⊥ :=
  ⟨∅, Monoid.isMonoidIdeal_empty, by simp⟩

/-- The unit ideal `⊤ : Ideal A` is log-generated by any `α : M →* A`. -/
theorem isLogGeneratedIdeal_top (α : M →* A) : α.IsLogGeneratedIdeal ⊤ := by
  refine ⟨Set.univ, Monoid.isMonoidIdeal_univ, ?_⟩
  symm; rw [Ideal.eq_top_iff_one]; exact Ideal.subset_span ⟨1, Set.mem_univ 1, map_one α⟩

/-- Binary suprema of log-generated ideals are log-generated. -/
theorem IsLogGeneratedIdeal.sup {α : M →* A} {I₁ I₂ : Ideal A}
    (h₁ : α.IsLogGeneratedIdeal I₁) (h₂ : α.IsLogGeneratedIdeal I₂) :
    α.IsLogGeneratedIdeal (I₁ ⊔ I₂) := by
  rcases h₁ with ⟨K₁, hK₁, rfl⟩; rcases h₂ with ⟨K₂, hK₂, rfl⟩
  exact ⟨K₁ ∪ K₂, hK₁.union hK₂, by rw [Set.image_union, Ideal.span_union]⟩

/-- Finite suprema `s.sup I` of log-generated ideals are log-generated. -/
theorem isLogGeneratedIdeal_finset_sup {ι : Type*} (α : M →* A) (s : Finset ι) (I : ι → Ideal A)
    (hs : ∀ i ∈ s, α.IsLogGeneratedIdeal (I i)) : α.IsLogGeneratedIdeal (s.sup I) := by
  classical
  induction s using Finset.induction with
  | empty => rw [Finset.sup_empty]; exact α.isLogGeneratedIdeal_bot
  | insert i t _ ih =>
    rw [Finset.sup_insert]
    exact (hs i (Finset.mem_insert_self i t)).sup
      (ih fun j hj ↦ hs j (Finset.mem_insert_of_mem hj))

/-- **Ring-equivalence invariance**: pushing forward along `e : A ≃+* B` preserves and reflects
`MonoidHom.IsLogGeneratedIdeal`. -/
theorem isLogGeneratedIdeal_map_ringEquiv_iff (α : M →* A) (e : A ≃+* B) (I : Ideal A) :
    (e.toMonoidHom.comp α).IsLogGeneratedIdeal (Ideal.map e.toRingHom I) ↔
      α.IsLogGeneratedIdeal I := by
  rw [isLogGeneratedIdeal_iff_exists_set, isLogGeneratedIdeal_iff_exists_set]
  refine ⟨fun ⟨G, hG⟩ ↦ ⟨G, ?_⟩,
    fun ⟨G, hG⟩ ↦ ⟨G, by rw [hG, Ideal.map_span, ← Set.image_comp]; rfl⟩⟩
  have hmap := congrArg (Ideal.map e.symm.toRingHom) hG
  rw [Ideal.map_map, Ideal.map_span] at hmap
  have hid : e.symm.toRingHom.comp e.toRingHom = RingHom.id A := RingHom.ext e.symm_apply_apply
  have himg : ⇑e.symm.toRingHom '' (⇑(e.toMonoidHom.comp α) '' G) = ⇑α '' G := by
    rw [← Set.image_comp]; exact Set.image_congr fun m _ ↦ e.symm_apply_apply (α m)
  rwa [hid, Ideal.map_id, himg] at hmap

/-- The *logarithmic ideal* `I_α = ⟨α(M \ Mˣ)⟩` generated by the image of all non-units of `M`. -/
def logIdeal (α : M →* A) : Ideal A := Ideal.span (α '' {m : M | ¬ IsUnit m})

/-- Definitional unfolding of `MonoidHom.logIdeal`. -/
theorem logIdeal_def (α : M →* A) : α.logIdeal = Ideal.span (α '' {m : M | ¬ IsUnit m}) := rfl

/-- The logarithmic ideal `α.logIdeal` is always log-generated by `α`. -/
theorem isLogGeneratedIdeal_logIdeal (α : M →* A) : α.IsLogGeneratedIdeal α.logIdeal :=
  α.isLogGeneratedIdeal_span_image {m : M | ¬ IsUnit m}

/-- Under the trivial homomorphism `1 : M →* A`, no proper nonzero ideal is log-generated. -/
theorem not_isLogGeneratedIdeal_one_of_ne_bot_of_ne_top {I : Ideal A}
    (hbot : I ≠ ⊥) (htop : I ≠ ⊤) : ¬ (1 : M →* A).IsLogGeneratedIdeal I := by
  rintro ⟨K, _, hI⟩
  rcases Set.eq_empty_or_nonempty K with rfl | ⟨m, hm⟩
  · exact hbot (by simpa using hI)
  · apply htop; rw [Ideal.eq_top_iff_one, hI]; exact Ideal.subset_span ⟨m, hm, rfl⟩

end LogGeneratedIdeal

section QuotientAndLocalRing

/-- The *quotient pre-logarithmic structure* `M →* A ⧸ I` induced by `α : M →* A`. -/
def quotientPreLog {M A : Type*} [CommMonoid M] [CommRing A] (α : M →* A) (I : Ideal A) :
    M →* A ⧸ I := (Ideal.Quotient.mk I).toMonoidHom.comp α

/-- Definitional unfolding of `MonoidHom.quotientPreLog`. -/
theorem quotientPreLog_def {M A : Type*} [CommMonoid M] [CommRing A] (α : M →* A) (I : Ideal A) :
    α.quotientPreLog I = (Ideal.Quotient.mk I).toMonoidHom.comp α := rfl

/-- Pointwise evaluation of `MonoidHom.quotientPreLog`. -/
@[simp, grind =] theorem quotientPreLog_apply {M A : Type*} [CommMonoid M] [CommRing A]
    (α : M →* A) (I : Ideal A) (m : M) : α.quotientPreLog I m = Ideal.Quotient.mk I (α m) := rfl

/-- For any Kato logarithmic structure `α : M →* A` on a commutative local ring `A`, `α.logIdeal`
is contained in `IsLocalRing.maximalIdeal A`. -/
theorem IsLogStructure.logIdeal_le_maximalIdeal {M A : Type*} [CommMonoid M] [CommRing A]
    [IsLocalRing A] {α : M →* A} (hα : α.IsLogStructure) :
    α.logIdeal ≤ IsLocalRing.maximalIdeal A := by
  rw [logIdeal_def, Ideal.span_le]; rintro _ ⟨m, hm, rfl⟩
  rw [SetLike.mem_coe, IsLocalRing.mem_maximalIdeal]
  exact fun hu ↦ hm ((hα.isUnit_iff m).mp hu)

/-- The *dyadic pre-logarithmic homomorphism* `Multiplicative ℕ →* ℤ` sending `n ↦ 2 ^ n.toAdd`. -/
def dyadicPreLog : Multiplicative ℕ →* ℤ where
  toFun n := (2 : ℤ) ^ n.toAdd
  map_one' := by simp
  map_mul' m n := by rw [toAdd_mul, pow_add]

/-- Definitional evaluation of `MonoidHom.dyadicPreLog`. -/
theorem dyadicPreLog_def (n : Multiplicative ℕ) : dyadicPreLog n = (2 : ℤ) ^ n.toAdd := rfl

/-- Evaluation of `MonoidHom.dyadicPreLog` on `Multiplicative.ofAdd n`. -/
@[simp, grind =] theorem dyadicPreLog_ofAdd (n : ℕ) :
    dyadicPreLog (Multiplicative.ofAdd n) = (2 : ℤ) ^ n := rfl

/-- **Positive witness**: `Ideal.span {(2 : ℤ)}` is log-generated under `MonoidHom.dyadicPreLog`. -/
theorem isLogGeneratedIdeal_dyadicPreLog_span_two :
    dyadicPreLog.IsLogGeneratedIdeal (Ideal.span {(2 : ℤ)}) :=
  isLogGeneratedIdeal_iff_exists_set.mpr ⟨{Multiplicative.ofAdd 1}, by simp⟩

/-- **Negative witness**: `Ideal.span {(3 : ℤ)}` is not log-generated under
`MonoidHom.dyadicPreLog`. -/
theorem not_isLogGeneratedIdeal_dyadicPreLog_span_three :
    ¬ dyadicPreLog.IsLogGeneratedIdeal (Ideal.span {(3 : ℤ)}) := by
  rw [isLogGeneratedIdeal_iff_exists_set]; rintro ⟨G, hG⟩
  by_cases h0 : Multiplicative.ofAdd 0 ∈ G
  · have h1 : (1 : ℤ) ∈ Ideal.span {(3 : ℤ)} :=
      hG ▸ Ideal.subset_span ⟨Multiplicative.ofAdd 0, h0, by simp⟩
    rw [Ideal.mem_span_singleton] at h1; omega
  · have hle : Ideal.span (dyadicPreLog '' G) ≤ Ideal.span {(2 : ℤ)} := by
      refine Ideal.span_le.mpr ?_; rintro _ ⟨x, hx, rfl⟩
      obtain ⟨k, rfl⟩ := Multiplicative.ofAdd.surjective x
      rcases k with _ | k
      · exact False.elim (h0 hx)
      · rw [SetLike.mem_coe, Ideal.mem_span_singleton, dyadicPreLog_ofAdd, pow_succ']
        exact dvd_mul_right 2 ((2 : ℤ) ^ k)
    have h3 : (3 : ℤ) ∈ Ideal.span {(2 : ℤ)} :=
      hle (hG ▸ Ideal.subset_span (Set.mem_singleton 3))
    rw [Ideal.mem_span_singleton] at h3; omega

/-- **Negative witness**: `Ideal.span {(2 : ℤ)}` is not log-generated under
`1 : Multiplicative ℕ →* ℤ`. -/
theorem not_isLogGeneratedIdeal_one_span_two :
    ¬ (1 : Multiplicative ℕ →* ℤ).IsLogGeneratedIdeal (Ideal.span {(2 : ℤ)}) := by
  refine not_isLogGeneratedIdeal_one_of_ne_bot_of_ne_top (fun h ↦ ?_) (fun h ↦ ?_)
  · have h2 : (2 : ℤ) ∈ (⊥ : Ideal ℤ) := h ▸ Ideal.subset_span (Set.mem_singleton 2)
    rw [Ideal.mem_bot] at h2; omega
  · have h1 : (1 : ℤ) ∈ Ideal.span {(2 : ℤ)} := h.symm ▸ Submodule.mem_top
    rw [Ideal.mem_span_singleton] at h1; omega

end QuotientAndLocalRing

end MonoidHom

/-- The *Kato monoid spectrum* (or *affine Kato fan*) `Spec_Kato(M)` of a commutative monoid `M`,
defined as `{𝔭 : Set M // Monoid.IsPrimeMonoidIdeal 𝔭}`. -/
def KatoSpectrum (M : Type*) [CommMonoid M] : Type _ := {𝔭 : Set M // Monoid.IsPrimeMonoidIdeal 𝔭}

namespace KatoSpectrum

section Basic

variable {M : Type*} [CommMonoid M]

/-- Construct a point of `KatoSpectrum M` from a prime monoid ideal `𝔭 ⊆ M`. -/
def mk (𝔭 : Set M) (h𝔭 : Monoid.IsPrimeMonoidIdeal 𝔭) : KatoSpectrum M := ⟨𝔭, h𝔭⟩

/-- `SetLike` instance viewing each point `𝔭 : KatoSpectrum M` as a subset of `M`. -/
instance instSetLike : SetLike (KatoSpectrum M) M where
  coe 𝔭 := 𝔭.val
  coe_injective _ _ h := Subtype.ext h

/-- Partial order on `KatoSpectrum M` by subset inclusion of prime monoid ideals. -/
instance instPartialOrder : PartialOrder (KatoSpectrum M) :=
  PartialOrder.lift SetLike.coe SetLike.coe_injective

/-- Membership in `KatoSpectrum.mk 𝔭 h𝔭` coincides with membership in `𝔭`. -/
@[simp, grind =] theorem mem_mk (𝔭 : Set M) (h𝔭 : Monoid.IsPrimeMonoidIdeal 𝔭) (m : M) :
    m ∈ mk 𝔭 h𝔭 ↔ m ∈ 𝔭 := Iff.rfl

/-- Extensionality for points of `KatoSpectrum M`. -/
@[ext] theorem ext {𝔭 𝔮 : KatoSpectrum M} (h : ∀ m : M, m ∈ 𝔭 ↔ m ∈ 𝔮) : 𝔭 = 𝔮 := SetLike.ext h

/-- The underlying subset of a point `𝔭 : KatoSpectrum M` is a prime monoid ideal. -/
theorem isPrimeMonoidIdeal (𝔭 : KatoSpectrum M) : Monoid.IsPrimeMonoidIdeal (𝔭 : Set M) :=
    𝔭.property

/-- The underlying subset of a point `𝔭 : KatoSpectrum M` is a monoid ideal. -/
theorem isMonoidIdeal (𝔭 : KatoSpectrum M) : Monoid.IsMonoidIdeal (𝔭 : Set M) :=
  𝔭.isPrimeMonoidIdeal.isMonoidIdeal

/-- The identity `1 : M` does not belong to any point `𝔭 : KatoSpectrum M`. -/
theorem one_notMem (𝔭 : KatoSpectrum M) : (1 : M) ∉ 𝔭 := 𝔭.isPrimeMonoidIdeal.one_notMem

/-- Every point `𝔭 : KatoSpectrum M` is closed under left multiplication. -/
theorem mul_mem_left (𝔭 : KatoSpectrum M) (m : M) {x : M} (hx : x ∈ 𝔭) : m * x ∈ 𝔭 :=
  𝔭.isPrimeMonoidIdeal.mul_mem_left m hx

/-- Every point `𝔭 : KatoSpectrum M` is closed under right multiplication. -/
theorem mul_mem_right (𝔭 : KatoSpectrum M) {x : M} (hx : x ∈ 𝔭) (m : M) : x * m ∈ 𝔭 :=
  𝔭.isPrimeMonoidIdeal.mul_mem_right hx m

/-- Primality of `𝔭 : KatoSpectrum M`: if `a * b ∈ 𝔭`, then `a ∈ 𝔭` or `b ∈ 𝔭`. -/
theorem mem_or_mem (𝔭 : KatoSpectrum M) {a b : M} (hab : a * b ∈ 𝔭) : a ∈ 𝔭 ∨ b ∈ 𝔭 :=
  𝔭.isPrimeMonoidIdeal.mem_or_mem hab

/-- Units of `M` do not belong to any point `𝔭 : KatoSpectrum M`. -/
theorem notMem_of_isUnit (𝔭 : KatoSpectrum M) {u : M} (hu : IsUnit u) : u ∉ 𝔭 :=
  𝔭.isPrimeMonoidIdeal.notMem_of_isUnit hu

/-- The generic (empty-ideal) point `∅ ∈ KatoSpectrum M`. -/
def empty : KatoSpectrum M := mk ∅ Monoid.isPrimeMonoidIdeal_empty

/-- Definitional unfolding of `KatoSpectrum.empty`. -/
theorem empty_def : (empty : KatoSpectrum M) = mk ∅ Monoid.isPrimeMonoidIdeal_empty := rfl

/-- No element of `M` belongs to `KatoSpectrum.empty`. -/
@[simp] theorem notMem_empty (m : M) : m ∉ (empty : KatoSpectrum M) := Set.notMem_empty m

/-- The unique maximal prime monoid ideal `{m : M | ¬ IsUnit m} ∈ KatoSpectrum M`. -/
def maximalIdeal : KatoSpectrum M := mk {m : M | ¬ IsUnit m} Monoid.isPrimeMonoidIdeal_nonUnits

/-- Definitional unfolding of `KatoSpectrum.maximalIdeal`. -/
theorem maximalIdeal_def :
    (maximalIdeal : KatoSpectrum M) = mk {m : M | ¬ IsUnit m} Monoid.isPrimeMonoidIdeal_nonUnits :=
  rfl

/-- An element `m : M` belongs to `KatoSpectrum.maximalIdeal` if and only if `¬ IsUnit m`. -/
@[simp, grind =] theorem mem_maximalIdeal_iff {m : M} :
    m ∈ (maximalIdeal : KatoSpectrum M) ↔ ¬ IsUnit m := Iff.rfl

/-- `KatoSpectrum M` is inhabited by `KatoSpectrum.maximalIdeal`. -/
instance instInhabited : Inhabited (KatoSpectrum M) := ⟨maximalIdeal⟩

/-- Every `𝔭 : KatoSpectrum M` is contained in `KatoSpectrum.maximalIdeal`. -/
theorem le_maximalIdeal (𝔭 : KatoSpectrum M) : 𝔭 ≤ maximalIdeal := 𝔭.isPrimeMonoidIdeal.le_nonUnits

/-- When every element of `M` is a unit, every point of `KatoSpectrum M` equals `empty`. -/
theorem eq_empty_of_forall_isUnit (hM : ∀ m : M, IsUnit m) (𝔭 : KatoSpectrum M) : 𝔭 = empty := by
  ext m; simp only [notMem_empty, iff_false]; exact 𝔭.notMem_of_isUnit (hM m)

/-- On `Multiplicative ℕ`, `KatoSpectrum.empty` and `KatoSpectrum.maximalIdeal` are distinct. -/
theorem empty_ne_maximalIdeal_multiplicative_nat :
    (empty : KatoSpectrum (Multiplicative ℕ)) ≠ maximalIdeal := by
  intro h
  have hmem : Multiplicative.ofAdd 1 ∈ (maximalIdeal : KatoSpectrum (Multiplicative ℕ)) := by
    rw [mem_maximalIdeal_iff]; rintro ⟨u, hu⟩
    have hsum : Multiplicative.toAdd (↑u * ↑u⁻¹ : Multiplicative ℕ) = 0 := by rw [u.mul_inv]; rfl
    rw [toAdd_mul, hu, toAdd_ofAdd] at hsum; omega
  exact notMem_empty _ (h.symm ▸ hmem)

/-- `KatoSpectrum (Multiplicative ℕ)` is nontrivial (scoped to `KatoSpectrum`). -/
scoped instance instNontrivialMultiplicativeNat : Nontrivial (KatoSpectrum (Multiplicative ℕ)) :=
  ⟨⟨empty, maximalIdeal, empty_ne_maximalIdeal_multiplicative_nat⟩⟩

/-- The *complementary face submonoid* `M \ 𝔭` at a point `𝔭 : KatoSpectrum M`. -/
def faceSubmonoid (𝔭 : KatoSpectrum M) : Submonoid M := 𝔭.isPrimeMonoidIdeal.faceSubmonoid

/-- Definitional unfolding of `KatoSpectrum.faceSubmonoid`. -/
theorem faceSubmonoid_def (𝔭 : KatoSpectrum M) :
    𝔭.faceSubmonoid = 𝔭.isPrimeMonoidIdeal.faceSubmonoid := rfl

/-- An element `m : M` belongs to `𝔭.faceSubmonoid` if and only if `m ∉ 𝔭`. -/
@[simp, grind =] theorem mem_faceSubmonoid_iff {𝔭 : KatoSpectrum M} {m : M} :
    m ∈ 𝔭.faceSubmonoid ↔ m ∉ 𝔭 := Iff.rfl

/-- The *sharp characteristic stalk monoid* `M̅_𝔭` of `KatoSpectrum M` at `𝔭`. -/
def stalk (𝔭 : KatoSpectrum M) : Type _ :=
  AddCommMonoid.CharacteristicMonoid (Additive (Localization 𝔭.faceSubmonoid))

/-- Additive commutative monoid structure on `KatoSpectrum.stalk 𝔭`. -/
instance instAddCommMonoidStalk (𝔭 : KatoSpectrum M) : AddCommMonoid 𝔭.stalk := inferInstanceAs
    (AddCommMonoid (AddCommMonoid.CharacteristicMonoid (Additive (Localization 𝔭.faceSubmonoid))))

/-- Every Kato fan stalk `𝔭.stalk` is a sharp additive monoid (`AddMonoid.IsSharp`). -/
instance instIsSharpStalk (𝔭 : KatoSpectrum M) : AddMonoid.IsSharp 𝔭.stalk := inferInstanceAs
    (AddMonoid.IsSharp
      (AddCommMonoid.CharacteristicMonoid (Additive (Localization 𝔭.faceSubmonoid))))

/-- The canonical specialization homomorphism `Additive M →+ 𝔭.stalk`. -/
def stalkMk (𝔭 : KatoSpectrum M) : Additive M →+ 𝔭.stalk :=
  (AddCommMonoid.toCharacteristic (Additive (Localization 𝔭.faceSubmonoid))).comp
    (Localization.monoidOf 𝔭.faceSubmonoid).toMonoidHom.toAdditiveRight

/-- Definitional unfolding of `KatoSpectrum.stalkMk`. -/
theorem stalkMk_def (𝔭 : KatoSpectrum M) :
    𝔭.stalkMk =
      (AddCommMonoid.toCharacteristic (Additive (Localization 𝔭.faceSubmonoid))).comp
        (Localization.monoidOf 𝔭.faceSubmonoid).toMonoidHom.toAdditiveRight := rfl

/-- Pointwise evaluation of `KatoSpectrum.stalkMk` on `Additive.ofMul m`. -/
theorem stalkMk_apply (𝔭 : KatoSpectrum M) (m : M) :
    𝔭.stalkMk (Additive.ofMul m) =
      AddCommMonoid.toCharacteristic (Additive (Localization 𝔭.faceSubmonoid))
        (Additive.ofMul (Localization.monoidOf 𝔭.faceSubmonoid m)) := rfl

/-- An element `m : M` maps to `0` in `𝔭.stalk` if and only if `m ∉ 𝔭`. -/
@[simp, grind =] theorem stalkMk_ofMul_eq_zero_iff (𝔭 : KatoSpectrum M) (m : M) :
    𝔭.stalkMk (Additive.ofMul m) = 0 ↔ m ∉ 𝔭 := by
  change AddCommMonoid.toCharacteristic (Additive (Localization 𝔭.faceSubmonoid))
      (Additive.ofMul (Localization.monoidOf 𝔭.faceSubmonoid m)) = 0 ↔ m ∉ 𝔭
  rw [AddCommMonoid.toCharacteristic_eq_zero_iff]
  refine ⟨fun ⟨u, hu⟩ ↦ ?_, fun hm ↦ ?_⟩
  · have hmul_u : IsUnit (Localization.monoidOf 𝔭.faceSubmonoid m) :=
      ⟨⟨u.val.toMul, u.neg.toMul, congrArg Additive.toMul u.val_neg,
        congrArg Additive.toMul u.neg_val⟩, congrArg Additive.toMul hu⟩
    rcases hmul_u with ⟨v, hv⟩
    obtain ⟨z, hz⟩ := (Localization.monoidOf 𝔭.faceSubmonoid).surj v⁻¹.val
    have heq : Localization.monoidOf 𝔭.faceSubmonoid (z.1 * m) =
        Localization.monoidOf 𝔭.faceSubmonoid z.2.val := by
      rw [map_mul, ← hz, ← hv, mul_right_comm, Units.inv_mul, one_mul]
    obtain ⟨c, hc⟩ := (Localization.monoidOf 𝔭.faceSubmonoid).eq_iff_exists.mp heq
    have hnot : c.val * (z.1 * m) ∉ 𝔭 := by
      rw [← mem_faceSubmonoid_iff, hc]; exact 𝔭.faceSubmonoid.mul_mem c.property z.2.property
    exact fun hm ↦ hnot (mul_assoc c.val z.1 m ▸ 𝔭.mul_mem_left (c.val * z.1) hm)
  · rcases (Localization.monoidOf 𝔭.faceSubmonoid).map_units ⟨m, hm⟩ with ⟨v, hv⟩
    exact ⟨⟨Additive.ofMul v.val, Additive.ofMul v.inv,
      congrArg Additive.ofMul v.val_inv, congrArg Additive.ofMul v.inv_val⟩,
      congrArg Additive.ofMul hv⟩

end Basic

section TopologyAndFunctoriality

variable {M P Q R : Type*} [CommMonoid M] [CommMonoid P] [CommMonoid Q] [CommMonoid R]

/-- The basic face-localization open subset `D(m) = {𝔭 : KatoSpectrum M | m ∉ 𝔭}`. -/
def basicOpen (m : M) : Set (KatoSpectrum M) := {𝔭 : KatoSpectrum M | m ∉ 𝔭}

/-- Definitional unfolding of `KatoSpectrum.basicOpen`. -/
theorem basicOpen_def (m : M) : basicOpen m = {𝔭 : KatoSpectrum M | m ∉ 𝔭} := rfl

/-- A point `𝔭 : KatoSpectrum M` lies in `basicOpen m` if and only if `m ∉ 𝔭`. -/
@[simp, grind =] theorem mem_basicOpen_iff {m : M} {𝔭 : KatoSpectrum M} :
    𝔭 ∈ basicOpen m ↔ m ∉ 𝔭 := Iff.rfl

/-- Kato's face-localization topology on `KatoSpectrum M`, generated by `{basicOpen m | m : M}`. -/
instance instTopologicalSpace : TopologicalSpace (KatoSpectrum M) :=
  TopologicalSpace.generateFrom (Set.range (basicOpen (M := M)))

/-- Every basic face-localization subset `basicOpen m` is open in `KatoSpectrum M`. -/
theorem isOpen_basicOpen (m : M) : IsOpen (basicOpen m) :=
  TopologicalSpace.isOpen_generateFrom_of_mem ⟨m, rfl⟩

/-- The basic open `basicOpen (1 : M)` is `Set.univ`. -/
@[simp, grind =] theorem basicOpen_one : basicOpen (1 : M) = Set.univ :=
  Set.eq_univ_of_forall one_notMem

/-- Basic opens turn multiplication into intersection:
`basicOpen (m₁ * m₂) = basicOpen m₁ ∩ basicOpen m₂`. -/
theorem basicOpen_mul (m₁ m₂ : M) : basicOpen (m₁ * m₂) = basicOpen m₁ ∩ basicOpen m₂ := by
  ext 𝔭; simp only [mem_basicOpen_iff, Set.mem_inter_iff]
  exact ⟨fun h ↦ ⟨fun h₁ ↦ h (𝔭.mul_mem_right h₁ m₂), fun h₂ ↦ h (𝔭.mul_mem_left m₁ h₂)⟩,
    fun ⟨h₁, h₂⟩ h ↦ (𝔭.mem_or_mem h).elim h₁ h₂⟩

/-- Contravariant continuous map `C(KatoSpectrum Q, KatoSpectrum P)` induced by `f : P →* Q`. -/
def comap (f : P →* Q) : C(KatoSpectrum Q, KatoSpectrum P) where
  toFun 𝔮 := mk (f ⁻¹' (𝔮 : Set Q)) (𝔮.isPrimeMonoidIdeal.comap f)
  continuous_toFun := continuous_generateFrom_iff.mpr fun _ ⟨p, hp⟩ ↦ hp ▸ isOpen_basicOpen (f p)

/-- Definitional unfolding of `KatoSpectrum.comap`. -/
theorem comap_def (f : P →* Q) (𝔮 : KatoSpectrum Q) :
    comap f 𝔮 = mk (f ⁻¹' (𝔮 : Set Q)) (𝔮.isPrimeMonoidIdeal.comap f) := rfl

/-- Membership in `KatoSpectrum.comap f 𝔮` is membership of `f p` in `𝔮`. -/
@[simp, grind =] theorem mem_comap_iff (f : P →* Q) (𝔮 : KatoSpectrum Q) (p : P) :
    p ∈ comap f 𝔮 ↔ f p ∈ 𝔮 := Iff.rfl

/-- Preimage of `basicOpen p` under `KatoSpectrum.comap f` equals `basicOpen (f p)`. -/
@[simp, grind =] theorem preimage_basicOpen (f : P →* Q) (p : P) :
    comap f ⁻¹' basicOpen p = basicOpen (f p) := rfl

/-- `KatoSpectrum.comap` sends `MonoidHom.id P` to `ContinuousMap.id (KatoSpectrum P)`. -/
@[simp, grind =] theorem comap_id : comap (MonoidHom.id P) = ContinuousMap.id (KatoSpectrum P) := by
  ext; rfl

/-- Contravariant composition law `comap (g.comp f) = (comap f).comp (comap g)`. -/
theorem comap_comp (g : Q →* R) (f : P →* Q) : comap (g.comp f) = (comap f).comp (comap g) := by
  ext; rfl

/-- The `{0, 1}`-valued multiplicative *indicator homomorphism* `M →* S` into any commutative monoid
with zero `S` associated to `𝔭 : KatoSpectrum M`, sending `𝔭` to `0` and `M \ 𝔭` to `1`. -/
noncomputable def indicatorHom (𝔭 : KatoSpectrum M) (S : Type*) [CommMonoidWithZero S] :
    M →* S where
  toFun m := by classical exact if m ∈ 𝔭 then 0 else 1
  map_one' := by classical simp [𝔭.one_notMem]
  map_mul' a b := by
    classical
    by_cases ha : a ∈ 𝔭
    · simp [ha, 𝔭.mul_mem_right ha b]
    · by_cases hb : b ∈ 𝔭
      · simp [ha, hb, 𝔭.mul_mem_left a hb]
      · simp [ha, hb, show a * b ∉ 𝔭 from fun h ↦ (𝔭.mem_or_mem h).elim ha hb]

/-- Pointwise evaluation of `KatoSpectrum.indicatorHom`. -/
theorem indicatorHom_apply (𝔭 : KatoSpectrum M) (S : Type*) [CommMonoidWithZero S] (m : M) :
    𝔭.indicatorHom S m = (by classical exact if m ∈ 𝔭 then 0 else 1) := rfl

/-- `KatoSpectrum.indicatorHom` sends every element of `𝔭` to `0`. -/
@[simp, grind =] theorem indicatorHom_apply_of_mem {𝔭 : KatoSpectrum M} (S : Type*)
    [CommMonoidWithZero S] {m : M} (hm : m ∈ 𝔭) : 𝔭.indicatorHom S m = 0 := by
  rw [indicatorHom_apply]; classical simp [hm]

/-- `KatoSpectrum.indicatorHom` sends every element outside `𝔭` to `1`. -/
@[simp, grind =] theorem indicatorHom_apply_of_notMem {𝔭 : KatoSpectrum M} (S : Type*)
    [CommMonoidWithZero S] {m : M} (hm : m ∉ 𝔭) : 𝔭.indicatorHom S m = 1 := by
  rw [indicatorHom_apply]; classical simp [hm]

end TopologyAndFunctoriality

end KatoSpectrum

/-- The *hollow logarithmic monoid* `(Fin r → ℕ) × Rˣ` of virtual rank `r` over a commutative
semiring `R`, modeling the logarithmic monoid of a hollow log point of virtual dimension `r`. -/
@[ext]
structure HollowLogMonoid (R : Type*) [CommSemiring R] (r : ℕ) where
  /-- The exponent vector in `Fin r → ℕ`. -/
  exp : Fin r → ℕ
  /-- The invertible unit factor in `Rˣ`. -/
  unit : Rˣ

namespace HollowLogMonoid

variable {R S T : Type*} [CommSemiring R] [CommSemiring S] [CommSemiring T] {r : ℕ}

/-- Commutative monoid structure on `HollowLogMonoid R r` with identity `⟨0, 1⟩` and componentwise
operations `⟨x.exp + y.exp, x.unit * y.unit⟩`. -/
instance instCommMonoid : CommMonoid (HollowLogMonoid R r) where
  one := ⟨0, 1⟩
  mul x y := ⟨x.exp + y.exp, x.unit * y.unit⟩
  mul_assoc x y z :=
    HollowLogMonoid.ext (add_assoc x.exp y.exp z.exp) (mul_assoc x.unit y.unit z.unit)
  one_mul x := HollowLogMonoid.ext (zero_add x.exp) (one_mul x.unit)
  mul_one x := HollowLogMonoid.ext (add_zero x.exp) (mul_one x.unit)
  mul_comm x y := HollowLogMonoid.ext (add_comm x.exp y.exp) (mul_comm x.unit y.unit)

/-- The exponent vector of `1 : HollowLogMonoid R r` is `0`. -/
@[simp, grind =] theorem one_exp : (1 : HollowLogMonoid R r).exp = 0 := rfl

/-- The unit component of `1 : HollowLogMonoid R r` is `1`. -/
@[simp, grind =] theorem one_unit : (1 : HollowLogMonoid R r).unit = 1 := rfl

/-- Multiplication in `HollowLogMonoid R r` adds exponent vectors. -/
@[simp, grind =] theorem mul_exp (x y : HollowLogMonoid R r) : (x * y).exp = x.exp + y.exp := rfl

/-- Multiplication in `HollowLogMonoid R r` multiplies unit components. -/
@[simp, grind =] theorem mul_unit (x y : HollowLogMonoid R r) : (x * y).unit = x.unit * y.unit :=
  rfl

/-- The canonical unit embedding `Rˣ →* HollowLogMonoid R r` sending `u ↦ ⟨0, u⟩`. -/
def ofUnit : Rˣ →* HollowLogMonoid R r where
  toFun u := ⟨0, u⟩
  map_one' := rfl
  map_mul' _ _ := HollowLogMonoid.ext (add_zero 0).symm rfl

/-- Definitional unfolding of `HollowLogMonoid.ofUnit`. -/
theorem ofUnit_def (u : Rˣ) : (ofUnit u : HollowLogMonoid R r) = ⟨0, u⟩ := rfl

/-- The exponent vector of `HollowLogMonoid.ofUnit u` is `0`. -/
@[simp, grind =] theorem ofUnit_exp (u : Rˣ) : (ofUnit (r := r) u).exp = 0 := rfl

/-- The unit component of `HollowLogMonoid.ofUnit u` is `u`. -/
@[simp, grind =] theorem ofUnit_unit (u : Rˣ) : (ofUnit (r := r) u).unit = u := rfl

/-- The `i`-th standard generator `⟨Pi.single i 1, 1⟩ : HollowLogMonoid R r`. -/
def stdGen (i : Fin r) : HollowLogMonoid R r := ⟨Pi.single i 1, 1⟩

/-- Definitional unfolding of `HollowLogMonoid.stdGen`. -/
theorem stdGen_def (i : Fin r) : (stdGen i : HollowLogMonoid R r) = ⟨Pi.single i 1, 1⟩ := rfl

/-- The exponent vector of `HollowLogMonoid.stdGen i` is `Pi.single i 1`. -/
@[simp, grind =] theorem stdGen_exp (i : Fin r) :
    (stdGen i : HollowLogMonoid R r).exp = Pi.single i 1 := rfl

/-- The unit component of `HollowLogMonoid.stdGen i` is `1`. -/
@[simp, grind =] theorem stdGen_unit (i : Fin r) : (stdGen i : HollowLogMonoid R r).unit = 1 := rfl

/-- An element `x : HollowLogMonoid R r` is a unit if and only if `x.exp = 0`. -/
@[simp, grind =] theorem isUnit_iff {x : HollowLogMonoid R r} : IsUnit x ↔ x.exp = 0 := by
  refine ⟨?_, fun hx ↦ ?_⟩
  · rintro ⟨u, rfl⟩; ext i
    have hmul : ((u : HollowLogMonoid R r) * ↑u⁻¹).exp i = (1 : HollowLogMonoid R r).exp i := by
      rw [Units.mul_inv]
    rw [mul_exp, Pi.add_apply, one_exp, Pi.zero_apply] at hmul; rw [Pi.zero_apply]; omega
  · exact ⟨⟨ofUnit x.unit, ofUnit x.unit⁻¹, by rw [← map_mul, mul_inv_cancel, map_one],
      by rw [← map_mul, inv_mul_cancel, map_one]⟩, HollowLogMonoid.ext hx.symm rfl⟩

/-- Every standard generator `stdGen i : HollowLogMonoid R r` is a non-unit. -/
theorem not_isUnit_stdGen (i : Fin r) : ¬ IsUnit (stdGen i : HollowLogMonoid R r) := by
  rw [isUnit_iff, stdGen_exp]
  intro h
  have hi : (Pi.single i (1 : ℕ) : Fin r → ℕ) i = 0 := congrFun h i
  rw [Pi.single_eq_same] at hi
  exact Nat.one_ne_zero hi

/-- Whenever `0 < r`, `HollowLogMonoid R r` is nontrivial, witnessed by `stdGen ⟨0, hr⟩ ≠ 1`. -/
theorem nontrivial_of_pos (hr : 0 < r) : Nontrivial (HollowLogMonoid R r) :=
  ⟨⟨stdGen ⟨0, hr⟩, 1, fun h ↦ not_isUnit_stdGen (R := R) ⟨0, hr⟩ (h ▸ isUnit_one)⟩⟩

variable (R r) in
/-- The *hollow structural monoid homomorphism* `HollowLogMonoid R r →* R`, sending `x` to
`(x.unit : R)` if `x.exp = 0` and to `0` otherwise. -/
def hollowLogHom : HollowLogMonoid R r →* R where
  toFun x := if x.exp = 0 then (x.unit : R) else 0
  map_one' := by simp
  map_mul' x y := by
    have hadd : x.exp + y.exp = 0 ↔ x.exp = 0 ∧ y.exp = 0 :=
      ⟨fun h ↦ ⟨AddMonoid.eq_zero_of_add_eq_zero_left h, AddMonoid.eq_zero_of_add_eq_zero_right h⟩,
       fun ⟨hx, hy⟩ ↦ by rw [hx, hy, add_zero]⟩
    by_cases hx : x.exp = 0
    · by_cases hy : y.exp = 0 <;> simp [hx, hy]
    · simp [hx, show x.exp + y.exp ≠ 0 from fun h ↦ hx (hadd.mp h).1]

variable (R r) in
/-- Definitional unfolding of `HollowLogMonoid.hollowLogHom`. -/
theorem hollowLogHom_def :
    ⇑(hollowLogHom R r) = fun x : HollowLogMonoid R r ↦ if x.exp = 0 then (x.unit : R) else 0 := rfl

/-- Pointwise evaluation of `HollowLogMonoid.hollowLogHom`. -/
theorem hollowLogHom_apply (x : HollowLogMonoid R r) :
    hollowLogHom R r x = if x.exp = 0 then (x.unit : R) else 0 := rfl

/-- `HollowLogMonoid.hollowLogHom` maps `ofUnit u` to `(u : R)`. -/
@[simp, grind =] theorem hollowLogHom_ofUnit (u : Rˣ) : hollowLogHom R r (ofUnit u) = (u : R) := by
  simp [hollowLogHom_apply]

/-- `HollowLogMonoid.hollowLogHom` vanishes on every element with nonzero exponent vector. -/
theorem hollowLogHom_eq_zero_of_exp_ne_zero {x : HollowLogMonoid R r} (hx : x.exp ≠ 0) :
    hollowLogHom R r x = 0 := by simp [hollowLogHom_apply, hx]

/-- `HollowLogMonoid.hollowLogHom` vanishes on every standard generator `stdGen i`. -/
@[simp, grind =] theorem hollowLogHom_stdGen (i : Fin r) : hollowLogHom R r (stdGen i) = 0 :=
  hollowLogHom_eq_zero_of_exp_ne_zero (isUnit_iff.not.mp (not_isUnit_stdGen (R := R) i))

/-- Functorial pushforward `HollowLogMonoid R r →* HollowLogMonoid S r` along `φ : R →+* S`. -/
def map (φ : R →+* S) : HollowLogMonoid R r →* HollowLogMonoid S r where
  toFun x := ⟨x.exp, Units.map φ.toMonoidHom x.unit⟩
  map_one' := HollowLogMonoid.ext rfl (map_one _)
  map_mul' x y := HollowLogMonoid.ext rfl (map_mul _ x.unit y.unit)

/-- Definitional unfolding of `HollowLogMonoid.map`. -/
theorem map_def (φ : R →+* S) (x : HollowLogMonoid R r) :
    map φ x = ⟨x.exp, Units.map φ.toMonoidHom x.unit⟩ := rfl

/-- `HollowLogMonoid.map φ` preserves exponent vectors. -/
@[simp, grind =] theorem map_exp (φ : R →+* S) (x : HollowLogMonoid R r) : (map φ x).exp = x.exp :=
  rfl

/-- `HollowLogMonoid.map φ` acts on unit components via `Units.map φ.toMonoidHom`. -/
@[simp, grind =] theorem map_unit (φ : R →+* S) (x : HollowLogMonoid R r) :
    (map φ x).unit = Units.map φ.toMonoidHom x.unit := rfl

/-- `HollowLogMonoid.map φ` sends `ofUnit u` to `ofUnit (Units.map φ.toMonoidHom u)`. -/
@[simp, grind =] theorem map_ofUnit (φ : R →+* S) (u : Rˣ) :
    (map φ (ofUnit u) : HollowLogMonoid S r) = ofUnit (Units.map φ.toMonoidHom u) := rfl

/-- `HollowLogMonoid.map φ` preserves every standard generator `stdGen i`. -/
@[simp, grind =] theorem map_stdGen (φ : R →+* S) (i : Fin r) :
    map φ (stdGen i : HollowLogMonoid R r) = stdGen i := HollowLogMonoid.ext rfl (map_one _)

/-- `HollowLogMonoid.map` preserves identity semiring homomorphisms. -/
@[simp, grind =] theorem map_id : map (RingHom.id R) = MonoidHom.id (HollowLogMonoid R r) := by
  ext x : 1; exact HollowLogMonoid.ext rfl (Units.ext rfl)

/-- `HollowLogMonoid.map` preserves composition of semiring homomorphisms. -/
theorem map_comp (ψ : S →+* T) (φ : R →+* S) :
    (map (ψ.comp φ) : HollowLogMonoid R r →* HollowLogMonoid T r) = (map ψ).comp (map φ) := by
  ext x : 1; exact HollowLogMonoid.ext rfl (Units.ext rfl)

/-- `HollowLogMonoid.map φ` intertwines `hollowLogHom` with `φ`. -/
theorem hollowLogHom_comp_map (φ : R →+* S) :
    (hollowLogHom S r).comp (map φ) = φ.toMonoidHom.comp (hollowLogHom R r) := by
  ext x; by_cases hx : x.exp = 0 <;> simp [hollowLogHom_apply, hx]

variable (R r) in
/-- **Kato logarithmic structure of `hollowLogHom`**: over any nontrivial commutative semiring `R`,
`hollowLogHom R r` is a Kato logarithmic structure (`MonoidHom.IsLogStructure`). -/
theorem isLogStructure_hollowLogHom [Nontrivial R] :
    (hollowLogHom R r).IsLogStructure := by
  refine MonoidHom.isLogStructure_iff.mpr ⟨fun u ↦ ⟨ofUnit u, hollowLogHom_ofUnit u⟩, ?_⟩
  intro x y hx hy heq
  have hxe : x.exp = 0 := by
    by_contra hne; exact not_isUnit_zero (hollowLogHom_eq_zero_of_exp_ne_zero hne ▸ hx)
  have hye : y.exp = 0 := by
    by_contra hne; exact not_isUnit_zero (hollowLogHom_eq_zero_of_exp_ne_zero hne ▸ hy)
  have hu : (x.unit : R) = (y.unit : R) := by simpa [hollowLogHom_apply, hxe, hye] using heq
  exact HollowLogMonoid.ext (hxe.trans hye.symm) (Units.ext hu)

end HollowLogMonoid

section SchemeKatoFan

open CategoryTheory TopologicalSpace

universe u v

namespace AlgebraicGeometry

section GeneralScheme

variable {M M' : Type*} [CommMonoid M] [CommMonoid M']

/-- For any scheme `X`, global chart `α : M →* Γ(X, ⊤)`, and `x : X`, `{m | x ∉ X.basicOpen (α m)}`
is a prime monoid ideal of `M`. -/
theorem Scheme.isPrimeMonoidIdeal_notMem_basicOpen (X : Scheme.{u}) (α : M →* Γ(X, ⊤)) (x : X) :
    Monoid.IsPrimeMonoidIdeal {m : M | x ∉ X.basicOpen (α m)} := by
  refine ⟨?_, fun m y hy hmy ↦ ?_, fun a b hab ↦ ?_⟩
  · simp only [Set.mem_ofPred_eq, map_one, Scheme.basicOpen_one]; exact fun h ↦ h trivial
  · simp only [Set.mem_ofPred_eq, map_mul, Scheme.basicOpen_mul] at hy hmy; exact hy hmy.2
  · simp only [Set.mem_ofPred_eq, map_mul, Scheme.basicOpen_mul] at hab ⊢
    by_cases ha : x ∈ X.basicOpen (α a)
    · exact Or.inr fun hb ↦ hab ⟨ha, hb⟩
    · exact Or.inl ha

/-- The continuous *Kato fan characteristic map* `X → KatoSpectrum M` associated to a scheme `X` and
global pre-logarithmic chart `α : M →* Γ(X, ⊤)`, sending `x ↦ {m | x ∉ X.basicOpen (α m)}`. -/
def Scheme.katoFanMap (X : Scheme.{u}) (α : M →* Γ(X, ⊤)) : C(X, KatoSpectrum M) where
  toFun x := KatoSpectrum.mk {m : M | x ∉ X.basicOpen (α m)}
    (X.isPrimeMonoidIdeal_notMem_basicOpen α x)
  continuous_toFun := by
    refine continuous_generateFrom_iff.mpr ?_
    rintro _ ⟨m, rfl⟩
    have hpre : (fun x : X ↦ KatoSpectrum.mk {m : M | x ∉ X.basicOpen (α m)}
        (X.isPrimeMonoidIdeal_notMem_basicOpen α x)) ⁻¹' KatoSpectrum.basicOpen m =
          (X.basicOpen (α m) : Set X) := by ext x; simp
    rw [hpre]; exact (X.basicOpen (α m)).isOpen

/-- Definitional unfolding of `AlgebraicGeometry.Scheme.katoFanMap`. -/
theorem Scheme.katoFanMap_def (X : Scheme.{u}) (α : M →* Γ(X, ⊤)) (x : X) :
    X.katoFanMap α x =
      KatoSpectrum.mk {m : M | x ∉ X.basicOpen (α m)}
        (X.isPrimeMonoidIdeal_notMem_basicOpen α x) := rfl

/-- An element `m : M` lies in `X.katoFanMap α x` iff `x ∉ X.basicOpen (α m)`. -/
@[simp, grind =] theorem Scheme.mem_katoFanMap_iff (X : Scheme.{u}) (α : M →* Γ(X, ⊤)) (x : X)
    (m : M) : m ∈ X.katoFanMap α x ↔ x ∉ X.basicOpen (α m) := Iff.rfl

/-- Stalk characterization: `m ∈ X.katoFanMap α x` iff the germ of `α m` at `x` is not a unit. -/
theorem Scheme.mem_katoFanMap_iff_not_isUnit_germ (X : Scheme.{u}) (α : M →* Γ(X, ⊤)) (x : X)
    (m : M) : m ∈ X.katoFanMap α x ↔ ¬ IsUnit (X.presheaf.germ ⊤ x trivial (α m)) := by
  rw [Scheme.mem_katoFanMap_iff, Scheme.mem_basicOpen_top]

/-- The preimage of `KatoSpectrum.basicOpen m` under `X.katoFanMap α` is `X.basicOpen (α m)`. -/
@[simp, grind =] theorem Scheme.katoFanMap_preimage_basicOpen (X : Scheme.{u}) (α : M →* Γ(X, ⊤))
    (m : M) : X.katoFanMap α ⁻¹' KatoSpectrum.basicOpen m = (X.basicOpen (α m) : Set X) := by
  ext; simp

/-- **Triviality on global units**: for `Units.coeHom Γ(X, ⊤)`, `X.katoFanMap` maps every `x : X` to
`KatoSpectrum.empty`. -/
@[simp, grind =] theorem Scheme.katoFanMap_unitsCoeHom (X : Scheme.{u}) (x : X) :
    X.katoFanMap (Units.coeHom Γ(X, ⊤)) x = KatoSpectrum.empty := by
  ext u
  simp only [Scheme.mem_katoFanMap_iff, Units.coeHom_apply, X.basicOpen_of_isUnit u.isUnit,
    KatoSpectrum.notMem_empty, iff_false, not_not]
  trivial

/-- Pointwise pullback compatibility of `Scheme.katoFanMap` along a morphism `f : Y ⟶ X`. -/
@[simp, grind =] theorem Scheme.katoFanMap_apply_hom {X Y : Scheme.{u}} (f : Y ⟶ X)
    (α : M →* Γ(X, ⊤)) (y : Y) :
    X.katoFanMap α (f y) = Y.katoFanMap (f.appTop.hom.toMonoidHom.comp α) y := by
  ext m; rw [Scheme.mem_katoFanMap_iff, Scheme.mem_katoFanMap_iff]
  exact not_congr (SetLike.ext_iff.mp (Scheme.preimage_basicOpen_top f (α m)) y)

/-- Bundled continuous-map compatibility of `Scheme.katoFanMap` along `f : Y ⟶ X`. -/
theorem Scheme.katoFanMap_comp_hom {X Y : Scheme.{u}} (f : Y ⟶ X) (α : M →* Γ(X, ⊤)) :
    (X.katoFanMap α).comp ⟨f, f.continuous⟩ = Y.katoFanMap (f.appTop.hom.toMonoidHom.comp α) := by
  ext y m; exact SetLike.ext_iff.mp (Scheme.katoFanMap_apply_hom f α y) m

/-- Pointwise compatibility of `KatoSpectrum.comap g` with `X.katoFanMap α`. -/
@[simp, grind =] theorem Scheme.comap_katoFanMap_apply (X : Scheme.{u}) (α : M →* Γ(X, ⊤))
    (g : M' →* M) (x : X) : KatoSpectrum.comap g (X.katoFanMap α x) = X.katoFanMap (α.comp g) x :=
  by ext; rfl

/-- Bundled compatibility `(KatoSpectrum.comap g).comp (X.katoFanMap α) = X.katoFanMap (α.comp g)`.
-/
theorem Scheme.comap_comp_katoFanMap (X : Scheme.{u}) (α : M →* Γ(X, ⊤)) (g : M' →* M) :
    (KatoSpectrum.comap g).comp (X.katoFanMap α) = X.katoFanMap (α.comp g) := by ext; rfl

end GeneralScheme

section AffineAndHollowSchemes

/-- Global pre-logarithmic chart `M →* Γ(Spec (.of R), ⊤)` induced on `Spec (.of R)` by `α : M →* R`
via `(Scheme.ΓSpecIso (.of R)).inv`. -/
noncomputable def specPreLog {M : Type*} [CommMonoid M] {R : Type u} [CommRing R] (α : M →* R) :
    M →* Γ(Spec (.of R), ⊤) := (Scheme.ΓSpecIso (.of R)).inv.hom.toMonoidHom.comp α

/-- Definitional unfolding of `AlgebraicGeometry.specPreLog`. -/
theorem specPreLog_def {M : Type*} [CommMonoid M] {R : Type u} [CommRing R] (α : M →* R) :
    specPreLog α = (Scheme.ΓSpecIso (.of R)).inv.hom.toMonoidHom.comp α := rfl

/-- Pointwise evaluation of `AlgebraicGeometry.specPreLog`. -/
@[simp, grind =] theorem specPreLog_apply {M : Type*} [CommMonoid M] {R : Type u} [CommRing R]
    (α : M →* R) (m : M) : specPreLog α m = (Scheme.ΓSpecIso (.of R)).inv.hom (α m) := rfl

/-- **Affine Kato fan formula**: on `Spec (.of R)` with `specPreLog α`, `m` lies in the Kato fan
image of `𝔮 : Spec (.of R)` if and only if `α m ∈ 𝔮.asIdeal`. -/
@[grind =] theorem mem_katoFanMap_specPreLog_iff {M : Type*} [CommMonoid M] {R : Type u}
    [CommRing R] (α : M →* R) (𝔮 : Spec (.of R)) (m : M) :
    m ∈ (Spec (.of R)).katoFanMap (specPreLog α) 𝔮 ↔ α m ∈ 𝔮.asIdeal := by
  rw [Scheme.mem_katoFanMap_iff, specPreLog_apply]
  have h1 : 𝔮 ∈ (Spec (.of R)).basicOpen ((Scheme.ΓSpecIso (.of R)).inv.hom (α m)) ↔
      (𝔮 : PrimeSpectrum R) ∈ PrimeSpectrum.basicOpen (α m) :=
    Iff.of_eq (congrArg (fun U : Opens (PrimeSpectrum R) ↦ (𝔮 : PrimeSpectrum R) ∈ U)
      (basicOpen_eq_of_affine (R := .of R) (α m)))
  exact (not_congr (h1.trans (PrimeSpectrum.mem_basicOpen (α m) 𝔮))).trans Classical.not_not

/-- Tautological global chart `Multiplicative P →* Γ(Spec (.of (AddMonoidAlgebra R P)), ⊤)` sending
`m ↦ single m.toAdd 1`. -/
noncomputable def addMonoidAlgebraChart (R : Type u) [CommRing R] (P : Type v) [AddCommMonoid P] :
    Multiplicative P →* Γ(Spec (.of (AddMonoidAlgebra R P)), ⊤) :=
  specPreLog (AddMonoidAlgebra.of R P)

/-- Definitional unfolding of `AlgebraicGeometry.addMonoidAlgebraChart`. -/
theorem addMonoidAlgebraChart_def (R : Type u) [CommRing R] (P : Type v) [AddCommMonoid P] :
    addMonoidAlgebraChart R P = specPreLog (AddMonoidAlgebra.of R P) := rfl

/-- Pointwise evaluation of `AlgebraicGeometry.addMonoidAlgebraChart`. -/
@[simp, grind =] theorem addMonoidAlgebraChart_apply (R : Type u) [CommRing R] (P : Type v)
    [AddCommMonoid P] (m : Multiplicative P) :
    addMonoidAlgebraChart R P m =
      (Scheme.ΓSpecIso (.of (AddMonoidAlgebra R P))).inv.hom
        (AddMonoidAlgebra.single m.toAdd (1 : R)) := rfl

/-- Membership in the Kato fan image of `𝔮` under `AlgebraicGeometry.addMonoidAlgebraChart R P`. -/
@[grind =] theorem mem_katoFanMap_addMonoidAlgebraChart_iff (R : Type u) [CommRing R]
    (P : Type v) [AddCommMonoid P] (𝔮 : Spec (.of (AddMonoidAlgebra R P))) (m : Multiplicative P) :
    m ∈ (Spec (.of (AddMonoidAlgebra R P))).katoFanMap (addMonoidAlgebraChart R P) 𝔮 ↔
      AddMonoidAlgebra.single m.toAdd (1 : R) ∈ 𝔮.asIdeal :=
  mem_katoFanMap_specPreLog_iff (AddMonoidAlgebra.of R P) 𝔮 m

/-- Naturality of `katoFanMap` on affine monoid schemes along `φ : P₁ →+ P₂`. -/
theorem katoFanMap_addMonoidAlgebraChart_specMap (R : Type u) [CommRing R]
    {P₁ P₂ : Type v} [AddCommMonoid P₁] [AddCommMonoid P₂] (φ : P₁ →+ P₂)
    (𝔮 : Spec (.of (AddMonoidAlgebra R P₂))) :
    (Spec (.of (AddMonoidAlgebra R P₁))).katoFanMap (addMonoidAlgebraChart R P₁)
        (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom R φ)) 𝔮) =
      KatoSpectrum.comap φ.toMultiplicative
        ((Spec (.of (AddMonoidAlgebra R P₂))).katoFanMap (addMonoidAlgebraChart R P₂) 𝔮) := by
  rw [Scheme.katoFanMap_apply_hom, Scheme.comap_katoFanMap_apply]; congr 2
  refine MonoidHom.ext fun m ↦ ?_
  change ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra R P₁))).inv ≫
    (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom R φ))).appTop).hom
      (AddMonoidAlgebra.single m.toAdd 1) =
    (Scheme.ΓSpecIso (.of (AddMonoidAlgebra R P₂))).inv.hom
      (AddMonoidAlgebra.single (φ m.toAdd) 1)
  rw [← Scheme.ΓSpecIso_inv_naturality, CommRingCat.hom_comp, RingHom.comp_apply]
  change (Scheme.ΓSpecIso (.of (AddMonoidAlgebra R P₂))).inv.hom
    (AddMonoidAlgebra.mapDomainRingHom R φ (AddMonoidAlgebra.single m.toAdd 1)) = _
  simp

/-- Bundled continuous-map naturality of `katoFanMap` on affine monoid schemes along `φ : P₁ →+ P₂`.
-/
theorem comap_comp_katoFanMap_addMonoidAlgebraChart (R : Type u) [CommRing R]
    {P₁ P₂ : Type v} [AddCommMonoid P₁] [AddCommMonoid P₂] (φ : P₁ →+ P₂) :
    (KatoSpectrum.comap φ.toMultiplicative).comp
        ((Spec (.of (AddMonoidAlgebra R P₂))).katoFanMap (addMonoidAlgebraChart R P₂)) =
      ((Spec (.of (AddMonoidAlgebra R P₁))).katoFanMap (addMonoidAlgebraChart R P₁)).comp
        ⟨Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom R φ)),
          (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom R φ))).continuous⟩ := by
  ext 𝔮 m; exact SetLike.ext_iff.mp (katoFanMap_addMonoidAlgebraChart_specMap R φ 𝔮).symm m

/-- **Group-ring torus triviality**: for any additive commutative group `G`, `katoFanMap` on
`Spec (.of (AddMonoidAlgebra R G))` sends every point to `KatoSpectrum.empty`. -/
@[simp, grind =] theorem katoFanMap_addMonoidAlgebraChart_eq_empty_of_addCommGroup (R : Type u)
    [CommRing R] (G : Type v) [AddCommGroup G] (𝔮 : Spec (.of (AddMonoidAlgebra R G))) :
    (Spec (.of (AddMonoidAlgebra R G))).katoFanMap (addMonoidAlgebraChart R G) 𝔮 =
      KatoSpectrum.empty := KatoSpectrum.eq_empty_of_forall_isUnit Group.isUnit _

/-- Prime-ideal section `KatoSpectrum (Multiplicative P) → Spec (.of (AddMonoidAlgebra R P))`
attached to `𝔮₀ : PrimeSpectrum R` via `𝔭.indicatorHom (R ⧸ 𝔮₀.asIdeal)`. -/
noncomputable def addMonoidAlgebraKatoSection {R : Type u} [CommRing R] {P : Type v}
    [AddCommMonoid P] (𝔮₀ : PrimeSpectrum R) (𝔭 : KatoSpectrum (Multiplicative P)) :
    Spec (.of (AddMonoidAlgebra R P)) :=
  let _ : 𝔮₀.asIdeal.IsPrime := 𝔮₀.isPrime
  PrimeSpectrum.comap
    (AddMonoidAlgebra.lift R (R ⧸ 𝔮₀.asIdeal) P (𝔭.indicatorHom (R ⧸ 𝔮₀.asIdeal))).toRingHom
    ⟨⊥, ⟨bot_ne_top, fun hab ↦ mul_eq_zero.mp (Ideal.mem_bot.mp hab)⟩⟩

/-- Definitional unfolding of `AlgebraicGeometry.addMonoidAlgebraKatoSection`. -/
theorem addMonoidAlgebraKatoSection_def {R : Type u} [CommRing R] {P : Type v} [AddCommMonoid P]
    (𝔮₀ : PrimeSpectrum R) (𝔭 : KatoSpectrum (Multiplicative P)) :
    addMonoidAlgebraKatoSection 𝔮₀ 𝔭 =
      (let _ : 𝔮₀.asIdeal.IsPrime := 𝔮₀.isPrime
       PrimeSpectrum.comap
         (AddMonoidAlgebra.lift R (R ⧸ 𝔮₀.asIdeal) P (𝔭.indicatorHom (R ⧸ 𝔮₀.asIdeal))).toRingHom
         ⟨⊥, ⟨bot_ne_top, fun hab ↦ mul_eq_zero.mp (Ideal.mem_bot.mp hab)⟩⟩) := rfl

/-- Evaluating `katoFanMap (addMonoidAlgebraChart R P)` on `addMonoidAlgebraKatoSection 𝔮₀ 𝔭`
recovers `𝔭`. -/
@[simp, grind =] theorem katoFanMap_addMonoidAlgebraKatoSection {R : Type u} [CommRing R]
    {P : Type v} [AddCommMonoid P] (𝔮₀ : PrimeSpectrum R) (𝔭 : KatoSpectrum (Multiplicative P)) :
    (Spec (.of (AddMonoidAlgebra R P))).katoFanMap (addMonoidAlgebraChart R P)
        (addMonoidAlgebraKatoSection 𝔮₀ 𝔭) = 𝔭 := by
  let _ : 𝔮₀.asIdeal.IsPrime := 𝔮₀.isPrime
  ext m; rw [mem_katoFanMap_addMonoidAlgebraChart_iff]
  have hmem : AddMonoidAlgebra.single m.toAdd (1 : R) ∈
      (addMonoidAlgebraKatoSection 𝔮₀ 𝔭).asIdeal ↔ 𝔭.indicatorHom (R ⧸ 𝔮₀.asIdeal) m = 0 := by
    simp [addMonoidAlgebraKatoSection]
  rw [hmem]
  by_cases hm : m ∈ 𝔭
  · simp [hm]
  · simp [hm]

/-- **Surjectivity of the Kato fan characteristic map on affine monoid schemes**: over any
nontrivial commutative ring `R`, `(Spec (.of (AddMonoidAlgebra R P))).katoFanMap` for
`addMonoidAlgebraChart R P` is surjective for every additive commutative monoid `P`. -/
theorem surjective_katoFanMap_addMonoidAlgebraChart (R : Type u) [CommRing R] [Nontrivial R]
    (P : Type v) [AddCommMonoid P] :
    Function.Surjective
      ((Spec (.of (AddMonoidAlgebra R P))).katoFanMap (addMonoidAlgebraChart R P)) := by
  obtain ⟨𝔮₀⟩ := (inferInstance : Nonempty (PrimeSpectrum R))
  exact Function.RightInverse.surjective (katoFanMap_addMonoidAlgebraKatoSection 𝔮₀)

/-- Over any field `K`, the generic point and closed origin of `𝔸¹_K = Spec (K[ℕ])` constructed via
`addMonoidAlgebraKatoSection` are distinct points separated by `katoFanMap`. -/
theorem addMonoidAlgebraKatoSection_empty_ne_maximalIdeal (K : Type u) [Field K] :
    addMonoidAlgebraKatoSection (P := ℕ) (default : PrimeSpectrum K) KatoSpectrum.empty ≠
      addMonoidAlgebraKatoSection (P := ℕ) (default : PrimeSpectrum K)
        KatoSpectrum.maximalIdeal := by
  intro h
  have himg := congrArg
    ((Spec (.of (AddMonoidAlgebra K ℕ))).katoFanMap (addMonoidAlgebraChart K ℕ)) h
  rw [katoFanMap_addMonoidAlgebraKatoSection, katoFanMap_addMonoidAlgebraKatoSection] at himg
  exact KatoSpectrum.empty_ne_maximalIdeal_multiplicative_nat himg

/-- **Scheme-level hollow logarithmic structure**: for every nonempty scheme `S` and `r : ℕ`, the
global hollow chart `HollowLogMonoid.hollowLogHom Γ(S, ⊤) r` is a Kato logarithmic structure. -/
theorem Scheme.isLogStructure_hollowLogHom (S : Scheme.{u}) [hS : Nonempty S] (r : ℕ) :
    (HollowLogMonoid.hollowLogHom Γ(S, ⊤) r).IsLogStructure := by
  obtain ⟨x⟩ := hS
  have : Nontrivial Γ(S, ⊤) := (S.presheaf.germ ⊤ x trivial).hom.domain_nontrivial
  exact HollowLogMonoid.isLogStructure_hollowLogHom Γ(S, ⊤) r

/-- **Constant maximal-ideal Kato fan image of a hollow scheme**: for any scheme `S` and `r : ℕ`,
`S.katoFanMap (HollowLogMonoid.hollowLogHom Γ(S, ⊤) r)` maps every `x : S` to
`KatoSpectrum.maximalIdeal`. -/
@[simp, grind =] theorem Scheme.katoFanMap_hollowLogHom (S : Scheme.{u}) (r : ℕ) (x : S) :
    S.katoFanMap (HollowLogMonoid.hollowLogHom Γ(S, ⊤) r) x = KatoSpectrum.maximalIdeal := by
  ext m
  rw [Scheme.mem_katoFanMap_iff, KatoSpectrum.mem_maximalIdeal_iff, HollowLogMonoid.isUnit_iff]
  by_cases hm : m.exp = 0
  · have hm_eq : m = HollowLogMonoid.ofUnit m.unit := HollowLogMonoid.ext hm rfl
    rw [hm_eq, HollowLogMonoid.hollowLogHom_ofUnit, S.basicOpen_of_isUnit m.unit.isUnit]; simp
  · rw [HollowLogMonoid.hollowLogHom_eq_zero_of_exp_ne_zero hm, S.basicOpen_zero]; simp [hm]

/-- Whenever `0 < r`, the hollow Kato fan image of every `x : S` is distinct from
`KatoSpectrum.empty`. -/
theorem Scheme.katoFanMap_hollowLogHom_ne_empty (S : Scheme.{u}) {r : ℕ} (hr : 0 < r) (x : S) :
    S.katoFanMap (HollowLogMonoid.hollowLogHom Γ(S, ⊤) r) x ≠ KatoSpectrum.empty := by
  intro h
  have hmem : (HollowLogMonoid.stdGen ⟨0, hr⟩ : HollowLogMonoid Γ(S, ⊤) r) ∈
      S.katoFanMap (HollowLogMonoid.hollowLogHom Γ(S, ⊤) r) x := by
    rw [S.katoFanMap_hollowLogHom, KatoSpectrum.mem_maximalIdeal_iff]
    exact HollowLogMonoid.not_isUnit_stdGen ⟨0, hr⟩
  exact KatoSpectrum.notMem_empty _ (h ▸ hmem)

end AffineAndHollowSchemes

end AlgebraicGeometry

end SchemeKatoFan
