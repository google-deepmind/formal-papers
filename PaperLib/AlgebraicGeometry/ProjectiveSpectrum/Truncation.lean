module

public import PaperLib.AlgebraicGeometry.ProjectiveSpectrum.PartialMap
public import PaperLib.AlgebraicGeometry.ProjectiveSpectrum.Saturation
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import TauCeti.RingTheory.GradedAlgebra.Subalgebra

/-!
# Eventual Graded Equivalence and Canonical Projective Truncation Isomorphisms

Any graded ring homomorphism `f : 𝒜 →+*ᵍ ℬ` surjective in all degrees `n ≥ d₀` satisfies
`ℬ₊ ≤ √(f(𝒜₊) B)` and induces a closed immersion `Proj ℬ ⟶ Proj 𝒜`, while any graded ring
homomorphism bijective in all degrees `n ≥ d₀` induces a scheme isomorphism `Proj ℬ ≅ Proj 𝒜`.
Specializing to the `d₀`-truncated graded subring `A_{≥ d₀}^• = A_0 ⊕ ⨁_{n ≥ d₀} A_n` yields the
canonical degree-truncation isomorphism `Proj 𝒜 ≅ Proj (GradedRing.truncatedGrade 𝒜 d₀)` over
`Spec (𝒜 0)`. Over `ℚ[X]` at cutoff `d₀ = 2`, the unradicalized ideal containment fails while the
radical containment holds and yields a global scheme isomorphism.

## Main declarations

- `HomogeneousLocalization.Away.equivOfEventuallyBijective`,
  `AlgebraicGeometry.Proj.isClosedImmersion_mapOfIrrelevantLERadical_of_eventually_surjective`,
  `AlgebraicGeometry.Proj.isIso_mapOfIrrelevantLERadical_of_eventually_bijective`,
  `AlgebraicGeometry.Proj.isoOfEventuallyBijective`: eventual surjectivity closed immersions and
  eventual bijectivity isomorphisms.
- `GradedRing.truncatedSubring`, `GradedRing.truncatedGrade`, `GradedRing.truncatedInclusion`,
  `GradedRing.truncatedZeroRingEquiv`, `GradedAlgebra.truncatedSubalgebra`,
  `GradedAlgebra.truncatedSubmodule`, `AlgebraicGeometry.Proj.truncatedIso`: degree-truncated
  graded subrings/subalgebras and the canonical scheme isomorphism.
- `AlgebraicGeometry.Proj.ratPolyTruncatedTwoWitness`: strict radical functoriality witness on
  `ℚ[X]` at cutoff `d₀ = 2`.
-/

public section

open CategoryTheory AlgebraicGeometry HomogeneousLocalization DirectSum

universe u

/-! ### Eventual Surjectivity Closed Immersions and Eventual Bijectivity Isomorphisms -/

section Eventual

variable {A B σ τ : Type*} [CommRing A] [CommRing B]
  [SetLike σ A] [AddSubgroupClass σ A] [SetLike τ B] [AddSubgroupClass τ B]
  {𝒜 : ℕ → σ} {ℬ : ℕ → τ} [GradedRing 𝒜] [GradedRing ℬ]

/-- If `f : 𝒜 →+*ᵍ ℬ` is surjective in all degrees `n ≥ d₀`, then `ℬ₊ ≤ ((𝒜₊).map f).radical`. -/
theorem HomogeneousIdeal.irrelevant_le_radical_map_of_eventually_surjective
    (f : 𝒜 →+*ᵍ ℬ) (d₀ : ℕ) (hf : ∀ n ≥ d₀, Function.Surjective (f.gradedAddHom n)) :
    HomogeneousIdeal.irrelevant ℬ ≤ ((HomogeneousIdeal.irrelevant 𝒜).map f).radical := by
  rw [HomogeneousIdeal.irrelevant_le]
  intro k hk b hb
  let r := max d₀ 1
  have hrk : d₀ ≤ r * k := (le_max_left d₀ 1).trans (Nat.le_mul_of_pos_right r hk)
  have hrk_pos : 0 < r * k := Nat.mul_pos (le_max_right d₀ 1) hk
  have hbr : b ^ r ∈ ℬ (r * k) := by rw [← smul_eq_mul]; exact SetLike.pow_mem_graded r hb
  obtain ⟨⟨a, ha⟩, hab⟩ := hf (r * k) hrk ⟨b ^ r, hbr⟩
  have hab' : f a = b ^ r := congrArg Subtype.val hab
  refine ⟨r, ?_⟩
  rw [← hab']
  exact Ideal.mem_map_of_mem _ (HomogeneousIdeal.mem_irrelevant_of_mem 𝒜 hrk_pos ha)

namespace HomogeneousLocalization.Away

/-- **Eventual surjectivity on homogeneous localizations.** If `f : 𝒜 →+*ᵍ ℬ` is surjective in
every degree `n ≥ d₀`, then `Away.map f a` is surjective for every `a ∈ 𝒜 m` (`m > 0`). -/
theorem map_surjective_of_eventually_surjective (f : 𝒜 →+*ᵍ ℬ) (d₀ : ℕ)
    (hf : ∀ n ≥ d₀, Function.Surjective (f.gradedAddHom n))
    {m : ℕ} (hm : 0 < m) {a : A} (ha : a ∈ 𝒜 m) :
    Function.Surjective (Away.map f a) := by
  intro z
  obtain ⟨k, y, hy, rfl⟩ := Away.mk_surjective ℬ (Graded.map_mem f ha) z
  have hyd : y * f a ^ d₀ ∈ ℬ ((k + d₀) • m) := by
    rw [add_smul]
    exact SetLike.mul_mem_graded hy (SetLike.pow_mem_graded d₀ (Graded.map_mem f ha))
  have hdeg : d₀ ≤ (k + d₀) • m := by
    rw [smul_eq_mul]
    exact (Nat.le_add_left d₀ k).trans (Nat.le_mul_of_pos_right _ hm)
  obtain ⟨⟨x, hx⟩, hxy⟩ := hf ((k + d₀) • m) hdeg ⟨y * f a ^ d₀, hyd⟩
  have hxy' : f x = y * f a ^ d₀ := congrArg Subtype.val hxy
  refine ⟨Away.mk 𝒜 ha (k + d₀) x hx, ?_⟩
  rw [Away.map_mk]
  apply val_injective
  rw [Away.val_mk, Away.val_mk, hxy',
    Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  exact ⟨1, by simp only [OneMemClass.coe_one, one_mul, pow_add]; ring⟩

/-- **Eventual injectivity on homogeneous localizations.** If `f : 𝒜 →+*ᵍ ℬ` is injective in every
degree `n ≥ d₀`, then `Away.map f a` is injective for every `a ∈ 𝒜 m` (`m > 0`). -/
theorem map_injective_of_eventually_injective (f : 𝒜 →+*ᵍ ℬ) (d₀ : ℕ)
    (hf : ∀ n ≥ d₀, Function.Injective (f.gradedAddHom n))
    {m : ℕ} (hm : 0 < m) {a : A} (ha : a ∈ 𝒜 m) :
    Function.Injective (Away.map f a) := by
  rw [RingHom.injective_iff_ker_eq_bot, RingHom.ker_eq_bot_iff_eq_zero]
  intro z hz
  obtain ⟨k, x, hx, rfl⟩ := Away.mk_surjective 𝒜 ha z
  have hval : (Away.map f a (Away.mk 𝒜 ha k x hx)).val = (0 : Away ℬ (f a)).val := congrArg val hz
  rw [Away.map_mk, Away.val_mk, val_zero, ← Localization.mk_zero (1 : Submonoid.powers (f a)),
    Localization.mk_eq_mk_iff, Localization.r_iff_exists] at hval
  obtain ⟨⟨_, N, rfl⟩, hN⟩ := hval
  simp only [OneMemClass.coe_one, one_mul, mul_zero] at hN
  have hfx : f (a ^ (N + d₀) * x) = 0 := by
    rw [map_mul, map_pow, pow_add, mul_comm (f a ^ N), mul_assoc, hN, mul_zero]
  have hax_mem : a ^ (N + d₀) * x ∈ 𝒜 ((N + d₀ + k) • m) := by
    rw [add_smul]; exact SetLike.mul_mem_graded (SetLike.pow_mem_graded (N + d₀) ha) hx
  have hdeg : d₀ ≤ (N + d₀ + k) • m := by
    rw [smul_eq_mul]
    exact (by omega : d₀ ≤ N + d₀ + k).trans (Nat.le_mul_of_pos_right _ hm)
  have hax_zero : a ^ (N + d₀) * x = 0 :=
    congrArg Subtype.val <| hf ((N + d₀ + k) • m) hdeg
      (a₁ := ⟨a ^ (N + d₀) * x, hax_mem⟩) (a₂ := 0) (Subtype.ext (by simpa using hfx))
  apply val_injective
  rw [Away.val_mk, val_zero, ← Localization.mk_zero (1 : Submonoid.powers a),
    Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  exact ⟨⟨a ^ (N + d₀), N + d₀, rfl⟩, by simp [hax_zero]⟩

/-- **Eventual bijectivity on homogeneous localizations.** If `f : 𝒜 →+*ᵍ ℬ` is bijective in every
degree `n ≥ d₀`, then `Away.map f a` is bijective for every `a ∈ 𝒜 m` (`m > 0`). -/
theorem map_bijective_of_eventually_bijective (f : 𝒜 →+*ᵍ ℬ) (d₀ : ℕ)
    (hf : ∀ n ≥ d₀, Function.Bijective (f.gradedAddHom n))
    {m : ℕ} (hm : 0 < m) {a : A} (ha : a ∈ 𝒜 m) :
    Function.Bijective (Away.map f a) :=
  ⟨map_injective_of_eventually_injective f d₀ (fun n hn ↦ (hf n hn).1) hm ha,
    map_surjective_of_eventually_surjective f d₀ (fun n hn ↦ (hf n hn).2) hm ha⟩

/-- The ring isomorphism `A_{(a)} ≃+* B_{(f a)}` induced by `f` bijective in all degrees `n ≥ d₀`,
for homogeneous `a ∈ 𝒜 m` of positive degree `m > 0`. -/
@[expose]
noncomputable def equivOfEventuallyBijective (f : 𝒜 →+*ᵍ ℬ) (d₀ : ℕ)
    (hf : ∀ n ≥ d₀, Function.Bijective (f.gradedAddHom n))
    {m : ℕ} (hm : 0 < m) (a : A) (ha : a ∈ 𝒜 m) :
    Away 𝒜 a ≃+* Away ℬ (f a) :=
  RingEquiv.ofBijective (Away.map f a) (map_bijective_of_eventually_bijective f d₀ hf hm ha)

/-- Definitional unfolding of `HomogeneousLocalization.Away.equivOfEventuallyBijective`. -/
theorem equivOfEventuallyBijective_def (f : 𝒜 →+*ᵍ ℬ) (d₀ : ℕ)
    (hf : ∀ n ≥ d₀, Function.Bijective (f.gradedAddHom n))
    {m : ℕ} (hm : 0 < m) (a : A) (ha : a ∈ 𝒜 m) :
    equivOfEventuallyBijective f d₀ hf hm a ha =
      RingEquiv.ofBijective (Away.map f a)
        (map_bijective_of_eventually_bijective f d₀ hf hm ha) := rfl

/-- Evaluation formula for `equivOfEventuallyBijective`: it agrees pointwise with `Away.map f a`. -/
@[simp, grind =]
theorem equivOfEventuallyBijective_apply (f : 𝒜 →+*ᵍ ℬ) (d₀ : ℕ)
    (hf : ∀ n ≥ d₀, Function.Bijective (f.gradedAddHom n))
    {m : ℕ} (hm : 0 < m) (a : A) (ha : a ∈ 𝒜 m) (z : Away 𝒜 a) :
    equivOfEventuallyBijective f d₀ hf hm a ha z = Away.map f a z := rfl

/-- The underlying ring homomorphism of `equivOfEventuallyBijective` is `Away.map f a`. -/
theorem toRingHom_equivOfEventuallyBijective (f : 𝒜 →+*ᵍ ℬ) (d₀ : ℕ)
    (hf : ∀ n ≥ d₀, Function.Bijective (f.gradedAddHom n))
    {m : ℕ} (hm : 0 < m) (a : A) (ha : a ∈ 𝒜 m) :
    (equivOfEventuallyBijective f d₀ hf hm a ha).toRingHom = Away.map f a := rfl

end HomogeneousLocalization.Away

end Eventual

namespace AlgebraicGeometry.Proj

section EventualScheme

variable {A B σ τ : Type u} [CommRing A] [CommRing B]
  [SetLike σ A] [AddSubgroupClass σ A] [SetLike τ B] [AddSubgroupClass τ B]
  {𝒜 : ℕ → σ} {ℬ : ℕ → τ} [GradedRing 𝒜] [GradedRing ℬ]

private lemma chart_resLE_mapOfIrrelevantLERadical (f : 𝒜 →+*ᵍ ℬ)
    (hf : HomogeneousIdeal.irrelevant ℬ ≤ ((HomogeneousIdeal.irrelevant 𝒜).map f).radical)
    {m : ℕ} (hm : 0 < m) (s : A) (hs : s ∈ 𝒜 m) :
    (basicOpenIsoSpec ℬ (f s) (Graded.map_mem f hs) hm).inv ≫
        (mapOfIrrelevantLERadical f hf).resLE (basicOpen 𝒜 s) (basicOpen ℬ (f s))
          (mapOfIrrelevantLERadical_preimage_basicOpen f hf s).ge ≫
          (basicOpenIsoSpec 𝒜 s hs hm).hom =
      Spec.map (CommRingCat.ofHom (Away.map f s)) := by
  rw [← cancel_mono (awayι 𝒜 s hs hm), ← awayι_mapOfIrrelevantLERadical f hf hm s hs,
    ← basicOpenIsoSpec_inv_ι, ← basicOpenIsoSpec_inv_ι, Category.assoc, Category.assoc,
    Iso.hom_inv_id_assoc, Scheme.Hom.resLE_comp_ι, Category.assoc]

/-- **Eventual surjectivity yields a closed immersion.** If `f : 𝒜 →+*ᵍ ℬ` is surjective in every
degree `n ≥ d₀`, then `Proj.mapOfIrrelevantLERadical f hrad : Proj ℬ ⟶ Proj 𝒜` is a closed
immersion. -/
theorem isClosedImmersion_mapOfIrrelevantLERadical_of_eventually_surjective
    (f : 𝒜 →+*ᵍ ℬ) (d₀ : ℕ) (hf : ∀ n ≥ d₀, Function.Surjective (f.gradedAddHom n))
    (hrad : HomogeneousIdeal.irrelevant ℬ ≤ ((HomogeneousIdeal.irrelevant 𝒜).map f).radical :=
      HomogeneousIdeal.irrelevant_le_radical_map_of_eventually_surjective f d₀ hf) :
    IsClosedImmersion (mapOfIrrelevantLERadical f hrad) := by
  have hU : ⨆ s : Σ i : ℕ+, 𝒜 i, basicOpen 𝒜 (s.2 : A) = ⊤ :=
    (iSup_congr fun s ↦ (opensRange_awayι 𝒜 _ s.2.property s.1.pos).symm).trans
      (affineOpenCover 𝒜).openCover.iSup_opensRange
  refine IsZariskiLocalAtTarget.of_iSup_eq_top _ hU fun ⟨i, s, hs⟩ ↦ ?_
  rw [← Scheme.Hom.resLE_eq_morphismRestrict,
    Scheme.Hom.resLE_congr (e₁ := rfl)
      (e₂ := mapOfIrrelevantLERadical_preimage_basicOpen f hrad s)
      (P := @IsClosedImmersion)]
  have hspec := IsClosedImmersion.spec_of_surjective (CommRingCat.ofHom (Away.map f s))
    (Away.map_surjective_of_eventually_surjective f d₀ hf i.pos hs)
  rw [← chart_resLE_mapOfIrrelevantLERadical f hrad i.pos s hs,
    MorphismProperty.cancel_left_of_respectsIso (P := @IsClosedImmersion),
    MorphismProperty.cancel_right_of_respectsIso (P := @IsClosedImmersion)] at hspec
  exact hspec

/-- Variant of `isClosedImmersion_mapOfIrrelevantLERadical_of_eventually_surjective` phrased using
set-level surjectivity `∀ n ≥ d₀, (ℬ n : Set B) ⊆ f '' (𝒜 n)`. -/
theorem isClosedImmersion_mapOfIrrelevantLERadical_of_grade_subset_image
    (f : 𝒜 →+*ᵍ ℬ) (d₀ : ℕ) (hf : ∀ n ≥ d₀, (ℬ n : Set B) ⊆ f '' (𝒜 n))
    (hrad : HomogeneousIdeal.irrelevant ℬ ≤ ((HomogeneousIdeal.irrelevant 𝒜).map f).radical :=
      HomogeneousIdeal.irrelevant_le_radical_map_of_eventually_surjective f d₀ fun n hn ⟨b, hb⟩ ↦ by
        obtain ⟨a, ha, rfl⟩ := hf n hn hb; exact ⟨⟨a, ha⟩, rfl⟩) :
    IsClosedImmersion (mapOfIrrelevantLERadical f hrad) :=
  isClosedImmersion_mapOfIrrelevantLERadical_of_eventually_surjective f d₀
    (fun n hn ⟨b, hb⟩ ↦ by obtain ⟨a, ha, rfl⟩ := hf n hn hb; exact ⟨⟨a, ha⟩, rfl⟩) hrad

/-- **Eventual bijectivity yields an isomorphism of schemes.** If `f : 𝒜 →+*ᵍ ℬ` is bijective in
every degree `n ≥ d₀`, then `Proj.mapOfIrrelevantLERadical f hrad : Proj ℬ ⟶ Proj 𝒜` is an
isomorphism of schemes. -/
theorem isIso_mapOfIrrelevantLERadical_of_eventually_bijective
    (f : 𝒜 →+*ᵍ ℬ) (d₀ : ℕ) (hf : ∀ n ≥ d₀, Function.Bijective (f.gradedAddHom n))
    (hrad : HomogeneousIdeal.irrelevant ℬ ≤ ((HomogeneousIdeal.irrelevant 𝒜).map f).radical :=
      HomogeneousIdeal.irrelevant_le_radical_map_of_eventually_surjective f d₀
        fun n hn ↦ (hf n hn).2) :
    IsIso (mapOfIrrelevantLERadical f hrad) := by
  have hU : ⨆ s : Σ i : ℕ+, 𝒜 i, basicOpen 𝒜 (s.2 : A) = ⊤ :=
    (iSup_congr fun s ↦ (opensRange_awayι 𝒜 _ s.2.property s.1.pos).symm).trans
      (affineOpenCover 𝒜).openCover.iSup_opensRange
  change MorphismProperty.isomorphisms Scheme (mapOfIrrelevantLERadical f hrad)
  refine IsZariskiLocalAtTarget.of_iSup_eq_top _ hU fun ⟨i, s, hs⟩ ↦ ?_
  rw [← Scheme.Hom.resLE_eq_morphismRestrict,
    Scheme.Hom.resLE_congr (e₁ := rfl)
      (e₂ := mapOfIrrelevantLERadical_preimage_basicOpen f hrad s)
      (P := MorphismProperty.isomorphisms Scheme)]
  have hiso_ring : IsIso (CommRingCat.ofHom (Away.map f s)) :=
    (ConcreteCategory.isIso_iff_bijective (CommRingCat.ofHom (Away.map f s))).mpr
      (Away.map_bijective_of_eventually_bijective f d₀ hf i.pos hs)
  have hspec : MorphismProperty.isomorphisms Scheme (Spec.map (CommRingCat.ofHom (Away.map f s))) :=
    inferInstance
  rw [← chart_resLE_mapOfIrrelevantLERadical f hrad i.pos s hs,
    MorphismProperty.cancel_left_of_respectsIso (P := MorphismProperty.isomorphisms Scheme),
    MorphismProperty.cancel_right_of_respectsIso (P := MorphismProperty.isomorphisms Scheme)]
      at hspec
  exact hspec

/-- The canonical scheme isomorphism `Proj ℬ ≅ Proj 𝒜` induced by `f : 𝒜 →+*ᵍ ℬ` bijective in all
degrees `n ≥ d₀`. -/
@[expose]
noncomputable def isoOfEventuallyBijective (f : 𝒜 →+*ᵍ ℬ) (d₀ : ℕ)
    (hf : ∀ n ≥ d₀, Function.Bijective (f.gradedAddHom n)) : Proj ℬ ≅ Proj 𝒜 :=
  @asIso _ _ _ _
    (mapOfIrrelevantLERadical f
      (HomogeneousIdeal.irrelevant_le_radical_map_of_eventually_surjective f d₀
        fun n hn ↦ (hf n hn).2))
    (isIso_mapOfIrrelevantLERadical_of_eventually_bijective f d₀ hf)

/-- The forward morphism of `isoOfEventuallyBijective` is `mapOfIrrelevantLERadical`. -/
@[simp]
theorem isoOfEventuallyBijective_hom (f : 𝒜 →+*ᵍ ℬ) (d₀ : ℕ)
    (hf : ∀ n ≥ d₀, Function.Bijective (f.gradedAddHom n)) :
    (isoOfEventuallyBijective f d₀ hf).hom =
      mapOfIrrelevantLERadical f
        (HomogeneousIdeal.irrelevant_le_radical_map_of_eventually_surjective f d₀
          fun n hn ↦ (hf n hn).2) := rfl

/-- Chart compatibility for `isoOfEventuallyBijective` on standard affine opens `D₊(f a)`. -/
@[reassoc]
theorem awayι_isoOfEventuallyBijective_hom (f : 𝒜 →+*ᵍ ℬ) (d₀ : ℕ)
    (hf : ∀ n ≥ d₀, Function.Bijective (f.gradedAddHom n))
    {m : ℕ} (hm : 0 < m) (a : A) (ha : a ∈ 𝒜 m) :
    awayι ℬ (f a) (Graded.map_mem f ha) hm ≫ (isoOfEventuallyBijective f d₀ hf).hom =
      Spec.map (CommRingCat.ofHom (Away.map f a)) ≫ awayι 𝒜 a ha hm :=
  awayι_mapOfIrrelevantLERadical f
    (HomogeneousIdeal.irrelevant_le_radical_map_of_eventually_surjective f d₀
      fun n hn ↦ (hf n hn).2) hm a ha

/-- `isoOfEventuallyBijective` commutes with `toSpecZero` along `f.gradedZeroRingHom`. -/
@[reassoc]
theorem isoOfEventuallyBijective_hom_toSpecZero (f : 𝒜 →+*ᵍ ℬ) (d₀ : ℕ)
    (hf : ∀ n ≥ d₀, Function.Bijective (f.gradedAddHom n)) :
    (isoOfEventuallyBijective f d₀ hf).hom ≫ toSpecZero 𝒜 =
      toSpecZero ℬ ≫ Spec.map (CommRingCat.ofHom f.gradedZeroRingHom) :=
  mapOfIrrelevantLERadical_toSpecZero f
    (HomogeneousIdeal.irrelevant_le_radical_map_of_eventually_surjective f d₀
      fun n hn ↦ (hf n hn).2)

end EventualScheme

end AlgebraicGeometry.Proj

/-! ### Degree-Truncated Graded Subrings and Canonical Projective Truncation Isomorphism -/

namespace GradedRing

section TruncatedRing

variable {A σ : Type*} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]

/-- The `d₀`-truncated subring `A_{≥ d₀}^• = A_0 ⊕ ⨁_{n ≥ d₀} A_n` of an `ℕ`-graded commutative
ring `A`, consisting of elements whose homogeneous components vanish in degrees `0 < i < d₀`. -/
@[expose]
def truncatedSubring (𝒜 : ℕ → σ) [GradedRing 𝒜] (d₀ : ℕ) : Subring A where
  carrier := {x : A | ∀ i : ℕ, 0 < i → i < d₀ → (decompose 𝒜 x i : A) = 0}
  mul_mem' {x y} hx hy i hi0 hid := by
    classical
    rw [decompose_mul, coe_mul_apply 𝒜]
    refine Finset.sum_eq_zero fun pq hpq ↦ ?_
    have hpq_sum : pq.1 + pq.2 = i := (Finset.mem_filter.mp hpq).2
    rcases eq_or_ne pq.1 0 with h1 | h1
    · rw [(by omega : pq.2 = i), hy i hi0 hid, mul_zero]
    · rw [hx pq.1 (Nat.pos_of_ne_zero h1) (by omega), zero_mul]
  one_mem' i hi0 _ := decompose_of_mem_ne 𝒜 (SetLike.GradedOne.one_mem (A := 𝒜)) hi0.ne
  add_mem' {x y} hx hy i hi0 hid := by
    rw [← GradedRing.proj_apply, map_add, GradedRing.proj_apply, GradedRing.proj_apply,
      hx i hi0 hid, hy i hi0 hid, add_zero]
  zero_mem' := by simp
  neg_mem' {x} hx i hi0 hid := by
    rw [← GradedRing.proj_apply, map_neg, GradedRing.proj_apply, hx i hi0 hid, neg_zero]

/-- Definitional unfolding of the carrier of `GradedRing.truncatedSubring`. -/
theorem truncatedSubring_def (𝒜 : ℕ → σ) [GradedRing 𝒜] (d₀ : ℕ) :
    (truncatedSubring 𝒜 d₀ : Set A) =
      {x : A | ∀ i : ℕ, 0 < i → i < d₀ → (decompose 𝒜 x i : A) = 0} := rfl

/-- Membership characterization for `GradedRing.truncatedSubring`. -/
@[grind =]
theorem mem_truncatedSubring_iff (𝒜 : ℕ → σ) [GradedRing 𝒜] (d₀ : ℕ) (x : A) :
    x ∈ truncatedSubring 𝒜 d₀ ↔ ∀ i : ℕ, 0 < i → i < d₀ → (decompose 𝒜 x i : A) = 0 := Iff.rfl

/-- Every degree-zero element of `A` belongs to `GradedRing.truncatedSubring 𝒜 d₀`. -/
theorem mem_truncatedSubring_of_mem_zero (𝒜 : ℕ → σ) [GradedRing 𝒜] (d₀ : ℕ) {x : A}
    (hx : x ∈ 𝒜 0) : x ∈ truncatedSubring 𝒜 d₀ := fun _ hi0 _ ↦
  decompose_of_mem_ne 𝒜 hx hi0.ne

/-- Every homogeneous element of degree `n ≥ d₀` belongs to `GradedRing.truncatedSubring 𝒜 d₀`. -/
theorem mem_truncatedSubring_of_mem_ge (𝒜 : ℕ → σ) [GradedRing 𝒜] {d₀ n : ℕ} (hn : d₀ ≤ n)
    {x : A} (hx : x ∈ 𝒜 n) : x ∈ truncatedSubring 𝒜 d₀ := fun _ _ hid ↦
  decompose_of_mem_ne 𝒜 hx (by omega)

/-- The `d₀`-truncated subring is homogeneous in `A`. -/
theorem isHomogeneous_truncatedSubring (𝒜 : ℕ → σ) [GradedRing 𝒜] (d₀ : ℕ) :
    SetLike.IsHomogeneous 𝒜 (truncatedSubring 𝒜 d₀) := by
  intro j x hx i hi0 hid
  by_cases hij : j = i
  · subst hij; rw [hx j hi0 hid]; simp
  · exact decompose_of_mem_ne 𝒜 (SetLike.coe_mem _) hij

/-- The induced `ℕ`-grading on `GradedRing.truncatedSubring 𝒜 d₀`. -/
@[expose]
def truncatedGrade (𝒜 : ℕ → σ) [GradedRing 𝒜] (d₀ : ℕ) (n : ℕ) :
    AddSubgroup (truncatedSubring 𝒜 d₀) :=
  (AddSubgroup.ofClass (𝒜 n)).comap (truncatedSubring 𝒜 d₀).subtype.toAddMonoidHom

/-- Definitional unfolding of `GradedRing.truncatedGrade`. -/
theorem truncatedGrade_def (𝒜 : ℕ → σ) [GradedRing 𝒜] (d₀ n : ℕ) :
    truncatedGrade 𝒜 d₀ n =
      (AddSubgroup.ofClass (𝒜 n)).comap (truncatedSubring 𝒜 d₀).subtype.toAddMonoidHom := rfl

/-- Membership characterization for `GradedRing.truncatedGrade`. -/
@[grind =]
theorem mem_truncatedGrade_iff (𝒜 : ℕ → σ) [GradedRing 𝒜] (d₀ n : ℕ)
    (x : truncatedSubring 𝒜 d₀) :
    x ∈ truncatedGrade 𝒜 d₀ n ↔ (x : A) ∈ 𝒜 n := Iff.rfl

/-- `truncatedGrade 𝒜 d₀ i` vanishes in the truncated intermediate degrees `0 < i < d₀`. -/
theorem truncatedGrade_eq_bot_of_pos_of_lt (𝒜 : ℕ → σ) [GradedRing 𝒜] {d₀ i : ℕ}
    (hi0 : 0 < i) (hid : i < d₀) : truncatedGrade 𝒜 d₀ i = ⊥ := by
  ext x
  rw [mem_truncatedGrade_iff, AddSubgroup.mem_bot]
  refine ⟨fun hx ↦ Subtype.ext ?_, fun hx ↦ by rw [hx]; exact ZeroMemClass.zero_mem _⟩
  rw [← decompose_of_mem_same 𝒜 hx]
  exact x.property i hi0 hid

/-- Graded-monoid instance on `truncatedGrade 𝒜 d₀`. -/
instance instGradedMonoidTruncatedGrade (𝒜 : ℕ → σ) [GradedRing 𝒜] (d₀ : ℕ) :
    SetLike.GradedMonoid (truncatedGrade 𝒜 d₀) where
  one_mem := SetLike.GradedOne.one_mem (A := 𝒜)
  mul_mem _ _ _ _ hx hy := SetLike.GradedMul.mul_mem (A := 𝒜) hx hy

/-- `truncatedSubring 𝒜 d₀` inherits a canonical `ℕ`-graded ring structure. -/
noncomputable instance instGradedRingTruncatedGrade (𝒜 : ℕ → σ) [GradedRing 𝒜] (d₀ : ℕ) :
    GradedRing (truncatedGrade 𝒜 d₀) := by
  let 𝒜' : ℕ → Submodule ℤ A := fun n ↦ (AddSubgroup.ofClass (𝒜 n)).toIntSubmodule
  let _ : DirectSum.Decomposition 𝒜' :=
    { decompose' := decompose 𝒜
      left_inv := Decomposition.left_inv (ℳ := 𝒜)
      right_inv := Decomposition.right_inv (ℳ := 𝒜) }
  let 𝒩 : ℕ → Submodule ℤ (truncatedSubring 𝒜 d₀) :=
    fun n ↦ (truncatedGrade 𝒜 d₀ n).toIntSubmodule
  have hInt : DirectSum.IsInternal (truncatedGrade 𝒜 d₀) :=
    TauCeti.DirectSum.isInternal_comap 𝒜' 𝒩
      (truncatedSubring 𝒜 d₀).subtype.toAddMonoidHom.toIntLinearMap Subtype.val_injective
      (fun _ _ ↦ Iff.rfl)
      (fun i x ↦ ⟨⟨(decompose 𝒜 (x : A) i : A),
        isHomogeneous_truncatedSubring 𝒜 d₀ i x.property⟩, rfl⟩)
  exact { hInt.chooseDecomposition with }

/-- The canonical degree-preserving inclusion homomorphism `A_{≥ d₀}^• hookrightarrow A`. -/
@[expose]
def truncatedInclusion (𝒜 : ℕ → σ) [GradedRing 𝒜] (d₀ : ℕ) :
    truncatedGrade 𝒜 d₀ →+*ᵍ 𝒜 where
  __ := (truncatedSubring 𝒜 d₀).subtype
  map_mem hx := hx

/-- Definitional unfolding of `GradedRing.truncatedInclusion`. -/
theorem truncatedInclusion_def (𝒜 : ℕ → σ) [GradedRing 𝒜] (d₀ : ℕ) :
    truncatedInclusion 𝒜 d₀ =
      { __ := (truncatedSubring 𝒜 d₀).subtype, map_mem := fun hx ↦ hx } := rfl

/-- Evaluation formula for `GradedRing.truncatedInclusion`: it acts as subtype coercion. -/
@[simp, grind =]
theorem truncatedInclusion_apply (𝒜 : ℕ → σ) [GradedRing 𝒜] (d₀ : ℕ)
    (x : truncatedSubring 𝒜 d₀) : truncatedInclusion 𝒜 d₀ x = (x : A) := rfl

/-- Homogeneous decomposition in `truncatedGrade 𝒜 d₀` agrees with decomposition in `𝒜`. -/
@[simp]
theorem coe_decompose_truncatedGrade (𝒜 : ℕ → σ) [GradedRing 𝒜] (d₀ : ℕ)
    (x : truncatedSubring 𝒜 d₀) (n : ℕ) :
    ((decompose (truncatedGrade 𝒜 d₀) x n : truncatedSubring 𝒜 d₀) : A) =
      (decompose 𝒜 (x : A) n : A) :=
  (truncatedInclusion 𝒜 d₀).map_directSumDecompose

/-- The graded inclusion `truncatedInclusion 𝒜 d₀` is bijective in every degree `n ≥ d₀`. -/
theorem bijective_truncatedInclusion_gradedAddHom (𝒜 : ℕ → σ) [GradedRing 𝒜] (d₀ : ℕ)
    {n : ℕ} (hn : d₀ ≤ n) :
    Function.Bijective ((truncatedInclusion 𝒜 d₀).gradedAddHom n) := by
  refine ⟨fun x y hxy ↦ ?_, fun y ↦ ?_⟩
  · have hval : (x.val : A) = (y.val : A) := by simpa using congrArg Subtype.val hxy
    exact Subtype.ext (Subtype.ext hval)
  · exact ⟨⟨⟨y.val, mem_truncatedSubring_of_mem_ge 𝒜 hn y.property⟩, y.property⟩, rfl⟩

/-- The canonical ring isomorphism `(A_{≥ d₀}^•)_0 ≃+* A_0` on degree-zero components. -/
@[expose]
def truncatedZeroRingEquiv (𝒜 : ℕ → σ) [GradedRing 𝒜] (d₀ : ℕ) :
    truncatedGrade 𝒜 d₀ 0 ≃+* 𝒜 0 where
  toFun x := (truncatedInclusion 𝒜 d₀).gradedZeroRingHom x
  invFun y := ⟨⟨y.val, mem_truncatedSubring_of_mem_zero 𝒜 d₀ y.property⟩, y.property⟩
  left_inv _ := Subtype.ext (Subtype.ext rfl)
  right_inv _ := Subtype.ext rfl
  map_mul' := map_mul _
  map_add' := map_add _

/-- Definitional unfolding of `GradedRing.truncatedZeroRingEquiv`. -/
theorem truncatedZeroRingEquiv_def (𝒜 : ℕ → σ) [GradedRing 𝒜] (d₀ : ℕ)
    (x : truncatedGrade 𝒜 d₀ 0) :
    truncatedZeroRingEquiv 𝒜 d₀ x = (truncatedInclusion 𝒜 d₀).gradedZeroRingHom x := rfl

/-- Coercion of `truncatedZeroRingEquiv 𝒜 d₀ x` to `A` equals `(x.1 : A)`. -/
@[simp, grind =]
theorem coe_truncatedZeroRingEquiv_apply (𝒜 : ℕ → σ) [GradedRing 𝒜] (d₀ : ℕ)
    (x : truncatedGrade 𝒜 d₀ 0) :
    ((truncatedZeroRingEquiv 𝒜 d₀ x : 𝒜 0) : A) = (x.val : A) := rfl

/-- Coercion of `(truncatedZeroRingEquiv 𝒜 d₀).symm y` to `A` equals `(y : A)`. -/
@[simp, grind =]
theorem coe_truncatedZeroRingEquiv_symm_apply (𝒜 : ℕ → σ) [GradedRing 𝒜] (d₀ : ℕ)
    (y : 𝒜 0) :
    (((truncatedZeroRingEquiv 𝒜 d₀).symm y : truncatedGrade 𝒜 d₀ 0).val : A) = (y : A) := rfl

/-- The underlying ring homomorphism of `truncatedZeroRingEquiv` is
`(truncatedInclusion 𝒜 d₀).gradedZeroRingHom`. -/
theorem toRingHom_truncatedZeroRingEquiv (𝒜 : ℕ → σ) [GradedRing 𝒜] (d₀ : ℕ) :
    (truncatedZeroRingEquiv 𝒜 d₀).toRingHom = (truncatedInclusion 𝒜 d₀).gradedZeroRingHom := rfl

end TruncatedRing

end GradedRing

namespace GradedAlgebra

section TruncatedAlgebra

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]

/-- The `d₀`-truncated `R`-subalgebra `A_{≥ d₀}^• = A_0 ⊕ ⨁_{n ≥ d₀} A_n` of an `ℕ`-graded
commutative `R`-algebra `A`. -/
@[expose]
def truncatedSubalgebra (𝒜 : ℕ → Submodule R A) [GradedAlgebra 𝒜] (d₀ : ℕ) : Subalgebra R A where
  __ := GradedRing.truncatedSubring 𝒜 d₀
  algebraMap_mem' r := GradedRing.mem_truncatedSubring_of_mem_zero 𝒜 d₀ <| by
    rw [Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ r (SetLike.GradedOne.one_mem (A := 𝒜))

/-- The underlying subring of `GradedAlgebra.truncatedSubalgebra` is
`GradedRing.truncatedSubring`. -/
theorem truncatedSubalgebra_def (𝒜 : ℕ → Submodule R A) [GradedAlgebra 𝒜] (d₀ : ℕ) :
    (truncatedSubalgebra 𝒜 d₀).toSubring = GradedRing.truncatedSubring 𝒜 d₀ := rfl

/-- Membership characterization for `GradedAlgebra.truncatedSubalgebra`. -/
@[grind =]
theorem mem_truncatedSubalgebra_iff (𝒜 : ℕ → Submodule R A) [GradedAlgebra 𝒜] (d₀ : ℕ) (x : A) :
    x ∈ truncatedSubalgebra 𝒜 d₀ ↔ ∀ i : ℕ, 0 < i → i < d₀ → (decompose 𝒜 x i : A) = 0 := Iff.rfl

/-- The induced `ℕ`-grading by `R`-submodules on `GradedAlgebra.truncatedSubalgebra 𝒜 d₀`. -/
@[expose]
def truncatedSubmodule (𝒜 : ℕ → Submodule R A) [GradedAlgebra 𝒜] (d₀ : ℕ) :
    ℕ → Submodule R (truncatedSubalgebra 𝒜 d₀) :=
  (truncatedSubalgebra 𝒜 d₀).grading 𝒜

/-- Definitional unfolding of `GradedAlgebra.truncatedSubmodule`. -/
theorem truncatedSubmodule_def (𝒜 : ℕ → Submodule R A) [GradedAlgebra 𝒜] (d₀ n : ℕ) :
    truncatedSubmodule 𝒜 d₀ n = (truncatedSubalgebra 𝒜 d₀).grading 𝒜 n := rfl

/-- Membership characterization for `GradedAlgebra.truncatedSubmodule`. -/
@[grind =]
theorem mem_truncatedSubmodule_iff (𝒜 : ℕ → Submodule R A) [GradedAlgebra 𝒜] (d₀ n : ℕ)
    (x : truncatedSubalgebra 𝒜 d₀) :
    x ∈ truncatedSubmodule 𝒜 d₀ n ↔ (x : A) ∈ 𝒜 n :=
  Subalgebra.mem_grading_iff (truncatedSubalgebra 𝒜 d₀) 𝒜

/-- `truncatedSubalgebra 𝒜 d₀` is itself an `ℕ`-graded `R`-algebra. -/
noncomputable instance instGradedAlgebraTruncatedSubmodule
    (𝒜 : ℕ → Submodule R A) [GradedAlgebra 𝒜] (d₀ : ℕ) :
    GradedAlgebra (truncatedSubmodule 𝒜 d₀) :=
  Subalgebra.gradedAlgebra (GradedRing.isHomogeneous_truncatedSubring 𝒜 d₀)

/-- The canonical graded `R`-algebra inclusion `A_{≥ d₀}^• →ₐᵍ[R] A`. -/
@[expose]
def truncatedAlgInclusion (𝒜 : ℕ → Submodule R A) [GradedAlgebra 𝒜] (d₀ : ℕ) :
    truncatedSubmodule 𝒜 d₀ →ₐᵍ[R] 𝒜 where
  __ := (truncatedSubalgebra 𝒜 d₀).val
  map_mem hx := (mem_truncatedSubmodule_iff 𝒜 d₀ _ _).mp hx

/-- The underlying algebra homomorphism of `truncatedAlgInclusion` is `Subalgebra.val`. -/
theorem truncatedAlgInclusion_def (𝒜 : ℕ → Submodule R A) [GradedAlgebra 𝒜] (d₀ : ℕ) :
    (truncatedAlgInclusion 𝒜 d₀).toAlgHom = (truncatedSubalgebra 𝒜 d₀).val := rfl

/-- Evaluation formula for `GradedAlgebra.truncatedAlgInclusion`: it acts as subtype coercion. -/
@[simp, grind =]
theorem truncatedAlgInclusion_apply (𝒜 : ℕ → Submodule R A) [GradedAlgebra 𝒜] (d₀ : ℕ)
    (x : truncatedSubalgebra 𝒜 d₀) : truncatedAlgInclusion 𝒜 d₀ x = (x : A) := rfl

end TruncatedAlgebra

end GradedAlgebra

namespace AlgebraicGeometry.Proj

section TruncatedProj

variable {A σ : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]

/-- **Canonical degree-truncation isomorphism of projective spectra.** For any `ℕ`-graded
commutative ring `A` and cutoff `d₀ : ℕ`, the graded inclusion `A_{≥ d₀}^• hookrightarrow A`
induces a canonical isomorphism of schemes `Proj 𝒜 ≅ Proj (GradedRing.truncatedGrade 𝒜 d₀)`. -/
@[expose]
noncomputable def truncatedIso (𝒜 : ℕ → σ) [GradedRing 𝒜] (d₀ : ℕ) :
    Proj 𝒜 ≅ Proj (GradedRing.truncatedGrade 𝒜 d₀) :=
  isoOfEventuallyBijective (GradedRing.truncatedInclusion 𝒜 d₀) d₀
    fun _ hn ↦ GradedRing.bijective_truncatedInclusion_gradedAddHom 𝒜 d₀ hn

/-- Definitional unfolding of `Proj.truncatedIso`. -/
theorem truncatedIso_def (𝒜 : ℕ → σ) [GradedRing 𝒜] (d₀ : ℕ) :
    truncatedIso 𝒜 d₀ =
      isoOfEventuallyBijective (GradedRing.truncatedInclusion 𝒜 d₀) d₀
        fun _ hn ↦ GradedRing.bijective_truncatedInclusion_gradedAddHom 𝒜 d₀ hn := rfl

/-- The forward morphism of `Proj.truncatedIso` is `mapOfIrrelevantLERadical` on
`GradedRing.truncatedInclusion`. -/
@[simp]
theorem truncatedIso_hom (𝒜 : ℕ → σ) [GradedRing 𝒜] (d₀ : ℕ) :
    (truncatedIso 𝒜 d₀).hom =
      mapOfIrrelevantLERadical (GradedRing.truncatedInclusion 𝒜 d₀)
        (HomogeneousIdeal.irrelevant_le_radical_map_of_eventually_surjective
          (GradedRing.truncatedInclusion 𝒜 d₀) d₀
          fun _ hn ↦ (GradedRing.bijective_truncatedInclusion_gradedAddHom 𝒜 d₀ hn).2) := rfl

/-- `Proj.truncatedIso 𝒜 d₀` commutes with `toSpecZero` along
`GradedRing.truncatedZeroRingEquiv 𝒜 d₀`. -/
@[reassoc]
theorem truncatedIso_hom_toSpecZero (𝒜 : ℕ → σ) [GradedRing 𝒜] (d₀ : ℕ) :
    (truncatedIso 𝒜 d₀).hom ≫ toSpecZero (GradedRing.truncatedGrade 𝒜 d₀) =
      toSpecZero 𝒜 ≫
        Spec.map (CommRingCat.ofHom (GradedRing.truncatedZeroRingEquiv 𝒜 d₀).toRingHom) :=
  isoOfEventuallyBijective_hom_toSpecZero _ _ _

end TruncatedProj

end AlgebraicGeometry.Proj

/-! ### Separation Witness (b): Strict Radical Functoriality on `ℚ[X]` -/

namespace AlgebraicGeometry.Proj

section Witnesses

/-- **Separation witness (b).** For the degree-`2` truncation inclusion
`ι₂ : ℚ[X]_{≥ 2}^• hookrightarrow ℚ[X]`, the unradicalized ideal containment
`ℚ[X]₊ ≤ (ℚ[X]_{≥ 2}^•)₊.map ι₂` fails (`X` does not lie in `(X²)`), yet the radical containment
`ℚ[X]₊ ≤ ((ℚ[X]_{≥ 2}^•)₊.map ι₂).radical` holds (`G(ι₂) = ⊤`) and the induced global morphism
`mapOfIrrelevantLERadical ι₂ _` is an isomorphism of schemes. -/
theorem ratPolyTruncatedTwoWitness :
    let ι₂ := GradedRing.truncatedInclusion (Polynomial.homogeneousSubmodule ℚ) 2
    ¬ (HomogeneousIdeal.irrelevant (Polynomial.homogeneousSubmodule ℚ) ≤
        (HomogeneousIdeal.irrelevant
          (GradedRing.truncatedGrade (Polynomial.homogeneousSubmodule ℚ) 2)).map ι₂) ∧
      ∃ hrad : HomogeneousIdeal.irrelevant (Polynomial.homogeneousSubmodule ℚ) ≤
          ((HomogeneousIdeal.irrelevant
            (GradedRing.truncatedGrade (Polynomial.homogeneousSubmodule ℚ) 2)).map ι₂).radical,
        domainOpen ι₂ = ⊤ ∧ IsIso (mapOfIrrelevantLERadical ι₂ hrad) := by
  intro ι₂
  refine ⟨?_, ?_⟩
  · intro hle
    have hX : (Polynomial.X : Polynomial ℚ) ∈
        HomogeneousIdeal.irrelevant (Polynomial.homogeneousSubmodule ℚ) :=
      HomogeneousIdeal.mem_irrelevant_of_mem _ one_pos ⟨1, by
        simpa using (Polynomial.X_pow_eq_monomial 1).symm⟩
    have hmem : (Polynomial.X : Polynomial ℚ) ∈
        ((HomogeneousIdeal.irrelevant
          (GradedRing.truncatedGrade (Polynomial.homogeneousSubmodule ℚ) 2)).map ι₂).toIdeal :=
      hle hX
    have hsub : ((HomogeneousIdeal.irrelevant
        (GradedRing.truncatedGrade (Polynomial.homogeneousSubmodule ℚ) 2)).map ι₂).toIdeal ≤
        Ideal.span {Polynomial.X ^ 2} := by
      rw [HomogeneousIdeal.toIdeal_map, Ideal.map_le_iff_le_comap,
        HomogeneousIdeal.toIdeal_irrelevant_le]
      intro n hn y hy
      change ι₂ y ∈ Ideal.span {Polynomial.X ^ 2}
      have hy' : y ∈ GradedRing.truncatedGrade (Polynomial.homogeneousSubmodule ℚ) 2 n := hy
      by_cases hn2 : n < 2
      · have hy0 := GradedRing.truncatedGrade_eq_bot_of_pos_of_lt
          (Polynomial.homogeneousSubmodule ℚ) hn hn2
        have hyz : y = 0 := by rwa [hy0, AddSubgroup.mem_bot] at hy'
        simp [hyz]
      · obtain ⟨r, hr⟩ := (GradedRing.mem_truncatedGrade_iff _ 2 n y).mp hy'
        rw [GradedRing.truncatedInclusion_apply, ← hr, ← Polynomial.C_mul_X_pow_eq_monomial]
        have hpow : (Polynomial.X : Polynomial ℚ) ^ n =
            Polynomial.X ^ 2 * Polynomial.X ^ (n - 2) := by
          rw [← pow_add]; congr 1; omega
        rw [hpow, ← mul_assoc, mul_comm (Polynomial.C r), mul_assoc]
        exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_singleton _))
    obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp (hsub hmem)
    have h1 := congrArg (fun p : Polynomial ℚ ↦ p.coeff 1) hq
    simp [pow_two, mul_assoc] at h1
  · have hrad : HomogeneousIdeal.irrelevant (Polynomial.homogeneousSubmodule ℚ) ≤
        ((HomogeneousIdeal.irrelevant
          (GradedRing.truncatedGrade (Polynomial.homogeneousSubmodule ℚ) 2)).map ι₂).radical :=
      HomogeneousIdeal.irrelevant_le_radical_map_of_eventually_surjective ι₂ 2
        fun _ hn ↦ (GradedRing.bijective_truncatedInclusion_gradedAddHom
          (Polynomial.homogeneousSubmodule ℚ) 2 hn).2
    exact ⟨hrad, (domainOpen_eq_top_iff ι₂).mpr hrad,
      isIso_mapOfIrrelevantLERadical_of_eventually_bijective ι₂ 2
        (fun _ hn ↦ GradedRing.bijective_truncatedInclusion_gradedAddHom
          (Polynomial.homogeneousSubmodule ℚ) 2 hn) hrad⟩

end Witnesses

end AlgebraicGeometry.Proj
