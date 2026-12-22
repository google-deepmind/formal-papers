module

public import TauCeti.RingTheory.RegularLocalRing.Locus
public import TauCeti.RingTheory.RegularLocalRing.ProjectiveDimension

import PaperLib.RingTheory.Artinian.PolynomialZeroDivisor
import Mathlib.RingTheory.KrullDimension.Polynomial

/-!
# Singular and Regular Loci and Local-to-Global Commutative Global Dimension

This module develops the prime-spectrum and maximal-spectrum singular and regular loci of
commutative rings on top of `TauCeti.Excellence.regularLocus` and `TauCeti.globalDimension`,
specialization stability via Serre's prime localization theorem, local-to-global supremum and
Krull-dimension formulas for commutative global dimension, the codimension-two height bound on the
singular locus of integrally closed Noetherian domains, and concrete regular (`ℚ[X]`) and singular
(`ZMod 4`) commutative ring witnesses.

## Main declarations

- `PrimeSpectrum.singularLocus`, `MaximalSpectrum.singularLocus`, `MaximalSpectrum.regularLocus`:
  singular and regular loci in `PrimeSpectrum C` and `MaximalSpectrum C`, bridging
  `TauCeti.Excellence.regularLocus`.
- `TauCeti.not_isRegularLocalRing_iff_globalDimension_eq_top`,
  `TauCeti.Excellence.mem_regularLocus_of_prime_le`,
  `PrimeSpectrum.notMem_singularLocus_of_le`, `PrimeSpectrum.mem_singularLocus_of_le`,
  `PrimeSpectrum.singularLocus_eq_empty_iff_maximalSpectrum`, `isRegularRing_singularLocus_tfae`:
  specialization stability and global regularity characterizations.
- `ringKrullDim_localization_le`, `TauCeti.globalDimension_eq_iSup_maximalSpectrum`,
  `TauCeti.globalDimension_eq_iSup_primeSpectrum`,
  `TauCeti.globalDimension_lt_top_iff_singularLocus_eq_empty`,
  `TauCeti.IsRegularRing.globalDimension_eq_ringKrullDim`:
  local-to-global suprema and Krull-dimension equality for `TauCeti.globalDimension`.
- `PrimeSpectrum.notMem_singularLocus_of_height_le_one`,
  `TauCeti.Excellence.mem_regularLocus_of_height_le_one`,
  `Ideal.two_le_height_of_zeroLocus_subset_singularLocus`:
  codimension-two singular locus bound on integrally closed Noetherian domains.
- `Polynomial.globalDimension_rat`, `ZMod.not_isRegularLocalRing_four`,
  `ZMod.globalDimension_four_eq_top`, `ZMod.maximalSpectrumFour_mem_singularLocus`,
  `MaximalSpectrum.exists_nontrivial_singularLocus_eq_empty`,
  `MaximalSpectrum.exists_nontrivial_singularLocus_nonempty`:
  concrete regular and singular witnesses on `ℚ[X]` and `ZMod 4`.
-/

@[expose] public section

section SingularAndRegularLocus

variable {C : Type*} [CommRing C]

variable (C) in
/-- The prime singular locus $\mathrm{Sing}_{\mathrm{Spec}}(C) \subseteq \mathrm{Spec}(C)$ of a
commutative ring `C`, defined as the complement of `TauCeti.Excellence.regularLocus C`. -/
def PrimeSpectrum.singularLocus : Set (PrimeSpectrum C) :=
  (TauCeti.Excellence.regularLocus C)ᶜ

variable (C) in
/-- Definitional unfolding of `PrimeSpectrum.singularLocus C`. -/
theorem PrimeSpectrum.singularLocus_def :
    PrimeSpectrum.singularLocus C = (TauCeti.Excellence.regularLocus C)ᶜ :=
  rfl

/-- Membership characterization for `PrimeSpectrum.singularLocus C`. -/
@[simp, grind =]
theorem PrimeSpectrum.mem_singularLocus_iff {p : PrimeSpectrum C} :
    p ∈ PrimeSpectrum.singularLocus C ↔ ¬ IsRegularLocalRing (Localization.AtPrime p.asIdeal) :=
  TauCeti.Excellence.mem_regularLocus.not

variable (C) in
/-- The complement of `PrimeSpectrum.singularLocus C` in `PrimeSpectrum C` equals
`TauCeti.Excellence.regularLocus C`. -/
theorem PrimeSpectrum.compl_singularLocus :
    (PrimeSpectrum.singularLocus C)ᶜ = TauCeti.Excellence.regularLocus C :=
  compl_compl _

variable (C) in
/-- The complement of `TauCeti.Excellence.regularLocus C` in `PrimeSpectrum C` equals
`PrimeSpectrum.singularLocus C`. -/
theorem TauCeti.Excellence.compl_regularLocus :
    (TauCeti.Excellence.regularLocus C)ᶜ = PrimeSpectrum.singularLocus C :=
  rfl

variable (C) in
/-- The maximal singular locus $\mathrm{Sing}(C) \subseteq \mathrm{MaxSpec}(C)$ of a commutative
ring `C`, consisting of maximal ideals `m` whose localization `Localization.AtPrime m.asIdeal` is
not a regular local ring. -/
def MaximalSpectrum.singularLocus : Set (MaximalSpectrum C) :=
  {m | ¬ IsRegularLocalRing (Localization.AtPrime m.asIdeal)}

variable (C) in
/-- Definitional unfolding of `MaximalSpectrum.singularLocus C`. -/
theorem MaximalSpectrum.singularLocus_def :
    MaximalSpectrum.singularLocus C =
      {m | ¬ IsRegularLocalRing (Localization.AtPrime m.asIdeal)} :=
  rfl

/-- Membership characterization for `MaximalSpectrum.singularLocus C`. -/
@[simp, grind =]
theorem MaximalSpectrum.mem_singularLocus_iff {m : MaximalSpectrum C} :
    m ∈ MaximalSpectrum.singularLocus C ↔ ¬ IsRegularLocalRing (Localization.AtPrime m.asIdeal) :=
  Iff.rfl

variable (C) in
/-- The maximal regular locus $\mathrm{Reg}(C) \subseteq \mathrm{MaxSpec}(C)$ of a commutative
ring `C`, defined as the complement of `MaximalSpectrum.singularLocus C`. -/
def MaximalSpectrum.regularLocus : Set (MaximalSpectrum C) :=
  (MaximalSpectrum.singularLocus C)ᶜ

variable (C) in
/-- For any commutative ring `C`, `MaximalSpectrum.regularLocus C` equals the complement of
`MaximalSpectrum.singularLocus C`. -/
theorem MaximalSpectrum.regularLocus_def :
    MaximalSpectrum.regularLocus C = (MaximalSpectrum.singularLocus C)ᶜ :=
  rfl

/-- Membership characterization for `MaximalSpectrum.regularLocus C`. -/
@[simp, grind =]
theorem MaximalSpectrum.mem_regularLocus_iff {m : MaximalSpectrum C} :
    m ∈ MaximalSpectrum.regularLocus C ↔ IsRegularLocalRing (Localization.AtPrime m.asIdeal) :=
  not_not

variable (C) in
/-- For any commutative ring `C`, the complement of `MaximalSpectrum.regularLocus C` equals
`MaximalSpectrum.singularLocus C`. -/
theorem MaximalSpectrum.compl_regularLocus :
    (MaximalSpectrum.regularLocus C)ᶜ = MaximalSpectrum.singularLocus C :=
  compl_compl _

variable (C) in
/-- Pulling back `PrimeSpectrum.singularLocus C` along `MaximalSpectrum.toPrimeSpectrum` yields
`MaximalSpectrum.singularLocus C`. -/
@[simp]
theorem MaximalSpectrum.preimage_toPrimeSpectrum_singularLocus :
    MaximalSpectrum.toPrimeSpectrum ⁻¹' PrimeSpectrum.singularLocus C =
      MaximalSpectrum.singularLocus C :=
  Set.ext fun _ ↦ PrimeSpectrum.mem_singularLocus_iff

variable (C) in
/-- Pulling back `TauCeti.Excellence.regularLocus C` along `MaximalSpectrum.toPrimeSpectrum` yields
`MaximalSpectrum.regularLocus C`. -/
@[simp]
theorem MaximalSpectrum.preimage_toPrimeSpectrum_regularLocus :
    MaximalSpectrum.toPrimeSpectrum ⁻¹' TauCeti.Excellence.regularLocus C =
      MaximalSpectrum.regularLocus C :=
  Set.ext fun _ ↦
    TauCeti.Excellence.mem_regularLocus.trans MaximalSpectrum.mem_regularLocus_iff.symm

end SingularAndRegularLocus

section SpecializationAndGlobalRegularity

universe v u

/-- A commutative Noetherian local ring `A` (`[Small.{v} A]`) fails to be a regular local ring if
and only if `TauCeti.globalDimension.{v} A = ⊤`. -/
theorem TauCeti.not_isRegularLocalRing_iff_globalDimension_eq_top {A : Type u} [CommRing A]
    [IsLocalRing A] [IsNoetherianRing A] [Small.{v} A] :
    ¬ IsRegularLocalRing A ↔ TauCeti.globalDimension.{v} A = ⊤ := by
  rw [TauCeti.isRegularLocalRing_iff_globalDimension_lt_top, not_lt_top_iff]

section CommRing

variable {C : Type*} [CommRing C]

/-- Downward generization stability of the prime regular locus: over any commutative ring `C`, if
`p ≤ q` in `PrimeSpectrum C` and `q ∈ TauCeti.Excellence.regularLocus C`, then
`p ∈ TauCeti.Excellence.regularLocus C`. -/
theorem TauCeti.Excellence.mem_regularLocus_of_prime_le {p q : PrimeSpectrum C} (hpq : p ≤ q)
    (hq : q ∈ TauCeti.Excellence.regularLocus C) : p ∈ TauCeti.Excellence.regularLocus C := by
  rw [TauCeti.Excellence.mem_regularLocus] at hq ⊢
  let S := Localization.AtPrime q.asIdeal
  let T := Localization.AtPrime p.asIdeal
  have hle : q.asIdeal.primeCompl ≤ p.asIdeal.primeCompl := fun _ hs hp ↦ hs (hpq hp)
  let : Algebra S T :=
    IsLocalization.localizationAlgebraOfSubmonoidLe S T q.asIdeal.primeCompl p.asIdeal.primeCompl
      hle
  let : IsScalarTower C S T :=
    IsLocalization.localization_isScalarTower_of_submonoid_le S T q.asIdeal.primeCompl
      p.asIdeal.primeCompl hle
  let : IsLocalization (p.asIdeal.primeCompl.map (algebraMap C S)) T :=
    IsLocalization.isLocalization_of_submonoid_le S T q.asIdeal.primeCompl p.asIdeal.primeCompl hle
  have : IsRegularRing S := inferInstance
  have : IsRegularRing T :=
    TauCeti.IsRegularRing.of_isLocalization (p.asIdeal.primeCompl.map (algebraMap C S)) T
  exact IsRegularLocalRing.of_isRegularRing_of_isLocalRing T

/-- Upward specialization stability of the singular locus: if `p ≤ q` in `PrimeSpectrum C` and
`p ∈ PrimeSpectrum.singularLocus C`, then `q ∈ PrimeSpectrum.singularLocus C`. -/
theorem PrimeSpectrum.mem_singularLocus_of_le {p q : PrimeSpectrum C} (hpq : p ≤ q)
    (hp : p ∈ PrimeSpectrum.singularLocus C) : q ∈ PrimeSpectrum.singularLocus C :=
  fun hq ↦ hp (TauCeti.Excellence.mem_regularLocus_of_prime_le hpq hq)

/-- Downward generization stability of the complement of the singular locus: if `p ≤ q` in
`PrimeSpectrum C` and `q ∉ PrimeSpectrum.singularLocus C`, then
`p ∉ PrimeSpectrum.singularLocus C`. -/
theorem PrimeSpectrum.notMem_singularLocus_of_le {p q : PrimeSpectrum C} (hpq : p ≤ q)
    (hq : q ∉ PrimeSpectrum.singularLocus C) : p ∉ PrimeSpectrum.singularLocus C :=
  Set.notMem_compl_iff.mpr
    (TauCeti.Excellence.mem_regularLocus_of_prime_le hpq (Set.notMem_compl_iff.mp hq))

variable (C) in
/-- For any commutative ring `C`, `PrimeSpectrum.singularLocus C` is empty if and only if
`MaximalSpectrum.singularLocus C` is empty. -/
theorem PrimeSpectrum.singularLocus_eq_empty_iff_maximalSpectrum :
    PrimeSpectrum.singularLocus C = ∅ ↔ MaximalSpectrum.singularLocus C = ∅ := by
  simp only [Set.eq_empty_iff_forall_notMem]
  refine ⟨fun h m hm ↦ h m.toPrimeSpectrum (PrimeSpectrum.mem_singularLocus_iff.mpr hm),
    fun h p hp ↦ ?_⟩
  obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal p.asIdeal p.isPrime.ne_top
  exact h ⟨M, hM⟩ (PrimeSpectrum.mem_singularLocus_iff.mp
    (PrimeSpectrum.mem_singularLocus_of_le (q := ⟨M, hM.isPrime⟩) hle hp))

variable (C) in
/-- A commutative Noetherian ring `C` is a regular ring (`IsRegularRing C`) if and only if
`PrimeSpectrum.singularLocus C = ∅`. -/
theorem isRegularRing_iff_primeSpectrum_singularLocus_eq_empty [IsNoetherianRing C] :
    IsRegularRing C ↔ PrimeSpectrum.singularLocus C = ∅ := by
  rw [← TauCeti.Excellence.regularLocus_eq_univ_iff, ← PrimeSpectrum.compl_singularLocus,
    ← Set.compl_empty, compl_inj_iff]

variable (C) in
/-- A commutative Noetherian ring `C` is a regular ring (`IsRegularRing C`) if and only if
`MaximalSpectrum.singularLocus C = ∅`. -/
theorem isRegularRing_iff_maximalSpectrum_singularLocus_eq_empty [IsNoetherianRing C] :
    IsRegularRing C ↔ MaximalSpectrum.singularLocus C = ∅ :=
  (isRegularRing_iff_primeSpectrum_singularLocus_eq_empty C).trans
    (PrimeSpectrum.singularLocus_eq_empty_iff_maximalSpectrum C)

variable (C) in
/-- A commutative Noetherian ring `C` is a regular ring (`IsRegularRing C`) if and only if
`MaximalSpectrum.regularLocus C = Set.univ`. -/
theorem isRegularRing_iff_maximalSpectrum_regularLocus_eq_univ [IsNoetherianRing C] :
    IsRegularRing C ↔ MaximalSpectrum.regularLocus C = Set.univ := by
  rw [isRegularRing_iff_maximalSpectrum_singularLocus_eq_empty,
    MaximalSpectrum.regularLocus_def, ← Set.compl_empty, compl_inj_iff]

variable (C) in
/-- Over a commutative Noetherian ring `C`, global regularity (`IsRegularRing C`),
`TauCeti.Excellence.regularLocus C = Set.univ`, `PrimeSpectrum.singularLocus C = ∅`,
`MaximalSpectrum.singularLocus C = ∅`, and `MaximalSpectrum.regularLocus C = Set.univ` are
equivalent. -/
theorem isRegularRing_singularLocus_tfae [IsNoetherianRing C] :
    List.TFAE [IsRegularRing C, TauCeti.Excellence.regularLocus C = Set.univ,
      PrimeSpectrum.singularLocus C = ∅, MaximalSpectrum.singularLocus C = ∅,
      MaximalSpectrum.regularLocus C = Set.univ] := by
  tfae_have 1 ↔ 2 := (TauCeti.Excellence.regularLocus_eq_univ_iff C).symm
  tfae_have 1 ↔ 3 := isRegularRing_iff_primeSpectrum_singularLocus_eq_empty C
  tfae_have 1 ↔ 4 := isRegularRing_iff_maximalSpectrum_singularLocus_eq_empty C
  tfae_have 1 ↔ 5 := isRegularRing_iff_maximalSpectrum_regularLocus_eq_univ C
  tfae_finish

end CommRing

section PointwiseGlobalDim

variable {C : Type u} [CommRing C] [IsNoetherianRing C] [Small.{v} C]

/-- Over a commutative Noetherian ring `C` (`[Small.{v} C]`), a prime `p : PrimeSpectrum C` belongs
to `PrimeSpectrum.singularLocus C` if and only if
`TauCeti.globalDimension.{v} (Localization.AtPrime p.asIdeal) = ⊤`. -/
theorem PrimeSpectrum.mem_singularLocus_iff_globalDimension_eq_top {p : PrimeSpectrum C} :
    p ∈ PrimeSpectrum.singularLocus C ↔
      TauCeti.globalDimension.{v} (Localization.AtPrime p.asIdeal) = ⊤ := by
  have : Small.{v} (Localization.AtPrime p.asIdeal) :=
    small_of_surjective Localization.mkHom_surjective
  have := IsLocalization.isNoetherianRing p.asIdeal.primeCompl (Localization.AtPrime p.asIdeal) ‹_›
  exact PrimeSpectrum.mem_singularLocus_iff.trans
    (TauCeti.not_isRegularLocalRing_iff_globalDimension_eq_top.{v}
      (A := Localization.AtPrime p.asIdeal))

/-- Over a commutative Noetherian ring `C` (`[Small.{v} C]`), a prime `p : PrimeSpectrum C` belongs
to `TauCeti.Excellence.regularLocus C` if and only if
`TauCeti.globalDimension.{v} (Localization.AtPrime p.asIdeal) < ⊤`. -/
theorem TauCeti.Excellence.mem_regularLocus_iff_globalDimension_lt_top {p : PrimeSpectrum C} :
    p ∈ TauCeti.Excellence.regularLocus C ↔
      TauCeti.globalDimension.{v} (Localization.AtPrime p.asIdeal) < ⊤ := by
  have : Small.{v} (Localization.AtPrime p.asIdeal) :=
    small_of_surjective Localization.mkHom_surjective
  have := IsLocalization.isNoetherianRing p.asIdeal.primeCompl (Localization.AtPrime p.asIdeal) ‹_›
  exact TauCeti.Excellence.mem_regularLocus.trans
    (TauCeti.isRegularLocalRing_iff_globalDimension_lt_top.{v}
      (R := Localization.AtPrime p.asIdeal))

/-- Over a commutative Noetherian ring `C` (`[Small.{v} C]`), a maximal ideal
`m : MaximalSpectrum C` belongs to `MaximalSpectrum.singularLocus C` if and only if
`TauCeti.globalDimension.{v} (Localization.AtPrime m.asIdeal) = ⊤`. -/
theorem MaximalSpectrum.mem_singularLocus_iff_globalDimension_eq_top {m : MaximalSpectrum C} :
    m ∈ MaximalSpectrum.singularLocus C ↔
      TauCeti.globalDimension.{v} (Localization.AtPrime m.asIdeal) = ⊤ := by
  rw [← MaximalSpectrum.preimage_toPrimeSpectrum_singularLocus, Set.mem_preimage]
  exact PrimeSpectrum.mem_singularLocus_iff_globalDimension_eq_top

/-- Over a commutative Noetherian ring `C` (`[Small.{v} C]`), a maximal ideal
`m : MaximalSpectrum C` belongs to `MaximalSpectrum.regularLocus C` if and only if
`TauCeti.globalDimension.{v} (Localization.AtPrime m.asIdeal) < ⊤`. -/
theorem MaximalSpectrum.mem_regularLocus_iff_globalDimension_lt_top {m : MaximalSpectrum C} :
    m ∈ MaximalSpectrum.regularLocus C ↔
      TauCeti.globalDimension.{v} (Localization.AtPrime m.asIdeal) < ⊤ := by
  rw [← MaximalSpectrum.preimage_toPrimeSpectrum_regularLocus, Set.mem_preimage]
  exact TauCeti.Excellence.mem_regularLocus_iff_globalDimension_lt_top

end PointwiseGlobalDim

end SpecializationAndGlobalRegularity

section LocalToGlobalDimension

open CategoryTheory

universe u

/-- For any commutative ring `C` and multiplicative submonoid `S : Submonoid C`, the Krull
dimension `ringKrullDim (Localization S)` does not exceed `ringKrullDim C`. -/
theorem ringKrullDim_localization_le {C : Type*} [CommRing C] (S : Submonoid C) :
    ringKrullDim (Localization S) ≤ ringKrullDim C :=
  Order.krullDim_le_of_strictMono (PrimeSpectrum.comap (algebraMap C (Localization S)))
    fun _ _ hpq ↦ (IsLocalization.orderEmbedding S (Localization S)).strictMono hpq

/-- For any commutative Noetherian ring `C : Type u`, `TauCeti.globalDimension.{u} C` equals the
supremum of `TauCeti.globalDimension.{u} (Localization.AtPrime m.asIdeal)` over
`m : MaximalSpectrum C`. -/
theorem TauCeti.globalDimension_eq_iSup_maximalSpectrum (C : Type u) [CommRing C]
    [IsNoetherianRing C] :
    TauCeti.globalDimension.{u} C =
      ⨆ m : MaximalSpectrum C, TauCeti.globalDimension.{u} (Localization.AtPrime m.asIdeal) := by
  refine le_antisymm ?_
    (iSup_le fun m ↦ Submonoid.globalDimension_localization_le m.asIdeal.primeCompl)
  induction hsup :
      (⨆ m : MaximalSpectrum C, TauCeti.globalDimension.{u} (Localization.AtPrime m.asIdeal))
    using WithBot.recBotCoe with
  | bot =>
    have hsub : Subsingleton C := by
      by_contra hns
      have : Nontrivial C := not_subsingleton_iff_nontrivial.mp hns
      obtain ⟨m⟩ := (inferInstance : Nonempty (MaximalSpectrum C))
      have hm_bot : TauCeti.globalDimension.{u} (Localization.AtPrime m.asIdeal) = ⊥ :=
        iSup_eq_bot.mp hsup m
      exact not_subsingleton (Localization.AtPrime m.asIdeal)
        ((TauCeti.globalDimension_eq_bot_iff _).mp hm_bot)
    exact ((TauCeti.globalDimension_eq_bot_iff C).mpr hsub).le
  | coe d =>
    induction d with
    | top => exact le_top
    | coe n =>
      refine ((TauCeti.globalDimension_le_tfae.{u} C n).out 2 1).mp fun M hM ↦ ?_
      have : Module.Finite C M := hM
      rw [ModuleCat.hasProjectiveDimensionLE_iff_forall_maximalSpectrum n M]
      intro m
      have hm : TauCeti.globalDimension.{u} (Localization.AtPrime m.asIdeal) ≤ n :=
        (le_iSup (fun q : MaximalSpectrum C ↦
          TauCeti.globalDimension.{u} (Localization.AtPrime q.asIdeal)) m).trans hsup.le
      exact (Abelian.globalDimension_le_iff_hasProjectiveDimensionLE
        (ModuleCat (Localization.AtPrime m.asIdeal)) n).mp hm
        (M.localizedModule m.asIdeal.primeCompl)

/-- For any commutative Noetherian ring `C : Type u`, `TauCeti.globalDimension.{u} C` equals the
supremum of `TauCeti.globalDimension.{u} (Localization.AtPrime p.asIdeal)` over
`p : PrimeSpectrum C`. -/
theorem TauCeti.globalDimension_eq_iSup_primeSpectrum (C : Type u) [CommRing C]
    [IsNoetherianRing C] :
    TauCeti.globalDimension.{u} C =
      ⨆ p : PrimeSpectrum C, TauCeti.globalDimension.{u} (Localization.AtPrime p.asIdeal) := by
  refine le_antisymm ?_
    (iSup_le fun p ↦ Submonoid.globalDimension_localization_le p.asIdeal.primeCompl)
  rw [TauCeti.globalDimension_eq_iSup_maximalSpectrum C]
  exact iSup_le fun m ↦ le_iSup
    (fun p : PrimeSpectrum C ↦ TauCeti.globalDimension.{u} (Localization.AtPrime p.asIdeal))
    m.toPrimeSpectrum

/-- If a commutative Noetherian ring `C : Type u` has finite global dimension
(`TauCeti.globalDimension.{u} C < ⊤`), then `MaximalSpectrum.singularLocus C = ∅`. -/
theorem MaximalSpectrum.singularLocus_eq_empty_of_globalDimension_lt_top {C : Type u} [CommRing C]
    [IsNoetherianRing C] (h : TauCeti.globalDimension.{u} C < ⊤) :
    MaximalSpectrum.singularLocus C = ∅ :=
  (isRegularRing_iff_maximalSpectrum_singularLocus_eq_empty C).mp
    (TauCeti.isRegularRing_of_globalDimension_lt_top h)

/-- Over a commutative Noetherian ring `C : Type u` of finite Krull dimension
(`ringKrullDim C < ⊤`), `TauCeti.globalDimension.{u} C < ⊤` holds if and only if
`MaximalSpectrum.singularLocus C = ∅`. -/
theorem TauCeti.globalDimension_lt_top_iff_singularLocus_eq_empty {C : Type u} [CommRing C]
    [IsNoetherianRing C] (hkrull : ringKrullDim C < ⊤) :
    TauCeti.globalDimension.{u} C < ⊤ ↔ MaximalSpectrum.singularLocus C = ∅ := by
  refine ⟨MaximalSpectrum.singularLocus_eq_empty_of_globalDimension_lt_top, fun hsing ↦ ?_⟩
  have : IsRegularRing C :=
    (isRegularRing_iff_maximalSpectrum_singularLocus_eq_empty C).mpr hsing
  exact TauCeti.IsRegularRing.globalDimension_le_ringKrullDim.trans_lt hkrull

/-- For every commutative regular ring `C : Type u` (`[IsRegularRing C]`, including the zero ring),
the global dimension `TauCeti.globalDimension.{u} C` equals `ringKrullDim C`. -/
theorem TauCeti.IsRegularRing.globalDimension_eq_ringKrullDim (C : Type u) [CommRing C]
    [IsRegularRing C] : TauCeti.globalDimension.{u} C = ringKrullDim C := by
  refine le_antisymm TauCeti.IsRegularRing.globalDimension_le_ringKrullDim ?_
  rcases subsingleton_or_nontrivial C with hsub | hnt
  · rw [ringKrullDim_eq_bot_of_subsingleton]
    exact bot_le
  · rw [← Ideal.sup_isPrime_height_eq_ringKrullDim,
      WithBot.coe_iSup ⟨⊤, fun _ _ ↦ le_top⟩]
    refine iSup_le fun I ↦ ?_
    by_cases hI : I.IsPrime
    · rw [iSup_pos hI, ← IsLocalization.AtPrime.ringKrullDim_eq_height I (Localization.AtPrime I),
        ← TauCeti.IsRegularLocalRing.globalDimension_eq_ringKrullDim.{u}
          (R := Localization.AtPrime I),
        TauCeti.globalDimension_eq_iSup_primeSpectrum C]
      exact le_iSup
        (fun p : PrimeSpectrum C ↦ TauCeti.globalDimension.{u} (Localization.AtPrime p.asIdeal))
        ⟨I, hI⟩
    · rw [iSup_neg hI, show ((⊥ : ℕ∞) : WithBot ℕ∞) = 0 from rfl,
        TauCeti.globalDimension_eq_iSup_primeSpectrum C]
      obtain ⟨p⟩ := (PrimeSpectrum.nonempty_iff_nontrivial.mpr hnt)
      exact (ringKrullDim_nonneg_of_nontrivial (R := Localization.AtPrime p.asIdeal)).trans <|
        (TauCeti.IsRegularLocalRing.globalDimension_eq_ringKrullDim.{u}
          (R := Localization.AtPrime p.asIdeal)).symm.le.trans <|
          le_iSup
            (fun q : PrimeSpectrum C ↦ TauCeti.globalDimension.{u} (Localization.AtPrime q.asIdeal))
            p

end LocalToGlobalDimension

section NormalDomainSingularLocus

variable {C : Type*} [CommRing C] [IsDomain C] [IsIntegrallyClosed C] [IsNoetherianRing C]

/-- Over an integrally closed Noetherian domain `C`, every prime `p : PrimeSpectrum C` with
`p.asIdeal.height ≤ 1` belongs to `TauCeti.Excellence.regularLocus C`. -/
theorem TauCeti.Excellence.mem_regularLocus_of_height_le_one {p : PrimeSpectrum C}
    (hp : p.asIdeal.height ≤ 1) : p ∈ TauCeti.Excellence.regularLocus C := by
  rw [TauCeti.Excellence.mem_regularLocus]
  let A := Localization.AtPrime p.asIdeal
  have : IsNoetherianRing A :=
    IsLocalization.isNoetherianRing p.asIdeal.primeCompl A inferInstance
  have : IsIntegrallyClosed A :=
    isIntegrallyClosed_of_isLocalization A p.asIdeal.primeCompl
      p.asIdeal.primeCompl_le_nonZeroDivisors
  by_cases hfield : IsField A
  · let := hfield.toField
    infer_instance
  · have hdim : Ring.KrullDimLE 1 A := by
      rw [Ring.krullDimLE_iff, Nat.cast_one,
        IsLocalization.AtPrime.ringKrullDim_eq_height p.asIdeal A]
      exact WithBot.coe_le_coe.mpr hp
    have hmax_ne : IsLocalRing.maximalIdeal A ≠ ⊥ :=
      IsLocalRing.isField_iff_maximalIdeal_eq.not.mp hfield
    have hunique : IsIntegrallyClosed A ∧ ∃! Q : Ideal A, Q ≠ ⊥ ∧ Q.IsPrime :=
      ⟨inferInstance, IsLocalRing.maximalIdeal A, ⟨hmax_ne, inferInstance⟩,
        fun Q ⟨hQ0, hQp⟩ ↦ IsLocalRing.eq_maximalIdeal
          (Ideal.IsPrime.isMaximal_of_ne_bot hQp hQ0)⟩
    have : IsDiscreteValuationRing A :=
      ((IsDiscreteValuationRing.TFAE A hfield).out 4 1).mp hunique
    infer_instance

/-- Over an integrally closed Noetherian domain `C`, every prime `p : PrimeSpectrum C` with
`p.asIdeal.height ≤ 1` lies outside `PrimeSpectrum.singularLocus C`. -/
theorem PrimeSpectrum.notMem_singularLocus_of_height_le_one {p : PrimeSpectrum C}
    (hp : p.asIdeal.height ≤ 1) : p ∉ PrimeSpectrum.singularLocus C :=
  fun hsing ↦ hsing (TauCeti.Excellence.mem_regularLocus_of_height_le_one hp)

/-- Over an integrally closed Noetherian domain `C`, if the Zariski closed locus
`PrimeSpectrum.zeroLocus (I : Set C)` of an ideal `I : Ideal C` is contained in
`PrimeSpectrum.singularLocus C`, then `2 ≤ I.height`. -/
theorem Ideal.two_le_height_of_zeroLocus_subset_singularLocus {I : Ideal C}
    (hsub : PrimeSpectrum.zeroLocus (I : Set C) ⊆ PrimeSpectrum.singularLocus C) :
    2 ≤ I.height := by
  rw [Ideal.height_eq_inf_minimalPrimes]
  refine le_iInf₂ fun Q hQ ↦ ?_
  have hQp : Q.IsPrime := hQ.1.1
  have hmem : (⟨Q, hQp⟩ : PrimeSpectrum C) ∈ PrimeSpectrum.zeroLocus (I : Set C) := hQ.1.2
  have hgt : ¬ Q.height ≤ 1 := fun hle ↦
    PrimeSpectrum.notMem_singularLocus_of_height_le_one (p := ⟨Q, hQp⟩) hle (hsub hmem)
  cases hQh : Q.height with
  | top => exact le_top
  | coe k =>
    rw [hQh, Nat.cast_le_one] at hgt
    rw [← Nat.cast_two, Nat.cast_le]
    omega

end NormalDomainSingularLocus

section SingularLocusWitnesses

/-- The polynomial ring `Polynomial ℚ` has global dimension `1`. -/
theorem Polynomial.globalDimension_rat : TauCeti.globalDimension.{0} (Polynomial ℚ) = 1 := by
  rw [TauCeti.IsRegularRing.globalDimension_eq_ringKrullDim (Polynomial ℚ),
    Polynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field, zero_add]

/-- The polynomial ring `Polynomial ℚ` has empty maximal singular locus. -/
theorem Polynomial.maximalSpectrum_singularLocus_rat :
    MaximalSpectrum.singularLocus (Polynomial ℚ) = ∅ :=
  (isRegularRing_iff_maximalSpectrum_singularLocus_eq_empty (Polynomial ℚ)).mp inferInstance

/-- The polynomial ring `Polynomial ℚ` has empty prime singular locus. -/
theorem Polynomial.primeSpectrum_singularLocus_rat :
    PrimeSpectrum.singularLocus (Polynomial ℚ) = ∅ :=
  (isRegularRing_iff_primeSpectrum_singularLocus_eq_empty (Polynomial ℚ)).mp inferInstance

namespace ZMod

/-- The residue ring `ZMod 4` is a commutative local ring. -/
instance instIsLocalRingZModFour : IsLocalRing (ZMod 4) :=
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  inferInstanceAs (IsLocalRing (ZMod (2 ^ 2)))

end ZMod

/-- The local ring `ZMod 4` is not a regular local ring (`¬ IsRegularLocalRing (ZMod 4)`), since
every regular local ring is an integral domain whereas `2 * 2 = 0` in `ZMod 4`. -/
theorem ZMod.not_isRegularLocalRing_four : ¬ IsRegularLocalRing (ZMod 4) := fun hreg ↦ by
  have : IsDomain (ZMod 4) := TauCeti.IsRegularLocalRing.isDomain
  exact absurd (show (2 : ZMod 4) * 2 = 0 by decide)
    (mul_ne_zero (by decide : (2 : ZMod 4) ≠ 0) (by decide : (2 : ZMod 4) ≠ 0))

/-- The local ring `ZMod 4` has infinite global dimension
(`TauCeti.globalDimension.{0} (ZMod 4) = ⊤`). -/
theorem ZMod.globalDimension_four_eq_top : TauCeti.globalDimension.{0} (ZMod 4) = ⊤ :=
  (TauCeti.not_isRegularLocalRing_iff_globalDimension_eq_top (A := ZMod 4)).mp
    ZMod.not_isRegularLocalRing_four

/-- The unique maximal ideal of `ZMod 4` as a point of `MaximalSpectrum (ZMod 4)`. -/
def ZMod.maximalSpectrumFour : MaximalSpectrum (ZMod 4) :=
  ⟨IsLocalRing.maximalIdeal (ZMod 4), IsLocalRing.maximalIdeal.isMaximal (ZMod 4)⟩

/-- Definitional unfolding of `ZMod.maximalSpectrumFour`. -/
theorem ZMod.maximalSpectrumFour_def :
    ZMod.maximalSpectrumFour =
      ⟨IsLocalRing.maximalIdeal (ZMod 4), IsLocalRing.maximalIdeal.isMaximal (ZMod 4)⟩ :=
  rfl

/-- The underlying ideal of `ZMod.maximalSpectrumFour` is generated by `2 : ZMod 4`. -/
@[simp, grind =]
theorem ZMod.maximalSpectrumFour_asIdeal :
    ZMod.maximalSpectrumFour.asIdeal = Ideal.span {(2 : ZMod 4)} :=
  ZMod.maximalIdeal_four_eq_span_two

/-- The unique maximal ideal `ZMod.maximalSpectrumFour` belongs to
`MaximalSpectrum.singularLocus (ZMod 4)`. -/
theorem ZMod.maximalSpectrumFour_mem_singularLocus :
    ZMod.maximalSpectrumFour ∈ MaximalSpectrum.singularLocus (ZMod 4) := by
  have hunit : ZMod.maximalSpectrumFour.asIdeal.primeCompl ≤ IsUnit.submonoid (ZMod 4) :=
    fun _ hs ↦ IsLocalRing.notMem_maximalIdeal.mp hs
  let e : ZMod 4 ≃+* Localization.AtPrime ZMod.maximalSpectrumFour.asIdeal :=
    (IsLocalization.atUnits (ZMod 4) ZMod.maximalSpectrumFour.asIdeal.primeCompl hunit).toRingEquiv
  exact MaximalSpectrum.mem_singularLocus_iff.mpr fun _ ↦
    ZMod.not_isRegularLocalRing_four (IsRegularLocalRing.of_ringEquiv e.symm)

/-- The maximal singular locus `MaximalSpectrum.singularLocus (ZMod 4)` is nonempty. -/
theorem ZMod.maximalSpectrum_singularLocus_four_nonempty :
    (MaximalSpectrum.singularLocus (ZMod 4)).Nonempty :=
  ⟨ZMod.maximalSpectrumFour, ZMod.maximalSpectrumFour_mem_singularLocus⟩

/-- The prime singular locus `PrimeSpectrum.singularLocus (ZMod 4)` is nonempty. -/
theorem ZMod.primeSpectrum_singularLocus_four_nonempty :
    (PrimeSpectrum.singularLocus (ZMod 4)).Nonempty :=
  ⟨ZMod.maximalSpectrumFour.toPrimeSpectrum,
    PrimeSpectrum.mem_singularLocus_iff.mpr ZMod.maximalSpectrumFour_mem_singularLocus⟩

/-- Positive non-vacuity witness: there exists a nontrivial commutative Noetherian ring whose
maximal singular locus is empty (`Polynomial ℚ`). -/
theorem MaximalSpectrum.exists_nontrivial_singularLocus_eq_empty :
    ∃ (C : Type) (_ : CommRing C) (_ : IsNoetherianRing C) (_ : Nontrivial C),
      MaximalSpectrum.singularLocus C = ∅ :=
  ⟨Polynomial ℚ, inferInstance, inferInstance, inferInstance,
    Polynomial.maximalSpectrum_singularLocus_rat⟩

/-- Positive non-vacuity witness: there exists a nontrivial commutative Noetherian ring whose
prime singular locus is empty (`Polynomial ℚ`). -/
theorem PrimeSpectrum.exists_nontrivial_singularLocus_eq_empty :
    ∃ (C : Type) (_ : CommRing C) (_ : IsNoetherianRing C) (_ : Nontrivial C),
      PrimeSpectrum.singularLocus C = ∅ :=
  ⟨Polynomial ℚ, inferInstance, inferInstance, inferInstance,
    Polynomial.primeSpectrum_singularLocus_rat⟩

/-- Negative non-tautology witness: there exists a nontrivial commutative Noetherian ring whose
maximal singular locus is nonempty (`ZMod 4`). -/
theorem MaximalSpectrum.exists_nontrivial_singularLocus_nonempty :
    ∃ (C : Type) (_ : CommRing C) (_ : IsNoetherianRing C) (_ : Nontrivial C),
      (MaximalSpectrum.singularLocus C).Nonempty :=
  ⟨ZMod 4, inferInstance, inferInstance, ⟨⟨0, 1, by decide⟩⟩,
    ZMod.maximalSpectrum_singularLocus_four_nonempty⟩

/-- Negative non-tautology witness: there exists a nontrivial commutative Noetherian ring whose
prime singular locus is nonempty (`ZMod 4`). -/
theorem PrimeSpectrum.exists_nontrivial_singularLocus_nonempty :
    ∃ (C : Type) (_ : CommRing C) (_ : IsNoetherianRing C) (_ : Nontrivial C),
      (PrimeSpectrum.singularLocus C).Nonempty :=
  ⟨ZMod 4, inferInstance, inferInstance, ⟨⟨0, 1, by decide⟩⟩,
    ZMod.primeSpectrum_singularLocus_four_nonempty⟩

end SingularLocusWitnesses
