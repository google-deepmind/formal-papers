module

public import Mathlib.RingTheory.LocalRing.LocalSubring
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic

import Mathlib.RingTheory.Int.Basic

/-!
# Domination Poset of Local Subrings, Directed Suprema, and Prime Centers

This module develops the order-theoretic, colimit, and prime-center infrastructure of local subrings
(`LocalSubring R`) of an arbitrary commutative ring `R`, together with the universal domination
adjunction for prime localizations (`LocalSubring.ofPrime`) inside fields:

1. **Five-way domination characterization and residue field functoriality**: for local subrings
   `A, B : LocalSubring R` with `h : A.toSubring ≤ B.toSubring`, domination `A ≤ B` is equivalent
   to `IsLocalHom (Subring.inclusion h)`, contraction `B.maximalIdeal.comap _ = A.maximalIdeal`,
   extension `A.maximalIdeal.map _ ≤ B.maximalIdeal`, and the ambient set identity
   `𝔪_A = 𝔪_B ∩ A`; moreover, `A ≤ B` functorially induces an injective field homomorphism
   `LocalSubring.residueFieldMap : A.ResidueField →+* B.ResidueField`.
2. **Directed suprema in the domination poset**: every nonempty directed family
   `D : ι → LocalSubring R` admits a directed supremum `LocalSubring.iSupOfDirected D hD` with
   underlying subring `⨆ i, (D i).toSubring`, maximal ideal consisting of elements that lie in
   `(D i).maximalIdeal` for some (equivalently, every) index `i` whose subring contains them, and
   least upper bound property `IsLUB (Set.range D) (LocalSubring.iSupOfDirected D hD)`.
3. **Prime center and domination adjunction for prime localizations**: for `S ≤ A.toSubring`, the
   contraction `LocalSubring.center A h : Ideal S` of `A.maximalIdeal` is a prime ideal of `S`, and
   over a field `K` the prime localization `LocalSubring.ofPrime S P` satisfies
   `LocalSubring.ofPrime S P ≤ A ↔ ∃ h : S ≤ A.toSubring, A.center h = P`, accompanied by concrete
   `[Nontrivial]` domination and non-domination witnesses on `ℚ` (`ℤ_(2) ≤ ℤ_(2)` vs `ℤ_(2) ≰ ℚ`).

## Main declarations

- `LocalSubring.maximalIdeal`, `LocalSubring.ResidueField`, `LocalSubring.residue`
- `LocalSubring.le_tfae`, `LocalSubring.le_iff_comap_maximalIdeal`,
  `LocalSubring.le_iff_map_maximalIdeal_le`, `LocalSubring.le_iff_image_maximalIdeal_eq`
- `LocalSubring.residueFieldMap`, `LocalSubring.residueFieldMap_refl`,
  `LocalSubring.residueFieldMap_trans`, `LocalSubring.residueFieldMap_injective`
- `LocalSubring.iSupOfDirected`, `LocalSubring.mem_maximalIdeal_iSupOfDirected_iff_exists`,
  `LocalSubring.mem_maximalIdeal_iSupOfDirected_iff_forall`, `LocalSubring.le_iSupOfDirected`,
  `LocalSubring.iSupOfDirected_le`, `LocalSubring.isLUB_iSupOfDirected`
- `LocalSubring.center`, `LocalSubring.instIsPrimeCenter`, `LocalSubring.center_ofPrime`,
  `LocalSubring.ofPrime_le_iff`, `LocalSubring.exists_subring_le_and_not_domination_rat`
-/

@[expose] public section

namespace LocalSubring

/-! ### 1. Five-way domination characterization and residue field functoriality -/

section DominationTFAE

variable {R : Type*} [CommRing R]

/-- The unique maximal ideal of a local subring `A` of `R`, viewed as an ideal of `A.toSubring`. -/
def maximalIdeal (A : LocalSubring R) : Ideal A.toSubring :=
  IsLocalRing.maximalIdeal A.toSubring

/-- Definitional unfolding of `LocalSubring.maximalIdeal`. -/
lemma maximalIdeal_def (A : LocalSubring R) :
    A.maximalIdeal = IsLocalRing.maximalIdeal A.toSubring := rfl

/-- An element of a local subring `A` lies in `A.maximalIdeal` iff it is not a unit in `A`. -/
@[simp, grind =]
lemma mem_maximalIdeal_iff (A : LocalSubring R) (x : A.toSubring) :
    x ∈ A.maximalIdeal ↔ ¬ IsUnit x :=
  IsLocalRing.mem_maximalIdeal x

/-- The maximal ideal of a local subring is a maximal ideal of its underlying subring. -/
instance instIsMaximalMaximalIdeal (A : LocalSubring R) : A.maximalIdeal.IsMaximal :=
  IsLocalRing.maximalIdeal.isMaximal A.toSubring

/-- The residue field `A / 𝔪_A` of a local subring `A` of `R`. -/
abbrev ResidueField (A : LocalSubring R) : Type _ :=
  IsLocalRing.ResidueField A.toSubring

/-- The canonical residue field projection `A.toSubring →+* A.ResidueField`. -/
def residue (A : LocalSubring R) : A.toSubring →+* A.ResidueField :=
  IsLocalRing.residue A.toSubring

/-- Definitional unfolding of `LocalSubring.residue`. -/
lemma residue_def (A : LocalSubring R) :
    A.residue = IsLocalRing.residue A.toSubring := rfl

/-- The residue `A.residue x` vanishes iff `x ∈ A.maximalIdeal`. -/
@[simp, grind =]
lemma residue_eq_zero_iff (A : LocalSubring R) (x : A.toSubring) :
    A.residue x = 0 ↔ x ∈ A.maximalIdeal :=
  IsLocalRing.residue_eq_zero_iff x

/-- The residue `A.residue x` is nonzero iff `x` is a unit in `A`. -/
lemma residue_ne_zero_iff_isUnit (A : LocalSubring R) (x : A.toSubring) :
    A.residue x ≠ 0 ↔ IsUnit x :=
  IsLocalRing.residue_ne_zero_iff_isUnit x

/-- The residue projection `A.residue : A.toSubring →+* A.ResidueField` is surjective. -/
lemma residue_surjective (A : LocalSubring R) : Function.Surjective A.residue :=
  IsLocalRing.residue_surjective

/-- The kernel of the residue projection `A.residue` is `A.maximalIdeal`. -/
lemma ker_residue (A : LocalSubring R) : RingHom.ker A.residue = A.maximalIdeal :=
  IsLocalRing.ker_residue

/-- The canonical residue projection of a local subring is a local ring homomorphism. -/
instance instIsLocalHomResidue (A : LocalSubring R) : IsLocalHom A.residue :=
  inferInstanceAs (IsLocalHom (IsLocalRing.residue A.toSubring))

/-- Five-way characterization of domination for local subrings `A, B` of `R` satisfying
`h : A.toSubring ≤ B.toSubring`: domination `A ≤ B` is equivalent to locality of the subring
inclusion, contraction `𝔪_B ∩ A = 𝔪_A`, extension `𝔪_A B ≤ 𝔪_B`, and equality of ambient images
`𝔪_A = 𝔪_B ∩ A` inside `R`. -/
theorem le_tfae {A B : LocalSubring R} (h : A.toSubring ≤ B.toSubring) :
    List.TFAE
      [A ≤ B,
       IsLocalHom (Subring.inclusion h),
       B.maximalIdeal.comap (Subring.inclusion h) = A.maximalIdeal,
       A.maximalIdeal.map (Subring.inclusion h) ≤ B.maximalIdeal,
       (Subtype.val '' (A.maximalIdeal : Set A.toSubring)) =
         (Subtype.val '' (B.maximalIdeal : Set B.toSubring)) ∩ (A.toSubring : Set R)] := by
  tfae_have 1 ↔ 2 := ⟨fun ⟨_, hloc⟩ ↦ hloc, fun hloc ↦ ⟨h, hloc⟩⟩
  tfae_have 2 ↔ 3 := (IsLocalRing.local_hom_tfae (Subring.inclusion h)).out 1 5
  tfae_have 2 ↔ 4 := (IsLocalRing.local_hom_tfae (Subring.inclusion h)).out 1 3
  tfae_have 3 ↔ 5 := by
    refine ⟨fun hcomap ↦ Set.ext fun r ↦ ⟨?_, ?_⟩, fun hset ↦ Ideal.ext fun a ↦ ?_⟩
    · rintro ⟨a, ha, rfl⟩
      have haB : Subring.inclusion h a ∈ B.maximalIdeal := by
        rw [← Ideal.mem_comap, hcomap]; exact ha
      exact ⟨⟨Subring.inclusion h a, haB, rfl⟩, a.property⟩
    · rintro ⟨⟨b, hb, hbr⟩, hrA⟩
      refine ⟨⟨r, hrA⟩, ?_, rfl⟩
      have hmem : (⟨r, hrA⟩ : A.toSubring) ∈ B.maximalIdeal.comap (Subring.inclusion h) := by
        rw [Ideal.mem_comap, show Subring.inclusion h ⟨r, hrA⟩ = b from Subtype.ext hbr.symm]
        exact hb
      rwa [← hcomap]
    · rw [Ideal.mem_comap]
      refine ⟨fun haB ↦ ?_, fun haA ↦ ?_⟩
      · have hmem : (a : R) ∈ Subtype.val '' (B.maximalIdeal : Set B.toSubring) ∩
            (A.toSubring : Set R) := ⟨⟨Subring.inclusion h a, haB, rfl⟩, a.property⟩
        rw [← hset] at hmem
        obtain ⟨a', ha', ha'r⟩ := hmem
        exact Subtype.ext ha'r ▸ ha'
      · have hmem : (a : R) ∈ Subtype.val '' (A.maximalIdeal : Set A.toSubring) := ⟨a, haA, rfl⟩
        rw [hset] at hmem
        obtain ⟨⟨b, hb, hbr⟩, _⟩ := hmem
        rwa [show Subring.inclusion h a = b from Subtype.ext hbr.symm]
  tfae_finish

/-- Given `h : A.toSubring ≤ B.toSubring`, domination `A ≤ B` holds iff `Subring.inclusion h` is
a local homomorphism. -/
lemma le_iff_isLocalHom_of_le {A B : LocalSubring R} (h : A.toSubring ≤ B.toSubring) :
    A ≤ B ↔ IsLocalHom (Subring.inclusion h) := (le_tfae h).out 1 2

/-- Given `h : A.toSubring ≤ B.toSubring`, domination `A ≤ B` holds iff `B.maximalIdeal` contracts
to `A.maximalIdeal`. -/
lemma le_iff_comap_maximalIdeal_of_le {A B : LocalSubring R} (h : A.toSubring ≤ B.toSubring) :
    A ≤ B ↔ B.maximalIdeal.comap (Subring.inclusion h) = A.maximalIdeal := (le_tfae h).out 1 3

/-- Given `h : A.toSubring ≤ B.toSubring`, domination `A ≤ B` holds iff the extension of
`A.maximalIdeal` along `Subring.inclusion h` is contained in `B.maximalIdeal`. -/
lemma le_iff_map_maximalIdeal_le_of_le {A B : LocalSubring R} (h : A.toSubring ≤ B.toSubring) :
    A ≤ B ↔ A.maximalIdeal.map (Subring.inclusion h) ≤ B.maximalIdeal := (le_tfae h).out 1 4

/-- Given `h : A.toSubring ≤ B.toSubring`, domination `A ≤ B` holds iff the ambient image of
`A.maximalIdeal` in `R` equals the intersection of the ambient image of `B.maximalIdeal` with
`A.toSubring`. -/
lemma le_iff_image_maximalIdeal_eq_of_le {A B : LocalSubring R} (h : A.toSubring ≤ B.toSubring) :
    A ≤ B ↔ (Subtype.val '' (A.maximalIdeal : Set A.toSubring)) =
      (Subtype.val '' (B.maximalIdeal : Set B.toSubring)) ∩ (A.toSubring : Set R) :=
  (le_tfae h).out 1 5

/-- Unconditional domination characterization via maximal ideal contraction. -/
theorem le_iff_comap_maximalIdeal {A B : LocalSubring R} :
    A ≤ B ↔ ∃ h : A.toSubring ≤ B.toSubring,
      B.maximalIdeal.comap (Subring.inclusion h) = A.maximalIdeal :=
  ⟨fun hab ↦ ⟨hab.1, (le_iff_comap_maximalIdeal_of_le hab.1).mp hab⟩,
   fun ⟨h, hcomap⟩ ↦ (le_iff_comap_maximalIdeal_of_le h).mpr hcomap⟩

/-- Unconditional domination characterization via maximal ideal extension. -/
theorem le_iff_map_maximalIdeal_le {A B : LocalSubring R} :
    A ≤ B ↔ ∃ h : A.toSubring ≤ B.toSubring,
      A.maximalIdeal.map (Subring.inclusion h) ≤ B.maximalIdeal :=
  ⟨fun hab ↦ ⟨hab.1, (le_iff_map_maximalIdeal_le_of_le hab.1).mp hab⟩,
   fun ⟨h, hmap⟩ ↦ (le_iff_map_maximalIdeal_le_of_le h).mpr hmap⟩

/-- Unconditional domination characterization via ambient subsets of `R`. -/
theorem le_iff_image_maximalIdeal_eq {A B : LocalSubring R} :
    A ≤ B ↔ A.toSubring ≤ B.toSubring ∧
      (Subtype.val '' (A.maximalIdeal : Set A.toSubring)) =
        (Subtype.val '' (B.maximalIdeal : Set B.toSubring)) ∩ (A.toSubring : Set R) :=
  ⟨fun hab ↦ ⟨hab.1, (le_iff_image_maximalIdeal_eq_of_le hab.1).mp hab⟩,
   fun ⟨h, himg⟩ ↦ (le_iff_image_maximalIdeal_eq_of_le h).mpr himg⟩

/-- The canonical injective residue field homomorphism `A.ResidueField →+* B.ResidueField` induced
by a domination relation `A ≤ B` of local subrings of `R`. -/
noncomputable def residueFieldMap {A B : LocalSubring R} (hab : A ≤ B) :
    A.ResidueField →+* B.ResidueField :=
  @IsLocalRing.ResidueField.map _ _ _ _ _ _ (Subring.inclusion hab.1) hab.2

/-- Definitional unfolding of `LocalSubring.residueFieldMap`. -/
lemma residueFieldMap_def {A B : LocalSubring R} (hab : A ≤ B) :
    residueFieldMap hab =
      @IsLocalRing.ResidueField.map _ _ _ _ _ _ (Subring.inclusion hab.1) hab.2 := rfl

/-- `LocalSubring.residueFieldMap hab` sends `A.residue x` to
`B.residue (Subring.inclusion hab.1 x)`. -/
@[simp, grind =]
lemma residueFieldMap_residue {A B : LocalSubring R} (hab : A ≤ B) (x : A.toSubring) :
    residueFieldMap hab (A.residue x) = B.residue (Subring.inclusion hab.1 x) := rfl

/-- Compatibility of `LocalSubring.residueFieldMap hab` with residue projections. -/
lemma residueFieldMap_comp_residue {A B : LocalSubring R} (hab : A ≤ B) :
    (residueFieldMap hab).comp A.residue = B.residue.comp (Subring.inclusion hab.1) := rfl

/-- Functorial identity law for `LocalSubring.residueFieldMap`. -/
@[simp]
theorem residueFieldMap_refl (A : LocalSubring R) :
    residueFieldMap (le_refl A) = RingHom.id A.ResidueField := by
  ext x; obtain ⟨a, rfl⟩ := A.residue_surjective x; rfl

/-- Functorial composition law for `LocalSubring.residueFieldMap` along `A ≤ B ≤ C`. -/
theorem residueFieldMap_trans {A B C : LocalSubring R} (hab : A ≤ B) (hbc : B ≤ C) :
    residueFieldMap (hab.trans hbc) =
      (residueFieldMap hbc).comp (residueFieldMap hab) := by
  ext x; obtain ⟨a, rfl⟩ := A.residue_surjective x; rfl

/-- Pointwise functoriality of `LocalSubring.residueFieldMap` along `A ≤ B ≤ C`. -/
@[simp]
lemma residueFieldMap_trans_apply {A B C : LocalSubring R} (hab : A ≤ B) (hbc : B ≤ C)
    (x : A.ResidueField) :
    residueFieldMap hbc (residueFieldMap hab x) = residueFieldMap (hab.trans hbc) x := by
  rw [residueFieldMap_trans hab hbc, RingHom.comp_apply]

/-- The residue field homomorphism induced by domination of local subrings is injective. -/
theorem residueFieldMap_injective {A B : LocalSubring R} (hab : A ≤ B) :
    Function.Injective (residueFieldMap hab) :=
  RingHom.injective (residueFieldMap hab)

end DominationTFAE

/-! ### 2. Directed suprema in the domination poset -/

section DirectedSupremum

variable {R ι : Type*} [CommRing R]

/-- The directed union `⨆ i, (D i).toSubring` of a nonempty directed family `D : ι → LocalSubring R`
with respect to domination, equipped with its induced local subring structure. -/
def iSupOfDirected [Nonempty ι] (D : ι → LocalSubring R) (hD : Directed (· ≤ ·) D) :
    LocalSubring R where
  toSubring := ⨆ i, (D i).toSubring
  isLocalRing := by
    have hdir : Directed (· ≤ ·) (fun i ↦ (D i).toSubring) :=
      hD.mono_comp _ LocalSubring.toSubring_mono
    have : Nontrivial (⨆ i, (D i).toSubring : Subring R) := by
      obtain ⟨i₀⟩ := ‹Nonempty ι›
      exact ⟨⟨0, 1, fun h01 ↦ zero_ne_one (α := (D i₀).toSubring) (Subtype.ext congr(($h01).val))⟩⟩
    refine ⟨fun {a b} hab ↦ ?_⟩
    obtain ⟨i, hai⟩ := (Subring.mem_iSup_of_directed hdir).mp a.property
    obtain ⟨j, hbj⟩ := (Subring.mem_iSup_of_directed hdir).mp b.property
    obtain ⟨k, hik, hjk⟩ := hD i j
    have hab_k : (⟨a.val, hik.1 hai⟩ : (D k).toSubring) + ⟨b.val, hjk.1 hbj⟩ = 1 :=
      Subtype.ext congr(($hab).val)
    exact (IsLocalRing.isUnit_or_isUnit_of_add_one hab_k).imp
      (fun hu ↦ hu.map (Subring.inclusion (le_iSup (fun t ↦ (D t).toSubring) k)))
      (fun hu ↦ hu.map (Subring.inclusion (le_iSup (fun t ↦ (D t).toSubring) k)))

/-- The underlying subring of `iSupOfDirected D hD` is `⨆ i, (D i).toSubring`. -/
@[simp, grind =]
lemma toSubring_iSupOfDirected [Nonempty ι] (D : ι → LocalSubring R) (hD : Directed (· ≤ ·) D) :
    (iSupOfDirected D hD).toSubring = ⨆ i, (D i).toSubring := rfl

/-- An element `r : R` lies in `(iSupOfDirected D hD).toSubring` iff `r ∈ (D i).toSubring` for
some `i`. -/
lemma mem_toSubring_iSupOfDirected_iff [Nonempty ι] (D : ι → LocalSubring R)
    (hD : Directed (· ≤ ·) D) (r : R) :
    r ∈ (iSupOfDirected D hD).toSubring ↔ ∃ i, r ∈ (D i).toSubring :=
  Subring.mem_iSup_of_directed (hD.mono_comp _ LocalSubring.toSubring_mono)

/-- Every member `D i` of a nonempty directed family is dominated by `iSupOfDirected D hD`. -/
theorem le_iSupOfDirected [Nonempty ι] (D : ι → LocalSubring R)
    (hD : Directed (· ≤ ·) D) (i : ι) :
    D i ≤ iSupOfDirected D hD := by
  have hdir : Directed (· ≤ ·) (fun t ↦ (D t).toSubring) :=
    hD.mono_comp _ LocalSubring.toSubring_mono
  refine ⟨le_iSup (fun t ↦ (D t).toSubring) i, ⟨?_⟩⟩
  rintro ⟨a, ha⟩ hu
  obtain ⟨⟨b, hb⟩, hab⟩ := isUnit_iff_exists_inv.mp hu
  obtain ⟨j, hbj⟩ := (Subring.mem_iSup_of_directed hdir).mp hb
  obtain ⟨k, hik, hjk⟩ := hD i j
  apply hik.2.map_nonunit
  exact isUnit_iff_exists_inv.mpr ⟨⟨b, hjk.1 hbj⟩, Subtype.ext congr(($hab).val)⟩

/-- Any local subring `E` dominating every `D i` also dominates `iSupOfDirected D hD`. -/
theorem iSupOfDirected_le [Nonempty ι] (D : ι → LocalSubring R)
    (hD : Directed (· ≤ ·) D) {E : LocalSubring R} (hE : ∀ i, D i ≤ E) :
    iSupOfDirected D hD ≤ E := by
  have hdir : Directed (· ≤ ·) (fun t ↦ (D t).toSubring) :=
    hD.mono_comp _ LocalSubring.toSubring_mono
  refine ⟨iSup_le fun i ↦ (hE i).1, ⟨?_⟩⟩
  rintro ⟨a, ha⟩ hu
  obtain ⟨i, hai⟩ := (Subring.mem_iSup_of_directed hdir).mp ha
  exact ((hE i).2.map_nonunit (a := ⟨a, hai⟩) hu).map
    (Subring.inclusion (le_iSup (fun t ↦ (D t).toSubring) i))

/-- Universal property of `iSupOfDirected D hD` in the domination poset:
`iSupOfDirected D hD ≤ E ↔ ∀ i, D i ≤ E`. -/
@[simp]
lemma iSupOfDirected_le_iff [Nonempty ι] (D : ι → LocalSubring R)
    (hD : Directed (· ≤ ·) D) {E : LocalSubring R} :
    iSupOfDirected D hD ≤ E ↔ ∀ i, D i ≤ E :=
  ⟨fun h i ↦ (le_iSupOfDirected D hD i).trans h, iSupOfDirected_le D hD⟩

/-- The directed union `iSupOfDirected D hD` is the least upper bound of `Set.range D` in the
domination poset `LocalSubring R`. -/
theorem isLUB_iSupOfDirected [Nonempty ι] (D : ι → LocalSubring R) (hD : Directed (· ≤ ·) D) :
    IsLUB (Set.range D) (iSupOfDirected D hD) :=
  ⟨by rintro _ ⟨i, rfl⟩; exact le_iSupOfDirected D hD i,
   fun _ hE ↦ iSupOfDirected_le D hD fun i ↦ hE ⟨i, rfl⟩⟩

/-- Existential characterization of the maximal ideal of a directed union of local subrings:
`x ∈ 𝔪_D` if and only if `x` belongs to `𝔪_{D i}` for some index `i` with `x ∈ D i`. -/
theorem mem_maximalIdeal_iSupOfDirected_iff_exists [Nonempty ι] (D : ι → LocalSubring R)
    (hD : Directed (· ≤ ·) D) (x : (iSupOfDirected D hD).toSubring) :
    x ∈ (iSupOfDirected D hD).maximalIdeal ↔
      ∃ i, ∃ hx : x.val ∈ (D i).toSubring,
        (⟨x.val, hx⟩ : (D i).toSubring) ∈ (D i).maximalIdeal := by
  have hdir : Directed (· ≤ ·) (fun t ↦ (D t).toSubring) :=
    hD.mono_comp _ LocalSubring.toSubring_mono
  refine ⟨fun hx ↦ ?_, ?_⟩
  · obtain ⟨i, hxi⟩ := (Subring.mem_iSup_of_directed hdir).mp x.property
    have hdom := le_iSupOfDirected D hD i
    refine ⟨i, hxi, ?_⟩
    rw [← (le_iff_comap_maximalIdeal_of_le hdom.1).mp hdom, Ideal.mem_comap]; exact hx
  · rintro ⟨i, hxi, hmem⟩
    have hdom := le_iSupOfDirected D hD i
    rwa [← (le_iff_comap_maximalIdeal_of_le hdom.1).mp hdom, Ideal.mem_comap] at hmem

/-- Universal characterization of the maximal ideal of a directed union of local subrings:
`x ∈ 𝔪_D` if and only if `x` belongs to `𝔪_{D i}` for every index `i` with `x ∈ D i`. -/
theorem mem_maximalIdeal_iSupOfDirected_iff_forall [Nonempty ι] (D : ι → LocalSubring R)
    (hD : Directed (· ≤ ·) D) (x : (iSupOfDirected D hD).toSubring) :
    x ∈ (iSupOfDirected D hD).maximalIdeal ↔
      ∀ i, ∀ hx : x.val ∈ (D i).toSubring,
        (⟨x.val, hx⟩ : (D i).toSubring) ∈ (D i).maximalIdeal := by
  have hdir : Directed (· ≤ ·) (fun t ↦ (D t).toSubring) :=
    hD.mono_comp _ LocalSubring.toSubring_mono
  refine ⟨fun hx i hxi ↦ ?_, fun hfor ↦ ?_⟩
  · have hdom := le_iSupOfDirected D hD i
    rw [← (le_iff_comap_maximalIdeal_of_le hdom.1).mp hdom, Ideal.mem_comap]; exact hx
  · obtain ⟨i, hxi⟩ := (Subring.mem_iSup_of_directed hdir).mp x.property
    exact (mem_maximalIdeal_iSupOfDirected_iff_exists D hD x).mpr ⟨i, hxi, hfor i hxi⟩

end DirectedSupremum

/-! ### 3. Prime center of a local subring and domination adjunction for `ofPrime` -/

section CenterCommRing

variable {R : Type*} [CommRing R]

/-- The prime center `𝔠_S(A) = 𝔪_A ∩ S` of a local subring `A : LocalSubring R` on a subring
`S : Subring R` contained in `A.toSubring`. -/
def center (A : LocalSubring R) {S : Subring R} (h : S ≤ A.toSubring) : Ideal S :=
  A.maximalIdeal.comap (Subring.inclusion h)

/-- Definitional unfolding of `LocalSubring.center`. -/
lemma center_def (A : LocalSubring R) {S : Subring R} (h : S ≤ A.toSubring) :
    A.center h = A.maximalIdeal.comap (Subring.inclusion h) := rfl

/-- Membership criterion for the prime center `A.center h` on a subring `S ≤ A.toSubring`. -/
@[simp, grind =]
lemma mem_center_iff (A : LocalSubring R) {S : Subring R} (h : S ≤ A.toSubring) (x : S) :
    x ∈ A.center h ↔ (⟨x.val, h x.property⟩ : A.toSubring) ∈ A.maximalIdeal := Iff.rfl

/-- The center `A.center h` of a local subring `A` on any subring `S ≤ A.toSubring` is prime. -/
instance instIsPrimeCenter (A : LocalSubring R) {S : Subring R} (h : S ≤ A.toSubring) :
    (A.center h).IsPrime :=
  Ideal.IsPrime.comap (Subring.inclusion h)

/-- The center of a local subring `A` on itself is `A.maximalIdeal`. -/
@[simp]
lemma center_self (A : LocalSubring R) :
    A.center (le_refl A.toSubring) = A.maximalIdeal := Ideal.comap_id A.maximalIdeal

/-- Dominating local subrings `A ≤ B` have the same center on any common subring
`S ≤ A.toSubring`. -/
lemma center_eq_of_le {A B : LocalSubring R} (hab : A ≤ B) {S : Subring R} (hSA : S ≤ A.toSubring) :
    B.center (hSA.trans hab.1) = A.center hSA := by
  ext x
  rw [mem_center_iff, mem_center_iff, ← (le_iff_comap_maximalIdeal_of_le hab.1).mp hab,
    Ideal.mem_comap]
  rfl

end CenterCommRing

section CenterField

variable {K : Type*} [Field K]

/-- The center of the prime localization `LocalSubring.ofPrime S P` on `S` recovers `P`. -/
@[simp]
theorem center_ofPrime (S : Subring K) (P : Ideal S) [P.IsPrime] :
    (ofPrime S P).center (le_ofPrime S P) = P := by
  ext x
  exact IsLocalization.AtPrime.to_map_mem_maximal_iff (ofPrime S P).toSubring P x

/-- Universal domination adjunction for prime localizations inside a field: `ofPrime S P ≤ A`
if and only if `S ≤ A.toSubring` and the center of `A` on `S` equals `P`. -/
theorem ofPrime_le_iff (S : Subring K) (P : Ideal S) [P.IsPrime] (A : LocalSubring K) :
    ofPrime S P ≤ A ↔ ∃ h : S ≤ A.toSubring, A.center h = P := by
  refine ⟨fun hOA ↦ ⟨(le_ofPrime S P).trans hOA.1, ?_⟩, ?_⟩
  · rw [center_eq_of_le hOA (le_ofPrime S P), center_ofPrime]
  · rintro ⟨hSA, hc⟩
    have hu_ne_zero : ∀ u : P.primeCompl, (u.val : K) ≠ 0 := by
      intro u h0
      have hzero : u.val = (0 : S) := Subtype.ext h0
      exact u.property (hzero ▸ P.zero_mem)
    have hunit : ∀ u : P.primeCompl, (u.val : K)⁻¹ ∈ A.toSubring := by
      intro u
      have hu_not_mem : u.val ∉ A.center hSA := by rw [hc]; exact u.property
      rw [mem_center_iff, mem_maximalIdeal_iff, not_not] at hu_not_mem
      obtain ⟨v, hv⟩ := isUnit_iff_exists_inv.mp hu_not_mem
      exact eq_inv_of_mul_eq_one_right congr(($hv).val) ▸ v.property
    have hsub : (ofPrime S P).toSubring ≤ A.toSubring := by
      rintro z hz
      obtain ⟨⟨a, u⟩, heq⟩ := IsLocalization.surj P.primeCompl (⟨z, hz⟩ : (ofPrime S P).toSubring)
      have hz_mul : z * (u.val : K) = (a : K) := congr(($heq).val)
      have hz_eq : z = (a : K) * (u.val : K)⁻¹ := by
        rw [← hz_mul, mul_assoc, mul_inv_cancel₀ (hu_ne_zero u), mul_one]
      exact hz_eq ▸ A.toSubring.mul_mem (hSA a.property) (hunit u)
    refine (le_iff_map_maximalIdeal_le_of_le hsub).mpr ?_
    rw [maximalIdeal_def (ofPrime S P), ← IsLocalization.AtPrime.map_eq_maximalIdeal P,
      Ideal.map_map, Ideal.map_le_iff_le_comap]
    intro a ha
    have hcomp : (Subring.inclusion hsub).comp (algebraMap S (ofPrime S P).toSubring) =
        Subring.inclusion hSA := rfl
    rw [Ideal.mem_comap, hcomp]
    rw [← hc] at ha
    exact ha

end CenterField

section DominationWitnessesRat

/-- Concrete `[Nontrivial]` domination and non-domination witness in `LocalSubring ℚ`: the prime
localization of `(Int.castRingHom ℚ).range` at `(2)` is contained as a subring in `⊤ : Subring ℚ`,
dominates itself, and is not dominated by `LocalSubring.mk ⊤` (`2` becomes a unit in `ℚ`). -/
theorem exists_subring_le_and_not_domination_rat :
    ∃ A B : LocalSubring ℚ, A ≤ A ∧ A.toSubring ≤ B.toSubring ∧ ¬ A ≤ B := by
  let S : Subring ℚ := (Int.castRingHom ℚ).range
  let e : ℤ ≃+* S := RingEquiv.ofBijective (Int.castRingHom ℚ).rangeRestrict
    ⟨fun a b h ↦ Int.cast_injective (congrArg Subtype.val h),
     (Int.castRingHom ℚ).rangeRestrict_surjective⟩
  have hp2 : Prime (2 : ℤ) := Int.prime_iff_natAbs_prime.mpr Nat.prime_two
  have hprime_int : (Ideal.span {(2 : ℤ)}).IsPrime :=
    (Ideal.span_singleton_prime (by decide)).mpr hp2
  let P : Ideal S := (Ideal.span {(2 : ℤ)}).map e.toRingHom
  have : P.IsPrime := Ideal.map_isPrime_of_equiv e
  let A : LocalSubring ℚ := ofPrime S P
  let B : LocalSubring ℚ := LocalSubring.mk ⊤
  refine ⟨A, B, le_rfl, le_top, fun hAB ↦ ?_⟩
  have h2_mem_P : e 2 ∈ P := Ideal.mem_map_of_mem e.toRingHom (Ideal.subset_span rfl)
  have h2_mem_c : e 2 ∈ A.center (le_ofPrime S P) := by rwa [center_ofPrime]
  have h2_mem_B : e 2 ∈ B.center ((le_ofPrime S P).trans hAB.1) := by
    rwa [center_eq_of_le hAB (le_ofPrime S P)]
  rw [mem_center_iff, mem_maximalIdeal_iff] at h2_mem_B
  refine h2_mem_B (isUnit_iff_exists_inv.mpr ⟨⟨(2⁻¹ : ℚ), trivial⟩, Subtype.ext ?_⟩)
  change ((e 2 : S) : ℚ) * 2⁻¹ = 1
  have he2 : ((e 2 : S) : ℚ) = 2 := rfl
  rw [he2]
  norm_num

end DominationWitnessesRat

end LocalSubring
