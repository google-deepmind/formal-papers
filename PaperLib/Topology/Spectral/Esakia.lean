module

public import PaperLib.Logic.NonClassical.EsakiaDuality
public import PaperLib.Order.Heyting.Brouwerian
public import PaperLib.Topology.Sets.SpecializationClosure.Defs
public import Mathlib.Data.ZMod.Defs
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import Mathlib.Topology.WithTopology

import Mathlib.RingTheory.Spectrum.Prime.Noetherian

/-!
# Esakia Characterization of the Priestley Dual of a Spectral Space

This module develops the Priestley–Esakia bridge on spectral topological spaces:

1. **`TopologicalSpace.PriestleyDual`**: equips `Specialization X` with the constructible topology
   induced along `Specialization.ofEquiv`, with canonical equivalences `toPriestleyDual` and
   `ofPriestleyDual`, reverse-specialization order (`le_iff_specializes`), homeomorphism
   `withConstructibleTopologyHomeomorph`, and `CompactSpace`, `T2Space`, `PriestleySpace`
   instances on spectral spaces.
2. **Clopen upper sets and constructible calculus**: provides `DistribLattice (CompactOpens X)`,
   `TopologicalSpace.PriestleyDual.clopenUpperSetOrderIsoCompactOpens`,
   `TopologicalSpace.isClopen_priestleyDual_iff_isConstructible`, the
   `lowerClosure`–`specializationClosure` bridge, and finite-union decomposition of constructible
   sets into differences of compact opens.
3. **Esakia characterization**: proves for any spectral space $X$ that `EsakiaSpace (PriestleyDual
   X)` holds iff `IsHeytingLattice (CompactOpens X)`
   (`SpectralSpace.esakiaSpace_priestleyDual_iff_isHeytingLattice_compactOpens`), iff
   `specializationClosure` preserves constructibility
   (`SpectralSpace.esakiaSpace_priestleyDual_iff_forall_isConstructible_specializationClosure`),
   and deduces sufficiency for Noetherian and finite spectral spaces.
4. **Positive and negative witnesses**: proves `EsakiaSpace (PriestleyDual _)` for
   `PrimeSpectrum (ZMod 2)`, `Prop`, and `PrimeSpectrum ℤ`, and constructs
   `TopologicalSpace.OptionNatFiniteOrUniv` on `Option ℕ` whose compact opens are order-isomorphic
   to `Order.FiniteOrUniv ℕ`, failing both `IsHeytingLattice` and `EsakiaSpace`.

## Main declarations

- `TopologicalSpace.CompactOpens.instDistribLattice`,
  `TopologicalSpace.CompactOpens.orderIsoOpens`: distributive lattice and Noetherian `Opens` iso.
- `TopologicalSpace.PriestleyDual`, `TopologicalSpace.PriestleyDual.toPriestleyDual`,
  `TopologicalSpace.PriestleyDual.ofPriestleyDual`,
  `TopologicalSpace.PriestleyDual.le_iff_specializes`,
  `TopologicalSpace.PriestleyDual.withConstructibleTopologyHomeomorph`,
  `TopologicalSpace.PriestleyDual.instCompactSpace`, `TopologicalSpace.PriestleyDual.instT2Space`,
  `TopologicalSpace.PriestleyDual.instPriestleySpace`: Priestley dual of a topological space.
- `TopologicalSpace.PriestleyDual.clopenUpperSetOrderIsoCompactOpens`,
  `TopologicalSpace.isClopen_priestleyDual_iff_isConstructible`,
  `TopologicalSpace.PriestleyDual.image_ofPriestleyDual_lowerClosure`,
  `TopologicalSpace.isConstructible_iff_exists_finset_sdiff`: clopen upper sets and constructible
  calculus.
- `SpectralSpace.esakiaSpace_priestleyDual_iff_isHeytingLattice_compactOpens`,
  `SpectralSpace.esakiaSpace_priestleyDual_iff_forall_isConstructible_specializationClosure`,
  `SpectralSpace.esakiaSpace_priestleyDual_of_noetherianSpace`,
  `SpectralSpace.esakiaSpace_priestleyDual_of_finite`: Esakia characterization and sufficiency.
- `PrimeSpectrum.nonempty_zmod_two`, `PrimeSpectrum.finite_zmod_two`,
  `PrimeSpectrum.nontrivial_compactOpens_zmod_two`,
  `PrimeSpectrum.isHeytingLattice_compactOpens_zmod_two`,
  `PrimeSpectrum.esakiaSpace_priestleyDual_zmod_two`,
  `SpectralSpace.nontrivial_not_discreteTopology_prop_esakia`,
  `PrimeSpectrum.esakiaSpace_priestleyDual_of_isNoetherianRing`,
  `PrimeSpectrum.esakiaSpace_priestleyDual_int`: positive witnesses.
- `TopologicalSpace.optionNatFiniteOrUnivTopology`, `TopologicalSpace.OptionNatFiniteOrUniv`,
  `TopologicalSpace.OptionNatFiniteOrUniv.instSpectralSpace`,
  `TopologicalSpace.OptionNatFiniteOrUniv.compactOpensOrderIsoFiniteOrUniv`,
  `TopologicalSpace.OptionNatFiniteOrUniv.not_isHeytingLattice_compactOpens`,
  `TopologicalSpace.OptionNatFiniteOrUniv.not_esakiaSpace_priestleyDual`,
  `SpectralSpace.exists_nontrivial_spectralSpace_not_esakiaSpace_priestleyDual`: negative witness.

## References

* Evgeny Kuznetsov, *The Algebra of compact-open subsets in the spectrum of the ring $C(T)$ for
  an infinite compact Hausdorff space $T$*, arXiv:2608.08251 (2026) (source licensed under CC BY
  4.0).
-/

@[expose] public section

open Set Topology

namespace TopologicalSpace

/-! ### Distributive lattice structure on `CompactOpens` -/

namespace CompactOpens

/-- Any quasi-separated topological space induces a distributive lattice structure on
`TopologicalSpace.CompactOpens X`. -/
instance instDistribLattice {X : Type*} [TopologicalSpace X] [QuasiSeparatedSpace X] :
    DistribLattice (CompactOpens X) where
  __ := (inferInstance : SemilatticeSup (CompactOpens X))
  __ := (inferInstance : SemilatticeInf (CompactOpens X))
  le_sup_inf _ _ _ _ hx := hx.1.elim Or.inl fun hV ↦ hx.2.elim Or.inl fun hW ↦ Or.inr ⟨hV, hW⟩

@[simp, grind =] lemma mem_finsetInf_iff {X ι : Type*} [TopologicalSpace X] [CompactSpace X]
    [QuasiSeparatedSpace X] {s : Finset ι} {f : ι → CompactOpens X} {x : X} :
    x ∈ s.inf f ↔ ∀ i ∈ s, x ∈ f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [← SetLike.mem_coe]
  | insert a s _ h =>
    rw [Finset.inf_insert, ← SetLike.mem_coe, CompactOpens.coe_inf, Set.mem_inter_iff,
      SetLike.mem_coe, SetLike.mem_coe, h, Finset.forall_mem_insert]

/-- On any Noetherian space, every open set is compact, giving an order isomorphism
`CompactOpens X ≃o Opens X`. -/
def orderIsoOpens (X : Type*) [TopologicalSpace X] [NoetherianSpace X] :
    CompactOpens X ≃o Opens X where
  toFun := CompactOpens.toOpens
  invFun U := ⟨⟨U.carrier, NoetherianSpace.isCompact U.carrier⟩, U.is_open'⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

@[simp, grind =] lemma coe_orderIsoOpens_apply {X : Type*} [TopologicalSpace X]
    [NoetherianSpace X] (U : CompactOpens X) : ((orderIsoOpens X U : Opens X) : Set X) = U := rfl

@[simp, grind =] lemma coe_orderIsoOpens_symm_apply {X : Type*} [TopologicalSpace X]
    [NoetherianSpace X] (U : Opens X) :
    (((orderIsoOpens X).symm U : CompactOpens X) : Set X) = U := rfl

end CompactOpens

/-! ### The Priestley dual of a topological space -/

/-- The Priestley dual `PriestleyDual X` of a topological space `X`, defined as the specialization
order `Specialization X` equipped with the constructible topology induced along
`Specialization.ofEquiv`. -/
def PriestleyDual (X : Type*) [TopologicalSpace X] : Type _ :=
  WithTopology (Specialization X)
    (TopologicalSpace.induced Specialization.ofEquiv (constructibleTopology X))

namespace PriestleyDual

section Basic

variable {X : Type*} [TopologicalSpace X]

/-- The constructible topology on `PriestleyDual X`, induced from `WithTopology`. -/
instance instTopologicalSpace : TopologicalSpace (PriestleyDual X) :=
  inferInstanceAs (TopologicalSpace (WithTopology (Specialization X)
    (TopologicalSpace.induced Specialization.ofEquiv (constructibleTopology X))))

/-- The specialization-dual preorder on `PriestleyDual X` (`x ≤ y` iff `y` specializes to `x` in
`X`). -/
instance instPreorder : Preorder (PriestleyDual X) :=
  inferInstanceAs (Preorder (WithTopology (Specialization X)
    (TopologicalSpace.induced Specialization.ofEquiv (constructibleTopology X))))

/-- Canonical equivalence `X ≃ PriestleyDual X`. -/
def toPriestleyDual : X ≃ PriestleyDual X :=
  Specialization.toEquiv.trans
    (WithTopology.equiv (Specialization X)
      (TopologicalSpace.induced Specialization.ofEquiv (constructibleTopology X))).symm

/-- Canonical equivalence `PriestleyDual X ≃ X`. -/
def ofPriestleyDual : PriestleyDual X ≃ X :=
  (WithTopology.equiv (Specialization X)
    (TopologicalSpace.induced Specialization.ofEquiv (constructibleTopology X))).trans
    Specialization.ofEquiv

@[simp, grind =] lemma toPriestleyDual_ofPriestleyDual (x : PriestleyDual X) :
    toPriestleyDual (ofPriestleyDual x) = x := rfl

@[simp, grind =] lemma ofPriestleyDual_toPriestleyDual (x : X) :
    ofPriestleyDual (toPriestleyDual x) = x := rfl

@[simp] lemma toPriestleyDual_symm : (toPriestleyDual (X := X)).symm = ofPriestleyDual := rfl

@[simp] lemma ofPriestleyDual_symm : (ofPriestleyDual (X := X)).symm = toPriestleyDual := rfl

/-- Injectivity of `toPriestleyDual`. -/
theorem toPriestleyDual_injective : Function.Injective (toPriestleyDual (X := X)) :=
  toPriestleyDual.injective

/-- Injectivity of `ofPriestleyDual`. -/
theorem ofPriestleyDual_injective : Function.Injective (ofPriestleyDual (X := X)) :=
  ofPriestleyDual.injective

/-- Injectivity equivalence for `toPriestleyDual`. -/
theorem toPriestleyDual_inj {a b : X} : toPriestleyDual a = toPriestleyDual b ↔ a = b :=
  toPriestleyDual_injective.eq_iff

/-- Injectivity equivalence for `ofPriestleyDual`. -/
theorem ofPriestleyDual_inj {x y : PriestleyDual X} :
    ofPriestleyDual x = ofPriestleyDual y ↔ x = y := ofPriestleyDual_injective.eq_iff

/-- Preimage under `toPriestleyDual` equals image under `ofPriestleyDual`. -/
theorem toPriestleyDual_preimage_eq_image_ofPriestleyDual (s : Set (PriestleyDual X)) :
    toPriestleyDual ⁻¹' s = ofPriestleyDual '' s := by ext a; simp

/-- Preimage under `ofPriestleyDual` equals image under `toPriestleyDual`. -/
theorem ofPriestleyDual_preimage_eq_image_toPriestleyDual (s : Set X) :
    ofPriestleyDual ⁻¹' s = toPriestleyDual '' s := by ext x; simp

/-- When `X` is `T₀`, the specialization-dual preorder on `PriestleyDual X` is a partial order. -/
instance instPartialOrder [T0Space X] : PartialOrder (PriestleyDual X) where
  __ := instPreorder
  le_antisymm _ _ hxy hyx := ofPriestleyDual_injective (Specializes.antisymm hyx hxy).eq

/-- `PriestleyDual X` is nonempty whenever `X` is nonempty. -/
instance instNonempty [Nonempty X] : Nonempty (PriestleyDual X) :=
  (ofPriestleyDual (X := X)).nonempty

/-- `PriestleyDual X` is inhabited whenever `X` is inhabited. -/
instance instInhabited [Inhabited X] : Inhabited (PriestleyDual X) := ⟨toPriestleyDual default⟩

/-- `PriestleyDual X` is subsingleton whenever `X` is subsingleton. -/
instance instSubsingleton [Subsingleton X] : Subsingleton (PriestleyDual X) :=
  (toPriestleyDual (X := X)).symm.subsingleton

/-- `PriestleyDual X` is nontrivial whenever `X` is nontrivial. -/
instance instNontrivial [Nontrivial X] : Nontrivial (PriestleyDual X) :=
  (toPriestleyDual_injective (X := X)).nontrivial

/-- `PriestleyDual X` is finite whenever `X` is finite. -/
instance instFinite [Finite X] : Finite (PriestleyDual X) := Finite.of_equiv X toPriestleyDual

/-- Order comparison `x ≤ y` in `PriestleyDual X` coincides with reverse topological specialization
`ofPriestleyDual y ⤳ ofPriestleyDual x` in `X`. -/
theorem le_iff_specializes {x y : PriestleyDual X} :
    x ≤ y ↔ ofPriestleyDual y ⤳ ofPriestleyDual x := Iff.rfl

@[simp, grind =] lemma toPriestleyDual_le_iff {a b : X} :
    toPriestleyDual a ≤ toPriestleyDual b ↔ b ⤳ a := Iff.rfl

@[simp, grind =] lemma ofPriestleyDual_specializes_iff {x y : PriestleyDual X} :
    ofPriestleyDual x ⤳ ofPriestleyDual y ↔ y ≤ x := Iff.rfl

/-- A subset of `PriestleyDual X` is open if and only if its `ofPriestleyDual`-image is open in
`constructibleTopology X`. -/
theorem isOpen_iff {s : Set (PriestleyDual X)} :
    IsOpen s ↔ IsOpen[constructibleTopology X] (ofPriestleyDual '' s) := by
  refine (@isOpen_induced_iff _ _ (constructibleTopology X)
    (WithTopology.toTopology (TopologicalSpace.induced Specialization.ofEquiv
      (constructibleTopology X)) ⁻¹' s) Specialization.ofEquiv).trans ?_
  refine ⟨?_, fun hs ↦ ⟨ofPriestleyDual '' s, hs, ?_⟩⟩
  · rintro ⟨u, hu, heq⟩
    have hEq : ofPriestleyDual '' s = u := by
      rw [← toPriestleyDual_preimage_eq_image_ofPriestleyDual]
      ext a
      exact Iff.of_eq (congrArg (Specialization.toEquiv a ∈ ·) heq).symm
    exact hEq ▸ hu
  · ext z
    change (Specialization.ofEquiv z ∈ ofPriestleyDual '' s) ↔
      (z ∈ WithTopology.toTopology _ ⁻¹' s)
    rw [← toPriestleyDual_preimage_eq_image_ofPriestleyDual]
    rfl

/-- A subset of `PriestleyDual X` is closed if and only if its `ofPriestleyDual`-image is closed
in `constructibleTopology X`. -/
theorem isClosed_iff {s : Set (PriestleyDual X)} :
    IsClosed s ↔ IsClosed[constructibleTopology X] (ofPriestleyDual '' s) := by
  refine isOpen_compl_iff.symm.trans (isOpen_iff.trans ?_)
  rw [ofPriestleyDual.image_compl]
  exact @isOpen_compl_iff X (ofPriestleyDual '' s) (constructibleTopology X)

/-- A subset of `PriestleyDual X` is closed if and only if its `ofPriestleyDual`-image is
pro-constructible in `X`. -/
theorem isClosed_iff_isProConstructible {s : Set (PriestleyDual X)} :
    IsClosed s ↔ TauCeti.IsProConstructible (ofPriestleyDual '' s) :=
  isClosed_iff.trans TauCeti.isProConstructible_iff_isClosed.symm

/-- A subset of `PriestleyDual X` is clopen if and only if its `ofPriestleyDual`-image is clopen
in `constructibleTopology X`. -/
theorem isClopen_iff {s : Set (PriestleyDual X)} :
    IsClopen s ↔ IsClopen[constructibleTopology X] (ofPriestleyDual '' s) :=
  ⟨fun hs ↦ ⟨isClosed_iff.mp hs.isClosed, isOpen_iff.mp hs.isOpen⟩,
    fun hs ↦ ⟨isClosed_iff.mpr hs.1, isOpen_iff.mpr hs.2⟩⟩

/-- Upper sets in `PriestleyDual X` correspond to generalization-stable subsets of `X`. -/
theorem isUpperSet_iff_stableUnderGeneralization {s : Set (PriestleyDual X)} :
    IsUpperSet s ↔ StableUnderGeneralization (ofPriestleyDual '' s) := by
  refine ⟨fun hs a b hba ⟨x, hx, hxa⟩ ↦ ?_, fun hs x y hxy hx ↦ ?_⟩
  · subst hxa; exact ⟨toPriestleyDual b, hs (le_iff_specializes.mpr hba) hx, rfl⟩
  · obtain ⟨z, hzs, hzy⟩ := hs (le_iff_specializes.mp hxy) ⟨x, hx, rfl⟩
    exact ofPriestleyDual_injective hzy ▸ hzs

/-- Lower sets in `PriestleyDual X` correspond to specialization-stable subsets of `X`. -/
theorem isLowerSet_iff_stableUnderSpecialization {s : Set (PriestleyDual X)} :
    IsLowerSet s ↔ StableUnderSpecialization (ofPriestleyDual '' s) := by
  rw [← isUpperSet_compl, isUpperSet_iff_stableUnderGeneralization,
    ofPriestleyDual.image_compl, stableUnderGeneralization_compl_iff]

variable (X) in
/-- Canonical homeomorphism between `WithConstructibleTopology X` and `PriestleyDual X`. -/
def withConstructibleTopologyHomeomorph : WithConstructibleTopology X ≃ₜ PriestleyDual X where
  toEquiv := (WithTopology.equiv X (constructibleTopology X)).trans toPriestleyDual
  continuous_toFun := continuous_def.mpr fun s hs ↦ by
    rw [WithConstructibleTopology.isOpen_iff]
    have heq : WithTopology.toTopology (constructibleTopology X) ⁻¹'
        (((WithTopology.equiv X (constructibleTopology X)).trans toPriestleyDual) ⁻¹' s) =
        ofPriestleyDual '' s := by
      ext a; rw [← toPriestleyDual_preimage_eq_image_ofPriestleyDual]; rfl
    exact heq ▸ isOpen_iff.mp hs
  continuous_invFun := continuous_def.mpr fun s hs ↦ by
    rw [isOpen_iff]
    have heq : ofPriestleyDual ''
        (((WithTopology.equiv X (constructibleTopology X)).trans toPriestleyDual).symm ⁻¹' s) =
        WithTopology.toTopology (constructibleTopology X) ⁻¹' s := by
      ext a; rw [← toPriestleyDual_preimage_eq_image_ofPriestleyDual]; rfl
    exact heq ▸ WithConstructibleTopology.isOpen_iff.mp hs

@[simp, grind =] lemma withConstructibleTopologyHomeomorph_apply
    (x : WithConstructibleTopology X) :
    withConstructibleTopologyHomeomorph X x = toPriestleyDual (WithTopology.ofTopology x) := rfl

@[simp, grind =] lemma withConstructibleTopologyHomeomorph_symm_apply (x : PriestleyDual X) :
    (withConstructibleTopologyHomeomorph X).symm x =
      WithTopology.toTopology (constructibleTopology X) (ofPriestleyDual x) := rfl

/-- When `X` is compact, quasi-sober, prespectral, and quasi-separated, `PriestleyDual X` is
compact. -/
instance instCompactSpace [CompactSpace X] [QuasiSober X] [PrespectralSpace X]
    [QuasiSeparatedSpace X] : CompactSpace (PriestleyDual X) :=
  (withConstructibleTopologyHomeomorph X).compactSpace

/-- When `X` is prespectral and `T₀`, `PriestleyDual X` is Hausdorff. -/
instance instT2Space [PrespectralSpace X] [T0Space X] : T2Space (PriestleyDual X) :=
  (withConstructibleTopologyHomeomorph X).symm.isEmbedding.t2Space

/-- When `X` is prespectral, `PriestleyDual X` satisfies the Priestley separation axiom. -/
instance instPriestleySpace [PrespectralSpace X] : PriestleySpace (PriestleyDual X) where
  priestley {x y} hnot := by
    rw [le_iff_specializes] at hnot
    obtain ⟨U, hUo, hUc, hxU, hyU⟩ :=
      PrespectralSpace.not_specializes_iff_exists_isOpen_isCompact.mp hnot
    have himg : ofPriestleyDual '' (toPriestleyDual '' U) = U := by ext a; simp
    refine ⟨toPriestleyDual '' U,
      isClopen_iff.mpr (by rw [himg]; exact hUc.isClopen_constructibleTopology_of_isOpen hUo),
      isUpperSet_iff_stableUnderGeneralization.mpr
        (by rw [himg]; exact hUo.stableUnderGeneralization),
      ⟨ofPriestleyDual x, hxU, rfl⟩, ?_⟩
    rintro ⟨a, haU, hya⟩
    exact hyU (ofPriestleyDual_injective (by simpa using hya) ▸ haU)

end Basic

/-! ### Clopen upper sets, `lowerClosure`, and constructible sets -/

section ClopenUpper

variable {X : Type*} [TopologicalSpace X]

/-- Downward closure in `PriestleyDual X` maps under `ofPriestleyDual` to `specializationClosure`
in `X`. -/
theorem image_ofPriestleyDual_lowerClosure (S : Set (PriestleyDual X)) :
    ofPriestleyDual '' (lowerClosure S : Set (PriestleyDual X)) =
      PaperLib.TopologicalSpace.specializationClosure (ofPriestleyDual '' S) := by
  ext y
  simp only [mem_image, SetLike.mem_coe, mem_lowerClosure,
    PaperLib.TopologicalSpace.mem_specializationClosure_iff]
  exact ⟨fun ⟨_, ⟨p, hpS, hqp⟩, rfl⟩ ↦ ⟨ofPriestleyDual p, ⟨p, hpS, rfl⟩,
      le_iff_specializes.mp hqp⟩,
    fun ⟨_, ⟨p, hpS, rfl⟩, hpx⟩ ↦ ⟨toPriestleyDual y, ⟨p, hpS, le_iff_specializes.mpr hpx⟩, rfl⟩⟩

/-- Downward closure of `toPriestleyDual '' s` in `PriestleyDual X` equals the `toPriestleyDual`
image of `specializationClosure s`. -/
theorem lowerClosure_image_toPriestleyDual (s : Set X) :
    (lowerClosure (toPriestleyDual '' s) : Set (PriestleyDual X)) =
      toPriestleyDual '' PaperLib.TopologicalSpace.specializationClosure s := by
  apply ofPriestleyDual_injective.image_injective
  have himg : ∀ u : Set X, ofPriestleyDual '' (toPriestleyDual '' u) = u := fun u ↦ by ext a; simp
  rw [image_ofPriestleyDual_lowerClosure, himg, himg]

/-- The image under `toPriestleyDual` of a compact open subset of `X` is clopen in
`PriestleyDual X`. -/
theorem isClopen_image_toPriestleyDual_of_isCompact_isOpen {U : Set X}
    (hUc : IsCompact U) (hUo : IsOpen U) : IsClopen (toPriestleyDual '' U) :=
  isClopen_iff.mpr (by
    have heq : ofPriestleyDual '' (toPriestleyDual '' U) = U := by ext a; simp
    rw [heq]; exact hUc.isClopen_constructibleTopology_of_isOpen hUo)

/-- The image under `toPriestleyDual` of an open subset of `X` is an upper set in
`PriestleyDual X`. -/
theorem isUpperSet_image_toPriestleyDual_of_isOpen {U : Set X} (hUo : IsOpen U) :
    IsUpperSet (toPriestleyDual '' U) :=
  isUpperSet_iff_stableUnderGeneralization.mpr (by
    have heq : ofPriestleyDual '' (toPriestleyDual '' U) = U := by ext a; simp
    rw [heq]; exact hUo.stableUnderGeneralization)

end ClopenUpper

section SpectralClopenUpper

variable {X : Type*} [TopologicalSpace X] [SpectralSpace X]

/-- On a spectral space `X`, a subset `s` of `PriestleyDual X` is a clopen upper set if and only if
`ofPriestleyDual '' s` is compact and open in `X`. -/
theorem isClopen_isUpperSet_iff_isCompact_isOpen {s : Set (PriestleyDual X)} :
    (IsClopen s ∧ IsUpperSet s) ↔
      (IsCompact (ofPriestleyDual '' s) ∧ IsOpen (ofPriestleyDual '' s)) := by
  constructor
  · rintro ⟨hscl, hsup⟩
    have hpro : TauCeti.IsProConstructible (ofPriestleyDual '' s) :=
      isClosed_iff_isProConstructible.mp hscl.isClosed
    have hproc : TauCeti.IsProConstructible (ofPriestleyDual '' s)ᶜ := by
      rw [← ofPriestleyDual.image_compl]
      exact isClosed_iff_isProConstructible.mp hscl.compl.isClosed
    have hspec : StableUnderSpecialization (ofPriestleyDual '' s)ᶜ :=
      stableUnderSpecialization_compl_iff.mpr (isUpperSet_iff_stableUnderGeneralization.mp hsup)
    exact ⟨hpro.isCompact, isClosed_compl_iff.mp
      (hproc.isClosed_iff_stableUnderSpecialization.mpr hspec)⟩
  · rintro ⟨hc, ho⟩
    exact ⟨isClopen_iff.mpr (hc.isClopen_constructibleTopology_of_isOpen ho),
      isUpperSet_iff_stableUnderGeneralization.mpr ho.stableUnderGeneralization⟩

variable (X) in
/-- Canonical order isomorphism `ClopenUpperSet (PriestleyDual X) ≃o CompactOpens X` on any
spectral space `X`. -/
def clopenUpperSetOrderIsoCompactOpens : ClopenUpperSet (PriestleyDual X) ≃o CompactOpens X where
  toFun W := ⟨⟨ofPriestleyDual '' (W : Set (PriestleyDual X)),
      (isClopen_isUpperSet_iff_isCompact_isOpen.mp ⟨W.isClopen, W.upper⟩).1⟩,
    (isClopen_isUpperSet_iff_isCompact_isOpen.mp ⟨W.isClopen, W.upper⟩).2⟩
  invFun U := ClopenUpperSet.ofIsClopen (toPriestleyDual '' (U : Set X))
    (isClopen_image_toPriestleyDual_of_isCompact_isOpen U.isCompact U.isOpen)
    (isUpperSet_image_toPriestleyDual_of_isOpen U.isOpen)
  left_inv _ := by ext x; simp
  right_inv _ := by ext x; simp
  map_rel_iff' := Set.image_subset_image_iff ofPriestleyDual_injective

@[simp, grind =] lemma coe_clopenUpperSetOrderIsoCompactOpens_apply
    (W : ClopenUpperSet (PriestleyDual X)) :
    ((clopenUpperSetOrderIsoCompactOpens X W : CompactOpens X) : Set X) =
      ofPriestleyDual '' (W : Set (PriestleyDual X)) := rfl

@[simp, grind =] lemma coe_clopenUpperSetOrderIsoCompactOpens_symm_apply (U : CompactOpens X) :
    (((clopenUpperSetOrderIsoCompactOpens X).symm U : ClopenUpperSet (PriestleyDual X)) :
        Set (PriestleyDual X)) = toPriestleyDual '' (U : Set X) := rfl

@[simp, grind =] lemma mem_clopenUpperSetOrderIsoCompactOpens_iff
    {W : ClopenUpperSet (PriestleyDual X)} {x : X} :
    x ∈ clopenUpperSetOrderIsoCompactOpens X W ↔ toPriestleyDual x ∈ W := by
  change x ∈ ofPriestleyDual '' (W : Set (PriestleyDual X)) ↔ _; simp

@[simp, grind =] lemma mem_clopenUpperSetOrderIsoCompactOpens_symm_iff
    {U : CompactOpens X} {x : PriestleyDual X} :
    x ∈ (clopenUpperSetOrderIsoCompactOpens X).symm U ↔ ofPriestleyDual x ∈ U := by
  change x ∈ toPriestleyDual '' (U : Set X) ↔ _; simp

end SpectralClopenUpper

end PriestleyDual

section ConstructibleDecomposition

open PriestleyDual

variable {X : Type*} [TopologicalSpace X]

private lemma isTopologicalBasis_compactOpens [PrespectralSpace X] :
    IsTopologicalBasis (Set.range (fun U : CompactOpens X ↦ (U : Set X))) := by
  convert PrespectralSpace.isTopologicalBasis (X := X) using 1
  ext U
  exact ⟨fun ⟨K, hK⟩ ↦ hK ▸ ⟨K.isOpen, K.isCompact⟩, fun ⟨ho, hc⟩ ↦ ⟨⟨⟨U, hc⟩, ho⟩, rfl⟩⟩

/-- Finite-union decomposition of constructible subsets: on a compact, quasi-separated prespectral
space, a subset is constructible if and only if it is a finite union of differences `U \ V` of
compact open sets. -/
theorem isConstructible_iff_exists_finset_sdiff [CompactSpace X] [QuasiSeparatedSpace X]
    [PrespectralSpace X] {s : Set X} :
    IsConstructible s ↔
      ∃ t : Finset (CompactOpens X × CompactOpens X), s = ⋃ p ∈ t, (p.1 : Set X) \ p.2 := by
  classical
  refine ⟨fun hs ↦ ?_, ?_⟩
  · let P : ∀ s : Set X, IsConstructible s → Prop := fun s _ ↦
      ∃ t : Finset (CompactOpens X × CompactOpens X), s = ⋃ p ∈ t, (p.1 : Set X) \ p.2
    refine IsConstructible.induction_of_isTopologicalBasis (P := P)
      (fun U : CompactOpens X ↦ (U : Set X)) isTopologicalBasis_compactOpens
      (fun U ↦ U.isCompact) (fun U S hS ↦ ?_) (fun s₁ _ s₂ _ h₁ h₂ ↦ ?_) s hs
    · refine ⟨{(U, hS.toFinset.sup id)}, ?_⟩
      ext x
      simp only [Finset.mem_singleton, iUnion_iUnion_eq_left, mem_sdiff, SetLike.mem_coe,
        mem_iUnion, exists_prop, CompactOpens.coe_finsetSup, id_eq, Set.Finite.mem_toFinset]
    · obtain ⟨t₁, rfl⟩ := h₁
      obtain ⟨t₂, rfl⟩ := h₂
      refine ⟨t₁ ∪ t₂, ?_⟩
      ext x
      simp only [mem_union, mem_iUnion, Finset.mem_union, exists_prop]
      exact ⟨fun h ↦ h.elim (fun ⟨p, hp, hx⟩ ↦ ⟨p, Or.inl hp, hx⟩)
          (fun ⟨p, hp, hx⟩ ↦ ⟨p, Or.inr hp, hx⟩),
        fun ⟨p, hp, hx⟩ ↦ hp.elim (fun h1 ↦ Or.inl ⟨p, h1, hx⟩)
          (fun h2 ↦ Or.inr ⟨p, h2, hx⟩)⟩
  · rintro ⟨t, rfl⟩
    exact IsConstructible.biUnion t.finite_toSet fun p _ ↦
      (p.1.isCompact.isConstructible p.1.isOpen).sdiff
        (p.2.isCompact.isConstructible p.2.isOpen)

/-- Every constructible subset of a compact, quasi-separated prespectral space is a finite union of
differences `U \ V` of compact open sets. -/
theorem _root_.Topology.IsConstructible.exists_finset_sdiff [CompactSpace X]
    [QuasiSeparatedSpace X] [PrespectralSpace X] {s : Set X} (hs : IsConstructible s) :
    ∃ t : Finset (CompactOpens X × CompactOpens X), s = ⋃ p ∈ t, (p.1 : Set X) \ p.2 :=
  isConstructible_iff_exists_finset_sdiff.mp hs

/-- On a spectral space `X`, a subset of `PriestleyDual X` is clopen if and only if its
`ofPriestleyDual`-image is constructible in `X`. -/
theorem isClopen_priestleyDual_iff_isConstructible [SpectralSpace X]
    {s : Set (PriestleyDual X)} :
    IsClopen s ↔ IsConstructible (ofPriestleyDual '' s) := by
  refine ⟨fun hs ↦ ?_, fun hs ↦ ?_⟩
  · have hbas : @IsTopologicalBasis X (constructibleTopology X)
        ((fun f ↦ ⋂₀ f) '' {f : Set (Set X) | f.Finite ∧ f ⊆ {u : Set X | IsConstructible u}}) :=
      @isTopologicalBasis_of_subbasis X (constructibleTopology X)
        {u : Set X | IsConstructible u} (constructibleTopology_eq_generateFrom_isConstructible X)
    have hpt : ∀ x : s, ∃ u : Set X,
        IsConstructible u ∧ ofPriestleyDual x.val ∈ u ∧ u ⊆ ofPriestleyDual '' s := by
      rintro ⟨x, hxs⟩
      have hopen : IsOpen[constructibleTopology X] (ofPriestleyDual '' s) :=
        isOpen_iff.mp hs.isOpen
      obtain ⟨w, ⟨F, ⟨hFfin, hFsub⟩, rfl⟩, hxw, hwsub⟩ :=
        @IsTopologicalBasis.exists_subset_of_mem_open X (constructibleTopology X) _ hbas
          (ofPriestleyDual x) (ofPriestleyDual '' s) ⟨x, hxs, rfl⟩ hopen
      exact ⟨⋂₀ F, IsConstructible.sInter hFfin fun u hu ↦ hFsub hu, hxw, hwsub⟩
    choose u hu_con hx_u hu_sub using hpt
    have hu_open : ∀ x : s, IsOpen (toPriestleyDual '' u x) := fun x ↦ by
      refine isOpen_iff.mpr ?_
      have heq : ofPriestleyDual '' (toPriestleyDual '' u x) = u x := by ext a; simp
      rw [heq, constructibleTopology_eq_generateFrom_isConstructible X]
      exact @TopologicalSpace.isOpen_generateFrom_of_mem X _ (u x) (hu_con x)
    obtain ⟨t, ht⟩ := hs.isClosed.isCompact.elim_finite_subcover
      (fun x : s ↦ toPriestleyDual '' u x) hu_open fun x hxs ↦
        Set.mem_iUnion.mpr ⟨⟨x, hxs⟩, ⟨ofPriestleyDual x, hx_u ⟨x, hxs⟩, by simp⟩⟩
    have hs_eq : ofPriestleyDual '' s = ⋃ x ∈ t, u x := by
      refine Subset.antisymm ?_ (Set.iUnion₂_subset fun x _ ↦ hu_sub x)
      rintro a ⟨x, hxs, rfl⟩
      obtain ⟨y, hyt, b, hbu, hbx⟩ := Set.mem_iUnion₂.mp (ht hxs)
      have hba : b = ofPriestleyDual x := by simpa using congrArg ofPriestleyDual hbx
      exact Set.mem_iUnion₂.mpr ⟨y, hyt, hba ▸ hbu⟩
    rw [hs_eq]
    exact IsConstructible.biUnion t.finite_toSet fun x _ ↦ hu_con x
  · obtain ⟨t, ht⟩ := hs.exists_finset_sdiff
    have hs_eq : s = ⋃ p ∈ t,
        (toPriestleyDual '' (p.1 : Set X)) \ (toPriestleyDual '' (p.2 : Set X)) := by
      apply ofPriestleyDual_injective.image_injective
      rw [ht]
      ext a
      simp
    rw [hs_eq]
    exact isClopen_biUnion_finset fun p _ ↦
      (isClopen_image_toPriestleyDual_of_isCompact_isOpen p.1.isCompact p.1.isOpen).diff
        (isClopen_image_toPriestleyDual_of_isCompact_isOpen p.2.isCompact p.2.isOpen)

/-- On a spectral space `X`, `toPriestleyDual '' s` is clopen in `PriestleyDual X` if and only if
`s` is constructible in `X`. -/
theorem isClopen_image_toPriestleyDual_iff_isConstructible [SpectralSpace X] {s : Set X} :
    IsClopen (toPriestleyDual '' s) ↔ IsConstructible s := by
  have heq : ofPriestleyDual '' (toPriestleyDual '' s) = s := by ext a; simp
  rw [isClopen_priestleyDual_iff_isConstructible, heq]

end ConstructibleDecomposition

end TopologicalSpace

/-! ### Esakia characterization of the Priestley dual of a spectral space -/

namespace SpectralSpace

open TopologicalSpace TopologicalSpace.PriestleyDual

section MainEquivalence

variable {X : Type*} [TopologicalSpace X] [SpectralSpace X]

/-- In any spectral space `X` whose compact opens form a Heyting lattice, the downward closure
of `toPriestleyDual '' (U \ V)` in `PriestleyDual X` equals `(toPriestleyDual '' (U ⇨ V))ᶜ`. -/
theorem lowerClosure_image_sdiff_eq_compl_heytingImp [IsHeytingLattice (CompactOpens X)]
    (U V : CompactOpens X) :
    (lowerClosure (toPriestleyDual '' ((U : Set X) \ V)) : Set (PriestleyDual X)) =
      (toPriestleyDual '' ((heytingImp U V : CompactOpens X) : Set X))ᶜ := by
  ext p
  let x : X := ofPriestleyDual p
  have hp : toPriestleyDual x = p := toPriestleyDual_ofPriestleyDual p
  rw [← hp]
  simp only [SetLike.mem_coe, mem_lowerClosure, mem_image, mem_sdiff, mem_compl_iff]
  constructor
  · rintro ⟨q, ⟨y, ⟨hyU, hyV⟩, hqy⟩, hle⟩ hmem
    rw [← hqy] at hle
    have hyx : y ⤳ x := le_iff_specializes.mp hle
    rcases hmem with ⟨w, hwW, hwx⟩
    have hxW : x ∈ (heytingImp U V : CompactOpens X) := toPriestleyDual_injective hwx ▸ hwW
    have hyW : y ∈ (heytingImp U V : CompactOpens X) :=
      hyx.mem_open (heytingImp U V).isOpen hxW
    exact hyV (heytingImp_inf_le (a := U) (b := V) ⟨hyW, hyU⟩)
  · intro hxnot
    have hxW : x ∉ (heytingImp U V : CompactOpens X) := fun h ↦ hxnot ⟨x, h, rfl⟩
    by_contra hno
    have hnospec : ∀ y ∈ (U : Set X) \ V, ¬ y ⤳ x := fun y hy hyx ↦
      hno ⟨toPriestleyDual y, ⟨y, hy, rfl⟩, toPriestleyDual_le_iff.mpr hyx⟩
    let Sub : Type _ := {Z : CompactOpens X // x ∈ Z}
    let F : Sub → Set (PriestleyDual X) := fun Z ↦
      (toPriestleyDual '' ((Z.val ⊓ U : CompactOpens X) : Set X)) \ (toPriestleyDual '' (V : Set X))
    have hF_open : ∀ Z : Sub, IsOpen (F Z)ᶜ := fun Z ↦
      ((isClopen_image_toPriestleyDual_of_isCompact_isOpen (Z.val ⊓ U).isCompact
        (Z.val ⊓ U).isOpen).diff
        (isClopen_image_toPriestleyDual_of_isCompact_isOpen V.isCompact V.isOpen)).compl.isOpen
    have hcov : (Set.univ : Set (PriestleyDual X)) ⊆ ⋃ Z : Sub, (F Z)ᶜ := by
      intro q _
      by_contra hq
      simp only [mem_iUnion, mem_compl_iff, not_exists, not_not] at hq
      let y : X := ofPriestleyDual q
      have hqy : toPriestleyDual y = q := toPriestleyDual_ofPriestleyDual q
      have hq_top : q ∈ F ⟨⊤, trivial⟩ := hq ⟨⊤, trivial⟩
      have hyU : y ∈ (U : Set X) := by
        obtain ⟨a, ha, haq⟩ := hq_top.1
        exact (toPriestleyDual_injective (hqy.trans haq.symm)) ▸ ha.2
      have hyV : y ∉ (V : Set X) := fun hyV ↦ hq_top.2 ⟨y, hyV, hqy⟩
      obtain ⟨Z₀, hZ₀o, hZ₀c, hxZ₀, hyZ₀⟩ :=
        PrespectralSpace.not_specializes_iff_exists_isOpen_isCompact.mp (hnospec y ⟨hyU, hyV⟩)
      obtain ⟨a, ha, haq⟩ := (hq ⟨⟨⟨Z₀, hZ₀c⟩, hZ₀o⟩, hxZ₀⟩).1
      exact hyZ₀ ((toPriestleyDual_injective (hqy.trans haq.symm)) ▸ ha.1)
    obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun Z : Sub ↦ (F Z)ᶜ) hF_open hcov
    let Z₀ : CompactOpens X := t.inf Subtype.val
    have hxZ₀ : x ∈ Z₀ := CompactOpens.mem_finsetInf_iff.mpr fun Z _ ↦ Z.property
    have hZ₀U : Z₀ ⊓ U ≤ V := by
      intro y ⟨hyZ₀, hyU⟩
      by_contra hyV
      obtain ⟨Z, hZt, hFy⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ (toPriestleyDual y)))
      refine hFy ⟨⟨y, ⟨(Finset.inf_le (f := Subtype.val) hZt) hyZ₀, hyU⟩, rfl⟩, fun hmem ↦ ?_⟩
      obtain ⟨a, haV, hay⟩ := hmem
      exact hyV (toPriestleyDual_injective hay ▸ haV)
    exact hxW (le_heytingImp_iff.mpr hZ₀U hxZ₀)

/-- In any spectral space `X` whose compact opens form a Heyting lattice, the specialization closure
of `U \ V` equals `(U ⇨ V)ᶜ`. -/
theorem specializationClosure_sdiff_eq_compl_heytingImp [IsHeytingLattice (CompactOpens X)]
    (U V : CompactOpens X) :
    PaperLib.TopologicalSpace.specializationClosure ((U : Set X) \ V) =
      ((heytingImp U V : CompactOpens X) : Set X)ᶜ := by
  have heq := congrArg (ofPriestleyDual '' ·) (lowerClosure_image_sdiff_eq_compl_heytingImp U V)
  have himg : ∀ u : Set X, ofPriestleyDual '' (toPriestleyDual '' u) = u := fun u ↦ by ext a; simp
  rwa [image_ofPriestleyDual_lowerClosure, ofPriestleyDual.image_compl, himg, himg] at heq

/-- **Main Esakia characterization**: for any spectral space `X`, `PriestleyDual X` is an
`EsakiaSpace` if and only if `CompactOpens X` is an `IsHeytingLattice`. -/
theorem esakiaSpace_priestleyDual_iff_isHeytingLattice_compactOpens :
    EsakiaSpace (PriestleyDual X) ↔ IsHeytingLattice (CompactOpens X) := by
  refine ⟨fun _ ↦ (clopenUpperSetOrderIsoCompactOpens X).isHeytingLattice, fun hH ↦ ?_⟩
  refine { toPriestleySpace := inferInstance, isClopen_lowerClosure := fun {s} hs ↦ ?_ }
  obtain ⟨t, ht⟩ := (isClopen_priestleyDual_iff_isConstructible.mp hs).exists_finset_sdiff
  have hlow : (lowerClosure s : Set (PriestleyDual X)) =
      ⋃ p ∈ t, (toPriestleyDual '' ((heytingImp p.1 p.2 : CompactOpens X) : Set X))ᶜ := by
    apply ofPriestleyDual_injective.image_injective
    rw [image_ofPriestleyDual_lowerClosure, ht]
    simp only [PaperLib.TopologicalSpace.specializationClosure_iUnion]
    have hcongr :
        (⋃ p ∈ t, PaperLib.TopologicalSpace.specializationClosure ((p.1 : Set X) \ p.2)) =
        ⋃ p ∈ t, ((heytingImp p.1 p.2 : CompactOpens X) : Set X)ᶜ :=
      Set.iUnion₂_congr fun p _ ↦ specializationClosure_sdiff_eq_compl_heytingImp p.1 p.2
    rw [hcongr]
    ext a; simp
  rw [hlow]
  exact isClopen_biUnion_finset fun p _ ↦
    (isClopen_image_toPriestleyDual_of_isCompact_isOpen (heytingImp p.1 p.2).isCompact
      (heytingImp p.1 p.2).isOpen).compl

/-- Constructible specialization characterization: for any spectral space `X`, `PriestleyDual X` is
an `EsakiaSpace` if and only if `specializationClosure` preserves constructibility. -/
theorem esakiaSpace_priestleyDual_iff_forall_isConstructible_specializationClosure :
    EsakiaSpace (PriestleyDual X) ↔
      ∀ s : Set X, IsConstructible s →
        IsConstructible (PaperLib.TopologicalSpace.specializationClosure s) := by
  constructor
  · intro hEs s hs
    have hlow : IsClopen (lowerClosure (toPriestleyDual '' s) : Set (PriestleyDual X)) :=
      EsakiaSpace.isClopen_lowerClosure (isClopen_image_toPriestleyDual_iff_isConstructible.mpr hs)
    rw [lowerClosure_image_toPriestleyDual] at hlow
    exact isClopen_image_toPriestleyDual_iff_isConstructible.mp hlow
  · intro hspec
    refine { toPriestleySpace := inferInstance, isClopen_lowerClosure := fun {s} hs ↦ ?_ }
    rw [isClopen_priestleyDual_iff_isConstructible, image_ofPriestleyDual_lowerClosure]
    exact hspec (ofPriestleyDual '' s) (isClopen_priestleyDual_iff_isConstructible.mp hs)

/-- Every Noetherian spectral space has an Esakia Priestley dual, since `CompactOpens X ≃o Opens X`
is a Heyting lattice. -/
theorem esakiaSpace_priestleyDual_of_noetherianSpace [NoetherianSpace X] :
    EsakiaSpace (PriestleyDual X) :=
  esakiaSpace_priestleyDual_iff_isHeytingLattice_compactOpens.mpr
    (CompactOpens.orderIsoOpens X).symm.isHeytingLattice

/-- Every finite spectral space has an Esakia Priestley dual. -/
theorem esakiaSpace_priestleyDual_of_finite [Finite X] :
    EsakiaSpace (PriestleyDual X) :=
  esakiaSpace_priestleyDual_of_noetherianSpace

end MainEquivalence

end SpectralSpace

/-! ### Positive and negative witnesses -/

section PositiveWitnesses

namespace PrimeSpectrum

/-- Positive witness: `PrimeSpectrum (ZMod 2)` is nonempty. -/
theorem nonempty_zmod_two : Nonempty (PrimeSpectrum (ZMod 2)) :=
  nonempty_iff_nontrivial.mpr ⟨⟨0, 1, by decide⟩⟩

/-- Positive witness: `PrimeSpectrum (ZMod 2)` is finite. -/
theorem finite_zmod_two : Finite (PrimeSpectrum (ZMod 2)) :=
  Finite.of_injective (fun p : PrimeSpectrum (ZMod 2) ↦ (p.asIdeal : Set (ZMod 2)))
    fun _ _ h ↦ PrimeSpectrum.ext (SetLike.coe_injective h)

/-- `CompactOpens (PrimeSpectrum (ZMod 2))` is nontrivial (`⊥ ≠ ⊤`). -/
theorem nontrivial_compactOpens_zmod_two :
    Nontrivial (TopologicalSpace.CompactOpens (PrimeSpectrum (ZMod 2))) := by
  obtain ⟨p⟩ := nonempty_zmod_two
  exact ⟨⟨⊥, ⊤, fun h ↦ by
    have hp : p ∈ (⊥ : TopologicalSpace.CompactOpens (PrimeSpectrum (ZMod 2))) := h ▸ trivial
    exact hp⟩⟩

/-- `CompactOpens (PrimeSpectrum (ZMod 2))` is a Heyting lattice. -/
theorem isHeytingLattice_compactOpens_zmod_two :
    IsHeytingLattice (TopologicalSpace.CompactOpens (PrimeSpectrum (ZMod 2))) := by
  have _ : Finite (PrimeSpectrum (ZMod 2)) := finite_zmod_two
  exact SpectralSpace.esakiaSpace_priestleyDual_iff_isHeytingLattice_compactOpens.mp
    SpectralSpace.esakiaSpace_priestleyDual_of_finite

/-- Positive finite spectral witness: `PriestleyDual (PrimeSpectrum (ZMod 2))` is an
`EsakiaSpace`. -/
theorem esakiaSpace_priestleyDual_zmod_two :
    EsakiaSpace (TopologicalSpace.PriestleyDual (PrimeSpectrum (ZMod 2))) := by
  have _ : Finite (PrimeSpectrum (ZMod 2)) := finite_zmod_two
  exact SpectralSpace.esakiaSpace_priestleyDual_of_finite

/-- Every commutative Noetherian semiring has a prime spectrum whose Priestley dual is an Esakia
space. -/
theorem esakiaSpace_priestleyDual_of_isNoetherianRing {R : Type*} [CommSemiring R]
    [IsNoetherianRing R] :
    EsakiaSpace (TopologicalSpace.PriestleyDual (PrimeSpectrum R)) :=
  SpectralSpace.esakiaSpace_priestleyDual_of_noetherianSpace

/-- Infinite non-discrete positive witness: `PriestleyDual (PrimeSpectrum ℤ)` is an `EsakiaSpace`.
-/
theorem esakiaSpace_priestleyDual_int :
    EsakiaSpace (TopologicalSpace.PriestleyDual (PrimeSpectrum ℤ)) :=
  esakiaSpace_priestleyDual_of_isNoetherianRing

end PrimeSpectrum

/-- Genuine two-point non-discrete positive witness: `Prop` is a nontrivial finite non-discrete
spectral space with `EsakiaSpace (PriestleyDual Prop)`. -/
theorem SpectralSpace.nontrivial_not_discreteTopology_prop_esakia :
    Nontrivial Prop ∧ Finite Prop ∧ ¬ DiscreteTopology Prop ∧ SpectralSpace Prop ∧
      EsakiaSpace (TopologicalSpace.PriestleyDual Prop) := by
  have _ : SpectralSpace Prop := TauCeti.spectralSpace_prop
  refine ⟨⟨⟨True, False, true_ne_false⟩⟩, inferInstance, fun hd ↦ ?_, inferInstance,
    SpectralSpace.esakiaSpace_priestleyDual_of_finite⟩
  have hspec : (True : Prop) ⤳ False :=
    specializes_iff_nhds.mpr (by rw [nhds_false]; exact le_top)
  exact true_ne_false (mem_singleton_iff.mp (hspec.mem_open (@isOpen_discrete _ _ hd {False}) rfl))

end PositiveWitnesses

namespace TopologicalSpace

/-! ### Negative spectral witness via `OptionNatFiniteOrUniv` -/

/-- Spectral topology on `Option ℕ` in which a subset `U` is open iff `none ∈ U → U = Set.univ`. -/
@[instance_reducible]
def optionNatFiniteOrUnivTopology : TopologicalSpace (Option ℕ) where
  IsOpen U := none ∈ U → U = Set.univ
  isOpen_univ _ := rfl
  isOpen_inter U V hU hV h := by rw [hU h.1, hV h.2, Set.inter_univ]
  isOpen_sUnion S hS h := by
    obtain ⟨U, hUS, hU⟩ := Set.mem_sUnion.mp h
    exact Set.eq_univ_of_subset (Set.subset_sUnion_of_mem hUS) (hS U hUS hU)

/-- Canonical spectral space on `Option ℕ` whose compact opens form `Order.FiniteOrUniv ℕ`. -/
def OptionNatFiniteOrUniv : Type :=
  WithTopology (Option ℕ) optionNatFiniteOrUnivTopology

namespace OptionNatFiniteOrUniv

/-- Topological space instance on `OptionNatFiniteOrUniv`. -/
instance instTopologicalSpace : TopologicalSpace OptionNatFiniteOrUniv :=
  inferInstanceAs (TopologicalSpace (WithTopology (Option ℕ) optionNatFiniteOrUnivTopology))

/-- Equivalence `Option ℕ ≃ OptionNatFiniteOrUniv`. -/
def toOptionNat : Option ℕ ≃ OptionNatFiniteOrUniv :=
  (WithTopology.equiv (Option ℕ) optionNatFiniteOrUnivTopology).symm

/-- Equivalence `OptionNatFiniteOrUniv ≃ Option ℕ`. -/
def ofOptionNat : OptionNatFiniteOrUniv ≃ Option ℕ :=
  WithTopology.equiv (Option ℕ) optionNatFiniteOrUnivTopology

/-- The focal point `none` in `OptionNatFiniteOrUniv`. -/
def focal : OptionNatFiniteOrUniv := toOptionNat none

/-- The isolated natural-number point `some n` in `OptionNatFiniteOrUniv`. -/
def pt (n : ℕ) : OptionNatFiniteOrUniv := toOptionNat (some n)

@[simp, grind =] lemma ofOptionNat_toOptionNat (x : Option ℕ) : ofOptionNat (toOptionNat x) = x :=
  rfl

@[simp, grind =] lemma toOptionNat_ofOptionNat (x : OptionNatFiniteOrUniv) :
    toOptionNat (ofOptionNat x) = x := rfl

@[simp] lemma ofOptionNat_focal : ofOptionNat focal = none := rfl

@[simp] lemma ofOptionNat_pt (n : ℕ) : ofOptionNat (pt n) = some n := rfl

/-- The focal point is distinct from every isolated natural-number point `pt n`. -/
lemma focal_ne_pt (n : ℕ) : focal ≠ pt n := fun h ↦ by
  have h' : (none : Option ℕ) = some n := toOptionNat.injective h
  simp at h'

/-- The natural-number embedding `pt : ℕ → OptionNatFiniteOrUniv` is injective. -/
lemma pt_injective : Function.Injective pt := fun _ _ h ↦ Option.some.inj (toOptionNat.injective h)

private lemma eq_focal_or_exists_pt (x : OptionNatFiniteOrUniv) :
    x = focal ∨ ∃ n : ℕ, x = pt n := by
  cases hx : ofOptionNat x with
  | none => exact Or.inl (ofOptionNat.injective hx)
  | some n => exact Or.inr ⟨n, ofOptionNat.injective hx⟩

/-- `OptionNatFiniteOrUniv` is nontrivial. -/
instance instNontrivial : Nontrivial OptionNatFiniteOrUniv := ⟨⟨focal, pt 0, focal_ne_pt 0⟩⟩

/-- Openness characterization on `OptionNatFiniteOrUniv`. -/
theorem isOpen_iff {U : Set OptionNatFiniteOrUniv} :
    IsOpen U ↔ (focal ∈ U → U = Set.univ) := by
  change (none ∈ toOptionNat ⁻¹' U → toOptionNat ⁻¹' U = Set.univ) ↔ _
  exact ⟨fun h hf ↦ by ext x; simpa using congrArg (ofOptionNat x ∈ ·) (h hf),
    fun h hn ↦ by ext x; simpa using congrArg (toOptionNat x ∈ ·) (h hn)⟩

/-- `OptionNatFiniteOrUniv` is not discrete since `{focal}` is not open. -/
theorem not_discreteTopology : ¬ DiscreteTopology OptionNatFiniteOrUniv := fun hd ↦ by
  have huniv : ({focal} : Set OptionNatFiniteOrUniv) = Set.univ :=
    isOpen_iff.mp (@isOpen_discrete _ _ hd _) rfl
  exact focal_ne_pt 0 (Set.mem_singleton_iff.mp (huniv ▸ Set.mem_univ (pt 0))).symm

/-- Every singleton `{pt n}` is open in `OptionNatFiniteOrUniv`. -/
theorem isOpen_singleton_pt (n : ℕ) : IsOpen ({pt n} : Set OptionNatFiniteOrUniv) :=
  isOpen_iff.mpr fun h ↦ absurd (Set.mem_singleton_iff.mp h) (focal_ne_pt n)

private lemma isFinite_of_isCompact_of_focal_notMem {U : Set OptionNatFiniteOrUniv}
    (hUc : IsCompact U) (hU : focal ∉ U) : U.Finite := by
  have hcov : U ⊆ ⋃ n : ℕ, ({pt n} : Set OptionNatFiniteOrUniv) := fun x hx ↦ by
    rcases eq_focal_or_exists_pt x with rfl | ⟨n, rfl⟩
    · exact absurd hx hU
    · exact Set.mem_iUnion.mpr ⟨n, rfl⟩
  obtain ⟨t, ht⟩ := hUc.elim_finite_subcover (fun n : ℕ ↦ ({pt n} : Set OptionNatFiniteOrUniv))
    isOpen_singleton_pt hcov
  refine (t.finite_toSet.image pt).subset fun x hx ↦ ?_
  obtain ⟨n, hnt, hxn⟩ := Set.mem_iUnion₂.mp (ht hx)
  exact ⟨n, hnt, (Set.mem_singleton_iff.mp hxn).symm⟩

/-- `OptionNatFiniteOrUniv` is `T₀`. -/
instance instT0Space : T0Space OptionNatFiniteOrUniv := by
  refine (t0Space_iff_inseparable OptionNatFiniteOrUniv).mpr fun x y h ↦ ?_
  rcases eq_focal_or_exists_pt x with rfl | ⟨m, rfl⟩ <;>
    rcases eq_focal_or_exists_pt y with rfl | ⟨n, rfl⟩
  · rfl
  · exact (h.mem_open_iff (isOpen_singleton_pt n)).mpr rfl
  · exact ((h.mem_open_iff (isOpen_singleton_pt m)).mp rfl).symm
  · exact ((h.mem_open_iff (isOpen_singleton_pt m)).mp rfl).symm

/-- `OptionNatFiniteOrUniv` is compact. -/
instance instCompactSpace : CompactSpace OptionNatFiniteOrUniv :=
  ⟨isCompact_iff_finite_subcover.mpr fun {ι} U hUo hcov ↦ by
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcov (Set.mem_univ focal))
    exact ⟨{i}, by simp [isOpen_iff.mp (hUo i) hi]⟩⟩

/-- `OptionNatFiniteOrUniv` is prespectral. -/
instance instPrespectralSpace : PrespectralSpace OptionNatFiniteOrUniv := by
  refine .of_isTopologicalBasis
    (isTopologicalBasis_of_isOpen_of_nhds (s := {U | IsOpen U ∧ IsCompact U})
      (fun _ hU ↦ hU.1) fun x W hxW hWo ↦ ?_) fun _ hU ↦ hU.2
  rcases eq_focal_or_exists_pt x with rfl | ⟨n, rfl⟩
  · exact ⟨Set.univ, ⟨isOpen_univ, isCompact_univ⟩, trivial, (isOpen_iff.mp hWo hxW).symm.subset⟩
  · exact ⟨{pt n}, ⟨isOpen_singleton_pt n, isCompact_singleton⟩, rfl,
      Set.singleton_subset_iff.mpr hxW⟩

/-- `OptionNatFiniteOrUniv` is quasi-separated. -/
instance instQuasiSeparatedSpace : QuasiSeparatedSpace OptionNatFiniteOrUniv where
  inter_isCompact U V hUo hUc _ hVc := by
    by_cases hU : focal ∈ U
    · rw [isOpen_iff.mp hUo hU, Set.univ_inter]; exact hVc
    · exact ((isFinite_of_isCompact_of_focal_notMem hUc hU).subset
        Set.inter_subset_left).isCompact

/-- `OptionNatFiniteOrUniv` is quasi-sober. -/
instance instQuasiSober : QuasiSober OptionNatFiniteOrUniv where
  sober {Z} hZirr hZcl := by
    by_cases hpt : ∃ n : ℕ, pt n ∈ Z
    · obtain ⟨n, hnZ⟩ := hpt
      refine ⟨pt n, Subset.antisymm (closure_minimal (Set.singleton_subset_iff.mpr hnZ) hZcl)
        fun y hyZ ↦ ?_⟩
      rcases eq_focal_or_exists_pt y with rfl | ⟨m, rfl⟩
      · by_contra hfnot
        have huniv : (closure ({pt n} : Set OptionNatFiniteOrUniv))ᶜ = Set.univ :=
          isOpen_iff.mp isClosed_closure.isOpen_compl hfnot
        exact (huniv.symm ▸ Set.mem_univ (pt n)) (subset_closure (Set.mem_singleton _))
      · by_cases hmn : m = n
        · rw [hmn]; exact subset_closure (Set.mem_singleton _)
        · obtain ⟨_, _, hwn, hwm⟩ := hZirr.isPreirreducible ({pt n} : Set _) ({pt m} : Set _)
            (isOpen_singleton_pt n) (isOpen_singleton_pt m) ⟨pt n, hnZ, rfl⟩ ⟨pt m, hyZ, rfl⟩
          exact absurd (pt_injective ((Set.mem_singleton_iff.mp hwm).symm.trans
            (Set.mem_singleton_iff.mp hwn))) hmn
    · refine ⟨focal, ?_⟩
      obtain ⟨z₀, hz₀⟩ := hZirr.nonempty
      have hz₀_f : z₀ = focal :=
        (eq_focal_or_exists_pt z₀).elim id fun ⟨n, hn⟩ ↦ absurd ⟨n, hn ▸ hz₀⟩ hpt
      have hZ_eq : Z = {focal} := Subset.antisymm
        (fun z hz ↦ (eq_focal_or_exists_pt z).elim id fun ⟨n, hn⟩ ↦ absurd ⟨n, hn ▸ hz⟩ hpt)
        (Set.singleton_subset_iff.mpr (hz₀_f ▸ hz₀))
      rw [hZ_eq]
      exact (closure_minimal Subset.rfl (hZ_eq ▸ hZcl)).antisymm subset_closure

/-- `OptionNatFiniteOrUniv` is a spectral space. -/
instance instSpectralSpace : SpectralSpace OptionNatFiniteOrUniv where

/-- Lift a finite-or-univ subset `S ⊆ ℕ` to the corresponding compact open subset of
`OptionNatFiniteOrUniv`. -/
def liftFiniteOrUniv (S : Order.FiniteOrUniv ℕ) : Set OptionNatFiniteOrUniv :=
  {x | match ofOptionNat x with | none => (S : Set ℕ) = Set.univ | some n => n ∈ (S : Set ℕ)}

/-- `liftFiniteOrUniv S` is open in `OptionNatFiniteOrUniv`. -/
theorem isOpen_liftFiniteOrUniv (S : Order.FiniteOrUniv ℕ) : IsOpen (liftFiniteOrUniv S) := by
  refine isOpen_iff.mpr fun h ↦ ?_
  have hS : (S : Set ℕ) = Set.univ := by simpa [liftFiniteOrUniv] using h
  ext x; rcases eq_focal_or_exists_pt x with rfl | ⟨n, rfl⟩ <;> simp [liftFiniteOrUniv, hS]

/-- `liftFiniteOrUniv S` is compact in `OptionNatFiniteOrUniv`. -/
theorem isCompact_liftFiniteOrUniv (S : Order.FiniteOrUniv ℕ) :
    IsCompact (liftFiniteOrUniv S) := by
  rcases S.property with hfin | huniv
  · have hne : (S : Set ℕ) ≠ Set.univ := fun h ↦ Set.infinite_univ (h ▸ hfin)
    have heq : liftFiniteOrUniv S = pt '' (S : Set ℕ) := by
      ext x; rcases eq_focal_or_exists_pt x with rfl | ⟨n, rfl⟩
      · simp only [liftFiniteOrUniv, ofOptionNat_focal, hne, Set.mem_ofPred_eq, Set.mem_image,
          false_iff, not_exists, not_and]
        exact fun n _ h ↦ focal_ne_pt n h.symm
      · simp [liftFiniteOrUniv, pt_injective.eq_iff]
    exact heq ▸ (hfin.image pt).isCompact
  · have heq : liftFiniteOrUniv S = Set.univ := by
      ext x; rcases eq_focal_or_exists_pt x with rfl | ⟨n, rfl⟩ <;> simp [liftFiniteOrUniv, huniv]
    exact heq ▸ isCompact_univ

private lemma preimage_pt_eq_univ_iff {U : CompactOpens OptionNatFiniteOrUniv} :
    pt ⁻¹' (U : Set OptionNatFiniteOrUniv) = Set.univ ↔ focal ∈ (U : Set OptionNatFiniteOrUniv) :=
  ⟨fun huniv ↦ by_contra fun hnot ↦ Set.infinite_univ (huniv ▸
      (isFinite_of_isCompact_of_focal_notMem U.isCompact hnot).preimage pt_injective.injOn),
    fun hfoc ↦ by rw [isOpen_iff.mp U.isOpen hfoc, Set.preimage_univ]⟩

/-- Canonical order isomorphism `CompactOpens OptionNatFiniteOrUniv ≃o Order.FiniteOrUniv ℕ`. -/
def compactOpensOrderIsoFiniteOrUniv :
    CompactOpens OptionNatFiniteOrUniv ≃o Order.FiniteOrUniv ℕ where
  toFun U := ⟨pt ⁻¹' (U : Set OptionNatFiniteOrUniv), by
    by_cases hU : focal ∈ (U : Set OptionNatFiniteOrUniv)
    · right; rw [isOpen_iff.mp U.isOpen hU, Set.preimage_univ]
    · left; exact (isFinite_of_isCompact_of_focal_notMem U.isCompact hU).preimage
        pt_injective.injOn⟩
  invFun S := ⟨⟨liftFiniteOrUniv S, isCompact_liftFiniteOrUniv S⟩, isOpen_liftFiniteOrUniv S⟩
  left_inv U := by
    ext x
    rcases eq_focal_or_exists_pt x with rfl | ⟨n, rfl⟩
    · exact preimage_pt_eq_univ_iff
    · simp [liftFiniteOrUniv]
  right_inv _ := by ext n; simp [liftFiniteOrUniv]
  map_rel_iff' {U V} := by
    change (pt ⁻¹' (U : Set OptionNatFiniteOrUniv) ⊆ pt ⁻¹' (V : Set OptionNatFiniteOrUniv)) ↔
      (U : Set OptionNatFiniteOrUniv) ⊆ V
    refine ⟨fun h x hx ↦ ?_, fun h _ hn ↦ h hn⟩
    rcases eq_focal_or_exists_pt x with rfl | ⟨n, rfl⟩
    · exact preimage_pt_eq_univ_iff.mp
        (Set.eq_univ_of_univ_subset (preimage_pt_eq_univ_iff.mpr hx ▸ h))
    · exact h hx

/-- `CompactOpens OptionNatFiniteOrUniv` is not a Heyting lattice. -/
theorem not_isHeytingLattice_compactOpens :
    ¬ IsHeytingLattice (CompactOpens OptionNatFiniteOrUniv) := fun h ↦
  Order.not_isHeytingLattice_finiteOrUniv
    (compactOpensOrderIsoFiniteOrUniv.isHeytingLattice_iff.mp h)

/-- `PriestleyDual OptionNatFiniteOrUniv` is not an Esakia space. -/
theorem not_esakiaSpace_priestleyDual :
    ¬ EsakiaSpace (PriestleyDual OptionNatFiniteOrUniv) := fun h ↦
  not_isHeytingLattice_compactOpens
    (SpectralSpace.esakiaSpace_priestleyDual_iff_isHeytingLattice_compactOpens.mp h)

end OptionNatFiniteOrUniv

end TopologicalSpace

/-- Negative witness: there exists a nontrivial spectral space whose Priestley dual is not an
Esakia space. -/
theorem SpectralSpace.exists_nontrivial_spectralSpace_not_esakiaSpace_priestleyDual :
    ∃ (X : Type) (_ : TopologicalSpace X),
      SpectralSpace X ∧ Nontrivial X ∧
        ¬ EsakiaSpace (TopologicalSpace.PriestleyDual X) :=
  ⟨TopologicalSpace.OptionNatFiniteOrUniv, inferInstance, inferInstance, inferInstance,
    TopologicalSpace.OptionNatFiniteOrUniv.not_esakiaSpace_priestleyDual⟩
