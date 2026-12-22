module

public import Mathlib.CategoryTheory.Opposites
public import Mathlib.Order.Hom.CompleteLattice

/-!
# Basic Covers, Binary-Relation Calculus, and Suplattice Duality

Develops basic covers (predicative presentations of suplattices), their quotient complete lattices,
the binary-relation calculus with its unconditional universal right adjoint `relUniversalPreimage`,
the categories `BCov` and `SupLat`, and the categorical duality `BCov ≌ SupLatᵒᵖ`.

## Main declarations

- **Part 1**: `IsBasicCover`, `BasicCover`, `BasicCover.of`, `memCover`, `BasicCover.discrete`,
  `IsSuplatticeBase`, `baseCover`, `BasicCover.ofBase`.
- **Part 2**: `SubsetCovers`, `SubsetEquiv`, `BasicCover.subsetSetoid`, `CoverQuotient`,
  `CoverQuotient.mk`, `CoverQuotient.le`, `CoverQuotient.instPartialOrder`,
  `CoverQuotient.instCompleteLattice`, `CoverQuotient.mkSingleton`, `CoverQuotient.canonicalBase`,
  `CoverQuotient.isSuplatticeBase_canonicalBase`, `baseCoverQuotientOrderIso`,
  `completeLatticeCoverQuotientOrderIso`.
- **Part 3**: `relPreimage`, `relImage`, `relUniversalPreimage`, `relInv`, `relId`, `relComp`,
  `funRel`, `funRel_comp`, `IsTotalRel`, `IsSingleValuedRel`,
  `galoisConnection_relImage_relUniversalPreimage`, `galoisConnection_relImage_relPreimage_iff`,
  `relUniversalPreimage_eq_relPreimage_iff`.
- **Part 4**: `RespectsCovers`, `CoverRelEquiv`, `BCov`, `BCov.Hom`, `BCov.mkHom`, `SupLat`,
  `SupLat.Hom`, `BCov.toSupHom`, `BCov.ofSupHom`, `BCov.homEquivSupHom`, `BCov.toSupLatOp`,
  `SupLat.opToBCov`, `BCov.equivSupLatOp`, `BCov.canonicalBaseIso`,
  `BCov.baseIsoOfIsSuplatticeBase`.
- **Part 5**: Nontrivial positive and negative witnesses on `Fin 2` and `Set (Fin 2)`.

## References

* Lingyuan Ye, *Unification of Modal Logic via Topological Categories*, arXiv:2203.06596 (2022)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

universe u
open CategoryTheory Opposite

namespace FormalTopology

/-! ### Part 1: Basic covers and suplattice bases -/

section BasicCovers
variable {S : Type*} {cov : S → Set S → Prop} {a : S} {U V : Set S}

/-- A relation `cov : S → Set S → Prop` is a (basic) cover if it satisfies reflexivity
(`a ∈ U → cov a U`) and transitivity (`cov a U → (∀ u ∈ U, cov u V) → cov a V`). -/
def IsBasicCover {S : Type*} (cov : S → Set S → Prop) : Prop :=
  (∀ a U, a ∈ U → cov a U) ∧ ∀ a U V, cov a U → (∀ u ∈ U, cov u V) → cov a V

theorem isBasicCover_def (cov : S → Set S → Prop) : IsBasicCover cov ↔
    (∀ a U, a ∈ U → cov a U) ∧ ∀ a U V, cov a U → (∀ u ∈ U, cov u V) → cov a V := Iff.rfl

theorem IsBasicCover.mem (h : IsBasicCover cov) (ha : a ∈ U) : cov a U := h.1 a U ha

theorem IsBasicCover.trans (h : IsBasicCover cov) (hU : cov a U) (hUV : ∀ u ∈ U, cov u V) :
    cov a V := h.2 a U V hU hUV

theorem IsBasicCover.refl (h : IsBasicCover cov) (a : S) : cov a {a} := h.mem (Set.mem_singleton a)

theorem IsBasicCover.mono (h : IsBasicCover cov) (hUV : U ⊆ V) (ha : cov a U) : cov a V :=
  h.trans ha fun _ hu ↦ h.mem (hUV hu)

/-- A bundled basic cover `(S, ◁)`: a type `carrier` equipped with a basic cover relation `cov`. -/
structure BasicCover : Type (u + 1) where
  /-- The underlying type of basic observables. -/
  carrier : Type u
  /-- The covering relation between elements and subsets of `carrier`. -/
  cov : carrier → Set carrier → Prop
  /-- Proof that `cov` is a basic cover. -/
  isBasicCover : IsBasicCover cov

/-- Coerce a `BasicCover` to its underlying carrier type. -/
instance : CoeSort BasicCover.{u} (Type u) := ⟨BasicCover.carrier⟩
attribute [coe] BasicCover.carrier

namespace BasicCover
/-- Construct a `BasicCover` from a type, a covering relation, and a proof of `IsBasicCover`. -/
def of {S : Type u} (cov : S → Set S → Prop) (h : IsBasicCover cov) : BasicCover.{u} := ⟨S, cov, h⟩

theorem mem (𝒮 : BasicCover.{u}) {a : 𝒮} {U : Set 𝒮} (ha : a ∈ U) : 𝒮.cov a U :=
  𝒮.isBasicCover.mem ha

theorem trans (𝒮 : BasicCover.{u}) {a : 𝒮} {U V : Set 𝒮} (hU : 𝒮.cov a U)
    (hUV : ∀ u ∈ U, 𝒮.cov u V) : 𝒮.cov a V := 𝒮.isBasicCover.trans hU hUV

theorem refl (𝒮 : BasicCover.{u}) (a : 𝒮) : 𝒮.cov a {a} := 𝒮.isBasicCover.refl a

theorem mono (𝒮 : BasicCover.{u}) {a : 𝒮} {U V : Set 𝒮} (hUV : U ⊆ V) (ha : 𝒮.cov a U) :
    𝒮.cov a V := 𝒮.isBasicCover.mono hUV ha
end BasicCover

/-- The discrete (membership) cover on a type `S`: `a` is covered by `U` iff `a ∈ U`. -/
def memCover {S : Type*} (a : S) (U : Set S) : Prop := a ∈ U

theorem memCover_def (a : S) (U : Set S) : memCover a U ↔ a ∈ U := Iff.rfl

@[simp, grind =] theorem memCover_iff : memCover a U ↔ a ∈ U := Iff.rfl

/-- Membership `memCover` is a basic cover on any type `S`. -/
theorem isBasicCover_memCover (S : Type*) : IsBasicCover (memCover (S := S)) :=
  ⟨fun _ _ ha ↦ ha, fun _ _ _ ha hUV ↦ hUV _ ha⟩

/-- The discrete basic cover `(S, ∈)` on a type `S`. -/
def BasicCover.discrete (S : Type u) : BasicCover.{u} := ⟨S, memCover, isBasicCover_memCover S⟩

@[simp, grind =] theorem BasicCover.cov_discrete {S : Type u} (a : S) (U : Set S) :
    (BasicCover.discrete S).cov a U ↔ a ∈ U := Iff.rfl

section LatticeBase
variable {L : Type*} [CompleteLattice L]
/-- A subset `B` of a complete lattice `L` is a suplattice base if every `p : L` is the supremum of
the elements of `B` below `p`. -/
def IsSuplatticeBase (B : Set L) : Prop := ∀ p : L, sSup {a ∈ B | a ≤ p} = p

theorem isSuplatticeBase_def (B : Set L) :
    IsSuplatticeBase B ↔ ∀ p : L, sSup {a ∈ B | a ≤ p} = p := Iff.rfl

/-- The whole carrier `Set.univ` is a suplattice base of any complete lattice. -/
theorem isSuplatticeBase_univ : IsSuplatticeBase (Set.univ : Set L) := fun p ↦
  le_antisymm (sSup_le fun _ ha ↦ ha.2) (le_sSup ⟨Set.mem_univ p, le_rfl⟩)

/-- Canonical cover on a subset `B` of a complete lattice `L`: `(a : L) ≤ sSup ((↑) '' U)`. -/
def baseCover (B : Set L) : B → Set B → Prop := fun a U ↦ (a : L) ≤ sSup (Subtype.val '' U)

theorem baseCover_def (B : Set L) (a : B) (U : Set B) :
    baseCover B a U ↔ (a : L) ≤ sSup (Subtype.val '' U) := Iff.rfl

@[simp, grind =] theorem baseCover_iff {B : Set L} {a : B} {U : Set B} :
    baseCover B a U ↔ (a : L) ≤ sSup (Subtype.val '' U) := Iff.rfl

/-- For any subset `B` of a complete lattice `L`, `baseCover B` is a basic cover. -/
theorem isBasicCover_baseCover (B : Set L) : IsBasicCover (baseCover B) :=
  ⟨fun _ _ ha ↦ le_sSup (Set.mem_image_of_mem Subtype.val ha),
   fun _ _ _ hU hUV ↦ le_trans hU (sSup_le fun _ ⟨u, hu, heq⟩ ↦ heq ▸ hUV u hu)⟩
end LatticeBase

/-- The bundled basic cover induced on a subset `B` of a complete lattice `L`. -/
def BasicCover.ofBase {L : Type u} [CompleteLattice L] (B : Set L) : BasicCover.{u} :=
  ⟨B, baseCover B, isBasicCover_baseCover B⟩

@[simp, grind =] theorem BasicCover.cov_ofBase {L : Type u} [CompleteLattice L] (B : Set L)
    (a : B) (U : Set B) : (BasicCover.ofBase B).cov a U ↔ (a : L) ≤ sSup (Subtype.val '' U) :=
  Iff.rfl
end BasicCovers

/-! ### Part 2: Subset preorder, equivalence, and quotient suplattice -/

section SubsetPreorder

/-- Extension of `cov : S → Set S → Prop` to subsets: `U ◁ V` holds iff `∀ u ∈ U, cov u V`. -/
def SubsetCovers {S : Type*} (cov : S → Set S → Prop) (U V : Set S) : Prop := ∀ u ∈ U, cov u V

theorem subsetCovers_def {S : Type*} (cov : S → Set S → Prop) (U V : Set S) :
    SubsetCovers cov U V ↔ ∀ u ∈ U, cov u V := Iff.rfl

@[simp, grind =] theorem subsetCovers_iff {S : Type*} {cov : S → Set S → Prop} {U V : Set S} :
    SubsetCovers cov U V ↔ ∀ u ∈ U, cov u V := Iff.rfl

namespace SubsetCovers
section
variable {S : Type*} {cov : S → Set S → Prop} {U V W : Set S}
theorem refl (hcov : IsBasicCover cov) (U : Set S) : SubsetCovers cov U U := fun _ hu ↦ hcov.mem hu

theorem trans (hcov : IsBasicCover cov) (hUV : SubsetCovers cov U V) (hVW : SubsetCovers cov V W) :
    SubsetCovers cov U W := fun u hu ↦ hcov.trans (hUV u hu) hVW

theorem of_subset (hcov : IsBasicCover cov) (h : U ⊆ V) : SubsetCovers cov U V :=
  fun _ hu ↦ hcov.mem (h hu)

theorem univ_right (hcov : IsBasicCover cov) (U : Set S) : SubsetCovers cov U Set.univ :=
  fun _ _ ↦ hcov.mem (Set.mem_univ _)
end
section
variable {S : Type*} (cov : S → Set S → Prop)
theorem empty_left (V : Set S) : SubsetCovers cov ∅ V := fun _ hu ↦ False.elim hu

theorem singleton_left_iff (a : S) (V : Set S) : SubsetCovers cov {a} V ↔ cov a V :=
  ⟨fun h ↦ h a (Set.mem_singleton a), fun h _ hu ↦ by simpa [Set.mem_singleton_iff.mp hu] using h⟩

theorem union_left_iff (U₁ U₂ V : Set S) :
    SubsetCovers cov (U₁ ∪ U₂) V ↔ SubsetCovers cov U₁ V ∧ SubsetCovers cov U₂ V :=
  ⟨fun h ↦ ⟨fun u hu ↦ h u (Or.inl hu), fun u hu ↦ h u (Or.inr hu)⟩,
   fun ⟨h₁, h₂⟩ u hu ↦ hu.elim (h₁ u) (h₂ u)⟩

theorem sUnion_left_iff (ℱ : Set (Set S)) (V : Set S) :
    SubsetCovers cov (⋃₀ ℱ) V ↔ ∀ U ∈ ℱ, SubsetCovers cov U V :=
  ⟨fun h U hU u hu ↦ h u ⟨U, hU, hu⟩, fun h u ⟨U, hU, hu⟩ ↦ h U hU u hu⟩

theorem iUnion_left_iff {ι : Sort*} (f : ι → Set S) (V : Set S) :
    SubsetCovers cov (⋃ i, f i) V ↔ ∀ i, SubsetCovers cov (f i) V :=
  ⟨fun h i u hu ↦ h u (Set.mem_iUnion.mpr ⟨i, hu⟩),
   fun h u hu ↦ by rcases Set.mem_iUnion.mp hu with ⟨i, hui⟩; exact h i u hui⟩
end
end SubsetCovers

/-- Mutual covering equivalence relation `=◁` between subsets of `S`. -/
def SubsetEquiv {S : Type*} (cov : S → Set S → Prop) (U V : Set S) : Prop :=
  SubsetCovers cov U V ∧ SubsetCovers cov V U

theorem subsetEquiv_def {S : Type*} (cov : S → Set S → Prop) (U V : Set S) :
    SubsetEquiv cov U V ↔ SubsetCovers cov U V ∧ SubsetCovers cov V U := Iff.rfl

@[simp, grind =] theorem subsetEquiv_iff {S : Type*} {cov : S → Set S → Prop} {U V : Set S} :
    SubsetEquiv cov U V ↔ SubsetCovers cov U V ∧ SubsetCovers cov V U := Iff.rfl

namespace SubsetEquiv
variable {S : Type*} {cov : S → Set S → Prop} {U V W : Set S}
theorem refl (hcov : IsBasicCover cov) (U : Set S) : SubsetEquiv cov U U :=
  ⟨SubsetCovers.refl hcov U, SubsetCovers.refl hcov U⟩

theorem symm (h : SubsetEquiv cov U V) : SubsetEquiv cov V U := ⟨h.2, h.1⟩

theorem trans (hcov : IsBasicCover cov) (h₁ : SubsetEquiv cov U V) (h₂ : SubsetEquiv cov V W) :
    SubsetEquiv cov U W := ⟨SubsetCovers.trans hcov h₁.1 h₂.1, SubsetCovers.trans hcov h₂.2 h₁.2⟩
end SubsetEquiv

/-- The setoid on `Set 𝒮` induced by mutual covering equivalence `SubsetEquiv 𝒮.cov`. -/
def BasicCover.subsetSetoid (𝒮 : BasicCover.{u}) : Setoid (Set 𝒮) where
  r := SubsetEquiv 𝒮.cov
  iseqv := ⟨SubsetEquiv.refl 𝒮.isBasicCover, SubsetEquiv.symm, SubsetEquiv.trans 𝒮.isBasicCover⟩

/-- The quotient suplattice `𝒫(S) / =◁` presented by a basic cover `𝒮`. -/
def CoverQuotient (𝒮 : BasicCover.{u}) : Type u := Quotient 𝒮.subsetSetoid

namespace CoverQuotient
variable {𝒮 : BasicCover.{u}}

/-- Quotient projection sending a subset `U : Set 𝒮` to its equivalence class `[U]`. -/
def mk (U : Set 𝒮) : CoverQuotient 𝒮 := Quotient.mk 𝒮.subsetSetoid U

/-- Induction principle on `CoverQuotient 𝒮`. -/
@[elab_as_elim] theorem inductionOn {motive : CoverQuotient 𝒮 → Prop} (x : CoverQuotient 𝒮)
    (h : ∀ U : Set 𝒮, motive (mk U)) : motive x := Quotient.inductionOn (s := 𝒮.subsetSetoid) x h

theorem exists_rep (x : CoverQuotient 𝒮) : ∃ U : Set 𝒮, mk U = x := Quotient.exists_rep x

theorem mk_eq_mk_iff {U V : Set 𝒮} : mk U = mk V ↔ SubsetEquiv 𝒮.cov U V :=
  Quotient.eq (r := 𝒮.subsetSetoid)

/-- The partial order relation on `CoverQuotient 𝒮`: `[U] ≤ [V]` iff `U ◁ V`. -/
def le : CoverQuotient 𝒮 → CoverQuotient 𝒮 → Prop :=
  Quotient.lift₂ (SubsetCovers 𝒮.cov) fun _ _ _ _ (hU : SubsetEquiv 𝒮.cov _ _)
      (hV : SubsetEquiv 𝒮.cov _ _) ↦ propext
    ⟨fun h ↦ SubsetCovers.trans 𝒮.isBasicCover hU.2 (SubsetCovers.trans 𝒮.isBasicCover h hV.1),
     fun h ↦ SubsetCovers.trans 𝒮.isBasicCover hU.1 (SubsetCovers.trans 𝒮.isBasicCover h hV.2)⟩

/-- `CoverQuotient 𝒮` is partially ordered by `CoverQuotient.le`. -/
instance instPartialOrder : PartialOrder (CoverQuotient 𝒮) where
  le := CoverQuotient.le
  le_refl x := by obtain ⟨U, rfl⟩ := exists_rep x; exact SubsetCovers.refl 𝒮.isBasicCover U
  le_trans x y z := by obtain ⟨_, rfl⟩ := exists_rep x; obtain ⟨_, rfl⟩ := exists_rep y
                       obtain ⟨_, rfl⟩ := exists_rep z; exact SubsetCovers.trans 𝒮.isBasicCover
  le_antisymm x y := by obtain ⟨_, rfl⟩ := exists_rep x; obtain ⟨_, rfl⟩ := exists_rep y
                        exact fun h₁ h₂ ↦ mk_eq_mk_iff.mpr ⟨h₁, h₂⟩

@[simp, grind =] theorem mk_le_mk_iff {U V : Set 𝒮} : mk U ≤ mk V ↔ SubsetCovers 𝒮.cov U V :=
  Iff.rfl

theorem mk_mono {U V : Set 𝒮} (h : U ⊆ V) : mk U ≤ mk V := SubsetCovers.of_subset 𝒮.isBasicCover h

/-- Choice-free supremum operation on `CoverQuotient 𝒮`: `sSup s = [⋃₀ {U | [U] ∈ s}]`. -/
instance instSupSet : SupSet (CoverQuotient 𝒮) where sSup s := mk (⋃₀ {U : Set 𝒮 | mk U ∈ s})

/-- The choice-free `sSup` on `CoverQuotient 𝒮` is the least upper bound. -/
theorem isLUB_sSup (s : Set (CoverQuotient 𝒮)) : IsLUB s (sSup s) :=
  ⟨fun x hx ↦ by obtain ⟨_, rfl⟩ := exists_rep x; exact mk_mono (Set.subset_sUnion_of_mem hx),
   fun y hy ↦ by obtain ⟨_, rfl⟩ := exists_rep y; exact fun a ⟨_, hU, ha⟩ ↦ hy hU a ha⟩

/-- Complete lattice structure on `CoverQuotient 𝒮` via `completeLatticeOfSup`. -/
instance instCompleteLattice : CompleteLattice (CoverQuotient 𝒮) :=
  completeLatticeOfSup (CoverQuotient 𝒮) isLUB_sSup

@[simp] theorem sSup_mk_image (ℱ : Set (Set 𝒮)) : sSup (mk '' ℱ) = mk (⋃₀ ℱ) :=
  le_antisymm (sSup_le fun _ ⟨_, hU, e⟩ ↦ e ▸ mk_mono (Set.subset_sUnion_of_mem hU))
    (mk_mono (Set.sUnion_mono fun U hU ↦ ⟨U, hU, rfl⟩))

@[simp] theorem iSup_mk {ι : Sort*} (f : ι → Set 𝒮) : ⨆ i, mk (f i) = mk (⋃ i, f i) := by
  have h : Set.range (fun i ↦ mk (f i)) = mk '' Set.range f := by ext x; simp
  rw [iSup, h, sSup_mk_image, Set.sUnion_range]

@[simp] theorem sup_mk (U V : Set 𝒮) : mk U ⊔ mk V = mk (U ∪ V) := by
  rw [← sSup_pair, ← Set.image_pair, sSup_mk_image, Set.sUnion_pair]

@[simp] theorem bot_eq_mk_empty : (⊥ : CoverQuotient 𝒮) = mk ∅ := le_antisymm bot_le <| by
  obtain ⟨U, hU⟩ := exists_rep (⊥ : CoverQuotient 𝒮); rw [← hU]; exact fun _ h ↦ h.elim

@[simp] theorem top_eq_mk_univ : (⊤ : CoverQuotient 𝒮) = mk Set.univ := le_antisymm (by
  obtain ⟨U, hU⟩ := exists_rep (⊤ : CoverQuotient 𝒮); rw [← hU]
  exact SubsetCovers.univ_right 𝒮.isBasicCover U) le_top

/-- The class `[{a}]` of a singleton observable `a : 𝒮`. -/
def mkSingleton (a : 𝒮) : CoverQuotient 𝒮 := mk {a}

theorem mkSingleton_def (a : 𝒮) : mkSingleton a = mk {a} := rfl

@[simp, grind =] theorem mkSingleton_le_mk_iff {a : 𝒮} {U : Set 𝒮} :
    mkSingleton a ≤ mk U ↔ 𝒮.cov a U := SubsetCovers.singleton_left_iff 𝒮.cov a U

/-- Every class `[U]` is the supremum of the singleton classes of elements in `U`. -/
theorem mk_eq_iSup_mkSingleton (U : Set 𝒮) : mk U = ⨆ a ∈ U, mkSingleton a := by
  simp_rw [mkSingleton_def, iSup_mk]; congr; ext x; simp

/-- `[U] ≤ x` iff `[{a}] ≤ x` for all `a ∈ U`. -/
theorem mk_le_iff {U : Set 𝒮} {x : CoverQuotient 𝒮} : mk U ≤ x ↔ ∀ a ∈ U, mkSingleton a ≤ x := by
  rw [mk_eq_iSup_mkSingleton U]
  exact ⟨fun h a ha ↦ le_trans (le_iSup₂ (f := fun a (_ : a ∈ U) ↦ mkSingleton a) a ha) h, iSup₂_le⟩

/-- The canonical suplattice base of `CoverQuotient 𝒮`, consisting of singleton classes. -/
def canonicalBase (𝒮 : BasicCover.{u}) : Set (CoverQuotient 𝒮) := Set.range mkSingleton

theorem canonicalBase_def (𝒮 : BasicCover.{u}) : canonicalBase 𝒮 = Set.range mkSingleton := rfl

/-- The singleton classes form a suplattice base of `CoverQuotient 𝒮`. -/
theorem isSuplatticeBase_canonicalBase (𝒮 : BasicCover.{u}) :
    IsSuplatticeBase (canonicalBase 𝒮) := fun p ↦ by
  obtain ⟨U, rfl⟩ := exists_rep p; refine le_antisymm (sSup_le fun _ hx ↦ hx.2) ?_
  conv_lhs => rw [mk_eq_iSup_mkSingleton U]
  exact iSup₂_le fun a ha ↦ le_sSup ⟨⟨a, rfl⟩, mkSingleton_le_mk_iff.mpr (𝒮.mem ha)⟩
end CoverQuotient

section BaseCoverIso
variable {L : Type u} [CompleteLattice L]

/-- Order isomorphism `CoverQuotient (BasicCover.ofBase B) ≃o L` for any suplattice base `B`
of a complete lattice `L`. -/
def baseCoverQuotientOrderIso {B : Set L} (hB : IsSuplatticeBase B) :
    CoverQuotient (BasicCover.ofBase B) ≃o L where
  toFun := Quotient.lift (fun U : Set B ↦ sSup (Subtype.val '' U)) fun _ _ hUV ↦
    le_antisymm (sSup_le fun _ ⟨u, hu, e⟩ ↦ e ▸ hUV.1 u hu)
      (sSup_le fun _ ⟨v, hv, e⟩ ↦ e ▸ hUV.2 v hv)
  invFun p := CoverQuotient.mk {a : B | (a : L) ≤ p}
  left_inv x := by
    obtain ⟨U, rfl⟩ := CoverQuotient.exists_rep x
    exact CoverQuotient.mk_eq_mk_iff.mpr
      ⟨fun _ ha ↦ ha, fun _ hu ↦ le_sSup ⟨_, le_sSup (Set.mem_image_of_mem Subtype.val hu), rfl⟩⟩
  right_inv p := by
    have hset : Subtype.val '' {a : B | (a : L) ≤ p} = {x ∈ B | x ≤ p} := by
      ext x; exact ⟨fun ⟨⟨_, h⟩, hp, e⟩ ↦ e ▸ ⟨h, hp⟩, fun ⟨h, hp⟩ ↦ ⟨⟨x, h⟩, hp, rfl⟩⟩
    change sSup (Subtype.val '' {a : B | (a : L) ≤ p}) = p; rw [hset]; exact hB p
  map_rel_iff' {x y} := by
    obtain ⟨U, rfl⟩ := CoverQuotient.exists_rep x; obtain ⟨V, rfl⟩ := CoverQuotient.exists_rep y
    change sSup (Subtype.val '' U) ≤ sSup (Subtype.val '' V) ↔ SubsetCovers (baseCover B) U V
    rw [sSup_le_iff]; exact ⟨fun h u hu ↦ h _ ⟨u, hu, rfl⟩, fun h _ ⟨u, hu, e⟩ ↦ e ▸ h u hu⟩

@[simp] theorem baseCoverQuotientOrderIso_apply_mk {B : Set L} (hB : IsSuplatticeBase B)
    (U : Set B) : baseCoverQuotientOrderIso hB (CoverQuotient.mk U) = sSup (Subtype.val '' U) := rfl

@[simp] theorem baseCoverQuotientOrderIso_symm_apply {B : Set L} (hB : IsSuplatticeBase B)
    (p : L) : (baseCoverQuotientOrderIso hB).symm p = CoverQuotient.mk {a : B | (a : L) ≤ p} := rfl

/-- Order isomorphism `CoverQuotient (BasicCover.ofBase Set.univ) ≃o L` for any complete lattice. -/
def completeLatticeCoverQuotientOrderIso :
    CoverQuotient (BasicCover.ofBase (Set.univ : Set L)) ≃o L :=
  baseCoverQuotientOrderIso isSuplatticeBase_univ

@[simp] theorem completeLatticeCoverQuotientOrderIso_apply_mk (U : Set (Set.univ : Set L)) :
    completeLatticeCoverQuotientOrderIso (CoverQuotient.mk U) = sSup (Subtype.val '' U) := rfl

@[simp] theorem completeLatticeCoverQuotientOrderIso_symm_apply (p : L) :
    (completeLatticeCoverQuotientOrderIso (L := L)).symm p =
      CoverQuotient.mk {a : (Set.univ : Set L) | (a : L) ≤ p} := rfl
end BaseCoverIso
end SubsetPreorder

/-! ### Part 3: Binary-relation calculus -/

section RelationalCalculus
variable {S₁ S₂ S₃ S₄ : Type*}

/-- Existential inverse image `s⁻ W` of `W : Set S₂` along `s : S₁ → S₂ → Prop`. -/
def relPreimage (s : S₁ → S₂ → Prop) (W : Set S₂) : Set S₁ := {a | ∃ w ∈ W, s a w}

/-- Direct image `s→ X` of `X : Set S₁` along `s : S₁ → S₂ → Prop`. -/
def relImage (s : S₁ → S₂ → Prop) (X : Set S₁) : Set S₂ := {b | ∃ a ∈ X, s a b}

/-- Universal inverse image `s∀ W`, the unconditional right adjoint of `relImage s`. -/
def relUniversalPreimage (s : S₁ → S₂ → Prop) (W : Set S₂) : Set S₁ := {a | ∀ b, s a b → b ∈ W}

/-- Converse (inverse) `s⁻¹` of a binary relation `s : S₁ → S₂ → Prop`. -/
def relInv (s : S₁ → S₂ → Prop) : S₂ → S₁ → Prop := fun b a ↦ s a b

/-- The identity relation on `S`. -/
def relId (S : Type*) : S → S → Prop := (· = ·)

/-- Relational composition `t ∘ s` (`relComp t s a c ↔ ∃ b, s a b ∧ t b c`). -/
def relComp (t : S₂ → S₃ → Prop) (s : S₁ → S₂ → Prop) : S₁ → S₃ → Prop :=
  fun a c ↦ ∃ b, s a b ∧ t b c

/-- The graph relation of a function `f : S₁ → S₂`. -/
def funRel (f : S₁ → S₂) : S₁ → S₂ → Prop := fun a b ↦ f a = b

/-- A relation `s : S₁ → S₂ → Prop` is total (left-total / serial) if `∀ a, ∃ b, s a b`. -/
def IsTotalRel (s : S₁ → S₂ → Prop) : Prop := ∀ a, ∃ b, s a b

/-- A relation `s : S₁ → S₂ → Prop` is single-valued if each `a` has at most one related `b`. -/
def IsSingleValuedRel (s : S₁ → S₂ → Prop) : Prop := ∀ a b₁ b₂, s a b₁ → s a b₂ → b₁ = b₂

section RelDefs
variable (s : S₁ → S₂ → Prop)
theorem relPreimage_def (W : Set S₂) : relPreimage s W = {a | ∃ w ∈ W, s a w} := rfl

theorem relImage_def (X : Set S₁) : relImage s X = {b | ∃ a ∈ X, s a b} := rfl

theorem relUniversalPreimage_def (W : Set S₂) :
    relUniversalPreimage s W = {a | ∀ b, s a b → b ∈ W} := rfl

theorem relInv_def : relInv s = fun b a ↦ s a b := rfl

theorem relId_def (S : Type*) : relId S = (· = ·) := rfl

theorem relComp_def (t : S₂ → S₃ → Prop) (s : S₁ → S₂ → Prop) :
    relComp t s = fun a c ↦ ∃ b, s a b ∧ t b c := rfl

theorem funRel_def (f : S₁ → S₂) : funRel f = fun a b ↦ f a = b := rfl

theorem isTotalRel_def : IsTotalRel s ↔ ∀ a, ∃ b, s a b := Iff.rfl

theorem isSingleValuedRel_def : IsSingleValuedRel s ↔ ∀ a b₁ b₂, s a b₁ → s a b₂ → b₁ = b₂ :=
  Iff.rfl
end RelDefs

section RelSimp
variable {s : S₁ → S₂ → Prop} {W : Set S₂} {X : Set S₁} {a : S₁} {b : S₂}
@[simp, grind =] theorem mem_relPreimage : a ∈ relPreimage s W ↔ ∃ w ∈ W, s a w := Iff.rfl

@[simp, grind =] theorem mem_relImage : b ∈ relImage s X ↔ ∃ a ∈ X, s a b := Iff.rfl

@[simp, grind =] theorem mem_relUniversalPreimage :
    a ∈ relUniversalPreimage s W ↔ ∀ b, s a b → b ∈ W := Iff.rfl

@[simp, grind =] theorem relInv_apply : relInv s b a ↔ s a b := Iff.rfl

@[simp, grind =] theorem relInv_relInv (s : S₁ → S₂ → Prop) : relInv (relInv s) = s := rfl

@[simp, grind =] theorem relId_apply {S : Type*} {x y : S} : relId S x y ↔ x = y := Iff.rfl

@[simp, grind =] theorem relComp_apply {t : S₂ → S₃ → Prop} {c : S₃} :
    relComp t s a c ↔ ∃ b, s a b ∧ t b c := Iff.rfl

@[simp, grind =] theorem funRel_apply {f : S₁ → S₂} : funRel f a b ↔ f a = b := Iff.rfl

@[simp, grind =] theorem isTotalRel_iff : IsTotalRel s ↔ ∀ a, ∃ b, s a b := Iff.rfl

@[simp, grind =] theorem isSingleValuedRel_iff :
    IsSingleValuedRel s ↔ ∀ a b₁ b₂, s a b₁ → s a b₂ → b₁ = b₂ := Iff.rfl
end RelSimp

section AlgebraicLaws
variable (s : S₁ → S₂ → Prop)
@[simp] theorem relImage_empty : relImage s ∅ = ∅ := by ext b; simp

@[simp] theorem relImage_singleton (a : S₁) : relImage s {a} = {b | s a b} := by ext b; simp

@[simp] theorem relImage_union (X Y : Set S₁) :
    relImage s (X ∪ Y) = relImage s X ∪ relImage s Y := by ext b; simp [or_and_right, exists_or]

theorem relImage_sUnion (ℱ : Set (Set S₁)) : relImage s (⋃₀ ℱ) = ⋃₀ (relImage s '' ℱ) := by
  ext b; exact ⟨fun ⟨a, ⟨X, hX, h⟩, e⟩ ↦ ⟨_, ⟨X, hX, rfl⟩, a, h, e⟩,
    fun ⟨_, ⟨X, hX, rfl⟩, a, h, e⟩ ↦ ⟨a, ⟨X, hX, h⟩, e⟩⟩

theorem relImage_iUnion {ι : Sort*} (f : ι → Set S₁) :
    relImage s (⋃ i, f i) = ⋃ i, relImage s (f i) := by
  ext b; simp only [mem_relImage, Set.mem_iUnion]
  exact ⟨fun ⟨a, ⟨i, h⟩, e⟩ ↦ ⟨i, a, h, e⟩, fun ⟨i, a, h, e⟩ ↦ ⟨a, ⟨i, h⟩, e⟩⟩

theorem relImage_mono {X Y : Set S₁} (h : X ⊆ Y) : relImage s X ⊆ relImage s Y :=
  fun _ ⟨a, ha, hab⟩ ↦ ⟨a, h ha, hab⟩

@[simp] theorem relPreimage_empty : relPreimage s ∅ = ∅ := by ext a; simp

@[simp] theorem relPreimage_singleton (b : S₂) : relPreimage s {b} = {a | s a b} := by ext a; simp

@[simp] theorem relPreimage_union (U V : Set S₂) :
    relPreimage s (U ∪ V) = relPreimage s U ∪ relPreimage s V := by
  ext a; simp [or_and_right, exists_or]

theorem relPreimage_sUnion (ℱ : Set (Set S₂)) :
    relPreimage s (⋃₀ ℱ) = ⋃₀ (relPreimage s '' ℱ) := by
  ext a; exact ⟨fun ⟨w, ⟨W, hW, h⟩, e⟩ ↦ ⟨_, ⟨W, hW, rfl⟩, w, h, e⟩,
    fun ⟨_, ⟨W, hW, rfl⟩, w, h, e⟩ ↦ ⟨w, ⟨W, hW, h⟩, e⟩⟩

theorem relPreimage_iUnion {ι : Sort*} (f : ι → Set S₂) :
    relPreimage s (⋃ i, f i) = ⋃ i, relPreimage s (f i) := by
  ext a; simp only [mem_relPreimage, Set.mem_iUnion]
  exact ⟨fun ⟨w, ⟨i, h⟩, e⟩ ↦ ⟨i, w, h, e⟩, fun ⟨i, w, h, e⟩ ↦ ⟨w, ⟨i, h⟩, e⟩⟩

theorem relPreimage_mono {U V : Set S₂} (h : U ⊆ V) : relPreimage s U ⊆ relPreimage s V :=
  fun _ ⟨w, hw, haw⟩ ↦ ⟨w, h hw, haw⟩

theorem relPreimage_eq_relImage_relInv (W : Set S₂) : relPreimage s W = relImage (relInv s) W := rfl

@[simp] theorem relUniversalPreimage_univ : relUniversalPreimage s Set.univ = Set.univ := by
  ext a; simp

@[simp] theorem relUniversalPreimage_inter (U V : Set S₂) :
    relUniversalPreimage s (U ∩ V) = relUniversalPreimage s U ∩ relUniversalPreimage s V := by
  ext a; simp [imp_and, forall_and]

theorem relUniversalPreimage_sInter (ℱ : Set (Set S₂)) :
    relUniversalPreimage s (⋂₀ ℱ) = ⋂₀ (relUniversalPreimage s '' ℱ) := by
  ext a; exact ⟨fun ha _ ⟨W, hW, e⟩ ↦ e ▸ fun b hab ↦ ha b hab W hW,
    fun ha b hab W hW ↦ ha (relUniversalPreimage s W) ⟨W, hW, rfl⟩ b hab⟩

theorem relUniversalPreimage_iInter {ι : Sort*} (f : ι → Set S₂) :
    relUniversalPreimage s (⋂ i, f i) = ⋂ i, relUniversalPreimage s (f i) := by
  ext a; simp only [mem_relUniversalPreimage, Set.mem_iInter]
  exact ⟨fun h i b hab ↦ h b hab i, fun h b hab i ↦ h i b hab⟩

theorem relUniversalPreimage_mono {U V : Set S₂} (h : U ⊆ V) :
    relUniversalPreimage s U ⊆ relUniversalPreimage s V := fun _ ha b hab ↦ h (ha b hab)

/-- `relUniversalPreimage s ∅ = ∅` holds iff `s` is total. -/
theorem relUniversalPreimage_empty_iff : relUniversalPreimage s ∅ = ∅ ↔ IsTotalRel s := by
  rw [Set.eq_empty_iff_forall_notMem]
  simp only [mem_relUniversalPreimage, Set.mem_empty_iff_false, imp_false, isTotalRel_iff]
  push Not; rfl
end AlgebraicLaws

section CompAndFun
variable (t : S₂ → S₃ → Prop) (s : S₁ → S₂ → Prop)
@[simp] theorem relImage_relComp (X : Set S₁) :
    relImage (relComp t s) X = relImage t (relImage s X) := by
  ext c; exact ⟨fun ⟨a, ha, b, h, h'⟩ ↦ ⟨b, ⟨a, ha, h⟩, h'⟩,
    fun ⟨b, ⟨a, ha, h⟩, h'⟩ ↦ ⟨a, ha, b, h, h'⟩⟩

@[simp] theorem relPreimage_relComp (W : Set S₃) :
    relPreimage (relComp t s) W = relPreimage s (relPreimage t W) := by
  ext a; exact ⟨fun ⟨c, hc, b, h, h'⟩ ↦ ⟨b, ⟨c, hc, h'⟩, h⟩,
    fun ⟨b, ⟨c, hc, h'⟩, h⟩ ↦ ⟨c, hc, b, h, h'⟩⟩

@[simp] theorem relUniversalPreimage_relComp (W : Set S₃) :
    relUniversalPreimage (relComp t s) W = relUniversalPreimage s (relUniversalPreimage t W) := by
  ext a; exact ⟨fun ha b h c h' ↦ ha c ⟨b, h, h'⟩, fun ha c ⟨b, h, h'⟩ ↦ ha b h c h'⟩

@[simp] theorem relImage_relId (X : Set S₁) : relImage (relId S₁) X = X := by ext b; simp

@[simp] theorem relPreimage_relId (W : Set S₁) : relPreimage (relId S₁) W = W := by ext a; simp

@[simp] theorem relUniversalPreimage_relId (W : Set S₁) :
    relUniversalPreimage (relId S₁) W = W := by ext a; simp

@[simp] theorem relComp_id_left : relComp (relId S₂) s = s := by
  funext a c; exact propext ⟨fun ⟨_, h, e⟩ ↦ e ▸ h, fun h ↦ ⟨c, h, rfl⟩⟩

@[simp] theorem relComp_id_right : relComp s (relId S₁) = s := by
  funext a c; exact propext ⟨fun ⟨_, e, h⟩ ↦ e.symm ▸ h, fun h ↦ ⟨a, rfl, h⟩⟩
end CompAndFun

theorem relComp_assoc (u : S₃ → S₄ → Prop) (t : S₂ → S₃ → Prop) (s : S₁ → S₂ → Prop) :
    relComp u (relComp t s) = relComp (relComp u t) s := by
  funext a d; exact propext ⟨fun ⟨c, ⟨b, h₁, h₂⟩, h₃⟩ ↦ ⟨b, h₁, c, h₂, h₃⟩,
    fun ⟨b, h₁, c, h₂, h₃⟩ ↦ ⟨c, ⟨b, h₁, h₂⟩, h₃⟩⟩

/-- Graph relation of `g ∘ f` equals `relComp (funRel g) (funRel f)`. -/
theorem funRel_comp (g : S₂ → S₃) (f : S₁ → S₂) :
    funRel (g ∘ f) = relComp (funRel g) (funRel f) :=
  funext fun a ↦ funext fun c ↦ propext ⟨fun h ↦ ⟨f a, rfl, h⟩,
    fun ⟨_, hb, hc⟩ ↦ by change g (f a) = c; rw [hb]; exact hc⟩

@[simp] theorem relImage_funRel (f : S₁ → S₂) (X : Set S₁) : relImage (funRel f) X = f '' X := rfl

@[simp] theorem relPreimage_funRel (f : S₁ → S₂) (W : Set S₂) :
    relPreimage (funRel f) W = f ⁻¹' W := by ext a; simp

@[simp] theorem relUniversalPreimage_funRel (f : S₁ → S₂) (W : Set S₂) :
    relUniversalPreimage (funRel f) W = f ⁻¹' W := by ext a; simp

theorem isTotalRel_funRel (f : S₁ → S₂) : IsTotalRel (funRel f) := fun a ↦ ⟨f a, rfl⟩

theorem isSingleValuedRel_funRel (f : S₁ → S₂) : IsSingleValuedRel (funRel f) :=
  fun _ _ _ h₁ h₂ ↦ h₁.symm.trans h₂

theorem isTotalRel_relId (S : Type*) : IsTotalRel (relId S) := fun a ↦ ⟨a, rfl⟩

theorem isSingleValuedRel_relId (S : Type*) : IsSingleValuedRel (relId S) :=
  fun _ _ _ h₁ h₂ ↦ h₁.symm.trans h₂

theorem isTotalRel_relComp {t : S₂ → S₃ → Prop} {s : S₁ → S₂ → Prop}
    (ht : IsTotalRel t) (hs : IsTotalRel s) : IsTotalRel (relComp t s) := fun a ↦ by
  rcases hs a with ⟨b, hab⟩; rcases ht b with ⟨c, hbc⟩; exact ⟨c, b, hab, hbc⟩

theorem isSingleValuedRel_relComp {t : S₂ → S₃ → Prop} {s : S₁ → S₂ → Prop}
    (ht : IsSingleValuedRel t) (hs : IsSingleValuedRel s) : IsSingleValuedRel (relComp t s) := by
  rintro a c₁ c₂ ⟨b₁, hab₁, hbc₁⟩ ⟨b₂, hab₂, hbc₂⟩
  cases hs a b₁ b₂ hab₁ hab₂; exact ht b₁ c₁ c₂ hbc₁ hbc₂

/-- Unconditional Galois connection between `relImage s` and `relUniversalPreimage s`. -/
theorem galoisConnection_relImage_relUniversalPreimage (s : S₁ → S₂ → Prop) :
    GaloisConnection (relImage s) (relUniversalPreimage s) := fun _ _ ↦
  ⟨fun h _ ha _ hab ↦ h ⟨_, ha, hab⟩, fun h _ ⟨_, ha, hab⟩ ↦ h ha _ hab⟩

/-- For a total relation `s`, `relUniversalPreimage s W ⊆ relPreimage s W`. -/
theorem relUniversalPreimage_subset_relPreimage {s : S₁ → S₂ → Prop} (hs : IsTotalRel s)
    (W : Set S₂) : relUniversalPreimage s W ⊆ relPreimage s W := fun a ha ↦ by
  rcases hs a with ⟨b, hab⟩; exact ⟨b, ha b hab, hab⟩

/-- For a single-valued relation `s`, `relPreimage s W ⊆ relUniversalPreimage s W`. -/
theorem relPreimage_subset_relUniversalPreimage {s : S₁ → S₂ → Prop} (hs : IsSingleValuedRel s)
    (W : Set S₂) : relPreimage s W ⊆ relUniversalPreimage s W :=
  fun a ⟨w, hwW, haw⟩ b hab ↦ hs a w b haw hab ▸ hwW

/-- For a total, single-valued relation `s`, universal and existential inverse images coincide. -/
theorem relUniversalPreimage_eq_relPreimage {s : S₁ → S₂ → Prop} (ht : IsTotalRel s)
    (hsv : IsSingleValuedRel s) (W : Set S₂) : relUniversalPreimage s W = relPreimage s W :=
  Set.Subset.antisymm (relUniversalPreimage_subset_relPreimage ht W)
    (relPreimage_subset_relUniversalPreimage hsv W)

/-- `relImage s` and `relPreimage s` form a Galois connection iff `s` is total and single-valued.
-/
theorem galoisConnection_relImage_relPreimage_iff (s : S₁ → S₂ → Prop) :
    GaloisConnection (relImage s) (relPreimage s) ↔ IsTotalRel s ∧ IsSingleValuedRel s := by
  constructor
  · intro h; refine ⟨fun a ↦ ?_, fun a b₁ b₂ h₁ h₂ ↦ ?_⟩
    · by_contra hnone
      have hsub : relImage s {a} ⊆ (∅ : Set S₂) := fun b ⟨_, hx, hxb⟩ ↦
        hnone ⟨b, Set.mem_singleton_iff.mp hx ▸ hxb⟩
      exact absurd ((h {a} ∅).mp hsub (Set.mem_singleton a)) (by simp)
    · have hsub : ({a} : Set S₁) ⊆ relPreimage s {b₁} := fun _ hx ↦
        ⟨b₁, Set.mem_singleton b₁, (Set.mem_singleton_iff.mp hx).symm ▸ h₁⟩
      exact (Set.mem_singleton_iff.mp ((h {a} {b₁}).mpr hsub ⟨a, Set.mem_singleton a, h₂⟩)).symm
  · rintro ⟨ht, hsv⟩ X W; rw [← relUniversalPreimage_eq_relPreimage ht hsv W]
    exact galoisConnection_relImage_relUniversalPreimage s X W

/-- Universal and existential inverse images coincide (`relUniversalPreimage s = relPreimage s`)
if and only if `s` is both total and single-valued. -/
theorem relUniversalPreimage_eq_relPreimage_iff (s : S₁ → S₂ → Prop) :
    relUniversalPreimage s = relPreimage s ↔ IsTotalRel s ∧ IsSingleValuedRel s where
  mp h := (galoisConnection_relImage_relPreimage_iff s).mp
    (h ▸ galoisConnection_relImage_relUniversalPreimage s)
  mpr := fun ⟨ht, hsv⟩ ↦ funext (relUniversalPreimage_eq_relPreimage ht hsv)
end RelationalCalculus

/-! ### Part 4: `RespectsCovers`, `CoverRelEquiv`, `BCov`, `SupLat`, and duality -/

section MorphismsAndCategories

/-- A binary relation `s : 𝒮₁ → 𝒮₂ → Prop` respects the covers if `U ◁₂ V` implies
`s⁻ U ◁₁ s⁻ V` for all subsets `U, V : Set 𝒮₂`. -/
def RespectsCovers (𝒮₁ 𝒮₂ : BasicCover.{u}) (s : 𝒮₁ → 𝒮₂ → Prop) : Prop :=
  ∀ U V : Set 𝒮₂, SubsetCovers 𝒮₂.cov U V →
    SubsetCovers 𝒮₁.cov (relPreimage s U) (relPreimage s V)

/-- Equivalence on binary relations `𝒮₁ → 𝒮₂ → Prop` induced by mutual covering equivalence of
existential inverse images. -/
def CoverRelEquiv (𝒮₁ 𝒮₂ : BasicCover.{u}) (s s' : 𝒮₁ → 𝒮₂ → Prop) : Prop :=
  ∀ W : Set 𝒮₂, SubsetEquiv 𝒮₁.cov (relPreimage s W) (relPreimage s' W)

section RelCoverProps
variable (𝒮₁ 𝒮₂ : BasicCover.{u}) (s s' : 𝒮₁ → 𝒮₂ → Prop)
theorem respectsCovers_def : RespectsCovers 𝒮₁ 𝒮₂ s ↔ ∀ U V : Set 𝒮₂, SubsetCovers 𝒮₂.cov U V →
    SubsetCovers 𝒮₁.cov (relPreimage s U) (relPreimage s V) := Iff.rfl

/-- Elementwise characterization of `RespectsCovers`. -/
theorem respectsCovers_iff_forall_elem :
    RespectsCovers 𝒮₁ 𝒮₂ s ↔ ∀ a b V, s a b → 𝒮₂.cov b V → 𝒮₁.cov a (relPreimage s V) :=
  ⟨fun h a b V hab hbV ↦ h {b} V ((SubsetCovers.singleton_left_iff 𝒮₂.cov b V).mpr hbV)
      a ⟨b, Set.mem_singleton b, hab⟩, fun h _ V hUV a ⟨b, hbU, hab⟩ ↦ h a b V hab (hUV b hbU)⟩

theorem coverRelEquiv_def : CoverRelEquiv 𝒮₁ 𝒮₂ s s' ↔
    ∀ W : Set 𝒮₂, SubsetEquiv 𝒮₁.cov (relPreimage s W) (relPreimage s' W) := Iff.rfl

theorem coverRelEquiv_refl : CoverRelEquiv 𝒮₁ 𝒮₂ s s :=
  fun W ↦ SubsetEquiv.refl 𝒮₁.isBasicCover (relPreimage s W)

/-- Two relations are `CoverRelEquiv` iff they have equivalent inverse images on singletons. -/
theorem coverRelEquiv_iff_forall_singleton : CoverRelEquiv 𝒮₁ 𝒮₂ s s' ↔
    ∀ b : 𝒮₂, SubsetEquiv 𝒮₁.cov (relPreimage s {b}) (relPreimage s' {b}) :=
  ⟨fun h b ↦ h {b}, fun h _ ↦
    ⟨fun a ⟨b, hbW, hab⟩ ↦ 𝒮₁.mono (relPreimage_mono s' (Set.singleton_subset_iff.mpr hbW))
        ((h b).1 a ⟨b, Set.mem_singleton b, hab⟩),
     fun a ⟨b, hbW, hab⟩ ↦ 𝒮₁.mono (relPreimage_mono s (Set.singleton_subset_iff.mpr hbW))
        ((h b).2 a ⟨b, Set.mem_singleton b, hab⟩)⟩⟩
end RelCoverProps

section RelCoverImplicit
variable {𝒮₁ 𝒮₂ 𝒮₃ : BasicCover.{u}} {s s' s₁ s₂ s₃ : 𝒮₁ → 𝒮₂ → Prop} {t t' : 𝒮₂ → 𝒮₃ → Prop}
theorem respectsCovers_relId (𝒮 : BasicCover.{u}) : RespectsCovers 𝒮 𝒮 (relId 𝒮) :=
  fun _ _ hUV ↦ by simpa only [relPreimage_relId] using hUV

theorem respectsCovers_relComp (hs : RespectsCovers 𝒮₁ 𝒮₂ s) (ht : RespectsCovers 𝒮₂ 𝒮₃ t) :
    RespectsCovers 𝒮₁ 𝒮₃ (relComp t s) := fun U V hUV ↦ by
  rw [relPreimage_relComp, relPreimage_relComp]; exact hs _ _ (ht U V hUV)

theorem coverRelEquiv_symm (h : CoverRelEquiv 𝒮₁ 𝒮₂ s s') : CoverRelEquiv 𝒮₁ 𝒮₂ s' s :=
  fun W ↦ (h W).symm

theorem coverRelEquiv_trans (h₁ : CoverRelEquiv 𝒮₁ 𝒮₂ s₁ s₂) (h₂ : CoverRelEquiv 𝒮₁ 𝒮₂ s₂ s₃) :
    CoverRelEquiv 𝒮₁ 𝒮₂ s₁ s₃ := fun W ↦ SubsetEquiv.trans 𝒮₁.isBasicCover (h₁ W) (h₂ W)

/-- Congruence of relational composition under `CoverRelEquiv`. -/
theorem coverRelEquiv_comp_congr (hs : RespectsCovers 𝒮₁ 𝒮₂ s) (hss' : CoverRelEquiv 𝒮₁ 𝒮₂ s s')
    (htt' : CoverRelEquiv 𝒮₂ 𝒮₃ t t') : CoverRelEquiv 𝒮₁ 𝒮₃ (relComp t s) (relComp t' s') :=
  fun W ↦ by
    rw [relPreimage_relComp, relPreimage_relComp]
    exact SubsetEquiv.trans 𝒮₁.isBasicCover ⟨hs _ _ (htt' W).1, hs _ _ (htt' W).2⟩
      (hss' (relPreimage t' W))
end RelCoverImplicit

/-- The category `BCov` of basic covers and equivalence classes of cover-respecting relations. -/
abbrev BCov : Type (u + 1) := BasicCover.{u}

namespace BCov
/-- Setoid on cover-respecting relations from `𝒮₁` to `𝒮₂` modulo `CoverRelEquiv`. -/
def relSetoid (𝒮₁ 𝒮₂ : BasicCover.{u}) :
    Setoid {s : 𝒮₁ → 𝒮₂ → Prop // RespectsCovers 𝒮₁ 𝒮₂ s} where
  r x y := CoverRelEquiv 𝒮₁ 𝒮₂ x.val y.val
  iseqv := ⟨fun x ↦ coverRelEquiv_refl _ _ x.val, coverRelEquiv_symm, coverRelEquiv_trans⟩

/-- Morphisms in `BCov`: equivalence classes of cover-respecting relations modulo `CoverRelEquiv`.
-/
def Hom (𝒮₁ 𝒮₂ : BasicCover.{u}) : Type u := Quotient (relSetoid 𝒮₁ 𝒮₂)

/-- Category structure on `BCov`. -/
instance instCategory : Category.{u} BCov.{u} where
  Hom 𝒮₁ 𝒮₂ := Hom 𝒮₁ 𝒮₂
  id 𝒮 := Quotient.mk (relSetoid 𝒮 𝒮) ⟨relId 𝒮, respectsCovers_relId 𝒮⟩
  comp {𝒮₁ 𝒮₂ 𝒮₃} f g := Quotient.lift₂
    (fun (x : {s : 𝒮₁ → 𝒮₂ → Prop // RespectsCovers 𝒮₁ 𝒮₂ s})
         (y : {t : 𝒮₂ → 𝒮₃ → Prop // RespectsCovers 𝒮₂ 𝒮₃ t}) ↦
      (Quotient.mk (relSetoid 𝒮₁ 𝒮₃)
        ⟨relComp y.val x.val, respectsCovers_relComp x.property y.property⟩ : Hom 𝒮₁ 𝒮₃))
    (fun x₁ _ _ _ (hx : CoverRelEquiv _ _ _ _) (hy : CoverRelEquiv _ _ _ _) ↦
      Quotient.sound (s := relSetoid 𝒮₁ 𝒮₃) (coverRelEquiv_comp_congr x₁.property hx hy)) f g
  id_comp {𝒮₁ 𝒮₂} f := by
    obtain ⟨⟨s, _⟩, rfl⟩ := Quotient.exists_rep f; refine Quotient.sound (s := relSetoid _ _) ?_
    change CoverRelEquiv 𝒮₁ 𝒮₂ (relComp s (relId 𝒮₁)) s
    rw [relComp_id_right]; exact coverRelEquiv_refl 𝒮₁ 𝒮₂ s
  comp_id {𝒮₁ 𝒮₂} f := by
    obtain ⟨⟨s, _⟩, rfl⟩ := Quotient.exists_rep f; refine Quotient.sound (s := relSetoid _ _) ?_
    change CoverRelEquiv 𝒮₁ 𝒮₂ (relComp (relId 𝒮₂) s) s
    rw [relComp_id_left]; exact coverRelEquiv_refl 𝒮₁ 𝒮₂ s
  assoc {𝒮₁ 𝒮₂ 𝒮₃ 𝒮₄} f g h := by
    obtain ⟨⟨s, _⟩, rfl⟩ := Quotient.exists_rep f; obtain ⟨⟨t, _⟩, rfl⟩ := Quotient.exists_rep g
    obtain ⟨⟨u, _⟩, rfl⟩ := Quotient.exists_rep h; refine Quotient.sound (s := relSetoid _ _) ?_
    change CoverRelEquiv 𝒮₁ 𝒮₄ (relComp u (relComp t s)) (relComp (relComp u t) s)
    rw [relComp_assoc]; exact coverRelEquiv_refl 𝒮₁ 𝒮₄ _

variable {𝒮₁ 𝒮₂ 𝒮₃ : BasicCover.{u}}
/-- Construct a morphism in `BCov` from a cover-respecting relation. -/
def mkHom (s : 𝒮₁ → 𝒮₂ → Prop) (hs : RespectsCovers 𝒮₁ 𝒮₂ s) : 𝒮₁ ⟶ 𝒮₂ :=
  Quotient.mk (relSetoid 𝒮₁ 𝒮₂) ⟨s, hs⟩

/-- Induction principle on morphisms in `BCov`. -/
@[elab_as_elim] theorem homInductionOn {motive : (𝒮₁ ⟶ 𝒮₂) → Prop} (f : 𝒮₁ ⟶ 𝒮₂)
    (h : ∀ (s : 𝒮₁ → 𝒮₂ → Prop) (hs : RespectsCovers 𝒮₁ 𝒮₂ s), motive (mkHom s hs)) : motive f :=
  Quotient.inductionOn (s := relSetoid 𝒮₁ 𝒮₂) f fun ⟨s, hs⟩ ↦ h s hs

theorem hom_eq_iff {s s' : 𝒮₁ → 𝒮₂ → Prop} (hs : RespectsCovers 𝒮₁ 𝒮₂ s)
    (hs' : RespectsCovers 𝒮₁ 𝒮₂ s') : mkHom s hs = mkHom s' hs' ↔ CoverRelEquiv 𝒮₁ 𝒮₂ s s' :=
  Quotient.eq (r := relSetoid 𝒮₁ 𝒮₂)

theorem id_eq_mkHom (𝒮 : BasicCover.{u}) :
    (𝟙 𝒮 : 𝒮 ⟶ 𝒮) = mkHom (relId 𝒮) (respectsCovers_relId 𝒮) := rfl

@[simp] theorem comp_mkHom {s : 𝒮₁ → 𝒮₂ → Prop} (hs : RespectsCovers 𝒮₁ 𝒮₂ s)
    {t : 𝒮₂ → 𝒮₃ → Prop} (ht : RespectsCovers 𝒮₂ 𝒮₃ t) :
    mkHom s hs ≫ mkHom t ht = mkHom (relComp t s) (respectsCovers_relComp hs ht) := rfl
end BCov

/-- The category `SupLat` of complete lattices (suplattices) and `sSup`-preserving maps. -/
structure SupLat : Type (u + 1) where
  /-- Construct a bundled `SupLat` from a type equipped with a `CompleteLattice` instance. -/
  of ::
  /-- The underlying type of the suplattice. -/
  carrier : Type u
  /-- The complete lattice instance on `carrier`. -/
  [str : CompleteLattice carrier]
attribute [instance] SupLat.str

namespace SupLat
/-- Coerce a `SupLat` to its underlying carrier type. -/
instance : CoeSort SupLat.{u} (Type u) := ⟨SupLat.carrier⟩
attribute [coe] SupLat.carrier
theorem coe_of (L : Type u) [CompleteLattice L] : (SupLat.of L : Type u) = L := rfl

/-- Default inhabitant of `SupLat` given by the one-element complete lattice `PUnit`. -/
instance : Inhabited SupLat.{u} := ⟨SupLat.of PUnit⟩

/-- Morphisms in `SupLat`, wrapping `sSupHom X Y`. -/
@[ext] structure Hom (X Y : SupLat.{u}) : Type u where
  /-- The underlying `sSup`-preserving homomorphism. -/
  hom : sSupHom X Y

/-- Category structure on `SupLat`. -/
instance instCategory : Category.{u} SupLat.{u} where
  Hom X Y := Hom X Y
  id X := ⟨sSupHom.id X⟩
  comp f g := ⟨g.hom.comp f.hom⟩

variable {X Y Z : SupLat.{u}}
/-- Package a `sSupHom` as a morphism in `SupLat`. -/
def ofHom {A B : Type u} [CompleteLattice A] [CompleteLattice B] (φ : sSupHom A B) :
    SupLat.of A ⟶ SupLat.of B := ⟨φ⟩

@[ext] theorem ext {f g : X ⟶ Y} (h : ∀ x : X, f.hom x = g.hom x) : f = g := Hom.ext (sSupHom.ext h)

@[simp] theorem hom_id (X : SupLat.{u}) : (𝟙 X : X ⟶ X).hom = sSupHom.id X := rfl

@[simp] theorem hom_comp (f : X ⟶ Y) (g : Y ⟶ Z) : (f ≫ g).hom = g.hom.comp f.hom := rfl

@[simp] theorem hom_ofHom {A B : Type u} [CompleteLattice A] [CompleteLattice B]
    (φ : sSupHom A B) : (ofHom φ).hom = φ := rfl

/-- Construct an isomorphism in `SupLat` from an order isomorphism between complete lattices. -/
def Iso.mk (e : X ≃o Y) : X ≅ Y where
  hom := ⟨⟨e, map_sSup e⟩⟩; inv := ⟨⟨e.symm, map_sSup e.symm⟩⟩
  hom_inv_id := by ext x; exact e.symm_apply_apply x
  inv_hom_id := by ext y; exact e.apply_symm_apply y

@[simp] theorem iso_mk_hom_apply (e : X ≃o Y) (x : X) : (Iso.mk e).hom.hom x = e x := rfl

@[simp] theorem iso_mk_inv_apply (e : X ≃o Y) (y : Y) : (Iso.mk e).inv.hom y = e.symm y := rfl
end SupLat

namespace BCov
variable {𝒮₁ 𝒮₂ 𝒮₃ : BasicCover.{u}}

/-- Convert a `BCov` morphism `f : 𝒮₁ ⟶ 𝒮₂` into `sSupHom (CoverQuotient 𝒮₂) (CoverQuotient 𝒮₁)`.
-/
def toSupHom (f : 𝒮₁ ⟶ 𝒮₂) : sSupHom (CoverQuotient 𝒮₂) (CoverQuotient 𝒮₁) :=
  Quotient.lift (fun x : {s : 𝒮₁ → 𝒮₂ → Prop // RespectsCovers 𝒮₁ 𝒮₂ s} ↦
    let liftFn : CoverQuotient 𝒮₂ → CoverQuotient 𝒮₁ :=
      Quotient.lift (fun U : Set 𝒮₂ ↦ CoverQuotient.mk (relPreimage x.val U))
        fun U V hUV ↦ CoverQuotient.mk_eq_mk_iff.mpr ⟨x.property U V hUV.1, x.property V U hUV.2⟩
    { toFun := liftFn
      map_sSup' := fun S ↦ le_antisymm (by
        change CoverQuotient.mk (relPreimage x.val (⋃₀ {U : Set 𝒮₂ | CoverQuotient.mk U ∈ S})) ≤ _
        rw [CoverQuotient.mk_le_iff]; rintro a ⟨b, ⟨U, hUS, hbU⟩, hab⟩
        have hmem : CoverQuotient.mk (relPreimage x.val U) ∈ liftFn '' S := ⟨_, hUS, rfl⟩
        exact le_trans (CoverQuotient.mkSingleton_le_mk_iff.mpr
          (𝒮₁.mem (⟨b, hbU, hab⟩ : a ∈ relPreimage x.val U))) (le_sSup hmem))
        (sSup_le fun _ ⟨q, hqS, e⟩ ↦ by
          obtain ⟨U, rfl⟩ := CoverQuotient.exists_rep q
          exact e ▸ CoverQuotient.mk_mono (relPreimage_mono x.val
            (Set.subset_sUnion_of_mem hqS))) })
    (fun _ _ (hxy : CoverRelEquiv _ _ _ _) ↦ sSupHom.ext fun q ↦ by
      obtain ⟨U, rfl⟩ := CoverQuotient.exists_rep q; exact CoverQuotient.mk_eq_mk_iff.mpr (hxy U)) f

@[simp] theorem toSupHom_mkHom_apply_mk (s : 𝒮₁ → 𝒮₂ → Prop) (hs : RespectsCovers 𝒮₁ 𝒮₂ s)
    (U : Set 𝒮₂) : toSupHom (mkHom s hs) (CoverQuotient.mk U) =
      CoverQuotient.mk (relPreimage s U) := rfl

@[simp] theorem toSupHom_id (𝒮 : BasicCover.{u}) :
    toSupHom (𝟙 𝒮 : 𝒮 ⟶ 𝒮) = sSupHom.id (CoverQuotient 𝒮) := by
  ext x; obtain ⟨U, rfl⟩ := CoverQuotient.exists_rep x
  change CoverQuotient.mk (relPreimage (relId 𝒮) U) = CoverQuotient.mk U; rw [relPreimage_relId]

@[simp] theorem toSupHom_comp (f : 𝒮₁ ⟶ 𝒮₂) (g : 𝒮₂ ⟶ 𝒮₃) :
    toSupHom (f ≫ g) = (toSupHom f).comp (toSupHom g) := by
  induction f using homInductionOn with | _ s hs =>
  induction g using homInductionOn with | _ t ht =>
  ext x; obtain ⟨U, rfl⟩ := CoverQuotient.exists_rep x
  rw [comp_mkHom, toSupHom_mkHom_apply_mk, sSupHom.comp_apply,
    toSupHom_mkHom_apply_mk, toSupHom_mkHom_apply_mk, relPreimage_relComp]

/-- Canonical relation `𝒮₁ → 𝒮₂ → Prop` representing a `sSupHom` between quotient suplattices. -/
def supHomRel (φ : sSupHom (CoverQuotient 𝒮₂) (CoverQuotient 𝒮₁)) : 𝒮₁ → 𝒮₂ → Prop :=
  fun a b ↦ CoverQuotient.mkSingleton a ≤ φ (CoverQuotient.mkSingleton b)

theorem mk_relPreimage_supHomRel_singleton
    (φ : sSupHom (CoverQuotient 𝒮₂) (CoverQuotient 𝒮₁)) (b : 𝒮₂) :
    CoverQuotient.mk (relPreimage (supHomRel φ) {b}) = φ (CoverQuotient.mkSingleton b) := by
  obtain ⟨W, hW⟩ := CoverQuotient.exists_rep (φ (CoverQuotient.mkSingleton b))
  rw [← hW]; refine CoverQuotient.mk_eq_mk_iff.mpr ⟨fun _ ⟨_, hb', hab'⟩ ↦
    CoverQuotient.mkSingleton_le_mk_iff.mp (hW ▸ Set.mem_singleton_iff.mp hb' ▸ hab'),
    fun w hwW ↦ 𝒮₁.mem ⟨b, Set.mem_singleton b, ?_⟩⟩
  change CoverQuotient.mkSingleton w ≤ φ (CoverQuotient.mkSingleton b)
  rw [← hW]; exact CoverQuotient.mkSingleton_le_mk_iff.mpr (𝒮₁.mem hwW)

theorem mk_relPreimage_supHomRel
    (φ : sSupHom (CoverQuotient 𝒮₂) (CoverQuotient 𝒮₁)) (U : Set 𝒮₂) :
    CoverQuotient.mk (relPreimage (supHomRel φ) U) = φ (CoverQuotient.mk U) := by
  have hrel : relPreimage (supHomRel φ) U =
      ⋃ b : 𝒮₂, ⋃ (_ : b ∈ U), relPreimage (supHomRel φ) {b} := by ext a; simp
  rw [hrel]; simp_rw [← CoverQuotient.iSup_mk, mk_relPreimage_supHomRel_singleton, ← map_iSup₂,
    ← CoverQuotient.mk_eq_iSup_mkSingleton U]

/-- `supHomRel φ` respects covers for every `sSupHom` `φ`. -/
theorem respectsCovers_supHomRel (φ : sSupHom (CoverQuotient 𝒮₂) (CoverQuotient 𝒮₁)) :
    RespectsCovers 𝒮₁ 𝒮₂ (supHomRel φ) := fun U V hUV ↦ by
  rw [← CoverQuotient.mk_le_mk_iff, mk_relPreimage_supHomRel, mk_relPreimage_supHomRel]
  exact OrderHomClass.mono φ (CoverQuotient.mk_le_mk_iff.mpr hUV)

/-- Convert a `sSupHom (CoverQuotient 𝒮₂) (CoverQuotient 𝒮₁)` into a `BCov` morphism. -/
def ofSupHom (φ : sSupHom (CoverQuotient 𝒮₂) (CoverQuotient 𝒮₁)) : 𝒮₁ ⟶ 𝒮₂ :=
  mkHom (supHomRel φ) (respectsCovers_supHomRel φ)

@[simp] theorem toSupHom_ofSupHom (φ : sSupHom (CoverQuotient 𝒮₂) (CoverQuotient 𝒮₁)) :
    toSupHom (ofSupHom φ) = φ := by
  ext x; obtain ⟨U, rfl⟩ := CoverQuotient.exists_rep x; exact mk_relPreimage_supHomRel φ U

@[simp] theorem ofSupHom_toSupHom (f : 𝒮₁ ⟶ 𝒮₂) : ofSupHom (toSupHom f) = f := by
  induction f using homInductionOn with | _ s hs =>
  refine (hom_eq_iff (respectsCovers_supHomRel (toSupHom (mkHom s hs))) hs).mpr fun W ↦ ?_
  rw [← CoverQuotient.mk_eq_mk_iff, mk_relPreimage_supHomRel, toSupHom_mkHom_apply_mk]

theorem toSupHom_injective : Function.Injective (toSupHom (𝒮₁ := 𝒮₁) (𝒮₂ := 𝒮₂)) :=
  fun f g h ↦ by rw [← ofSupHom_toSupHom f, ← ofSupHom_toSupHom g, h]

@[simp] theorem ofSupHom_id (𝒮 : BasicCover.{u}) :
    ofSupHom (sSupHom.id (CoverQuotient 𝒮)) = 𝟙 𝒮 :=
  toSupHom_injective (by rw [toSupHom_ofSupHom, toSupHom_id])

@[simp] theorem ofSupHom_comp (φ : sSupHom (CoverQuotient 𝒮₂) (CoverQuotient 𝒮₁))
    (ψ : sSupHom (CoverQuotient 𝒮₃) (CoverQuotient 𝒮₂)) :
    ofSupHom (φ.comp ψ) = ofSupHom φ ≫ ofSupHom ψ := toSupHom_injective (by
  rw [toSupHom_ofSupHom, toSupHom_comp, toSupHom_ofSupHom, toSupHom_ofSupHom])

/-- Bijection `(𝒮₁ ⟶ 𝒮₂) ≃ sSupHom (CoverQuotient 𝒮₂) (CoverQuotient 𝒮₁)`. -/
def homEquivSupHom (𝒮₁ 𝒮₂ : BasicCover.{u}) :
    (𝒮₁ ⟶ 𝒮₂) ≃ sSupHom (CoverQuotient 𝒮₂) (CoverQuotient 𝒮₁) :=
  ⟨toSupHom, ofSupHom, ofSupHom_toSupHom, toSupHom_ofSupHom⟩

@[simp] theorem homEquivSupHom_apply (f : 𝒮₁ ⟶ 𝒮₂) : homEquivSupHom 𝒮₁ 𝒮₂ f = toSupHom f := rfl

@[simp] theorem homEquivSupHom_symm_apply (φ : sSupHom (CoverQuotient 𝒮₂) (CoverQuotient 𝒮₁)) :
    (homEquivSupHom 𝒮₁ 𝒮₂).symm φ = ofSupHom φ := rfl

/-- Lift an order isomorphism `CoverQuotient 𝒮₂ ≃o CoverQuotient 𝒮₁` to `𝒮₁ ≅ 𝒮₂` in `BCov`. -/
def isoOfCoverQuotientOrderIso (e : CoverQuotient 𝒮₂ ≃o CoverQuotient 𝒮₁) : 𝒮₁ ≅ 𝒮₂ where
  hom := ofSupHom ⟨e, map_sSup e⟩; inv := ofSupHom ⟨e.symm, map_sSup e.symm⟩
  hom_inv_id := toSupHom_injective <| by
    rw [toSupHom_comp, toSupHom_ofSupHom, toSupHom_ofSupHom, toSupHom_id]
    ext x; exact e.apply_symm_apply x
  inv_hom_id := toSupHom_injective <| by
    rw [toSupHom_comp, toSupHom_ofSupHom, toSupHom_ofSupHom, toSupHom_id]
    ext x; exact e.symm_apply_apply x

@[simp] theorem toSupHom_isoOfCoverQuotientOrderIso_hom
    (e : CoverQuotient 𝒮₂ ≃o CoverQuotient 𝒮₁) (x : CoverQuotient 𝒮₂) :
    toSupHom (isoOfCoverQuotientOrderIso e).hom x = e x :=
  DFunLike.congr_fun (toSupHom_ofSupHom ⟨e, map_sSup e⟩) x

@[simp] theorem toSupHom_isoOfCoverQuotientOrderIso_inv
    (e : CoverQuotient 𝒮₂ ≃o CoverQuotient 𝒮₁) (x : CoverQuotient 𝒮₁) :
    toSupHom (isoOfCoverQuotientOrderIso e).inv x = e.symm x :=
  DFunLike.congr_fun (toSupHom_ofSupHom ⟨e.symm, map_sSup e.symm⟩) x

/-- Contravariant functor `BCov ⥤ SupLatᵒᵖ` sending `𝒮` to `op (CoverQuotient 𝒮)`. -/
def toSupLatOp : BCov.{u} ⥤ (SupLat.{u})ᵒᵖ where
  obj 𝒮 := op (SupLat.of (CoverQuotient 𝒮))
  map f := (SupLat.ofHom (toSupHom f)).op
  map_id 𝒮 := Quiver.Hom.unop_inj (SupLat.Hom.ext (toSupHom_id 𝒮))
  map_comp f g := Quiver.Hom.unop_inj (SupLat.Hom.ext (toSupHom_comp f g))

/-- Every basic cover `𝒮` is isomorphic in `BCov` to `BasicCover.ofBase (canonicalBase 𝒮)`. -/
def canonicalBaseIso (𝒮 : BasicCover.{u}) :
    𝒮 ≅ BasicCover.ofBase (CoverQuotient.canonicalBase 𝒮) :=
  isoOfCoverQuotientOrderIso
    (baseCoverQuotientOrderIso (CoverQuotient.isSuplatticeBase_canonicalBase 𝒮))

/-- Any suplattice base `B` of `L` yields `BasicCover.ofBase B ≅ BasicCover.ofBase Set.univ`. -/
def baseIsoOfIsSuplatticeBase {L : Type u} [CompleteLattice L] {B : Set L}
    (hB : IsSuplatticeBase B) : BasicCover.ofBase B ≅ BasicCover.ofBase (Set.univ : Set L) :=
  isoOfCoverQuotientOrderIso
    (completeLatticeCoverQuotientOrderIso.trans (baseCoverQuotientOrderIso hB).symm)
end BCov

/-- Quasi-inverse functor `SupLatᵒᵖ ⥤ BCov` sending `op L` to `BasicCover.ofBase Set.univ`. -/
def SupLat.opToBCov : (SupLat.{u})ᵒᵖ ⥤ BCov.{u} where
  obj L := BasicCover.ofBase (Set.univ : Set L.unop)
  map {L₁ L₂} f := BCov.ofSupHom <|
    (⟨(completeLatticeCoverQuotientOrderIso (L := L₁.unop)).symm, map_sSup _⟩ :
      sSupHom L₁.unop _).comp
      (f.unop.hom.comp ⟨completeLatticeCoverQuotientOrderIso (L := L₂.unop), map_sSup _⟩)
  map_id L := BCov.toSupHom_injective <| by
    rw [BCov.toSupHom_ofSupHom, BCov.toSupHom_id]
    ext x; exact (completeLatticeCoverQuotientOrderIso (L := L.unop)).symm_apply_apply x
  map_comp {L₁ L₂ _} f _ := BCov.toSupHom_injective <| by
    rw [BCov.toSupHom_ofSupHom, BCov.toSupHom_comp, BCov.toSupHom_ofSupHom, BCov.toSupHom_ofSupHom]
    ext x; exact congrArg ((completeLatticeCoverQuotientOrderIso (L := L₁.unop)).symm ∘ f.unop.hom)
      ((completeLatticeCoverQuotientOrderIso (L := L₂.unop)).apply_symm_apply _).symm

@[simp] theorem toSupHom_opToBCov_map {L₁ L₂ : (SupLat.{u})ᵒᵖ} (f : L₁ ⟶ L₂)
    (x : CoverQuotient (SupLat.opToBCov.obj L₂)) :
    BCov.toSupHom (SupLat.opToBCov.map f) x =
      (completeLatticeCoverQuotientOrderIso (L := L₁.unop)).symm
        (f.unop.hom (completeLatticeCoverQuotientOrderIso x)) :=
  DFunLike.congr_fun (BCov.toSupHom_ofSupHom _) x

/-- Duality (categorical equivalence) `BCov ≌ SupLatᵒᵖ`. -/
def BCov.equivSupLatOp : BCov.{u} ≌ (SupLat.{u})ᵒᵖ where
  functor := BCov.toSupLatOp; inverse := SupLat.opToBCov
  unitIso := NatIso.ofComponents
    (fun 𝒮 ↦ BCov.isoOfCoverQuotientOrderIso
      (completeLatticeCoverQuotientOrderIso (L := CoverQuotient 𝒮)))
    (fun {𝒮₁ 𝒮₂} f ↦ BCov.toSupHom_injective <| by
      rw [BCov.toSupHom_comp, BCov.toSupHom_comp]; ext x
      let e₁ := completeLatticeCoverQuotientOrderIso (L := CoverQuotient 𝒮₁)
      let e₂ := completeLatticeCoverQuotientOrderIso (L := CoverQuotient 𝒮₂)
      have hL := BCov.toSupHom_isoOfCoverQuotientOrderIso_hom e₂ x
      have hR := BCov.toSupHom_isoOfCoverQuotientOrderIso_hom e₁
        (BCov.toSupHom (SupLat.opToBCov.map (BCov.toSupLatOp.map f)) x)
      exact (congrArg (BCov.toSupHom f) hL).trans <| (e₁.apply_symm_apply _).symm.trans <|
        (congrArg e₁ (toSupHom_opToBCov_map (BCov.toSupLatOp.map f) x).symm).trans hR.symm)
  counitIso := NatIso.ofComponents
    (fun L ↦ (SupLat.Iso.mk (completeLatticeCoverQuotientOrderIso (L := L.unop))).symm.op)
    (fun {L₁ L₂} f ↦ Quiver.Hom.unop_inj <| SupLat.ext fun x ↦ by
      change (BCov.toSupHom (SupLat.opToBCov.map f)) (completeLatticeCoverQuotientOrderIso.symm x) =
        completeLatticeCoverQuotientOrderIso.symm (f.unop.hom x)
      exact (toSupHom_opToBCov_map f _).trans (congrArg
        ((completeLatticeCoverQuotientOrderIso (L := L₁.unop)).symm ∘ f.unop.hom)
        ((completeLatticeCoverQuotientOrderIso (L := L₂.unop)).apply_symm_apply x)))
  functor_unitIso_comp 𝒮 := Quiver.Hom.unop_inj <| SupLat.ext fun x ↦ by
    let e := completeLatticeCoverQuotientOrderIso (L := CoverQuotient 𝒮)
    change BCov.toSupHom (BCov.isoOfCoverQuotientOrderIso e).hom (e.symm x) = x
    exact (BCov.toSupHom_isoOfCoverQuotientOrderIso_hom e (e.symm x)).trans (e.apply_symm_apply x)

end MorphismsAndCategories

/-! ### Part 5: Positive and negative witnesses on nontrivial carriers -/

section Witnesses

/-- Positive witness: `memCover` on the nontrivial type `Fin 2` is a basic cover. -/
theorem isBasicCover_memCover_finTwo : IsBasicCover (memCover (S := Fin 2)) :=
  isBasicCover_memCover (Fin 2)

/-- Negative basic-cover witness on `Fin 2`: satisfies reflexivity, fails transitivity. -/
theorem exists_refl_not_isBasicCover_finTwo :
    ∃ cov : Fin 2 → Set (Fin 2) → Prop, (∀ a U, a ∈ U → cov a U) ∧ ¬ IsBasicCover cov := by
  let cov : Fin 2 → Set (Fin 2) → Prop := fun a U ↦ a ∈ U ∨ (a = 0 ∧ U = {1}) ∨ (a = 1 ∧ U = ∅)
  refine ⟨cov, fun _ _ ha ↦ Or.inl ha, fun h ↦ ?_⟩
  rcases h.trans (Or.inr (Or.inl ⟨rfl, rfl⟩) : cov 0 {1})
      (fun _ hu ↦ Or.inr (Or.inr ⟨Set.mem_singleton_iff.mp hu, rfl⟩)) with hm | ⟨_, he⟩ | ⟨h01, _⟩
  · exact hm
  · exact (Set.singleton_nonempty (1 : Fin 2)).ne_empty he.symm
  · exact Fin.zero_ne_one h01

/-- Negative basic-cover witness on `Fin 2`: satisfies transitivity, fails reflexivity. -/
theorem exists_trans_not_isBasicCover_finTwo :
    ∃ cov : Fin 2 → Set (Fin 2) → Prop,
      (∀ a U V, cov a U → (∀ u ∈ U, cov u V) → cov a V) ∧ ¬ IsBasicCover cov :=
  ⟨fun _ _ ↦ False, fun _ _ _ h _ ↦ False.elim h,
    fun h ↦ h.mem (a := (0 : Fin 2)) (U := {0}) (Set.mem_singleton 0)⟩

/-- Positive witness: `{{0}, {1}}` is a proper suplattice base of `Set (Fin 2)`. -/
theorem exists_isSuplatticeBase_proper_setFinTwo :
    ∃ B : Set (Set (Fin 2)), B ≠ Set.univ ∧ IsSuplatticeBase B := by
  refine ⟨{{0}, {1}}, fun h ↦ ?_, fun p ↦ le_antisymm (sSup_le fun _ ha ↦ ha.2) fun x hxp ↦ ?_⟩
  · rcases (h ▸ Set.mem_univ (∅ : Set (Fin 2)) : ∅ ∈ ({{0}, {1}} : Set (Set (Fin 2)))) with h0 | h1
    · exact (Set.singleton_nonempty (0 : Fin 2)).ne_empty h0.symm
    · exact (Set.singleton_nonempty (1 : Fin 2)).ne_empty h1.symm
  · refine Set.mem_sUnion.mpr ⟨{x}, ⟨?_, Set.singleton_subset_iff.mpr hxp⟩, Set.mem_singleton x⟩
    match x with | ⟨0, _⟩ => exact Or.inl rfl | ⟨1, _⟩ => exact Or.inr rfl

/-- Negative witness: `{{0}}` is not a suplattice base of `Set (Fin 2)`. -/
theorem exists_not_isSuplatticeBase_setFinTwo :
    ∃ B : Set (Set (Fin 2)), B.Nonempty ∧ ¬ IsSuplatticeBase B := by
  refine ⟨{{0}}, ⟨{0}, rfl⟩, fun h ↦ ?_⟩
  have h1 : (1 : Fin 2) ∈ sSup {a ∈ ({{0}} : Set (Set (Fin 2))) | a ≤ {1}} := by
    rw [h {1}]; exact Set.mem_singleton 1
  exact Fin.zero_ne_one (Set.mem_singleton_iff.mp ((sSup_le fun _ ha ↦ by
    rw [Set.mem_singleton_iff.mp ha.1] : sSup _ ⊆ ({0} : Set (Fin 2))) h1)).symm

/-- Negative `RespectsCovers` witness on `Fin 2`: `relId (Fin 2)` fails to respect covers from
the discrete cover to the chaotic (`U.Nonempty`) cover. -/
theorem exists_not_respectsCovers_finTwo :
    ∃ (𝒮₁ 𝒮₂ : BasicCover.{0}) (s : 𝒮₁ → 𝒮₂ → Prop), ¬ RespectsCovers 𝒮₁ 𝒮₂ s := by
  let cov₂ : Fin 2 → Set (Fin 2) → Prop := fun _ U ↦ U.Nonempty
  have hcov : IsBasicCover cov₂ := ⟨fun a _ ha ↦ ⟨a, ha⟩, fun _ _ _ ⟨u, hu⟩ hUV ↦ hUV u hu⟩
  refine ⟨BasicCover.discrete (Fin 2), BasicCover.of cov₂ hcov, relId (Fin 2), fun h ↦ ?_⟩
  have hsub : SubsetCovers (BasicCover.of cov₂ hcov).cov ({(0 : Fin 2)} : Set (Fin 2))
      ({(1 : Fin 2)} : Set (Fin 2)) := fun _ _ ↦ ⟨(1 : Fin 2), rfl⟩
  rcases h ({(0 : Fin 2)} : Set (Fin 2)) ({(1 : Fin 2)} : Set (Fin 2)) hsub
      (0 : Fin 2) ⟨(0 : Fin 2), Set.mem_singleton (0 : Fin 2), rfl⟩ with ⟨_, hw, h0w⟩
  exact Fin.zero_ne_one (h0w.trans (Set.mem_singleton_iff.mp hw))

/-- Separating witness on `Fin 2` (single-valued, non-total): `relUniversalPreimage` is right
adjoint to `relImage`, whereas `relPreimage` differs on `∅` and fails to be a right adjoint. -/
theorem exists_singleValued_not_total_rel_finTwo :
    ∃ s : Fin 2 → Fin 2 → Prop, IsSingleValuedRel s ∧ ¬ IsTotalRel s ∧
      relUniversalPreimage s ∅ ≠ relPreimage s ∅ ∧
      GaloisConnection (relImage s) (relUniversalPreimage s) ∧
      ¬ GaloisConnection (relImage s) (relPreimage s) := by
  let s : Fin 2 → Fin 2 → Prop := fun a b ↦ a = 0 ∧ b = 0
  have hnt : ¬ IsTotalRel s := fun ht ↦ by
    rcases ht 1 with ⟨_, h10, _⟩; exact Fin.zero_ne_one h10.symm
  refine ⟨s, fun _ _ _ h₁ h₂ ↦ h₁.2.trans h₂.2.symm, hnt, fun heq ↦ ?_,
    galoisConnection_relImage_relUniversalPreimage s, fun h ↦
      hnt ((galoisConnection_relImage_relPreimage_iff s).mp h).1⟩
  rw [relPreimage_empty, relUniversalPreimage_empty_iff] at heq; exact hnt heq

/-- Separating witness on `Fin 2` (total, multi-valued): `relUniversalPreimage` is right adjoint
to `relImage`, whereas `relPreimage` differs on `{0}` and fails to be a right adjoint. -/
theorem exists_total_not_singleValued_rel_finTwo :
    ∃ s : Fin 2 → Fin 2 → Prop, IsTotalRel s ∧ ¬ IsSingleValuedRel s ∧
      relUniversalPreimage s {0} ≠ relPreimage s {0} ∧
      GaloisConnection (relImage s) (relUniversalPreimage s) ∧
      ¬ GaloisConnection (relImage s) (relPreimage s) := by
  let s : Fin 2 → Fin 2 → Prop := fun _ _ ↦ True
  have hnsv : ¬ IsSingleValuedRel s := fun hsv ↦ Fin.zero_ne_one (hsv 0 0 1 trivial trivial)
  refine ⟨s, fun _ ↦ ⟨0, trivial⟩, hnsv, fun heq ↦ ?_,
    galoisConnection_relImage_relUniversalPreimage s, fun h ↦
      hnsv ((galoisConnection_relImage_relPreimage_iff s).mp h).2⟩
  have h0 : (0 : Fin 2) ∈ relPreimage s {0} := ⟨0, rfl, trivial⟩
  rw [← heq] at h0; exact Fin.zero_ne_one (Set.mem_singleton_iff.mp (h0 1 trivial)).symm

end Witnesses

end FormalTopology
