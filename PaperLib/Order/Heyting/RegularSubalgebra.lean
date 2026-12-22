module

public import Mathlib.Order.BooleanSubalgebra
public import Mathlib.Order.Heyting.Hom
public import Mathlib.Order.Heyting.Regular

/-!
# Heyting Subalgebras, Regular Functoriality, and Regular Generation

Bundled Heyting subalgebras (`HeytingSubalgebra`, extending Mathlib's `Sublattice`), their complete
lattice structure, canonical bridges (`HeytingSubalgebra.toSublattice`, `HeytingSubalgebra.copy`,
`HeytingSubalgebra.inclusion`, `BooleanSubalgebra.toHeytingSubalgebra`), Galois insertion of
subalgebra closure (`HeytingSubalgebra.closure`), image/preimage functoriality along Heyting
homomorphisms, covariant Boolean functoriality of regular elements (`Heyting.Regular.map`), and
regularly generated Heyting algebras (`Heyting.IsRegularlyGenerated`).

## Main declarations

- `IsHeytingSubalgebra`, `HeytingSubalgebra`: predicate and `SetLike` bundled Heyting subalgebras
  extending `Sublattice`, inheriting `HeytingAlgebra` with injective inclusions
  `HeytingSubalgebra.subtype` and `HeytingSubalgebra.inclusion`, `HeytingSubalgebra.copy`, and the
  forgetful embedding `BooleanSubalgebra.toHeytingSubalgebra`.
- `HeytingSubalgebra.closure`, `HeytingSubalgebra.gi`, `HeytingSubalgebra.closure_induction`:
  generated Heyting subalgebra, Galois insertion into `Set A`, and structural induction.
- `HeytingSubalgebra.comap`, `HeytingSubalgebra.map`, `HeytingHom.range`,
  `HeytingHom.rangeRestrict`: preimage, direct image, `HeytingSubalgebra.gc_map_comap`,
  `HeytingSubalgebra.map_closure`, and range corestriction.
- `Heyting.isRegular_iff_exists_compl`, `HeytingHomClass.map_compl_compl`,
  `Heyting.IsRegular.map`, `Heyting.Regular.map`: characterization and covariant Boolean
  functoriality of Heyting-regular elements under `HeytingHom`.
- `HeytingSubalgebra.regularClosure`, `Heyting.IsRegularlyGenerated`: regular closure and regular
  generation, quotient/isomorphism preservation, `Heyting.isRegularlyGenerated_regularClosure`, and
  `[Nontrivial]` witnesses on `Bool` and `Fin 3`.
-/

@[expose] public section

section HeytingSubalgebras

variable {A B C : Type*} [HeytingAlgebra A] [HeytingAlgebra B] [HeytingAlgebra C]

/-- A subset `s` of a Heyting algebra `A` is a Heyting subalgebra carrier if it contains `⊤` and
`⊥` and is closed under binary joins `⊔`, binary meets `⊓`, and Heyting implication `⇨`. -/
def IsHeytingSubalgebra (s : Set A) : Prop :=
  ⊤ ∈ s ∧ ⊥ ∈ s ∧ (∀ ⦃a b : A⦄, a ∈ s → b ∈ s → a ⊔ b ∈ s) ∧
    (∀ ⦃a b : A⦄, a ∈ s → b ∈ s → a ⊓ b ∈ s) ∧
    (∀ ⦃a b : A⦄, a ∈ s → b ∈ s → a ⇨ b ∈ s)

/-- Unfolding equation for `IsHeytingSubalgebra`. -/
theorem isHeytingSubalgebra_def (s : Set A) :
    IsHeytingSubalgebra s =
      (⊤ ∈ s ∧ ⊥ ∈ s ∧ (∀ ⦃a b : A⦄, a ∈ s → b ∈ s → a ⊔ b ∈ s) ∧
        (∀ ⦃a b : A⦄, a ∈ s → b ∈ s → a ⊓ b ∈ s) ∧
        (∀ ⦃a b : A⦄, a ∈ s → b ∈ s → a ⇨ b ∈ s)) := rfl

@[simp, grind =] lemma isHeytingSubalgebra_iff {s : Set A} :
    IsHeytingSubalgebra s ↔
      ⊤ ∈ s ∧ ⊥ ∈ s ∧ (∀ ⦃a b : A⦄, a ∈ s → b ∈ s → a ⊔ b ∈ s) ∧
        (∀ ⦃a b : A⦄, a ∈ s → b ∈ s → a ⊓ b ∈ s) ∧
        (∀ ⦃a b : A⦄, a ∈ s → b ∈ s → a ⇨ b ∈ s) := Iff.rfl

/-- Every Heyting subalgebra carrier contains `⊤`. -/
lemma IsHeytingSubalgebra.top_mem {s : Set A} (hs : IsHeytingSubalgebra s) : ⊤ ∈ s := hs.1

/-- Every Heyting subalgebra carrier contains `⊥`. -/
lemma IsHeytingSubalgebra.bot_mem {s : Set A} (hs : IsHeytingSubalgebra s) : ⊥ ∈ s := hs.2.1

/-- Every Heyting subalgebra carrier is closed under binary joins `⊔`. -/
lemma IsHeytingSubalgebra.sup_mem {s : Set A} (hs : IsHeytingSubalgebra s) {a b : A}
    (ha : a ∈ s) (hb : b ∈ s) : a ⊔ b ∈ s := hs.2.2.1 ha hb

/-- Every Heyting subalgebra carrier is closed under binary meets `⊓`. -/
lemma IsHeytingSubalgebra.inf_mem {s : Set A} (hs : IsHeytingSubalgebra s) {a b : A}
    (ha : a ∈ s) (hb : b ∈ s) : a ⊓ b ∈ s := hs.2.2.2.1 ha hb

/-- Every Heyting subalgebra carrier is closed under Heyting implication `⇨`. -/
lemma IsHeytingSubalgebra.himp_mem {s : Set A} (hs : IsHeytingSubalgebra s) {a b : A}
    (ha : a ∈ s) (hb : b ∈ s) : a ⇨ b ∈ s := hs.2.2.2.2 ha hb

/-- Every Heyting subalgebra carrier is closed under Heyting pseudocomplements `·ᶜ`. -/
lemma IsHeytingSubalgebra.compl_mem {s : Set A} (hs : IsHeytingSubalgebra s) {a : A}
    (ha : a ∈ s) : aᶜ ∈ s := himp_bot a ▸ hs.himp_mem ha hs.bot_mem

/-- The entire Heyting algebra `Set.univ` is a Heyting subalgebra carrier. -/
lemma isHeytingSubalgebra_univ : IsHeytingSubalgebra (Set.univ : Set A) :=
  ⟨trivial, trivial, fun _ _ _ _ ↦ trivial, fun _ _ _ _ ↦ trivial, fun _ _ _ _ ↦ trivial⟩

/-- The two-element subset `{⊥, ⊤}` is a Heyting subalgebra carrier. -/
lemma isHeytingSubalgebra_pair_bot_top : IsHeytingSubalgebra ({⊥, ⊤} : Set A) := by
  refine ⟨Or.inr rfl, Or.inl rfl, ?_, ?_, ?_⟩ <;> (rintro _ _ (rfl | rfl) (rfl | rfl) <;> simp)

/-- Non-vacuity witness: in the nontrivial 3-element chain Heyting algebra `Fin 3`, the proper
nonempty subset `{0, 2}` satisfies `IsHeytingSubalgebra`. -/
theorem isHeytingSubalgebra_pair_zero_two_fin_three :
    IsHeytingSubalgebra ({0, 2} : Set (Fin 3)) := isHeytingSubalgebra_pair_bot_top

/-- Non-tautology witness: in `Fin 3`, the proper nonempty subset `{0, 1}` contains `⊥` and is
closed under `⊔` and `⊓`, yet fails `(0 : Fin 3) ⇨ 0 = 2 ∉ {0, 1}`. -/
theorem not_isHeytingSubalgebra_pair_zero_one_fin_three :
    ¬ IsHeytingSubalgebra ({0, 1} : Set (Fin 3)) := fun h ↦ by
  rcases Set.mem_insert_iff.mp (h.himp_mem (Or.inl rfl) (Or.inl rfl)) with h0 | h1
  · exact absurd h0 (by decide)
  · exact absurd (Set.mem_singleton_iff.mp h1) (by decide)

variable (A) in
/-- A bundled Heyting subalgebra of a Heyting algebra `A`, extending `Sublattice A` with closure
under `⊥` and Heyting implication `⇨` (from which `⊤ = ⊥ ⇨ ⊥` and `aᶜ = a ⇨ ⊥` follow). -/
structure HeytingSubalgebra extends Sublattice A where
  /-- The carrier of a Heyting subalgebra contains `⊥`. -/
  bot_mem' : (⊥ : A) ∈ carrier
  /-- The carrier of a Heyting subalgebra is closed under Heyting implication `⇨`. -/
  himp_mem' : ∀ ⦃a b : A⦄, a ∈ carrier → b ∈ carrier → a ⇨ b ∈ carrier

namespace HeytingSubalgebra

/-- Construct a `HeytingSubalgebra A` from a carrier set and an `IsHeytingSubalgebra` proof. -/
def ofSet (s : Set A) (hs : IsHeytingSubalgebra s) : HeytingSubalgebra A where
  carrier := s
  supClosed' _ ha _ hb := hs.sup_mem ha hb
  infClosed' _ ha _ hb := hs.inf_mem ha hb
  bot_mem' := hs.bot_mem
  himp_mem' _ _ ha hb := hs.himp_mem ha hb

/-- `SetLike` instance on `HeytingSubalgebra A`. -/
instance instSetLike : SetLike (HeytingSubalgebra A) A where
  coe S := S.carrier
  coe_injective S T h := by cases S; cases T; congr; exact SetLike.coe_injective h

/-- Partial order on `HeytingSubalgebra A` by set inclusion. -/
instance instPartialOrder : PartialOrder (HeytingSubalgebra A) := .ofSetLike (HeytingSubalgebra A)

@[ext] lemma ext {S T : HeytingSubalgebra A} (h : ∀ a, a ∈ S ↔ a ∈ T) : S = T :=
  SetLike.ext h

/-- Two Heyting subalgebras are equal if and only if their carrier sets coincide. -/
lemma coe_inj {S T : HeytingSubalgebra A} : (S : Set A) = T ↔ S = T := SetLike.coe_set_eq

@[simp, norm_cast] lemma coe_ofSet (s : Set A) (hs : IsHeytingSubalgebra s) :
    (ofSet s hs : Set A) = s := rfl

@[simp] lemma mem_ofSet {s : Set A} (hs : IsHeytingSubalgebra s) {a : A} :
    a ∈ ofSet s hs ↔ a ∈ s := Iff.rfl

@[simp] lemma coe_toSublattice (S : HeytingSubalgebra A) :
    (S.toSublattice : Set A) = S := rfl

@[simp] lemma mem_toSublattice {S : HeytingSubalgebra A} {a : A} :
    a ∈ S.toSublattice ↔ a ∈ S := Iff.rfl

/-- The forgetful map `HeytingSubalgebra.toSublattice` is injective. -/
theorem toSublattice_injective :
    Function.Injective (toSublattice : HeytingSubalgebra A → Sublattice A) :=
  fun _ _ h ↦ coe_inj.mp (congrArg ((↑) : Sublattice A → Set A) h)

/-- Copy of a Heyting subalgebra with a new `carrier` equal to the old one. Useful to fix
definitional equalities. -/
def copy (S : HeytingSubalgebra A) (s : Set A) (hs : s = S) : HeytingSubalgebra A where
  toSublattice := S.toSublattice.copy s hs
  bot_mem' := hs.symm ▸ S.bot_mem'
  himp_mem' := hs.symm ▸ S.himp_mem'

/-- Unfolding equation for `HeytingSubalgebra.copy`. -/
lemma copy_def (S : HeytingSubalgebra A) (s : Set A) (hs : s = S) :
    S.copy s hs = ⟨S.toSublattice.copy s hs, hs.symm ▸ S.bot_mem', hs.symm ▸ S.himp_mem'⟩ := rfl

@[simp, norm_cast] lemma coe_copy (S : HeytingSubalgebra A) (s : Set A) (hs : s = S) :
    (S.copy s hs : Set A) = s := rfl

@[simp] lemma mem_copy {S : HeytingSubalgebra A} {s : Set A} {hs : s = S} {a : A} :
    a ∈ S.copy s hs ↔ a ∈ s := Iff.rfl

/-- Copying a Heyting subalgebra onto an equal carrier recovers the original subalgebra. -/
theorem copy_eq (S : HeytingSubalgebra A) (s : Set A) (hs : s = S) : S.copy s hs = S :=
  coe_inj.mp hs

@[simp] lemma bot_mem (S : HeytingSubalgebra A) : (⊥ : A) ∈ S := S.bot_mem'

/-- Every bundled Heyting subalgebra is closed under Heyting implication `⇨`. -/
lemma himp_mem {S : HeytingSubalgebra A} {a b : A} (ha : a ∈ S) (hb : b ∈ S) : a ⇨ b ∈ S :=
  S.himp_mem' ha hb

@[simp] lemma top_mem (S : HeytingSubalgebra A) : (⊤ : A) ∈ S :=
  himp_self (a := (⊥ : A)) ▸ S.himp_mem S.bot_mem S.bot_mem

/-- Every bundled Heyting subalgebra is closed under binary joins `⊔`. -/
lemma sup_mem {S : HeytingSubalgebra A} {a b : A} (ha : a ∈ S) (hb : b ∈ S) : a ⊔ b ∈ S :=
  S.supClosed' ha hb

/-- Every bundled Heyting subalgebra is closed under binary meets `⊓`. -/
lemma inf_mem {S : HeytingSubalgebra A} {a b : A} (ha : a ∈ S) (hb : b ∈ S) : a ⊓ b ∈ S :=
  S.infClosed' ha hb

/-- Every bundled Heyting subalgebra is closed under Heyting pseudocomplements `·ᶜ`. -/
lemma compl_mem {S : HeytingSubalgebra A} {a : A} (ha : a ∈ S) : aᶜ ∈ S :=
  himp_bot a ▸ S.himp_mem ha S.bot_mem

/-- Every bundled `HeytingSubalgebra A` satisfies `IsHeytingSubalgebra`. -/
lemma isHeytingSubalgebra (S : HeytingSubalgebra A) : IsHeytingSubalgebra (S : Set A) :=
  ⟨S.top_mem, S.bot_mem, fun _ _ ha hb ↦ S.sup_mem ha hb,
    fun _ _ ha hb ↦ S.inf_mem ha hb, S.himp_mem'⟩

/-- Top element of a Heyting subalgebra. -/
instance instTopCoe (S : HeytingSubalgebra A) : Top S where top := ⟨⊤, S.top_mem⟩

/-- Bottom element of a Heyting subalgebra. -/
instance instBotCoe (S : HeytingSubalgebra A) : Bot S where bot := ⟨⊥, S.bot_mem⟩

/-- Binary join on a Heyting subalgebra. -/
instance instSupCoe (S : HeytingSubalgebra A) : Max S where
  max a b := ⟨a ⊔ b, S.sup_mem a.property b.property⟩

/-- Binary meet on a Heyting subalgebra. -/
instance instInfCoe (S : HeytingSubalgebra A) : Min S where
  min a b := ⟨a ⊓ b, S.inf_mem a.property b.property⟩

/-- Heyting implication on a Heyting subalgebra. -/
instance instHImpCoe (S : HeytingSubalgebra A) : HImp S where
  himp a b := ⟨a ⇨ b, S.himp_mem a.property b.property⟩

/-- Pseudocomplement on a Heyting subalgebra. -/
instance instComplCoe (S : HeytingSubalgebra A) : Compl S where
  compl a := ⟨aᶜ, S.compl_mem a.property⟩

@[simp, norm_cast] lemma val_top (S : HeytingSubalgebra A) : ((⊤ : S) : A) = ⊤ := rfl

@[simp, norm_cast] lemma val_bot (S : HeytingSubalgebra A) : ((⊥ : S) : A) = ⊥ := rfl

@[simp, norm_cast] lemma val_sup {S : HeytingSubalgebra A} (a b : S) :
    ((a ⊔ b : S) : A) = (a : A) ⊔ b := rfl

@[simp, norm_cast] lemma val_inf {S : HeytingSubalgebra A} (a b : S) :
    ((a ⊓ b : S) : A) = (a : A) ⊓ b := rfl

@[simp, norm_cast] lemma val_himp {S : HeytingSubalgebra A} (a b : S) :
    ((a ⇨ b : S) : A) = (a : A) ⇨ b := rfl

@[simp, norm_cast] lemma val_compl {S : HeytingSubalgebra A} (a : S) :
    ((aᶜ : S) : A) = (a : A)ᶜ := rfl

/-- Partial order on the carrier subtype of a `HeytingSubalgebra A`. -/
instance instPartialOrderCoe (S : HeytingSubalgebra A) : PartialOrder S :=
  PartialOrder.lift _ Subtype.coe_injective

/-- Every `HeytingSubalgebra A` inherits a `HeytingAlgebra` structure from `A`. -/
instance instHeytingAlgebraCoe (S : HeytingSubalgebra A) : HeytingAlgebra S :=
  Subtype.coe_injective.heytingAlgebra _ .rfl .rfl val_sup val_inf (val_top S) (val_bot S)
    val_compl val_himp

/-- Canonical injective subtype inclusion `HeytingHom S A` of a Heyting subalgebra. -/
def subtype (S : HeytingSubalgebra A) : HeytingHom S A where
  toFun := ((↑) : S → A)
  map_sup' _ _ := rfl
  map_inf' _ _ := rfl
  map_bot' := rfl
  map_himp' _ _ := rfl

@[simp, norm_cast] lemma coe_subtype (S : HeytingSubalgebra A) :
    ⇑S.subtype = ((↑) : S → A) := rfl

/-- The canonical inclusion `HeytingSubalgebra.subtype` is injective. -/
theorem subtype_injective (S : HeytingSubalgebra A) :
    Function.Injective S.subtype := Subtype.coe_injective

/-- The inclusion `HeytingHom` from a Heyting subalgebra `S` into a larger Heyting subalgebra
`T`. -/
def inclusion {S T : HeytingSubalgebra A} (h : S ≤ T) : HeytingHom S T where
  toFun := Set.inclusion h
  map_sup' _ _ := rfl
  map_inf' _ _ := rfl
  map_bot' := rfl
  map_himp' _ _ := rfl

/-- Unfolding equation for `HeytingSubalgebra.inclusion`. -/
lemma inclusion_def {S T : HeytingSubalgebra A} (h : S ≤ T) :
    ⇑(inclusion h) = Set.inclusion h := rfl

@[simp, norm_cast] lemma coe_inclusion {S T : HeytingSubalgebra A} (h : S ≤ T) (a : S) :
    (inclusion h a : A) = a := rfl

/-- The inclusion `HeytingSubalgebra.inclusion` between nested Heyting subalgebras is injective. -/
theorem inclusion_injective {S T : HeytingSubalgebra A} (h : S ≤ T) :
    Function.Injective (inclusion h) := Set.inclusion_injective h

@[simp] lemma inclusion_rfl (S : HeytingSubalgebra A) :
    inclusion (le_refl S) = HeytingHom.id S := rfl

@[simp] lemma subtype_comp_inclusion {S T : HeytingSubalgebra A} (h : S ≤ T) :
    T.subtype.comp (inclusion h) = S.subtype := rfl

/-- The largest Heyting subalgebra `⊤` with carrier `Set.univ`. -/
instance instTop : Top (HeytingSubalgebra A) where
  top :=
    { toSublattice := ⊤
      bot_mem' := trivial
      himp_mem' _ _ _ _ := trivial }

/-- The smallest Heyting subalgebra `⊥` with carrier `{⊥, ⊤}`. -/
instance instBot : Bot (HeytingSubalgebra A) where
  bot := ofSet {⊥, ⊤} isHeytingSubalgebra_pair_bot_top

/-- Binary intersection of Heyting subalgebras. -/
instance instInf : Min (HeytingSubalgebra A) where
  min S T :=
    { toSublattice := S.toSublattice ⊓ T.toSublattice
      bot_mem' := ⟨S.bot_mem, T.bot_mem⟩
      himp_mem' _ _ ha hb := ⟨S.himp_mem ha.1 hb.1, T.himp_mem ha.2 hb.2⟩ }

/-- Arbitrary intersection of a set of Heyting subalgebras. -/
instance instInfSet : InfSet (HeytingSubalgebra A) where
  sInf 𝒮 :=
    { carrier := ⋂ S ∈ 𝒮, (S : Set A)
      supClosed' := supClosed_iInter fun S ↦ supClosed_iInter fun _ ↦ S.supClosed'
      infClosed' := infClosed_iInter fun S ↦ infClosed_iInter fun _ ↦ S.infClosed'
      bot_mem' := Set.mem_iInter₂.mpr fun S _ ↦ S.bot_mem
      himp_mem' _ _ ha hb := Set.mem_iInter₂.mpr fun S hS ↦
        S.himp_mem (Set.mem_iInter₂.mp ha S hS) (Set.mem_iInter₂.mp hb S hS) }

/-- Inhabited instance on `HeytingSubalgebra A` via `⊥`. -/
instance instInhabited : Inhabited (HeytingSubalgebra A) := ⟨⊥⟩

@[simp, norm_cast] lemma coe_top : ((⊤ : HeytingSubalgebra A) : Set A) = Set.univ := rfl

@[simp, norm_cast] lemma coe_bot : ((⊥ : HeytingSubalgebra A) : Set A) = {⊥, ⊤} := rfl

@[simp, norm_cast] lemma coe_inf (S T : HeytingSubalgebra A) :
    ((S ⊓ T : HeytingSubalgebra A) : Set A) = (S : Set A) ∩ T := rfl

@[simp, norm_cast] lemma coe_sInf (𝒮 : Set (HeytingSubalgebra A)) :
    ((sInf 𝒮 : HeytingSubalgebra A) : Set A) = ⋂ S ∈ 𝒮, (S : Set A) := rfl

@[simp] lemma mem_top (a : A) : a ∈ (⊤ : HeytingSubalgebra A) := trivial

@[simp] lemma mem_bot {a : A} : a ∈ (⊥ : HeytingSubalgebra A) ↔ a = ⊥ ∨ a = ⊤ := Iff.rfl

@[simp] lemma mem_inf {S T : HeytingSubalgebra A} {a : A} :
    a ∈ S ⊓ T ↔ a ∈ S ∧ a ∈ T := Iff.rfl

@[simp] lemma mem_sInf {𝒮 : Set (HeytingSubalgebra A)} {a : A} :
    a ∈ sInf 𝒮 ↔ ∀ S ∈ 𝒮, a ∈ S := by
  rw [← SetLike.mem_coe, coe_sInf, Set.mem_iInter₂]; rfl

/-- Complete lattice structure on `HeytingSubalgebra A`. -/
instance instCompleteLattice : CompleteLattice (HeytingSubalgebra A) where
  bot := ⊥
  bot_le S _ ha := by rcases ha with rfl | rfl; exacts [S.bot_mem, S.top_mem]
  top := ⊤
  le_top _ _ _ := trivial
  inf := (· ⊓ ·)
  le_inf _ _ _ h₁ h₂ _ ha := ⟨h₁ ha, h₂ ha⟩
  inf_le_left _ _ _ := And.left
  inf_le_right _ _ _ := And.right
  __ := completeLatticeOfInf (HeytingSubalgebra A)
      fun _ ↦ IsGLB.of_image SetLike.coe_subset_coe isGLB_biInf

@[simp] lemma eq_top_iff {S : HeytingSubalgebra A} : S = ⊤ ↔ ∀ a : A, a ∈ S :=
  ⟨fun h a ↦ h ▸ mem_top a, fun h ↦ ext fun a ↦ ⟨fun _ ↦ trivial, fun _ ↦ h a⟩⟩

/-- The least Heyting subalgebra of `A` containing a subset `s : Set A`. -/
def closure (s : Set A) : HeytingSubalgebra A := sInf {S : HeytingSubalgebra A | s ⊆ S}

/-- Unfolding equation for `HeytingSubalgebra.closure`. -/
theorem closure_def (s : Set A) : closure s = sInf {S : HeytingSubalgebra A | s ⊆ S} := rfl

/-- An element belongs to `HeytingSubalgebra.closure s` if and only if it belongs to every
Heyting subalgebra containing `s`. -/
lemma mem_closure {s : Set A} {x : A} :
    x ∈ closure s ↔ ∀ ⦃S : HeytingSubalgebra A⦄, s ⊆ S → x ∈ S := mem_sInf

@[simp] lemma subset_closure (s : Set A) : s ⊆ closure s :=
  fun _ hx ↦ mem_closure.mpr fun _ hS ↦ hS hx

/-- Every generator `x ∈ s` belongs to `HeytingSubalgebra.closure s`. -/
lemma mem_closure_of_mem {s : Set A} {x : A} (hx : x ∈ s) : x ∈ closure s := subset_closure s hx

/-- `HeytingSubalgebra.closure s` is contained in `S` if and only if `s ⊆ S`. -/
@[simp] theorem closure_le {s : Set A} {S : HeytingSubalgebra A} : closure s ≤ S ↔ s ⊆ S :=
  ⟨(subset_closure s).trans, fun h ↦ sInf_le h⟩

/-- `HeytingSubalgebra.closure` is monotone with respect to set inclusion. -/
theorem closure_mono {s t : Set A} (hst : s ⊆ t) : closure s ≤ closure t :=
  closure_le.mpr (hst.trans (subset_closure t))

/-- Generating a Heyting subalgebra from the carrier of `S` recovers `S`. -/
@[simp] theorem closure_coe (S : HeytingSubalgebra A) : closure (S : Set A) = S :=
  le_antisymm (closure_le.mpr Set.Subset.rfl) (subset_closure (S : Set A))

/-- Galois insertion between `HeytingSubalgebra.closure` and coercion to `Set A`. -/
def gi : GaloisInsertion (@closure A _) (↑) where
  choice s hs := (closure s).copy s (Set.Subset.antisymm hs (subset_closure s)).symm
  gc _ _ := closure_le
  le_l_u S := subset_closure (S : Set A)
  choice_eq s hs := copy_eq (closure s) s (Set.Subset.antisymm hs (subset_closure s)).symm

/-- Structural induction principle for `HeytingSubalgebra.closure s`. -/
@[elab_as_elim]
theorem closure_induction {s : Set A} {p : (x : A) → x ∈ closure s → Prop}
    (mem : ∀ x (hx : x ∈ s), p x (mem_closure_of_mem hx))
    (top : p ⊤ (closure s).top_mem) (bot : p ⊥ (closure s).bot_mem)
    (sup : ∀ x y hx hy, p x hx → p y hy → p (x ⊔ y) ((closure s).sup_mem hx hy))
    (inf : ∀ x y hx hy, p x hx → p y hy → p (x ⊓ y) ((closure s).inf_mem hx hy))
    (himp : ∀ x y hx hy, p x hx → p y hy → p (x ⇨ y) ((closure s).himp_mem hx hy))
    {x : A} (hx : x ∈ closure s) : p x hx := by
  let P : HeytingSubalgebra A := ofSet {z : A | ∃ hz : z ∈ closure s, p z hz}
    ⟨⟨(closure s).top_mem, top⟩, ⟨(closure s).bot_mem, bot⟩,
      fun _ _ ⟨ha, pa⟩ ⟨hb, pb⟩ ↦ ⟨(closure s).sup_mem ha hb, sup _ _ ha hb pa pb⟩,
      fun _ _ ⟨ha, pa⟩ ⟨hb, pb⟩ ↦ ⟨(closure s).inf_mem ha hb, inf _ _ ha hb pa pb⟩,
      fun _ _ ⟨ha, pa⟩ ⟨hb, pb⟩ ↦
        ⟨(closure s).himp_mem ha hb, himp _ _ ha hb pa pb⟩⟩
  exact ((closure_le (S := P)).mpr (fun y hy ↦ ⟨mem_closure_of_mem hy, mem y hy⟩) hx).2

/-- Preimage of a `HeytingSubalgebra B` along a `HeytingHom A B`. -/
def comap (f : HeytingHom A B) (T : HeytingSubalgebra B) : HeytingSubalgebra A where
  carrier := f ⁻¹' T
  supClosed' := T.supClosed'.preimage f
  infClosed' := T.infClosed'.preimage f
  bot_mem' := by rw [Set.mem_preimage, map_bot]; exact T.bot_mem
  himp_mem' _ _ ha hb := by rw [Set.mem_preimage, map_himp]; exact T.himp_mem ha hb

@[simp, norm_cast] lemma coe_comap (f : HeytingHom A B) (T : HeytingSubalgebra B) :
    (T.comap f : Set A) = f ⁻¹' T := rfl

@[simp] lemma mem_comap {f : HeytingHom A B} {T : HeytingSubalgebra B} {a : A} :
    a ∈ T.comap f ↔ f a ∈ T := Iff.rfl

/-- Preimage of a Heyting subalgebra along the identity `HeytingHom` is itself. -/
@[simp] theorem comap_id (S : HeytingSubalgebra A) : S.comap (HeytingHom.id A) = S :=
  coe_inj.mp rfl

/-- Contravariant functoriality of `HeytingSubalgebra.comap` under composition. -/
@[simp] theorem comap_comap (U : HeytingSubalgebra C) (g : HeytingHom B C) (f : HeytingHom A B) :
    (U.comap g).comap f = U.comap (g.comp f) := coe_inj.mp rfl

/-- Direct image of a `HeytingSubalgebra A` along a `HeytingHom A B`. -/
def map (f : HeytingHom A B) (S : HeytingSubalgebra A) : HeytingSubalgebra B where
  carrier := f '' S
  supClosed' := S.supClosed'.image f
  infClosed' := S.infClosed'.image f
  bot_mem' := ⟨⊥, S.bot_mem, map_bot f⟩
  himp_mem' := by
    rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨a ⇨ b, S.himp_mem ha hb, map_himp f a b⟩

@[simp, norm_cast] lemma coe_map (f : HeytingHom A B) (S : HeytingSubalgebra A) :
    (S.map f : Set B) = f '' S := rfl

@[simp] lemma mem_map {f : HeytingHom A B} {S : HeytingSubalgebra A} {b : B} :
    b ∈ S.map f ↔ ∃ a ∈ S, f a = b := Iff.rfl

/-- Direct image of a Heyting subalgebra along the identity `HeytingHom` is itself. -/
@[simp] theorem map_id (S : HeytingSubalgebra A) : S.map (HeytingHom.id A) = S :=
  coe_inj.mp (Set.image_id (S : Set A))

/-- Covariant functoriality of `HeytingSubalgebra.map` under composition. -/
@[simp] theorem map_map (g : HeytingHom B C) (f : HeytingHom A B) (S : HeytingSubalgebra A) :
    (S.map f).map g = S.map (g.comp f) := coe_inj.mp (Set.image_image g f (S : Set A))

/-- `HeytingSubalgebra.map f` is left adjoint to `HeytingSubalgebra.comap f`. -/
lemma map_le_iff_le_comap {f : HeytingHom A B} {S : HeytingSubalgebra A}
    {T : HeytingSubalgebra B} : S.map f ≤ T ↔ S ≤ T.comap f := Set.image_subset_iff

/-- Galois connection between `HeytingSubalgebra.map f` and `HeytingSubalgebra.comap f`. -/
lemma gc_map_comap (f : HeytingHom A B) : GaloisConnection (map f) (comap f) :=
  fun _ _ ↦ map_le_iff_le_comap

/-- Direct image of a generated Heyting subalgebra equals the subalgebra generated by the image. -/
theorem map_closure (f : HeytingHom A B) (s : Set A) : (closure s).map f = closure (f '' s) :=
  le_antisymm
    (by
      rw [map_le_iff_le_comap, closure_le, coe_comap, ← Set.image_subset_iff]
      exact subset_closure _)
    (by rw [closure_le, coe_map]; exact Set.image_mono (subset_closure s))

/-- A surjective `HeytingHom` maps the top Heyting subalgebra `⊤` onto `⊤`. -/
lemma map_top_of_surjective {f : HeytingHom A B} (hf : Function.Surjective f) :
    (⊤ : HeytingSubalgebra A).map f = ⊤ := coe_inj.mp (by simp [hf.range_eq])

end HeytingSubalgebra

/-- Range of a `HeytingHom A B` as a `HeytingSubalgebra B`. -/
def HeytingHom.range (f : HeytingHom A B) : HeytingSubalgebra B := (⊤ : HeytingSubalgebra A).map f

/-- Unfolding equation for `HeytingHom.range`. -/
theorem HeytingHom.range_def (f : HeytingHom A B) : f.range = (⊤ : HeytingSubalgebra A).map f :=
  rfl

@[simp, norm_cast] lemma HeytingHom.coe_range (f : HeytingHom A B) :
    (f.range : Set B) = Set.range f := by
  rw [HeytingHom.range_def, HeytingSubalgebra.coe_map, HeytingSubalgebra.coe_top, Set.image_univ]

@[simp] lemma HeytingHom.mem_range {f : HeytingHom A B} {b : B} :
    b ∈ f.range ↔ ∃ a : A, f a = b := by
  rw [← SetLike.mem_coe, HeytingHom.coe_range, Set.mem_range]

/-- Corestriction of a `HeytingHom A B` onto its range Heyting subalgebra `f.range`. -/
def HeytingHom.rangeRestrict (f : HeytingHom A B) : HeytingHom A f.range where
  toFun a := ⟨f a, HeytingHom.mem_range.mpr ⟨a, rfl⟩⟩
  map_sup' a b := Subtype.ext (map_sup f a b)
  map_inf' a b := Subtype.ext (map_inf f a b)
  map_bot' := Subtype.ext (map_bot f)
  map_himp' a b := Subtype.ext (map_himp f a b)

@[simp, norm_cast] lemma HeytingHom.coe_rangeRestrict (f : HeytingHom A B) (a : A) :
    (f.rangeRestrict a : B) = f a := rfl

/-- Corestriction `HeytingHom.rangeRestrict` onto `f.range` is surjective. -/
theorem HeytingHom.rangeRestrict_surjective (f : HeytingHom A B) :
    Function.Surjective f.rangeRestrict := fun ⟨_, hb⟩ ↦
  let ⟨a, ha⟩ := HeytingHom.mem_range.mp hb; ⟨a, Subtype.ext ha⟩

end HeytingSubalgebras

section BooleanSubalgebraBridge

namespace BooleanSubalgebra

variable {B : Type*} [BooleanAlgebra B]

/-- View a `BooleanSubalgebra B` of a Boolean algebra `B` as a `HeytingSubalgebra B`. -/
def toHeytingSubalgebra (S : BooleanSubalgebra B) : HeytingSubalgebra B where
  toSublattice := S.toSublattice
  bot_mem' := S.bot_mem'
  himp_mem' _ _ ha hb := himp_mem ha hb

/-- Unfolding equation for `BooleanSubalgebra.toHeytingSubalgebra`. -/
lemma toHeytingSubalgebra_def (S : BooleanSubalgebra B) :
    S.toHeytingSubalgebra = ⟨S.toSublattice, S.bot_mem', fun _ _ ha hb ↦ himp_mem ha hb⟩ := rfl

@[simp] lemma coe_toHeytingSubalgebra (S : BooleanSubalgebra B) :
    (S.toHeytingSubalgebra : Set B) = S := rfl

@[simp] lemma mem_toHeytingSubalgebra {S : BooleanSubalgebra B} {a : B} :
    a ∈ S.toHeytingSubalgebra ↔ a ∈ S := Iff.rfl

/-- The forgetful map `BooleanSubalgebra.toHeytingSubalgebra` is injective. -/
theorem toHeytingSubalgebra_injective :
    Function.Injective (toHeytingSubalgebra : BooleanSubalgebra B → HeytingSubalgebra B) :=
  fun _ _ h ↦ SetLike.coe_injective (congrArg ((↑) : HeytingSubalgebra B → Set B) h)

end BooleanSubalgebra

end BooleanSubalgebraBridge

section RegularElementsAndGeneration

variable {A B C : Type*} [HeytingAlgebra A] [HeytingAlgebra B] [HeytingAlgebra C]

namespace Heyting

@[simp, grind =] lemma isRegular_iff {a : A} : IsRegular a ↔ aᶜᶜ = a := Iff.rfl

/-- An element of a Heyting algebra is regular (`aᶜᶜ = a`) if and only if it is the
pseudocomplement `bᶜ` of some element `b`. -/
theorem isRegular_iff_exists_compl {a : A} : IsRegular a ↔ ∃ b : A, a = bᶜ :=
  ⟨fun ha ↦ ⟨aᶜ, ha.eq.symm⟩, by rintro ⟨b, rfl⟩; exact isRegular_compl b⟩

end Heyting

/-- Every Heyting homomorphism commutes with double pseudocomplementation `a ↦ aᶜᶜ`. -/
theorem HeytingHomClass.map_compl_compl {F : Type*} [FunLike F A B] [HeytingHomClass F A B]
    (f : F) (a : A) : f (aᶜᶜ) = (f a)ᶜᶜ := by rw [map_compl, map_compl]

namespace Heyting

/-- Every Heyting homomorphism maps regular elements to regular elements. -/
theorem IsRegular.map {F : Type*} [FunLike F A B] [HeytingHomClass F A B] (f : F) {a : A}
    (ha : IsRegular a) : IsRegular (f a) := by
  rw [isRegular_iff, ← HeytingHomClass.map_compl_compl f a, ha.eq]

namespace Regular

private lemma coe_toRegular_map (f : HeytingHom A B) (a : Regular A) :
    (toRegular (f a) : B) = f a := by
  rw [coe_toRegular, ← HeytingHomClass.map_compl_compl f (a : A), a.prop.eq]

/-- Covariant Boolean algebra homomorphism (`BoundedLatticeHom`) on regular elements induced by a
`HeytingHom A B`. -/
def map (f : HeytingHom A B) : BoundedLatticeHom (Regular A) (Regular B) where
  toFun a := toRegular (f a)
  map_sup' a b := coe_injective <| by
    rw [coe_toRegular_map, coe_sup, coe_sup, coe_toRegular_map, coe_toRegular_map,
      HeytingHomClass.map_compl_compl, map_sup]
  map_inf' a b := coe_injective <| by
    rw [coe_toRegular_map, coe_inf, coe_inf, coe_toRegular_map, coe_toRegular_map, map_inf]
  map_top' := coe_injective <| by rw [coe_toRegular_map, coe_top, coe_top, map_top]
  map_bot' := coe_injective <| by rw [coe_toRegular_map, coe_bot, coe_bot, map_bot]

/-- Evaluation equation for `Heyting.Regular.map`. -/
theorem map_def (f : HeytingHom A B) (a : Regular A) : Regular.map f a = toRegular (f a) := rfl

@[simp, norm_cast] lemma coe_map_apply (f : HeytingHom A B) (a : Regular A) :
    (Regular.map f a : B) = f a := coe_toRegular_map f a

/-- `Heyting.Regular.map` sends the identity `HeytingHom` to the identity `BoundedLatticeHom`. -/
@[simp] theorem map_id : Regular.map (HeytingHom.id A) = BoundedLatticeHom.id (Regular A) :=
  DFunLike.ext _ _ fun _ ↦ coe_injective (by simp)

/-- `Heyting.Regular.map` preserves composition of Heyting homomorphisms. -/
@[simp] theorem map_comp (g : HeytingHom B C) (f : HeytingHom A B) :
    Regular.map (g.comp f) = (Regular.map g).comp (Regular.map f) :=
  DFunLike.ext _ _ fun _ ↦ coe_injective (by simp)

/-- `Heyting.Regular.map` intertwines double-negation regularization `toRegular`. -/
@[simp] theorem map_toRegular (f : HeytingHom A B) (a : A) :
    Regular.map f (toRegular a) = toRegular (f a) := coe_injective (by simp)

/-- Double-negation regularization `toRegular : A → Regular A` is surjective. -/
theorem toRegular_surjective : Function.Surjective (toRegular : A → Regular A) :=
  fun a ↦ ⟨(a : A), toRegular_coe a⟩

/-- If `f : HeytingHom A B` is surjective, then the induced Boolean homomorphism
`Regular.map f : BoundedLatticeHom (Regular A) (Regular B)` is surjective. -/
theorem map_surjective {f : HeytingHom A B} (hf : Function.Surjective f) :
    Function.Surjective (Regular.map f) := fun b ↦
  let ⟨a, ha⟩ := hf (b : B); ⟨toRegular a, by rw [map_toRegular, ha, toRegular_coe]⟩

end Regular

/-- A surjective `HeytingHom` maps the set of regular elements of `A` onto the set of regular
elements of `B`. -/
theorem image_setOf_isRegular_of_surjective {f : HeytingHom A B} (hf : Function.Surjective f) :
    f '' {a : A | IsRegular a} = {b : B | IsRegular b} :=
  Set.Subset.antisymm (by rintro _ ⟨a, ha, rfl⟩; exact ha.map f) fun b hb ↦
    let ⟨a, ha⟩ := hf b
    ⟨aᶜᶜ, isRegular_compl aᶜ, by rw [HeytingHomClass.map_compl_compl, ha, hb.eq]⟩

end Heyting

variable (A) in
/-- The Heyting subalgebra of `A` generated by its regular elements. -/
def HeytingSubalgebra.regularClosure : HeytingSubalgebra A :=
  HeytingSubalgebra.closure {a : A | Heyting.IsRegular a}

variable (A) in
/-- Unfolding equation for `HeytingSubalgebra.regularClosure`. -/
theorem HeytingSubalgebra.regularClosure_def :
    HeytingSubalgebra.regularClosure A =
      HeytingSubalgebra.closure {a : A | Heyting.IsRegular a} := rfl

namespace Heyting

variable (A) in
/-- A Heyting algebra `A` is regularly generated if it is generated as a Heyting algebra by its
Boolean algebra of regular elements `{a : A | Heyting.IsRegular a}`. -/
def IsRegularlyGenerated : Prop := HeytingSubalgebra.closure {a : A | IsRegular a} = ⊤

variable (A) in
/-- Unfolding equation for `Heyting.IsRegularlyGenerated`. -/
theorem isRegularlyGenerated_def :
    IsRegularlyGenerated A = (HeytingSubalgebra.closure {a : A | IsRegular a} = ⊤) := rfl

variable (A) in
@[simp, grind =] lemma isRegularlyGenerated_iff :
    IsRegularlyGenerated A ↔ HeytingSubalgebra.closure {a : A | IsRegular a} = ⊤ := Iff.rfl

/-- `A` is regularly generated if and only if every element of `A` belongs to the Heyting
subalgebra generated by `{x : A | Heyting.IsRegular x}`. -/
lemma isRegularlyGenerated_iff_forall_mem_closure :
    IsRegularlyGenerated A ↔
      ∀ a : A, a ∈ HeytingSubalgebra.closure {x : A | IsRegular x} := by
  rw [isRegularlyGenerated_iff, HeytingSubalgebra.eq_top_iff]

/-- Every Boolean algebra is regularly generated as a Heyting algebra. -/
theorem isRegularlyGenerated_of_booleanAlgebra (D : Type*) [BooleanAlgebra D] :
    IsRegularlyGenerated D :=
  isRegularlyGenerated_iff_forall_mem_closure.mpr fun a ↦
    HeytingSubalgebra.mem_closure_of_mem (isRegular_of_boolean a)

/-- Non-vacuity witness: the nontrivial Boolean algebra `Bool` is regularly generated. -/
theorem isRegularlyGenerated_bool : IsRegularlyGenerated Bool :=
  isRegularlyGenerated_of_booleanAlgebra Bool

/-- In any Heyting algebra whose non-bottom elements have trivial pseudocomplement `aᶜ = ⊥`, if
there is an element strictly between `⊥` and `⊤`, then the only regular elements are `⊥` and
`⊤`, so the algebra is not regularly generated. -/
theorem not_isRegularlyGenerated_of_compl_eq_bot {L : Type*} [HeytingAlgebra L]
    (hdense : ∀ a : L, a ≠ ⊥ → aᶜ = ⊥) {m : L} (hbot : ⊥ < m) (htop : m < ⊤) :
    ¬ IsRegularlyGenerated L := by
  have hsub : {a : L | IsRegular a} ⊆ ({⊥, ⊤} : Set L) := fun a ha ↦ by
    by_cases ha_bot : a = ⊥
    · exact Set.mem_insert_iff.mpr (Or.inl ha_bot)
    · refine Set.mem_insert_of_mem ⊥ ?_
      rw [Set.mem_singleton_iff, ← ha.eq, hdense a ha_bot, compl_bot]
  intro hreg
  have hcl : HeytingSubalgebra.closure {a : L | IsRegular a} ≤ ⊥ :=
    HeytingSubalgebra.closure_le.mpr hsub
  rw [hreg] at hcl
  rcases HeytingSubalgebra.mem_bot.mp (hcl (HeytingSubalgebra.mem_top m)) with rfl | rfl
  · exact lt_irrefl _ hbot
  · exact lt_irrefl _ htop

/-- Non-tautology witness: the nontrivial 3-element chain `Fin 3` is not regularly generated. -/
theorem not_isRegularlyGenerated_fin_three : ¬ IsRegularlyGenerated (Fin 3) :=
  not_isRegularlyGenerated_of_compl_eq_bot (by decide) (m := (1 : Fin 3)) (by decide) (by decide)

/-- Regular generation is preserved under surjective Heyting homomorphisms. -/
theorem IsRegularlyGenerated.of_surjective {f : HeytingHom A B} (hf : Function.Surjective f)
    (hA : IsRegularlyGenerated A) : IsRegularlyGenerated B := by
  rw [isRegularlyGenerated_iff] at hA ⊢
  rw [← image_setOf_isRegular_of_surjective hf, ← HeytingSubalgebra.map_closure, hA]
  exact HeytingSubalgebra.map_top_of_surjective hf

variable (A) in
/-- For every Heyting algebra `A`, the subalgebra `HeytingSubalgebra.regularClosure A` generated by
its regular elements is itself regularly generated. -/
theorem isRegularlyGenerated_regularClosure :
    IsRegularlyGenerated (HeytingSubalgebra.regularClosure A) := by
  rw [isRegularlyGenerated_iff_forall_mem_closure]
  intro x
  let T := (HeytingSubalgebra.closure {y : HeytingSubalgebra.regularClosure A | IsRegular y}).map
    (HeytingSubalgebra.regularClosure A).subtype
  have hST : HeytingSubalgebra.regularClosure A ≤ T := by
    rw [HeytingSubalgebra.regularClosure_def, HeytingSubalgebra.closure_le]
    intro a ha
    let y : HeytingSubalgebra.regularClosure A := ⟨a, HeytingSubalgebra.mem_closure_of_mem ha⟩
    have hy : IsRegular y := by rw [isRegular_iff]; exact Subtype.ext ha.eq
    exact ⟨y, HeytingSubalgebra.mem_closure_of_mem hy, rfl⟩
  obtain ⟨z, hz, hzx⟩ := hST x.property
  exact ((HeytingSubalgebra.regularClosure A).subtype_injective hzx) ▸ hz

end Heyting

/-- Regular generation is invariant under order isomorphisms of Heyting algebras. -/
theorem OrderIso.isRegularlyGenerated_iff (e : A ≃o B) :
    Heyting.IsRegularlyGenerated A ↔ Heyting.IsRegularlyGenerated B :=
  ⟨Heyting.IsRegularlyGenerated.of_surjective (f := e.toHeytingHom) e.surjective,
    Heyting.IsRegularlyGenerated.of_surjective (f := e.symm.toHeytingHom) e.symm.surjective⟩

end RegularElementsAndGeneration
