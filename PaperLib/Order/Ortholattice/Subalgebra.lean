module

public import PaperLib.Order.Ortholattice.Hom
public import Mathlib.Order.Sublattice

/-!
# Ortholattice Subalgebras, Iterative Closure, and Commutants

This module develops subalgebras of ortholattices (`Ortholattice.IsSubalgebra`,
`Ortholattice.Subalgebra`), extending `Sublattice` with `⊥`, `⊤`, and closure under `ᶜ`. Every
subalgebra inherits `Ortholattice` (and `ComplOrthomodularLattice` when ambiently orthomodular)
with canonical embeddings `Subalgebra.subtype` and `Subalgebra.inclusion`.

`Ortholattice.Subalgebra L` forms a complete lattice with Galois insertion `closure`, homomorphism
image/preimage adjunction (`map` / `comap`), range subalgebra (`Hom.range`), explicit generation
stages `stage` proving countability for countably generated subalgebras (`countable_closure`), and
in orthomodular lattices the compatibility `commutant`, corner decomposition, and `centralizer`.

## Main declarations

- `IsSubalgebra`, `Subalgebra`, `Subalgebra.ofSet`, `Subalgebra.copy`, `Subalgebra.subtype`,
  `Subalgebra.inclusion`: unbundled/bundled ortholattice subalgebras and canonical embeddings.
- `Subalgebra.instCompleteLattice`, `Subalgebra.closure`, `Subalgebra.gi`,
  `Subalgebra.closure_induction`, `Subalgebra.comap`, `Subalgebra.map`, `Subalgebra.gc_map_comap`,
  `Subalgebra.map_closure`, `Hom.image_closure`, `Hom.range`, `Hom.rangeRestrict`: complete
  lattice, closure, and homomorphism adjunction.
- `Subalgebra.stage`, `Subalgebra.closure_eq_iUnion_stage`, `Subalgebra.countable_closure`,
  `Subalgebra.countable_closure_subtype`: finitary generation stages and countability.
- `commutant`, `mem_commutant_iff_exists_le`, `centralizer`, `centralizer_closure`: commutant
  subalgebras, corner decompositions, and centralizers in orthomodular lattices.
- `isSubalgebra_benzeneO6_four`, `not_isSubalgebra_benzeneO6_chain`,
  `closure_singleton_a_benzeneO6`, `mem_commutant_ortho_closedSubmodule_euclideanFin2`,
  `not_mem_commutant_diag_closedSubmodule_euclideanFin2`: concrete non-degenerate witnesses.

## References

* Joaquim Reizi Higuchi, *A Countable Three-Generated Orthomodular Lattice with No $σ$-Complete
  Embedding*, arXiv:2610.14859 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace Ortholattice

section SubalgebraDefs

variable {L M N : Type*} [Ortholattice L] [Ortholattice M] [Ortholattice N]

/-- A subset `s` of an ortholattice `L` is an ortholattice subalgebra carrier if it contains `⊤`
and `⊥` and is closed under binary joins `⊔`, binary meets `⊓`, and orthocomplementation `ᶜ`. -/
def IsSubalgebra (s : Set L) : Prop :=
  ⊤ ∈ s ∧ ⊥ ∈ s ∧ (∀ ⦃a b : L⦄, a ∈ s → b ∈ s → a ⊔ b ∈ s) ∧
    (∀ ⦃a b : L⦄, a ∈ s → b ∈ s → a ⊓ b ∈ s) ∧ (∀ ⦃a : L⦄, a ∈ s → aᶜ ∈ s)

/-- Definitional equality unfolding `Ortholattice.IsSubalgebra`. -/
theorem isSubalgebra_def (s : Set L) :
    IsSubalgebra s =
      (⊤ ∈ s ∧ ⊥ ∈ s ∧ (∀ ⦃a b : L⦄, a ∈ s → b ∈ s → a ⊔ b ∈ s) ∧
        (∀ ⦃a b : L⦄, a ∈ s → b ∈ s → a ⊓ b ∈ s) ∧ (∀ ⦃a : L⦄, a ∈ s → aᶜ ∈ s)) := by rfl

/-- Characterization of `Ortholattice.IsSubalgebra`. -/
@[simp, grind =]
theorem isSubalgebra_iff {s : Set L} :
    IsSubalgebra s ↔
      ⊤ ∈ s ∧ ⊥ ∈ s ∧ (∀ ⦃a b : L⦄, a ∈ s → b ∈ s → a ⊔ b ∈ s) ∧
        (∀ ⦃a b : L⦄, a ∈ s → b ∈ s → a ⊓ b ∈ s) ∧ (∀ ⦃a : L⦄, a ∈ s → aᶜ ∈ s) := by rfl

/-- Every ortholattice subalgebra carrier contains `⊤`. -/
theorem IsSubalgebra.top_mem {s : Set L} (hs : IsSubalgebra s) : ⊤ ∈ s := hs.1

/-- Every ortholattice subalgebra carrier contains `⊥`. -/
theorem IsSubalgebra.bot_mem {s : Set L} (hs : IsSubalgebra s) : ⊥ ∈ s := hs.2.1

/-- Every ortholattice subalgebra carrier is closed under binary joins `⊔`. -/
theorem IsSubalgebra.sup_mem {s : Set L} (hs : IsSubalgebra s) {a b : L}
    (ha : a ∈ s) (hb : b ∈ s) : a ⊔ b ∈ s := hs.2.2.1 ha hb

/-- Every ortholattice subalgebra carrier is closed under binary meets `⊓`. -/
theorem IsSubalgebra.inf_mem {s : Set L} (hs : IsSubalgebra s) {a b : L}
    (ha : a ∈ s) (hb : b ∈ s) : a ⊓ b ∈ s := hs.2.2.2.1 ha hb

/-- Every ortholattice subalgebra carrier is closed under orthocomplementation `ᶜ`. -/
theorem IsSubalgebra.compl_mem {s : Set L} (hs : IsSubalgebra s) {a : L}
    (ha : a ∈ s) : aᶜ ∈ s := hs.2.2.2.2 ha

/-- Every ortholattice subalgebra carrier is `SupClosed`. -/
theorem IsSubalgebra.supClosed {s : Set L} (hs : IsSubalgebra s) : SupClosed s :=
  fun _ ha _ hb ↦ hs.sup_mem ha hb

/-- Every ortholattice subalgebra carrier is `InfClosed`. -/
theorem IsSubalgebra.infClosed {s : Set L} (hs : IsSubalgebra s) : InfClosed s :=
  fun _ ha _ hb ↦ hs.inf_mem ha hb

/-- Every ortholattice subalgebra carrier is closed under Sasaki projections `sasakiProj`. -/
theorem IsSubalgebra.sasakiProj_mem {s : Set L} (hs : IsSubalgebra s) {a x : L}
    (ha : a ∈ s) (hx : x ∈ s) : sasakiProj a x ∈ s := by
  rw [sasakiProj_def]; exact hs.inf_mem ha (hs.sup_mem (hs.compl_mem ha) hx)

/-- Every ortholattice subalgebra carrier is closed under Sasaki hooks `sasakiHook`. -/
theorem IsSubalgebra.sasakiHook_mem {s : Set L} (hs : IsSubalgebra s) {a b : L}
    (ha : a ∈ s) (hb : b ∈ s) : sasakiHook a b ∈ s := by
  rw [sasakiHook_def]; exact hs.sup_mem (hs.compl_mem ha) (hs.inf_mem ha hb)

/-- The entire ortholattice `Set.univ` is an ortholattice subalgebra carrier. -/
theorem isSubalgebra_univ : IsSubalgebra (Set.univ : Set L) :=
  ⟨trivial, trivial, fun _ _ _ _ ↦ trivial, fun _ _ _ _ ↦ trivial, fun _ _ ↦ trivial⟩

/-- The two-element subset `{⊥, ⊤}` is an ortholattice subalgebra carrier. -/
theorem isSubalgebra_pair_bot_top : IsSubalgebra ({⊥, ⊤} : Set L) := by
  refine ⟨Or.inr rfl, Or.inl rfl, ?_, ?_, ?_⟩
  · rintro _ _ (rfl | rfl) (rfl | rfl) <;> simp
  · rintro _ _ (rfl | rfl) (rfl | rfl) <;> simp
  · rintro _ (rfl | rfl) <;> simp

variable (L) in
/-- A bundled subalgebra of an ortholattice `L`, extending `Sublattice L` with `⊥`, `⊤`, and
closure under orthocomplementation `ᶜ`. -/
structure Subalgebra extends Sublattice L where
  /-- The carrier of an ortholattice subalgebra contains `⊥`. -/
  bot_mem' : (⊥ : L) ∈ carrier
  /-- The carrier of an ortholattice subalgebra contains `⊤`. -/
  top_mem' : (⊤ : L) ∈ carrier
  /-- The carrier of an ortholattice subalgebra is closed under orthocomplementation `ᶜ`. -/
  compl_mem' : ∀ ⦃a : L⦄, a ∈ carrier → aᶜ ∈ carrier

/-- Forget `⊥`, `⊤`, and `ᶜ` closure, retaining the underlying `Sublattice`. -/
add_decl_doc Ortholattice.Subalgebra.toSublattice

namespace Subalgebra

section Basic

/-- `SetLike` instance viewing an `Ortholattice.Subalgebra L` as a subset of `L`. -/
instance instSetLike : SetLike (Subalgebra L) L where
  coe S := S.carrier
  coe_injective S T h := by cases S; cases T; congr; exact SetLike.coe_injective h

/-- Partial order on `Ortholattice.Subalgebra L` by subset inclusion. -/
instance instPartialOrder : PartialOrder (Subalgebra L) := .ofSetLike (Subalgebra L)

/-- Two ortholattice subalgebras are equal if and only if they contain the same elements. -/
@[ext] theorem ext {S T : Subalgebra L} (h : ∀ a, a ∈ S ↔ a ∈ T) : S = T := SetLike.ext h

/-- Two ortholattice subalgebras are equal if and only if their carrier sets coincide. -/
theorem coe_inj {S T : Subalgebra L} : (S : Set L) = T ↔ S = T := SetLike.coe_set_eq

lemma mem_carrier {S : Subalgebra L} {a : L} : a ∈ S.carrier ↔ a ∈ S := Iff.rfl

@[simp] lemma mem_mk {S : Sublattice L} (hb ht hc) {a : L} : a ∈ mk S hb ht hc ↔ a ∈ S := Iff.rfl

@[simp] lemma coe_mk {S : Sublattice L} (hb ht hc) : (mk S hb ht hc : Set L) = S := rfl

@[simp] lemma coe_toSublattice (S : Subalgebra L) : (S.toSublattice : Set L) = S := rfl

@[simp] lemma mem_toSublattice {S : Subalgebra L} {a : L} : a ∈ S.toSublattice ↔ a ∈ S := Iff.rfl

/-- Forgetting orthocomplement and bound closure via `toSublattice` is injective. -/
theorem toSublattice_injective :
    Function.Injective (toSublattice : Subalgebra L → Sublattice L) :=
  fun _ _ h ↦ coe_inj.mp (congrArg ((↑) : Sublattice L → Set L) h)

/-- Construct an `Ortholattice.Subalgebra L` from a set satisfying `IsSubalgebra`. -/
def ofSet (s : Set L) (hs : IsSubalgebra s) : Subalgebra L where
  carrier := s
  supClosed' := hs.supClosed
  infClosed' := hs.infClosed
  bot_mem' := hs.bot_mem
  top_mem' := hs.top_mem
  compl_mem' _ ha := hs.compl_mem ha

/-- Definitional unfolding of `Ortholattice.Subalgebra.ofSet`. -/
theorem ofSet_def (s : Set L) (hs : IsSubalgebra s) :
    ofSet s hs =
      ⟨⟨s, hs.supClosed, hs.infClosed⟩, hs.bot_mem, hs.top_mem, fun _ ha ↦ hs.compl_mem ha⟩ := by
  rfl

@[simp, norm_cast] lemma coe_ofSet (s : Set L) (hs : IsSubalgebra s) :
    (ofSet s hs : Set L) = s := by rfl

@[simp] lemma mem_ofSet {s : Set L} (hs : IsSubalgebra s) {a : L} :
    a ∈ ofSet s hs ↔ a ∈ s := by rfl

/-- Copy an `Ortholattice.Subalgebra L` onto a provably equal carrier set. -/
def copy (S : Subalgebra L) (s : Set L) (hs : s = S) : Subalgebra L where
  toSublattice := S.toSublattice.copy s hs
  bot_mem' := hs.symm ▸ S.bot_mem'
  top_mem' := hs.symm ▸ S.top_mem'
  compl_mem' := hs.symm ▸ S.compl_mem'

/-- Definitional unfolding of `Ortholattice.Subalgebra.copy`. -/
theorem copy_def (S : Subalgebra L) (s : Set L) (hs : s = S) :
    S.copy s hs =
      ⟨S.toSublattice.copy s hs, hs.symm ▸ S.bot_mem', hs.symm ▸ S.top_mem',
        hs.symm ▸ S.compl_mem'⟩ := by rfl

@[simp, norm_cast] lemma coe_copy (S : Subalgebra L) (s : Set L) (hs : s = S) :
    (S.copy s hs : Set L) = s := by rfl

@[simp] lemma mem_copy {S : Subalgebra L} {s : Set L} {hs : s = S} {a : L} :
    a ∈ S.copy s hs ↔ a ∈ s := by rfl

/-- Copying an ortholattice subalgebra onto an equal carrier recovers the original subalgebra. -/
theorem copy_eq (S : Subalgebra L) (s : Set L) (hs : s = S) : S.copy s hs = S := coe_inj.mp hs

@[simp] lemma bot_mem (S : Subalgebra L) : (⊥ : L) ∈ S := S.bot_mem'

@[simp] lemma top_mem (S : Subalgebra L) : (⊤ : L) ∈ S := S.top_mem'

/-- Every ortholattice subalgebra is closed under binary joins `⊔`. -/
theorem sup_mem {S : Subalgebra L} {a b : L} (ha : a ∈ S) (hb : b ∈ S) : a ⊔ b ∈ S :=
  S.supClosed' ha hb

/-- Every ortholattice subalgebra is closed under binary meets `⊓`. -/
theorem inf_mem {S : Subalgebra L} {a b : L} (ha : a ∈ S) (hb : b ∈ S) : a ⊓ b ∈ S :=
  S.infClosed' ha hb

/-- Every ortholattice subalgebra is closed under orthocomplementation `ᶜ`. -/
theorem compl_mem {S : Subalgebra L} {a : L} (ha : a ∈ S) : aᶜ ∈ S := S.compl_mem' ha

@[simp] lemma compl_mem_iff {S : Subalgebra L} {a : L} : aᶜ ∈ S ↔ a ∈ S :=
  ⟨fun ha ↦ compl_compl a ▸ S.compl_mem ha, fun ha ↦ S.compl_mem ha⟩

/-- The underlying carrier of an ortholattice subalgebra is `SupClosed`. -/
theorem supClosed (S : Subalgebra L) : SupClosed (S : Set L) := S.supClosed'

/-- The underlying carrier of an ortholattice subalgebra is `InfClosed`. -/
theorem infClosed (S : Subalgebra L) : InfClosed (S : Set L) := S.infClosed'

/-- Every ortholattice subalgebra is closed under Sasaki projections `sasakiProj`. -/
theorem sasakiProj_mem {S : Subalgebra L} {a x : L} (ha : a ∈ S) (hx : x ∈ S) :
    sasakiProj a x ∈ S := by
  rw [sasakiProj_def]; exact S.inf_mem ha (S.sup_mem (S.compl_mem ha) hx)

/-- Every ortholattice subalgebra is closed under Sasaki hooks `sasakiHook`. -/
theorem sasakiHook_mem {S : Subalgebra L} {a b : L} (ha : a ∈ S) (hb : b ∈ S) :
    sasakiHook a b ∈ S := by
  rw [sasakiHook_def]; exact S.sup_mem (S.compl_mem ha) (S.inf_mem ha hb)

/-- Every ortholattice subalgebra is closed under iterated Sasaki words `sasakiWord w`. -/
theorem sasakiWord_mem {S : Subalgebra L} {w : List L} (hw : ∀ s ∈ w, s ∈ S) {x : L}
    (hx : x ∈ S) : sasakiWord w x ∈ S := by
  induction w with
  | nil => simpa [sasakiWord_nil] using hx
  | cons s w ih =>
    rw [sasakiWord_cons]
    exact S.sasakiProj_mem (hw s List.mem_cons_self)
      (ih fun t ht ↦ hw t (List.mem_cons_of_mem s ht))

/-- The carrier set of any bundled `Subalgebra L` satisfies `IsSubalgebra`. -/
theorem isSubalgebra (S : Subalgebra L) : IsSubalgebra (S : Set L) :=
  ⟨S.top_mem, S.bot_mem, fun _ _ ha hb ↦ S.sup_mem ha hb,
    fun _ _ ha hb ↦ S.inf_mem ha hb, fun _ ha ↦ S.compl_mem ha⟩

end Basic

section InducedStructure

/-- Induced bottom element `⊥` on an ortholattice subalgebra. -/
instance instBotCoe (S : Subalgebra L) : Bot S where bot := ⟨⊥, S.bot_mem⟩

/-- Induced top element `⊤` on an ortholattice subalgebra. -/
instance instTopCoe (S : Subalgebra L) : Top S where top := ⟨⊤, S.top_mem⟩

/-- Induced binary join `⊔` on an ortholattice subalgebra. -/
instance instSupCoe (S : Subalgebra L) : Max S where
  max a b := ⟨a ⊔ b, S.sup_mem a.property b.property⟩

/-- Induced binary meet `⊓` on an ortholattice subalgebra. -/
instance instInfCoe (S : Subalgebra L) : Min S where
  min a b := ⟨a ⊓ b, S.inf_mem a.property b.property⟩

/-- Induced orthocomplementation `ᶜ` on an ortholattice subalgebra. -/
instance instComplCoe (S : Subalgebra L) : Compl S where
  compl a := ⟨aᶜ, S.compl_mem a.property⟩

@[simp, norm_cast] lemma val_bot (S : Subalgebra L) : ((⊥ : S) : L) = ⊥ := rfl

@[simp, norm_cast] lemma val_top (S : Subalgebra L) : ((⊤ : S) : L) = ⊤ := rfl

@[simp, norm_cast] lemma val_sup {S : Subalgebra L} (a b : S) :
    ((a ⊔ b : S) : L) = (a : L) ⊔ b := rfl

@[simp, norm_cast] lemma val_inf {S : Subalgebra L} (a b : S) :
    ((a ⊓ b : S) : L) = (a : L) ⊓ b := rfl

@[simp, norm_cast] lemma val_compl {S : Subalgebra L} (a : S) : ((aᶜ : S) : L) = (a : L)ᶜ := rfl

@[simp] lemma mk_bot (S : Subalgebra L) : (⟨⊥, S.bot_mem⟩ : S) = ⊥ := rfl

@[simp] lemma mk_top (S : Subalgebra L) : (⟨⊤, S.top_mem⟩ : S) = ⊤ := rfl

@[simp] lemma mk_sup_mk {S : Subalgebra L} (a b : L) (ha : a ∈ S) (hb : b ∈ S) :
    (⟨a, ha⟩ ⊔ ⟨b, hb⟩ : S) = ⟨a ⊔ b, S.sup_mem ha hb⟩ := rfl

@[simp] lemma mk_inf_mk {S : Subalgebra L} (a b : L) (ha : a ∈ S) (hb : b ∈ S) :
    (⟨a, ha⟩ ⊓ ⟨b, hb⟩ : S) = ⟨a ⊓ b, S.inf_mem ha hb⟩ := rfl

@[simp] lemma compl_mk {S : Subalgebra L} (a : L) (ha : a ∈ S) :
    (⟨a, ha⟩ : S)ᶜ = ⟨aᶜ, S.compl_mem ha⟩ := rfl

/-- Induced partial order on the subtype `S : Subalgebra L`. -/
instance instPartialOrderCoe (S : Subalgebra L) : PartialOrder S :=
  PartialOrder.lift _ Subtype.coe_injective

/-- Every `Subalgebra L` inherits a `Lattice` structure from `L`. -/
instance instLatticeCoe (S : Subalgebra L) : Lattice S :=
  Subtype.coe_injective.lattice _ .rfl .rfl val_sup val_inf

/-- Every `Subalgebra L` inherits a `BoundedOrder` structure from `L`. -/
instance instBoundedOrderCoe (S : Subalgebra L) : BoundedOrder S :=
  BoundedOrder.lift ((↑) : S → L) (fun _ _ ↦ id) (val_top S) (val_bot S)

/-- Every `Subalgebra L` inherits an `Ortholattice` structure from `L`. -/
instance instOrtholatticeCoe (S : Subalgebra L) : Ortholattice S where
  __ := instLatticeCoe S
  __ := instBoundedOrderCoe S
  __ := instComplCoe S
  compl_compl x := Subtype.ext (compl_compl (x : L))
  compl_anti {_ _} h := compl_anti (Subtype.coe_le_coe.mpr h)
  inf_compl_eq_bot x := Subtype.ext (inf_compl_eq_bot (x : L))
  sup_compl_eq_top x := Subtype.ext (sup_compl_eq_top (x : L))

/-- Every `Subalgebra L` of a complementation-based orthomodular lattice inherits a
`ComplOrthomodularLattice` structure from `L`. -/
instance instComplOrthomodularLatticeCoe {L : Type*} [ComplOrthomodularLattice L]
    (S : Subalgebra L) : ComplOrthomodularLattice S where
  __ := instOrtholatticeCoe S
  orthomodular {_ _} h :=
    Subtype.ext (ComplOrthomodularLattice.orthomodular (Subtype.coe_le_coe.mpr h))

/-- Canonical injective ortholattice homomorphism from `S : Subalgebra L` into `L`. -/
def subtype (S : Subalgebra L) : Hom S L where
  toFun := ((↑) : S → L)
  map_sup' := val_sup
  map_inf' := val_inf
  map_top' := val_top S
  map_bot' := val_bot S
  map_compl' := val_compl

/-- Definitional unfolding of `Ortholattice.Subalgebra.subtype`. -/
theorem subtype_def (S : Subalgebra L) : (S.subtype : S → L) = ((↑) : S → L) := by rfl

@[simp, norm_cast] lemma coe_subtype (S : Subalgebra L) : ⇑S.subtype = ((↑) : S → L) := by rfl

@[simp, grind =] lemma subtype_apply (S : Subalgebra L) (a : S) : S.subtype a = a := by rfl

/-- The canonical embedding `Ortholattice.Subalgebra.subtype` is injective. -/
theorem subtype_injective (S : Subalgebra L) : Function.Injective S.subtype :=
  Subtype.coe_injective

/-- Canonical injective ortholattice homomorphism from `S` into a larger subalgebra `T`. -/
def inclusion {S T : Subalgebra L} (h : S ≤ T) : Hom S T where
  toFun := Set.inclusion h
  map_sup' _ _ := rfl
  map_inf' _ _ := rfl
  map_top' := rfl
  map_bot' := rfl
  map_compl' _ := rfl

/-- Definitional unfolding of `Ortholattice.Subalgebra.inclusion`. -/
theorem inclusion_def {S T : Subalgebra L} (h : S ≤ T) :
    ⇑(inclusion h) = Set.inclusion h := by rfl

@[simp, norm_cast] lemma coe_inclusion {S T : Subalgebra L} (h : S ≤ T) :
    ⇑(inclusion h) = Set.inclusion h := by rfl

@[grind =] lemma inclusion_apply {S T : Subalgebra L} (h : S ≤ T) (a : S) :
    (inclusion h a : L) = a := by rfl

/-- The inclusion homomorphism `Ortholattice.Subalgebra.inclusion` is injective. -/
theorem inclusion_injective {S T : Subalgebra L} (h : S ≤ T) : Function.Injective (inclusion h) :=
  Set.inclusion_injective h

@[simp] lemma inclusion_rfl (S : Subalgebra L) : inclusion (le_refl S) = Hom.id S := by ext a; rfl

@[simp] lemma subtype_comp_inclusion {S T : Subalgebra L} (h : S ≤ T) :
    T.subtype.comp (inclusion h) = S.subtype := by ext a; rfl
end InducedStructure
section CompleteLatticeAndClosure
/-- Largest ortholattice subalgebra `⊤` with carrier `Set.univ`. -/
instance instTop : Top (Subalgebra L) where
  top :=
    { toSublattice := ⊤
      bot_mem' := trivial
      top_mem' := trivial
      compl_mem' _ _ := trivial }

/-- Smallest ortholattice subalgebra `⊥` with carrier `{⊥, ⊤}`. -/
instance instBot : Bot (Subalgebra L) where
  bot :=
    { carrier := {⊥, ⊤}
      supClosed' := isSubalgebra_pair_bot_top.supClosed
      infClosed' := isSubalgebra_pair_bot_top.infClosed
      bot_mem' := isSubalgebra_pair_bot_top.bot_mem
      top_mem' := isSubalgebra_pair_bot_top.top_mem
      compl_mem' _ ha := isSubalgebra_pair_bot_top.compl_mem ha }

/-- Binary intersection of ortholattice subalgebras. -/
instance instInf : Min (Subalgebra L) where
  min S T :=
    { toSublattice := S.toSublattice ⊓ T.toSublattice
      bot_mem' := ⟨S.bot_mem, T.bot_mem⟩
      top_mem' := ⟨S.top_mem, T.top_mem⟩
      compl_mem' _ ha := ⟨S.compl_mem ha.1, T.compl_mem ha.2⟩ }

/-- Arbitrary intersection of a set of ortholattice subalgebras. -/
instance instInfSet : InfSet (Subalgebra L) where
  sInf 𝒮 :=
    { carrier := ⋂ S ∈ 𝒮, (S : Set L)
      supClosed' := supClosed_iInter fun S ↦ supClosed_iInter fun _ ↦ S.supClosed'
      infClosed' := infClosed_iInter fun S ↦ infClosed_iInter fun _ ↦ S.infClosed'
      bot_mem' := Set.mem_iInter₂.mpr fun S _ ↦ S.bot_mem
      top_mem' := Set.mem_iInter₂.mpr fun S _ ↦ S.top_mem
      compl_mem' _ ha := Set.mem_iInter₂.mpr fun S hS ↦ S.compl_mem (Set.mem_iInter₂.mp ha S hS) }

/-- `Ortholattice.Subalgebra L` is inhabited by `⊥`. -/
instance instInhabited : Inhabited (Subalgebra L) := ⟨⊥⟩

@[simp, norm_cast] lemma coe_top : ((⊤ : Subalgebra L) : Set L) = Set.univ := rfl

@[simp, norm_cast] lemma coe_bot : ((⊥ : Subalgebra L) : Set L) = {⊥, ⊤} := rfl

@[simp, norm_cast] lemma coe_inf (S T : Subalgebra L) :
    ((S ⊓ T : Subalgebra L) : Set L) = (S : Set L) ∩ T := rfl

@[simp, norm_cast] lemma coe_sInf (𝒮 : Set (Subalgebra L)) :
    ((sInf 𝒮 : Subalgebra L) : Set L) = ⋂ S ∈ 𝒮, (S : Set L) := rfl

@[simp, norm_cast] lemma coe_iInf {ι : Sort*} (f : ι → Subalgebra L) :
    ((⨅ i, f i : Subalgebra L) : Set L) = ⋂ i, (f i : Set L) := by simp [iInf]

@[simp] lemma mem_top (a : L) : a ∈ (⊤ : Subalgebra L) := trivial

@[simp, grind =] lemma mem_bot {a : L} : a ∈ (⊥ : Subalgebra L) ↔ a = ⊥ ∨ a = ⊤ := Iff.rfl

@[simp, grind =] lemma mem_inf {S T : Subalgebra L} {a : L} :
    a ∈ S ⊓ T ↔ a ∈ S ∧ a ∈ T := Iff.rfl

@[simp, grind =] lemma mem_sInf {𝒮 : Set (Subalgebra L)} {a : L} :
    a ∈ sInf 𝒮 ↔ ∀ S ∈ 𝒮, a ∈ S := by rw [← SetLike.mem_coe, coe_sInf, Set.mem_iInter₂]; rfl

@[simp, grind =] lemma mem_iInf {ι : Sort*} {f : ι → Subalgebra L} {a : L} :
    a ∈ ⨅ i, f i ↔ ∀ i, a ∈ f i := by rw [← SetLike.mem_coe, coe_iInf, Set.mem_iInter]; rfl

/-- Complete lattice structure on `Ortholattice.Subalgebra L`. -/
instance instCompleteLattice : CompleteLattice (Subalgebra L) where
  bot := ⊥
  bot_le S _ ha := by rcases ha with rfl | rfl; exacts [S.bot_mem, S.top_mem]
  top := ⊤
  le_top _ _ _ := trivial
  inf := (· ⊓ ·)
  le_inf _ _ _ h₁ h₂ _ ha := ⟨h₁ ha, h₂ ha⟩
  inf_le_left _ _ _ := And.left
  inf_le_right _ _ _ := And.right
  __ := completeLatticeOfInf (Subalgebra L)
      fun _ ↦ IsGLB.of_image SetLike.coe_subset_coe isGLB_biInf

@[simp] lemma eq_top_iff {S : Subalgebra L} : S = ⊤ ↔ ∀ a : L, a ∈ S :=
  ⟨fun h a ↦ h ▸ mem_top a, fun h ↦ ext fun a ↦ ⟨fun _ ↦ trivial, fun _ ↦ h a⟩⟩

/-- The least ortholattice subalgebra of `L` containing a subset `s : Set L`. -/
def closure (s : Set L) : Subalgebra L := sInf {S : Subalgebra L | s ⊆ S}

/-- Definitional unfolding of `Ortholattice.Subalgebra.closure`. -/
theorem closure_def (s : Set L) : closure s = sInf {S : Subalgebra L | s ⊆ S} := by rfl

/-- An element belongs to `closure s` iff it belongs to every ortholattice subalgebra containing
`s`. -/
theorem mem_closure {s : Set L} {x : L} :
    x ∈ closure s ↔ ∀ ⦃S : Subalgebra L⦄, s ⊆ S → x ∈ S := by
  rw [closure_def, mem_sInf]; rfl

@[simp] lemma subset_closure (s : Set L) : s ⊆ closure s :=
  fun _ hx ↦ mem_closure.mpr fun _ hS ↦ hS hx

/-- Every element of `s` belongs to `Ortholattice.Subalgebra.closure s`. -/
theorem mem_closure_of_mem {s : Set L} {x : L} (hx : x ∈ s) : x ∈ closure s := subset_closure s hx

@[simp] lemma closure_le {s : Set L} {S : Subalgebra L} : closure s ≤ S ↔ s ⊆ S :=
  ⟨(subset_closure s).trans, fun h ↦ sInf_le h⟩

/-- `Ortholattice.Subalgebra.closure` is monotone with respect to subset inclusion. -/
theorem closure_mono {s t : Set L} (hst : s ⊆ t) : closure s ≤ closure t :=
  closure_le.mpr (hst.trans (subset_closure t))

@[simp] lemma closure_coe (S : Subalgebra L) : closure (S : Set L) = S :=
  le_antisymm (closure_le.mpr Set.Subset.rfl) (subset_closure (S : Set L))

/-- Galois insertion between `Ortholattice.Subalgebra.closure` and coercion to `Set L`. -/
def gi : GaloisInsertion (@closure L _) (↑) where
  choice s hs := (closure s).copy s (Set.Subset.antisymm hs (subset_closure s)).symm
  gc _ _ := closure_le
  le_l_u S := subset_closure (S : Set L)
  choice_eq s hs := copy_eq (closure s) s (Set.Subset.antisymm hs (subset_closure s)).symm

/-- Structural induction principle for membership in `Ortholattice.Subalgebra.closure s`. -/
@[elab_as_elim]
theorem closure_induction {s : Set L} {p : (x : L) → x ∈ closure s → Prop}
    (mem : ∀ x (hx : x ∈ s), p x (mem_closure_of_mem hx))
    (top : p ⊤ (closure s).top_mem) (bot : p ⊥ (closure s).bot_mem)
    (sup : ∀ x y hx hy, p x hx → p y hy → p (x ⊔ y) ((closure s).sup_mem hx hy))
    (inf : ∀ x y hx hy, p x hx → p y hy → p (x ⊓ y) ((closure s).inf_mem hx hy))
    (compl : ∀ x hx, p x hx → p xᶜ ((closure s).compl_mem hx))
    {x : L} (hx : x ∈ closure s) : p x hx := by
  let P : Subalgebra L := ofSet {z : L | ∃ hz : z ∈ closure s, p z hz}
    ⟨⟨(closure s).top_mem, top⟩, ⟨(closure s).bot_mem, bot⟩,
      fun _ _ ⟨ha, pa⟩ ⟨hb, pb⟩ ↦ ⟨(closure s).sup_mem ha hb, sup _ _ ha hb pa pb⟩,
      fun _ _ ⟨ha, pa⟩ ⟨hb, pb⟩ ↦ ⟨(closure s).inf_mem ha hb, inf _ _ ha hb pa pb⟩,
      fun _ ⟨ha, pa⟩ ↦ ⟨(closure s).compl_mem ha, compl _ ha pa⟩⟩
  exact ((closure_le (S := P)).mpr (fun y hy ↦ ⟨mem_closure_of_mem hy, mem y hy⟩) hx).2

/-- Preimage of an `Ortholattice.Subalgebra M` along an `Ortholattice.Hom L M`. -/
def comap (f : Hom L M) (T : Subalgebra M) : Subalgebra L where
  carrier := f ⁻¹' T
  supClosed' := T.supClosed'.preimage f
  infClosed' := T.infClosed'.preimage f
  bot_mem' := by rw [Set.mem_preimage, map_bot]; exact T.bot_mem
  top_mem' := by rw [Set.mem_preimage, map_top]; exact T.top_mem
  compl_mem' _ ha := by rw [Set.mem_preimage, HomClass.map_compl]; exact T.compl_mem ha

/-- Definitional unfolding of `Ortholattice.Subalgebra.comap`. -/
theorem comap_def (f : Hom L M) (T : Subalgebra M) : (T.comap f : Set L) = f ⁻¹' T := by rfl

@[simp, norm_cast] lemma coe_comap (f : Hom L M) (T : Subalgebra M) :
    (T.comap f : Set L) = f ⁻¹' T := by rfl

@[simp, grind =] lemma mem_comap {f : Hom L M} {T : Subalgebra M} {a : L} :
    a ∈ T.comap f ↔ f a ∈ T := by rfl

/-- `Ortholattice.Subalgebra.comap f` is monotone. -/
theorem comap_mono (f : Hom L M) : Monotone (comap f) := fun _ _ h ↦ Set.preimage_mono h

@[simp] lemma comap_id (S : Subalgebra L) : S.comap (Hom.id L) = S := coe_inj.mp (by rfl)

@[simp] lemma comap_comap (U : Subalgebra N) (g : Hom M N) (f : Hom L M) :
    (U.comap g).comap f = U.comap (g.comp f) := coe_inj.mp (by rfl)

/-- Direct image of an `Ortholattice.Subalgebra L` along an `Ortholattice.Hom L M`. -/
def map (f : Hom L M) (S : Subalgebra L) : Subalgebra M where
  carrier := f '' S
  supClosed' := S.supClosed'.image f
  infClosed' := S.infClosed'.image f
  bot_mem' := ⟨⊥, S.bot_mem, map_bot f⟩
  top_mem' := ⟨⊤, S.top_mem, map_top f⟩
  compl_mem' := by rintro _ ⟨a, ha, rfl⟩; exact ⟨aᶜ, S.compl_mem ha, HomClass.map_compl f a⟩

/-- Definitional unfolding of `Ortholattice.Subalgebra.map`. -/
theorem map_def (f : Hom L M) (S : Subalgebra L) : (S.map f : Set M) = f '' S := by rfl

@[simp, norm_cast] lemma coe_map (f : Hom L M) (S : Subalgebra L) :
    (S.map f : Set M) = f '' S := by rfl

@[simp, grind =] lemma mem_map {f : Hom L M} {S : Subalgebra L} {b : M} :
    b ∈ S.map f ↔ ∃ a ∈ S, f a = b := by rfl

/-- Mapping a member of `S` along `f` produces a member of `S.map f`. -/
theorem mem_map_of_mem (f : Hom L M) {S : Subalgebra L} {a : L} (ha : a ∈ S) :
    f a ∈ S.map f := Set.mem_image_of_mem f ha

/-- `Ortholattice.Subalgebra.map f` is monotone. -/
theorem map_mono (f : Hom L M) : Monotone (map f) := fun _ _ h ↦ Set.image_mono h

@[simp] lemma map_id (S : Subalgebra L) : S.map (Hom.id L) = S :=
  coe_inj.mp (Set.image_id (S : Set L))

@[simp] lemma map_map (g : Hom M N) (f : Hom L M) (S : Subalgebra L) :
    (S.map f).map g = S.map (g.comp f) := coe_inj.mp (Set.image_image g f (S : Set L))

/-- Equivalence characterizing the adjunction between `map f` and `comap f`. -/
theorem map_le_iff_le_comap {f : Hom L M} {S : Subalgebra L} {T : Subalgebra M} :
    S.map f ≤ T ↔ S ≤ T.comap f := Set.image_subset_iff

/-- Galois connection between `Ortholattice.Subalgebra.map f` and
`Ortholattice.Subalgebra.comap f`. -/
theorem gc_map_comap (f : Hom L M) : GaloisConnection (map f) (comap f) :=
  fun _ _ ↦ map_le_iff_le_comap

@[simp] lemma map_bot (f : Hom L M) : (⊥ : Subalgebra L).map f = ⊥ := (gc_map_comap f).l_bot

/-- Direct image preserves binary joins of ortholattice subalgebras. -/
theorem map_sup (f : Hom L M) (S T : Subalgebra L) : (S ⊔ T).map f = S.map f ⊔ T.map f :=
  (gc_map_comap f).l_sup

/-- Direct image preserves arbitrary suprema of ortholattice subalgebras. -/
theorem map_iSup {ι : Sort*} (f : Hom L M) (S : ι → Subalgebra L) :
    (⨆ i, S i).map f = ⨆ i, (S i).map f := (gc_map_comap f).l_iSup

@[simp] lemma comap_top (f : Hom L M) : (⊤ : Subalgebra M).comap f = ⊤ := (gc_map_comap f).u_top

/-- Preimage preserves binary intersections of ortholattice subalgebras. -/
theorem comap_inf (f : Hom L M) (S T : Subalgebra M) : (S ⊓ T).comap f = S.comap f ⊓ T.comap f :=
  (gc_map_comap f).u_inf

/-- Preimage preserves arbitrary intersections of ortholattice subalgebras. -/
theorem comap_iInf {ι : Sort*} (f : Hom L M) (T : ι → Subalgebra M) :
    (⨅ i, T i).comap f = ⨅ i, (T i).comap f := (gc_map_comap f).u_iInf

/-- Direct image of a generated ortholattice subalgebra equals the subalgebra generated by the
image. -/
theorem map_closure (f : Hom L M) (s : Set L) : (closure s).map f = closure (f '' s) :=
  le_antisymm
    (by
      rw [map_le_iff_le_comap, closure_le, coe_comap, ← Set.image_subset_iff]
      exact subset_closure _)
    (by rw [closure_le, coe_map]; exact Set.image_mono (subset_closure s))

/-- A surjective ortholattice homomorphism maps `⊤` onto `⊤`. -/
theorem map_top_of_surjective {f : Hom L M} (hf : Function.Surjective f) :
    (⊤ : Subalgebra L).map f = ⊤ := coe_inj.mp (by simp [hf.range_eq])

end CompleteLatticeAndClosure
end Subalgebra
namespace Hom
/-- The set-theoretic image of a generated ortholattice subalgebra under an `Ortholattice.Hom`
equals the carrier of the subalgebra generated by the image of the generators. -/
theorem image_closure (f : Hom L M) (s : Set L) :
    f '' (Subalgebra.closure s : Set L) = (Subalgebra.closure (f '' s) : Set M) := by
  rw [← Subalgebra.coe_map, Subalgebra.map_closure]

/-- Range of an `Ortholattice.Hom L M` as an `Ortholattice.Subalgebra M`. -/
def range (f : Hom L M) : Subalgebra M := (⊤ : Subalgebra L).map f

/-- Definitional unfolding of `Ortholattice.Hom.range`. -/
theorem range_def (f : Hom L M) : f.range = (⊤ : Subalgebra L).map f := by rfl

@[simp, norm_cast] lemma coe_range (f : Hom L M) : (f.range : Set M) = Set.range f := by
  rw [range_def, Subalgebra.coe_map, Subalgebra.coe_top, Set.image_univ]

@[simp, grind =] lemma mem_range {f : Hom L M} {b : M} : b ∈ f.range ↔ ∃ a : L, f a = b := by
  rw [← SetLike.mem_coe, coe_range, Set.mem_range]

/-- Corestriction of an `Ortholattice.Hom L M` onto its range subalgebra `f.range`. -/
def rangeRestrict (f : Hom L M) : Hom L f.range where
  toFun a := ⟨f a, mem_range.mpr ⟨a, rfl⟩⟩
  map_sup' a b := Subtype.ext (map_sup f a b)
  map_inf' a b := Subtype.ext (map_inf f a b)
  map_top' := Subtype.ext (map_top f)
  map_bot' := Subtype.ext (map_bot f)
  map_compl' a := Subtype.ext (HomClass.map_compl f a)

/-- Definitional unfolding of `Ortholattice.Hom.rangeRestrict`. -/
theorem rangeRestrict_def (f : Hom L M) (a : L) : (f.rangeRestrict a : M) = f a := by rfl

@[simp, norm_cast] lemma coe_rangeRestrict (f : Hom L M) (a : L) :
    (f.rangeRestrict a : M) = f a := by rfl

@[grind =] lemma rangeRestrict_apply (f : Hom L M) (a : L) :
    f.rangeRestrict a = ⟨f a, mem_range.mpr ⟨a, rfl⟩⟩ := by rfl

/-- Corestriction `Ortholattice.Hom.rangeRestrict` onto `f.range` is surjective. -/
theorem rangeRestrict_surjective (f : Hom L M) : Function.Surjective f.rangeRestrict :=
  fun ⟨_, hb⟩ ↦ let ⟨a, ha⟩ := mem_range.mp hb; ⟨a, Subtype.ext ha⟩
end Hom
/-! ### Iterative generation stages and countability -/
namespace Subalgebra
section StageCountable

/-- Iterative finitary generation stages `stage s n` for the ortholattice subalgebra generated by
`s : Set L`: stage `0` adjoins `{⊥, ⊤}` to `s`, and stage `n + 1` closes stage `n` under `ᶜ`,
binary joins `⊔`, and binary meets `⊓`. -/
def stage (s : Set L) : ℕ → Set L
  | 0 => s ∪ {⊥, ⊤}
  | n + 1 =>
      stage s n ∪ (Compl.compl '' stage s n) ∪
        Set.image2 (· ⊔ ·) (stage s n) (stage s n) ∪
        Set.image2 (· ⊓ ·) (stage s n) (stage s n)

/-- Base stage `stage s 0 = s ∪ {⊥, ⊤}`. -/
theorem stage_zero (s : Set L) : stage s 0 = s ∪ {⊥, ⊤} := by rfl

/-- Successor stage unfolding `stage s (n + 1)`. -/
theorem stage_succ (s : Set L) (n : ℕ) :
    stage s (n + 1) =
      stage s n ∪ (Compl.compl '' stage s n) ∪
        Set.image2 (· ⊔ ·) (stage s n) (stage s n) ∪
        Set.image2 (· ⊓ ·) (stage s n) (stage s n) := by rfl

/-- Every generator belongs to `stage s 0`. -/
theorem subset_stage_zero (s : Set L) : s ⊆ stage s 0 := by
  rw [stage_zero]; exact Set.subset_union_left

/-- `⊥` belongs to `stage s 0`. -/
theorem bot_mem_stage_zero (s : Set L) : (⊥ : L) ∈ stage s 0 := by
  rw [stage_zero]; exact Or.inr (Or.inl rfl)

/-- `⊤` belongs to `stage s 0`. -/
theorem top_mem_stage_zero (s : Set L) : (⊤ : L) ∈ stage s 0 := by
  rw [stage_zero]; exact Or.inr (Or.inr rfl)

/-- Single-step inclusion `stage s n ⊆ stage s (n + 1)`. -/
theorem stage_mono_step (s : Set L) (n : ℕ) : stage s n ⊆ stage s (n + 1) := by
  rw [stage_succ]
  exact Set.subset_union_left.trans (Set.subset_union_left.trans Set.subset_union_left)

/-- Monotonicity of iterative generation stages `m ≤ n → stage s m ⊆ stage s n`. -/
theorem stage_mono (s : Set L) {m n : ℕ} (hmn : m ≤ n) : stage s m ⊆ stage s n := by
  induction hmn with
  | refl => exact Set.Subset.rfl
  | step _ ih => exact ih.trans (stage_mono_step s _)

/-- Every finite generation stage `stage s n` is contained in `closure s`. -/
theorem stage_subset_closure (s : Set L) (n : ℕ) : stage s n ⊆ (closure s : Set L) := by
  induction n with
  | zero =>
    rw [stage_zero]
    refine Set.union_subset (subset_closure s) ?_
    rintro x (rfl | rfl)
    · exact (closure s).bot_mem
    · exact (closure s).top_mem
  | succ n ih =>
    rw [stage_succ]
    refine Set.union_subset (Set.union_subset (Set.union_subset ih ?_) ?_) ?_
    · rintro _ ⟨a, ha, rfl⟩; exact (closure s).compl_mem (ih ha)
    · rintro _ ⟨a, ha, b, hb, rfl⟩; exact (closure s).sup_mem (ih ha) (ih hb)
    · rintro _ ⟨a, ha, b, hb, rfl⟩; exact (closure s).inf_mem (ih ha) (ih hb)

/-- The countable union `⋃ n : ℕ, stage s n` is an ortholattice subalgebra carrier. -/
theorem isSubalgebra_iUnion_stage (s : Set L) : IsSubalgebra (⋃ n : ℕ, stage s n) := by
  refine ⟨Set.mem_iUnion.mpr ⟨0, top_mem_stage_zero s⟩,
    Set.mem_iUnion.mpr ⟨0, bot_mem_stage_zero s⟩, ?_, ?_, ?_⟩
  · intro a b ha hb
    rcases Set.mem_iUnion.mp ha with ⟨m, hm⟩
    rcases Set.mem_iUnion.mp hb with ⟨k, hk⟩
    refine Set.mem_iUnion.mpr ⟨max m k + 1, ?_⟩
    rw [stage_succ]
    exact Or.inl (Or.inr
      ⟨a, stage_mono s (le_max_left m k) hm, b, stage_mono s (le_max_right m k) hk, rfl⟩)
  · intro a b ha hb
    rcases Set.mem_iUnion.mp ha with ⟨m, hm⟩
    rcases Set.mem_iUnion.mp hb with ⟨k, hk⟩
    refine Set.mem_iUnion.mpr ⟨max m k + 1, ?_⟩
    rw [stage_succ]
    exact Or.inr
      ⟨a, stage_mono s (le_max_left m k) hm, b, stage_mono s (le_max_right m k) hk, rfl⟩
  · intro a ha
    rcases Set.mem_iUnion.mp ha with ⟨n, hn⟩
    refine Set.mem_iUnion.mpr ⟨n + 1, ?_⟩
    rw [stage_succ]; exact Or.inl (Or.inl (Or.inr ⟨a, hn, rfl⟩))

/-- The carrier of `Ortholattice.Subalgebra.closure s` equals the countable union of its finitary
generation stages `⋃ n : ℕ, stage s n`. -/
theorem closure_eq_iUnion_stage (s : Set L) : (closure s : Set L) = ⋃ n : ℕ, stage s n := by
  refine Set.Subset.antisymm ?_ (Set.iUnion_subset (stage_subset_closure s))
  let S : Subalgebra L := ofSet (⋃ n : ℕ, stage s n) (isSubalgebra_iUnion_stage s)
  exact (closure_le (S := S)).mpr fun x hx ↦ Set.mem_iUnion.mpr ⟨0, subset_stage_zero s hx⟩

/-- Every stage `stage s n` built from a countable generator set `s` is countable. -/
theorem countable_stage {s : Set L} (hs : s.Countable) (n : ℕ) : (stage s n).Countable := by
  induction n with
  | zero =>
    rw [stage_zero]; exact hs.union ((Set.countable_singleton (⊤ : L)).insert (⊥ : L))
  | succ n ih =>
    rw [stage_succ]
    exact ((ih.union (ih.image Compl.compl)).union (ih.image2 ih (· ⊔ ·))).union
      (ih.image2 ih (· ⊓ ·))

/-- Any countable subset `s : Set L` generates a countable ortholattice subalgebra `closure s`. -/
theorem countable_closure {s : Set L} (hs : s.Countable) : (closure s : Set L).Countable := by
  rw [closure_eq_iUnion_stage]; exact Set.countable_iUnion (countable_stage hs)

/-- Subtype form of `countable_closure`: `closure s` is a `Countable` type whenever `s` is
countable. -/
theorem countable_closure_subtype {s : Set L} (hs : s.Countable) : Countable (closure s) :=
  (countable_closure hs).to_subtype

end StageCountable
end Subalgebra
end SubalgebraDefs

/-! ### Commutants and centralizers in orthomodular lattices -/

section CommutantAndCentralizer

variable {L : Type*} [ComplOrthomodularLattice L]

/-- The **commutant** of `c : L` in an orthomodular lattice `L`: the ortholattice subalgebra
`{x : L | Commutes x c}` of elements compatible with `c`. -/
def commutant (c : L) : Subalgebra L where
  carrier := {x : L | Commutes x c}
  supClosed' _ ha _ hb := Commutes.sup_left ha hb
  infClosed' _ ha _ hb := Commutes.inf_left ha hb
  bot_mem' := Commutes.bot_left c
  top_mem' := Commutes.top_left c
  compl_mem' _ ha := Commutes.compl_left ha

/-- Definitional unfolding of the carrier of `Ortholattice.commutant`. -/
theorem commutant_def (c : L) : (commutant c : Set L) = {x : L | Commutes x c} := by rfl

@[simp, norm_cast] lemma coe_commutant (c : L) :
    (commutant c : Set L) = {x : L | Commutes x c} := by rfl

/-- Membership characterization for `Ortholattice.commutant c`. -/
@[simp, grind =] theorem mem_commutant_iff {c x : L} : x ∈ commutant c ↔ Commutes x c := by rfl

/-- Every element belongs to its own commutant. -/
theorem mem_commutant_self (c : L) : c ∈ commutant c := Commutes.refl c

/-- Every element's orthocomplement belongs to its commutant. -/
theorem mem_commutant_compl_self (c : L) : cᶜ ∈ commutant c := (Commutes.refl c).compl_left

/-- Replacing `c` by `cᶜ` does not change `Ortholattice.commutant`. -/
@[simp] theorem commutant_compl (c : L) : commutant cᶜ = commutant c := by
  ext x; exact commutes_compl_right_iff

/-- Membership in `commutant c` yields compatibility `Commutes x c`. -/
theorem commutes_of_mem_commutant {c x : L} (hx : x ∈ commutant c) : Commutes x c := hx

/-- Symmetry of commutant membership in an orthomodular lattice. -/
theorem mem_commutant_comm {c x : L} : x ∈ commutant c ↔ c ∈ commutant x := commutes_comm

/-- For `x ∈ commutant c`, the Sasaki projection `sasakiProj x c` reduces to `x ⊓ c`. -/
theorem sasakiProj_eq_inf_of_mem_commutant {c x : L} (hx : x ∈ commutant c) :
    sasakiProj x c = x ⊓ c := commutes_iff_sasakiProj_eq_inf.mp hx

/-- For `x ∈ commutant c`, the Sasaki projection `sasakiProj c x` reduces to `c ⊓ x`. -/
theorem sasakiProj_right_eq_inf_of_mem_commutant {c x : L} (hx : x ∈ commutant c) :
    sasakiProj c x = c ⊓ x := commutes_iff_sasakiProj_eq_inf.mp hx.symm

/-- Corner decomposition of the commutant in an orthomodular lattice: `x ∈ commutant c` if and
only if `x = u ⊔ v` for some `u ≤ c` and `v ≤ cᶜ`. -/
theorem mem_commutant_iff_exists_le {c x : L} :
    x ∈ commutant c ↔ ∃ u v : L, u ≤ c ∧ v ≤ cᶜ ∧ x = u ⊔ v := by
  constructor
  · intro hx; exact ⟨x ⊓ c, x ⊓ cᶜ, inf_le_right, inf_le_right, commutes_iff.mp hx⟩
  · rintro ⟨u, v, hu, hv, rfl⟩
    exact Commutes.sup_left (Commutes.of_le hu) (commutes_compl_right_iff.mp (Commutes.of_le hv))

/-- The **centralizer** of a subset `M : Set L` in an orthomodular lattice `L`: the intersection
`⨅ m ∈ M, commutant m` of the commutants of all elements of `M`. -/
def centralizer (M : Set L) : Subalgebra L := ⨅ m ∈ M, commutant m

/-- Definitional unfolding of `Ortholattice.centralizer`. -/
theorem centralizer_def (M : Set L) : centralizer M = ⨅ m ∈ M, commutant m := by rfl

/-- Membership characterization for `Ortholattice.centralizer M`. -/
@[simp, grind =] theorem mem_centralizer_iff {M : Set L} {z : L} :
    z ∈ centralizer M ↔ ∀ m ∈ M, Commutes z m := by rw [centralizer_def]; simp

/-- `Ortholattice.centralizer` is antitone with respect to set inclusion. -/
theorem centralizer_antitone : Antitone (centralizer (L := L)) := by
  intro s t hst z hz; rw [mem_centralizer_iff] at hz ⊢; exact fun m hm ↦ hz m (hst hm)

/-- `z ∈ centralizer M` if and only if `M ⊆ commutant z`. -/
theorem mem_centralizer_iff_subset_commutant {M : Set L} {z : L} :
    z ∈ centralizer M ↔ M ⊆ commutant z := by
  rw [mem_centralizer_iff]; exact ⟨fun h m hm ↦ (h m hm).symm, fun h m hm ↦ (h hm).symm⟩

/-- `z ∈ centralizer M` if and only if `Subalgebra.closure M ≤ commutant z`. -/
theorem mem_centralizer_iff_closure_le_commutant {M : Set L} {z : L} :
    z ∈ centralizer M ↔ Subalgebra.closure M ≤ commutant z :=
  mem_centralizer_iff_subset_commutant.trans Subalgebra.closure_le.symm

/-- Taking the centralizer of `Subalgebra.closure M` yields the same ortholattice subalgebra as
taking the centralizer of `M`. -/
theorem centralizer_closure (M : Set L) :
    centralizer (Subalgebra.closure M : Set L) = centralizer M := by
  ext z
  rw [mem_centralizer_iff_closure_le_commutant, Subalgebra.closure_coe,
    ← mem_centralizer_iff_closure_le_commutant]

/-- Membership invariance of `centralizer` under passing to `Subalgebra.closure M`. -/
theorem mem_centralizer_closure_iff {M : Set L} {z : L} :
    z ∈ centralizer (Subalgebra.closure M : Set L) ↔ z ∈ centralizer M := by
  rw [centralizer_closure]

/-- The centralizer of the empty set is the entire orthomodular lattice `⊤`. -/
@[simp] theorem centralizer_empty : centralizer (∅ : Set L) = ⊤ := by ext z; simp

/-- The centralizer of a singleton `{c}` equals `commutant c`. -/
@[simp] theorem centralizer_singleton (c : L) : centralizer ({c} : Set L) = commutant c := by
  ext z; simp

end CommutantAndCentralizer

/-! ### Non-degenerate concrete witnesses -/

section ConcreteWitnesses

/-- Positive witness in the six-element benzene ortholattice `BenzeneO6`: the four-element proper
subset `{.bot, .a, .aCompl, .top}` satisfies `Ortholattice.IsSubalgebra`. -/
theorem isSubalgebra_benzeneO6_four :
    IsSubalgebra ({BenzeneO6.bot, BenzeneO6.a, BenzeneO6.aCompl,
      BenzeneO6.top} : Set BenzeneO6) := by
  refine ⟨by decide, by decide, ?_, ?_, ?_⟩
  · rintro x y (rfl | rfl | rfl | rfl) (rfl | rfl | rfl | rfl) <;> decide
  · rintro x y (rfl | rfl | rfl | rfl) (rfl | rfl | rfl | rfl) <;> decide
  · rintro x (rfl | rfl | rfl | rfl) <;> decide

/-- Negative witness in `BenzeneO6`: the four-element chain `{.bot, .a, .bCompl, .top}` contains
`⊥` and `⊤` and is closed under `⊔` and `⊓`, yet fails `IsSubalgebra` since `aᶜ = aCompl` lies
outside it. -/
theorem not_isSubalgebra_benzeneO6_chain :
    ¬ IsSubalgebra
      ({BenzeneO6.bot, BenzeneO6.a, BenzeneO6.bCompl, BenzeneO6.top} : Set BenzeneO6) := by
  intro h
  have hc : BenzeneO6.aᶜ ∈
      ({BenzeneO6.bot, BenzeneO6.a, BenzeneO6.bCompl, BenzeneO6.top} : Set BenzeneO6) :=
    h.compl_mem (by simp)
  revert hc; decide

/-- Concrete subalgebra closure witness in `BenzeneO6`: `{BenzeneO6.a}` generates the proper
four-element subalgebra `{.bot, .a, .aCompl, .top}`. -/
theorem closure_singleton_a_benzeneO6 :
    (Subalgebra.closure ({BenzeneO6.a} : Set BenzeneO6) : Set BenzeneO6) =
      {BenzeneO6.bot, BenzeneO6.a, BenzeneO6.aCompl, BenzeneO6.top} := by
  let S : Subalgebra BenzeneO6 :=
    Subalgebra.ofSet {BenzeneO6.bot, BenzeneO6.a, BenzeneO6.aCompl, BenzeneO6.top}
      isSubalgebra_benzeneO6_four
  refine Set.Subset.antisymm ?_ ?_
  · exact (Subalgebra.closure_le (S := S)).mpr fun _ hx ↦ by
      simp only [Set.mem_singleton_iff] at hx; simp [S, hx]
  · have ha : BenzeneO6.a ∈ Subalgebra.closure ({BenzeneO6.a} : Set BenzeneO6) :=
      Subalgebra.mem_closure_of_mem (Set.mem_singleton BenzeneO6.a)
    rintro x (rfl | rfl | rfl | rfl)
    · exact (Subalgebra.closure _).bot_mem
    · exact ha
    · exact (Subalgebra.closure _).compl_mem ha
    · exact (Subalgebra.closure _).top_mem

private lemma inner_single_euclFin2 (i j : Fin 2) :
    inner ℝ (EuclideanSpace.single (𝕜 := ℝ) i 1) (EuclideanSpace.single (𝕜 := ℝ) j 1) =
      if i = j then (1 : ℝ) else 0 := by
  simpa using (orthonormal_iff_ite.mp
    (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 2)) i j)

/-- Positive commutant witness in `ClosedSubmodule ℝ (EuclideanSpace ℝ (Fin 2))`: the coordinate
line `ℝ ∙ e₁` belongs to `Ortholattice.commutant (ofSubmodule (ℝ ∙ e₀))` and is nontrivial
(`≠ ⊥`, `≠ ⊤`). -/
theorem mem_commutant_ortho_closedSubmodule_euclideanFin2 :
    let e₀ := EuclideanSpace.single (𝕜 := ℝ) (0 : Fin 2) 1
    let e₁ := EuclideanSpace.single (𝕜 := ℝ) (1 : Fin 2) 1
    let L₀ := ClosedSubmodule.ofSubmodule (ℝ ∙ e₀)
    let L₁ := ClosedSubmodule.ofSubmodule (ℝ ∙ e₁)
    L₁ ∈ commutant L₀ ∧ L₁ ≠ ⊥ ∧ L₁ ≠ ⊤ := by
  intro e₀ e₁ L₀ L₁
  have h01 : inner ℝ e₀ e₁ = 0 := by simpa [e₀, e₁] using inner_single_euclFin2 0 1
  have h00 : inner ℝ e₀ e₀ = 1 := by simp [e₀]
  have h11 : inner ℝ e₁ e₁ = 1 := by simp [e₁]
  have hle : L₁ ≤ L₀ᶜ := by
    intro x hx; rw [ClosedSubmodule.mem_compl_iff]; intro u hu
    rcases Submodule.mem_span_singleton.mp hx with ⟨r, rfl⟩
    rcases Submodule.mem_span_singleton.mp hu with ⟨s, rfl⟩
    rw [inner_smul_left, inner_smul_right, h01, mul_zero, mul_zero]
  have hmem : L₁ ∈ commutant L₀ := commutes_compl_right_iff.mp (Commutes.of_le hle)
  have hneBot : L₁ ≠ ⊥ := by
    intro hbot
    have he1 : e₁ ∈ L₁ := Submodule.mem_span_singleton_self e₁
    rw [hbot, ClosedSubmodule.mem_bot] at he1
    have h0 : inner ℝ e₁ e₁ = 0 := by rw [he1, inner_zero_right]
    exact one_ne_zero (h11.symm.trans h0)
  have hneTop : L₁ ≠ ⊤ := by
    intro htop
    have he0 : e₀ ∈ L₁ := by rw [htop]; trivial
    rcases Submodule.mem_span_singleton.mp he0 with ⟨c, hc⟩
    have h0 : inner ℝ e₀ (c • e₁) = 0 := by rw [inner_smul_right, h01, mul_zero]
    rw [hc, h00] at h0; exact one_ne_zero h0
  exact ⟨hmem, hneBot, hneTop⟩

/-- Negative commutant witness in `ClosedSubmodule ℝ (EuclideanSpace ℝ (Fin 2))`:
the diagonal line `ℝ ∙ (e₀ + e₁)` fails to commute with `ℝ ∙ e₀`, so `commutant L₀ ≠ ⊤`. -/
theorem not_mem_commutant_diag_closedSubmodule_euclideanFin2 :
    let e₀ := EuclideanSpace.single (𝕜 := ℝ) (0 : Fin 2) 1
    let e₁ := EuclideanSpace.single (𝕜 := ℝ) (1 : Fin 2) 1
    let L₀ := ClosedSubmodule.ofSubmodule (ℝ ∙ e₀)
    let Ldiag := ClosedSubmodule.ofSubmodule (ℝ ∙ (e₀ + e₁))
    Ldiag ∉ commutant L₀ ∧ commutant L₀ ≠ ⊤ := by
  intro e₀ e₁ L₀ Ldiag
  have h00 : inner ℝ e₀ e₀ = 1 := by simp [e₀]
  have h11 : inner ℝ e₁ e₁ = 1 := by simp [e₁]
  have h01 : inner ℝ e₀ e₁ = 0 := by simpa [e₀, e₁] using inner_single_euclFin2 0 1
  have h10 : inner ℝ e₁ e₀ = 0 := by simpa [e₀, e₁] using inner_single_euclFin2 1 0
  have hnot : Ldiag ∉ commutant L₀ := by
    intro hcomm
    have hinf0 : Ldiag ⊓ L₀ = ⊥ := by
      rw [eq_bot_iff]; intro v hv
      rcases Submodule.mem_span_singleton.mp hv.1 with ⟨c, rfl⟩
      rcases Submodule.mem_span_singleton.mp hv.2 with ⟨d, hd⟩
      have h1 : inner ℝ e₁ (c • (e₀ + e₁)) = c := by
        rw [inner_smul_right, inner_add_right, h10, h11, zero_add, mul_one]
      have h2 : inner ℝ e₁ (c • (e₀ + e₁)) = 0 := by
        rw [← hd, inner_smul_right, h10, mul_zero]
      simp [h1.symm.trans h2]
    have hinfc : Ldiag ⊓ L₀ᶜ = ⊥ := by
      rw [eq_bot_iff]; intro v hv
      rcases Submodule.mem_span_singleton.mp hv.1 with ⟨c, rfl⟩
      have hvorth := (ClosedSubmodule.mem_compl_iff.mp hv.2) e₀
        (Submodule.mem_span_singleton_self e₀)
      have h1 : inner ℝ e₀ (c • (e₀ + e₁)) = c := by
        rw [inner_smul_right, inner_add_right, h00, h01, add_zero, mul_one]
      simp [h1.symm.trans hvorth]
    have hdecomp : Ldiag = (Ldiag ⊓ L₀) ⊔ (Ldiag ⊓ L₀ᶜ) := commutes_iff.mp hcomm
    rw [hinf0, hinfc, bot_sup_eq] at hdecomp
    have hdiagMem : e₀ + e₁ ∈ Ldiag := Submodule.mem_span_singleton_self (e₀ + e₁)
    rw [hdecomp, ClosedSubmodule.mem_bot] at hdiagMem
    have h0 : inner ℝ e₀ (e₀ + e₁) = 0 := by rw [hdiagMem, inner_zero_right]
    rw [inner_add_right, h00, h01, add_zero] at h0; exact one_ne_zero h0
  exact ⟨hnot, fun htop ↦ hnot (htop ▸ Subalgebra.mem_top Ldiag)⟩

end ConcreteWitnesses

end Ortholattice
