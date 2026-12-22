module

public import PaperLib.Order.BooleanAlgebra.StoneDuality
public import PaperLib.Order.Lattice.DistribJoinSemilattice
public import PaperLib.Topology.Separation.Semiregular
public import PaperLib.Topology.Sets.RegularClosed

/-!
# Boolean Contact Algebras, Clans, and the Dimov–Vakarelov Topological Representation Theorem

This module develops Boolean contact algebras in the sense of Dimov–Vakarelov (`ContactRel`,
`IsContactAlgebra`), canonical topological and relational models (`TopologicalSpace.RegularCloseds`,
`Set.OverlapContact`, `RelContact`), contact clans (`ContactClan`) on bounded join-semilattices
with contact, the clan topology on `ContactClan B`, and a self-contained proof in Lean with standard
axioms of the Dimov–Vakarelov (2006) Topological Representation Theorem: every Boolean contact
algebra `(B, C)` embeds as a Boolean subalgebra with preserved contact into the topological contact
algebra `TopologicalSpace.RegularCloseds X` of a compact, semiregular, $T_0$ topological space `X`.

To prevent typeclass diamonds on `Set W` between overlap contact (`(a ∩ b).Nonempty`) and general
relational contact (`∃ x ∈ a, ∃ y ∈ b, r x y`), `ContactRel.overlap W` and `ContactRel.rel r` are
provided as `@[instance_reducible] def`s rather than global instances on `Set W`, whereas
`TopologicalSpace.RegularCloseds X` carries its canonical global `ContactRel` and
`IsContactAlgebra` instances.

## Main declarations

- `ContactRel`, `IsContactAlgebra`, `IsContactAlgebra.isContactAlgebra_iff`,
  `IsContactAlgebra.of_orderIso`: contact relation typeclass and the five Boolean contact algebra
  axioms `(C1)–(C5)` together with derived monotonicity, symmetry, join-distributivity, and
  order-isomorphism transport.
- `TopologicalSpace.RegularCloseds.instContactRel`,
  `TopologicalSpace.RegularCloseds.instIsContactAlgebra`: canonical topological contact algebra on
  `TopologicalSpace.RegularCloseds X`.
- `Set.OverlapContact`, `RelContact`, `ContactRel.overlap`, `ContactRel.rel`,
  `Set.isContactAlgebra_rel`, `Set.isContactAlgebra_overlap`: relational and overlap contact algebra
  structures on `Set W`.
- `ContactClan`, `ContactClan.instSetLike`, `StoneSpectrum.toContactClan`,
  `IsContactAlgebra.exists_clan_mem_of_contact`: contact clans on bounded join-semilattices,
  ultrafilter inclusions, and two-ultrafilter clan existence for pairs in contact (via Grätzer's
  prime filter separation theorem).
- `ContactClan.instTopologicalSpace`, `ContactClan.basicOpen`, `ContactClan.basicClosed`,
  `ContactClan.interior_basicClosed`, `ContactClan.closure_basicOpen`,
  `ContactClan.instIsSemiregularSpace`, `ContactClan.instT0Space`,
  `ContactClan.instCompactSpace`: the clan space of a Boolean contact algebra as a compact,
  semiregular, $T_0$ space whose basic closed sets are regular closed.
- `IsContactAlgebra.regularClosedHom`,
  `IsContactAlgebra.exists_compact_semiregular_t0_embedding`: the Dimov–Vakarelov (2006)
  topological representation theorem for arbitrary Boolean contact algebras.
- `TopologicalSpace.RegularCloseds.contact_Icc_zero_one_one_two`,
  `Set.pathRelFin3`, `Set.isContactAlgebra_pathRelFin3`: nontrivial Euclidean and finite relational
  contact algebra witnesses.
-/

@[expose] public section

/-! ### Contact relations and Boolean contact algebras -/

/-- A binary *contact relation* on a type `α`. -/
class ContactRel (α : Type*) where
  /-- The contact relation `ContactRel.contact a b`. -/
  contact : α → α → Prop

/-- A *Boolean contact algebra* (Dimov–Vakarelov) is a Boolean algebra `B` equipped with a binary
contact relation satisfying axioms `(C1)–(C5)`:
- `(C1)` `contact a b → a ≠ ⊥`
- `(C2)` `contact a b → a ≤ c → b ≤ d → contact c d`
- `(C3)` `contact a (b ⊔ c) → contact a b ∨ contact a c`
- `(C4)` `contact a b → contact b a`
- `(C5)` `a ≠ ⊥ → contact a a` -/
class IsContactAlgebra (B : Type*) [BooleanAlgebra B] [ContactRel B] : Prop where
  /-- `(C1)`: any element in contact with another is nonzero. -/
  ne_bot_of_contact : ∀ ⦃a b : B⦄, ContactRel.contact a b → a ≠ ⊥
  /-- `(C2)`: contact is upward monotone in both arguments. -/
  contact_mono : ∀ ⦃a b c d : B⦄, ContactRel.contact a b → a ≤ c → b ≤ d → ContactRel.contact c d
  /-- `(C3)`: contact distributes over binary joins on the right. -/
  contact_sup_right : ∀ ⦃a b c : B⦄,
    ContactRel.contact a (b ⊔ c) → ContactRel.contact a b ∨ ContactRel.contact a c
  /-- `(C4)`: contact is symmetric. -/
  contact_symm : ∀ ⦃a b : B⦄, ContactRel.contact a b → ContactRel.contact b a
  /-- `(C5)`: every nonzero element is in contact with itself. -/
  contact_self : ∀ ⦃a : B⦄, a ≠ ⊥ → ContactRel.contact a a

namespace IsContactAlgebra

/-- Definitional characterization of `IsContactAlgebra`. -/
@[grind =]
theorem isContactAlgebra_iff (B : Type*) [BooleanAlgebra B] [ContactRel B] :
    IsContactAlgebra B ↔
      (∀ ⦃a b : B⦄, ContactRel.contact a b → a ≠ ⊥) ∧
        (∀ ⦃a b c d : B⦄, ContactRel.contact a b → a ≤ c → b ≤ d → ContactRel.contact c d) ∧
        (∀ ⦃a b c : B⦄,
          ContactRel.contact a (b ⊔ c) → ContactRel.contact a b ∨ ContactRel.contact a c) ∧
        (∀ ⦃a b : B⦄, ContactRel.contact a b → ContactRel.contact b a) ∧
        (∀ ⦃a : B⦄, a ≠ ⊥ → ContactRel.contact a a) :=
  ⟨fun h ↦ ⟨h.ne_bot_of_contact, h.contact_mono, h.contact_sup_right,
      h.contact_symm, h.contact_self⟩,
    fun ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨h1, h2, h3, h4, h5⟩⟩

/-- Transport of `IsContactAlgebra` along an order isomorphism preserving `ContactRel.contact`. -/
theorem of_orderIso {A B : Type*} [BooleanAlgebra A] [BooleanAlgebra B]
    [ContactRel A] [ContactRel B] [IsContactAlgebra A] (e : A ≃o B)
    (he : ∀ x y : A, ContactRel.contact (e x) (e y) ↔ ContactRel.contact x y) :
    IsContactAlgebra B where
  ne_bot_of_contact {a b} hab ha := by
    have hpre : ContactRel.contact (e.symm a) (e.symm b) := by
      rw [← he, e.apply_symm_apply, e.apply_symm_apply]
      exact hab
    have hbot : e.symm a = ⊥ := by rw [ha, map_bot]
    exact ne_bot_of_contact hpre hbot
  contact_mono {a b c d} hab hac hbd := by
    have hpre : ContactRel.contact (e.symm a) (e.symm b) := by
      rw [← he, e.apply_symm_apply, e.apply_symm_apply]
      exact hab
    have hmono := contact_mono hpre (e.symm.monotone hac) (e.symm.monotone hbd)
    rw [← he, e.apply_symm_apply, e.apply_symm_apply] at hmono
    exact hmono
  contact_sup_right {a b c} h := by
    have hpre : ContactRel.contact (e.symm a) (e.symm b ⊔ e.symm c) := by
      rw [← he, map_sup, e.apply_symm_apply, e.apply_symm_apply, e.apply_symm_apply]
      exact h
    rcases contact_sup_right hpre with h1 | h2
    · exact Or.inl (by rw [← he, e.apply_symm_apply, e.apply_symm_apply] at h1; exact h1)
    · exact Or.inr (by rw [← he, e.apply_symm_apply, e.apply_symm_apply] at h2; exact h2)
  contact_symm {a b} h := by
    have hpre : ContactRel.contact (e.symm a) (e.symm b) := by
      rw [← he, e.apply_symm_apply, e.apply_symm_apply]; exact h
    have hsym := contact_symm hpre
    rw [← he, e.apply_symm_apply, e.apply_symm_apply] at hsym
    exact hsym
  contact_self {a} ha := by
    have hne : e.symm a ≠ ⊥ := fun h ↦ ha (by simpa using congrArg e h)
    have hself := contact_self hne
    rw [← he, e.apply_symm_apply] at hself
    exact hself

section BasicLaws

variable {B : Type*} [BooleanAlgebra B] [ContactRel B] [IsContactAlgebra B]

/-- Symmetry equivalence for contact in a Boolean contact algebra. -/
@[grind =]
theorem contact_comm {a b : B} : ContactRel.contact a b ↔ ContactRel.contact b a :=
  ⟨fun h ↦ contact_symm h, fun h ↦ contact_symm h⟩

/-- Right argument of a contact pair is nonzero. -/
theorem ne_bot_right_of_contact {a b : B} (h : ContactRel.contact a b) : b ≠ ⊥ :=
  ne_bot_of_contact (contact_symm h)

/-- Bottom is never in contact on the left. -/
@[simp]
theorem not_contact_bot_left (b : B) : ¬ ContactRel.contact (⊥ : B) b :=
  fun h ↦ ne_bot_of_contact h rfl

/-- Bottom is never in contact on the right. -/
@[simp]
theorem not_contact_bot_right (a : B) : ¬ ContactRel.contact a (⊥ : B) :=
  fun h ↦ ne_bot_right_of_contact h rfl

/-- Left monotonicity of contact. -/
theorem contact_mono_left {a b c : B} (hab : ContactRel.contact a b) (hac : a ≤ c) :
    ContactRel.contact c b :=
  contact_mono hab hac le_rfl

/-- Right monotonicity of contact. -/
theorem contact_mono_right {a b d : B} (hab : ContactRel.contact a b) (hbd : b ≤ d) :
    ContactRel.contact a d :=
  contact_mono hab le_rfl hbd

/-- Right join-distributivity equivalence for contact. -/
@[simp, grind =]
theorem contact_sup_right_iff {a b c : B} :
    ContactRel.contact a (b ⊔ c) ↔ ContactRel.contact a b ∨ ContactRel.contact a c :=
  ⟨fun h ↦ contact_sup_right h, fun h ↦ h.elim (fun hab ↦ contact_mono_right hab le_sup_left)
    (fun hac ↦ contact_mono_right hac le_sup_right)⟩

/-- Left join-distributivity of contact. -/
theorem contact_sup_left {a b c : B} (h : ContactRel.contact (a ⊔ b) c) :
    ContactRel.contact a c ∨ ContactRel.contact b c := by
  rw [contact_comm] at h
  exact (contact_sup_right h).elim (fun h1 ↦ Or.inl (contact_symm h1))
    (fun h2 ↦ Or.inr (contact_symm h2))

/-- Left join-distributivity equivalence for contact. -/
@[simp, grind =]
theorem contact_sup_left_iff {a b c : B} :
    ContactRel.contact (a ⊔ b) c ↔ ContactRel.contact a c ∨ ContactRel.contact b c := by
  rw [contact_comm, contact_sup_right_iff, contact_comm (a := c), contact_comm (a := c)]

/-- Any two elements with nonzero meet (`a ⊓ b ≠ ⊥`) are in contact. -/
theorem contact_of_inf_ne_bot {a b : B} (h : a ⊓ b ≠ ⊥) : ContactRel.contact a b :=
  contact_mono (contact_self h) inf_le_left inf_le_right

/-- Finite join-distributivity on the right for contact. -/
@[simp, grind =]
theorem contact_finset_sup_right_iff {ι : Type*} (s : Finset ι) (f : ι → B) (a : B) :
    ContactRel.contact a (s.sup f) ↔ ∃ i ∈ s, ContactRel.contact a (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x t _ ih => simp [ih]

/-- Finite join-distributivity on the left for contact. -/
@[simp, grind =]
theorem contact_finset_sup_left_iff {ι : Type*} (s : Finset ι) (f : ι → B) (b : B) :
    ContactRel.contact (s.sup f) b ↔ ∃ i ∈ s, ContactRel.contact (f i) b := by
  rw [contact_comm, contact_finset_sup_right_iff]
  simp only [contact_comm]

end BasicLaws

end IsContactAlgebra

/-! ### Canonical Topological, Overlap, and Relational Contact Algebras -/

namespace TopologicalSpace.RegularCloseds

variable {X : Type*} [TopologicalSpace X]

/-- Standard topological contact relation on regular closed subsets: `a` and `b` are in contact
iff `((a : Set X) ∩ b).Nonempty`. -/
instance instContactRel : ContactRel (RegularCloseds X) where
  contact a b := ((a : Set X) ∩ b).Nonempty

/-- Contact characterization for `ContactRel.contact` on `TopologicalSpace.RegularCloseds X`. -/
@[simp, grind =]
lemma contactRel_contact_iff (a b : RegularCloseds X) :
    ContactRel.contact a b ↔ ((a : Set X) ∩ b).Nonempty := Iff.rfl

/-- Canonical topological Boolean contact algebra structure on `RegularCloseds X`. -/
instance instIsContactAlgebra : IsContactAlgebra (RegularCloseds X) where
  ne_bot_of_contact {a _} h ha := by
    rw [contactRel_contact_iff, ha, coe_bot, Set.empty_inter] at h
    exact h.ne_empty rfl
  contact_mono {_ _ _ _} hab hac hbd := hab.mono (Set.inter_subset_inter hac hbd)
  contact_sup_right {a b c} h := by
    rw [contactRel_contact_iff, coe_sup, Set.inter_union_distrib_left] at h
    exact Set.union_nonempty.mp h
  contact_symm {_ _} h := by
    rw [contactRel_contact_iff, Set.inter_comm] at h
    exact h
  contact_self {a} ha := by
    rw [contactRel_contact_iff, Set.inter_self]
    exact coe_nonempty.mpr ha

end TopologicalSpace.RegularCloseds

section SetContactModels

/-- Standard overlap contact relation on subsets of `W`: `a` and `b` overlap iff
`(a ∩ b).Nonempty`. -/
def Set.OverlapContact {W : Type*} (a b : Set W) : Prop := (a ∩ b).Nonempty

/-- Characterization of `Set.OverlapContact`. -/
@[simp, grind =]
theorem Set.overlapContact_iff {W : Type*} (a b : Set W) :
    Set.OverlapContact a b ↔ (a ∩ b).Nonempty := Iff.rfl

/-- Relational contact relation on subsets of `W` induced by a binary relation `r`: `a` and `b` are
in contact iff `∃ x ∈ a, ∃ y ∈ b, r x y`. -/
def RelContact {W : Type*} (r : W → W → Prop) (a b : Set W) : Prop :=
  ∃ x ∈ a, ∃ y ∈ b, r x y

/-- Characterization of `RelContact`. -/
@[simp, grind =]
theorem relContact_iff {W : Type*} (r : W → W → Prop) (a b : Set W) :
    RelContact r a b ↔ ∃ x ∈ a, ∃ y ∈ b, r x y := Iff.rfl

/-- Equality relational contact coincides with overlap contact on `Set W`. -/
theorem relContact_eq_iff_overlapContact {W : Type*} (a b : Set W) :
    RelContact (W := W) (· = ·) a b ↔ Set.OverlapContact a b := by
  refine ⟨?_, ?_⟩
  · rintro ⟨x, hxa, y, hyb, rfl⟩
    exact ⟨x, hxa, hyb⟩
  · rintro ⟨x, hxa, hxb⟩
    exact ⟨x, hxa, x, hxb, rfl⟩

/-- Non-global reducible overlap `ContactRel` instance on `Set W` (avoiding diamonds with
`ContactRel.rel`). -/
@[instance_reducible]
def ContactRel.overlap (W : Type*) : ContactRel (Set W) := ⟨Set.OverlapContact⟩

/-- Non-global reducible relational `ContactRel` instance on `Set W` induced by `r` (avoiding
diamonds with `ContactRel.overlap`). -/
@[instance_reducible]
def ContactRel.rel {W : Type*} (r : W → W → Prop) : ContactRel (Set W) := ⟨RelContact r⟩

/-- Relational contact over any reflexive, symmetric relation `r` defines a Boolean contact algebra
on `Set W`. -/
theorem Set.isContactAlgebra_rel {W : Type*} {r : W → W → Prop}
    (hrefl : ∀ x : W, r x x) (hsymm : ∀ ⦃x y : W⦄, r x y → r y x) :
    @IsContactAlgebra (Set W) _ (ContactRel.rel r) :=
  @IsContactAlgebra.mk (Set W) _ (ContactRel.rel r)
    (fun {a b} hab ha ↦ by
      rcases hab with ⟨x, hxa, _⟩
      rw [ha] at hxa
      exact hxa)
    (fun {a b c d} ⟨x, hxa, y, hyb, hxy⟩ hac hbd ↦ ⟨x, hac hxa, y, hbd hyb, hxy⟩)
    (fun {a b c} ⟨x, hxa, y, hybc, hxy⟩ ↦
      hbc_elim hxa hybc hxy)
    (fun {a b} ⟨x, hxa, y, hyb, hxy⟩ ↦ ⟨y, hyb, x, hxa, hsymm hxy⟩)
    (fun {a} ha ↦ by
      obtain ⟨x, hxa⟩ := Set.ne_empty_iff_nonempty.mp ha
      exact ⟨x, hxa, x, hxa, hrefl x⟩)
where
  hbc_elim {a b c : Set W} {x y : W} (hxa : x ∈ a) (hybc : y ∈ b ⊔ c) (hxy : r x y) :
      @ContactRel.contact (Set W) (ContactRel.rel r) a b ∨
        @ContactRel.contact (Set W) (ContactRel.rel r) a c :=
    hybc.elim (fun hyb ↦ Or.inl ⟨x, hxa, y, hyb, hxy⟩) (fun hyc ↦ Or.inr ⟨x, hxa, y, hyc, hxy⟩)

/-- Overlap contact defines a Boolean contact algebra on `Set W`. -/
theorem Set.isContactAlgebra_overlap (W : Type*) :
    @IsContactAlgebra (Set W) _ (ContactRel.overlap W) := by
  have hrel := Set.isContactAlgebra_rel (W := W) (r := (· = ·)) (fun _ ↦ rfl) (fun _ _ h ↦ h.symm)
  rw [IsContactAlgebra.isContactAlgebra_iff] at hrel ⊢
  rcases hrel with ⟨h1, h2, h3, h4, h5⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro a b hab; exact h1 ((relContact_eq_iff_overlapContact a b).mpr hab)
  · intro a b c d hab hac hbd
    exact (relContact_eq_iff_overlapContact c d).mp
      (h2 ((relContact_eq_iff_overlapContact a b).mpr hab) hac hbd)
  · intro a b c h
    rcases h3 ((relContact_eq_iff_overlapContact a (b ⊔ c)).mpr h) with h1' | h2'
    · exact Or.inl ((relContact_eq_iff_overlapContact a b).mp h1')
    · exact Or.inr ((relContact_eq_iff_overlapContact a c).mp h2')
  · intro a b hab
    exact (relContact_eq_iff_overlapContact b a).mp
      (h4 ((relContact_eq_iff_overlapContact a b).mpr hab))
  · intro a ha
    exact (relContact_eq_iff_overlapContact a a).mp (h5 ha)

end SetContactModels

/-! ### Contact Clans and Ultrafilter Separation -/

/-- A *clan* on a bounded join-semilattice with contact `(B, ≤, ⊥, ⊤, ⊔, C)` is a subset
`carrier : Set B` satisfying:
1. `⊤ ∈ carrier`;
2. `⊥ ∉ carrier`;
3. `x ∈ carrier → x ≤ y → y ∈ carrier`;
4. `x ∈ carrier → y ∈ carrier → ContactRel.contact x y`;
5. `x ⊔ y ∈ carrier → x ∈ carrier ∨ y ∈ carrier`. -/
@[ext]
structure ContactClan (B : Type*) [SemilatticeSup B] [BoundedOrder B] [ContactRel B] where
  /-- Underlying subset of elements belonging to the clan. -/
  carrier : Set B
  /-- Axiom (1): `⊤` belongs to every clan. -/
  top_mem' : (⊤ : B) ∈ carrier
  /-- Axiom (2): `⊥` does not belong to any clan. -/
  bot_notMem' : (⊥ : B) ∉ carrier
  /-- Axiom (3): clans are upward closed. -/
  mem_of_le' : ∀ ⦃x y : B⦄, x ∈ carrier → x ≤ y → y ∈ carrier
  /-- Axiom (4): any two elements of a clan are in contact. -/
  contact_of_mem' : ∀ ⦃x y : B⦄, x ∈ carrier → y ∈ carrier → ContactRel.contact x y
  /-- Axiom (5): clans are join-prime. -/
  mem_or_mem_of_sup_mem' : ∀ ⦃x y : B⦄, x ⊔ y ∈ carrier → x ∈ carrier ∨ y ∈ carrier

namespace ContactClan

section Semilattice

variable {B : Type*} [SemilatticeSup B] [BoundedOrder B] [ContactRel B]

instance instSetLike : SetLike (ContactClan B) B where
  coe := ContactClan.carrier
  coe_injective s t h := by cases s; cases t; congr

@[simp] lemma carrier_eq_coe (Γ : ContactClan B) : Γ.carrier = (Γ : Set B) := rfl

@[simp] lemma mem_mk {s : Set B} {h1 h2 h3 h4 h5} {x : B} :
    x ∈ (⟨s, h1, h2, h3, h4, h5⟩ : ContactClan B) ↔ x ∈ s := Iff.rfl

@[simp] lemma top_mem (Γ : ContactClan B) : (⊤ : B) ∈ Γ := Γ.top_mem'

@[simp] lemma bot_notMem (Γ : ContactClan B) : (⊥ : B) ∉ Γ := Γ.bot_notMem'

/-- Upward closure of membership in a `ContactClan`. -/
lemma mem_of_le {Γ : ContactClan B} {x y : B} (hx : x ∈ Γ) (hxy : x ≤ y) : y ∈ Γ :=
  Γ.mem_of_le' hx hxy

/-- Pairwise contact of elements in a `ContactClan`. -/
lemma contact_of_mem {Γ : ContactClan B} {x y : B} (hx : x ∈ Γ) (hy : y ∈ Γ) :
    ContactRel.contact x y :=
  Γ.contact_of_mem' hx hy

/-- Join-primality of a `ContactClan`. -/
lemma mem_or_mem_of_sup_mem {Γ : ContactClan B} {x y : B} (hxy : x ⊔ y ∈ Γ) :
    x ∈ Γ ∨ y ∈ Γ :=
  Γ.mem_or_mem_of_sup_mem' hxy

/-- Binary join membership characterization for a `ContactClan`. -/
@[simp, grind =]
lemma sup_mem_iff {Γ : ContactClan B} {x y : B} : x ⊔ y ∈ Γ ↔ x ∈ Γ ∨ y ∈ Γ :=
  ⟨mem_or_mem_of_sup_mem, fun h ↦ h.elim (fun hx ↦ mem_of_le hx le_sup_left)
    (fun hy ↦ mem_of_le hy le_sup_right)⟩

/-- Finite join membership characterization for a `ContactClan`. -/
@[simp, grind =]
lemma finsetSup_mem_iff {ι : Type*} {s : Finset ι} {f : ι → B} {Γ : ContactClan B} :
    s.sup f ∈ Γ ↔ ∃ i ∈ s, f i ∈ Γ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x t _ ih => simp [ih]

end Semilattice

end ContactClan

section StoneToClan

variable {B : Type*} [BooleanAlgebra B] [ContactRel B] [IsContactAlgebra B]

/-- Every ultrafilter `U : StoneSpectrum B` in a Boolean contact algebra defines a
`ContactClan B`. -/
def StoneSpectrum.toContactClan (U : StoneSpectrum B) : ContactClan B where
  carrier := (U : Set B)
  top_mem' := U.top_mem
  bot_notMem' := U.bot_notMem
  mem_of_le' _ _ hx hxy := U.mem_of_le hxy hx
  contact_of_mem' x y hx hy := by
    have hinf : x ⊓ y ∈ U := U.inf_mem_iff.mpr ⟨hx, hy⟩
    have hne : x ⊓ y ≠ ⊥ := fun hbot ↦ U.bot_notMem (hbot ▸ hinf)
    exact IsContactAlgebra.contact_of_inf_ne_bot hne
  mem_or_mem_of_sup_mem' _ _ hxy := U.sup_mem_iff.mp hxy

/-- Definitional characterization of `StoneSpectrum.toContactClan`. -/
@[simp, grind =]
lemma StoneSpectrum.mem_toContactClan {U : StoneSpectrum B} {a : B} :
    a ∈ U.toContactClan ↔ a ∈ U := Iff.rfl

/-- `StoneSpectrum.toContactClan` is injective. -/
theorem StoneSpectrum.toContactClan_injective :
    Function.Injective (StoneSpectrum.toContactClan (B := B)) := fun _ _ h ↦
  SetLike.ext fun a ↦ by
    rw [← StoneSpectrum.mem_toContactClan, h, StoneSpectrum.mem_toContactClan]

/-- Any two elements `a, b : B` in contact inside a Boolean contact algebra belong to a common
`ContactClan B`, constructed as the union of two pairwise-contact ultrafilters via Grätzer's
prime filter separation theorem. -/
theorem IsContactAlgebra.exists_clan_mem_of_contact {a b : B}
    (hab : ContactRel.contact a b) :
    ∃ Γ : ContactClan B, a ∈ Γ ∧ b ∈ Γ := by
  let I₁ : Order.Ideal B := Order.Ideal.ofSupIff {x : B | ¬ ContactRel.contact x b}
    ⟨⊥, not_contact_bot_left b⟩
    (fun {x y} ↦ by simp only [Set.mem_ofPred_eq, contact_sup_left_iff, not_or])
  have hdisj₁ : Disjoint (I₁ : Set B) (Order.PFilter.principal a : Set B) := by
    rw [Set.disjoint_left]
    intro x hxI hxF
    have hxI' : ¬ ContactRel.contact x b :=
      (Order.Ideal.mem_ofSupIff (L := B) (I := {x : B | ¬ ContactRel.contact x b}) _ _).mp hxI
    rw [SetLike.mem_coe, Order.PFilter.mem_principal] at hxF
    exact hxI' (contact_mono_left hab hxF)
  obtain ⟨U₀, hU₀, haU₀, hdisjU₀⟩ := IsDistribJoinSemilattice.exists_prime_pfilter_disjoint hdisj₁
  let U : StoneSpectrum B := ⟨U₀, hU₀⟩
  have haU : a ∈ U := haU₀ (Order.PFilter.mem_principal.mpr le_rfl)
  have hUb : ∀ x ∈ U, ContactRel.contact x b := by
    intro x hxU
    by_contra hnc
    have hxI₁ : x ∈ I₁ :=
      (Order.Ideal.mem_ofSupIff (L := B) (I := {x : B | ¬ ContactRel.contact x b}) _ _).mpr hnc
    exact Set.disjoint_left.mp hdisjU₀ hxI₁ hxU
  let I₂ : Order.Ideal B := Order.Ideal.ofSupIff
    {y : B | ∃ x ∈ U, ¬ ContactRel.contact y x}
    ⟨⊥, ⊤, U.top_mem, not_contact_bot_left ⊤⟩
    (fun {y₁ y₂} ↦ by
      refine ⟨fun ⟨x, hxU, hnc⟩ ↦ ⟨⟨x, hxU, fun h1 ↦ hnc (contact_mono_left h1 le_sup_left)⟩,
        ⟨x, hxU, fun h2 ↦ hnc (contact_mono_left h2 le_sup_right)⟩⟩, ?_⟩
      rintro ⟨⟨x₁, hx₁U, hnc₁⟩, ⟨x₂, hx₂U, hnc₂⟩⟩
      refine ⟨x₁ ⊓ x₂, U.inf_mem_iff.mpr ⟨hx₁U, hx₂U⟩, fun hsup ↦ ?_⟩
      rcases contact_sup_left hsup with hy₁ | hy₂
      · exact hnc₁ (contact_mono_right hy₁ inf_le_left)
      · exact hnc₂ (contact_mono_right hy₂ inf_le_right))
  have hdisj₂ : Disjoint (I₂ : Set B) (Order.PFilter.principal b : Set B) := by
    rw [Set.disjoint_left]
    intro y hyI hyF
    rcases (Order.Ideal.mem_ofSupIff (L := B) (I := {y : B | ∃ x ∈ U, ¬ ContactRel.contact y x})
      _ _).mp hyI with ⟨x, hxU, hnc⟩
    rw [SetLike.mem_coe, Order.PFilter.mem_principal] at hyF
    exact hnc (contact_mono_left (contact_symm (hUb x hxU)) hyF)
  obtain ⟨V₀, hV₀, hbV₀, hdisjV₀⟩ := IsDistribJoinSemilattice.exists_prime_pfilter_disjoint hdisj₂
  let V : StoneSpectrum B := ⟨V₀, hV₀⟩
  have hbV : b ∈ V := hbV₀ (Order.PFilter.mem_principal.mpr le_rfl)
  have hUV : ∀ x ∈ U, ∀ y ∈ V, ContactRel.contact x y := by
    intro x hxU y hyV
    by_contra hnc
    have hyI₂ : y ∈ I₂ :=
      (Order.Ideal.mem_ofSupIff (L := B) (I := {y : B | ∃ x ∈ U, ¬ ContactRel.contact y x})
        _ _).mpr ⟨x, hxU, fun hyx ↦ hnc (contact_symm hyx)⟩
    exact Set.disjoint_left.mp hdisjV₀ hyI₂ hyV
  refine ⟨{
    carrier := (U : Set B) ∪ V
    top_mem' := Or.inl U.top_mem
    bot_notMem' := fun h ↦ h.elim U.bot_notMem V.bot_notMem
    mem_of_le' := fun _ _ hx hle ↦ hx.elim (fun h ↦ Or.inl (U.mem_of_le hle h))
      (fun h ↦ Or.inr (V.mem_of_le hle h))
    contact_of_mem' := fun x y hx hy ↦ by
      rcases hx with hxU | hxV <;> rcases hy with hyU | hyV
      · exact U.toContactClan.contact_of_mem hxU hyU
      · exact hUV x hxU y hyV
      · exact contact_symm (hUV y hyU x hxV)
      · exact V.toContactClan.contact_of_mem hxV hyV
    mem_or_mem_of_sup_mem' := fun x y hxy ↦ by
      rcases hxy with hU | hV
      · rcases U.sup_mem_iff.mp hU with hx | hy
        exacts [Or.inl (Or.inl hx), Or.inr (Or.inl hy)]
      · rcases V.sup_mem_iff.mp hV with hx | hy
        exacts [Or.inl (Or.inr hx), Or.inr (Or.inr hy)]
  }, Or.inl haU, Or.inr hbV⟩

end StoneToClan

/-! ### Clan Topology and the Dimov–Vakarelov Representation Theorem -/

namespace ContactClan

section ClanTopology

variable {B : Type*} [BooleanAlgebra B] [ContactRel B]

/-- Subbasic/basic open set `basicOpen a = {Γ | aᶜ ∉ Γ}` in the clan space of a Boolean
algebra with contact. -/
def basicOpen (a : B) : Set (ContactClan B) := {Γ | aᶜ ∉ Γ}

/-- Basic regular closed set `basicClosed a = {Γ | a ∈ Γ}` in the clan space of a Boolean
algebra with contact. -/
def basicClosed (a : B) : Set (ContactClan B) := {Γ | a ∈ Γ}

@[simp, grind =] lemma mem_basicOpen {a : B} {Γ : ContactClan B} :
    Γ ∈ basicOpen a ↔ aᶜ ∉ Γ := Iff.rfl

@[simp, grind =] lemma mem_basicClosed {a : B} {Γ : ContactClan B} :
    Γ ∈ basicClosed a ↔ a ∈ Γ := Iff.rfl

@[simp, grind =] lemma basicOpen_top : basicOpen (⊤ : B) = Set.univ := by
  ext Γ; simp

@[simp, grind =] lemma basicOpen_bot : basicOpen (⊥ : B) = ∅ := by
  ext Γ; simp

@[simp, grind =] lemma basicClosed_bot : basicClosed (⊥ : B) = ∅ := by
  ext Γ; simp

@[simp, grind =] lemma basicClosed_top : basicClosed (⊤ : B) = Set.univ := by
  ext Γ; simp

@[simp, grind =] lemma basicOpen_inter (a b : B) :
    basicOpen (a ⊓ b) = basicOpen a ∩ basicOpen b := by
  ext Γ
  simp only [mem_basicOpen, Set.mem_inter_iff, compl_inf, sup_mem_iff, not_or]

@[simp, grind =] lemma basicClosed_sup (a b : B) :
    basicClosed (a ⊔ b) = basicClosed a ∪ basicClosed b := by
  ext Γ
  simp only [mem_basicClosed, Set.mem_union, sup_mem_iff]

@[simp, grind =] lemma compl_basicClosed (a : B) :
    (basicClosed a)ᶜ = basicOpen aᶜ := by
  ext Γ; simp

@[simp, grind =] lemma compl_basicOpen (a : B) :
    (basicOpen a)ᶜ = basicClosed aᶜ := by
  ext Γ; simp

/-- Every basic open set `basicOpen a` is contained in `basicClosed a`. -/
lemma basicOpen_subset_basicClosed (a : B) : basicOpen a ⊆ basicClosed a := by
  intro Γ hΓ
  have htop : a ⊔ aᶜ ∈ Γ := by simp
  exact (Γ.mem_or_mem_of_sup_mem htop).resolve_right hΓ

/-- The Dimov–Vakarelov clan topology on `ContactClan B`, generated by `basicOpen a`. -/
instance instTopologicalSpace : TopologicalSpace (ContactClan B) :=
  TopologicalSpace.generateFrom (Set.range (basicOpen (B := B)))

/-- The sets `basicOpen a` (`a : B`) form a topological basis for `ContactClan B`. -/
theorem isTopologicalBasis_range_basicOpen :
    TopologicalSpace.IsTopologicalBasis (Set.range (basicOpen (B := B))) where
  exists_subset_inter := by
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ Γ hΓ
    exact ⟨basicOpen (a ⊓ b), ⟨a ⊓ b, rfl⟩, (basicOpen_inter a b).symm ▸ hΓ,
      (basicOpen_inter a b).subset⟩
  sUnion_eq := Set.sUnion_eq_univ_iff.mpr fun _ ↦ ⟨Set.univ, ⟨⊤, basicOpen_top⟩, trivial⟩
  eq_generateFrom := rfl

/-- Every `basicOpen a` is open in `ContactClan B`. -/
theorem isOpen_basicOpen (a : B) : IsOpen (basicOpen a) :=
  TopologicalSpace.isOpen_generateFrom_of_mem ⟨a, rfl⟩

/-- Every `basicClosed a` is closed in `ContactClan B`. -/
theorem isClosed_basicClosed (a : B) : IsClosed (basicClosed a) := by
  rw [← isOpen_compl_iff, compl_basicClosed]
  exact isOpen_basicOpen aᶜ

private noncomputable def clanIndicator (Γ : ContactClan B) (a : B) : Bool := by
  classical exact decide (a ∈ Γ)

private lemma clanIndicator_eq_true_iff {Γ : ContactClan B} {a : B} :
    clanIndicator Γ a = true ↔ a ∈ Γ := by
  classical simp [clanIndicator]

private lemma clanIndicator_eq_false_iff {Γ : ContactClan B} {a : B} :
    clanIndicator Γ a = false ↔ a ∉ Γ := by
  classical simp [clanIndicator]

private def clanConstraintSet : Set (B → Bool) :=
  {g | g ⊤ = true} ∩ {g | g ⊥ = false} ∩
    (⋂ (x : B) (y : B) (_ : x ≤ y), {g | (!g x || g y) = true}) ∩
    (⋂ (x : B) (y : B) (_ : ¬ ContactRel.contact x y), {g | (g x && g y) = false}) ∩
    (⋂ (x : B) (y : B), {g | (!g (x ⊔ y) || (g x || g y)) = true})

private lemma isClosed_clanConstraintSet : IsClosed (clanConstraintSet (B := B)) := by
  have h1 : IsClosed ({g : B → Bool | g ⊤ = true}) :=
    isClosed_eq (continuous_apply (⊤ : B)) continuous_const
  have h2 : IsClosed ({g : B → Bool | g ⊥ = false}) :=
    isClosed_eq (continuous_apply (⊥ : B)) continuous_const
  have hcomb : ∀ (f₁ f₂ : (B → Bool) → Bool) (op : Bool → Bool → Bool),
      Continuous f₁ → Continuous f₂ → Continuous (fun g ↦ op (f₁ g) (f₂ g)) :=
    fun f₁ f₂ op hf₁ hf₂ ↦
      (continuous_of_discreteTopology (f := Function.uncurry op)).comp (hf₁.prodMk hf₂)
  have h3 : IsClosed (⋂ (x : B) (y : B) (_ : x ≤ y), {g : B → Bool | (!g x || g y) = true}) :=
    isClosed_iInter fun x ↦ isClosed_iInter fun y ↦ isClosed_iInter fun _ ↦
      isClosed_eq (hcomb _ _ (fun a b ↦ !a || b) (continuous_apply x) (continuous_apply y))
        continuous_const
  have h4 : IsClosed
      (⋂ (x : B) (y : B) (_ : ¬ ContactRel.contact x y), {g : B → Bool | (g x && g y) = false}) :=
    isClosed_iInter fun x ↦ isClosed_iInter fun y ↦ isClosed_iInter fun _ ↦
      isClosed_eq (hcomb _ _ (fun a b ↦ a && b) (continuous_apply x) (continuous_apply y))
        continuous_const
  have h5 : IsClosed (⋂ (x : B) (y : B), {g : B → Bool | (!g (x ⊔ y) || (g x || g y)) = true}) :=
    isClosed_iInter fun x ↦ isClosed_iInter fun y ↦
      isClosed_eq
        (hcomb _ _ (fun a b ↦ !a || b) (continuous_apply (x ⊔ y))
          (hcomb _ _ (fun a b ↦ a || b) (continuous_apply x) (continuous_apply y)))
        continuous_const
  exact (((h1.inter h2).inter h3).inter h4).inter h5

private noncomputable def clanOfConstraint (g : clanConstraintSet (B := B)) : ContactClan B :=
  { carrier := {x : B | g.val x = true}
    top_mem' := g.property.1.1.1.1
    bot_notMem' := fun h ↦ Bool.false_ne_true (g.property.1.1.1.2.symm.trans h)
    mem_of_le' := fun x y hx hxy ↦ by
      have hm := Set.mem_iInter.mp (Set.mem_iInter.mp (Set.mem_iInter.mp g.property.1.1.2 x) y) hxy
      change (!g.val x || g.val y) = true at hm
      change g.val x = true at hx
      change g.val y = true
      rw [hx] at hm
      simpa using hm
    contact_of_mem' := fun x y hx hy ↦ by
      by_contra hnc
      have hm := Set.mem_iInter.mp (Set.mem_iInter.mp (Set.mem_iInter.mp g.property.1.2 x) y) hnc
      change (g.val x && g.val y) = false at hm
      change g.val x = true at hx
      change g.val y = true at hy
      rw [hx, hy] at hm
      simp at hm
    mem_or_mem_of_sup_mem' := fun x y hxy ↦ by
      have hm := Set.mem_iInter.mp (Set.mem_iInter.mp g.property.2 x) y
      change (!g.val (x ⊔ y) || (g.val x || g.val y)) = true at hm
      change g.val (x ⊔ y) = true at hxy
      rw [hxy] at hm
      simpa using hm }

private lemma continuous_clanOfConstraint : Continuous (clanOfConstraint (B := B)) := by
  refine continuous_generateFrom_iff.mpr ?_
  rintro _ ⟨a, rfl⟩
  have heq : (clanOfConstraint (B := B)) ⁻¹' basicOpen a =
      Subtype.val ⁻¹' ((fun g : B → Bool ↦ g aᶜ) ⁻¹' {false}) := by
    ext g
    simp only [Set.mem_preimage, mem_basicOpen, Set.mem_singleton_iff]
    change g.val aᶜ ≠ true ↔ g.val aᶜ = false
    cases g.val aᶜ <;> simp
  rw [heq]
  exact ((isOpen_discrete {false}).preimage (continuous_apply aᶜ)).preimage continuous_subtypeVal

private lemma surjective_clanOfConstraint : Function.Surjective (clanOfConstraint (B := B)) := by
  intro Γ
  have hmem : clanIndicator Γ ∈ clanConstraintSet (B := B) := by
    refine ⟨⟨⟨⟨by simp [clanIndicator_eq_true_iff], by simp [clanIndicator_eq_false_iff]⟩, ?_⟩,
      ?_⟩, ?_⟩
    · refine Set.mem_iInter₂.mpr fun x y ↦ Set.mem_iInter.mpr fun hxy ↦ ?_
      change (!clanIndicator Γ x || clanIndicator Γ y) = true
      by_cases hx : x ∈ Γ
      · rw [clanIndicator_eq_true_iff.mpr hx, clanIndicator_eq_true_iff.mpr (Γ.mem_of_le hx hxy)]
        rfl
      · rw [clanIndicator_eq_false_iff.mpr hx]
        rfl
    · refine Set.mem_iInter₂.mpr fun x y ↦ Set.mem_iInter.mpr fun hnc ↦ ?_
      change (clanIndicator Γ x && clanIndicator Γ y) = false
      by_cases hx : x ∈ Γ
      · have hy : y ∉ Γ := fun hy ↦ hnc (Γ.contact_of_mem hx hy)
        rw [clanIndicator_eq_false_iff.mpr hy, Bool.and_false]
      · rw [clanIndicator_eq_false_iff.mpr hx, Bool.false_and]
    · refine Set.mem_iInter₂.mpr fun x y ↦ ?_
      change (!clanIndicator Γ (x ⊔ y) || (clanIndicator Γ x || clanIndicator Γ y)) = true
      by_cases hxy : x ⊔ y ∈ Γ
      · rw [clanIndicator_eq_true_iff.mpr hxy]
        rcases Γ.mem_or_mem_of_sup_mem hxy with hx | hy
        · rw [clanIndicator_eq_true_iff.mpr hx]; rfl
        · rw [clanIndicator_eq_true_iff.mpr hy]; cases clanIndicator Γ x <;> rfl
      · rw [clanIndicator_eq_false_iff.mpr hxy]; rfl
  refine ⟨⟨clanIndicator Γ, hmem⟩, SetLike.ext fun a ↦ ?_⟩
  change clanIndicator Γ a = true ↔ a ∈ Γ
  exact clanIndicator_eq_true_iff

/-- Compactness of the clan space `ContactClan B`, realized as the continuous surjective image of
a closed subset of the Cantor cube `B → Bool`. -/
instance instCompactSpace : CompactSpace (ContactClan B) :=
  have : CompactSpace (clanConstraintSet (B := B)) :=
    isCompact_iff_compactSpace.mp isClosed_clanConstraintSet.isCompact
  surjective_clanOfConstraint.compactSpace continuous_clanOfConstraint

/-- The clan space `ContactClan B` satisfies the $T_0$ separation axiom. -/
instance instT0Space : T0Space (ContactClan B) := by
  refine (t0Space_iff_not_inseparable (ContactClan B)).mpr fun Γ₁ Γ₂ hne ↦ ?_
  intro hinsep
  have hdiff : ¬ (Γ₁ : Set B) = Γ₂ := fun h ↦ hne (SetLike.ext' h)
  rw [Set.ext_iff] at hdiff
  push Not at hdiff
  rcases hdiff with ⟨a, ⟨ha₁, ha₂⟩ | ⟨ha₁, ha₂⟩⟩
  · have hopen : Γ₂ ∈ basicOpen aᶜ := by rw [mem_basicOpen, compl_compl]; exact ha₂
    have h1 := (inseparable_iff_forall_isOpen.mp hinsep _ (isOpen_basicOpen aᶜ)).mpr hopen
    rw [mem_basicOpen, compl_compl] at h1
    exact h1 ha₁
  · have hopen : Γ₁ ∈ basicOpen aᶜ := by rw [mem_basicOpen, compl_compl]; exact ha₁
    have h2 := (inseparable_iff_forall_isOpen.mp hinsep _ (isOpen_basicOpen aᶜ)).mp hopen
    rw [mem_basicOpen, compl_compl] at h2
    exact h2 ha₂

end ClanTopology

section DimovVakarelov

variable {B : Type*} [BooleanAlgebra B] [ContactRel B] [IsContactAlgebra B]

/-- In the clan space of a Boolean contact algebra, `interior (basicClosed a) = basicOpen a`. -/
@[simp, grind =]
theorem interior_basicClosed (a : B) : interior (basicClosed a) = basicOpen a := by
  refine Set.Subset.antisymm ?_
    (interior_maximal (basicOpen_subset_basicClosed a) (isOpen_basicOpen a))
  intro Γ hΓ
  obtain ⟨_, ⟨b, rfl⟩, hΓb, hba⟩ :=
    isTopologicalBasis_range_basicOpen.exists_subset_of_mem_open hΓ isOpen_interior
  have hba_le : b ≤ a := by
    refine StoneSpectrum.basicSet_subset_iff.mp fun U hbU ↦ ?_
    have hUopen : U.toContactClan ∈ basicOpen b := by
      rw [mem_basicOpen, StoneSpectrum.mem_toContactClan, StoneSpectrum.compl_mem_iff, not_not]
      exact StoneSpectrum.mem_basicSet.mp hbU
    exact StoneSpectrum.mem_basicSet.mpr (mem_basicClosed.mp (interior_subset (hba hUopen)))
  rw [mem_basicOpen] at hΓb ⊢
  exact fun hac ↦ hΓb (Γ.mem_of_le hac (compl_le_compl hba_le))

/-- In the clan space of a Boolean contact algebra, `closure (basicOpen a) = basicClosed a`. -/
@[simp, grind =]
theorem closure_basicOpen (a : B) : closure (basicOpen a) = basicClosed a := by
  refine Set.Subset.antisymm
    (closure_minimal (basicOpen_subset_basicClosed a) (isClosed_basicClosed a)) ?_
  intro Γ hΓa
  rw [mem_closure_iff]
  intro O hO hΓO
  obtain ⟨_, ⟨b, rfl⟩, hΓb, hbO⟩ :=
    isTopologicalBasis_range_basicOpen.exists_subset_of_mem_open hΓO hO
  have hne : a ⊓ b ≠ ⊥ := by
    intro hbot
    have hle : a ≤ bᶜ := le_compl_iff_disjoint_right.mpr (disjoint_iff.mpr hbot)
    exact hΓb (Γ.mem_of_le hΓa hle)
  have hnotle : ¬ a ⊓ b ≤ ⊥ := fun h ↦ hne (le_bot_iff.mp h)
  obtain ⟨P, hP, habP, -⟩ := Order.PFilter.exists_isPrime_mem_notMem_of_not_le hnotle
  let U : StoneSpectrum B := ⟨P, hP⟩
  have haU : a ∈ U := U.mem_of_le inf_le_left habP
  have hbU : b ∈ U := U.mem_of_le inf_le_right habP
  refine ⟨U.toContactClan, hbO ?_, ?_⟩
  · rw [mem_basicOpen, StoneSpectrum.mem_toContactClan, StoneSpectrum.compl_mem_iff, not_not]
    exact hbU
  · rw [mem_basicOpen, StoneSpectrum.mem_toContactClan, StoneSpectrum.compl_mem_iff, not_not]
    exact haU

/-- Every basic closed set `basicClosed a` is regular closed in `ContactClan B`. -/
theorem isRegularClosed_basicClosed (a : B) :
    TopologicalSpace.IsRegularClosed (basicClosed a) := by
  rw [TopologicalSpace.isRegularClosed_iff, interior_basicClosed, closure_basicOpen]

/-- Every basic open set `basicOpen a` is regular open in `ContactClan B`. -/
theorem isRegularOpen_basicOpen (a : B) :
    TopologicalSpace.IsRegularOpen (basicOpen a) := by
  rw [TopologicalSpace.isRegularOpen_iff, closure_basicOpen, interior_basicClosed]

/-- The clan space of any Boolean contact algebra is semiregular. -/
instance instIsSemiregularSpace : TopologicalSpace.IsSemiregularSpace (ContactClan B) := by
  rw [TopologicalSpace.isSemiregularSpace_iff_exists_isRegularOpen]
  intro Γ O hO
  obtain ⟨O₀, hO₀O, hO₀_open, hΓO₀⟩ := mem_nhds_iff.mp hO
  obtain ⟨_, ⟨a, rfl⟩, hΓa, haO₀⟩ :=
    isTopologicalBasis_range_basicOpen.exists_subset_of_mem_open hΓO₀ hO₀_open
  exact ⟨basicOpen a, isRegularOpen_basicOpen a, hΓa, haO₀.trans hO₀O⟩

/-- `ContactClan B` is nonempty if and only if the Boolean contact algebra `B` is nontrivial. -/
theorem nonempty_iff_nontrivial : Nonempty (ContactClan B) ↔ Nontrivial B := by
  refine ⟨fun ⟨Γ⟩ ↦ ⟨⟨⊥, ⊤, fun h ↦ Γ.bot_notMem (h ▸ Γ.top_mem)⟩⟩, fun _ ↦ ?_⟩
  obtain ⟨U⟩ := (StoneSpectrum.nonempty_iff_nontrivial (B := B)).mpr inferInstance
  exact ⟨U.toContactClan⟩

/-- Bundled regular closed set `basicClosed a` in
`TopologicalSpace.RegularCloseds (ContactClan B)`. -/
def regularClosed (a : B) : TopologicalSpace.RegularCloseds (ContactClan B) :=
  ⟨basicClosed a, isRegularClosed_basicClosed a⟩

@[simp, grind =]
lemma coe_regularClosed (a : B) :
    (regularClosed a : Set (ContactClan B)) = basicClosed a := rfl

end DimovVakarelov

end ContactClan

namespace IsContactAlgebra

universe u
section DimovVakarelovTheorem

variable (B : Type u) [BooleanAlgebra B] [ContactRel B] [IsContactAlgebra B]

/-- The Dimov–Vakarelov canonical Boolean homomorphism `B → RegularCloseds (ContactClan B)`
sending `a ↦ ContactClan.regularClosed a`. -/
def regularClosedHom : BoundedLatticeHom B (TopologicalSpace.RegularCloseds (ContactClan B)) where
  toFun := ContactClan.regularClosed
  map_sup' a b := by
    ext Γ
    simp only [ContactClan.coe_regularClosed, TopologicalSpace.RegularCloseds.coe_sup,
      ContactClan.basicClosed_sup]
  map_inf' a b := by
    ext Γ
    simp only [ContactClan.coe_regularClosed, TopologicalSpace.RegularCloseds.coe_inf]
    rw [interior_inter, ContactClan.interior_basicClosed, ContactClan.interior_basicClosed,
      ← ContactClan.basicOpen_inter, ContactClan.closure_basicOpen]
  map_top' := by
    ext Γ
    simp
  map_bot' := by
    ext Γ
    simp

/-- Definitional evaluation of `IsContactAlgebra.regularClosedHom`. -/
@[simp, grind =]
lemma regularClosedHom_apply (a : B) :
    regularClosedHom B a = ContactClan.regularClosed a := rfl

/-- `IsContactAlgebra.regularClosedHom B` is injective. -/
theorem regularClosedHom_injective : Function.Injective (regularClosedHom B) := by
  intro a b hab
  have hsub : ∀ x y : B, regularClosedHom B x = regularClosedHom B y → x ≤ y := by
    intro x y hxy
    refine StoneSpectrum.basicSet_subset_iff.mp fun U hxU ↦ ?_
    have hU : U.toContactClan ∈ (regularClosedHom B x : Set (ContactClan B)) := hxU
    rw [hxy] at hU
    exact hU
  exact le_antisymm (hsub a b hab) (hsub b a hab.symm)

/-- `IsContactAlgebra.regularClosedHom B` preserves and reflects contact. -/
theorem regularClosedHom_contact_iff (a b : B) :
    ContactRel.contact (regularClosedHom B a) (regularClosedHom B b) ↔ ContactRel.contact a b := by
  rw [TopologicalSpace.RegularCloseds.contactRel_contact_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨Γ, haΓ, hbΓ⟩
    exact Γ.contact_of_mem haΓ hbΓ
  · intro hab
    obtain ⟨Γ, haΓ, hbΓ⟩ := IsContactAlgebra.exists_clan_mem_of_contact hab
    exact ⟨Γ, haΓ, hbΓ⟩

/-- **Dimov–Vakarelov (2006) Topological Representation Theorem**: Every Boolean contact algebra
`B` admits a compact, semiregular, $T_0$ topological space `X` (`ContactClan B`) and an injective
bounded lattice (hence Boolean algebra) homomorphism `h : B → TopologicalSpace.RegularCloseds X`
preserving and reflecting the contact relation. -/
theorem exists_compact_semiregular_t0_embedding :
    ∃ (X : Type u) (_ : TopologicalSpace X),
      CompactSpace X ∧ TopologicalSpace.IsSemiregularSpace X ∧ T0Space X ∧
        ∃ h : BoundedLatticeHom B (TopologicalSpace.RegularCloseds X),
          Function.Injective h ∧
            ∀ a b : B, ContactRel.contact (h a) (h b) ↔ ContactRel.contact a b :=
  ⟨ContactClan B, inferInstance, inferInstance, inferInstance, inferInstance,
    regularClosedHom B, regularClosedHom_injective B, regularClosedHom_contact_iff B⟩

end DimovVakarelovTheorem

end IsContactAlgebra

/-! ### Nontrivial Witnesses -/

section Witnesses

/-- Euclidean witness: in the topological contact algebra `RegularCloseds ℝ`, `[0, 1]` and `[1, 2]`
are in contact because they share the boundary point `1`, even though their Boolean meet is `⊥`. -/
theorem TopologicalSpace.RegularCloseds.contact_Icc_zero_one_one_two :
    ContactRel.contact
      (⟨Set.Icc (0 : ℝ) 1, TopologicalSpace.isRegularClosed_Icc_zero_one⟩ :
        TopologicalSpace.RegularCloseds ℝ)
      ⟨Set.Icc (1 : ℝ) 2, TopologicalSpace.isRegularClosed_Icc one_lt_two⟩ := by
  rw [TopologicalSpace.RegularCloseds.contactRel_contact_iff]
  exact ⟨1, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩

/-- Adjacent path relation on `Fin 3` (`0 ~ 1 ~ 2`): reflexive and symmetric, with `0` and `2`
non-adjacent. -/
def Set.pathRelFin3 (i j : Fin 3) : Prop :=
  i.val = j.val ∨ i.val + 1 = j.val ∨ j.val + 1 = i.val

/-- Reflexivity of `Set.pathRelFin3`. -/
lemma Set.pathRelFin3_refl (i : Fin 3) : Set.pathRelFin3 i i := Or.inl rfl

/-- Symmetry of `Set.pathRelFin3`. -/
lemma Set.pathRelFin3_symm ⦃i j : Fin 3⦄ (h : Set.pathRelFin3 i j) : Set.pathRelFin3 j i := by
  rcases h with h | h | h
  · exact Or.inl h.symm
  · exact Or.inr (Or.inr h)
  · exact Or.inr (Or.inl h)

/-- Relational contact algebra on `Set (Fin 3)` induced by `Set.pathRelFin3`. -/
theorem Set.isContactAlgebra_pathRelFin3 :
    @IsContactAlgebra (Set (Fin 3)) _ (ContactRel.rel Set.pathRelFin3) :=
  Set.isContactAlgebra_rel Set.pathRelFin3_refl Set.pathRelFin3_symm

/-- Non-trivial separation witness: on `Set (Fin 3)` with `Set.pathRelFin3`, `{0}` is in
relational contact with `{1}` (despite `{0} ∩ {1} = ∅`) and not in relational contact with `{2}`. -/
theorem Set.pathRelFin3_contact_witness :
    @ContactRel.contact (Set (Fin 3)) (ContactRel.rel Set.pathRelFin3) {0} {1} ∧
      ¬ @ContactRel.contact (Set (Fin 3)) (ContactRel.rel Set.pathRelFin3) {0} {2} ∧
      ¬ @ContactRel.contact (Set (Fin 3)) (ContactRel.overlap (Fin 3)) {0} {1} := by
  refine ⟨⟨0, rfl, 1, rfl, Or.inr (Or.inl rfl)⟩, ?_, ?_⟩
  · rintro ⟨x, rfl, y, rfl, h | h | h⟩ <;> simp at h
  · rintro ⟨x, rfl, h⟩
    simp at h

end Witnesses
