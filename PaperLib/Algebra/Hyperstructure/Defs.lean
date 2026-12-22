module

public import Mathlib.Algebra.Group.Defs
public import Mathlib.Data.Set.Lattice.Bounded

/-!
# Set-Valued Hyperoperations, Polygroups, and Canonical Hypergroups

This module develops the foundational algebra of set-valued binary hyperoperations
`hop : H → H → Set H` and the core additive hypergroup typeclasses underlying Krasner hyperrings
and hyperfields:

1. **Pointwise-to-setwise liftings (`Hyperop`)**: element-set (`Hyperop.hopLeft`), set-element
   (`Hyperop.hopRight`), set-set (`Hyperop.hopSet`), and finite-list (`Hyperop.hopList`) liftings,
   together with totality, associativity, commutativity, reproductivity, Marty hypergroup, scalar
   identity, hypermonoid, morphism, and distributivity predicates and their setwise calculus.
2. **Core algebraic typeclasses**: `HyperAdd`, `AddMartyHypergroup`, `Polygroup`, and
   `AddCanonicalHypergroup`, together with the polygroup inverse uniqueness, anti-automorphism, and
   setwise intersection calculus, automatic involutive negation, and every polygroup's induced
   Marty hypergroup structure.

## Main declarations
- `Hyperop.hopLeft`, `Hyperop.hopRight`, `Hyperop.hopSet`, `Hyperop.hopList`: setwise and list
  liftings of a binary hyperoperation `H → H → Set H`.
- `Hyperop.IsTotal`, `Hyperop.IsAssoc`, `Hyperop.IsComm`, `Hyperop.IsReproductive`,
  `Hyperop.IsMartyHypergroup`, `Hyperop.IsScalarId`, `Hyperop.IsHypermonoid`,
  `Hyperop.IsCommHypermonoid`, `Hyperop.IsInclusionHom`, `Hyperop.IsGoodHom`,
  `Hyperop.IsDistributive`: structural predicates on raw hyperoperations.
- `Hyperop.exists_isReproductive_not_isTotal`,
  `Hyperop.exists_isTotal_isAssoc_isComm_not_isReproductive`: nontrivial witnesses on `Bool`
  separating reproductivity from totality, associativity, and commutativity.
- `HyperAdd`, `haddLeft`, `haddRight`, `haddSet`, `haddList`: canonical typeclass and setwise/list
  operations for additive hyperstructures.
- `AddMartyHypergroup`, `Polygroup`, `AddCanonicalHypergroup`: Marty hypergroups, polygroups, and
  commutative polygroups (canonical hypergroups).

## References

* Bijan Davvaz, Akbar Dehghan-Nezhad, *Chemical Examples in Hypergroups*, arXiv:1008.2438 (2010)
  (source licensed under CC BY 3.0).
-/

@[expose] public section

/-! ### Section 1: Set-Valued Binary Hyperoperations -/

namespace Hyperop
section Liftings
variable {H : Type*}

/-- Left element-to-set lifting `x ∘ B = ⋃ b ∈ B, hop x b` of a binary hyperoperation. -/
def hopLeft (hop : H → H → Set H) (x : H) (B : Set H) : Set H := ⋃ b ∈ B, hop x b

/-- Definitional unfolding of `Hyperop.hopLeft`. -/
lemma hopLeft_def (hop : H → H → Set H) (x : H) (B : Set H) :
    hopLeft hop x B = ⋃ b ∈ B, hop x b := rfl

/-- Membership characterization for `Hyperop.hopLeft`. -/
@[simp, grind =] lemma mem_hopLeft_iff {hop : H → H → Set H} {x z : H} {B : Set H} :
    z ∈ hopLeft hop x B ↔ ∃ b ∈ B, z ∈ hop x b := by simp [hopLeft_def]

/-- Left element-to-set lifting of the empty set is empty. -/
@[simp] lemma hopLeft_empty (hop : H → H → Set H) (x : H) : hopLeft hop x ∅ = ∅ := by
  simp [hopLeft_def]

/-- Left element-to-set lifting of a singleton `{b}` recovers `hop x b`. -/
@[simp] lemma hopLeft_singleton (hop : H → H → Set H) (x b : H) : hopLeft hop x {b} = hop x b := by
  simp [hopLeft_def]

/-- Left element-to-set lifting distributes over binary set unions in the right argument. -/
lemma hopLeft_union (hop : H → H → Set H) (x : H) (B₁ B₂ : Set H) :
    hopLeft hop x (B₁ ∪ B₂) = hopLeft hop x B₁ ∪ hopLeft hop x B₂ := by
  ext z; simp only [mem_hopLeft_iff, Set.mem_union]
  exact ⟨fun ⟨b, hb, hz⟩ ↦ hb.elim (fun h ↦ .inl ⟨b, h, hz⟩) (fun h ↦ .inr ⟨b, h, hz⟩),
    fun h ↦ h.elim (fun ⟨b, hb, hz⟩ ↦ ⟨b, .inl hb, hz⟩) (fun ⟨b, hb, hz⟩ ↦ ⟨b, .inr hb, hz⟩)⟩

/-- Left element-to-set lifting is monotone in the set argument. -/
lemma hopLeft_mono {hop : H → H → Set H} {x : H} {B₁ B₂ : Set H} (hB : B₁ ⊆ B₂) :
    hopLeft hop x B₁ ⊆ hopLeft hop x B₂ := fun _ hz ↦ by
  rcases mem_hopLeft_iff.mp hz with ⟨b, hb, hzb⟩; exact mem_hopLeft_iff.mpr ⟨b, hB hb, hzb⟩

/-- Right set-to-element lifting `A ∘ y = ⋃ a ∈ A, hop a y` of a binary hyperoperation. -/
def hopRight (hop : H → H → Set H) (A : Set H) (y : H) : Set H := ⋃ a ∈ A, hop a y

/-- Definitional unfolding of `Hyperop.hopRight`. -/
lemma hopRight_def (hop : H → H → Set H) (A : Set H) (y : H) :
    hopRight hop A y = ⋃ a ∈ A, hop a y := rfl

/-- Membership characterization for `Hyperop.hopRight`. -/
@[simp, grind =] lemma mem_hopRight_iff {hop : H → H → Set H} {A : Set H} {y z : H} :
    z ∈ hopRight hop A y ↔ ∃ a ∈ A, z ∈ hop a y := by simp [hopRight_def]

/-- Right set-to-element lifting of the empty set is empty. -/
@[simp] lemma hopRight_empty (hop : H → H → Set H) (y : H) : hopRight hop ∅ y = ∅ := by
  simp [hopRight_def]

/-- Right set-to-element lifting of a singleton `{a}` recovers `hop a y`. -/
@[simp] lemma hopRight_singleton (hop : H → H → Set H) (a y : H) :
    hopRight hop {a} y = hop a y := by simp [hopRight_def]

/-- Right set-to-element lifting distributes over binary set unions in the left argument. -/
lemma hopRight_union (hop : H → H → Set H) (A₁ A₂ : Set H) (y : H) :
    hopRight hop (A₁ ∪ A₂) y = hopRight hop A₁ y ∪ hopRight hop A₂ y := by
  ext z; simp only [mem_hopRight_iff, Set.mem_union]
  exact ⟨fun ⟨a, ha, hz⟩ ↦ ha.elim (fun h ↦ .inl ⟨a, h, hz⟩) (fun h ↦ .inr ⟨a, h, hz⟩),
    fun h ↦ h.elim (fun ⟨a, ha, hz⟩ ↦ ⟨a, .inl ha, hz⟩) (fun ⟨a, ha, hz⟩ ↦ ⟨a, .inr ha, hz⟩)⟩

/-- Right set-to-element lifting is monotone in the set argument. -/
lemma hopRight_mono {hop : H → H → Set H} {A₁ A₂ : Set H} {y : H} (hA : A₁ ⊆ A₂) :
    hopRight hop A₁ y ⊆ hopRight hop A₂ y := fun _ hz ↦ by
  rcases mem_hopRight_iff.mp hz with ⟨a, ha, hza⟩; exact mem_hopRight_iff.mpr ⟨a, hA ha, hza⟩

/-- Setwise lifting `A ∘ B = ⋃ a ∈ A, ⋃ b ∈ B, hop a b` of a binary hyperoperation. -/
def hopSet (hop : H → H → Set H) (A B : Set H) : Set H := ⋃ a ∈ A, ⋃ b ∈ B, hop a b

/-- Definitional unfolding of `Hyperop.hopSet`. -/
lemma hopSet_def (hop : H → H → Set H) (A B : Set H) :
    hopSet hop A B = ⋃ a ∈ A, ⋃ b ∈ B, hop a b := rfl

/-- Membership characterization for `Hyperop.hopSet`. -/
@[simp, grind =] lemma mem_hopSet_iff {hop : H → H → Set H} {A B : Set H} {z : H} :
    z ∈ hopSet hop A B ↔ ∃ a ∈ A, ∃ b ∈ B, z ∈ hop a b := by simp [hopSet_def]

/-- Setwise hyperoperation lifting with `∅` on the left is empty. -/
@[simp] lemma hopSet_empty_left (hop : H → H → Set H) (B : Set H) : hopSet hop ∅ B = ∅ := by
  simp [hopSet_def]

/-- Setwise hyperoperation lifting with `∅` on the right is empty. -/
@[simp] lemma hopSet_empty_right (hop : H → H → Set H) (A : Set H) : hopSet hop A ∅ = ∅ := by
  simp [hopSet_def]

/-- Setwise lifting with a singleton `{x}` on the left reduces to `hopLeft`. -/
@[simp] lemma hopSet_singleton_left (hop : H → H → Set H) (x : H) (B : Set H) :
    hopSet hop {x} B = hopLeft hop x B := by ext z; simp

/-- Setwise lifting with a singleton `{y}` on the right reduces to `hopRight`. -/
@[simp] lemma hopSet_singleton_right (hop : H → H → Set H) (A : Set H) (y : H) :
    hopSet hop A {y} = hopRight hop A y := by ext z; simp

/-- Evaluating `hopSet` on two singletons recovers the underlying hyperoperation. -/
lemma hopSet_singleton_singleton (hop : H → H → Set H) (x y : H) :
    hopSet hop {x} {y} = hop x y := by simp

/-- Setwise hyperoperation lifting is monotone in both set arguments. -/
lemma hopSet_mono {hop : H → H → Set H} {A₁ A₂ B₁ B₂ : Set H} (hA : A₁ ⊆ A₂) (hB : B₁ ⊆ B₂) :
    hopSet hop A₁ B₁ ⊆ hopSet hop A₂ B₂ := fun _ hz ↦ by
  rcases mem_hopSet_iff.mp hz with ⟨a, ha, b, hb, hzab⟩
  exact mem_hopSet_iff.mpr ⟨a, hA ha, b, hB hb, hzab⟩

/-- Setwise hyperoperation lifting distributes over binary unions on the left. -/
lemma hopSet_union_left (hop : H → H → Set H) (A₁ A₂ B : Set H) :
    hopSet hop (A₁ ∪ A₂) B = hopSet hop A₁ B ∪ hopSet hop A₂ B := by
  ext z; simp only [mem_hopSet_iff, Set.mem_union]
  exact ⟨fun ⟨a, ha, b, hb, hz⟩ ↦
      ha.elim (fun h ↦ .inl ⟨a, h, b, hb, hz⟩) (fun h ↦ .inr ⟨a, h, b, hb, hz⟩),
    fun h ↦ h.elim (fun ⟨a, ha, b, hb, hz⟩ ↦ ⟨a, .inl ha, b, hb, hz⟩)
      (fun ⟨a, ha, b, hb, hz⟩ ↦ ⟨a, .inr ha, b, hb, hz⟩)⟩

/-- Setwise hyperoperation lifting distributes over binary unions on the right. -/
lemma hopSet_union_right (hop : H → H → Set H) (A B₁ B₂ : Set H) :
    hopSet hop A (B₁ ∪ B₂) = hopSet hop A B₁ ∪ hopSet hop A B₂ := by
  ext z; simp only [mem_hopSet_iff, Set.mem_union]
  exact ⟨fun ⟨a, ha, b, hb, hz⟩ ↦
      hb.elim (fun h ↦ .inl ⟨a, ha, b, h, hz⟩) (fun h ↦ .inr ⟨a, ha, b, h, hz⟩),
    fun h ↦ h.elim (fun ⟨a, ha, b, hb, hz⟩ ↦ ⟨a, ha, b, .inl hb, hz⟩)
      (fun ⟨a, ha, b, hb, hz⟩ ↦ ⟨a, ha, b, .inr hb, hz⟩)⟩

/-- Right-associated finite-list hyperproduct with empty-list scalar default `e`. -/
def hopList (hop : H → H → Set H) (e : H) : List H → Set H
  | [] => {e}
  | [x] => {x}
  | x :: y :: xs => hopLeft hop x (hopList hop e (y :: xs))

/-- The finite-list hyperproduct of the empty list is `{e}`. -/
@[simp, grind =] lemma hopList_nil (hop : H → H → Set H) (e : H) : hopList hop e [] = {e} := rfl

/-- The finite-list hyperproduct of a singleton list `[x]` is `{x}`. -/
@[simp, grind =] lemma hopList_singleton (hop : H → H → Set H) (e x : H) :
    hopList hop e [x] = {x} := rfl

/-- Right-associated recursion of `hopList` on lists of length at least two. -/
@[simp, grind =] lemma hopList_cons_cons (hop : H → H → Set H) (e x y : H) (xs : List H) :
    hopList hop e (x :: y :: xs) = hopLeft hop x (hopList hop e (y :: xs)) := rfl

/-- When `e` is a right scalar identity (`hop x e = {x}`), `hopList` satisfies the uniform `cons`
recursion `hopList hop e (x :: xs) = hopLeft hop x (hopList hop e xs)` for every list `xs`. -/
lemma hopList_cons_of_right_id {hop : H → H → Set H} {e : H} (he : ∀ x : H, hop x e = {x})
    (x : H) (xs : List H) : hopList hop e (x :: xs) = hopLeft hop x (hopList hop e xs) :=
  match xs with
  | [] => by simp [he x]
  | _ :: _ => rfl

end Liftings

section Predicates
variable {H H' R : Type*}

/-- A binary hyperoperation is total if every hyperproduct `hop x y` is nonempty. -/
def IsTotal (hop : H → H → Set H) : Prop := ∀ x y : H, (hop x y).Nonempty

/-- Definitional unfolding of `Hyperop.IsTotal`. -/
lemma isTotal_def (hop : H → H → Set H) : IsTotal hop = ∀ x y : H, (hop x y).Nonempty := rfl

/-- Characterization of `Hyperop.IsTotal` by nonemptiness of all binary hyperproducts. -/
@[grind =] lemma isTotal_iff {hop : H → H → Set H} :
    IsTotal hop ↔ ∀ x y : H, (hop x y).Nonempty := Iff.rfl

/-- A binary hyperoperation is associative if `(x ∘ y) ∘ z = x ∘ (y ∘ z)` for all `x, y, z : H`. -/
def IsAssoc (hop : H → H → Set H) : Prop :=
  ∀ a b c : H, hopRight hop (hop a b) c = hopLeft hop a (hop b c)

/-- Definitional unfolding of `Hyperop.IsAssoc`. -/
lemma isAssoc_def (hop : H → H → Set H) :
    IsAssoc hop = ∀ a b c : H, hopRight hop (hop a b) c = hopLeft hop a (hop b c) := rfl

/-- Characterization of `Hyperop.IsAssoc` by elementwise associativity. -/
@[grind =] lemma isAssoc_iff {hop : H → H → Set H} :
    IsAssoc hop ↔ ∀ a b c : H, hopRight hop (hop a b) c = hopLeft hop a (hop b c) := Iff.rfl

/-- Pointwise associativity of `hop` lifts to full setwise associativity on `Set H`. -/
theorem IsAssoc.hopSet_assoc {hop : H → H → Set H} (h : IsAssoc hop) (A B C : Set H) :
    hopSet hop (hopSet hop A B) C = hopSet hop A (hopSet hop B C) := by
  ext z; simp only [mem_hopSet_iff]; constructor
  · rintro ⟨u, ⟨a, ha, b, hb, hu⟩, c, hc, hzu⟩
    have hz : z ∈ hopRight hop (hop a b) c := mem_hopRight_iff.mpr ⟨u, hu, hzu⟩
    rw [h a b c, mem_hopLeft_iff] at hz
    rcases hz with ⟨v, hv, hzv⟩; exact ⟨a, ha, v, ⟨b, hb, c, hc, hv⟩, hzv⟩
  · rintro ⟨a, ha, v, ⟨b, hb, c, hc, hv⟩, hzv⟩
    have hz : z ∈ hopLeft hop a (hop b c) := mem_hopLeft_iff.mpr ⟨v, hv, hzv⟩
    rw [← h a b c, mem_hopRight_iff] at hz
    rcases hz with ⟨u, hu, hzu⟩; exact ⟨u, ⟨a, ha, b, hb, hu⟩, c, hc, hzu⟩

/-- A hyperoperation is associative on elements if and only if `hopSet` is associative on sets. -/
theorem isAssoc_iff_hopSet_assoc {hop : H → H → Set H} :
    IsAssoc hop ↔ ∀ A B C : Set H, hopSet hop (hopSet hop A B) C = hopSet hop A (hopSet hop B C) :=
  ⟨IsAssoc.hopSet_assoc, fun h a b c ↦ by simpa using h {a} {b} {c}⟩

/-- A binary hyperoperation is commutative if `hop a b = hop b a` for all `a, b : H`. -/
def IsComm (hop : H → H → Set H) : Prop := ∀ a b : H, hop a b = hop b a

/-- Definitional unfolding of `Hyperop.IsComm`. -/
lemma isComm_def (hop : H → H → Set H) : IsComm hop = ∀ a b : H, hop a b = hop b a := rfl

/-- Characterization of `Hyperop.IsComm` by elementwise commutativity. -/
@[grind =] lemma isComm_iff {hop : H → H → Set H} :
    IsComm hop ↔ ∀ a b : H, hop a b = hop b a := Iff.rfl

/-- Pointwise commutativity of `hop` lifts to setwise commutativity of `hopSet`. -/
theorem IsComm.hopSet_comm {hop : H → H → Set H} (h : IsComm hop) (A B : Set H) :
    hopSet hop A B = hopSet hop B A := by
  ext z; simp only [mem_hopSet_iff]
  exact ⟨fun ⟨a, ha, b, hb, hz⟩ ↦ ⟨b, hb, a, ha, h a b ▸ hz⟩,
    fun ⟨b, hb, a, ha, hz⟩ ↦ ⟨a, ha, b, hb, h b a ▸ hz⟩⟩

/-- A hyperoperation is commutative on elements if and only if `hopSet` is commutative on sets. -/
theorem isComm_iff_hopSet_comm {hop : H → H → Set H} :
    IsComm hop ↔ ∀ A B : Set H, hopSet hop A B = hopSet hop B A :=
  ⟨IsComm.hopSet_comm, fun h a b ↦ by simpa only [hopSet_singleton_singleton] using h {a} {b}⟩

/-- A binary hyperoperation is reproductive if `a ∘ H = H` and `H ∘ a = H` for every `a : H`. -/
def IsReproductive (hop : H → H → Set H) : Prop :=
  ∀ a : H, hopLeft hop a Set.univ = Set.univ ∧ hopRight hop Set.univ a = Set.univ

/-- Definitional unfolding of `Hyperop.IsReproductive`. -/
lemma isReproductive_def (hop : H → H → Set H) :
    IsReproductive hop =
      ∀ a : H, hopLeft hop a Set.univ = Set.univ ∧ hopRight hop Set.univ a = Set.univ := rfl

/-- Characterization of `Hyperop.IsReproductive` by two-sided reproduction. -/
@[grind =] lemma isReproductive_iff {hop : H → H → Set H} :
    IsReproductive hop ↔
      ∀ a : H, hopLeft hop a Set.univ = Set.univ ∧ hopRight hop Set.univ a = Set.univ := Iff.rfl

/-- Elementwise solvability characterization of `IsReproductive`: for all `a, b : H`, there exist
`u, v : H` such that `b ∈ hop a u` and `b ∈ hop v a`. -/
theorem isReproductive_iff_forall_exists {hop : H → H → Set H} :
    IsReproductive hop ↔ ∀ a b : H, (∃ u : H, b ∈ hop a u) ∧ (∃ v : H, b ∈ hop v a) := by
  simp only [isReproductive_iff, Set.eq_univ_iff_forall, mem_hopLeft_iff, mem_hopRight_iff,
    Set.mem_univ, true_and]
  exact ⟨fun h a b ↦ ⟨(h a).1 b, (h a).2 b⟩, fun h a ↦ ⟨fun b ↦ (h a b).1, fun b ↦ (h a b).2⟩⟩

/-- Reproductivity does not imply totality on nontrivial carriers: the diagonal-universal
hyperoperation on `Bool` (`hop a b = univ` when `a = b` and `∅` otherwise) is reproductive
without being total. -/
theorem exists_isReproductive_not_isTotal :
    ∃ hop : Bool → Bool → Set Bool, IsReproductive hop ∧ ¬IsTotal hop := by
  refine ⟨fun a b ↦ if a = b then Set.univ else ∅, ?_, ?_⟩
  · rw [isReproductive_iff_forall_exists]; exact fun a _ ↦ ⟨⟨a, by simp⟩, ⟨a, by simp⟩⟩
  · rw [isTotal_iff]; push Not; exact ⟨false, true, by simp⟩

/-- Totality, associativity, and commutativity do not imply reproductivity on nontrivial carriers:
the constant `{false}` hyperoperation on `Bool` satisfies all three but misses `true`. -/
theorem exists_isTotal_isAssoc_isComm_not_isReproductive :
    ∃ hop : Bool → Bool → Set Bool,
      IsTotal hop ∧ IsAssoc hop ∧ IsComm hop ∧ ¬IsReproductive hop := by
  refine ⟨fun _ _ ↦ {false}, fun _ _ ↦ ⟨false, rfl⟩, fun _ _ _ ↦ ?_, fun _ _ ↦ rfl, ?_⟩
  · ext z; simp [hopRight_def, hopLeft_def]
  · intro h; obtain ⟨_, hu⟩ := ((isReproductive_iff_forall_exists.mp h) false true).1; simp at hu

/-- A Marty hypergroup hyperoperation is a total, associative, reproductive binary
hyperoperation. -/
def IsMartyHypergroup (hop : H → H → Set H) : Prop :=
  IsTotal hop ∧ IsAssoc hop ∧ IsReproductive hop

/-- Definitional unfolding of `Hyperop.IsMartyHypergroup`. -/
lemma isMartyHypergroup_def (hop : H → H → Set H) :
    IsMartyHypergroup hop = (IsTotal hop ∧ IsAssoc hop ∧ IsReproductive hop) := rfl

/-- Characterization of `Hyperop.IsMartyHypergroup` as totality, associativity, and
reproductivity. -/
@[grind =] lemma isMartyHypergroup_iff {hop : H → H → Set H} :
    IsMartyHypergroup hop ↔ IsTotal hop ∧ IsAssoc hop ∧ IsReproductive hop := Iff.rfl

/-- An element `e : H` is a two-sided scalar identity for `hop` if `hop e x = {x}` and
`hop x e = {x}` for every `x : H`. -/
def IsScalarId (hop : H → H → Set H) (e : H) : Prop := ∀ x : H, hop e x = {x} ∧ hop x e = {x}

/-- Definitional unfolding of `Hyperop.IsScalarId`. -/
lemma isScalarId_def (hop : H → H → Set H) (e : H) :
    IsScalarId hop e = ∀ x : H, hop e x = {x} ∧ hop x e = {x} := rfl

/-- Characterization of `Hyperop.IsScalarId` by left and right scalar identity equations. -/
@[grind =] lemma isScalarId_iff {hop : H → H → Set H} {e : H} :
    IsScalarId hop e ↔ ∀ x : H, hop e x = {x} ∧ hop x e = {x} := Iff.rfl

/-- Under a scalar identity `e`, finite-list hyperproducts satisfy the uniform `cons` law. -/
theorem IsScalarId.hopList_cons {hop : H → H → Set H} {e : H} (he : IsScalarId hop e)
    (x : H) (xs : List H) : hopList hop e (x :: xs) = hopLeft hop x (hopList hop e xs) :=
  hopList_cons_of_right_id (fun y ↦ (he y).2) x xs

/-- A hypermonoid structure on `(hop, e)` is a total, associative hyperoperation with two-sided
scalar identity `e`. -/
def IsHypermonoid (hop : H → H → Set H) (e : H) : Prop :=
  IsTotal hop ∧ IsAssoc hop ∧ IsScalarId hop e

/-- Definitional unfolding of `Hyperop.IsHypermonoid`. -/
lemma isHypermonoid_def (hop : H → H → Set H) (e : H) :
    IsHypermonoid hop e = (IsTotal hop ∧ IsAssoc hop ∧ IsScalarId hop e) := rfl

/-- Characterization of `Hyperop.IsHypermonoid` as totality, associativity, and scalar identity. -/
@[grind =] lemma isHypermonoid_iff {hop : H → H → Set H} {e : H} :
    IsHypermonoid hop e ↔ IsTotal hop ∧ IsAssoc hop ∧ IsScalarId hop e := Iff.rfl

/-- A commutative hypermonoid structure on `(hop, e)` is a hypermonoid with commutative `hop`. -/
def IsCommHypermonoid (hop : H → H → Set H) (e : H) : Prop := IsHypermonoid hop e ∧ IsComm hop

/-- Definitional unfolding of `Hyperop.IsCommHypermonoid`. -/
lemma isCommHypermonoid_def (hop : H → H → Set H) (e : H) :
    IsCommHypermonoid hop e = (IsHypermonoid hop e ∧ IsComm hop) := rfl

/-- Characterization of `Hyperop.IsCommHypermonoid` as a commutative hypermonoid. -/
@[grind =] lemma isCommHypermonoid_iff {hop : H → H → Set H} {e : H} :
    IsCommHypermonoid hop e ↔ IsHypermonoid hop e ∧ IsComm hop := Iff.rfl

/-- Inclusion homomorphism predicate `∀ x y, f '' hop x y ⊆ hop' (f x) (f y)`. -/
def IsInclusionHom (hop : H → H → Set H) (hop' : H' → H' → Set H') (f : H → H') : Prop :=
  ∀ x y : H, f '' hop x y ⊆ hop' (f x) (f y)

/-- Definitional unfolding of `Hyperop.IsInclusionHom`. -/
lemma isInclusionHom_def (hop : H → H → Set H) (hop' : H' → H' → Set H') (f : H → H') :
    IsInclusionHom hop hop' f = ∀ x y : H, f '' hop x y ⊆ hop' (f x) (f y) := rfl

/-- Characterization of `Hyperop.IsInclusionHom` by setwise image inclusion. -/
@[grind =] lemma isInclusionHom_iff {hop : H → H → Set H} {hop' : H' → H' → Set H'}
    {f : H → H'} : IsInclusionHom hop hop' f ↔ ∀ x y : H, f '' hop x y ⊆ hop' (f x) (f y) :=
  Iff.rfl

/-- An inclusion homomorphism satisfies `f '' (A ∘ B) ⊆ (f '' A) ∘' (f '' B)` for all sets. -/
theorem IsInclusionHom.image_hopSet_subset {hop : H → H → Set H} {hop' : H' → H' → Set H'}
    {f : H → H'} (hf : IsInclusionHom hop hop' f) (A B : Set H) :
    f '' hopSet hop A B ⊆ hopSet hop' (f '' A) (f '' B) := by
  rintro _ ⟨z, hz, rfl⟩; rcases mem_hopSet_iff.mp hz with ⟨a, ha, b, hb, hzab⟩
  exact mem_hopSet_iff.mpr ⟨f a, ⟨a, ha, rfl⟩, f b, ⟨b, hb, rfl⟩, hf a b ⟨z, hzab, rfl⟩⟩

/-- Good (strong) homomorphism predicate `∀ x y, f '' hop x y = hop' (f x) (f y)`. -/
def IsGoodHom (hop : H → H → Set H) (hop' : H' → H' → Set H') (f : H → H') : Prop :=
  ∀ x y : H, f '' hop x y = hop' (f x) (f y)

/-- Definitional unfolding of `Hyperop.IsGoodHom`. -/
lemma isGoodHom_def (hop : H → H → Set H) (hop' : H' → H' → Set H') (f : H → H') :
    IsGoodHom hop hop' f = ∀ x y : H, f '' hop x y = hop' (f x) (f y) := rfl

/-- Characterization of `Hyperop.IsGoodHom` by exact setwise image preservation. -/
@[grind =] lemma isGoodHom_iff {hop : H → H → Set H} {hop' : H' → H' → Set H'} {f : H → H'} :
    IsGoodHom hop hop' f ↔ ∀ x y : H, f '' hop x y = hop' (f x) (f y) := Iff.rfl

/-- Every good homomorphism is an inclusion homomorphism. -/
theorem IsGoodHom.isInclusionHom {hop : H → H → Set H} {hop' : H' → H' → Set H'} {f : H → H'}
    (hf : IsGoodHom hop hop' f) : IsInclusionHom hop hop' f := fun x y ↦ (hf x y).subset

/-- A good homomorphism commutes with setwise hyperproducts `hopSet`. -/
theorem IsGoodHom.image_hopSet {hop : H → H → Set H} {hop' : H' → H' → Set H'} {f : H → H'}
    (hf : IsGoodHom hop hop' f) (A B : Set H) :
    f '' hopSet hop A B = hopSet hop' (f '' A) (f '' B) := by
  refine Set.Subset.antisymm (hf.isInclusionHom.image_hopSet_subset A B) fun w hw ↦ ?_
  rcases mem_hopSet_iff.mp hw with ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, hwab⟩
  rw [← hf a b] at hwab; rcases hwab with ⟨z, hz, rfl⟩
  exact ⟨z, mem_hopSet_iff.mpr ⟨a, ha, b, hb, hz⟩, rfl⟩

/-- Two-sided setwise distributivity of `mul : R → R → R` over `hadd : R → R → Set R`. -/
def IsDistributive (hadd : R → R → Set R) (mul : R → R → R) : Prop :=
  (∀ x y z : R, (mul x ·) '' hadd y z = hadd (mul x y) (mul x z)) ∧
    ∀ x y z : R, (mul · z) '' hadd x y = hadd (mul x z) (mul y z)

/-- Definitional unfolding of `Hyperop.IsDistributive`. -/
lemma isDistributive_def (hadd : R → R → Set R) (mul : R → R → R) :
    IsDistributive hadd mul =
      ((∀ x y z : R, (mul x ·) '' hadd y z = hadd (mul x y) (mul x z)) ∧
        ∀ x y z : R, (mul · z) '' hadd x y = hadd (mul x z) (mul y z)) := rfl

/-- Characterization of `Hyperop.IsDistributive` by left and right distributivity equations. -/
@[grind =] lemma isDistributive_iff {hadd : R → R → Set R} {mul : R → R → R} :
    IsDistributive hadd mul ↔
      (∀ x y z : R, (mul x ·) '' hadd y z = hadd (mul x y) (mul x z)) ∧
        ∀ x y z : R, (mul · z) '' hadd x y = hadd (mul x z) (mul y z) := Iff.rfl

/-- Left distributivity `x * (y + z) = x * y + x * z` extracted from `IsDistributive`. -/
theorem IsDistributive.left_distrib {hadd : R → R → Set R} {mul : R → R → R}
    (hd : IsDistributive hadd mul) (x y z : R) :
    (mul x ·) '' hadd y z = hadd (mul x y) (mul x z) := hd.1 x y z

/-- Right distributivity `(x + y) * z = x * z + y * z` extracted from `IsDistributive`. -/
theorem IsDistributive.right_distrib {hadd : R → R → Set R} {mul : R → R → R}
    (hd : IsDistributive hadd mul) (x y z : R) :
    (mul · z) '' hadd x y = hadd (mul x z) (mul y z) := hd.2 x y z

/-- Left multiplication distributes over setwise hyperaddition `hopSet`. -/
theorem IsDistributive.image_mul_left_hopSet {hadd : R → R → Set R} {mul : R → R → R}
    (hd : IsDistributive hadd mul) (x : R) (A B : Set R) :
    (mul x ·) '' hopSet hadd A B = hopSet hadd ((mul x ·) '' A) ((mul x ·) '' B) :=
  IsGoodHom.image_hopSet (hd.left_distrib x) A B

/-- Right multiplication distributes over setwise hyperaddition `hopSet`. -/
theorem IsDistributive.image_mul_right_hopSet {hadd : R → R → Set R} {mul : R → R → R}
    (hd : IsDistributive hadd mul) (A B : Set R) (z : R) :
    (mul · z) '' hopSet hadd A B = hopSet hadd ((mul · z) '' A) ((mul · z) '' B) :=
  IsGoodHom.image_hopSet (fun x y ↦ hd.right_distrib x y z) A B

/-- Left multiplication distributes over `hopLeft`. -/
theorem IsDistributive.image_mul_left_hopLeft {hadd : R → R → Set R} {mul : R → R → R}
    (hd : IsDistributive hadd mul) (x y : R) (B : Set R) :
    (mul x ·) '' hopLeft hadd y B = hopLeft hadd (mul x y) ((mul x ·) '' B) := by
  simpa only [← hopSet_singleton_left, Set.image_singleton] using
    hd.image_mul_left_hopSet x {y} B

/-- Right multiplication distributes over `hopRight`. -/
theorem IsDistributive.image_mul_right_hopRight {hadd : R → R → Set R} {mul : R → R → R}
    (hd : IsDistributive hadd mul) (A : Set R) (y z : R) :
    (mul · z) '' hopRight hadd A y = hopRight hadd ((mul · z) '' A) (mul y z) := by
  simpa only [← hopSet_singleton_right, Set.image_singleton] using
    hd.image_mul_right_hopSet A {y} z

private lemma IsDistributive.image_mul_right_hopLeft {hadd : R → R → Set R} {mul : R → R → R}
    (hd : IsDistributive hadd mul) (x : R) (B : Set R) (z : R) :
    (mul · z) '' hopLeft hadd x B = hopLeft hadd (mul x z) ((mul · z) '' B) := by
  simpa only [← hopSet_singleton_left, Set.image_singleton] using
    hd.image_mul_right_hopSet {x} B z

/-- Left multiplication distributes over finite-list hyperproducts `hopList` whenever `zero`
absorbs on the right (`mul x zero = zero`). -/
theorem IsDistributive.image_mul_left_hopList {hadd : R → R → Set R} {mul : R → R → R} {zero : R}
    (hd : IsDistributive hadd mul) (hzero : ∀ x : R, mul x zero = zero) (x : R) (l : List R) :
    (mul x ·) '' hopList hadd zero l = hopList hadd zero (l.map (mul x ·)) :=
  match l with
  | [] => by simp [hzero x]
  | [_] => by simp
  | a :: b :: xs => by
    simp only [List.map_cons, hopList_cons_cons, hd.image_mul_left_hopLeft,
      hd.image_mul_left_hopList hzero x (b :: xs)]

/-- Right multiplication distributes over finite-list hyperproducts `hopList` whenever `zero`
absorbs on the left (`mul zero z = zero`). -/
theorem IsDistributive.image_mul_right_hopList {hadd : R → R → Set R} {mul : R → R → R} {zero : R}
    (hd : IsDistributive hadd mul) (hzero : ∀ z : R, mul zero z = zero) (l : List R) (z : R) :
    (mul · z) '' hopList hadd zero l = hopList hadd zero (l.map (mul · z)) :=
  match l with
  | [] => by simp [hzero z]
  | [_] => by simp
  | a :: b :: xs => by
    simp only [List.map_cons, hopList_cons_cons, hd.image_mul_right_hopLeft,
      hd.image_mul_right_hopList hzero (b :: xs) z]

end Predicates
end Hyperop

/-! ### Section 2: Core Typeclasses (`HyperAdd`, `AddMartyHypergroup`, `Polygroup`,
`AddCanonicalHypergroup`) -/

/-- Typeclass equipping a carrier `H` with a set-valued binary hyperaddition `H → H → Set H`. -/
class HyperAdd (H : Type*) where
  /-- The binary hyperaddition `x + y ⊆ H` on `H`. -/
  hadd : H → H → Set H

section HyperAddLiftings
variable {H : Type*} [HyperAdd H]

/-- Left element-to-set hyperaddition `x + B = ⋃ b ∈ B, hadd x b`. -/
def haddLeft (x : H) (B : Set H) : Set H := Hyperop.hopLeft HyperAdd.hadd x B

/-- Definitional unfolding of `haddLeft`. -/
lemma haddLeft_def (x : H) (B : Set H) : haddLeft x B = Hyperop.hopLeft HyperAdd.hadd x B := rfl

/-- Right set-to-element hyperaddition `A + y = ⋃ a ∈ A, hadd a y`. -/
def haddRight (A : Set H) (y : H) : Set H := Hyperop.hopRight HyperAdd.hadd A y

/-- Definitional unfolding of `haddRight`. -/
lemma haddRight_def (A : Set H) (y : H) : haddRight A y = Hyperop.hopRight HyperAdd.hadd A y := rfl

/-- Setwise hyperaddition `A + B = ⋃ a ∈ A, ⋃ b ∈ B, hadd a b`. -/
def haddSet (A B : Set H) : Set H := Hyperop.hopSet HyperAdd.hadd A B

/-- Definitional unfolding of `haddSet`. -/
lemma haddSet_def (A B : Set H) : haddSet A B = Hyperop.hopSet HyperAdd.hadd A B := rfl

/-- Membership characterization for `haddLeft`. -/
@[simp, grind =] lemma mem_haddLeft_iff {x z : H} {B : Set H} :
    z ∈ haddLeft x B ↔ ∃ b ∈ B, z ∈ HyperAdd.hadd x b := Hyperop.mem_hopLeft_iff

/-- Membership characterization for `haddRight`. -/
@[simp, grind =] lemma mem_haddRight_iff {A : Set H} {y z : H} :
    z ∈ haddRight A y ↔ ∃ a ∈ A, z ∈ HyperAdd.hadd a y := Hyperop.mem_hopRight_iff

/-- Membership characterization for `haddSet`. -/
@[simp, grind =] lemma mem_haddSet_iff {A B : Set H} {z : H} :
    z ∈ haddSet A B ↔ ∃ a ∈ A, ∃ b ∈ B, z ∈ HyperAdd.hadd a b := Hyperop.mem_hopSet_iff

/-- Left element-to-set hyperaddition with `∅` is empty. -/
@[simp] lemma haddLeft_empty (x : H) : haddLeft x ∅ = ∅ := Hyperop.hopLeft_empty HyperAdd.hadd x

/-- Right set-to-element hyperaddition with `∅` is empty. -/
@[simp] lemma haddRight_empty (y : H) : haddRight ∅ y = ∅ := Hyperop.hopRight_empty HyperAdd.hadd y

/-- Setwise hyperaddition with `∅` on the left is empty. -/
@[simp] lemma haddSet_empty_left (B : Set H) : haddSet ∅ B = ∅ :=
  Hyperop.hopSet_empty_left HyperAdd.hadd B

/-- Setwise hyperaddition with `∅` on the right is empty. -/
@[simp] lemma haddSet_empty_right (A : Set H) : haddSet A ∅ = ∅ :=
  Hyperop.hopSet_empty_right HyperAdd.hadd A

/-- Setwise hyperaddition with a singleton `{x}` on the left reduces to `haddLeft`. -/
@[simp, grind =] lemma haddSet_singleton_left (x : H) (B : Set H) :
    haddSet {x} B = haddLeft x B := Hyperop.hopSet_singleton_left HyperAdd.hadd x B

/-- Setwise hyperaddition with a singleton `{y}` on the right reduces to `haddRight`. -/
@[simp, grind =] lemma haddSet_singleton_right (A : Set H) (y : H) :
    haddSet A {y} = haddRight A y := Hyperop.hopSet_singleton_right HyperAdd.hadd A y

/-- Left element-to-set hyperaddition with a singleton `{b}` equals `HyperAdd.hadd x b`. -/
@[simp, grind =] lemma haddLeft_singleton (x b : H) : haddLeft x {b} = HyperAdd.hadd x b :=
  Hyperop.hopLeft_singleton HyperAdd.hadd x b

/-- Right set-to-element hyperaddition with a singleton `{a}` equals `HyperAdd.hadd a y`. -/
@[simp, grind =] lemma haddRight_singleton (a y : H) : haddRight {a} y = HyperAdd.hadd a y :=
  Hyperop.hopRight_singleton HyperAdd.hadd a y

/-- Setwise hyperaddition on singletons equals elementwise hyperaddition. -/
lemma haddSet_singleton_singleton (x y : H) : haddSet {x} {y} = HyperAdd.hadd x y :=
  Hyperop.hopSet_singleton_singleton HyperAdd.hadd x y

/-- Monotonicity of `haddLeft` in the set argument. -/
lemma haddLeft_mono {x : H} {B₁ B₂ : Set H} (hB : B₁ ⊆ B₂) : haddLeft x B₁ ⊆ haddLeft x B₂ :=
  Hyperop.hopLeft_mono hB

/-- Monotonicity of `haddRight` in the set argument. -/
lemma haddRight_mono {A₁ A₂ : Set H} {y : H} (hA : A₁ ⊆ A₂) : haddRight A₁ y ⊆ haddRight A₂ y :=
  Hyperop.hopRight_mono hA

/-- Monotonicity of `haddSet` in both set arguments. -/
lemma haddSet_mono {A₁ A₂ B₁ B₂ : Set H} (hA : A₁ ⊆ A₂) (hB : B₁ ⊆ B₂) :
    haddSet A₁ B₁ ⊆ haddSet A₂ B₂ := Hyperop.hopSet_mono hA hB

end HyperAddLiftings

section HaddList
variable {H : Type*} [HyperAdd H] [Zero H]

/-- Right-associated finite-list hypersum `x₁ + (x₂ + ⋯ + xₙ)` with empty sum `{0}`. -/
def haddList (l : List H) : Set H := Hyperop.hopList HyperAdd.hadd 0 l

/-- Definitional unfolding of `haddList`. -/
lemma haddList_def (l : List H) : haddList l = Hyperop.hopList HyperAdd.hadd 0 l := rfl

/-- The finite-list hypersum of the empty list is `{0}`. -/
@[simp, grind =] lemma haddList_nil : haddList ([] : List H) = {0} := rfl

/-- The finite-list hypersum of a singleton list `[x]` is `{x}`. -/
@[simp, grind =] lemma haddList_singleton (x : H) : haddList [x] = {x} := rfl

/-- Right-associated recursion of `haddList` on lists of length at least two. -/
@[simp, grind =] lemma haddList_cons_cons (x y : H) (xs : List H) :
    haddList (x :: y :: xs) = haddLeft x (haddList (y :: xs)) := rfl

end HaddList

/-- An additive Marty hypergroup: a carrier `H` with a nonempty, associative, two-sided
reproductive binary hyperaddition. -/
class AddMartyHypergroup (H : Type*) extends HyperAdd H where
  /-- Every binary hyperaddition `hadd x y` is nonempty. -/
  hadd_nonempty : ∀ x y : H, (hadd x y).Nonempty
  /-- Associativity `(a + b) + c = a + (b + c)` of hyperaddition. -/
  hadd_assoc : ∀ a b c : H, haddRight (hadd a b) c = haddLeft a (hadd b c)
  /-- Left reproductivity `a + H = H`. -/
  reprod_left : ∀ a : H, haddLeft a Set.univ = Set.univ
  /-- Right reproductivity `H + a = H`. -/
  reprod_right : ∀ a : H, haddRight Set.univ a = Set.univ

namespace AddMartyHypergroup
variable {H : Type*} [AddMartyHypergroup H]

/-- Every `AddMartyHypergroup` instance satisfies `Hyperop.IsMartyHypergroup` on `HyperAdd.hadd`. -/
theorem isMartyHypergroup : Hyperop.IsMartyHypergroup (HyperAdd.hadd (H := H)) :=
  ⟨AddMartyHypergroup.hadd_nonempty, AddMartyHypergroup.hadd_assoc, fun a ↦
    ⟨AddMartyHypergroup.reprod_left a, AddMartyHypergroup.reprod_right a⟩⟩

/-- Setwise associativity `(A + B) + C = A + (B + C)` in a Marty hypergroup. -/
theorem haddSet_assoc (A B C : Set H) : haddSet (haddSet A B) C = haddSet A (haddSet B C) :=
  Hyperop.IsAssoc.hopSet_assoc AddMartyHypergroup.hadd_assoc A B C

/-- Right absorption of `Set.univ` by any nonempty set `A` in a Marty hypergroup. -/
theorem haddSet_univ_right {A : Set H} (hA : A.Nonempty) : haddSet A Set.univ = Set.univ := by
  rcases hA with ⟨a, ha⟩; refine Set.Subset.antisymm (Set.subset_univ _) ?_
  calc Set.univ = haddLeft a Set.univ := (AddMartyHypergroup.reprod_left a).symm
    _ = haddSet {a} Set.univ := (haddSet_singleton_left a Set.univ).symm
    _ ⊆ haddSet A Set.univ := haddSet_mono (Set.singleton_subset_iff.mpr ha) Set.Subset.rfl

/-- Left absorption of `Set.univ` by any nonempty set `B` in a Marty hypergroup. -/
theorem haddSet_univ_left {B : Set H} (hB : B.Nonempty) : haddSet Set.univ B = Set.univ := by
  rcases hB with ⟨b, hb⟩; refine Set.Subset.antisymm (Set.subset_univ _) ?_
  calc Set.univ = haddRight Set.univ b := (AddMartyHypergroup.reprod_right b).symm
    _ = haddSet Set.univ {b} := (haddSet_singleton_right Set.univ b).symm
    _ ⊆ haddSet Set.univ B := haddSet_mono Set.Subset.rfl (Set.singleton_subset_iff.mpr hb)

end AddMartyHypergroup

/-- A polygroup (quasi-canonical hypergroup): an additive hyperstructure with scalar identity `0`
and unary negation `-` satisfying nonemptiness, associativity, two-sided scalar identity laws, and
the reversibility axiom `z ∈ x + y → x ∈ z + (-y) ∧ y ∈ (-x) + z`. -/
class Polygroup (H : Type*) extends HyperAdd H, Zero H, Neg H where
  /-- Every hyperaddition `hadd x y` is nonempty. -/
  hadd_nonempty : ∀ x y : H, (hadd x y).Nonempty
  /-- Associativity `(a + b) + c = a + (b + c)` of hyperaddition. -/
  hadd_assoc : ∀ a b c : H, haddRight (hadd a b) c = haddLeft a (hadd b c)
  /-- Left scalar identity `0 + x = {x}`. -/
  zero_hadd : ∀ x : H, hadd 0 x = {x}
  /-- Right scalar identity `x + 0 = {x}`. -/
  hadd_zero : ∀ x : H, hadd x 0 = {x}
  /-- Reversibility: `z ∈ x + y` implies `x ∈ z + (-y)` and `y ∈ (-x) + z`. -/
  mem_hadd_rev : ∀ {x y z : H}, z ∈ hadd x y → x ∈ hadd z (-y) ∧ y ∈ hadd (-x) z

attribute [simp, grind =] Polygroup.zero_hadd Polygroup.hadd_zero

namespace Polygroup
variable {H : Type*} [Polygroup H]

/-- Uniform `cons` recursion for `haddList` in a polygroup. -/
theorem haddList_cons (x : H) (xs : List H) : haddList (x :: xs) = haddLeft x (haddList xs) :=
  Hyperop.hopList_cons_of_right_id Polygroup.hadd_zero x xs

/-- For every element `x` of a polygroup, `0 ∈ x + (-x)`. -/
theorem zero_mem_hadd_neg (x : H) : (0 : H) ∈ HyperAdd.hadd x (-x) :=
  (Polygroup.mem_hadd_rev (by simp : x ∈ HyperAdd.hadd (0 : H) x)).1

/-- For every element `x` of a polygroup, `0 ∈ (-x) + x`. -/
theorem zero_mem_neg_hadd (x : H) : (0 : H) ∈ HyperAdd.hadd (-x) x :=
  (Polygroup.mem_hadd_rev (by simp : x ∈ HyperAdd.hadd x (0 : H))).2

/-- Uniqueness of additive inverses on the right: `0 ∈ x + y ↔ y = -x`. -/
@[simp, grind =] theorem zero_mem_hadd_iff {x y : H} : (0 : H) ∈ HyperAdd.hadd x y ↔ y = -x :=
  ⟨fun h ↦ by simpa using (Polygroup.mem_hadd_rev h).2, fun h ↦ h ▸ zero_mem_hadd_neg x⟩

/-- Negation in a polygroup is involutive (`-(-x) = x`). -/
instance instInvolutiveNeg : InvolutiveNeg H where
  neg_neg x := (zero_mem_hadd_iff.mp (zero_mem_neg_hadd x)).symm

/-- Uniqueness of additive inverses on the left: `0 ∈ x + y ↔ x = -y`. -/
theorem zero_mem_hadd_iff_left {x y : H} : (0 : H) ∈ HyperAdd.hadd x y ↔ x = -y := by
  rw [zero_mem_hadd_iff]; exact ⟨fun h ↦ by rw [h, neg_neg], fun h ↦ by rw [h, neg_neg]⟩

/-- The additive inverse of `0` in a polygroup is `0`. -/
@[simp, grind =] theorem neg_zero : -(0 : H) = 0 :=
  (zero_mem_hadd_iff.mp (by simp : (0 : H) ∈ HyperAdd.hadd (0 : H) 0)).symm

private lemma neg_mem_hadd_imp {a b c : H} (h : -c ∈ HyperAdd.hadd a b) :
    c ∈ HyperAdd.hadd (-b) (-a) := by
  have h₁ : a ∈ HyperAdd.hadd (-c) (-b) := (Polygroup.mem_hadd_rev h).1
  have h₂ : -b ∈ HyperAdd.hadd c a := by simpa only [neg_neg] using (Polygroup.mem_hadd_rev h₁).2
  exact (Polygroup.mem_hadd_rev h₂).1

/-- Anti-automorphism law for negation on elementwise hyperaddition: `-(x + y) = (-y) + (-x)`. -/
theorem image_neg_hadd (x y : H) : (- ·) '' HyperAdd.hadd x y = HyperAdd.hadd (-y) (-x) := by
  ext w; simp only [Set.mem_image]; constructor
  · rintro ⟨z, hz, rfl⟩; exact neg_mem_hadd_imp (by simpa only [neg_neg] using hz)
  · intro hw
    have hw' : -(-w) ∈ HyperAdd.hadd (-y) (-x) := by rwa [neg_neg]
    exact ⟨-w, by simpa only [neg_neg] using neg_mem_hadd_imp hw', neg_neg w⟩

/-- Anti-automorphism law for negation on setwise hyperaddition: `-(A + B) = (-B) + (-A)`. -/
theorem image_neg_haddSet (A B : Set H) :
    (- ·) '' haddSet A B = haddSet ((- ·) '' B) ((- ·) '' A) := by
  ext w; simp only [Set.mem_image, mem_haddSet_iff]; constructor
  · rintro ⟨z, ⟨a, ha, b, hb, hzab⟩, rfl⟩
    have hw : -z ∈ HyperAdd.hadd (-b) (-a) := by rw [← image_neg_hadd a b]; exact ⟨z, hzab, rfl⟩
    exact ⟨-b, ⟨b, hb, rfl⟩, -a, ⟨a, ha, rfl⟩, hw⟩
  · rintro ⟨_, ⟨b, hb, rfl⟩, _, ⟨a, ha, rfl⟩, hw⟩
    rw [← image_neg_hadd a b] at hw; rcases hw with ⟨z, hzab, rfl⟩
    exact ⟨z, ⟨a, ha, b, hb, hzab⟩, rfl⟩

/-- Setwise intersection criterion: `0 ∈ A + (-B)` if and only if `A ∩ B` is nonempty. -/
theorem zero_mem_haddSet_neg_iff {A B : Set H} :
    (0 : H) ∈ haddSet A ((- ·) '' B) ↔ (A ∩ B).Nonempty := by
  simp only [mem_haddSet_iff, Set.mem_image, zero_mem_hadd_iff, Set.Nonempty, Set.mem_inter_iff]
  refine ⟨fun ⟨a, ha, _, ⟨b, hb, rfl⟩, hab⟩ ↦ ⟨a, ha, ?_⟩,
    fun ⟨a, ha, hb⟩ ↦ ⟨a, ha, -a, ⟨a, hb, rfl⟩, rfl⟩⟩
  have hba : b = a := by simpa only [neg_neg] using congrArg (- ·) hab
  exact hba ▸ hb

/-- Every polygroup is a Marty hypergroup, with reproductivity from nonemptiness and
reversibility. -/
instance instMartyHypergroup : AddMartyHypergroup H where
  hadd_nonempty := Polygroup.hadd_nonempty
  hadd_assoc := Polygroup.hadd_assoc
  reprod_left a := Set.eq_univ_iff_forall.mpr fun b ↦ by
    obtain ⟨u, hu⟩ := Polygroup.hadd_nonempty (-a) b
    exact mem_haddLeft_iff.mpr ⟨u, Set.mem_univ u, by
      simpa only [neg_neg] using (Polygroup.mem_hadd_rev hu).2⟩
  reprod_right a := Set.eq_univ_iff_forall.mpr fun b ↦ by
    obtain ⟨v, hv⟩ := Polygroup.hadd_nonempty b (-a)
    exact mem_haddRight_iff.mpr ⟨v, Set.mem_univ v, by
      simpa only [neg_neg] using (Polygroup.mem_hadd_rev hv).1⟩

/-- Every polygroup forms an additive hypermonoid with scalar identity `0`. -/
theorem isHypermonoid_hadd : Hyperop.IsHypermonoid (HyperAdd.hadd (H := H)) 0 :=
  ⟨Polygroup.hadd_nonempty, Polygroup.hadd_assoc, fun x ↦
    ⟨Polygroup.zero_hadd x, Polygroup.hadd_zero x⟩⟩

end Polygroup

/-- A canonical hypergroup (Mittas): a commutative polygroup, serving as the additive structure of
a Krasner hyperring or hyperfield. -/
class AddCanonicalHypergroup (H : Type*) extends Polygroup H where
  /-- Commutativity `x + y = y + x` of hyperaddition. -/
  hadd_comm : ∀ x y : H, hadd x y = hadd y x

namespace AddCanonicalHypergroup
variable {H : Type*} [AddCanonicalHypergroup H]

/-- Setwise hyperaddition is commutative in a canonical hypergroup. -/
theorem haddSet_comm (A B : Set H) : haddSet A B = haddSet B A :=
  Hyperop.IsComm.hopSet_comm AddCanonicalHypergroup.hadd_comm A B

/-- Commutativity of hyperaddition with a negated right summand `x + (-y) = (-y) + x`. -/
theorem hadd_neg_comm (x y : H) : HyperAdd.hadd x (-y) = HyperAdd.hadd (-y) x :=
  AddCanonicalHypergroup.hadd_comm x (-y)

/-- In a canonical hypergroup, negation distributes over hyperaddition: `-(x + y) = (-x) + (-y)`. -/
theorem image_neg_hadd (x y : H) : (- ·) '' HyperAdd.hadd x y = HyperAdd.hadd (-x) (-y) :=
  (Polygroup.image_neg_hadd x y).trans (AddCanonicalHypergroup.hadd_comm (-y) (-x))

/-- In a canonical hypergroup, negation distributes over `haddSet`: `-(A + B) = (-A) + (-B)`. -/
theorem image_neg_haddSet (A B : Set H) :
    (- ·) '' haddSet A B = haddSet ((- ·) '' A) ((- ·) '' B) :=
  (Polygroup.image_neg_haddSet A B).trans (haddSet_comm _ _)

/-- In a canonical hypergroup, negation commutes with finite-list hypersums `haddList`. -/
theorem image_neg_haddList (l : List H) : (- ·) '' haddList l = haddList (l.map (- ·)) :=
  match l with
  | [] | [_] => by simp
  | x :: y :: xs => by
    rw [haddList_cons_cons, ← haddSet_singleton_left, image_neg_haddSet, Set.image_singleton,
      image_neg_haddList (y :: xs)]
    simp [List.map_cons]

/-- Every canonical hypergroup forms a commutative hypermonoid with scalar identity `0`. -/
theorem isCommHypermonoid_hadd : Hyperop.IsCommHypermonoid (HyperAdd.hadd (H := H)) 0 :=
  ⟨Polygroup.isHypermonoid_hadd, AddCanonicalHypergroup.hadd_comm⟩

end AddCanonicalHypergroup

end
