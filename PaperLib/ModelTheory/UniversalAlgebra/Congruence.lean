module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.ModelTheory.Algebra.Ring.Basic
public import Mathlib.ModelTheory.Quotients
public import Mathlib.ModelTheory.Substructures
public import Mathlib.Order.CompactlyGenerated.Basic

import Mathlib.Data.Fintype.Order

/-!
# Congruence Lattices, Quotient Structures, and the Four Isomorphism Theorems

This module develops bundled first-order congruences `FirstOrder.Language.Congruence`
(`L.Congruence M`) over an arbitrary first-order language `L`, their complete and compactly
generated (algebraic) lattice structure, final quotient `L`-structures `c.Quotient`, universal
quotient factorizations, the First, Second, Third, and Fourth (Lattice Correspondence) Isomorphism
Theorems, alignment of strong (relation-invariant) congruences with Mathlib's
`FirstOrder.Language.Prestructure` and `quotientStructure`, and domain-authentic nontriviality
witnesses over `FirstOrder.Language.ring` and a unary relational language on `Fin 2`.

## Main declarations

- `FirstOrder.Language.Congruence`: bundled `L`-congruence on `M`, with `FunLike`,
  `CompleteLattice`, and `IsCompactlyGenerated` instances.
- `FirstOrder.Language.Congruence.GenRel`, `FirstOrder.Language.Congruence.conGen`,
  `FirstOrder.Language.Congruence.giConGen`, `FirstOrder.Language.Congruence.principal`,
  `FirstOrder.Language.Congruence.conGenSet`: inductive congruence generation, Galois insertion,
  principal and set-generated congruences, directed suprema, and compact elements.
- `FirstOrder.Language.Congruence.comap`, `FirstOrder.Language.Congruence.ker`: pullback and kernel
  congruences along first-order homomorphisms.
- `FirstOrder.Language.Congruence.Quotient`, `FirstOrder.Language.Congruence.toQuotient`,
  `FirstOrder.Language.Congruence.quotMk`, `FirstOrder.Language.Congruence.lift`,
  `FirstOrder.Language.Congruence.liftEquiv`: final quotient `L`-structure and universal quotient
  factorization.
- `FirstOrder.Language.Congruence.kerLift`, `FirstOrder.Language.Congruence.kerLiftEmbedding`,
  `FirstOrder.Language.Congruence.quotientKerEquivRange`,
  `FirstOrder.Language.Congruence.quotientKerEquivOfSurjective`: First Isomorphism Theorem.
- `FirstOrder.Language.Congruence.saturate`, `FirstOrder.Language.Congruence.restrict`,
  `FirstOrder.Language.Congruence.secondIsoRange`, `FirstOrder.Language.Congruence.secondIso`:
  congruence saturation, substructure restriction, and the Second Isomorphism Theorem.
- `FirstOrder.Language.Congruence.quotCongruence`,
  `FirstOrder.Language.Congruence.quotientQuotientEquiv`: quotient congruence and the Third
  Isomorphism Theorem over arbitrary first-order languages.
- `FirstOrder.Language.Congruence.correspondence`: Fourth Isomorphism (Lattice Correspondence)
  Theorem `{d : L.Congruence M // c ≤ d} ≃o L.Congruence c.Quotient`.
- `FirstOrder.Language.Congruence.IsStrong`, `FirstOrder.Language.Congruence.toPrestructure`,
  `FirstOrder.Language.Congruence.toPrestructureOfIsAlgebraic`,
  `FirstOrder.Language.Congruence.instStructureQuotient_eq_quotientStructure`,
  `FirstOrder.Language.Congruence.quotientEquivMathlibQuotient`,
  `FirstOrder.Language.Prestructure.toCongruence`: strong (relation-invariant) congruences and
  canonical alignment with Mathlib's `FirstOrder.Language.Prestructure` and `quotientStructure`.
- `FirstOrder.Language.Congruence.intModTwoCongruence`,
  `FirstOrder.Language.Congruence.intModTwoCongruence_isStrong`,
  `FirstOrder.Language.Congruence.exists_nontrivial_congruence`,
  `FirstOrder.Language.Congruence.exists_not_congruence_rel`,
  `FirstOrder.Language.Congruence.exists_not_isStrong_congruence`: parity congruence on `ℤ` over
  `Language.ring` witnessing `⊥ < θ₂ < ⊤` and strength, plus a relational counterexample on `Fin 2`.
-/

@[expose] public section

universe u v w w'

namespace FirstOrder.Language

/-- An `L`-congruence on an `L`-structure `M` is an equivalence relation on `M` compatible with all
function symbols of `L`. -/
structure Congruence (L : Language.{u, v}) (M : Type w) [L.Structure M] extends Setoid M where
  /-- Function interpretations preserve congruence equivalence coordinatewise. -/
  fun_equiv' : ∀ {n : ℕ} (f : L.Functions n) {x y : Fin n → M},
    (∀ i, r (x i) (y i)) → r (Structure.funMap f x) (Structure.funMap f y)

/-- The underlying `Setoid` of a first-order congruence relation. -/
add_decl_doc Congruence.toSetoid

namespace Congruence

/-- Inductively generated `L`-congruence relation containing a binary relation `R` on `M`. -/
inductive GenRel (L : Language.{u, v}) {M : Type w} [L.Structure M] (R : M → M → Prop) :
    M → M → Prop
  /-- Every pair related by `R` belongs to `GenRel L R`. -/
  | of {x y : M} : R x y → GenRel L R x y
  /-- Reflexivity of `GenRel L R`. -/
  | refl (x : M) : GenRel L R x x
  /-- Symmetry of `GenRel L R`. -/
  | symm {x y : M} : GenRel L R x y → GenRel L R y x
  /-- Transitivity of `GenRel L R`. -/
  | trans {x y z : M} : GenRel L R x y → GenRel L R y z → GenRel L R x z
  /-- Compatibility of `GenRel L R` with every `n`-ary function symbol of `L`. -/
  | fun_equiv {n : ℕ} (f : L.Functions n) {x y : Fin n → M} :
      (∀ i, GenRel L R (x i) (y i)) →
      GenRel L R (Structure.funMap f x) (Structure.funMap f y)

section Lattice

variable {L : Language.{u, v}} {M : Type w} [L.Structure M]

/-- The forgetful map from `L.Congruence M` to `Setoid M` is injective. -/
theorem toSetoid_injective : Function.Injective (toSetoid (L := L) (M := M)) := by
  rintro ⟨_, _⟩ ⟨_, _⟩ ⟨⟩; rfl

/-- Two `L`-congruences have equal underlying setoids if and only if they are equal. -/
@[simp] theorem toSetoid_inj {c d : L.Congruence M} : c.toSetoid = d.toSetoid ↔ c = d :=
  toSetoid_injective.eq_iff

/-- Coercion from a first-order congruence to its underlying binary relation. -/
instance instFunLike : FunLike (L.Congruence M) M (M → Prop) where
  coe c := c.r
  coe_injective _ _ h := toSetoid_injective (Setoid.ext fun x y ↦ iff_of_eq (congrFun₂ h x y))

/-- The underlying relation `c.r` of an `L`-congruence equals its function coercion `⇑c`. -/
@[simp] theorem rel_eq_coe (c : L.Congruence M) : c.r = ⇑c := rfl

/-- Relation membership in `c.toSetoid` agrees with `c`. -/
@[simp] theorem toSetoid_rel (c : L.Congruence M) {x y : M} : c.toSetoid.r x y ↔ c x y := Iff.rfl

/-- Two `L`-congruences on `M` are equal iff they relate the same pairs of elements. -/
@[ext] theorem ext {c d : L.Congruence M} (h : ∀ x y, c x y ↔ d x y) : c = d :=
  DFunLike.coe_injective (funext₂ fun x y ↦ propext (h x y))

/-- Every `L`-congruence is reflexive. -/
protected theorem refl (c : L.Congruence M) (x : M) : c x x := c.toSetoid.refl' x

/-- Every `L`-congruence is symmetric. -/
protected theorem symm (c : L.Congruence M) {x y : M} (h : c x y) : c y x := c.toSetoid.symm' h

/-- Every `L`-congruence is transitive. -/
protected theorem trans (c : L.Congruence M) {x y z : M} (h₁ : c x y) (h₂ : c y z) : c x z :=
  c.toSetoid.trans' h₁ h₂

/-- Every `L`-congruence is preserved coordinatewise by every function symbol of `L`. -/
protected theorem fun_equiv (c : L.Congruence M) {n : ℕ} (f : L.Functions n) {x y : Fin n → M}
    (h : ∀ i, c (x i) (y i)) : c (Structure.funMap f x) (Structure.funMap f y) := c.fun_equiv' f h

/-- Term realization respects `L`-congruences under congruent variable assignments. -/
theorem realize_term_equiv {α : Type*} (c : L.Congruence M) (t : L.Term α) {v₁ v₂ : α → M}
    (hv : ∀ a, c (v₁ a) (v₂ a)) : c (t.realize v₁) (t.realize v₂) := by
  induction t with | var a => exact hv a | func f _ ih => exact c.fun_equiv f ih

/-- Inclusion order on `L`-congruences: `c ≤ d` iff every `c`-related pair is `d`-related. -/
instance instLE : LE (L.Congruence M) := ⟨fun c d ↦ ∀ ⦃x y : M⦄, c x y → d x y⟩

/-- Definitional characterization of inclusion `c ≤ d` on `L`-congruences. -/
theorem le_def {c d : L.Congruence M} : c ≤ d ↔ ∀ ⦃x y : M⦄, c x y → d x y := Iff.rfl

/-- Partial order on `L.Congruence M` by relation inclusion. -/
instance instPartialOrder : PartialOrder (L.Congruence M) where
  le_refl _ _ _ h := h
  le_trans _ _ _ h₁ h₂ _ _ h := h₂ (h₁ h)
  le_antisymm _ _ h₁ h₂ := ext fun _ _ ↦ ⟨fun h ↦ h₁ h, fun h ↦ h₂ h⟩

/-- Greatest `L`-congruence `⊤`, relating all pairs in `M`. -/
instance instTop : Top (L.Congruence M) := ⟨⟨⊤, fun {_} _ {_ _} _ ↦ trivial⟩⟩

/-- The top congruence `⊤` relates every pair of elements in `M`. -/
@[simp] theorem top_rel (x y : M) : (⊤ : L.Congruence M) x y := trivial

/-- Least `L`-congruence `⊥`, given by equality on `M`. -/
instance instBot : Bot (L.Congruence M) :=
  ⟨⟨⊥, fun {_} f {_ _} h ↦ congrArg (Structure.funMap f) (funext h)⟩⟩

/-- The bottom congruence `⊥` relates two elements if and only if they are equal. -/
@[simp, grind =] theorem bot_rel {x y : M} : (⊥ : L.Congruence M) x y ↔ x = y := Iff.rfl

/-- `L.Congruence M` is inhabited by `⊥`. -/
instance instInhabited : Inhabited (L.Congruence M) := ⟨⊥⟩

/-- Binary infimum of `L`-congruences, given by pointwise conjunction. -/
instance instMin : Min (L.Congruence M) :=
  ⟨fun c d ↦ ⟨c.toSetoid ⊓ d.toSetoid, fun {_} f {_ _} h ↦
    ⟨c.fun_equiv f fun i ↦ (h i).1, d.fun_equiv f fun i ↦ (h i).2⟩⟩⟩

/-- Binary infimum `c ⊓ d` relates two elements iff both `c` and `d` relate them. -/
@[simp, grind =] theorem inf_rel {c d : L.Congruence M} {x y : M} :
    (c ⊓ d) x y ↔ c x y ∧ d x y := Iff.rfl

/-- Arbitrary infimum of a set of `L`-congruences, given by intersection of binary relations. -/
instance instInfSet : InfSet (L.Congruence M) where
  sInf S :=
    { toSetoid := ⟨fun x y ↦ ∀ c ∈ S, c x y,
        ⟨fun x c _ ↦ c.refl x, fun h c hc ↦ c.symm (h c hc),
         fun h₁ h₂ c hc ↦ c.trans (h₁ c hc) (h₂ c hc)⟩⟩
      fun_equiv' := fun {_} f {_ _} h c hc ↦ c.fun_equiv f fun i ↦ h i c hc }

/-- Arbitrary infimum `sInf S` relates two elements iff every `c ∈ S` relates them. -/
@[simp, grind =] theorem sInf_rel {S : Set (L.Congruence M)} {x y : M} :
    sInf S x y ↔ ∀ c ∈ S, c x y := Iff.rfl

/-- Complete lattice structure on `L.Congruence M`. -/
instance instCompleteLattice : CompleteLattice (L.Congruence M) where
  __ := completeLatticeOfInf (L.Congruence M) fun _ ↦
    ⟨fun c hc _ _ h ↦ h c hc, fun _ hc _ _ h _ hd ↦ hc hd h⟩
  inf := (· ⊓ ·); inf_le_left _ _ _ _ h := h.1; inf_le_right _ _ _ _ h := h.2
  le_inf _ _ _ h₁ h₂ _ _ h := ⟨h₁ h, h₂ h⟩
  top := ⊤; le_top _ _ _ _ := trivial
  bot := ⊥; bot_le c x _ h := (bot_rel.mp h) ▸ c.refl x

/-- Indexed infimum `⨅ i, c i` relates two elements iff every `c i` relates them. -/
@[simp, grind =] theorem iInf_rel {ι : Sort*} {c : ι → L.Congruence M} {x y : M} :
    (⨅ i, c i) x y ↔ ∀ i, c i x y := by simp [iInf]

/-- `L.Congruence M` is a subsingleton if and only if the carrier `M` is a subsingleton. -/
theorem subsingleton_iff : Subsingleton (L.Congruence M) ↔ Subsingleton M := by
  refine ⟨fun _ ↦ ⟨fun x y ↦ ?_⟩, fun _ ↦ ⟨fun c d ↦ ext fun x y ↦ ?_⟩⟩
  · have hbt : (⊥ : L.Congruence M) = ⊤ := Subsingleton.elim _ _
    exact bot_rel.mp (hbt.symm ▸ top_rel x y)
  · obtain rfl : x = y := Subsingleton.elim x y; simp [c.refl x, d.refl x]

/-- `L.Congruence M` is nontrivial if and only if the carrier `M` is nontrivial. -/
theorem nontrivial_iff : Nontrivial (L.Congruence M) ↔ Nontrivial M := by
  rw [← not_subsingleton_iff_nontrivial, subsingleton_iff, not_subsingleton_iff_nontrivial]

/-- On a subsingleton carrier, `L.Congruence M` is a subsingleton. -/
instance instSubsingleton [Subsingleton M] : Subsingleton (L.Congruence M) :=
  subsingleton_iff.mpr inferInstance

/-- On a nontrivial carrier, `L.Congruence M` is nontrivial. -/
instance instNontrivial [Nontrivial M] : Nontrivial (L.Congruence M) :=
  nontrivial_iff.mpr inferInstance

/-- `⊥ = ⊤` in `L.Congruence M` if and only if `M` is a subsingleton. -/
theorem bot_eq_top_iff : (⊥ : L.Congruence M) = ⊤ ↔ Subsingleton M := by
  rw [← subsingleton_iff (L := L), subsingleton_iff_bot_eq_top]

/-- `⊥ ≠ ⊤` in `L.Congruence M` if and only if `M` is nontrivial. -/
theorem bot_ne_top_iff : (⊥ : L.Congruence M) ≠ ⊤ ↔ Nontrivial M := by
  rw [ne_eq, bot_eq_top_iff, not_subsingleton_iff_nontrivial]

/-- The least `L`-congruence on `M` containing a binary relation `R : M → M → Prop`. -/
def conGen (R : M → M → Prop) : L.Congruence M :=
  ⟨⟨GenRel L R, ⟨GenRel.refl, GenRel.symm, GenRel.trans⟩⟩, fun {_} f {_ _} h ↦ GenRel.fun_equiv f h⟩

/-- Definitional unfolding of `conGen R` in terms of `GenRel L R`. -/
theorem conGen_def (R : M → M → Prop) :
    conGen (L := L) R = ⟨⟨GenRel L R, ⟨GenRel.refl, GenRel.symm, GenRel.trans⟩⟩,
      fun {_} f {_ _} h ↦ GenRel.fun_equiv f h⟩ := rfl

/-- Two elements are related by `conGen R` iff they are related by `GenRel L R`. -/
theorem conGen_rel_iff_genRel {R : M → M → Prop} {x y : M} :
    conGen (L := L) R x y ↔ GenRel L R x y := Iff.rfl

/-- Every pair related by `R` is related by `conGen R`. -/
theorem le_conGen_of_rel {R : M → M → Prop} {x y : M} (h : R x y) : conGen (L := L) R x y :=
  GenRel.of h

/-- `conGen R ≤ c` if and only if `c` contains every pair related by `R`. -/
@[simp, grind =] theorem conGen_le_iff {R : M → M → Prop} {c : L.Congruence M} :
    conGen R ≤ c ↔ ∀ x y, R x y → c x y := by
  refine ⟨fun h x y hxy ↦ h (GenRel.of hxy), fun h x y hxy ↦ ?_⟩
  replace hxy : GenRel L R x y := hxy
  induction hxy with
  | of hr => exact h _ _ hr
  | refl z => exact c.refl z
  | symm _ ih => exact c.symm ih
  | trans _ _ ih₁ ih₂ => exact c.trans ih₁ ih₂
  | fun_equiv f _ ih => exact c.fun_equiv f ih

/-- The generated congruence `conGen R` equals the infimum of all `L`-congruences containing `R`. -/
theorem conGen_eq_sInf (R : M → M → Prop) :
    conGen (L := L) R = sInf {c : L.Congruence M | ∀ x y, R x y → c x y} :=
  le_antisymm (le_sInf fun _ hc ↦ conGen_le_iff.mpr hc) (sInf_le fun _ _ h ↦ GenRel.of h)

/-- Monotonicity of `conGen` with respect to pointwise implication of binary relations. -/
theorem conGen_mono {R₁ R₂ : M → M → Prop} (h : ∀ x y, R₁ x y → R₂ x y) :
    conGen (L := L) R₁ ≤ conGen (L := L) R₂ := conGen_le_iff.mpr fun x y hxy ↦ GenRel.of (h x y hxy)

/-- Generating an `L`-congruence from an existing congruence `c` recovers `c`. -/
@[simp] theorem conGen_coe (c : L.Congruence M) : conGen (L := L) c = c :=
  le_antisymm (conGen_le_iff.mpr fun _ _ h ↦ h) fun _ _ h ↦ GenRel.of h

/-- Galois insertion between congruence generation `conGen` and the forgetful coercion to binary
relations `M → M → Prop`. -/
def giConGen : GaloisInsertion (@conGen L M _) (fun c x y ↦ c x y) :=
  ⟨fun R _ ↦ conGen R, fun _ _ ↦ conGen_le_iff, fun _ _ _ h ↦ GenRel.of h, fun _ _ ↦ rfl⟩

/-- The principal `L`-congruence on `M` generated by the single pair `(a, b)`. -/
def principal (a b : M) : L.Congruence M := conGen fun x y ↦ x = a ∧ y = b

/-- Definitional unfolding of `principal a b` via `conGen`. -/
theorem principal_def (a b : M) : principal (L := L) a b = conGen fun x y ↦ x = a ∧ y = b := rfl

/-- `principal a b ≤ c` if and only if `c a b`. -/
@[simp, grind =] theorem principal_le_iff {a b : M} {c : L.Congruence M} :
    principal a b ≤ c ↔ c a b := by
  rw [principal_def, conGen_le_iff]
  exact ⟨fun h ↦ h a b ⟨rfl, rfl⟩, by rintro h _ _ ⟨rfl, rfl⟩; exact h⟩

/-- The principal congruence `principal a b` relates `a` and `b`. -/
theorem self_principal (a b : M) : principal (L := L) a b a b := principal_le_iff.mp le_rfl

/-- The principal congruence generated by a diagonal pair `(a, a)` is `⊥`. -/
@[simp] theorem principal_self (a : M) : principal (L := L) a a = ⊥ :=
  le_antisymm (principal_le_iff.mpr (bot_rel.mpr rfl)) bot_le

/-- Every `L`-congruence is the supremum of the principal congruences of the pairs it relates. -/
theorem eq_biSup_principal (c : L.Congruence M) :
    c = ⨆ (a : M) (b : M) (_ : c a b), principal a b := by
  refine le_antisymm (fun a b hab ↦ ?_) (iSup₂_le fun a b ↦ iSup_le fun hab ↦ ?_)
  · have hle : principal (L := L) a b ≤ ⨆ (x : M) (y : M) (_ : c x y), principal x y :=
      le_iSup₂_of_le a b (le_iSup_of_le hab le_rfl)
    exact hle (self_principal a b)
  · exact principal_le_iff.mpr hab

/-- The `L`-congruence on `M` generated by a set of ordered pairs `F : Set (M × M)`. -/
def conGenSet (F : Set (M × M)) : L.Congruence M := conGen fun x y ↦ (x, y) ∈ F

/-- Definitional unfolding of `conGenSet F` via `conGen`. -/
theorem conGenSet_def (F : Set (M × M)) : conGenSet (L := L) F = conGen fun x y ↦ (x, y) ∈ F := rfl

/-- `conGenSet F ≤ c` if and only if `c` relates every pair in `F`. -/
@[simp, grind =] theorem conGenSet_le_iff {F : Set (M × M)} {c : L.Congruence M} :
    conGenSet F ≤ c ↔ ∀ p ∈ F, c p.1 p.2 := by
  rw [conGenSet_def, conGen_le_iff]
  exact ⟨fun h p hp ↦ h p.1 p.2 hp, fun h x y hxy ↦ h (x, y) hxy⟩

/-- Every pair `(x, y) ∈ F` is related by `conGenSet F`. -/
theorem le_conGenSet_of_mem {F : Set (M × M)} {x y : M} (h : (x, y) ∈ F) :
    conGenSet (L := L) F x y := le_conGen_of_rel h

/-- Set-based congruence generation is monotone with respect to subset inclusion. -/
theorem conGenSet_mono {F₁ F₂ : Set (M × M)} (h : F₁ ⊆ F₂) :
    conGenSet (L := L) F₁ ≤ conGenSet (L := L) F₂ := conGen_mono fun _ _ hxy ↦ h hxy

/-- The congruence generated by the empty set of pairs is `⊥`. -/
@[simp] theorem conGenSet_empty : conGenSet (L := L) (∅ : Set (M × M)) = ⊥ :=
  eq_bot_iff.mpr (conGenSet_le_iff.mpr fun _ hp ↦ False.elim hp)

/-- The congruence generated by the singleton `{(a, b)}` equals `principal a b`. -/
theorem conGenSet_singleton (a b : M) : conGenSet (L := L) {(a, b)} = principal (L := L) a b :=
  le_antisymm
    (conGenSet_le_iff.mpr fun _ hp ↦ Set.mem_singleton_iff.mp hp ▸ self_principal a b)
    (principal_le_iff.mpr (le_conGenSet_of_mem (Set.mem_singleton (a, b))))

/-- Supremum of a nonempty directed indexed family of `L`-congruences is computed by set-theoretic
union of the underlying binary relations. -/
theorem mem_iSup_of_directed {ι : Type*} [Nonempty ι] {c : ι → L.Congruence M}
    (hc : Directed (· ≤ ·) c) {x y : M} : (⨆ i, c i) x y ↔ ∃ i, c i x y := by
  let u : L.Congruence M :=
    { toSetoid := ⟨fun a b ↦ ∃ i, c i a b,
        ⟨fun a ↦ let ⟨i₀⟩ := ‹Nonempty ι›; ⟨i₀, (c i₀).refl a⟩,
         fun ⟨i, hi⟩ ↦ ⟨i, (c i).symm hi⟩,
         fun ⟨i, hi⟩ ⟨j, hj⟩ ↦
           let ⟨k, hik, hjk⟩ := hc i j; ⟨k, (c k).trans (hik hi) (hjk hj)⟩⟩⟩
      fun_equiv' := fun {_} f {x' y'} h ↦ by
        choose idx hidx using h
        obtain ⟨k, hk⟩ := hc.finite_le idx
        exact ⟨k, (c k).fun_equiv f fun j ↦ hk j (hidx j)⟩ }
  have hu : (⨆ i, c i) = u :=
    le_antisymm (iSup_le fun i _ _ hab ↦ ⟨i, hab⟩) fun _ _ ⟨i, hab⟩ ↦ le_iSup c i hab
  rw [hu]; rfl

/-- Supremum of a nonempty directed set of `L`-congruences is computed by set-theoretic union. -/
theorem mem_sSup_of_directedOn {S : Set (L.Congruence M)} (hne : S.Nonempty)
    (hS : DirectedOn (· ≤ ·) S) {x y : M} : sSup S x y ↔ ∃ c ∈ S, c x y := by
  have : Nonempty S := hne.to_subtype
  rw [sSup_eq_iSup', mem_iSup_of_directed hS.directed_val]; simp

/-- Every principal congruence `principal a b` is a compact element of `L.Congruence M`. -/
theorem isCompactElement_principal (a b : M) : IsCompactElement (principal (L := L) a b) := by
  rw [isCompactElement_iff_le_of_directed_sSup_le]
  intro S hne hdir hle
  obtain ⟨c, hcS, hab⟩ := (mem_sSup_of_directedOn hne hdir).mp (hle (self_principal a b))
  exact ⟨c, hcS, principal_le_iff.mpr hab⟩

/-- Finitary character of congruence generation: `(x, y)` lies in `conGenSet R` if and only if
`(x, y)` lies in `conGenSet F` for some finite subset `F ⊆ R`. -/
theorem mem_conGenSet_iff_exists_finset {R : Set (M × M)} {x y : M} :
    conGenSet (L := L) R x y ↔
      ∃ F : Finset (M × M), (↑F : Set (M × M)) ⊆ R ∧ conGenSet (L := L) (↑F) x y := by
  refine ⟨fun hxy ↦ ?_, fun ⟨_, hFR, hxy⟩ ↦ conGenSet_mono hFR hxy⟩
  have hle : conGenSet (L := L) R ≤ ⨆ p : R, principal (L := L) p.val.1 p.val.2 :=
    conGenSet_le_iff.mpr fun p hp ↦
      le_iSup (fun q : R ↦ principal (L := L) q.val.1 q.val.2) ⟨p, hp⟩ (self_principal p.1 p.2)
  obtain ⟨s, hs⟩ := (isCompactElement_principal (L := L) x y).exists_finset_of_le_iSup _
    ((principal_le_iff.mpr hxy).trans hle)
  refine ⟨s.map (.subtype _), fun p hp ↦ ?_,
    (hs.trans (iSup₂_le fun p hp ↦ ?_)) (self_principal x y)⟩
  · obtain ⟨⟨_, hq⟩, _, rfl⟩ := Finset.mem_map.mp hp; exact hq
  · exact principal_le_iff.mpr
      (le_conGenSet_of_mem (Finset.mem_coe.mpr (Finset.mem_map_of_mem _ hp)))

/-- Every finitely generated congruence `conGenSet F` is a compact element of `L.Congruence M`. -/
theorem isCompactElement_conGenSet_of_finite {F : Set (M × M)} (hF : F.Finite) :
    IsCompactElement (conGenSet (L := L) F) := by
  have hEq : conGenSet (L := L) F = ⨆ p ∈ F, principal (L := L) p.1 p.2 :=
    le_antisymm
      (conGenSet_le_iff.mpr fun p hp ↦
        (le_biSup (fun q : M × M ↦ principal (L := L) q.1 q.2) hp) (self_principal p.1 p.2))
      (iSup₂_le fun _ hp ↦ principal_le_iff.mpr (le_conGenSet_of_mem hp))
  rw [hEq]; exact IsCompactElement.biSup hF fun p _ ↦ isCompactElement_principal p.1 p.2

/-- An `L`-congruence on `M` is compact in `L.Congruence M` if and only if it is generated by a
finite set of pairs. -/
theorem isCompactElement_iff_exists_finset {c : L.Congruence M} :
    IsCompactElement c ↔ ∃ F : Finset (M × M), conGenSet (L := L) (↑F) = c := by
  refine ⟨fun hc ↦ ?_, fun ⟨F, hF⟩ ↦ hF ▸ isCompactElement_conGenSet_of_finite F.finite_toSet⟩
  have hle : c ≤ ⨆ p : {p : M × M // c p.1 p.2}, principal (L := L) p.val.1 p.val.2 := fun x y hxy ↦
    le_iSup (fun p : {p : M × M // c p.1 p.2} ↦ principal (L := L) p.val.1 p.val.2)
      ⟨(x, y), hxy⟩ (self_principal x y)
  obtain ⟨s, hs⟩ := hc.exists_finset_of_le_iSup _ hle
  refine ⟨s.map (.subtype _), le_antisymm (conGenSet_le_iff.mpr fun p hp ↦ ?_)
    (hs.trans (iSup₂_le fun p hp ↦ ?_))⟩
  · obtain ⟨⟨_, hq⟩, _, rfl⟩ := Finset.mem_map.mp hp; exact hq
  · exact principal_le_iff.mpr
      (le_conGenSet_of_mem (Finset.mem_coe.mpr (Finset.mem_map_of_mem _ hp)))

/-- The complete lattice `L.Congruence M` is compactly generated (an algebraic lattice). -/
instance instIsCompactlyGenerated : IsCompactlyGenerated (L.Congruence M) where
  exists_isLUB c := by
    refine ⟨{d | ∃ a b : M, c a b ∧ d = principal a b}, ?_, ?_⟩
    · rintro _ ⟨a, b, _, rfl⟩; exact isCompactElement_principal a b
    · rw [isLUB_iff_sSup_eq]
      refine le_antisymm (sSup_le fun _ ⟨a, b, hab, hEq⟩ ↦ hEq ▸ principal_le_iff.mpr hab)
        fun a b hab ↦ ?_
      have hmem : principal a b ∈ {d : L.Congruence M | ∃ x y : M, c x y ∧ d = principal x y} :=
        ⟨a, b, hab, rfl⟩
      exact le_sSup hmem (self_principal a b)

/-- The quotient carrier `M / c` of an `L`-structure `M` modulo an `L`-congruence `c`. -/
protected def Quotient (c : L.Congruence M) : Type w := _root_.Quotient c.toSetoid

/-- Definitional unfolding of `c.Quotient` as `_root_.Quotient c.toSetoid`. -/
theorem quotient_def (c : L.Congruence M) : c.Quotient = _root_.Quotient c.toSetoid := rfl

/-- Canonical projection map from `M` onto the quotient carrier `c.Quotient`. -/
def toQuotient (c : L.Congruence M) (x : M) : c.Quotient := _root_.Quotient.mk c.toSetoid x

/-- Definitional unfolding of `c.toQuotient` as `_root_.Quotient.mk c.toSetoid`. -/
theorem toQuotient_def (c : L.Congruence M) (x : M) :
    c.toQuotient x = _root_.Quotient.mk c.toSetoid x := rfl

/-- The canonical projection `c.toQuotient : M → c.Quotient` is surjective. -/
theorem toQuotient_surjective (c : L.Congruence M) : Function.Surjective c.toQuotient :=
  _root_.Quotient.mk_surjective

/-- Induction principle for `c.Quotient`. -/
@[elab_as_elim] protected theorem induction_on {c : L.Congruence M} {p : c.Quotient → Prop}
    (q : c.Quotient) (h : ∀ x : M, p (c.toQuotient x)) : p q := _root_.Quotient.inductionOn q h

/-- Induction principle for `Fin n`-tuples in `c.Quotient`. -/
@[elab_as_elim] protected theorem induction_on_fin {c : L.Congruence M} {n : ℕ}
    {p : (Fin n → c.Quotient) → Prop} (q : Fin n → c.Quotient)
    (h : ∀ x : Fin n → M, p (fun i ↦ c.toQuotient (x i))) : p q :=
  _root_.Quotient.induction_on_fintype_pi (S := fun _ : Fin n ↦ c.toSetoid) q h

/-- Two elements have equal images under `c.toQuotient` iff they are `c`-related. -/
@[simp, grind =] theorem toQuotient_eq_iff {c : L.Congruence M} {x y : M} :
    c.toQuotient x = c.toQuotient y ↔ c x y := _root_.Quotient.eq

/-- Final quotient `L`-structure on `c.Quotient`, with quotient function interpretations and
coinduced relation interpretations. -/
instance instStructureQuotient (c : L.Congruence M) : L.Structure c.Quotient where
  funMap {n} f q :=
    _root_.Quotient.finLiftOn (S := fun _ : Fin n ↦ c.toSetoid) q
      (fun x ↦ c.toQuotient (Structure.funMap f x))
      fun _ _ h ↦ toQuotient_eq_iff.mpr (c.fun_equiv f h)
  RelMap {n} r q :=
    _root_.Quotient.finLiftOn (S := fun _ : Fin n ↦ c.toSetoid) q
      (fun a ↦ ∃ b : Fin n → M, (∀ i, c (a i) (b i)) ∧ Structure.RelMap r b)
      fun _ _ h ↦ propext
        ⟨fun ⟨b, hab, hrb⟩ ↦ ⟨b, fun i ↦ c.trans (c.symm (h i)) (hab i), hrb⟩,
         fun ⟨b, hab, hrb⟩ ↦ ⟨b, fun i ↦ c.trans (h i) (hab i), hrb⟩⟩

/-- Function interpretations on `c.Quotient` commute with `c.toQuotient`. -/
@[simp] theorem funMap_toQuotient (c : L.Congruence M) {n : ℕ} (f : L.Functions n)
    (x : Fin n → M) :
    Structure.funMap f (fun i ↦ c.toQuotient (x i)) = c.toQuotient (Structure.funMap f x) :=
  congrFun₂ (_root_.Quotient.finLiftOn_mk (S := fun _ : Fin n ↦ c.toSetoid)
    (β := c.Quotient) x) (fun y ↦ c.toQuotient (Structure.funMap f y)) _

/-- Coinduced relation interpretation on `c.Quotient` evaluated on `c.toQuotient`. -/
@[simp] theorem relMap_toQuotient (c : L.Congruence M) {n : ℕ} (r : L.Relations n)
    (a : Fin n → M) :
    Structure.RelMap r (fun i ↦ c.toQuotient (a i)) ↔
      ∃ b : Fin n → M, (∀ i, c (a i) (b i)) ∧ Structure.RelMap r b :=
  of_eq (congrFun₂ (_root_.Quotient.finLiftOn_mk (S := fun _ : Fin n ↦ c.toSetoid)
    (β := Prop) a) (fun x ↦ ∃ b : Fin n → M, (∀ i, c (x i) (b i)) ∧ Structure.RelMap r b) _)

/-- Canonical surjective quotient homomorphism `M →[L] c.Quotient`. -/
def quotMk (c : L.Congruence M) : M →[L] c.Quotient :=
  ⟨c.toQuotient, fun f x ↦ (funMap_toQuotient c f x).symm,
    fun r a hr ↦ (relMap_toQuotient c r a).mpr ⟨a, fun i ↦ c.refl (a i), hr⟩⟩

/-- Definitional unfolding of the canonical quotient homomorphism `c.quotMk`. -/
theorem quotMk_def (c : L.Congruence M) :
    c.quotMk = ⟨c.toQuotient, fun f x ↦ (funMap_toQuotient c f x).symm,
      fun r a hr ↦ (relMap_toQuotient c r a).mpr ⟨a, fun i ↦ c.refl (a i), hr⟩⟩ := rfl

/-- The underlying function of `c.quotMk` is `c.toQuotient`. -/
@[simp] theorem coe_quotMk (c : L.Congruence M) : ⇑c.quotMk = c.toQuotient := rfl

/-- The canonical quotient homomorphism `c.quotMk : M →[L] c.Quotient` is surjective. -/
theorem quotMk_surjective (c : L.Congruence M) : Function.Surjective c.quotMk :=
  c.toQuotient_surjective

/-- Two elements have equal images under `c.quotMk` iff they are `c`-related. -/
theorem quotMk_eq_iff {c : L.Congruence M} {x y : M} : c.quotMk x = c.quotMk y ↔ c x y :=
  toQuotient_eq_iff

/-- Function interpretations on `c.Quotient` commute with `c.quotMk`. -/
theorem funMap_quotMk (c : L.Congruence M) {n : ℕ} (f : L.Functions n) (x : Fin n → M) :
    Structure.funMap f (fun i ↦ c.quotMk (x i)) = c.quotMk (Structure.funMap f x) :=
  funMap_toQuotient c f x

/-- Coinduced relation interpretation on `c.Quotient` evaluated on `c.quotMk`. -/
theorem relMap_quotMk (c : L.Congruence M) {n : ℕ} (r : L.Relations n) (a : Fin n → M) :
    Structure.RelMap r (fun i ↦ c.quotMk (a i)) ↔
      ∃ b : Fin n → M, (∀ i, c (a i) (b i)) ∧ Structure.RelMap r b := relMap_toQuotient c r a

/-- Term realization on `c.Quotient` commutes with `c.quotMk`. -/
theorem realize_term_quotMk {α : Type*} (c : L.Congruence M) (t : L.Term α) (v : α → M) :
    t.realize (c.quotMk ∘ v) = c.quotMk (t.realize v) := HomClass.realize_term c.quotMk

/-- `c.Quotient` is a subsingleton if and only if `c = ⊤`. -/
theorem subsingleton_quotient_iff (c : L.Congruence M) : Subsingleton c.Quotient ↔ c = ⊤ := by
  refine ⟨fun _ ↦ ext fun _ _ ↦ ⟨fun _ ↦ trivial, fun _ ↦ quotMk_eq_iff.mp (Subsingleton.elim _ _)⟩,
    ?_⟩
  rintro rfl; refine ⟨fun q₁ q₂ ↦ ?_⟩
  induction q₁ using Congruence.induction_on with | h x
  induction q₂ using Congruence.induction_on with | h y
  exact toQuotient_eq_iff.mpr trivial

/-- `c.Quotient` is nontrivial if and only if `c ≠ ⊤`. -/
theorem nontrivial_quotient_iff (c : L.Congruence M) : Nontrivial c.Quotient ↔ c ≠ ⊤ := by
  rw [← not_subsingleton_iff_nontrivial, subsingleton_quotient_iff]

end Lattice

section HomAndLift

variable {L : Language.{u, v}} {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N]

/-- Pullback of an `L`-congruence `d` on `N` along a first-order homomorphism `φ : M →[L] N`. -/
def comap (φ : M →[L] N) (d : L.Congruence N) : L.Congruence M where
  toSetoid := d.toSetoid.comap φ
  fun_equiv' {_} f {_ _} h := by
    change d (φ (Structure.funMap f _)) (φ (Structure.funMap f _))
    rw [φ.map_fun, φ.map_fun]; exact d.fun_equiv f h

/-- The underlying setoid of `comap φ d` is `d.toSetoid.comap φ`. -/
theorem comap_def (φ : M →[L] N) (d : L.Congruence N) :
    (comap φ d).toSetoid = d.toSetoid.comap φ := rfl

/-- Pullback `comap φ d` relates `x` and `y` iff `d` relates `φ x` and `φ y`. -/
@[simp, grind =] theorem comap_rel (φ : M →[L] N) (d : L.Congruence N) {x y : M} :
    comap φ d x y ↔ d (φ x) (φ y) := Iff.rfl

/-- Pulling back an `L`-congruence along `Hom.id L M` is the identity. -/
@[simp] theorem comap_id (c : L.Congruence M) : comap (Hom.id L M) c = c := ext fun _ _ ↦ Iff.rfl

/-- Pulling back along a composition `ψ.comp φ` equals iterated pullback. -/
theorem comap_comp {P : Type*} [L.Structure P] (ψ : N →[L] P) (φ : M →[L] N)
    (e : L.Congruence P) : comap (ψ.comp φ) e = comap φ (comap ψ e) := ext fun _ _ ↦ Iff.rfl

/-- Pullback `comap φ` is monotone in the target congruence. -/
theorem comap_mono (φ : M →[L] N) {d₁ d₂ : L.Congruence N} (h : d₁ ≤ d₂) :
    comap φ d₁ ≤ comap φ d₂ := fun _ _ hxy ↦ h hxy

/-- Pulling back the top congruence `⊤` yields `⊤`. -/
@[simp] theorem comap_top (φ : M →[L] N) : comap φ (⊤ : L.Congruence N) = ⊤ :=
  ext fun _ _ ↦ Iff.rfl

/-- Pullback `comap φ` preserves binary infima. -/
theorem comap_inf (φ : M →[L] N) (d₁ d₂ : L.Congruence N) :
    comap φ (d₁ ⊓ d₂) = comap φ d₁ ⊓ comap φ d₂ := ext fun _ _ ↦ Iff.rfl

/-- Pullback `comap φ` preserves arbitrary set infima. -/
theorem comap_sInf (φ : M →[L] N) (S : Set (L.Congruence N)) :
    comap φ (sInf S) = ⨅ d ∈ S, comap φ d := by ext; simp

/-- Pullback `comap φ` preserves arbitrary indexed infima. -/
theorem comap_iInf {ι : Sort*} (φ : M →[L] N) (d : ι → L.Congruence N) :
    comap φ (⨅ i, d i) = ⨅ i, comap φ (d i) := by ext; simp

/-- Kernel congruence of a first-order homomorphism `φ : M →[L] N`, relating `x` and `y` iff
`φ x = φ y`. -/
def ker (φ : M →[L] N) : L.Congruence M := comap φ ⊥

/-- Definitional unfolding of `ker φ` as `comap φ ⊥`. -/
theorem ker_def (φ : M →[L] N) : ker φ = comap φ ⊥ := rfl

/-- The kernel congruence `ker φ` relates `x` and `y` iff `φ x = φ y`. -/
@[simp, grind =] theorem ker_rel (φ : M →[L] N) {x y : M} : ker φ x y ↔ φ x = φ y := Iff.rfl

/-- The kernel congruence of `φ` is `⊥` if and only if `φ` is injective. -/
theorem ker_eq_bot_iff (φ : M →[L] N) : ker φ = ⊥ ↔ Function.Injective φ := by
  rw [eq_bot_iff]
  exact ⟨fun h _ _ hxy ↦ bot_rel.mp (h ((ker_rel φ).mpr hxy)),
    fun h _ _ hxy ↦ bot_rel.mpr (h ((ker_rel φ).mp hxy))⟩

/-- Post-composing with an injective homomorphism leaves the kernel congruence unchanged. -/
theorem ker_comp_of_injective {P : Type*} [L.Structure P] (ψ : N →[L] P) (φ : M →[L] N)
    (hψ : Function.Injective ψ) : ker (ψ.comp φ) = ker φ := by ext; simp [hψ.eq_iff]

/-- The kernel congruence of the canonical quotient homomorphism `c.quotMk` is `c`. -/
@[simp, grind =] theorem ker_quotMk (c : L.Congruence M) : ker c.quotMk = c :=
  ext fun _ _ ↦ quotMk_eq_iff

/-- Universal quotient factorization: any homomorphism `φ : M →[L] N` with `c ≤ ker φ` descends to
a homomorphism `c.Quotient →[L] N`. -/
def lift (c : L.Congruence M) (φ : M →[L] N) (hφ : c ≤ ker φ) : c.Quotient →[L] N where
  toFun q := _root_.Quotient.liftOn q φ fun _ _ h ↦ hφ h
  map_fun' {_} f q := by
    induction q using Congruence.induction_on_fin with | h x
    rw [funMap_toQuotient]; exact φ.map_fun f x
  map_rel' {_} r q hr := by
    induction q using Congruence.induction_on_fin with | h a
    obtain ⟨b, hab, hrb⟩ := (relMap_toQuotient c r a).mp hr
    have hφab : φ ∘ a = φ ∘ b := funext fun i ↦ hφ (hab i)
    change Structure.RelMap r (φ ∘ a); rw [hφab]; exact φ.map_rel r b hrb

/-- Definitional unfolding of the underlying function of `c.lift φ hφ`. -/
theorem lift_def (c : L.Congruence M) (φ : M →[L] N) (hφ : c ≤ ker φ) :
    ⇑(c.lift φ hφ) = fun q ↦ _root_.Quotient.liftOn q φ fun _ _ h ↦ hφ h := rfl

/-- Evaluating `c.lift φ hφ` on `c.toQuotient x` returns `φ x`. -/
@[simp, grind =] theorem lift_toQuotient (c : L.Congruence M) (φ : M →[L] N) (hφ : c ≤ ker φ)
    (x : M) : c.lift φ hφ (c.toQuotient x) = φ x := rfl

/-- Evaluating `c.lift φ hφ` on `c.quotMk x` returns `φ x`. -/
theorem lift_quotMk (c : L.Congruence M) (φ : M →[L] N) (hφ : c ≤ ker φ) (x : M) :
    c.lift φ hφ (c.quotMk x) = φ x := rfl

/-- Precomposing `c.lift φ hφ` with `c.quotMk` recovers `φ`. -/
@[simp] theorem lift_comp_quotMk (c : L.Congruence M) (φ : M →[L] N) (hφ : c ≤ ker φ) :
    (c.lift φ hφ).comp c.quotMk = φ := by ext; rfl

/-- Homomorphisms out of `c.Quotient` are uniquely determined by precomposition with `c.quotMk`. -/
theorem hom_ext {c : L.Congruence M} {ψ₁ ψ₂ : c.Quotient →[L] N}
    (h : ψ₁.comp c.quotMk = ψ₂.comp c.quotMk) : ψ₁ = ψ₂ := by
  ext q; induction q using Congruence.induction_on with | h x; exact DFunLike.congr_fun h x

/-- Uniqueness in the universal property of `c.Quotient`. -/
theorem lift_unique {c : L.Congruence M} {φ : M →[L] N} (hφ : c ≤ ker φ)
    {ψ : c.Quotient →[L] N} (hψ : ψ.comp c.quotMk = φ) : ψ = c.lift φ hφ :=
  hom_ext (hψ.trans (c.lift_comp_quotMk φ hφ).symm)

/-- The descended homomorphism `c.lift φ hφ` is injective if and only if `c = ker φ`. -/
theorem injective_lift_iff {c : L.Congruence M} {φ : M →[L] N} (hφ : c ≤ ker φ) :
    Function.Injective (c.lift φ hφ) ↔ c = ker φ := by
  refine ⟨fun hinj ↦ le_antisymm hφ fun x y hxy ↦ ?_, fun hEq q₁ q₂ hq ↦ ?_⟩
  · rw [← quotMk_eq_iff]; exact hinj (by simpa using hxy)
  · induction q₁ using Congruence.induction_on with | h x
    induction q₂ using Congruence.induction_on with | h y
    have hxy : φ x = φ y := hq; exact toQuotient_eq_iff.mpr (hEq ▸ hxy)

/-- The descended homomorphism `c.lift φ hφ` is surjective if and only if `φ` is surjective. -/
theorem surjective_lift_iff {c : L.Congruence M} {φ : M →[L] N} (hφ : c ≤ ker φ) :
    Function.Surjective (c.lift φ hφ) ↔ Function.Surjective φ :=
  ⟨fun h y ↦ let ⟨q, hq⟩ := h y; Congruence.induction_on q (fun x hx ↦ ⟨x, hx⟩) hq,
   fun h y ↦ let ⟨x, hx⟩ := h y; ⟨c.quotMk x, hx⟩⟩

/-- The range of `c.lift φ hφ` equals the range of `φ`. -/
@[simp] theorem range_lift (c : L.Congruence M) (φ : M →[L] N) (hφ : c ≤ ker φ) :
    (c.lift φ hφ).range = φ.range := by
  ext y; refine ⟨?_, fun ⟨x, hx⟩ ↦ ⟨c.quotMk x, hx⟩⟩
  rintro ⟨q, rfl⟩; induction q using Congruence.induction_on with | h x; exact ⟨x, rfl⟩

variable (N) in
/-- Bundled universal property of `c.Quotient`: homomorphisms `c.Quotient →[L] N` correspond
bijectively via precomposition with `c.quotMk` to homomorphisms `φ : M →[L] N` with `c ≤ ker φ`. -/
def liftEquiv (c : L.Congruence M) : {φ : M →[L] N // c ≤ ker φ} ≃ (c.Quotient →[L] N) where
  toFun φ := c.lift φ.val φ.property
  invFun ψ := ⟨ψ.comp c.quotMk, fun _ _ hxy ↦ by simp [toQuotient_eq_iff.mpr hxy]⟩
  left_inv φ := Subtype.ext (c.lift_comp_quotMk φ.val φ.property)
  right_inv ψ := (lift_unique _ rfl).symm

variable (N) in
/-- Definitional unfolding of the universal quotient equivalence `c.liftEquiv N`. -/
theorem liftEquiv_def (c : L.Congruence M) :
    c.liftEquiv N = ⟨fun φ ↦ c.lift φ.val φ.property,
      fun ψ ↦ ⟨ψ.comp c.quotMk, fun _ _ hxy ↦ by simp [toQuotient_eq_iff.mpr hxy]⟩,
      fun φ ↦ Subtype.ext (c.lift_comp_quotMk φ.val φ.property), fun ψ ↦
        (lift_unique _ rfl).symm⟩ :=
        rfl

/-- Forward map of `c.liftEquiv N` sends `φ` to `c.lift φ.1 φ.2`. -/
@[simp] theorem liftEquiv_apply (c : L.Congruence M) (φ : {φ : M →[L] N // c ≤ ker φ}) :
    c.liftEquiv N φ = c.lift φ.val φ.property := rfl

/-- Inverse map of `c.liftEquiv N` sends `ψ` to `ψ.comp c.quotMk`. -/
@[simp] theorem liftEquiv_symm_apply (c : L.Congruence M) (ψ : c.Quotient →[L] N) :
    ((c.liftEquiv N).symm ψ : M →[L] N) = ψ.comp c.quotMk := rfl

/-- Canonical injective homomorphism `(ker φ).Quotient →[L] N` descended from `φ : M →[L] N`. -/
def kerLift (φ : M →[L] N) : (ker φ).Quotient →[L] N := (ker φ).lift φ le_rfl

/-- Definitional unfolding of `kerLift φ` as `(ker φ).lift φ le_rfl`. -/
theorem kerLift_def (φ : M →[L] N) : kerLift φ = (ker φ).lift φ le_rfl := rfl

/-- Evaluating `kerLift φ` on `(ker φ).toQuotient x` returns `φ x`. -/
@[simp, grind =] theorem kerLift_toQuotient (φ : M →[L] N) (x : M) :
    kerLift φ ((ker φ).toQuotient x) = φ x := rfl

/-- Evaluating `kerLift φ` on `(ker φ).quotMk x` returns `φ x`. -/
theorem kerLift_quotMk (φ : M →[L] N) (x : M) : kerLift φ ((ker φ).quotMk x) = φ x := rfl

/-- `kerLift φ : (ker φ).Quotient →[L] N` is always injective. -/
theorem kerLift_injective (φ : M →[L] N) : Function.Injective (kerLift φ) :=
  (injective_lift_iff le_rfl).mpr rfl

/-- First Isomorphism Embedding for a strong homomorphism `φ`: `(ker (HomClass.toHom φ)).Quotient`
embeds into `N` as an `L`-substructure. -/
def kerLiftEmbeddingOfStrong {F : Type*} [FunLike F M N] [StrongHomClass L F M N] (φ : F) :
    (ker (HomClass.toHom φ)).Quotient ↪[L] N where
  toFun := kerLift (HomClass.toHom φ)
  inj' := kerLift_injective (HomClass.toHom φ)
  map_fun' f q := (kerLift (HomClass.toHom φ)).map_fun' f q
  map_rel' {_} r q := by
    induction q using Congruence.induction_on_fin with | h a
    change Structure.RelMap r ((φ : M → N) ∘ a) ↔
      Structure.RelMap r (fun i ↦ (ker (HomClass.toHom φ)).toQuotient (a i))
    rw [StrongHomClass.map_rel φ r a, relMap_toQuotient]
    exact ⟨fun hr ↦ ⟨a, fun i ↦ (ker (HomClass.toHom φ)).refl (a i), hr⟩,
      fun ⟨b, hab, hrb⟩ ↦ by
        have hφab : (φ : M → N) ∘ a = (φ : M → N) ∘ b := funext fun i ↦ hab i
        rw [← StrongHomClass.map_rel φ r a, hφab]; exact (StrongHomClass.map_rel φ r b).mpr hrb⟩

/-- The underlying function of `kerLiftEmbeddingOfStrong φ` equals `kerLift (HomClass.toHom φ)`. -/
theorem kerLiftEmbeddingOfStrong_def {F : Type*} [FunLike F M N] [StrongHomClass L F M N] (φ : F) :
    ⇑(kerLiftEmbeddingOfStrong (L := L) φ) = ⇑(kerLift (HomClass.toHom φ)) := rfl

/-- Evaluating `kerLiftEmbeddingOfStrong φ` on `(ker (HomClass.toHom φ)).toQuotient x` gives
`φ x`. -/
@[simp, grind =] theorem kerLiftEmbeddingOfStrong_toQuotient {F : Type*} [FunLike F M N]
    [StrongHomClass L F M N] (φ : F) (x : M) :
    kerLiftEmbeddingOfStrong (L := L) φ ((ker (HomClass.toHom φ)).toQuotient x) = φ x := rfl

/-- Evaluating `kerLiftEmbeddingOfStrong φ` on `(ker (HomClass.toHom φ)).quotMk x` gives `φ x`. -/
theorem kerLiftEmbeddingOfStrong_quotMk {F : Type*} [FunLike F M N] [StrongHomClass L F M N]
    (φ : F) (x : M) :
    kerLiftEmbeddingOfStrong (L := L) φ ((ker (HomClass.toHom φ)).quotMk x) = φ x := rfl

/-- The underlying homomorphism of `kerLiftEmbeddingOfStrong φ` is `kerLift (HomClass.toHom φ)`. -/
@[simp] theorem kerLiftEmbeddingOfStrong_toHom {F : Type*} [FunLike F M N] [StrongHomClass L F M N]
    (φ : F) : (kerLiftEmbeddingOfStrong (L := L) φ).toHom = kerLift (HomClass.toHom φ) := rfl

/-- First Isomorphism Embedding in an algebraic language: `(ker φ).Quotient ↪[L] N`. -/
def kerLiftEmbedding [L.IsAlgebraic] (φ : M →[L] N) : (ker φ).Quotient ↪[L] N :=
  kerLiftEmbeddingOfStrong φ

/-- Definitional unfolding of `kerLiftEmbedding φ` as `kerLiftEmbeddingOfStrong φ`. -/
theorem kerLiftEmbedding_def [L.IsAlgebraic] (φ : M →[L] N) :
    kerLiftEmbedding φ = kerLiftEmbeddingOfStrong φ := rfl

/-- Evaluating `kerLiftEmbedding φ` on `(ker φ).toQuotient x` returns `φ x`. -/
@[simp, grind =] theorem kerLiftEmbedding_toQuotient [L.IsAlgebraic] (φ : M →[L] N) (x : M) :
    kerLiftEmbedding φ ((ker φ).toQuotient x) = φ x := rfl

/-- Evaluating `kerLiftEmbedding φ` on `(ker φ).quotMk x` returns `φ x`. -/
theorem kerLiftEmbedding_quotMk [L.IsAlgebraic] (φ : M →[L] N) (x : M) :
    kerLiftEmbedding φ ((ker φ).quotMk x) = φ x := rfl

/-- The underlying homomorphism of `kerLiftEmbedding φ` is `kerLift φ`. -/
@[simp] theorem kerLiftEmbedding_toHom [L.IsAlgebraic] (φ : M →[L] N) :
    (kerLiftEmbedding φ).toHom = kerLift φ := rfl

/-- First Isomorphism Theorem for a strong homomorphism `φ`: canonical `L`-isomorphism between
`(ker (HomClass.toHom φ)).Quotient` and the image substructure `(HomClass.toHom φ).range`. -/
noncomputable def quotientKerEquivRangeOfStrong {F : Type*} [FunLike F M N]
    [StrongHomClass L F M N] (φ : F) :
    (ker (HomClass.toHom φ)).Quotient ≃[L] (HomClass.toHom φ).range :=
  let ψ := HomClass.toHom (L := L) φ
  let e : (ker ψ).Quotient ↪[L] ψ.range := (kerLiftEmbeddingOfStrong (L := L) φ).codRestrict
    ψ.range fun q ↦ Congruence.induction_on q fun x ↦ ⟨x, rfl⟩
  ⟨_root_.Equiv.ofBijective e ⟨e.injective, fun ⟨_, x, hx⟩ ↦ ⟨(ker ψ).quotMk x, Subtype.ext hx⟩⟩,
    e.map_fun', e.map_rel'⟩

/-- Coercing `quotientKerEquivRangeOfStrong φ q` into `N` agrees with
`kerLift (HomClass.toHom φ) q`. -/
theorem quotientKerEquivRangeOfStrong_def {F : Type*} [FunLike F M N]
    [StrongHomClass L F M N] (φ : F) (q : (ker (HomClass.toHom φ)).Quotient) :
    (quotientKerEquivRangeOfStrong (L := L) φ q : N) = kerLift (HomClass.toHom φ) q := rfl

/-- Evaluating `quotientKerEquivRangeOfStrong φ` on `toQuotient x` coerces to `φ x` in `N`. -/
@[simp, grind =] theorem coe_quotientKerEquivRangeOfStrong_toQuotient {F : Type*} [FunLike F M N]
    [StrongHomClass L F M N] (φ : F) (x : M) :
    (quotientKerEquivRangeOfStrong (L := L) φ ((ker (HomClass.toHom φ)).toQuotient x) : N) =
      φ x := rfl

/-- Evaluating `quotientKerEquivRangeOfStrong φ` on `quotMk x` coerces to `φ x` in `N`. -/
theorem coe_quotientKerEquivRangeOfStrong_quotMk {F : Type*} [FunLike F M N]
    [StrongHomClass L F M N] (φ : F) (x : M) :
    (quotientKerEquivRangeOfStrong (L := L) φ ((ker (HomClass.toHom φ)).quotMk x) : N) = φ x := rfl

/-- The inverse of `quotientKerEquivRangeOfStrong φ` sends `⟨φ x, _⟩` to the kernel class of `x`. -/
@[simp] theorem quotientKerEquivRangeOfStrong_symm_apply {F : Type*} [FunLike F M N]
    [StrongHomClass L F M N] (φ : F) (x : M) :
    (quotientKerEquivRangeOfStrong (L := L) φ).symm
      ⟨φ x, (HomClass.toHom (L := L) φ).mem_range_self x⟩ =
        (ker (HomClass.toHom φ)).toQuotient x := by
  apply (quotientKerEquivRangeOfStrong (L := L) φ).injective
  rw [Equiv.apply_symm_apply]; ext; rfl

/-- First Isomorphism Theorem in an algebraic language: canonical `L`-isomorphism
`(ker φ).Quotient ≃[L] φ.range`. -/
noncomputable def quotientKerEquivRange [L.IsAlgebraic] (φ : M →[L] N) :
    (ker φ).Quotient ≃[L] φ.range := quotientKerEquivRangeOfStrong φ

/-- Definitional unfolding of `quotientKerEquivRange φ` as `quotientKerEquivRangeOfStrong φ`. -/
theorem quotientKerEquivRange_def [L.IsAlgebraic] (φ : M →[L] N) :
    quotientKerEquivRange φ = quotientKerEquivRangeOfStrong φ := rfl

/-- Evaluating `quotientKerEquivRange φ` on `(ker φ).toQuotient x` coerces to `φ x` in `N`. -/
@[simp, grind =] theorem coe_quotientKerEquivRange_toQuotient [L.IsAlgebraic] (φ : M →[L] N)
    (x : M) : (quotientKerEquivRange φ ((ker φ).toQuotient x) : N) = φ x := rfl

/-- Evaluating `quotientKerEquivRange φ` on `(ker φ).quotMk x` coerces to `φ x` in `N`. -/
theorem coe_quotientKerEquivRange_quotMk [L.IsAlgebraic] (φ : M →[L] N) (x : M) :
    (quotientKerEquivRange φ ((ker φ).quotMk x) : N) = φ x := rfl

/-- The inverse of `quotientKerEquivRange φ` sends `⟨φ x, _⟩` to `(ker φ).toQuotient x`. -/
@[simp] theorem quotientKerEquivRange_symm_apply [L.IsAlgebraic] (φ : M →[L] N) (x : M) :
    (quotientKerEquivRange φ).symm ⟨φ x, φ.mem_range_self x⟩ = (ker φ).toQuotient x :=
  quotientKerEquivRangeOfStrong_symm_apply φ x

/-- First Isomorphism Theorem for a surjective strong homomorphism `φ`: canonical `L`-isomorphism
`(ker (HomClass.toHom φ)).Quotient ≃[L] N`. -/
noncomputable def quotientKerEquivOfSurjectiveOfStrong {F : Type*} [FunLike F M N]
    [StrongHomClass L F M N] (φ : F) (hφ : Function.Surjective φ) :
    (ker (HomClass.toHom φ)).Quotient ≃[L] N :=
  let e := kerLiftEmbeddingOfStrong (L := L) φ
  ⟨_root_.Equiv.ofBijective e
    ⟨e.injective, (surjective_lift_iff (c := ker (HomClass.toHom φ)) le_rfl).mpr hφ⟩,
    e.map_fun', e.map_rel'⟩

/-- Evaluating `quotientKerEquivOfSurjectiveOfStrong φ hφ` agrees with
`kerLift (HomClass.toHom φ)`. -/
theorem quotientKerEquivOfSurjectiveOfStrong_def {F : Type*} [FunLike F M N]
    [StrongHomClass L F M N] (φ : F) (hφ : Function.Surjective φ)
    (q : (ker (HomClass.toHom φ)).Quotient) :
    quotientKerEquivOfSurjectiveOfStrong (L := L) φ hφ q = kerLift (HomClass.toHom φ) q := rfl

/-- Evaluating `quotientKerEquivOfSurjectiveOfStrong φ hφ` on `toQuotient x` returns `φ x`. -/
@[simp, grind =] theorem quotientKerEquivOfSurjectiveOfStrong_toQuotient {F : Type*}
    [FunLike F M N] [StrongHomClass L F M N] (φ : F) (hφ : Function.Surjective φ) (x : M) :
    quotientKerEquivOfSurjectiveOfStrong (L := L) φ hφ
      ((ker (HomClass.toHom φ)).toQuotient x) = φ x := rfl

/-- Evaluating `quotientKerEquivOfSurjectiveOfStrong φ hφ` on `quotMk x` returns `φ x`. -/
theorem quotientKerEquivOfSurjectiveOfStrong_quotMk {F : Type*} [FunLike F M N]
    [StrongHomClass L F M N] (φ : F) (hφ : Function.Surjective φ) (x : M) :
    quotientKerEquivOfSurjectiveOfStrong (L := L) φ hφ
      ((ker (HomClass.toHom φ)).quotMk x) = φ x := rfl

/-- The inverse of `quotientKerEquivOfSurjectiveOfStrong φ hφ` sends `φ x` to the kernel class
of `x`. -/
@[simp] theorem quotientKerEquivOfSurjectiveOfStrong_symm_apply {F : Type*} [FunLike F M N]
    [StrongHomClass L F M N] (φ : F) (hφ : Function.Surjective φ) (x : M) :
    (quotientKerEquivOfSurjectiveOfStrong (L := L) φ hφ).symm (φ x) =
      (ker (HomClass.toHom φ)).toQuotient x := by
  apply (quotientKerEquivOfSurjectiveOfStrong (L := L) φ hφ).injective
  rw [Equiv.apply_symm_apply, quotientKerEquivOfSurjectiveOfStrong_toQuotient]

/-- First Isomorphism Theorem for a surjective homomorphism in an algebraic language:
`(ker φ).Quotient ≃[L] N`. -/
noncomputable def quotientKerEquivOfSurjective [L.IsAlgebraic] (φ : M →[L] N)
    (hφ : Function.Surjective φ) : (ker φ).Quotient ≃[L] N :=
  quotientKerEquivOfSurjectiveOfStrong φ hφ

/-- Definitional unfolding of `quotientKerEquivOfSurjective φ hφ`. -/
theorem quotientKerEquivOfSurjective_def [L.IsAlgebraic] (φ : M →[L] N)
    (hφ : Function.Surjective φ) :
    quotientKerEquivOfSurjective φ hφ = quotientKerEquivOfSurjectiveOfStrong φ hφ := rfl

/-- Evaluating `quotientKerEquivOfSurjective φ hφ` on `(ker φ).toQuotient x` returns `φ x`. -/
@[simp, grind =] theorem quotientKerEquivOfSurjective_toQuotient [L.IsAlgebraic] (φ : M →[L] N)
    (hφ : Function.Surjective φ) (x : M) :
    quotientKerEquivOfSurjective φ hφ ((ker φ).toQuotient x) = φ x := rfl

/-- Evaluating `quotientKerEquivOfSurjective φ hφ` on `(ker φ).quotMk x` returns `φ x`. -/
theorem quotientKerEquivOfSurjective_quotMk [L.IsAlgebraic] (φ : M →[L] N)
    (hφ : Function.Surjective φ) (x : M) :
    quotientKerEquivOfSurjective φ hφ ((ker φ).quotMk x) = φ x := rfl

/-- The inverse of `quotientKerEquivOfSurjective φ hφ` sends `φ x` to `(ker φ).toQuotient x`. -/
@[simp] theorem quotientKerEquivOfSurjective_symm_apply [L.IsAlgebraic] (φ : M →[L] N)
    (hφ : Function.Surjective φ) (x : M) :
    (quotientKerEquivOfSurjective φ hφ).symm (φ x) = (ker φ).toQuotient x :=
  quotientKerEquivOfSurjectiveOfStrong_symm_apply φ hφ x

end HomAndLift

section SecondThirdFourthIso

variable {L : Language.{u, v}} {M : Type w} [L.Structure M]

/-- `c`-saturation `[S]_c = π_c⁻¹(π_c(S))` of a substructure `S : L.Substructure M`. -/
def saturate (c : L.Congruence M) (S : L.Substructure M) : L.Substructure M :=
  (S.map c.quotMk).comap c.quotMk

/-- Definitional unfolding of `c.saturate S` as `(S.map c.quotMk).comap c.quotMk`. -/
theorem saturate_def (c : L.Congruence M) (S : L.Substructure M) :
    c.saturate S = (S.map c.quotMk).comap c.quotMk := rfl

/-- An element `x` lies in `c.saturate S` iff some `s ∈ S` satisfies `c s x`. -/
@[simp, grind =] theorem mem_saturate_iff {c : L.Congruence M} {S : L.Substructure M} {x : M} :
    x ∈ c.saturate S ↔ ∃ s ∈ S, c s x := by simp [saturate_def]

/-- Every substructure is contained in its `c`-saturation. -/
theorem le_saturate (c : L.Congruence M) (S : L.Substructure M) : S ≤ c.saturate S :=
  Substructure.le_comap_map S

/-- Taking the image under `c.quotMk` of `c.saturate S` recovers `S.map c.quotMk`. -/
@[simp] theorem map_quotMk_saturate (c : L.Congruence M) (S : L.Substructure M) :
    (c.saturate S).map c.quotMk = S.map c.quotMk := Substructure.map_comap_map S

/-- Restriction of an `L`-congruence `c` on `M` to a substructure `S : L.Substructure M`. -/
def restrict (c : L.Congruence M) (S : L.Substructure M) : L.Congruence S :=
  c.comap S.subtype.toHom

/-- Definitional unfolding of `c.restrict S` as `c.comap S.subtype.toHom`. -/
theorem restrict_def (c : L.Congruence M) (S : L.Substructure M) :
    c.restrict S = c.comap S.subtype.toHom := rfl

/-- Restricted congruence `c.restrict S` relates `x, y : S` iff `c x y`. -/
@[simp, grind =] theorem restrict_rel (c : L.Congruence M) (S : L.Substructure M) {x y : S} :
    c.restrict S x y ↔ c x y := Iff.rfl

/-- Second Isomorphism Theorem (image form): in an algebraic language, `S / (c ↾ S)` is canonically
`L`-isomorphic to the quotient image substructure `S.map c.quotMk`. -/
noncomputable def secondIsoRange [L.IsAlgebraic] (c : L.Congruence M) (S : L.Substructure M) :
    (c.restrict S).Quotient ≃[L] S.map c.quotMk where
  toEquiv := _root_.Equiv.ofBijective
    ((c.restrict S).lift
      ((c.quotMk.domRestrict S).codRestrict (S.map c.quotMk) fun s ↦ ⟨s.val, s.property, rfl⟩)
      fun _ _ hxy ↦ Subtype.ext (toQuotient_eq_iff.mpr hxy))
    ⟨(injective_lift_iff _).mpr
      (ext fun _ _ ↦ ⟨fun h ↦ Subtype.ext (toQuotient_eq_iff.mpr h),
        fun h ↦ c.toQuotient_eq_iff.mp (congrArg Subtype.val h)⟩),
     fun ⟨_, s, hs, hsq⟩ ↦ ⟨(c.restrict S).toQuotient ⟨s, hs⟩, Subtype.ext hsq⟩⟩
  map_fun' := ((c.restrict S).lift
    ((c.quotMk.domRestrict S).codRestrict (S.map c.quotMk) fun s ↦ ⟨s.val, s.property, rfl⟩)
    fun _ _ hxy ↦ Subtype.ext (toQuotient_eq_iff.mpr hxy)).map_fun'
  map_rel' {_} r := isEmptyElim r

/-- Definitional unfolding of `secondIsoRange c S` via the descended quotient homomorphism. -/
theorem secondIsoRange_def [L.IsAlgebraic] (c : L.Congruence M) (S : L.Substructure M)
    (q : (c.restrict S).Quotient) :
    secondIsoRange c S q =
      (c.restrict S).lift
        ((c.quotMk.domRestrict S).codRestrict (S.map c.quotMk) fun s ↦ ⟨s.val, s.property, rfl⟩)
        (fun _ _ hxy ↦ Subtype.ext (toQuotient_eq_iff.mpr hxy)) q := rfl

/-- Evaluating `secondIsoRange c S` on `(c.restrict S).toQuotient s` gives `c.toQuotient s`. -/
@[simp] theorem coe_secondIsoRange_toQuotient [L.IsAlgebraic] (c : L.Congruence M)
    (S : L.Substructure M) (s : S) :
    (secondIsoRange c S ((c.restrict S).toQuotient s) : c.Quotient) = c.toQuotient s := rfl

/-- Evaluating `secondIsoRange c S` on `(c.restrict S).quotMk s` gives `c.quotMk s`. -/
theorem coe_secondIsoRange_quotMk [L.IsAlgebraic] (c : L.Congruence M)
    (S : L.Substructure M) (s : S) :
    (secondIsoRange c S ((c.restrict S).quotMk s) : c.Quotient) = c.quotMk s := rfl

/-- Second Isomorphism Theorem (saturation form): in an algebraic language, the inclusion
`S ↪ c.saturate S` descends to a canonical `L`-isomorphism
`(c.restrict S).Quotient ≃[L] (c.restrict (c.saturate S)).Quotient`. -/
noncomputable def secondIso [L.IsAlgebraic] (c : L.Congruence M) (S : L.Substructure M) :
    (c.restrict S).Quotient ≃[L] (c.restrict (c.saturate S)).Quotient :=
  let mapCongr : S.map c.quotMk ≃[L] (c.saturate S).map c.quotMk :=
    ⟨⟨fun y ↦ ⟨y.val, (c.map_quotMk_saturate S).symm ▸ y.property⟩,
      fun y ↦ ⟨y.val, (c.map_quotMk_saturate S) ▸ y.property⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩,
      fun _ _ ↦ rfl, fun _ _ ↦ Iff.rfl⟩
  ((secondIsoRange c (c.saturate S)).symm.comp mapCongr).comp (secondIsoRange c S)

/-- `secondIso c S` sends `(c.restrict S).toQuotient s` to the class of `s` in `c.saturate S`. -/
@[simp] theorem secondIso_toQuotient [L.IsAlgebraic] (c : L.Congruence M) (S : L.Substructure M)
    (s : S) : secondIso c S ((c.restrict S).toQuotient s) =
      (c.restrict (c.saturate S)).toQuotient ⟨s.val, c.le_saturate S s.property⟩ := by
  apply (secondIsoRange c (c.saturate S)).injective; apply Subtype.ext
  change (secondIsoRange c (c.saturate S)
    ((secondIsoRange c (c.saturate S)).symm
      ⟨(secondIsoRange c S ((c.restrict S).toQuotient s) : c.Quotient), _⟩) : c.Quotient) =
    (secondIsoRange c (c.saturate S)
      ((c.restrict (c.saturate S)).toQuotient ⟨s.val, c.le_saturate S s.property⟩) : c.Quotient)
  rw [Equiv.apply_symm_apply]; rfl

/-- `secondIso c S` sends `(c.restrict S).quotMk s` to the class of `s` in `c.saturate S`. -/
theorem secondIso_quotMk [L.IsAlgebraic] (c : L.Congruence M) (S : L.Substructure M) (s : S) :
    secondIso c S ((c.restrict S).quotMk s) =
      (c.restrict (c.saturate S)).quotMk ⟨s.val, c.le_saturate S s.property⟩ :=
        secondIso_toQuotient c S s

/-- Quotient congruence `d / c` on `c.Quotient` induced by `c ≤ d`, defined as the kernel of the
descended quotient map `c.Quotient →[L] d.Quotient`. -/
def quotCongruence {c d : L.Congruence M} (h : c ≤ d) : L.Congruence c.Quotient :=
  ker (c.lift d.quotMk (h.trans_eq d.ker_quotMk.symm))

/-- Definitional unfolding of `quotCongruence h` as the kernel of the descended quotient map. -/
theorem quotCongruence_def {c d : L.Congruence M} (h : c ≤ d) :
    quotCongruence h = ker (c.lift d.quotMk (h.trans_eq d.ker_quotMk.symm)) := rfl

/-- `quotCongruence h` relates `c.toQuotient x` and `c.toQuotient y` iff `d x y`. -/
@[simp, grind =] theorem quotCongruence_toQuotient {c d : L.Congruence M} (h : c ≤ d) (x y : M) :
    quotCongruence h (c.toQuotient x) (c.toQuotient y) ↔ d x y := by simp [quotCongruence_def]

/-- `quotCongruence h` relates `c.quotMk x` and `c.quotMk y` iff `d x y`. -/
theorem quotCongruence_quotMk {c d : L.Congruence M} (h : c ≤ d) (x y : M) :
    quotCongruence h (c.quotMk x) (c.quotMk y) ↔ d x y := quotCongruence_toQuotient h x y

/-- Third Isomorphism Theorem (for an arbitrary first-order language `L`, without assuming `L`
algebraic): `(c.Quotient / (d / c)) ≃[L] d.Quotient`. -/
noncomputable def quotientQuotientEquiv {c d : L.Congruence M} (h : c ≤ d) :
    (quotCongruence h).Quotient ≃[L] d.Quotient :=
  let qMap : c.Quotient →[L] d.Quotient := c.lift d.quotMk (h.trans_eq d.ker_quotMk.symm)
  let Φ : (quotCongruence h).Quotient →[L] d.Quotient := kerLift qMap
  have hbij : Function.Bijective Φ :=
    ⟨kerLift_injective qMap,
     (surjective_lift_iff (c := ker qMap) le_rfl).mpr
       ((surjective_lift_iff _).mpr d.quotMk_surjective)⟩
  { toEquiv := _root_.Equiv.ofBijective Φ hbij
    map_fun' := Φ.map_fun'
    map_rel' := fun {_} r q ↦ by
      induction q using Congruence.induction_on_fin with | h u
      induction u using Congruence.induction_on_fin with | h a
      change Structure.RelMap r (fun i ↦ d.toQuotient (a i)) ↔
        Structure.RelMap r (fun i ↦ (quotCongruence h).toQuotient (c.toQuotient (a i)))
      rw [relMap_toQuotient, relMap_toQuotient]
      refine ⟨fun ⟨b, hab, hrb⟩ ↦ ⟨fun i ↦ c.toQuotient (b i),
        fun i ↦ (quotCongruence_toQuotient h _ _).mpr (hab i),
        (relMap_toQuotient c r b).mpr ⟨b, fun i ↦ c.refl (b i), hrb⟩⟩, ?_⟩
      rintro ⟨q', hq', hrq'⟩
      induction q' using Congruence.induction_on_fin with | h b
      obtain ⟨b', hbb', hrbb'⟩ := (relMap_toQuotient c r b).mp hrq'
      exact ⟨b', fun i ↦ d.trans ((quotCongruence_toQuotient h _ _).mp (hq' i)) (h (hbb' i)),
        hrbb'⟩ }

/-- Definitional unfolding of `quotientQuotientEquiv h` via `kerLift`. -/
theorem quotientQuotientEquiv_def {c d : L.Congruence M} (h : c ≤ d)
    (q : (quotCongruence h).Quotient) :
    quotientQuotientEquiv h q = kerLift (c.lift d.quotMk (h.trans_eq d.ker_quotMk.symm)) q := rfl

/-- `quotientQuotientEquiv h` sends the double `toQuotient` class of `x` to `d.toQuotient x`. -/
@[simp, grind =] theorem quotientQuotientEquiv_toQuotient {c d : L.Congruence M} (h : c ≤ d)
    (x : M) :
    quotientQuotientEquiv h ((quotCongruence h).toQuotient (c.toQuotient x)) = d.toQuotient x := rfl

/-- `quotientQuotientEquiv h` sends the double `quotMk` class of `x` to `d.quotMk x`. -/
theorem quotientQuotientEquiv_quotMk {c d : L.Congruence M} (h : c ≤ d) (x : M) :
    quotientQuotientEquiv h ((quotCongruence h).quotMk (c.quotMk x)) = d.quotMk x := rfl

/-- The inverse of `quotientQuotientEquiv h` sends `d.toQuotient x` to the double class of `x`. -/
@[simp, grind =] theorem quotientQuotientEquiv_symm_toQuotient {c d : L.Congruence M} (h : c ≤ d)
    (x : M) :
    (quotientQuotientEquiv h).symm (d.toQuotient x) =
      (quotCongruence h).toQuotient (c.toQuotient x) := by
  apply (quotientQuotientEquiv h).injective
  rw [Equiv.apply_symm_apply, quotientQuotientEquiv_toQuotient]

/-- The inverse of `quotientQuotientEquiv h` sends `d.quotMk x` to the double `quotMk` class of
`x`. -/
theorem quotientQuotientEquiv_symm_quotMk {c d : L.Congruence M} (h : c ≤ d) (x : M) :
    (quotientQuotientEquiv h).symm (d.quotMk x) = (quotCongruence h).quotMk (c.quotMk x) :=
  quotientQuotientEquiv_symm_toQuotient h x

/-- Fourth Isomorphism (Lattice Correspondence) Theorem: for any `c : L.Congruence M`, the interval
`{d : L.Congruence M // c ≤ d}` is order-isomorphic to `L.Congruence c.Quotient` via `d ↦ d / c`
and `η ↦ η.comap c.quotMk`. -/
def correspondence (c : L.Congruence M) :
    {d : L.Congruence M // c ≤ d} ≃o L.Congruence c.Quotient where
  toFun d := quotCongruence d.property
  invFun η := ⟨η.comap c.quotMk, fun x _ hxy ↦ by
    change η (c.quotMk x) (c.quotMk _); rw [quotMk_eq_iff.mpr hxy]; exact η.refl _⟩
  left_inv d := by ext x y; exact quotCongruence_quotMk d.property x y
  right_inv η := by
    ext q₁ q₂
    induction q₁ using Congruence.induction_on with | h x
    induction q₂ using Congruence.induction_on with | h y
    exact quotCongruence_toQuotient _ x y
  map_rel_iff' {d₁ d₂} :=
    ⟨fun h x y hxy ↦
      (quotCongruence_quotMk d₂.property x y).mp (h
        ((quotCongruence_quotMk d₁.property x y).mpr hxy)),
     fun h q₁ q₂ hq ↦ by
      induction q₁ using Congruence.induction_on with | h x
      induction q₂ using Congruence.induction_on with | h y
      exact (quotCongruence_toQuotient d₂.property x y).mpr
        (h ((quotCongruence_toQuotient d₁.property x y).mp hq))⟩

/-- Forward map of `correspondence c` sends `d` (with `c ≤ d`) to `quotCongruence d.2`. -/
@[simp, grind =] theorem correspondence_apply (c : L.Congruence M)
    (d : {d : L.Congruence M // c ≤ d}) : correspondence c d = quotCongruence d.property := rfl

/-- Inverse map of `correspondence c` pulls `η` back along `c.quotMk`. -/
@[simp, grind =] theorem correspondence_symm_apply_coe (c : L.Congruence M)
    (η : L.Congruence c.Quotient) :
    ((correspondence c).symm η : L.Congruence M) = η.comap c.quotMk := rfl

/-- The quotient congruence `c / c` on `c.Quotient` is `⊥`. -/
@[simp] theorem quotCongruence_refl (c : L.Congruence M) : quotCongruence (le_refl c) = ⊥ := by
  ext q₁ q₂; induction q₁ using Congruence.induction_on with | h x
  induction q₂ using Congruence.induction_on with | h y; simp

/-- The quotient congruence `⊤ / c` on `c.Quotient` is `⊤`. -/
@[simp] theorem quotCongruence_top (c : L.Congruence M) : quotCongruence (le_top : c ≤ ⊤) = ⊤ := by
  ext q₁ q₂; induction q₁ using Congruence.induction_on with | h x
  induction q₂ using Congruence.induction_on with | h y; simp

/-- `correspondence c` sends the least element `⟨c, le_rfl⟩` to `⊥`. -/
theorem correspondence_bot (c : L.Congruence M) : correspondence c ⟨c, le_rfl⟩ = ⊥ :=
  quotCongruence_refl c

/-- `correspondence c` sends the greatest element `⟨⊤, le_top⟩` to `⊤`. -/
theorem correspondence_top (c : L.Congruence M) : correspondence c ⟨⊤, le_top⟩ = ⊤ :=
  quotCongruence_top c

/-- The inverse of `correspondence c` sends `⊥` to `⟨c, le_rfl⟩`. -/
theorem correspondence_symm_bot (c : L.Congruence M) :
    (correspondence c).symm ⊥ = ⟨c, le_rfl⟩ := Subtype.ext c.ker_quotMk

/-- The inverse of `correspondence c` sends `⊤` to `⟨⊤, le_top⟩`. -/
@[simp] theorem correspondence_symm_top (c : L.Congruence M) :
    (correspondence c).symm ⊤ = ⟨⊤, le_top⟩ := Subtype.ext (comap_top c.quotMk)

end SecondThirdFourthIso

section PrestructureBridge

variable {L : Language.{u, v}} {M : Type w} [L.Structure M]

/-- An `L`-congruence `c` on `M` is strong (relation-invariant) if every relation symbol of `L`
is invariant under replacing tuples by `c`-congruent tuples. -/
def IsStrong (c : L.Congruence M) : Prop :=
  ∀ {n : ℕ} (r : L.Relations n) {x y : Fin n → M},
    (∀ i, c (x i) (y i)) → (Structure.RelMap r x ↔ Structure.RelMap r y)

/-- Definitional unfolding of `Congruence.IsStrong`. -/
theorem isStrong_def (c : L.Congruence M) :
    c.IsStrong = (∀ {n : ℕ} (r : L.Relations n) {x y : Fin n → M},
      (∀ i, c (x i) (y i)) → (Structure.RelMap r x ↔ Structure.RelMap r y)) := rfl

/-- Characterization of strong `L`-congruences by coordinatewise relation invariance. -/
@[grind =] theorem isStrong_iff (c : L.Congruence M) :
    c.IsStrong ↔ ∀ {n : ℕ} (r : L.Relations n) {x y : Fin n → M},
      (∀ i, c (x i) (y i)) → (Structure.RelMap r x ↔ Structure.RelMap r y) := Iff.rfl

/-- The equality congruence `⊥` is always strong. -/
theorem isStrong_bot : (⊥ : L.Congruence M).IsStrong := fun {_} _ {x y} h ↦ by
  have hxy : x = y := funext fun i ↦ bot_rel.mp (h i)
  rw [hxy]

/-- Every `L`-congruence in an algebraic language is automatically strong. -/
theorem isStrong_of_isAlgebraic [L.IsAlgebraic] (c : L.Congruence M) : c.IsStrong :=
  fun {_} r ↦ isEmptyElim r

/-- For a strong congruence `c`, quotient relation realization agrees directly with `M`. -/
theorem relMap_toQuotient_of_isStrong {c : L.Congruence M} (hc : c.IsStrong) {n : ℕ}
    (r : L.Relations n) (a : Fin n → M) :
    Structure.RelMap r (fun i ↦ c.toQuotient (a i)) ↔ Structure.RelMap r a := by
  rw [relMap_toQuotient]
  exact ⟨fun ⟨b, hab, hrb⟩ ↦ (hc r hab).mpr hrb, fun ha ↦ ⟨a, fun i ↦ c.refl (a i), ha⟩⟩

/-- Any strong `L`-congruence `c` on `M` induces a Mathlib `L.Prestructure c.toSetoid`. -/
@[instance_reducible]
def toPrestructure (c : L.Congruence M) (hc : c.IsStrong) : L.Prestructure c.toSetoid where
  toStructure := inferInstance
  fun_equiv {_ f} _ _ h := c.fun_equiv f h
  rel_equiv {_ r} _ _ h := propext (hc r h)

/-- Every `L`-congruence in an algebraic language induces a Mathlib `L.Prestructure c.toSetoid`. -/
@[instance_reducible]
def toPrestructureOfIsAlgebraic [L.IsAlgebraic] (c : L.Congruence M) :
    L.Prestructure c.toSetoid :=
  c.toPrestructure c.isStrong_of_isAlgebraic

/-- Definitional unfolding of `Congruence.toPrestructureOfIsAlgebraic`. -/
theorem toPrestructureOfIsAlgebraic_def [L.IsAlgebraic] (c : L.Congruence M) :
    c.toPrestructureOfIsAlgebraic = c.toPrestructure c.isStrong_of_isAlgebraic := rfl

/-- The underlying `L`-structure of `c.toPrestructure hc` is the original structure on `M`. -/
@[simp] theorem toStructure_toPrestructure (c : L.Congruence M) (hc : c.IsStrong) :
    (c.toPrestructure hc).toStructure = ‹L.Structure M› := rfl

/-- For any strong `L`-congruence `c`, the final quotient structure `c.instStructureQuotient`
equals Mathlib's `FirstOrder.Language.quotientStructure` for `c.toPrestructure hc`. -/
theorem instStructureQuotient_eq_quotientStructure (c : L.Congruence M) (hc : c.IsStrong) :
    c.instStructureQuotient = @quotientStructure L M c.toSetoid (c.toPrestructure hc) := by
  let _ : L.Prestructure c.toSetoid := c.toPrestructure hc
  refine Structure.ext (funext fun _ ↦ funext₂ fun f q ↦ ?_)
    (funext fun _ ↦ funext₂ fun r q ↦ ?_)
  · induction q using Congruence.induction_on_fin with | h x
    exact (funMap_toQuotient c f x).trans (funMap_quotient_mk' c.toSetoid f x).symm
  · induction q using Congruence.induction_on_fin with | h a
    exact propext ((relMap_toQuotient_of_isStrong hc r a).trans
      (relMap_quotient_mk' c.toSetoid r a).symm)

/-- Canonical `L`-structure isomorphism identifying `c.Quotient` (equipped with
`c.instStructureQuotient`) and Mathlib's `_root_.Quotient c.toSetoid` (equipped with
`quotientStructure`) for any strong congruence `c`. -/
def quotientEquivMathlibQuotient (c : L.Congruence M) (hc : c.IsStrong) :
    @Equiv L c.Quotient (_root_.Quotient c.toSetoid)
      c.instStructureQuotient (@quotientStructure L M c.toSetoid (c.toPrestructure hc)) :=
  let _ : L.Prestructure c.toSetoid := c.toPrestructure hc
  { toFun := id
    invFun := id
    left_inv := fun _ ↦ rfl
    right_inv := fun _ ↦ rfl
    map_fun' := fun {_} f q ↦ by
      induction q using Congruence.induction_on_fin with | h x
      exact (funMap_toQuotient c f x).trans (funMap_quotient_mk' c.toSetoid f x).symm
    map_rel' := fun {_} r q ↦ by
      induction q using Congruence.induction_on_fin with | h a
      exact (relMap_quotient_mk' c.toSetoid r a).trans
        (relMap_toQuotient_of_isStrong hc r a).symm }

/-- `quotientEquivMathlibQuotient` acts as the identity on quotient classes. -/
@[simp] theorem quotientEquivMathlibQuotient_apply (c : L.Congruence M) (hc : c.IsStrong)
    (q : c.Quotient) :
    (c.quotientEquivMathlibQuotient hc q : _root_.Quotient c.toSetoid) = q := rfl

/-- The inverse of `quotientEquivMathlibQuotient` acts as the identity on quotient classes. -/
@[simp] theorem quotientEquivMathlibQuotient_symm_apply (c : L.Congruence M) (hc : c.IsStrong)
    (q : _root_.Quotient c.toSetoid) :
    (@Equiv.symm L c.Quotient (_root_.Quotient c.toSetoid)
      c.instStructureQuotient (@quotientStructure L M c.toSetoid (c.toPrestructure hc))
      (c.quotientEquivMathlibQuotient hc) q : c.Quotient) = q := rfl

end PrestructureBridge

section RingWitnesses

/-- Parity congruence modulo `2` on `ℤ` as an `L`-congruence over `Language.ring`. -/
def intModTwoCongruence :
    @Congruence Language.ring ℤ (Ring.compatibleRingOfRing ℤ).toStructure :=
  let _ : Ring.CompatibleRing ℤ := Ring.compatibleRingOfRing ℤ
  let _ : Ring.CompatibleRing (ZMod 2) := Ring.compatibleRingOfRing (ZMod 2)
  ker
    { toFun := Int.castRingHom (ZMod 2)
      map_fun' := fun {_} f _ ↦ by cases f <;> simp
      map_rel' := fun {_} r ↦ Empty.elim r }

/-- `intModTwoCongruence` relates `a, b : ℤ` if and only if `(a : ZMod 2) = (b : ZMod 2)`. -/
@[simp, grind =] theorem intModTwoCongruence_rel (a b : ℤ) :
    intModTwoCongruence a b ↔ (a : ZMod 2) = (b : ZMod 2) := Iff.rfl

/-- `intModTwoCongruence` is strictly larger than `⊥` (witnessed by `0` and `2`). -/
theorem intModTwoCongruence_ne_bot :
    intModTwoCongruence ≠
      (@Bot.bot (@Congruence Language.ring ℤ (Ring.compatibleRingOfRing ℤ).toStructure) _) := by
  let _ : Language.ring.Structure ℤ := (Ring.compatibleRingOfRing ℤ).toStructure
  intro h
  have h02 : intModTwoCongruence 0 2 := by rw [intModTwoCongruence_rel]; decide
  rw [h, bot_rel] at h02; omega

/-- `intModTwoCongruence` is strictly smaller than `⊤` (witnessed by `0` and `1`). -/
theorem intModTwoCongruence_ne_top :
    intModTwoCongruence ≠
      (@Top.top (@Congruence Language.ring ℤ (Ring.compatibleRingOfRing ℤ).toStructure) _) := by
  let _ : Language.ring.Structure ℤ := (Ring.compatibleRingOfRing ℤ).toStructure
  intro h
  have h01 : ¬ intModTwoCongruence 0 1 := by rw [intModTwoCongruence_rel]; decide
  exact h01 (h ▸ top_rel 0 1)

/-- Positive `[Nontrivial]` witness: `intModTwoCongruence` on `ℤ` over `Language.ring` is a
strong congruence (as `Language.ring` is algebraic). -/
theorem intModTwoCongruence_isStrong :
    @IsStrong Language.ring ℤ (Ring.compatibleRingOfRing ℤ).toStructure intModTwoCongruence :=
  let _ : Language.ring.Structure ℤ := (Ring.compatibleRingOfRing ℤ).toStructure
  intModTwoCongruence.isStrong_of_isAlgebraic

/-- Non-vacuity witness: on `ℤ` over `Language.ring`, there exists a proper nontrivial congruence
`⊥ < c < ⊤` together with distinct congruent elements. -/
theorem exists_nontrivial_congruence :
    let _ : Language.ring.Structure ℤ := (Ring.compatibleRingOfRing ℤ).toStructure
    ∃ c : Language.ring.Congruence ℤ, c ≠ ⊥ ∧ c ≠ ⊤ ∧ ∃ a b : ℤ, a ≠ b ∧ c a b := by
  let _ : Language.ring.Structure ℤ := (Ring.compatibleRingOfRing ℤ).toStructure
  refine ⟨intModTwoCongruence, intModTwoCongruence_ne_bot, intModTwoCongruence_ne_top,
    0, 2, by decide, ?_⟩
  rw [intModTwoCongruence_rel]; decide

/-- Non-tautology witness: on `ℤ` over `Language.ring`, there exist a proper nontrivial congruence
and elements not related by it. -/
theorem exists_not_congruence_rel :
    let _ : Language.ring.Structure ℤ := (Ring.compatibleRingOfRing ℤ).toStructure
    ∃ (c : Language.ring.Congruence ℤ) (a b : ℤ), c ≠ ⊥ ∧ ¬ c a b := by
  let _ : Language.ring.Structure ℤ := (Ring.compatibleRingOfRing ℤ).toStructure
  refine ⟨intModTwoCongruence, 0, 1, intModTwoCongruence_ne_bot, ?_⟩
  rw [intModTwoCongruence_rel]; decide

/-- Negative `[Nontrivial]` witness: on `Fin 2` in the purely relational language with a single
unary predicate interpreted as `{0}`, the total congruence `⊤` is not strong. -/
theorem exists_not_isStrong_congruence :
    let L : Language.{0, 0} :=
      ⟨fun _ ↦ Empty, fun | 1 => Unit | _ => Empty⟩
    let _ : L.Structure (Fin 2) :=
      { funMap := fun {_} f ↦ Empty.elim f
        RelMap := fun {n} r x ↦
          match n, r with
          | 1, () => x 0 = 0
          | 0, r => Empty.elim r
          | _ + 2, r => Empty.elim r }
    ¬ (⊤ : L.Congruence (Fin 2)).IsStrong := by
  intro L inst hStrong
  have hiff := hStrong (n := 1) () (x := fun _ ↦ (0 : Fin 2)) (y := fun _ ↦ (1 : Fin 2))
    (fun _ ↦ trivial)
  have h0 : @Structure.RelMap L (Fin 2) inst 1 () (fun _ ↦ (0 : Fin 2)) := rfl
  have h1 : (1 : Fin 2) = 0 := hiff.mp h0
  exact absurd h1 (by decide)

end RingWitnesses

end Congruence

namespace Prestructure

variable {L : Language.{u, v}} {M : Type w}

/-- Every Mathlib `L.Prestructure s` on `M` yields an `L`-congruence on `ps.toStructure` with
underlying setoid `s`. -/
def toCongruence (s : Setoid M) [ps : L.Prestructure s] : @Congruence L M ps.toStructure :=
  let _ : L.Structure M := ps.toStructure
  { toSetoid := s
    fun_equiv' := fun {_} _ {_ _} h ↦ ps.fun_equiv _ _ h }

/-- The underlying `Setoid` of `Prestructure.toCongruence s` is `s`. -/
@[simp] theorem toSetoid_toCongruence (s : Setoid M) [ps : L.Prestructure s] :
    @Congruence.toSetoid L M ps.toStructure (toCongruence (L := L) s) = s := rfl

/-- Two elements are related by `Prestructure.toCongruence s` iff they are related by `s`. -/
@[simp] theorem toCongruence_rel (s : Setoid M) [ps : L.Prestructure s] {x y : M} :
    @DFunLike.coe (@Congruence L M ps.toStructure) M (fun _ ↦ M → Prop)
      (@Congruence.instFunLike L M ps.toStructure) (toCongruence (L := L) s) x y ↔ s.r x y :=
  Iff.rfl

/-- Every congruence arising from a Mathlib `Prestructure` is strong. -/
theorem isStrong_toCongruence (s : Setoid M) [ps : L.Prestructure s] :
    @Congruence.IsStrong L M ps.toStructure (toCongruence (L := L) s) :=
  fun {_} _ {_ _} h ↦ iff_of_eq (ps.rel_equiv _ _ h)

/-- Converting a strong congruence `c` to a `Prestructure` and back recovers `c`. -/
theorem toCongruence_toPrestructure [L.Structure M] (c : L.Congruence M) (hc : c.IsStrong) :
    @toCongruence L M c.toSetoid (c.toPrestructure hc) = c := rfl

/-- Converting a `Prestructure` to a strong congruence and back recovers the `Prestructure`. -/
theorem toPrestructure_toCongruence (s : Setoid M) [ps : L.Prestructure s] :
    @Congruence.toPrestructure L M ps.toStructure (toCongruence (L := L) s)
      (isStrong_toCongruence s) = ps := by
  cases ps; rfl

end Prestructure

end FirstOrder.Language
